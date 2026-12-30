//! A case's result: every stage, run in turn, written as a result document.
//!
//! [`run_case`] reads a case, resolves it, compiles its contract at a profile,
//! instantiates each instance and invokes each invocation, and writes what each
//! stage gives as a [`Doc`] in the result format (`spec/format.md`, Results).

use crate::{
    case::Case,
    determine::{
        Determination,
        Unsupported,
    },
    doc::Doc,
    eval::Failure,
    membership::{
        Membership,
        MembershipValue,
    },
    problem::Problems,
    process::{
        InstanceOutcome,
        InvocationOutcome,
        ProcessInvocation,
        ProcessTemplate,
        Refusal,
        Rejection,
    },
    profile::Profile,
    rational::Rat,
    read::read_case,
    resolve::resolve_case,
    strategy::TargetConfig,
    template::{
        CompleteTemplate,
        Determinacy,
        Item,
        Signature,
    },
};

/// The guarantees this implementation makes: its reports are the reference's,
/// and its pruning is the cover rule's.
pub fn guarantees() -> std::collections::BTreeSet<crate::profile::Guarantee> {
    [
        crate::profile::Guarantee::Diagnostics,
        crate::profile::Guarantee::Pruning,
    ]
    .into()
}

/// Runs a case at a profile, under the default target config, the reference
/// strategy alone, and gives its result document.
///
/// # Errors
///
/// [`Unsupported`] when the case is valid and the profile is beyond this
/// implementation's.
///
/// ```
/// use caliper_contracts::{
///     determine::implemented_profile,
///     result::try_run_case,
/// };
///
/// let result = try_run_case(
///     "contract: {for_some: {b: {domain: int_ge_1}}, accepts: {x: [b, b]}}
/// invocations: {apart: {shapes: {x: [2, 3]}}}",
///     &implemented_profile(),
/// )
/// .unwrap();
/// assert_eq!(
///     result.to_yaml(),
///     "\
/// profile: {level: L5, extensions: [latent]}
/// outcome: valid
/// signature: {params: {}, rules: [], requires: []}
/// determination: {outcome: solvable}
/// template: {implied: [], determinacy: [], call: []}
/// invocations:
///   apart:
///     outcome: rejected
///     failures: [{check: equality, at: \"accepts.x[1]\", value: 2}]
/// "
/// );
/// ```
pub fn try_run_case(
    text: &str,
    profile: &Profile,
) -> Result<Doc, Unsupported> {
    try_run_case_under(text, profile, &TargetConfig::default())
}

/// Runs a case at a profile, under a target config, and gives its result
/// document. Each invocation runs the plan of the template's first section;
/// a bare rejection is run again through the reference strategy
/// ([`crate::process::ProcessInstance::try_invoke`]), so the result is the
/// same under every target config.
///
/// # Errors
///
/// [`Unsupported`] when the case is valid and the profile is beyond this
/// implementation's.
///
/// ```
/// use caliper_contracts::{
///     determine::implemented_profile,
///     result::{
///         try_run_case,
///         try_run_case_under,
///     },
///     strategy::TargetConfig,
/// };
///
/// let text = "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}},
///                        accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w]]}}
/// instances: {i: {k: 2}}
/// invocations: {ok: {instance: i, shapes: {a: [6, 3]}}, apart: {instance: i, shapes: {a: [7, 3]}}}";
/// let profile = implemented_profile();
/// let fast = TargetConfig::try_parse("fast-reject", "first").unwrap();
/// let reference = try_run_case(text, &profile).unwrap();
/// assert_eq!(try_run_case_under(text, &profile, &fast).unwrap(), reference);
/// assert!(reference.to_yaml().contains("check: membership"));
/// ```
pub fn try_run_case_under(
    text: &str,
    profile: &Profile,
    target: &TargetConfig,
) -> Result<Doc, Unsupported> {
    try_run_read_under(read_case(text), profile, target)
}

/// Runs a case that has been read, at a profile, under a target config, and
/// gives its result document: [`try_run_case_under`] for a case document
/// built some other way than from one text, such as one a loader assembles
/// from several files. `read` is read's output: the case's tree, or its
/// problems.
///
/// # Errors
///
/// [`Unsupported`] when the case is valid and the profile is beyond this
/// implementation's.
///
/// ```
/// use caliper_contracts::{
///     determine::implemented_profile,
///     read::{
///         read_case,
///         unreadable,
///     },
///     result::{
///         try_run_case,
///         try_run_read_under,
///     },
///     strategy::TargetConfig,
/// };
///
/// let text = "contract: {for_some: {h: {domain: int}}, accepts: {a: [h]}}";
/// let profile = implemented_profile();
/// let target = TargetConfig::default();
/// assert_eq!(
///     try_run_read_under(read_case(text), &profile, &target).unwrap(),
///     try_run_case(text, &profile).unwrap()
/// );
/// let unread =
///     try_run_read_under(Err(unreadable()), &profile, &target).unwrap();
/// assert!(unread.to_yaml().contains("code: yaml"));
/// ```
pub fn try_run_read_under(
    read: Result<Case, Problems>,
    profile: &Profile,
    target: &TargetConfig,
) -> Result<Doc, Unsupported> {
    let mut doc = vec![("profile".to_string(), profile_doc(profile))];
    let case = match read {
        Ok(case) => case,
        Err(problems) => return Ok(invalid(doc, &problems)),
    };
    let resolved = match resolve_case(&case) {
        Ok(r) => r,
        Err(problems) => return Ok(invalid(doc, &problems)),
    };
    let template = ProcessTemplate::try_compile(
        case.contract.clone(),
        resolved.system.clone(),
        profile,
        target.clone(),
    )?;
    let sys = template.system();
    doc.push(("outcome".into(), Doc::str("valid")));
    doc.push(("signature".into(), signature_doc(template.signature())));
    doc.push((
        "determination".into(),
        determination_doc(template.determination()),
    ));
    doc.push(("template".into(), template_doc(template.template())));

    // Instances: each with its own problems is invalid; the others are
    // instantiated.
    let instances: Vec<InstanceOutcome<'_>> = match &resolved.instances {
        Some(list) => list
            .iter()
            .map(|i| match &i.values {
                Ok(values) => template.instantiate(values.clone()),
                Err(problems) => InstanceOutcome::Invalid {
                    problems: problems.clone(),
                },
            })
            .collect(),
        None => vec![],
    };
    if let Some(list) = &resolved.instances {
        let entries = list
            .iter()
            .zip(&instances)
            .map(|(i, outcome)| (i.name.clone(), instance_doc(outcome)));
        doc.push(("instances".into(), Doc::map(entries)));
    }

    // Invocations, when the case has some and the determination is solvable.
    // A case with no instances invokes the one instance with no parameter
    // values.
    if !resolved.invocations.is_empty()
        && matches!(template.determination(), Determination::Solvable(_))
    {
        let one_shot = template.instantiate(vec![Rat::zero(); sys.params.len()]);
        let entries = resolved.invocations.iter().map(|inv| {
            let instance = match inv.instance {
                Some(k) => &instances[k],
                None => &one_shot,
            };
            let outcome = match instance {
                InstanceOutcome::Instantiated(i) => i.invoke(&ProcessInvocation {
                    shapes: inv.shapes.clone(),
                }),
                InstanceOutcome::Invalid { .. }
                | InstanceOutcome::Refused(_)
                | InstanceOutcome::Unsolvable { .. } => None,
            };
            (inv.name.clone(), invocation_doc(outcome))
        });
        doc.push(("invocations".into(), Doc::map(entries)));
    }
    Ok(Doc::Map(doc))
}

/// Runs a case at a profile; the panicking half of [`try_run_case`].
///
/// # Panics
///
/// With `try_run_case`'s error.
pub fn run_case(
    text: &str,
    profile: &Profile,
) -> Doc {
    try_run_case(text, profile).unwrap_or_else(|e| panic!("{e}"))
}

fn invalid(
    mut doc: Vec<(String, Doc)>,
    problems: &Problems,
) -> Doc {
    doc.push(("outcome".into(), Doc::str("invalid")));
    doc.push(("problems".into(), problems_doc(problems)));
    Doc::Map(doc)
}

/// Problems, each `{at, code}`, in their order.
fn problems_doc(problems: &Problems) -> Doc {
    Doc::List(
        problems
            .iter()
            .map(|p| {
                Doc::map([
                    ("at", Doc::str(p.at.to_string())),
                    ("code", Doc::str(p.code.name())),
                ])
            })
            .collect(),
    )
}

fn profile_doc(p: &Profile) -> Doc {
    Doc::map([
        ("level", Doc::str(p.level().name())),
        (
            "extensions",
            Doc::List(p.extensions().map(|e| Doc::str(e.name())).collect()),
        ),
    ])
}

/// A membership, written expanded.
pub fn membership_doc(m: &Membership) -> Doc {
    Doc::map(m.keys().into_iter().map(|(k, v)| {
        let v = match v {
            MembershipValue::Word(w) => Doc::str(w),
            MembershipValue::Number(n) => Doc::Num(n),
            MembershipValue::Numbers(ns) => Doc::List(ns.into_iter().map(Doc::Num).collect()),
        };
        (k, v)
    }))
}

fn names_doc(names: &[String]) -> Doc {
    Doc::List(names.iter().map(|n| Doc::str(n.clone())).collect())
}

fn signature_doc(s: &Signature) -> Doc {
    Doc::map([
        (
            "params",
            Doc::map(s.params.iter().map(|(n, m)| (n.clone(), membership_doc(m)))),
        ),
        ("rules", names_doc(&s.rules)),
        ("requires", names_doc(&s.requires)),
    ])
}

fn determination_doc(d: &Determination) -> Doc {
    let mut entries = vec![("outcome".to_string(), Doc::str(d.outcome_name()))];
    match d {
        Determination::Solvable(_) => {}
        Determination::Undetermined { free } => entries.push(("free".into(), names_doc(free))),
        Determination::BeyondProfile { needs, at } => {
            entries.push(("needs".into(), profile_doc(needs)));
            if let Some(at) = at {
                entries.push(("at".into(), Doc::str(at.to_string())));
            }
        }
    }
    Doc::Map(entries)
}

fn item_doc(i: &Item) -> Doc {
    let mut entries = vec![
        ("at".to_string(), Doc::str(i.at.to_string())),
        ("membership".into(), membership_doc(&i.membership)),
    ];
    if !i.when.is_empty() {
        entries.push((
            "when".into(),
            Doc::List(i.when.iter().map(Doc::expr).collect()),
        ));
    }
    if i.pruned {
        entries.push(("pruned".into(), Doc::Bool(true)));
    }
    Doc::Map(entries)
}

fn template_doc(t: &CompleteTemplate) -> Doc {
    let list = |items: &[Item]| Doc::List(items.iter().map(item_doc).collect());
    let mut entries = vec![("implied".to_string(), list(&t.implied))];
    if let Some(d) = &t.determinacy {
        let items = d
            .iter()
            .map(|c| match c {
                Determinacy::Requirement(i) => item_doc(i),
                Determinacy::Block(b) => {
                    let mut entries = vec![
                        (
                            "block".to_string(),
                            Doc::List(b.block.iter().map(|p| Doc::str(p.to_string())).collect()),
                        ),
                        ("variables".into(), names_doc(&b.variables)),
                    ];
                    if !b.when.is_empty() {
                        entries.push((
                            "when".into(),
                            Doc::List(b.when.iter().map(Doc::expr).collect()),
                        ));
                    }
                    Doc::Map(entries)
                }
            })
            .collect();
        entries.push(("determinacy".into(), Doc::List(items)));
    }
    entries.push(("call".into(), list(&t.call)));
    Doc::Map(entries)
}

fn instance_doc(outcome: &InstanceOutcome<'_>) -> Doc {
    match outcome {
        InstanceOutcome::Instantiated(_) => Doc::map([("outcome", Doc::str("instantiated"))]),
        InstanceOutcome::Invalid { problems } => Doc::map([
            ("outcome", Doc::str("invalid")),
            ("problems", problems_doc(problems)),
        ]),
        InstanceOutcome::Refused(Refusal::Membership { at, value }) => Doc::map([
            ("outcome", Doc::str("refused")),
            ("check", Doc::str("membership")),
            ("at", Doc::str(at.to_string())),
            ("value", Doc::Num(value.clone())),
        ]),
        InstanceOutcome::Refused(Refusal::Rule { at }) => Doc::map([
            ("outcome", Doc::str("refused")),
            ("check", Doc::str("rule")),
            ("at", Doc::str(at.to_string())),
        ]),
        InstanceOutcome::Refused(Refusal::Bound { at }) => Doc::map([
            ("outcome", Doc::str("refused")),
            ("check", Doc::str("bound")),
            ("at", Doc::str(at.to_string())),
        ]),
        InstanceOutcome::Refused(Refusal::Vacuous { at }) => Doc::map([
            ("outcome", Doc::str("refused")),
            ("check", Doc::str("vacuous")),
            ("at", Doc::str(at.to_string())),
        ]),
        InstanceOutcome::Unsolvable { free } => Doc::map([
            ("outcome", Doc::str("unsolvable")),
            ("free", names_doc(free)),
        ]),
    }
}

fn failure_doc(f: &Failure) -> Doc {
    let mut entries = vec![
        ("check".to_string(), Doc::str(f.check.name())),
        ("at".into(), Doc::str(f.at.to_string())),
    ];
    if let Some(v) = &f.value {
        entries.push(("value".into(), Doc::Num(v.clone())));
    }
    Doc::Map(entries)
}

fn invocation_doc(outcome: Option<InvocationOutcome>) -> Doc {
    match outcome {
        None => Doc::map([("outcome", Doc::str("not_run"))]),
        Some(InvocationOutcome::Accepted(s)) => Doc::map([
            ("outcome", Doc::str("accepted")),
            (
                "witness",
                Doc::map(s.witness.into_iter().map(|(n, v)| (n, Doc::Num(v)))),
            ),
            (
                "shapes",
                Doc::map(
                    s.shapes
                        .into_iter()
                        .map(|(n, vs)| (n, Doc::List(vs.into_iter().map(Doc::Num).collect()))),
                ),
            ),
        ]),
        Some(InvocationOutcome::Rejected(Rejection::Reported(failures))) => Doc::map([
            ("outcome", Doc::str("rejected")),
            (
                "failures",
                Doc::List(failures.iter().map(failure_doc).collect()),
            ),
        ]),
        Some(InvocationOutcome::Rejected(Rejection::Cases {
            failure,
            forced,
            inadmissible,
        })) => Doc::map([
            ("outcome", Doc::str("rejected")),
            ("failures", Doc::List(vec![failure_doc(&failure)])),
            (
                "forced",
                Doc::map(forced.into_iter().map(|(n, v)| (n, Doc::Num(v)))),
            ),
            ("inadmissible", names_doc(&inadmissible)),
        ]),
        // A rejection with no report has no failures (`spec/format.md`, An
        // invocation's outcome).
        Some(InvocationOutcome::Rejected(Rejection::Bare)) => {
            Doc::map([("outcome", Doc::str("rejected"))])
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        determine::implemented_profile,
        yaml,
    };

    fn result(text: &str) -> Doc {
        run_case(text, &implemented_profile())
    }

    fn expect(yaml_text: &str) -> Doc {
        Doc::from_yaml(&yaml::read(yaml_text).unwrap())
    }

    #[test]
    fn an_invalid_case_gives_its_problems() {
        let got = result("contract: {for_some: {h: [int]}, accepts: {a: [h]}}");
        let want = expect(
            "profile: {level: L5, extensions: [latent]}\noutcome: invalid\nproblems: [{at: for_some.h, code: wrong_kind}]",
        );
        assert_eq!(crate::doc::compare(&want, &got), Vec::<String>::new());
    }

    #[test]
    fn a_case_with_no_invocations_has_no_invocations_in_its_result() {
        let want = expect(
            "profile: {level: L5, extensions: [latent]}\noutcome: valid\n\
             signature: {params: {}, rules: [], requires: []}\n\
             determination: {outcome: solvable}\n\
             template: {implied: [], determinacy: [], call: []}",
        );
        for text in [
            "contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}",
            "contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}\ninvocations: {}",
        ] {
            assert_eq!(
                crate::doc::compare(&want, &result(text)),
                Vec::<String>::new()
            );
        }
    }

    #[test]
    fn refused_instances_leave_their_invocations_unrun() {
        let got = result(
            "contract: {params: {k: {domain: int_ge_1}}, for_some: {b: {domain: int}}, rules: {r: [$eq, k, 2]}, accepts: {x: [b]}}
instances: {ok: {k: 2}, low: {k: 0}, odd: {k: 3}}
invocations: {a: {instance: ok, shapes: {x: [1]}}, b: {instance: low, shapes: {x: [1]}}}",
        );
        let want = expect(
            "
profile: {level: L5, extensions: [latent]}
outcome: valid
signature: {params: {k: {domain: int, ge: 1}}, rules: [r], requires: []}
determination: {outcome: solvable}
template: {implied: [], determinacy: [], call: []}
instances:
  ok: {outcome: instantiated}
  low: {outcome: refused, check: membership, at: $values.k, value: 0}
  odd: {outcome: refused, check: rule, at: rules.r}
invocations:
  a: {outcome: accepted, witness: {b: 1}, shapes: {x: [1]}}
  b: {outcome: not_run}
",
        );
        assert_eq!(crate::doc::compare(&want, &got), Vec::<String>::new());
    }

    #[test]
    fn an_instance_with_problems_is_invalid_and_the_case_valid() {
        let got = result(
            "contract: {params: {k: {domain: int_ge_1}}, for_some: {b: {domain: int}}, accepts: {x: [[$mul, b, k]]}}
instances: {ok: {k: 2}, short: {}, word: {k: two}, zero: {k: 0}}
invocations: {a: {instance: ok, shapes: {x: [4]}}, b: {instance: short, shapes: {x: [4]}}}",
        );
        let want = expect(
            "
profile: {level: L5, extensions: [latent]}
outcome: valid
signature: {params: {k: {domain: int, ge: 1}}, rules: [], requires: []}
determination: {outcome: solvable}
template:
  implied: []
  determinacy:
    - {at: \"accepts.x[0].$mul[1]\", membership: {domain: rat, ne: 0}, pruned: true}
  call: []
instances:
  ok: {outcome: instantiated}
  short:
    outcome: invalid
    problems: [{at: $case.instances.short, code: given_mismatch}]
  word:
    outcome: invalid
    problems: [{at: $case.instances.word.k, code: not_a_number}]
  zero: {outcome: refused, check: membership, at: $values.k, value: 0}
invocations:
  a: {outcome: accepted, witness: {b: 2}, shapes: {x: [4]}}
  b: {outcome: not_run}
",
        );
        assert_eq!(crate::doc::compare(&want, &got), Vec::<String>::new());
    }

    fn without_profile(doc: Doc) -> Doc {
        match doc {
            Doc::Map(entries) => Doc::Map(
                entries
                    .into_iter()
                    .filter(|(k, _)| k != "profile")
                    .collect(),
            ),
            other => other,
        }
    }

    /// A case's text with one more invocation, `forward`, of the given
    /// values that forward evaluation gives from a chosen witness, of the
    /// first instance when there is one; the text alone when forward
    /// evaluation gives a dim no value, or the text doesn't end with its
    /// invocations.
    fn with_forward_call(
        text: &str,
        chosen: &[i64],
    ) -> String {
        let Ok(case) = crate::read::read_case(text) else {
            return text.to_string();
        };
        let Ok(resolved) = crate::resolve::resolve_case(&case) else {
            return text.to_string();
        };
        let sys = &resolved.system;
        let (instance, params) = match resolved.instances.as_ref().and_then(|is| is.first()) {
            Some(i) => match &i.values {
                Ok(values) => (format!("instance: {}, ", i.name), values.clone()),
                Err(_) => return text.to_string(),
            },
            None => (String::new(), vec![Rat::zero(); sys.params.len()]),
        };
        if sys.vars.len() > chosen.len() || sys.accepts.len() != 1 {
            return text.to_string();
        }
        let witness: Vec<Rat> = chosen[..sys.vars.len()]
            .iter()
            .map(|v| Rat::from(*v))
            .collect();
        let mut ev = crate::eval::Evaluator::with_witness(sys, &params, &witness);
        let Some(dims) = sys.accepts[0]
            .dims
            .iter()
            .map(|d| ev.term(d.term).value.map(|v| v.to_string()))
            .collect::<Option<Vec<String>>>()
        else {
            return text.to_string();
        };
        let more = format!(
            "{text}  forward: {{{instance}shapes: {{{}: [{}]}}}}\n",
            sys.accepts[0].name,
            dims.join(", ")
        );
        // The text alone, when its invocations don't come last.
        match crate::read::read_case(&more)
            .ok()
            .and_then(|c| crate::resolve::resolve_case(&c).ok())
        {
            Some(r) if r.invocations.len() == resolved.invocations.len() + 1 => more,
            _ => text.to_string(),
        }
    }

    /// The invocations two results both accept, by name, each with its
    /// result in each.
    fn accepted_at_both<'d>(
        a: &'d Doc,
        b: &'d Doc,
    ) -> Vec<(&'d str, &'d Doc, &'d Doc)> {
        let accepted = |d: &Doc| d.get("outcome").and_then(Doc::as_str) == Some("accepted");
        match (a.get("invocations"), b.get("invocations")) {
            (Some(Doc::Map(xs)), Some(ys)) => xs
                .iter()
                .filter_map(|(name, x)| {
                    let y = ys.get(name)?;
                    (accepted(x) && accepted(y)).then_some((name.as_str(), x, y))
                })
                .collect(),
            _ => vec![],
        }
    }

    /// The law over L4 and L5's coverage: of a fixed sample of each of its
    /// generators with cases, enough calls are accepted at both levels for it
    /// to say something. The power generator's contracts are seldom solved at
    /// L4.
    #[test]
    fn the_l4_l5_agreement_law_covers_calls_accepted_at_both() {
        use proptest::strategy::{
            Strategy,
            ValueTree,
        };
        let mut runner = proptest::test_runner::TestRunner::deterministic();
        let generators = [
            crate::testing::piecewise().boxed(),
            crate::testing::undecided().boxed(),
        ];
        for generator in generators {
            let mut both = 0;
            for _ in 0..300 {
                let text = generator.new_tree(&mut runner).unwrap().current();
                let chosen = proptest::collection::vec(-3i64..6, 4)
                    .new_tree(&mut runner)
                    .unwrap()
                    .current();
                let text = with_forward_call(&text, &chosen);
                let at_l4 = run_case(&text, &Profile::of_level(crate::profile::Level::L4));
                let at_l5 = run_case(&text, &Profile::of_level(crate::profile::Level::L5));
                both += accepted_at_both(&at_l4, &at_l5).len();
            }
            assert!(both >= 30, "{both}");
        }
    }

    proptest::proptest! {
        /// A contract's name, label and description have no meaning for a
        /// solve (`spec/format.md`, Text): a case's result is the same with
        /// them as without, under every strategy.
        #[test]
        fn name_label_and_description_leave_the_result_alone(
            text in proptest::prop_oneof![
                crate::testing::case(),
                crate::testing::blocks(),
                crate::testing::piecewise(),
                crate::testing::undecided(),
            ],
            described in crate::testing::described(),
        ) {
            let every = crate::strategy::TargetConfig::try_parse(
                "reference,factored,fast-reject",
                "all",
            )
            .unwrap();
            let profile = implemented_profile();
            let with = try_run_case_under(&described.in_case(&text), &profile, &every).unwrap();
            let without = try_run_case_under(&text, &profile, &every).unwrap();
            proptest::prop_assert_eq!(with, without, "{}", text);
        }

        /// Every call that L4 and L5 both accept gets the same witness and
        /// shapes (`spec/levels.md`, Principles, Every solve that accepts
        /// agrees): the case's own, and the one forward evaluation gives from
        /// a chosen witness. The levels may say no at different stages.
        #[test]
        fn every_call_l4_and_l5_both_accept_gets_the_same_witness(
            text in proptest::prop_oneof![
                crate::testing::case(),
                crate::testing::wide_blocks(),
                crate::testing::triangular(),
                crate::testing::wide_quasi(),
                crate::testing::piecewise(),
                crate::testing::powers(),
                crate::testing::undecided(),
            ],
            chosen in proptest::collection::vec(-3i64..6, 4),
        ) {
            let text = with_forward_call(&text, &chosen);
            let at_l4 = run_case(&text, &Profile::of_level(crate::profile::Level::L4));
            let at_l5 = run_case(&text, &Profile::of_level(crate::profile::Level::L5));
            for (name, l4, l5) in accepted_at_both(&at_l4, &at_l5) {
                proptest::prop_assert_eq!(
                    crate::doc::compare(l4, l5),
                    Vec::<String>::new(),
                    "{}: {}",
                    text,
                    name
                );
            }
        }

        /// L4 gives every contract that L3 solves the same outcomes as L3,
        /// and the same reports: the same result, but for its profile.
        #[test]
        fn l4_gives_every_l3_solvable_contract_the_outcomes_of_l3(
            text in proptest::prop_oneof![
                crate::testing::case(),
                crate::testing::wide_blocks(),
                crate::testing::triangular(),
                crate::testing::wide_quasi(),
            ],
        ) {
            let at_l3 = run_case(&text, &Profile::of_level(crate::profile::Level::L3));
            let solvable = at_l3
                .get("determination")
                .and_then(|d| d.get("outcome"))
                .and_then(Doc::as_str)
                == Some("solvable");
            if solvable {
                let at_l4 = run_case(&text, &Profile::of_level(crate::profile::Level::L4));
                proptest::prop_assert_eq!(
                    crate::doc::compare(&without_profile(at_l3), &without_profile(at_l4)),
                    Vec::<String>::new(),
                    "{}",
                    text
                );
            }
        }

        /// L3 gives every contract that L2 solves the same outcomes as L2,
        /// and the same reports: the same result, but for its profile.
        #[test]
        fn l3_gives_every_l2_solvable_contract_the_outcomes_of_l2(
            text in proptest::prop_oneof![
                crate::testing::case(),
                crate::testing::wide_blocks(),
                crate::testing::triangular(),
                crate::testing::wide_quasi(),
            ],
        ) {
            let at_l2 = run_case(&text, &Profile::of_level(crate::profile::Level::L2));
            let solvable = at_l2
                .get("determination")
                .and_then(|d| d.get("outcome"))
                .and_then(Doc::as_str)
                == Some("solvable");
            if solvable {
                let at_l3 = run_case(&text, &Profile::of_level(crate::profile::Level::L3));
                proptest::prop_assert_eq!(
                    crate::doc::compare(&without_profile(at_l2), &without_profile(at_l3)),
                    Vec::<String>::new(),
                    "{}",
                    text
                );
            }
        }

        /// L2 gives every contract that L1 solves the same outcomes as L1,
        /// and the same reports: the same result, but for its profile.
        #[test]
        fn l2_gives_every_l1_solvable_contract_the_outcomes_of_l1(
            text in proptest::prop_oneof![crate::testing::case(), crate::testing::blocks(), crate::testing::triangular()],
        ) {
            let at_l1 = run_case(&text, &Profile::of_level(crate::profile::Level::L1));
            let solvable = at_l1
                .get("determination")
                .and_then(|d| d.get("outcome"))
                .and_then(Doc::as_str)
                == Some("solvable");
            if solvable {
                let at_l2 = run_case(&text, &Profile::of_level(crate::profile::Level::L2));
                proptest::prop_assert_eq!(
                    crate::doc::compare(&without_profile(at_l1), &without_profile(at_l2)),
                    Vec::<String>::new(),
                    "{}",
                    text
                );
            }
        }

        /// L1 gives every contract that L0 solves the same outcomes as L0,
        /// and the same reports: the same result, but for its profile.
        #[test]
        fn l1_gives_every_l0_solvable_contract_the_outcomes_of_l0(
            text in crate::testing::case(),
        ) {
            let at_l0 = run_case(&text, &Profile::of_level(crate::profile::Level::L0));
            let solvable = at_l0
                .get("determination")
                .and_then(|d| d.get("outcome"))
                .and_then(Doc::as_str)
                == Some("solvable");
            if solvable {
                let at_l1 = run_case(&text, &Profile::of_level(crate::profile::Level::L1));
                proptest::prop_assert_eq!(
                    crate::doc::compare(&without_profile(at_l0), &without_profile(at_l1)),
                    Vec::<String>::new(),
                    "{}",
                    text
                );
            }
        }
    }
}
