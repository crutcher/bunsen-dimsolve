//! The Dulmage–Mendelsohn decomposition of equations and unknowns.
//!
//! Determine takes it twice (`spec/levels.md`, L1 and L2): of the equations
//! that define nothing and the unknowns left, to find the **under-determined
//! part**, whose unknowns outnumber the equations they occur in; and, at L2, of
//! a basis of affine equations, to find the **blocks** of its well-determined
//! part, in block-lower-triangular order.
//!
//! The graph is bipartite: equations on one side, unknowns on the other, and an
//! edge wherever an equation reads an unknown. [`decompose`] takes a maximum
//! matching, by augmenting paths from each equation in turn; then
//!
//! - the under-determined part: every unknown reached by an alternating path
//!   from an unknown the matching leaves unmatched, and the equations on the
//!   way;
//! - the over-determined part: likewise from each unmatched equation;
//! - the well-determined part: the rest, matched one to one, split into its
//!   strongly connected parts, each a [`Block`], in an order in which each
//!   reads only its own unknowns and those of the blocks before it.
//!
//! None of the three parts, nor the blocks, depends on which maximum matching
//! is taken.

/// A block of the well-determined part: equations and unknowns, as many of
/// one as of the other, each sorted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    /// The equations, by index, sorted.
    pub equations: Vec<usize>,
    /// The unknowns, by index, sorted.
    pub unknowns: Vec<usize>,
}

/// A Dulmage–Mendelsohn decomposition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decomposition {
    /// The unknowns of the under-determined part, sorted.
    pub under: Vec<usize>,
    /// The equations of the over-determined part, sorted.
    pub over: Vec<usize>,
    /// The blocks of the well-determined part, in block-lower-triangular
    /// order: each reads only its own unknowns and those of blocks before it.
    pub blocks: Vec<Block>,
}

/// Decomposes the bipartite graph of `unknowns` unknowns and the equations
/// whose edges `reads` gives: for each equation, the unknowns it reads, by
/// index.
///
/// ```
/// use caliper_contracts::dm::decompose;
///
/// // e0 reads u0 and u1; e1 reads u0 and u1; e2 reads u0, u1 and u2; e3
/// // reads u3 and u4.
/// let d = decompose(5, &[vec![0, 1], vec![0, 1], vec![0, 1, 2], vec![3, 4]]);
/// assert_eq!(d.under, [3, 4]);
/// assert!(d.over.is_empty());
/// let blocks: Vec<(Vec<usize>, Vec<usize>)> = d
///     .blocks
///     .into_iter()
///     .map(|b| (b.equations, b.unknowns))
///     .collect();
/// assert_eq!(blocks, [(vec![0, 1], vec![0, 1]), (vec![2], vec![2])]);
/// ```
pub fn decompose(
    unknowns: usize,
    reads: &[Vec<usize>],
) -> Decomposition {
    let reads: Vec<Vec<usize>> = reads
        .iter()
        .map(|r| {
            let mut r = r.clone();
            r.sort();
            r.dedup();
            r
        })
        .collect();
    let equations = reads.len();
    // A maximum matching, by augmenting paths from each equation in turn.
    let mut unknown_match: Vec<Option<usize>> = vec![None; unknowns];
    fn augment(
        e: usize,
        reads: &[Vec<usize>],
        seen: &mut [bool],
        unknown_match: &mut [Option<usize>],
    ) -> bool {
        for &u in &reads[e] {
            if seen[u] {
                continue;
            }
            seen[u] = true;
            if unknown_match[u].is_none_or(|f| augment(f, reads, seen, unknown_match)) {
                unknown_match[u] = Some(e);
                return true;
            }
        }
        false
    }
    for e in 0..equations {
        let mut seen = vec![false; unknowns];
        augment(e, &reads, &mut seen, &mut unknown_match);
    }
    let mut equation_match: Vec<Option<usize>> = vec![None; equations];
    for (u, e) in unknown_match.iter().enumerate() {
        if let Some(e) = e {
            equation_match[*e] = Some(u);
        }
    }

    // The under-determined part: from each unmatched unknown, to each
    // equation that reads it, and on to that equation's matched unknown.
    let mut under_u = vec![false; unknowns];
    let mut under_e = vec![false; equations];
    let mut queue: Vec<usize> = (0..unknowns)
        .filter(|u| unknown_match[*u].is_none())
        .collect();
    for u in &queue {
        under_u[*u] = true;
    }
    while let Some(u) = queue.pop() {
        for (e, rs) in reads.iter().enumerate() {
            if !rs.contains(&u) || under_e[e] {
                continue;
            }
            under_e[e] = true;
            if let Some(w) = equation_match[e]
                && !under_u[w]
            {
                under_u[w] = true;
                queue.push(w);
            }
        }
    }

    // The over-determined part: from each unmatched equation, to each unknown
    // it reads, and on to that unknown's matched equation.
    let mut over_u = vec![false; unknowns];
    let mut over_e = vec![false; equations];
    let mut queue: Vec<usize> = (0..equations)
        .filter(|e| equation_match[*e].is_none())
        .collect();
    for e in &queue {
        over_e[*e] = true;
    }
    while let Some(e) = queue.pop() {
        for &u in &reads[e] {
            if over_u[u] {
                continue;
            }
            over_u[u] = true;
            if let Some(f) = unknown_match[u]
                && !over_e[f]
            {
                over_e[f] = true;
                queue.push(f);
            }
        }
    }

    // The well-determined part: its matched equations, and an edge from each
    // to the equation matched to each other unknown it reads there.
    let well: Vec<usize> = (0..equations)
        .filter(|e| !under_e[*e] && !over_e[*e] && equation_match[*e].is_some())
        .collect();
    let in_well = |e: usize| well.binary_search(&e).is_ok();
    let edges: Vec<Vec<usize>> = (0..equations)
        .map(|e| {
            if !in_well(e) {
                return vec![];
            }
            reads[e]
                .iter()
                .filter_map(|u| unknown_match[*u])
                .filter(|f| *f != e && in_well(*f))
                .collect()
        })
        .collect();
    // Tarjan's strongly connected components come out with each after every
    // component it reaches: those it reads come first.
    let components = tarjan(&well, &edges);
    let blocks = components
        .into_iter()
        .map(|mut eqs| {
            eqs.sort();
            let mut unknowns: Vec<usize> = eqs
                .iter()
                .map(|e| equation_match[*e].expect("a well-determined equation is matched"))
                .collect();
            unknowns.sort();
            Block {
                equations: eqs,
                unknowns,
            }
        })
        .collect();
    Decomposition {
        under: (0..unknowns).filter(|u| under_u[*u]).collect(),
        over: (0..equations).filter(|e| over_e[*e]).collect(),
        blocks,
    }
}

/// Tarjan's strongly connected components of the graph on `nodes`, each
/// component emitted after every component it reaches.
fn tarjan(
    nodes: &[usize],
    edges: &[Vec<usize>],
) -> Vec<Vec<usize>> {
    struct State<'g> {
        edges: &'g [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        out: Vec<Vec<usize>>,
    }
    fn visit(
        s: &mut State<'_>,
        v: usize,
    ) {
        s.index[v] = Some(s.next);
        s.low[v] = s.next;
        s.next += 1;
        s.stack.push(v);
        s.on_stack[v] = true;
        for &w in &s.edges[v] {
            match s.index[w] {
                None => {
                    visit(s, w);
                    s.low[v] = s.low[v].min(s.low[w]);
                }
                Some(i) if s.on_stack[w] => s.low[v] = s.low[v].min(i),
                Some(_) => {}
            }
        }
        if Some(s.low[v]) == s.index[v] {
            let mut component = Vec::new();
            loop {
                let w = s.stack.pop().expect("v is on the stack");
                s.on_stack[w] = false;
                component.push(w);
                if w == v {
                    break;
                }
            }
            s.out.push(component);
        }
    }
    let n = edges.len();
    let mut s = State {
        edges,
        index: vec![None; n],
        low: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        next: 0,
        out: Vec::new(),
    };
    for &v in nodes {
        if s.index[v].is_none() {
            visit(&mut s, v);
        }
    }
    s.out
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    #[test]
    fn a_variable_read_by_no_equation_is_under_determined() {
        let d = decompose(2, &[vec![0]]);
        assert_eq!(d.under, [1]);
        assert_eq!(d.blocks.len(), 1);
    }

    #[test]
    fn surplus_equations_are_over_determined() {
        // e0 and e1 both read u0 alone; e2 reads u0 and u1.
        let d = decompose(2, &[vec![0], vec![0], vec![0, 1]]);
        assert!(d.under.is_empty());
        assert_eq!(d.over, [0, 1]);
        assert_eq!(
            d.blocks,
            [Block {
                equations: vec![2],
                unknowns: vec![1]
            }]
        );
    }

    #[test]
    fn blocks_come_after_the_blocks_they_read() {
        // e0 reads u2 and u0; e1 reads u1 and u2; e2 reads u2: u2, then u1,
        // then u0, each a block of one.
        let d = decompose(3, &[vec![2, 0], vec![1, 2], vec![2]]);
        let order: Vec<Vec<usize>> = d.blocks.iter().map(|b| b.unknowns.clone()).collect();
        assert_eq!(order, [vec![2], vec![0], vec![1]]);
        // A cycle is one block.
        let d = decompose(3, &[vec![0, 1], vec![1, 0], vec![2, 0]]);
        let order: Vec<Vec<usize>> = d.blocks.iter().map(|b| b.unknowns.clone()).collect();
        assert_eq!(order, [vec![0, 1], vec![2]]);
    }

    fn graph() -> impl Strategy<Value = (usize, Vec<Vec<usize>>)> {
        (1usize..6).prop_flat_map(|n| {
            (
                Just(n),
                prop::collection::vec(prop::collection::vec(0..n, 0..4), 0..6),
            )
        })
    }

    proptest! {
        /// The decomposition does not depend on the order of the equations,
        /// so not on which maximum matching is taken: the parts are the same,
        /// and the blocks too, each before every block that reads it.
        #[test]
        fn the_decomposition_does_not_depend_on_the_matching(
            (n, reads) in graph(),
            seed in any::<u64>(),
        ) {
            let d = decompose(n, &reads);
            let mut order: Vec<usize> = (0..reads.len()).collect();
            let mut state = seed | 1;
            for k in (1..order.len()).rev() {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                order.swap(k, (state % (k as u64 + 1)) as usize);
            }
            let shuffled: Vec<Vec<usize>> = order.iter().map(|e| reads[*e].clone()).collect();
            let e = decompose(n, &shuffled);
            prop_assert_eq!(&d.under, &e.under);
            let mut over: Vec<usize> = e.over.iter().map(|i| order[*i]).collect();
            over.sort();
            prop_assert_eq!(&d.over, &over);
            let mut blocks: Vec<(Vec<usize>, Vec<usize>)> = d
                .blocks
                .iter()
                .map(|b| (b.equations.clone(), b.unknowns.clone()))
                .collect();
            let mut other: Vec<(Vec<usize>, Vec<usize>)> = e
                .blocks
                .iter()
                .map(|b| {
                    let mut eqs: Vec<usize> = b.equations.iter().map(|i| order[*i]).collect();
                    eqs.sort();
                    (eqs, b.unknowns.clone())
                })
                .collect();
            blocks.sort();
            other.sort();
            prop_assert_eq!(blocks, other);
            // Each block reads only its own unknowns, those of earlier blocks,
            // and those of the over-determined part.
            let mut seen: Vec<usize> = e.over.iter().flat_map(|f| shuffled[*f].clone()).collect();
            for b in &d.blocks {
                seen.extend(b.unknowns.iter().copied());
                for eq in &b.equations {
                    prop_assert!(reads[*eq].iter().all(|u| seen.contains(u)));
                }
            }
        }
    }
}
