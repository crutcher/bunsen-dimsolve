//! Test helpers: scratch corpora on disk, and a small corpus that keeps the
//! form and passes.

use std::{
    fs,
    path::{
        Path,
        PathBuf,
    },
    sync::atomic::{
        AtomicUsize,
        Ordering,
    },
};

/// A scratch directory, removed when dropped.
pub struct Scratch(pub PathBuf);

impl Scratch {
    /// A new, empty scratch directory.
    pub fn new() -> Scratch {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "caliper-corpus-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Scratch(dir)
    }

    /// A scratch directory holding the files, each a path and its text.
    pub fn with(files: &[(String, String)]) -> Scratch {
        let s = Scratch::new();
        for (path, text) in files {
            s.write(path, text);
        }
        s
    }

    /// Writes a file, and the folders it is in.
    pub fn write(
        &self,
        path: &str,
        text: &str,
    ) {
        let path = self.0.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    /// The directory.
    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A corpus of one group, `t`, with one case, `t/tiny`, that keeps the form
/// and that this implementation passes: a parameter `k`, two instances, one
/// refused, and three tests, accepted, rejected and not run, pinned at L0.
pub fn tiny() -> Vec<(String, String)> {
    let files = [
        ("index.yaml", "title: The corpus\nentries: [t]\n"),
        ("t/index.yaml", "title: Tiny cases\nentries: [tiny]\n"),
        (
            "t/tiny/contract.yaml",
            "\
name: tiny
label: One variable
description: A variable read from a dim.
params: {k: {domain: int, ge: 1}}
for_some: {b: {domain: int, ge: 1}}
accepts: {x: [b]}
yields: {y: [[$mul, b, k]]}
",
        ),
        ("t/tiny/instances.yaml", "two: {k: 2}\nzero: {k: 0}\n"),
        ("t/tiny/normalized.yaml", "contract: {name: tiny}\n"),
        ("t/tiny/resolved.yaml", "outcome: valid\nsystem: {}\n"),
        (
            "t/tiny/compiled.yaml",
            "\
level: L0
outcome: valid
signature: {params: {k: {domain: int, ge: 1}}, rules: [], requires: []}
profiles:
  L0:
    determination:
      outcome: solvable
      cases: [{bindings: [{unknown: b, at: \"accepts.x[0]\", round: 0}], checks: []}]
    template:
      implied: []
      determinacy: []
      call: [{at: \"yields.y[0]\", membership: {domain: int, ge: 1}}]
    instances:
      two: {outcome: instantiated}
      zero: {outcome: refused, check: membership, at: $values.k, value: 0}
",
        ),
        (
            "t/tiny/tests/fits.yaml",
            "\
name: fits
label: fits
instance: two
given: {x: [3]}
resolved: {instance: two, shapes: {x: [3]}}
expect: {outcome: accepted, witness: {b: 3}, shapes: {x: [3], \"y\": [6]}}
",
        ),
        (
            "t/tiny/tests/low.yaml",
            "\
name: low
label: x[0] is no dim
instance: two
given: {x: [0]}
resolved: {instance: two, shapes: {x: [0]}}
expect:
  outcome: rejected
  failures: [{check: membership, at: \"accepts.x[0]\", value: 0}]
",
        ),
        (
            "t/tiny/tests/unrun.yaml",
            "\
name: unrun
label: unrun
instance: zero
given: {x: [3]}
resolved: {instance: zero, shapes: {x: [3]}}
",
        ),
    ];
    files
        .iter()
        .map(|(p, t)| (p.to_string(), t.to_string()))
        .collect()
}

/// `tiny()` without its tests.
pub fn untested() -> Vec<(String, String)> {
    tiny()
        .into_iter()
        .filter(|(p, _)| !p.contains("/tests/"))
        .collect()
}

/// A corpus of one group, `t`, with one case, `t/<name>`: its contract's
/// `name`, `label` and `description`, then `body`; `compiled`, its
/// `compiled.yaml`; and its tests, each a name and its file's text.
pub fn one_case(
    name: &str,
    body: &str,
    compiled: &str,
    tests: &[(&str, &str)],
) -> Vec<(String, String)> {
    let dir = format!("t/{name}");
    let mut files = vec![
        (
            "index.yaml".to_string(),
            "title: The corpus\nentries: [t]\n".to_string(),
        ),
        (
            "t/index.yaml".to_string(),
            format!("title: One case\nentries: [{name}]\n"),
        ),
        (
            format!("{dir}/contract.yaml"),
            format!("name: {name}\nlabel: A case\ndescription: A case.\n{body}"),
        ),
        (
            format!("{dir}/normalized.yaml"),
            format!("contract: {{name: {name}}}\n"),
        ),
        (
            format!("{dir}/resolved.yaml"),
            "outcome: valid\nsystem: {}\n".to_string(),
        ),
        (format!("{dir}/compiled.yaml"), compiled.to_string()),
    ];
    for (test, text) in tests {
        files.push((format!("{dir}/tests/{test}.yaml"), text.to_string()));
    }
    files
}

/// The files with one replaced, or added, or, with `None`, removed.
pub fn edit(
    mut files: Vec<(String, String)>,
    path: &str,
    text: Option<&str>,
) -> Vec<(String, String)> {
    files.retain(|(p, _)| p != path);
    if let Some(t) = text {
        files.push((path.to_string(), t.to_string()));
    }
    files
}

/// The files with a text replaced in one of them.
pub fn replace(
    files: Vec<(String, String)>,
    path: &str,
    from: &str,
    to: &str,
) -> Vec<(String, String)> {
    files
        .into_iter()
        .map(|(p, t)| {
            if p == path {
                assert!(t.contains(from), "{path} holds no `{from}`");
                let t = t.replace(from, to);
                (p, t)
            } else {
                (p, t)
            }
        })
        .collect()
}
