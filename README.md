# Lean formalisation of "Oligarchic versus Democratic Societies under International Anarchy"

The propositions of the paper, and the lemmas of its appendix that support them, proved in
Lean 4 with Mathlib. There is no `sorry`, and no axiom beyond the three that every Lean
development of classical mathematics uses.

**Website: <https://patrick-schaefer-econ.github.io/DemOlig/>.** It is for a reader who knows the
paper but not Lean: it shows the paper's appendix, in which every result and every proof step
opens to its Lean statement, a remark on how it is encoded and where it differs from the paper,
and its Lean proof. Start with the page
[What you need to trust](https://patrick-schaefer-econ.github.io/DemOlig/trust.html).

This is version 1.0, for the paper as of 1 December 2026. The paper, the website and the proofs
are still being revised; every version has a tag.

## Building and checking

You need Lean through [`elan`](https://github.com/leanprover/elan). The Lean toolchain
(`lean-toolchain`) and the Mathlib revision (`lakefile.toml`, `lake-manifest.json`) are fixed.
On Windows, use a folder
with a short path. From this folder:

```
lake exe cache get          # download the pre-built Mathlib (do not compile Mathlib yourself)
lake build                  # checks every proof
lake env lean Axioms.lean   # the axioms of every goal theorem
```

`lake build` must finish without errors. Every line that `Axioms.lean` prints must end in
`[propext, Classical.choice, Quot.sound]`: propositional extensionality, the axiom of choice and
the soundness of quotients.

## Contents

* `DemOlig/`: the library, one file per part of the paper. `DemOlig.lean` imports all of it.
* `Axioms.lean`: prints the axioms of every goal theorem.
* `site/`: the website. Open `site/index.html` in a browser; it needs no network.

## How to cite

Patrick Schäfer, "Oligarchic versus Democratic Societies under International Anarchy", working
paper, 2026, and its Lean formalisation, <https://patrick-schaefer-econ.github.io/DemOlig/>,
version 1.0.

## Licence

The Lean code is released under the Apache License 2.0 (`LICENSE`). The text of the paper that the
website in `site/` shows is © 2026 Patrick Schäfer, all rights reserved. The website contains
[KaTeX](https://katex.org) (MIT licence, `site/katex/LICENSE.txt`) and
[Viz.js](https://github.com/mdaines/viz-js) (MIT licence, with
[Graphviz](https://www.graphviz.org) and [Expat](https://libexpat.github.io) under their own
licences).
