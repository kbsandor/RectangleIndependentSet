# A Deterministic Polynomial-Time Approximation Scheme for Maximum-Weight Independent Set of Rectangles

Sándor Kisfaludi-Bak

- [Manuscript (PDF)](Rectangle-Dissections-19.pdf) and [LaTeX source](Rectangle-Dissections-19.tex).
- [Lean development and Lax submission](Rectangles/), including the annotated manuscript and declaration map.

The geometric dissection and approximation guarantees, and a binary running-time bound, are verified in Lean 4.33.0. The main formalized result is `Lax610153Proofs.faster_rectangle_time_of_valid` in [ClosedTheorems.lean](Rectangles/proofs/Lax610153Proofs/ClosedTheorems.lean). It gives a deterministic four-stack binary program with a (1−ε)-approximation and bit complexity n^(2^O(ε⁻¹ log(1/ε))) poly(N). Multitape Turing-machine simulation with constant overhead is a standard mathematical consequence, not a separately formalized theorem.

Both Lake builds and local Lax inspection passed on these Lean sources; 151 mapped declarations use only standard Lean axioms. The independent Lax kernel replay was interrupted without a verdict. The [declaration map](Rectangles/PaperLinks.tsv) identifies the checked Lean statements for the annotated manuscript. The direct Lax import reuses weighted-independent-set definitions from [lax-263307](https://laxarchive.org/lax-263307/), Édouard Bonnet's formalization of [Bonnet and Chang's QPTAS work](https://arxiv.org/abs/2610.16025v2).

To build the Lean source, use the pinned toolchain and run `cd Rectangles && ./check.sh`. With LaxArchive installed, run `lax build Rectangles` from the repository root.
