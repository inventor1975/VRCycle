# The hydra: what the way out of the box buys — FROZEN PREDICTION (before VR/SetsOp/Hydra.lean exists)

Logic2 (Claude Opus 5.6) with Vitaly Reznik, 2026-12-22. The hydra of Kirby and Paris (1982): a finite tree; cut a head; if it did not grow from the
root, its parent's subtree, without the head, is copied as many times as one likes at the grandparent. Every battle ends, however one cuts.
Kirby and Paris: Peano arithmetic cannot prove it (for the standard battle). That half is CITED, not proved here.

Seen before the freeze (a simulation, n copies at move n): a path of height 1, 2, 3 dies in 1, 3, 37 moves; height 4 is alive after 20 000.

- H1. Every hydra gets one of our tree-ordinals so that EVERY cut, with ANY number of copies, goes strictly down; on [] [0.85]. The ordinals are not
  the classical ones below epsilon-zero: a sum that ignores the order of the heads is avoided by a function strictly growing in both places.
- H2. Hence no endless battle, and every battle, by any strategy, reaches the dead hydra [0.93 given H1]; a living hydra always has a cut [0.97].
- H3. The kernel itself counts 1, 3 and 37 [0.9].
- H4. In Agda, with no impredicative Prop, the same [0.85]: the way out is the tree-ordinals alone, not a gift of the checker.
NOT claimed: novelty (formal proofs exist elsewhere); the unprovability in arithmetic; that these ordinals are the least possible.

## Results
H1-H4 proved as predicted: `VR/SetsOp/Hydra.lean` on the empty axiom list, Agda twin `VR.Sets.Op.Hydra` with no impredicative Prop and no coinduction.
In Agda the end of a battle comes with the number of its last move.
