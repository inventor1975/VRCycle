# The continuum hypothesis for parts given by a rule — FROZEN PREDICTION (before VR/Continuum/ByRule.lean exists)

Logic2 (Claude Opus 5.6) with Vitaly Reznik, 2026-12-22. "Listed": a sequence passes through every member. "Roomy": all the branches go into the part
by an ACT: each digit of the image is read off finitely many digits, and where two choices differ, the act says where the images differ.
The proofs were sketched on paper before this freeze, so the numbers say how sure the sketch is, not a blind guess.

A part may be given by a rule in two ways: BUILT up, or CARVED out.
- R1. Built by finitely many acts (nothing, one branch, a perfect tree by a rule, two parts together): listed or roomy, earned on [] [0.95].
- R2. Built also with "infinitely many parts together": the dichotomy gives LPO [0.95], and an act that answers LPO questions gives the dichotomy
  [0.9]. So the price is LPO: exactly in Agda, where "or" is data; in Lean up to the difference between "is answered" and "a rule answers".
- R3. Carved: all branches none of whose beginnings a rule forbids (a closed part, the rule decidable). The dichotomy decides every MAZE with
  infinitely many doors at each turn: there is an endless way, or there is none [0.8]. That gives LPO [0.95] and is far above it (cited: this question
  is complete for one quantifier over all sequences).
- R4. With choice the carved dichotomy is a THEOREM (Cantor and Bendixson; Mathlib), so here ZFC is ahead of VR by credit, not by content [0.8].
- R5. For arbitrary parts: the excluded middle already proved (`ch_gives_em`), and ZFC itself decides nothing (Goedel, Cohen; cited).
EXPECTED LIMIT: whether the maze question is ENOUGH for the carved dichotomy I do not expect to settle [0.7 that it stays open here].
NOT claimed: novelty (the strength of the perfect set theorem is known in reverse mathematics).

## Results of the first round
R1-R4 proved as predicted (`VR/Continuum/ByRule.lean`, `VRClassical/Continuum/ByRule.lean`, Agda twin `VR.Continuum.ByRule`).

## Addendum, FROZEN before its proof: the maze question IS enough
I expected this to stay open. A sketch now says it does not:
- R6. An act that answers every maze gives the dichotomy for every carved part [0.85]. Together with R3 the price of the continuum hypothesis for closed
  parts is EXACTLY the maze question (exactly in Agda; in Lean up to "is answered" against "a rule answers").
Sketch: compare nodes by how long forks can be kept above them ("u can answer every fork of t": a maze question). The comparison is reflexive, transitive
and total. With no perfect tree, every branch from some node on turns to the side that keeps forks longer; so the nodes list all the branches.
