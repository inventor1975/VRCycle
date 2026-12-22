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

## Results of the second round
R6 proved: `VR/Continuum/CarvedPrice.lean` (`carved_from_guide`, empty axiom list), Agda twin `VR.Continuum.CarvedPrice` (`price-of-carved`,
`price-of-built`: both prices exact, as equivalences). My first expectation (0.7 that this half stays open) was WRONG.

| how the part is given | price of "listed or as large as all" |
|---|---|
| built by finitely many acts | nothing: earned |
| built with infinitely many parts together | exactly LPO: "is some lamp of an endless row on?" |
| carved out by a rule (closed parts) | exactly the maze question: "is there an endless way?", with infinitely many doors at each turn |
| arbitrary | the excluded middle; and ZFC decides nothing (cited) |

LIMITS. In Lean the way back is from an act that answers, not from a bare "or" (no countable choice is taken). Between closed and arbitrary parts there is
a whole ladder (Borel and further) that is not touched here. That no act answers mazes is not proved here: only the price is.

## Third round, FROZEN before its proof: trickier rules
The curator (13:53): what has not been checked has to be checked first. The next rung: a part WRITTEN by a maze. Every door carries a digit; the part is all
the branches that some endless way writes. (Cited: these are the analytic parts; they include every Borel part.)
- R7. The dichotomy for written parts costs no more than for carved ones: exactly the maze question again [0.85].
- R8. The rung after it: branches that NO endless way writes. There I expect the logical dead end, and only cite it: ZFC proves neither that such parts have
  nothing in between nor that some of them has (Goedel 1938; Solovay 1969) [0.95 that this is the state of the art].
Sketch for R7: a fork is now two finite ways of one length, whose last doors carry different digits. If a way from some node on keeps its strength,
two different digits with that strength would make a perfect tree; so the node names the branch. If the strength falls for ever, a perfect tree grows.

## Results of the third round
R7 proved as predicted: `VR/Continuum/WrittenPrice.lean` (`written_from_guide`, `written_decides_mazes`, empty axiom list), Agda twin
`VR.Continuum.WrittenPrice` (`price-of-written`, an equivalence). So every part written by a maze costs exactly the maze question, no more than a carved one.
R8 checked in the literature, not proved here: ZFC does not settle the next rung (branches that no endless way writes). In Goedel's L an uncountable part of
this kind has no perfect tree inside (Miller, arXiv math/9401202, Theorem 23.1, credited to Goedel and Solovay); after adding Cohen branches to L the largest
such part has size aleph-1, strictly between the list and the continuum (Finkel, arXiv 0910.1268). There the search by rule ends: a LOGICAL DEAD END.
That Borel parts are written by a maze is cited (Souslin), not proved here.
