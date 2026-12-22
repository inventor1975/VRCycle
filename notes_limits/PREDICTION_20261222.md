# From ZTL into VR: where VR can grow, and where the honest limit is

Written by Logic2 (Claude Opus 5.6) with Vitaly Reznik, 2026-12-22. Method: a prediction with a probability, frozen in a commit on a local
branch before the proof, then the proof. The branch is published as one commit, so the freezing times cannot be checked from the public history;
they are stated, not proved. No deals: what does not go on the empty axiom list is recorded as a limit, with its reason.

## The aim
Whatever ZFC takes on credit for everything, VR proves where it is earned and shows where the credit stands.

## Frozen predictions (verbatim)
P1 Vitali. Selection from the tail classes of branches: no selector that reads finitely many digits per answer digit, on [].
   Already seen to go through in a draft (02:36), so this is NOT a blind prediction. New, blind: the act side - for every finite
   list of branches the selection exists on [] [0.6: deciding "same tail" is not available, so the honest form may need the
   classes given]; excluded middle for "same tail" gives LPO-like strength [0.7].
P2 Ordinals as well-founded trees (zero, successor, limit of a sequence), order le/lt as inductive or recursive relations:
   le reflexive and transitive, lt well-founded, sup is an upper bound and the least one, omega < omega+omega < omega*omega, on [] [0.9].
   Trichotomy for these ordinals implies LPO (or WLPO) on [] [0.8]. That is where ZFC's "any two ordinals compare" is credit.
P3 An uncountable ordinal: no sequence of countable tree-ordinals is cofinal in all of them (the limit of the sequence, plus one,
   is above every member) on [] [0.95]. So "aleph-one is not reached by a list" is earned. That aleph-one is the NEXT size is not [0.9].
P4 Cardinals. Injections both ways do not give a bijection for free: Cantor-Bernstein for all types implies excluded middle
   (Pradic and Brown, from memory). Reproduce on [] in the full form [0.35]; the decidable case (images decidable)
   gives the bijection on [] [0.6].
P5 The continuum hypothesis for branches (stated on [], 02:43). It implies some excluded middle on [] [0.75]: apply it to a part S that
   depends on a proposition P. So on [] it is not provable without credit, whatever ZFC says.
P6 Power set. The tower P^n(omega) and its union in ONE universe go through on [] in Lean (seen 02:36), and in Agda P raises the level.
   ZTL reading: is "all subsets at once" earned? Prediction: it is credit of the checker (impredicative Prop), invisible to the axiom guard.
   A checkable form: the impredicative step, as an explicit hypothesis (resizing) in Agda, gives back P at the same level [0.8].
P7 Replacement for a relation. With the witness as data it goes on []; with a bare "exists" my proof uses choice (02:38).
   Prediction: a bare functional relation cannot be turned into a rule on []; I can show only that this proof needs it, not that all do [0.9].
P8 (new, frozen before the file exists): tree-ordinals as real sets of VR, R(b) = {R(a) | a < b}: membership = order, equality of sets = same
  ordinal [0.85]; the set of ALL of them exists at level 0, in Agda too, with no power set [0.85]; no list of names covers it [0.9];
  for a list of bare sets the proof needs countable choice in Lean, not in Agda [0.8].
P9 (frozen now): Cantor-Bernstein where membership in both images is decided by a rule: a bijection on [] [0.6].
P10 CORRECTION SOUGHT: I wrote that CH costs only through the word "either". Doubt: "every part that is not listed is roomy" has no "either";
   on parts "all if P" it should still give (not not P -> P) for every P, i.e. excluded middle again [0.9]. If so my sentence was wrong.
P11 A part given by a rule of forced segments between free forks (a perfect tree by a rule) is roomy on [] [0.85], but with identity of branches
   read bit by bit: with Lean's "=" on functions the proof would need funext [0.8].
P7b Replacement for a bare functional relation <=> a set that catches all the values exists, on [] [0.9]. In Agda, where "exists" carries its
   witness, replacement for a functional relation goes with no bound at all [0.8]. So the credit is exactly the bare "exists" with no bound.

Boxes (Reznik's view: from inside a box its infinity is only potential; from outside there is its principle, finite and total):
B1 An isomorphism of the rules (pointed graphs) makes the two sets of VR identical [0.98]. The converse fails: different rules, one set
   (a loop on one vertex, a loop on two) [0.97].
B2 Any action is carried through an isomorphism of boxes, the answers agree, and the carried action is the ONLY one that agrees [0.95].
B3 The swap works both ways, and there-and-back gives the original action [0.95].
B4 "Everything is equal": every sentence of the first-order language of the actions holds in one box exactly when it holds in the other [0.9].
B5 Numbers and even numbers: n <-> 2n keeps the ordinary addition; the ordinary multiplications are not isomorphic by ANY isomorphism of the boxes
   (no unit among the even numbers); carried, 4 x 6 = 12 with unit 2, and the numbers with the even multiplication have 2 x 3 = 12 and no unit [0.95].

## Results
| | result | where |
|---|---|---|
| P1 | proved; MISSED on finite lists: the obstacle is there for two branches already; deciding "same class" gives LPO | `VR/Continuum/Vitali.lean` |
| P2, P3 | as predicted (comparing any two gives LPO); a least member of every collection gives the excluded middle | `VR/SetsOp/Ordinal.lean` |
| P4 | full Cantor-Bernstein gives the excluded middle (given only 0.35); earned where the origin of each chain is known | `VR/Continuum/Bernstein.lean` |
| P5, P10 | CH gives the excluded middle; so does its form without "either" | `VR/Continuum/Hypothesis.lean` |
| P6 | the tower of power sets lies in one universe of Lean by its impredicative `Prop`; no set has all its parts as members | `VR/SetsOp/PowerLimits.lean` |
| P7, P7b | the image of a functional relation is a set exactly when some set catches the values | `VR/SetsOp/Schemas.lean` |
| P8 | proved | `VR/SetsOp/OrdinalSet.lean` |
| P11 | proved, identity read bit by bit | `VR/Continuum/Hypothesis.lean` |
| B1-B5 | proved | `VR/SetsOp/Boxes.lean` |

## Honest limits
* P7: whether choice is necessary for a bare functional relation with no bound is not proved either way.
* P9: with images only decided, neither a proof nor a counterexample.
* Novelty is not claimed anywhere here; Cantor-Bernstein is Pradic and Brown's theorem, the boxes are transport of structure.
