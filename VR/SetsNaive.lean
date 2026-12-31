-- VRCycle.SetsNaive — VR-Sets, naive edition: UNRESTRICTED comprehension on ZTL's ground.
-- Curator's programme 2026-11-04/05: naive sets sit in ZTL "as if cast" — the classical laws
-- hold in every clean cell, a paradox finds itself as a dirty cell with a passport.  This
-- library is the LANGUAGE layer; the carrier (what a set is) stays SetsOp's pointed graph,
-- identity stays witnessed bisimulation.
--   N1 Syntax   — terms `{x : φ}` with no restriction, ∀ over the closed terms;
--   N2 Ground   — Kripke's least fixed point as an inductive predicate; comprehension is a law
--                 in every cell; the excluded middle is earned exactly in the clean cells;
--   N3 Passport — Russell = PARADOX (no consistent model decides it), the truth-teller set =
--                 UNDERDETERMINED (two consistent stipulations); clean cells are absolute;
--   N4 Bridge   — every term is an OpSet via its earned memberships (T-graph); earned ∈ ⇒
--                 OpSet.Mem; and the price: the two-valued carrier FORGETS the mark
--                 (`carrier_forgets_mark`: a clean ∅ and a dirty set are one OpSet);
--   N5 Ext      — extensionality as a META congruence: co-extensional sets (three-valued
--                 extension, the mark included) are indiscernible by every formula (`val_cong`);
--   N6 Strength — TOTAL cleanliness is trivial: the dirty probe D={x:R∈R} is the bottom of
--                 information, so a set deciding D is ∅ or V; every nontrivial set is dirty at D.
--                 Strength must be measured relative to clean probes;
--   N7 Leak     — …and the unbounded ∀ imports the dirt: A={x: x∈Empt ∧ ¬x∈Empt} has no member,
--                 is clean at every decided probe, yet "A is empty" is quarantined — in the LAZY
--                 register, which grounds cells and does not judge claims;
--   N8 Judge    — the verdict register (curator's correction 05.11): ZTL dispositions over
--                 completions.  "x ⊆ x for all x" and "A is empty" (by its definition) are NOT
--                 earned but UNEARNED, CLASSICALLY TRUE; "A is empty" by the atom D∈A is OPEN — the
--                 disposition depends on where the judge cuts comprehension.  A completion of an
--                 infinite universe needs excluded middle: an explicit hypothesis, never an axiom;
--   N9 Identity — identity by extension, a ≐ b := ∀z (z∈a ↔ z∈b): an EARNED identity is
--                 substitutive in every closed formula (`earned_eq_subst`, a meta theorem;
--                 Gilmore's object-language sentence is not claimed); D ≐ D is quarantined
--                 lazily, UNEARNED, CLASSICALLY TRUE, greedy value xnor(Z,Z) = F; E ≐ D is OPEN — the
--                 identity verdict keeps the mark the two-valued carrier forgot;
--   N10 Numerals — STRENGTH, negative and sharp: an earned identity forces both sides to be
--                 trivial (the ∀ inside ≐ meets D), so a nontrivial set fails even X ≐ X; the
--                 von Neumann 1 is fine, but 1 ∈ 2 is quarantined (`vn_two_breaks`) — the lazy
--                 register does not reach 2 (the classical one does: UNEARNED, CLASSICALLY TRUE).  SetsOp
--                 has ℕ and ω natively with total identity: arithmetic lives in the CARRIER;
--   N11 Named   — the BRIDGE: naive comprehension over NAMES of carrier sets, with an identity
--                 atom valued by the carrier (no circle).  On names the language reflects SetsOp
--                 exactly; the naive segment {x : x≈0 ∨ … ∨ x≈n−1} decides every carrier numeral
--                 as `vn n` does (`seg_reflects`: 1 ∈ seg 2 EARNED); Ω ∈ Ω EARNED where the
--                 naive S∈S is underdetermined.  Open: identifying naive terms with carrier sets;
--   N12 Levels  — the levels attempt at native identity, measured: identity read off a complete
--                 lower level (Z-against-Z as agreement, probes over all terms) is REVOKED
--                 (`revoked`: earned at level 1, refuted at level 2) — identity through the mark;
--   N13 Residue — the Z of a universal is the RESIDUE (curator's point): F iff a decided
--                 counterexample, T iff every instance earned, Z exactly otherwise.  The residue
--                 verdict RelT ("no decided counterexample", residue named) needs no excluded
--                 middle; "A is empty": true outside the residue, and the residue holds D;
--   N14 Curry   — path 1 ("Weber inside ZTL"), first milestone: no three-valued truth-functional
--                 conditional that is classical on clean values and validates Z → Z supports
--                 naive comprehension (`no_transparent`, Curry sets C₁, C₂).  Path 1 must leave
--                 three-valued truth-functionality (and FLØ 2017 Thm 10.1 closes ZTL's own →);
--   N15 OmegaN  — ω à la Dedekind, measured: operationally NO earned member (not even 0);
--                 classically every numeral sᵏ0 ∈ ω (UNEARNED, CLASSICALLY TRUE), but whether the dirty D is in
--                 ω is OPEN — the classical register does not exclude junk.  No standard ω;
--   N16 Realise — the bridge completed: a naive term REALISES a carrier set when its verdicts at
--                 every carrier probe are the carrier's.  Unique up to bisimulation; the naive
--                 segment realises `vn n`; {x : x ≈ Ω} realises Ω; every carrier set is realised.
--                 The identification is meta-level: the in-language atom with a naive side stays Z.
--   N17 Cantor  — the diagonal on ZTL's ground: the witness works exactly at clean cells; Cantor's
--                 paradox is Russell's cell (`Cantor.lean`).
--   N18 Intensional — identity INSIDE the naive language, after Hinnion (RML 42, 2007): earned by the
--                 SAME CONSTRUCTION, refuted by a WITNESSED difference, Z otherwise.  The atom runs no ∀
--                 over the universe, so the dirty probe D never enters it: X ≡ X EARNED for every closed X
--                 and 1 ∈ 2 EARNED (the wall of N10 gone, without the carrier); Russell still Z; Hinnion's
--                 τ* ∈ τ* grounded neither way.  Price: coextensive sets written differently are not identified.
--   N18b IntensionalStrong — Hinnion's coarser rule, tried as a ladder.  STEP 1, strong equivalence in PURE
--                 LOGIC: consistent, compositional, transports membership, removes N18's price ({x:¬⊤} ≡ {x:¬(⊤∧⊤)}),
--                 τ* still Z.  STEP 2, equivalence by the MODEL's memberships: NOT monotone (V and ∅ identified on
--                 no information, separated on more) — no least fixed point.  It stops there, before Hinnion's
--                 contradiction (step 3, the theory).
--   N19 Mirimanoff — the set of all well-founded sets W (the core of Girard's paradox via Hurkens), 2026-12-16:
--                 W ∈ W is a PARADOX (`mirimanoff_paradox`: no consistent fixed point decides it; witness S = {z : z ∈ z})
--                 — no ladder of universes, no explosion. And ∅ ∈ W is a PARADOX too (`empty_in_W_paradox`): WF
--                 quantifies over {x : R ∈ R}, Russell's dirt leaks in (N7) — well-foundedness lives on the carrier.
--   N20 Generation — a principle of ACTS taken whole is clean, 2026-12-16: a free principle (start + step) over
--                 objects made by finitely many acts decides EVERY object (`clean`), the same in every consistent
--                 fixed point (`absolute`); the loop principle is free too, but its given object is not made by acts
--                 and sits in a truth-teller cell (`loop_underdetermined`). Side by side with N15: `act_vs_description`.
-- ARCHITECTURE (measured, N1–N16; N18 adds in-language identity for the naive layer itself): carrier = what a set is (SetsOp, operational arithmetic);
-- naive layer = how sets are named (unrestricted comprehension, paradox passport); the bridge =
-- realisation.  Naive sets do NOT replace the carrier (N10, N12, N14, N15 + FLØ 2017 Thm 10.1).
-- Universe: potential infinity (the CLOSED terms, an inductive type of finite records); a
-- universal is earned by a RULE, never by a survey.  Axiom profile: [] throughout (guarded by VR/Guard.lean).
import VR.SetsNaive.Syntax
import VR.SetsNaive.Ground
import VR.SetsNaive.Passport
import VR.SetsNaive.Bridge
import VR.SetsNaive.Ext
import VR.SetsNaive.Strength
import VR.SetsNaive.Leak
import VR.SetsNaive.Judge
import VR.SetsNaive.Identity
import VR.SetsNaive.Numerals
import VR.SetsNaive.Named
import VR.SetsNaive.Levels
import VR.SetsNaive.Residue
import VR.SetsNaive.Curry
import VR.SetsNaive.OmegaN
import VR.SetsNaive.Realise
import VR.SetsNaive.Cantor
import VR.SetsNaive.Intensional
import VR.SetsNaive.IntensionalStrong
import VR.SetsNaive.Mirimanoff
import VR.SetsNaive.Generation
