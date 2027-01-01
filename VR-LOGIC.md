# VR-LOGIC.md

**Purpose.** A logic-led map of the VR programme: what follows by logic (and is
machine-checked, with its axiom cost stated), and what is open — where there is no
certainty yet. Not a catalogue of ambitions, not a pitch, not a uniqueness claim. The
single criterion is **logic**: if something is wrong, it is unacceptable. The starting
point is clean — **no ontology of substance** (being is relocated into doing; see the
Foundation note below) — and the discipline is not to stumble. Where we arrive,
and where those who come after arrive, is the open question; the compass is logic alone.

**Author**: Vitaly Reznik. **Implementation partner**: Claude (Opus 4.x), Variant A.
**Supersedes**: `VR-UNIQUENESS.md` (26 May 2026 — recorded earlier goals and ambitions;
those are set aside). **This file**: facts drawn from the Lean sources and their
`#print axioms` audits, not from narrative.

---

## 0. The two things this file tracks

1. **Established by logic** — claims with a machine-checked proof and a known axiom
   profile. If contested, point to the Lean object and its audit.
2. **Open** — questions where there is genuinely no certainty yet. Marked as such, with
   what would settle them. Honesty here is the counterweight to overclaim.

Recognition discipline applies: an "established" item demoted to "open" or removed if the
code says otherwise; an "open" item promoted only when the code earns it. The code is the
arbiter — narrative (README, blueprint) summarises it but does not override it.

---

## 1. Established by logic (machine-checked)

> **2026-09-12 — the bar is the empty axiom list.** Curator: an axiom is a thing posited, VR is
> acts; where the cycle cannot reach `[]` that is a *declared limit of operationalism*, named, not
> accommodated. Measured with `Meta/DependsOn.lean` (`#axiom_census`, `#axiom_offenders_all`,
> `#axiom_frontier`): modules with no axiom at all 20 → 43 of 107 after eight waves (see
> `CHANGELOG.md`). What was removed was never mathematics — auto-generated `injEq` lemmas,
> `simp`/`omega`/`ring` proof terms, core list and division lemmas — and the central conservativity
> theorems (propositional, first-order, **comprehension**), the operational continuum's Cantor /
> bar-soundness / continuity / dependent-choice theorems, the stage court of `ZTL.Stages`, the
> operational topology's describability apparatus (`Operational`, `Compact`, `Continuous`) and the
> ring laws of ℤ_VR in their witnessed form (`Numbers/IntegersOp.lean`: `IntExpr` up to `intEq`, no
> quotient) and the binary Tychonoff theorem (`tychonoff_binary`, with its whole `prodF` apparatus)
> now stand on `[]`. Tier figures quoted further down in this file for those modules predate the
> sweep. **Three kinds of axiom in Lean, three verdicts** (curator, 2026-09-12: "in VR's philosophy
> there are no axioms; they exist only in Lean — some can be walked around, some with difficulty,
> some are wired in so deep that this is the limit"):
> 1. *Walked around* — everything above: `injEq`, `simp`/`omega`/`ring`/`decide`/`ac_rfl` proof
>    terms, core list, membership and division lemmas, `Set.ext` where only monotonicity was needed,
>    `rw` with an `Iff`. Never mathematics; replaced by structural recursion and `show`/`rw`/`cases`.
> 2. *Walkable, not yet walked* — the `Quotient` carriers `Qop`/`Real`. **Measured:** dropping the
>    quotient would remove only `Quot.sound`, because `PreQ`/`Pre` were built over Mathlib's `ℤ`,
>    whose core lemmas (`Int.add_comm`, `Int.mul_comm`, …) themselves carry `propext`. This is a
>    *cost*, not a limit; it must not be filed under 3. Precedent: VR-SetsOp paid it once ("the cost
>    of the quotient"). **Paid for the number floor on 2026-09-12 (integrity programme, step 1):**
>    ℤ_VR/ℚ_VR/ℂ_op/ℝ_op are witnessed layers over `VR.lean`'s numbers, on `[]`
>    (`Numbers/{IntegersOp,IntegersOrd,RationalsOp,RealsOp}.lean`, `GaussE`), and `Qop`/`GaussQ`/
>    `Real` are quotient bridges on `[Quot.sound]` for Mathlib-style consumers; `Pre.ofBranch` (a
>    branch's point as a Cauchy sequence) on `[]`. Instruments: `csr_ring`/`cr_ring`/`cr_linarith`
>    (`Meta/CSRNorm.lean`), all on `[]`; the order/apartness/inverse of ℝ_op (`rinvPos`, termwise
>    `qinv'`) also on `[]`. **Steps 2–3 (same day):** the set floor is `SetsOp`/`ZTL`
>    (`Sets/` = ZFC bridge), and VR-Forms' operational register is `OpSet`: `isRealisable`, π,
>    the transit pattern and the substrate thesis on `[]`; ⌜AFA⌝ realised in `OpSet` while its
>    ZFC reading is refuted in `PSet` (`afa_two_registers`) — the ZFA boundary is a boundary of
>    groundedness (a mode), not of operationality. **Steps 4–5 (same day):** step 4 — the
>    operational topology tower (`FormalTopology` … `Tychonoff`) is on `[]`; cover families are
>    predicates `S → Prop` (no extensionality used); `Topology/Bridge` is the Mathlib FRAME bridge
>    (`Set.ext`, `Order.Frame.ofMinimalAxioms`) — kind 3, named in its header. Step 5 — the
>    apparatus' reference track has a witnessed Mode A (`IsModeAOpW`, `Apparatus/Composition` §2b):
>    endomorphism + congruence certificate, identity `id`, laws pointwise up to `≈`, all on `[]`;
>    the three `Quotient` theorems remain as the quotient bridge (`[Quot.sound]`). The reverse
>    bridge (from `Q → Quotient s` back to a witnessed map) needs `Quotient.out` — the T→O absence
>    in miniature; not provided. The programme 1→5 is complete. **The perimeter (same day):** the repository
>    is now two Lake libraries — `VR` (directory `VR/`, root `VR.lean`; the formal system is
>    `VR/Arithmetic.lean`) = VR proper, `VRClassical` = the classical register and
>    the bridges (everything stated about Mathlib objects or lifted to `Quotient`). The core is
>    guarded at build time (`VR/Guard.lean`, `#assert_axiom_free_library`): any declaration of
>    any `VR.*` module carrying `propext`, `Quot.sound`, `Classical.choice` or `sorryAx` fails
>    the build. Measured 2026-09-13: 1555 declarations, all on `[]` (**2026-10-30 correction:** that
>    guard skipped internal/private constants and anything mentioning a `Lean.*` name; among the
>    skipped were `IntExpr.mk.injEq` `[propext]` and two private Q1 test instances in
>    `Apparatus/Reference` `[Quot.sound]` — both walked around (kind 1: `genInjectivity false` +
>    a hand `IntExpr.mk_eq_iff`; `rfl` on `Unit` classes). The guard now checks EVERY constant and
>    exempts only tool code — the tactic/elaborator metaprograms of `Meta/CSRNorm` and
>    `Meta/DependsOn` and the `⌜·⌝` macro, which carry the `Lean` meta library's axioms but put none
>    into the proof terms they build — naming each exempt definition in its output: 2623 constants
>    on `[]`, 73 tool constants exempt. "Instruments … all on `[]`" above means the instruments'
>    *mathematics* and the proof terms they emit, not the metaprograms themselves); and since 2026-09-13 the core
>    imports NOTHING but Lean itself — no Mathlib (`VR/Prelude/` supplies `Set`, `Nat.find`, `∃!` on `[]`). So "VR is formalised in Lean 4
>    with an empty axiom list" is a build invariant of the `VR` library; "without axioms" means
>    without Lean's three declared axioms — Lean's type theory is the checker, not an axiom of VR.
> 3. *Wired in — the limit* — statements about Mathlib's own objects: `ZFSet` (VR-Sets, VR-Forms
>    realisability), `AddSubgroup` (Algebra), `Finset` (Transit), `Set.ext` in the bridge theorems,
>    and the isomorphisms with Mathlib's `ℤ`/`ℚ`/`ℝ` (`Rat.add` itself carries `Classical.choice`).
>    Named as such; not accommodated.

Axiom tiers used below (mathlib/Lean): `[]` axiom-free · `[Quot.sound]` · `[propext,
Quot.sound]` (the cycle's constructive ceiling) · `[propext, Classical.choice, Quot.sound]`
(full classical ceiling). The tier is a property of the *construction*, stated per object.
*(2026-10-30 note: since the 2026-09-12 sweep every constant of the `VR` library is on `[]`,
build-guarded; the three higher tiers now occur only in `VRClassical`. Where a figure below for a
`VR/` object was changed, the old one is kept in brackets with its date.)*

**Build status (verified in code, 2026-10-30).** There is no `VRCycle.lean` root any more (it
aggregated the twelve modules of the pre-2026-09-12 layout). The package builds two Lake libraries:
`VR` (root `VR.lean`: `Arithmetic`, `Numbers`, `Forms`, `Apparatus`, `Topology`, `Continuum`,
`SetsOp`, `ZTL`, and `Guard`, which runs the axiom guard) and `VRClassical` (root
`VRClassical.lean`: `Numbers`, `Sets`, `SetsZFA`, `Algebra`, `Audit`, `Brouwer`, `Transit`,
`Continuum`, `Forms`, `Topology`, `Apparatus`, `Meta`). Continuum is split: the operational core
in `VR/Continuum/`, the quotient bridges (`Qop`, `GaussQ`, `Real`, `Spectrum`) and the classical
boundary in `VRClassical/Continuum/`; Brouwer is `VRClassical/Brouwer/`. Both are imported and
built. The whole cycle is **`sorry`-free** except (a) one intentional teaching skeleton,
`VRClassical/Examples/E04_ModeBSkeleton` (a documented `sorryAx` warning), and (b)
`VRClassical/Topology/_attic/` — historical, **not** imported, not built.

### Foundation — the formal system (`VR.lean`)

- **Two primitives, no axioms of its own, no ontology of substance.** Primitives `{∅, t}`
  — v1.1.1 removed the propositional `→` (and A1, A2, the F/∅ logical register); VR is now
  pure arithmetic on `{∅, t}`, generating no logic of its own. In Lean `VRObj` is the
  inductive type with constructors `base` (∅, a
  **nullary operation** — the 0-ary term-former) and `succ` (t). The source states it
  directly: *"No ontology is ascribed. ∅ is not a thing that is empty… every VR object is a
  TERM over the signature {base, succ, ∈, →} — there are ONLY operations."* The earlier
  labels ("Leibnizian void", "Spencer-Brown mark") are dropped as still ontological.
  **Scope of "no ontology" (the correction).** This is **no *substance* ontology** — no
  object that *is*; being is relocated into doing. It is **not** the claim that VR ascribes
  no ontology *at all*: the operational / set layer carries genuine commitments — global
  `∈` (an Aczel-style member family), potentialist infinity, relational identity — which are
  *tracked* (register + axiom tiers), not denied. The bare slogan "the cycle ascribes no
  ontology" (as it stands in the published *Numbers* v1.1.0 and *Forms* v1.0.2 preprints)
  overshoots and reads, at face value, as a blanket denial that collides with VR-Sets'
  global `∈`; the accurate claim is **being relocated into doing, remaining commitments
  audited**. Cf. the good scoped form already in *VR-Apparatus* (§: "formal register —
  syntactic descriptions *without ontological commitment*"), which correctly localises the
  disclaimer to the formal register alone.
- **What 0 is, and what 1 is.** `0 = ∅ = base` is the nullary operation itself — the act
  taking no operands, the only act available before any succession (not "nothing", not a
  thing). `1 = t(∅) = succ base` is the unique result of the unique operation on that base.
  Each `n = tⁿ(∅)` is the trace of `n` applications. No arbitrary encoding choice (contrast
  von Neumann 1 = {∅} vs Zermelo 1 = {{∅}} as conventions). `O_zero`, `O_one`, all `rfl`.
- **The named principles are theorems, not axioms (A1/A2 gone).** `A3` (succession: `x ∈ t(x)`,
  `x ⊆ t(x)`) is proved from `mem` (`A3_mem_self`, `A3_subset_succ`); `A4` (induction) is the
  recursor of the inductive type (`A4_induction`) — what first-order exposition postulates,
  type formation absorbs. `A1`, `A2` (which governed the removed propositional layer) no longer
  exist. So VR has **no axioms of its own**.
- **VR generates no logic of its own (v1.1.1).** The earlier propositional layer — `VRBool`,
  `{F, →}` functional completeness, `vnot/vor/vand/viff` with `rfl` truth tables — was
  **removed**: a finite truth-function algebra used by no theorem (arithmetic, not logic). The
  logic VR *reasons with* (`∀`, `→`, `↔`, induction, Leibnizian equality) is **metatheoretic**.
  Leibnizian equality `vrEq x y := ∀ p, p x ↔ p y` is defined, not primitive.
- **∈-acyclicity is structural.** `not_mem_self` and `succ_ne_self` proved by structural
  induction on the inductive type — **no measure / no finiteness theorem** needed.
- **VR ≡ PA, as a constructive isomorphism.** `Theorem_11_VR_PA : VR_PA_iso` — an explicit
  `Nat ≃ VRObj` (`O`/`O_inv`) preserving 0, succ, +, ×, ^. The metatheoretic equivalence of
  Part II is realised as a concrete object: the same arithmetical statements are true of both. (Corrected 2027-01-01: relative
  consistency does not follow from an isomorphism of two Lean types, and is not claimed.) Note: T1–T4 (commutativity etc.) are **not** premises of the isomorphism — it rests
  on the shape of the recursions, not the algebraic identities.
- **Axiom cost.** The entire formal system is **axiom-free `[]`** (no `propext`,
  `Classical.choice`, or `Quot.sound`).

### Numbers, sets, methodology, applications (summary; per-object audits in code)

- **VR-Numbers** — ℤ, ℚ, ℝ, ℂ as operational superstructures over VR-ℕ, each proved
  **isomorphic to the corresponding mathlib type** (`Theorem_IV_7 : ℝ_VR ≅ ℝ`, etc.).
  Because the isomorphism reads mathlib's ordered-field substrate, these are Tier-3 by
  necessity (see §1 "construction-relativity of the floor"). **Important**: `ℝ_VR ≅ ℝ` is
  the *full* classical real line (uncountable) — it is **not** the operational `Real` of §1
  Continuum, and not "countable". The two are distinct objects (see Open Questions).
- **VR-Sets** — built on mathlib `ZFSet` (`OSet := ZFSet`). The nine ZFC axioms hold as
  wrappers (Tier-3 through `ZFSet`). `∈` is read as **reference by name**, not containment.
  The ZFA boundary results (`quineAtom_impossible`, `AFA_Refuted`) are the only
  **axiom-free** objects there — a type-theoretic fact (`PSet` is inductive), not an axiom.
- **VR-Sets-ZFA** — **AFA proved as a theorem** (`AFA_in_OSetZFA`) via the final-coalgebra
  property of a coinductive `CoPSet` (mathlib `PFunctor.M`); not postulated. Quine atom
  machine-verified. Mostly `[propext, Classical.choice, Quot.sound]`; `CoPSet.mk`/`.corec`
  axiom-free.
- **VR-Forms** — two registers (operational L₀ / formal L₁) and the transit pattern as a
  shallow embedding. **The central conservativity result (Theorem III.1) is now FORMALISED**
  (2026-06-06, `Forms/Conservativity.lean` + `Forms/ConservativityFOL.lean`): a deep embedding
  via relative interpretation. Propositional floor, then FOL with terms (de Bruijn variables,
  constants, n-ary function symbols) and n-ary operational predicates; classical Hilbert
  `Provable` (K/S/Peirce/MP, ∀-elim, ∀-distribution, generalization); the π-translation, with
  `piTr_subst` (π commutes with substitution — kept trivial by 0-ary formal atoms + closed `tr`,
  avoiding de-Bruijn substitution-composition); and `conservativity`. A concrete VR instance
  (∅, ∈, succ, `⌜∅⌝` ↦ `∀x ¬(x∈∅)`) with `conservativity_empty_concrete` discharging the
  hypothesis end-to-end. All on `[]` (2026-10-30 note; was `[propext]`, instances `[propext,
  Quot.sound]`, before the 2026-09-12 sweep),
  self-contained, lint-clean. **Boundaries (documented, by choice):** `gen` is stated without
  the eigenvariable side-condition (a refinement for matching standard FOL soundness; not needed
  for the syntactic π-transport that conservativity is); the VR instance covers ∅ (richer ω etc.
  marginal). `[]` for the shallow predicates (2026-10-30 note; was `[propext, Quot.sound]`
  over `ZFSet`, before they moved to `OpSet` on 2026-09-12).
  **Extraction: one direction by theorem.** `translate_implies_realisable : ∀ t, translate_pi
  t → isRealisable t` holds — from a specific operational fact (witness in hand) one obtains
  the formal term's realisability (**O→T**: operational ⟶ formal). (**Corrected 2027-01-01.** This
  entry said that the converse fails and called the asymmetry machine-checked. It is not: over the closed list of
  `isRealisable` the converse holds as well, `realisable_iff_translate`, `[]`, since the four named sets are already in hand.)
  That an existential as such yields no witness, *no Skolemisation across the existential*, is a remark about extraction in
  general (**T→O** has no mechanism); no theorem here states it. This is the
  logical core of register inheritance: an existential asserts a correlate exists but yields
  no witness. **Scope of the asymmetry (2026-09-12, corrected):** it is not absolute. Proof
  mining (Kohlenbach) extracts moduli from classical proofs of Π₂ statements — uniqueness
  theorems above all — and that *is* a T→O mechanism for that class. The asymmetry holds
  exactly where finding **TR-R1** (`T_FINDINGS_TRANSIT.md`) locates it: where the formal
  step is a *selection with no rule* — a representative under `Classical.choice`, a limit of
  a subsequence pulled from a bounded family. There nothing is exhibited, so nothing can be
  mined. Stated in that form the asymmetry is a boundary with a shape, not a slogan.
- **VR-Apparatus** — the methodology made explicit as Lean typeclasses: two operationality
  modes (`PredicateOperationality`, `ReferenceOperationality`), two transit modes (Mode A =
  closure by `rfl`; Mode B = classical op + `Factorisable` witness), `InterApparatusMorphism`.
  Reused unchanged in algebra. Four axiom tiers exhibited.
- **VR-Audit** — operational Hahn-Banach for Hilbert spaces via Riesz
  (`HahnBanachOperational_Hilbert`). `Classical.choice` is **expected and accepted** (Zorn);
  the point is preservation of operationality across the classical step, not its avoidance.
- **VR-Algebra** — apparatus across additive groups, rings, fields, modules; both modes
  exercised. Confirms apparatus transfers (Finding A3: zero modification).
- **VR-Topology** — point-free binary Tychonoff (`tychonoff_binary`) reached
  **`[propext, Quot.sound]` — choice-free** at v1.0.0, and stands on **`[]`** since the 2026-09-12
  sweep (2026-10-30 note). This is the product of TWO spaces, with decidability hypotheses; the equivalence of Tychonoff's
  theorem with AC concerns arbitrary products, and the binary case needs no choice in ZF either.
- **VR-Transit** — transit conservativity exhibited + a bounded-witness library
  (`finiteGen_provides_factorisable` axiom-free; `finiteSpan_provides_factorisable`
  `[propext, Quot.sound]`).
- **VR-Brouwer** — Brouwer's fixed-point theorem via Sperner's lemma:
  `brouwer_stdSimplex_all` (simplex of any dimension), `brouwer_compact_convex` (any
  compact convex K ⊂ ℝⁿ). mathlib-bound (not VR-foundational), with a machine-checked
  differential witness (`Meta/DependsOn`): the constructive layer is free of
  `tendsto_subseq`, the classical layer depends. The cycle's largest module by object count.

### Operational continuum (`Continuum/`, exploratory — not a published work, no DOI)

Built **after Brouwer (Path 1)**, every object kept **below the `Classical.choice` floor**
(over pure ℤ; never through mathlib ℚ/ℝ, which are entirely Tier-3 — Finding CONT-7: even
`(2:ℚ)+3` pulls choice). All objects of `VR/Continuum/` are on **`[]`** (2026-10-30 note: this
line said `[propext, Quot.sound]` — the 2026-06 figure; the 2026-09-12 sweep took the core to `[]`,
the guard enforces it; the quotient bridges `Qop`/`GaussQ`/`Real` and `not_continuity` are in
`VRClassical/Continuum/` and keep their own tiers).

- **The diagonal, with a different character.** `branches_not_enumerable` is an
  **unconditional Cantor diagonal**, on `[]` (2026-06: `[propext]`): the branch space (`ℕ → Bool`,
  the *becoming* register) is non-enumerable. The diagonal does **not** "fail" in VR — its
  *meaning* changes. `no_node_surjection`: the countable *operational* register (performed
  nodes `List Bool`) cannot surject onto branches. So the diagonal witnesses **the
  inexhaustibility of becoming by the countable performed** — a cut between *done* and
  *becoming*, not the selection of an element from a completed uncountable totality (as the
  Power-Set diagonal does in ZF). Reinterpreted, not removed. **Consolidated** as the citable
  `operational_cantor` (`Continuum/Cantor.lean`, `[]` — 2026-06: `[propext, Quot.sound]`, machine-checked):
  *done countable* (`operational_register_countable`, witness `decodeNode`) ∧ *becoming
  non-enumerable* ∧ *done cannot exhaust becoming* — the three registers of the diagonal in one
  statement. **Bridge to ℘(ℕ):** `powerset_diagonal` (`Continuum/Cantor.lean`, `[]` — 2026-06: `[propext]`,
  choice-free) — the DECIDABLE subsets of ℕ (characteristic functions `ℕ→Bool`; if these were all subsets, excluded middle would follow) are non-enumerable AND every
  enumerable (describable) family of subsets misses its own diagonal. The diagonal itself is given by an explicit rule,
  `!(e n n)`, describable from `e`: what is missing is a list of them all, not a description of the one that escapes.
- **Three registers, machine-checked.** operational (performed node `List Bool`, countable) /
  becoming (lawless branch `ℕ → Bool`, non-enumerable) / formal (actual infinity as a label).
  Brouwerian continuity (WC-N) and the fan theorem are carried **only as `Prop`-hypotheses,
  never adopted** — adopting them over classical mathlib is inconsistent (`Continuity` is
  classically FALSE: `not_continuity`). But `Continuity` holds **operationally**, choice-free,
  for finite-information functionals (`continuity_of_nbhd`, Stage C). So the two-register
  thesis is machine-checked on a genuinely Brouwerian principle: FALSE formally, TRUE
  operationally.
- **Choice, read operationally (`Continuum/Choice.lean`).** **A given rule determines a branch,
  choice-free (this is recursion, not the textbook DC):** `operational_dependent_choice` (`[]`; 2026-06: `[propext]`) — a history-dependent rule
  `f : List Bool → Bool` determines a branch `α n = f (α.take n)` by recursion (choice is
  available because there is a *rule*). Bundled with operational continuity as
  `operational_choice_available` (`[]`; 2026-06: `[propext, Quot.sound]`). The picture: **DC**
  (by rule) and **WC-N** (`Continuity` two-register) are operational; **full AC** (selection
  over an uncountable family with no rule) is a formal-register label with no operational
  correlate; **AC+AD→⊥** is a T→T phenomenon (ADDENDUM, §2) that never returns through the
  operational floor. Only the first two are machine objects; full AC and AC+AD are essay
  (cited, not coded).
- **Number spectrum ℤ→ℚ→ℂ→ℝ, below the floor.** `Qop` (operational ℚ): CommRing,
  DecidableEq, full trichotomy, **total** reciprocal — the decidable pole. `GaussQ`
  (operational ℂ): same, total reciprocal. `Real` (operational ℝ): **Bishop reals over ℤ**
  (dyadic asymptotic-Cauchy), full choice-free CommRing, `zero_ne_one`, reciprocal
  **witnessed by apartness** (not total — Markov). `Real ≠` classical ℝ (no trichotomy,
  located-only sup).
- **Construction-relativity of the floor (the real deliverable).** Two rationals, by
  necessity: `ℚ_VR` (Numbers, proved ≅ mathlib ℚ → Tier-3) vs `Qop` (choice-free, makes **no**
  isomorphism claim in the core). An isomorphism with mathlib's ℚ costs the axioms of mathlib's ℚ (its `Rat.add` already uses
  choice), so it belongs to a separate bridge, as was done for ℤ; no theorem here says such a bridge cannot exist. The
  floor is a property of **construction, not of the object** — exhibited concretely, build-time.
- **"Doing, not being", machine-checked (`Meta/DoingNotBeing.lean`).** Operationality is
  **total on being** (`being_total_int`; cycle-wide `Forms.operational_total` — the element
  predicate is constant `True`, discriminates nothing) and **split on doing**: the *same*
  proposition has a choice-free proof (`trans_doing`, omega) and a choice-dependent one
  (`trans_being_via_choice`, `le_trans`). The split is **decidable and universal** —
  `Meta/DependsOn` computes it and gates the build (`#assert_depends_on` etc.). The
  operational boundary lives on the **act**, not the object: "nothing is — all is doing" as
  a checked meta-fact.

### Naive sets on ZTL's ground (`SetsNaive/`, 2026-11-05, exploratory — not a published work, no DOI)

Curator's programme: unrestricted comprehension `{x : φ}` on ZTL's ground; a paradox appears as a
dirty cell that carries a *passport* (PARADOX: decided in no consistent fixed point; UNDERDETERMINED:
decided both ways in two consistent fixed points). Status: every item below is a Lean theorem in
`VR/SetsNaive/` (17 modules; 100 objects audited by `#print axioms`), `lake build VR` green, no `sorry`, every object on
`[]` — the build guard `VR/Guard.lean` fails on any axiom. "Exploratory" means the line is not
published, not that the items are unproved.
- **Positive.** The universe is the inductive type of closed terms (each a finite record; no
  completed totality); a universal statement is earned by a rule (a function over all closed terms).
  Kripke's least fixed point of the strong-Kleene jump is given as an inductive predicate `Val`.
  It is consistent in this sense: no formula is grounded both true and false (`consistent`).
  Comprehension holds cell by cell: `a ∈ {x : φ}` has exactly the status of `φ(a)`, for every φ
  of this conditional-free language (`comprehension`). The formula `φ ∨ ¬φ` is earned exactly when φ
  is grounded, and is never refuted (`em_iff`, `em_never_false`) — a theorem about the strong-Kleene (Kripke) valuation `Val`,
  not the excluded middle as a meta-principle. Russell's cell is PARADOX and the truth-teller set's
  cell UNDERDETERMINED (`passport_separates`); a grounded cell has the same value in every consistent
  fixed point (`grounded_absolute`); extensionality holds as a meta-level congruence (`val_cong`); an
  earned identity is substitutive (`earned_eq_subst`); a universal is undecided exactly when it has no
  decided counterexample and not every instance is earned (`all_quarantine_iff`).
- **Negative — why the carrier stays.** The two-valued carrier identifies a clean empty set with a
  dirty one (`carrier_forgets_mark`). A set that decides the dirty probe D = {x : R∈R} is extensionally
  ∅ or V (`total_trivial`). An earned identity forces both sides to decide D, hence to be ∅ or V; the
  numeral 1 is neither, so `1 ≐ 1` is never earned, and since `1 ≐ 0` is refuted, `1 ∈ 2` (which unfolds
  to `1 ≐ 0 ∨ 1 ≐ 1`) is quarantined (`vn_two_breaks`). Identity read off a lower level, counting Z
  against Z as agreement, is revoked one level up (`revoked`). No three-valued truth-functional
  conditional that is classical on clean values and validates Z → Z admits a valuation of
  comprehension *with that conditional inside the bodies* (`no_transparent`, Curry) — which is why the
  language above is conditional-free. Dedekind's ω has no earned member under `Val`
  (`omega_no_earned_member`); in the classical register (every completion of the dirty cells, excluded
  middle taken as an explicit hypothesis) it contains every numeral (`num_in_omega_stable`), but whether
  the dirty set D is in ω is open — two completions disagree (`D_in_omega_open`), so ω's extension is
  not pinned. Context, not transfer: Thomas (2014) proves an analogous expressive limit for naive set
  theory in LP (no singletons or pairs); Field–Lederman–Øgaard (2017, Thm 10.1) prove triviality of
  naive class theory with extensionality for any conditional with modus ponens, weakening, prefixing,
  suffixing and `(⊤→⊥)→⊥` — ZTL's greedy conditional meets these (checked by hand, not formalised).
  Conclusion drawn from the theorems above: naive sets do not replace the carrier.
- **The architecture.** The carrier (SetsOp) is what a set is and carries the arithmetic; the naive
  layer is how sets are named; the bridge (`Named.lean`, `Realise.lean`) lets the naive language use
  names of carrier sets, with membership and identity between names taken from the carrier. A naive
  term *realises* a carrier set when its verdict at every carrier probe equals the carrier's
  (`Realises`): unique up to bisimulation (`realise_unique`); the naive segment realises `vn n`
  (`seg_realises`); `{x : x ≈ Ω}` realises Ω (`quine_realised`). This checks naive definitions against
  the carrier; it does not make the naive layer independent of it. In shape — classes over a base —
  this resembles Feferman's and Cantini's frameworks; their proof-theoretic properties are not compared.
- **Cantor's diagonal (`Cantor.lean`, 2026-11-05).** A map is a term with one free variable; its diagonal is
  `D = {y : y ∉ f(y)}`. Where the diagonal cell `d ∈ f(d)` is decided, `D ≐ f(d)` is refuted with `d` as the
  witness (`cantor_witness`) — the diagonal step holds as a verdict, even at a dirty argument such as Russell's set
  (`cantor_const_V`). Where that cell is undecided, that witness decides nothing either way
  (`cantor_witness_silent`) — a local silence: for `f = R` at `d = R` the diagonal cell is Russell's, yet the
  identity is refuted by another witness, `V` (`cantor_other_witness`). All three cases occur (refuted by the
  diagonal witness; refuted by another; neither refuted nor earned), and which holds is `all_refuted_iff`. For the
  identity map the diagonal is `R`, the would-be refutation is `R ≐ R`, never refuted and not earned, its instance at
  `R` being Russell's cell (`cantor_paradox`): Cantor's paradox is not a contradiction here but Russell's PARADOX
  cell, met by the diagonal through the identity map. Scope: the diagonal step cell by cell — not Cantor's theorem
  on cardinality (the language has no functions-as-objects and no counting) and no claim about the hierarchy of
  infinities; maps are only those written by a term with one free variable. The semantics is paracomplete (gaps),
  not paraconsistent (gluts), unlike Weber's (RSL 2010, 2012), who develops cardinals and proves Cantor's theorem
  itself. The proofs are short; what is recorded is the case split, not a new technique. The
  operational Cantor of the continuum is `Continuum/Cantor.lean`.
- **Boundaries.** The identification is meta-level: inside the language an identity atom with a naive
  side stays Z (`realised_but_atom_silent`); feeding realisation back into it is the revocation above.
  Verdicts in the classical register take excluded middle as a hypothesis. Whether `total_trivial` is
  new has not been checked against the literature.
---

## 2. The leading principle: operationality (not Bishop's constructivism)

VR is a **free** programme, not a pursuit of pure constructivism. At this stage it pursues
**operationality** — and accommodates classical reasoning rather than rejecting it.

- **Difference from Bishop.** Bishop rejects classical reasoning. VR keeps it — inside the
  **formal register** — and out of the **operational register**, tracking the boundary with
  the apparatus (and, machine-checked, with `Meta/DependsOn`). The classical results stay
  available; they just carry their axiom cost visibly.
- **The three registers** organise this: operational (has an operational correlate),
  becoming (process-based potential), formal (a label for a non-operational referent such as
  actual infinity). Continuity is the cleanest exhibit: false in the formal register, true
  in the operational one — both machine-checked.
- **How the classical "three pillars" read under operationality.** Cantor's diagonal: cuts
  between done and becoming, not inside a completed totality (§1). CH and full AC: live in
  the formal register as labels; whether and how they have operational correlates is an
  **open question**, not a settled "dissolution" (see §3). The earlier framing in
  `VR-UNIQUENESS.md` ("VR dissolves CH / the diagonal does not work / ℝ_VR is countable") is
  **superseded** — partly imprecise (`ℝ_VR ≅ ℝ` is uncountable), partly Bishop-leaning where
  the code took the Brouwer path.

### Invariance of the operational under application of form (a position, not a theorem)

VR's articulated answer on AC / AD / Power Set / CH (from the former ADDENDUM). It is a
**philosophical position** — the ground of conservativity, not itself a machine-checked
result. (Conservativity itself IS formalised, in three storeys up to comprehension terms,
sorry-free and choice-free — `Forms/Conservativity{,FOL,Comprehension}.lean`; corrected
2026-07-20, this line previously said the opposite. What stays a position is the
invariance thesis below, not the theorem.) Three configurations of application; the thesis
concerns the two with an operational anchor:

- **O→T** (an operational act inscribing a formal term — ⌜℘(ℕ)⌝, ⌜c⌝): the act stays fully
  operational; pointing at a referent with no operational correlate does not diminish the
  operationality of the act.
- **T→O** (a form applied to operational material): "2+2=4" applies to apples, pears, even
  centaurs; the material stays what it was, counting stays an ordinary operational act —
  the material is not damaged by having a form applied to it.
- **T→T** (a form applied to a form): no operational anchor — the only configuration where
  ambiguity, and contradiction, can live; the thesis does not extend here, and need not.

**The invariant**: the operational register survives the application intact — this is *why*
the formal register is conservative over the operational (form has no power to damage the
operational). The invariance preserves the **input**, independent of the **output's** register:
a constructive form returns an exhibitable result; an existential form (AC, Power Set) returns
a formal claim (a promise of an object), not the object — but neither damages the operational
input.

**Legitimate application**: applying a *formally coherent* term to operationally accessible
material is always a legitimate descriptive act (the Russell term is excluded — formally
incoherent, it detonates the register). So "may one apply AC / Power Set?" is mis-posed; the
right question is **what one is entitled to claim**: operational consequences need an
operational correlate (constructive scrutiny applies); formal consequences propagate within the
formal register (conservativity applies). Crossing registers requires explicit construction,
never deductive entailment alone (register inheritance).

**The formal register is a family of description contexts, not one monolithic theory.** AC and
AD are each individually legitimate; their classical incompatibility (AC+AD→⊥) is a **T→T**
phenomenon and never returns through the operational floor — it would require co-asserting two
distinct formal contexts in a single deduction, which the apparatus does not license.
(AC and AD sit above the operational floor as distinct contexts. **2026-12-22 correction:** this line said "operational
floor ≈ ZF+DC"; that was too strong. The floor has no excluded middle; `operational_dependent_choice` is recursion along a
GIVEN rule, not the textbook DC; replacement is proved for a rule, for a bare functional relation only with choice; and the
power set at its own level is a gift of Lean's impredicative `Prop` — `VR/SetsOp/PowerLimits.lean`.) CH is a
formal-register claim about the formal-register description ℘(ℕ); it returns operationally only
via explicit construction of a correlate.

A **third position**, neither "AC is true" nor "AC is unacceptable": AC is a legitimate
formal-register act; its consequences inhabit the register of their application; only
operational consequences require constructive scrutiny; the operational is never damaged either
way. A structural reformulation that relocates the dispute — from the axiom to the invariance
plus the register of the consequences. (Caveat: the ADDENDUM reads the real correlate as
"countable computable reals" — a Bishop reading; the code took the Brouwer path. That tension
is the open Bishop/Brouwer question of §3.)

---

## 3. Open — where there is no certainty yet

These are genuine questions, stated to be settled by logic, not asserted.

- **Are formal terms operational?** The deepest open question at this stage. VR pursues
  operationality *even of formal terms* — but whether a description of a non-operational
  referent (⌜℘(ℕ)⌝, ⌜c⌝, ⌜full AC⌝) is itself an operational act with no operational
  correlate, or something else, is **not resolved**. The two-register language is a working
  apparatus, not a decided ontology.
- **Bishop path vs Brouwer path — which is canonical for VR's continuum?** The code took
  Brouwer (Path 1: non-enumerable becoming, diagonal works). A Bishop reading (countable
  computable reals, diagonal as uncountability-proof rejected) is a *different* programme.
  Both are coherent; VR has not committed to one as final. The `Real` (Bishop reals over ℤ)
  and the becoming space (Brouwer) currently coexist — their precise relation is open.
- **CH / diagonal / AC — what is formalised vs what is essay.** §1 establishes: the diagonal
  fully (done countable / becoming non-enumerable / `operational_cantor`; the ℘(ℕ) bridge
  `powerset_diagonal` — full ℘(ℕ) non-enumerable, every enumerable family misses its diagonal),
  `Real` below the floor (done), Continuity two-register (done). **DIAGONAL: formalised core
  complete** (2026-06-06). **Still essay (not done):** that ℘(ℕ) as a completed totality is
  operationally *absent* (a meta-claim — one cannot prove unformulability *inside* the system;
  only exhibit, as we did, that no enumerable family is complete).
  - **CH — resolved as essay (decided 2026-06-06), machine-anchored by `powerset_diagonal`.**
    The machine core is already in hand: the ℵ₀ / non-enumerable gap is `powerset_diagonal`
    (ℕ countable, ℘(ℕ) not). (Since 2026-12-22 there is more: `Continuum/Hypothesis.lean` and the three price files; see `CHANGELOG.md`. What
    follows is the view of 2026-06.) Two reasons it stays essay: (i)
    "no intermediate cardinal" is the *non-existence* of an X with ℵ₀<|X|<c — not an
    operational theorem (classically it is an *independence* result); unformulability is not
    provable inside. (ii) "operational layer is countable" is not even universal here: `Real`
    (Bishop reals, **all** dyadic-Cauchy `ℕ→ℤ`) is **not a countable type** — only *describable*
    reals would be, and they are not isolated as a type. So CH is a formal-register label, read
    philosophically in the essay; the honest machine fact under it is `powerset_diagonal`.
  - **AC — machine core DONE (2026-06-06), `Continuum/Choice.lean`.** **A given rule determines a branch (recursion, not the
    textbook DC):** `operational_dependent_choice` (`[]`; 2026-06: `[propext]`) — a rule
    `f : List Bool → Bool` determines a branch by recursion. Bundled with operational
    continuity: `operational_choice_available` (`[]`; 2026-06: `[propext, Quot.sound]`). Plus the Continuity
    two-register (`not_continuity` formal-FALSE / `continuity_of_nbhd` operational-TRUE) = WC-N.
    **Still essay (by design):** full AC (selection over an uncountable family with NO rule) has
    no operational correlate → formal-register label, not a machine object; and AC+AD→⊥ is a
    T→T phenomenon (ADDENDUM, §2) — neither is coded. So recursion along a rule and WC-N are machine; full AC and AC+AD
    are essay. This is the honest split, not an avoidance.
- **Conservativity (VR-Forms Theorem III.1) — NOW FORMALISED (2026-06-06).** Previously the
  central open boundary (argued metalogically, not machine-checked); now a deep embedding proves
  it (see §1 VR-Forms). The two-register apparatus no longer rests on an unverified result.
  Remaining refinements (documented, not gaps in the result): `gen` without the eigenvariable
  side-condition (would match standard-FOL soundness; not needed for the syntactic π-transport),
  and a richer VR instance (ω). These are polish, not the theorem.
- **Extracting the operational from the formal (T→O) — no mechanism yet.** O→T works
  (operational material yields a formal term, witness in hand; `translate_implies_realisable`).
  The reverse — given a formal term, produce its operational correlate — has **no general
  mechanism**: an existential as such yields no witness. (Corrected 2027-01-01: for the closed list of
  `isRealisable` the converse holds, `realisable_iff_translate`; nothing here is machine-checked to be impossible.) Which formal terms admit a constructive
  T→O extraction is **partly answered from outside** (2026-09-12): proof mining does it for
  Π₂/uniqueness statements whose classical proofs use no rule-less selection; it fails exactly
  at weak-compactness/choice steps (TR-R1's boundary). So T→O is achieved either by mining a
  proof that never selected without a rule, or by building the operational object
  independently — never by reading it off an existential that was discharged by a selection.
- **VR-Sets conjectures.** As formalised both are FALSE (`Sets/ConjecturesAsStated.lean`, 2027-01-01): IV.1 asked for replacement
  by every Lean function, IV.2 for a universe decorating graphs of its own size. As the preprint means them both are theorems: `conjecture_IV_1_definable` (a countable model of ZFC inside
  OSet, replacement for formulas; classical) and `conjecture_IV_2_sized` (without choice: `conjecture_IV_2_no_choice`).
- **Operational ℝ — what is missing.** A `Real`-level inverse wrapper, an analytic
  nontriviality (a genuine limit), completeness / located-sup. Constructive caveats persist
  (no trichotomy). `Real` is Bishop's reals machine-checked choice-free — not the classical
  line.
- **Does operationality reach beyond two domains?** The apparatus is demonstrated in analysis
  and algebra (and transferred to topology). "General across all mathematics" is conjecture,
  not fact.

---

## 4. Honest gaps (maturity and reach — stated as facts)

- **Single author; no peer review; no arXiv endorsement; no citations.** The corpus is
  machine-checked but not community-checked. This is the largest gap and it is not
  mathematical.
- **Content scale.** Thousands of lines focused on foundation + apparatus; not Bishop's
  decades of derived analysis, nor Weihrauch's quantitative computability classification, nor
  mathlib's breadth.
- **Philosophical robustness.** The operational reading is carried in metalanguage; Lean
  treats ℕ/ℝ classically. The position needs engagement with the philosophy-of-mathematics
  community to be stress-tested.
- **The dependency witness is meta-trusted.** `Meta/DependsOn` certifies axiom dependence at
  build time but is not itself kernel-verified — the same trust tier as `#print axioms`.

---

## File maintenance

Established → Open if the code stops supporting it. Open → Established only when a Lean
object with a clean audit earns it. Remove anything that turns out wrong. The criterion is
logic; the arbiter is the code.
