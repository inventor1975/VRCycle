# VR: Operational Mathematics on Zero-Trust Logic — Witnessed Identity as Earned Truth, Choice Sequences as Supervaluation, and an Axiom-Free Core

**V. Reznik. Preprint, v2.0.1, 2026-12-31. DOI: [10.5281/zenodo.25849378](https://doi.org/10.5281/zenodo.25849378)**
(v2.0.0, 2026-12-20: [10.5281/zenodo.25454104](https://doi.org/10.5281/zenodo.25454104); v1.0.0, 2026-07-12, titled "VR Part II: Raising VR onto Zero-Trust Logic — Witnessed Identity as Earned Truth, Choice
Sequences as the Lazy Register, and a Survival Ledger for the Operational Corpus":
[10.5281/zenodo.21326038](https://doi.org/10.5281/zenodo.21326038))

Code: [github.com/inventor1975/VRCycle](https://github.com/inventor1975/VRCycle) (the Lean library `VR`, modules
`VR/ZTL/{Kernel,Atoms,Stages,Survival}.lean`, the guard `VR/Guard.lean`); ZTL and its test stands:
[github.com/inventor1975/ZTL](https://github.com/inventor1975/ZTL) (`zipc.py`, `zopsets.py`, `zchoice.py` —
expeditions E20–E22); the Agda twins: [github.com/inventor1975/QZ](https://github.com/inventor1975/QZ) (`VR/ZTL/{Atoms,
Stages,Survival}.agda`, the map `Crosswalk.tsv`, the guard `tools/guard.sh`).

## Abstract

VR is a cycle of operational mathematics — arithmetic, numbers, sets, forms, topology, a continuum on Brouwer's path —
formalised in Lean 4. ZTL (Zero-Trust Logic) is the logic of claims over data one does not own: two truth values, a
mark Z on an unverified input, and one generating principle, *a connective returns T only if T is forced under every
classical reading of the unverified, each occurrence read on its own*. This paper shows how VR stands on ZTL, in three
steps; the results rest on Lean theorems on the empty axiom list and on measurements reproducible by ZTL's test stands,
and the readings that connect them are marked as readings. (a) *Witnessed identity is earned
truth*: an identity atom of VR's operational set universe is a ZTL atom whose T carries a bisimulation and whose F
carries a separation; the alive inference rules are constructors of witnesses; a register whose every atom is
decided is classical. (b) *Choice sequences as supervaluation*: for a lawless sequence the verdict at a stage — what
every admitted continuation of the performed segment makes true — coincides with ZTL's global supervaluation, the
reading behind its verdict "true in every cleaning" (a Lean theorem for lawless sequences on VR's binary spread;
measured on 49,545 formula–prefix pairs, 0 mismatches); a law narrows the worlds (measured); stage verdicts are never revoked (`forces_mono`); equality of streams is never forced at a finite stage while
apartness is earned. (c) *An axiom-free core*: the whole library `VR`, ZTL's layer in it included, is held to the empty
axiom list by a build-time guard — no axiom of any kind in any declaration: not Lean's three (`propext`,
`Quot.sound`, `Classical.choice`), not `sorryAx`, not a declared `axiom`, not the one `native_decide` adds; the tool
code of two instrument modules excepted —
while the classical register lives in a separate library. Every Lean theorem cited here also has a twin in Agda, checked
there with no postulate under `--safe --without-K`: a second kernel, and a second type theory, with no axioms either. A measured delta against intuitionism shows ZTL is not
intuitionism rediscovered: the law-sets are incomparable (p → p is valid in IPC and refused by ZTL; Jankov's weak
excluded middle the reverse), and the two agree on 14 of 14 premised classical rules. The stitch now runs both ways:
ZTL's numeric layer reads VR's operational numbers, and its quantum layer uses VR's ring normaliser. **Version 2.0.0 withdraws** v1.0.0's
identification of choice sequences with ZTL's "lazy register" — a strong-Kleene register that ZTL itself removed in
its version 2.1.7 — and v1.0.0's claim that ZTL never depends on VR; the survival ledger is replaced by the guard.

## What changed since v2.0.0

- **Two verdicts of ZTL's judge are renamed; nothing else changes**, no theorem, measurement or claim of this paper. EARNED
  IF STABLE and REFUTED IF STABLE are now UNEARNED, CLASSICALLY TRUE and UNEARNED, CLASSICALLY FALSE. The reason: the old names begin with EARNED and REFUTED, and in our own use, by the author's AI among others,
  they were taken for earned and refuted. They never meant that: the claim is true (false) in classical logic, where an atom has one value wherever it is
  mentioned; in ZTL it is settled neither way.

## What changed from v1.0.0 to v2.0.0

- **Withdrawn: "choice sequences as the lazy register".** v1.0.0 read Brouwer's assertion-at-a-stage as ZTL's "lazy
  register" and said Kripke persistence is "native to the lazy register". In ZTL up to 2.1.6 that register printed
  strong Kleene's tables, in which ¬Z = Z — which contradicts ZTL's own table (¬Z = F). ZTL 2.1.7 (2026-11-22) removed
  it; the role "not yet computed" became the solver's phase N, a separate type that never enters a table, and
  theorems stated through the register were removed, not re-proved. The theorems of step (b) never used that register:
  they are about the stage court, a forcing over admitted continuations. What was wrong was the bridge: the stage court
  was said to be a ZTL register whose tables were strong Kleene's. What the theorems connect to in ZTL is the global
  supervaluation, which ZTL keeps (§5). The title changes accordingly.
- **Withdrawn: "ZTL never depends on VR".** Since 2026-10-10 twelve ZTL modules import VR (§7). What stays true is that
  VR imports nothing from ZTL: VR carries a vendored copy of ZTL's value kernel (`VR/ZTL/Kernel.lean`, pinned to a ZTL
  commit of 2026-07-12), so the dependence in that direction is one of content, not of build.
- **Replaced: the survival ledger.** v1.0.0 audited 405 public objects for `Classical.choice` (criterion C2) and found
  no operational theorem needed choice. Since 2026-09-12 the VR package is split in two libraries, and the library `VR`
  is guarded at build time on the *empty* axiom list — for everything in `VR`, a stronger and structural form of the
  same claim (§6); what went to `VRClassical` is not covered. The per-wing counts of July are not repeated.
- **Strengthened: step (b) is now axiom-free.** v1.0.0 reported that the theorems about VR's `Branch` (`stage_eq_super`,
  `forces_mono`, the stream pair) inherited `propext` and `Quot.sound` from Mathlib's list lemmas. That residue was
  repaid on 2026-09-12 with VR's own list lemmas (`VR/Continuum/ListCore.lean`); the VR core has imported no Mathlib
  since 2026-09-13, and these theorems are now under the guard.
- **Re-measured.** Every number of §3–§5 was produced again on 2026-12-20 by the stands of the ZTL repository at
  commit `cb30c2e`. The numbers of §4 and §5, and the 6 witnesses and 14 of 14 rules of §3, are the same as in v1.0.0;
  the census of the 27-law battery (15 hold on a mark, 12 refuted) is new here and replaces v1.0.0's summary "12 laws
  survive, 14 fall" of ZTL v1.0, which counted another list.

## 1. Introduction

Brouwer built a mathematics first; Heyting wrote out its logic afterwards. The VR cycle repeated the pattern at its own
scale: works of operational mathematics — an axiom-free reconstruction of arithmetic, operational number
superstructures, a set universe in which identity is a witnessed bisimulation, a two-register apparatus of forms,
formal topology, a continuum on Brouwer's path — were built under one discipline (operations before objects,
witnesses before truths, an axiom audit per object) before the logic of that discipline was written down. That logic,
written out and machine-checked, is ZTL [1].

The thesis — *VR stands on ZTL* — is attractive because the two disciplines visibly rhyme (witnessed identity looks
like earned truth; apartness earned at a finite stage looks like a verdict with a certificate), and dangerous because
rhymes are cheap. So it is verified, not postulated: every claim below is a Lean theorem, with its axioms printed (and,
for the library `VR`, guarded to be none), or a measurement tagged MEASURED, reproducible by ZTL's stands.

Three steps carry the thesis: (a) witnessed identity (§4), (b) choice sequences (§5), (c) the axiom-free core (§6). Before
them, §3 shows that ZTL is not intuitionism under another name. §7 records that the dependence now also runs the other
way.

## 2. The two sides

**ZTL in one paragraph** (version 2.1.8 [1]). Values T and F; on an input that has not been verified, the mark Z — a
symbol of the tables, not a third truth value: its classical readings are exactly T and F. A classical connective is
lifted by one rule: the result is T iff the connective is true under *every* classical reading of the marked
arguments, each occurrence read on its own; otherwise F. So compound values are always T or F; ¬Z = F, ¬¬Z = T, and both
p → p and p ∨ ¬p are F on a mark, while ¬(p ∧ ¬p) is T. This is the *matrix*, a finite table of the values. Beside the value, a verdict carries its warranty, a two-grade
ladder: *sound* (every completion of the marks agrees — never lies) and *hereditary* (no partial verification revokes
it). ZTL's judge reads a claim two ways: its *forced outcome* (EARNED / REFUTED: T, resp. F, under every reading of every
occurrence) and the *global supervaluation* over completions, one value per marked atom (UNEARNED, CLASSICALLY TRUE or UNEARNED,
CLASSICALLY FALSE where only the latter decides; otherwise the judge gives neither). The two readings differ: p → p is F in the matrix on a
mark, yet true in every completion. "Not yet computed" is the solver's phase N, which never enters a table.

**VR in one paragraph.** VR's operational set register carries a set as a *revealing functionality* (a pointed graph)
and identity as a *witnessed bisimulation* — a relation carried with its witness, never collapsed to a quotient (the
collapse is what pulls choice). Foundation is a predicate, not an axiom: ZFC-like and ZFA-like universes are fragments
of one domain [2]. The continuum is built on Brouwer's path: branches of the binary spread with their finite performed
segments. Since 2026-09-12 the package has two Lean libraries: `VR`, the core, with no Mathlib import and every
declaration on the empty axiom list, checked at build time (`VR/Guard.lean`); and `VRClassical`, the classical register
and the bridges to Mathlib. (The split was made on 2026-09-12; the last Mathlib import left the core on 2026-09-13.)

**The stitch, in one sentence.** An identity atom x ≈ y of the operational universe *is* a ZTL atom: earned T carries the
bisimulation, earned F carries the refutation (a separation at a finite stage), and the unexamined atom is worth exactly
the mark Z.

## 3. Not intuitionism rediscovered (MEASURED)

ZTL's slogan — no truth on credit — could be read as Brouwer's, and VR's continuum walks Brouwer's road; so an explicit
delta is owed. Expedition E20 (`zipc.py`) puts a calibrated decision procedure for intuitionistic propositional logic
(Dyckhoff's contraction-free G4ip [5]; "IPC refuses" means *not a theorem*, not "search failed"; all 27 of its verdicts
on the battery match the canon) against ZTL's entailment — the matrix's, a law being valid when it is T under every marking —
on a 27-law battery and a 14-rule battery of premised
classical rules. Re-run 2026-12-20 at ZTL `cb30c2e`:

- **The law-sets are incomparable**; both lie inside the classical one (every law of the battery is a classical
  tautology), and neither contains the other. On a marked valuation 15 of the 27 laws hold in ZTL and 12
  are refuted with a witness. Valid in IPC but refused by ZTL: 6, among them p → p (counterexample p = Z), q → (p → q)
  and ¬¬(p ∨ ¬p). Valid in ZTL but refused by IPC: the weak law of excluded middle ¬p ∨ ¬¬p — Jankov's axiom, the
  axiom of the intermediate logic KC [6] — though ZTL derives neither ¬p nor ¬¬p. Since every intermediate logic proves
  p → p, ZTL is not an intermediate logic: it stands beside IPC, not above it.
- **The premised rules coincide, 14 of 14**, including both casualties (¬¬-elimination; a tautology in the conclusion).
  The diagnoses differ — no construction of p, against a laundered mark — but on this battery the lists of
  casualties coincide; read as a reading, both refuse inferences that mint a certificate out of nothing. The battery is
  ZTL's, chosen before this comparison; the agreement is relative to it.
- **Every structural signature separates.** ZTL's value layer is a finite matrix; IPC has none (Gödel 1932 [3]). IPC has the
  disjunction property; ZTL does not (the stand exhibits ⊨ ¬p ∨ ¬¬p with neither disjunct valid). ZTL's double negation
  is verdict-transparent (⊨ A iff ⊨ ¬¬A, checked on the stand's pool); IPC's carries weight (Glivenko [4]: ⊢ ¬¬A for every classically valid law of the battery, 27 of 27
  proved by G4ip).

Same slogan, different creditors: intuitionism refuses truth without a *construction*; ZTL refuses it without
*verified input*. Moving VR onto ZTL moves it onto a third position on foundations, not a relabelling of the second.

## 4. Step (a): witnessed identity as earned truth

**Measured (E21, `zopsets.py`).** Finite operational sets are built as VR builds them — pointed reveal-graphs — and
identity atoms are judged by a bisimulation search whose witness is re-checked independently. On a zoo including the
von Neumann naturals, duplicated representations and the Quine atom Ω = {Ω}:

- *Identity is totally earnable* on finite carriers: every atom decides, T with a checked witness, F with a finite
  separation stage. Z is an input state, not a fate. (Streams differ, §5: there equality is never forced at a finite
  stage. Finiteness buys totality, not the logic.)
- *Deduplication is earned*: {∅, ∅} ≈ {∅} with an explicit witness — while ZTL's own set expedition measured that
  merging *unverified* members is not earned. Deduplication happens exactly when identity is witnessed.
- *The alive rules are constructors of witnesses*: reflexivity is the diagonal, symmetry the converse, transitivity the
  composition, congruence the union — 44 witnesses constructed on the zoo, every one re-checked.
- *Groundedness is independent of earnability*: Ω ≈ Ω₂ (the two-node cycle) is earned T, while Ω is not grounded.

**The warranty is a ladder.** The identity atoms also corrected ZTL. Its version 1.0 claimed that a verdict stable under
the global supervaluation is invariant under every sequence of verifications. On E21's pool of 3,303 formulas over
three identity atoms, 96 supervaluation-warranted T-verdicts die under truthful verification; the separating shape is
¬¬p ∨ (q ∨ ¬q). The correction, adopted in ZTL 1.1 and kept in 2.1.7: the warranty has two grades. *Sound* buys "never
lies" (of 9,192 sound T-verdicts, none is false of the facts); *hereditary* buys "never revoked" (9,060 of the 9,192 are
hereditary, and 0 hereditary T-verdicts die). (That the correction came from these measurements is recorded in ZTL's version history.)

**Proved** (`VR/ZTL/Atoms.lean`, on the empty axiom list). `EqVerdict x y` packages a verdict *with* its certificate:
`earnedT` holds a bisimulation witness, `earnedF` a refutation, `unexamined` is the zero-trust start, and `val` sends
them to T, F, Z; soundness is the shape of the type — the certificate is extracted from the value, not proved about it.
`refl`, `symm` and `composeT` construct certificates for the alive rules. On the operational naturals the identity
verdict `vnVerdict n m` is never Z and is T exactly when n = m. The Quine atom earns its identity, and its apartness from
∅, while ungrounded. *The fully earned register is classical* (`earned_register_classical`, `earned_register_ne_Z`,
`earned_register_T_iff`): if every atom of a formula carries a decided, truthful verdict, the ZTL value of the formula
over the six connectives is decided and truthful — T exactly on the classically true formulas, Z nowhere. Over verified
identity atoms the zero-trust connectives neither lie nor refuse. In the moved form of three flagships
(`VR/ZTL/Survival.lean`): strong extensionality as a rule (`extVerdict` builds the identity certificate from the
member-matching data), Anti-Foundation [7] (`afaVerdict`: two decorations of one graph carry earned identity at every
vertex), and membership (`MemVerdict`; earned ∈ transports along earned ≈, `memCongrVerdict`).

## 5. Step (b): choice sequences as supervaluation

Brouwer's continuum separates the sequence in growth from what is assertable at a stage. VR's continuum took that road.
The *stage court* judges a formula over position atoms at a performed segment by forcing: T if every admitted
continuation makes it true. ZTL already had the matching reading: its global supervaluation over the completions of the
marks.

**Measured (E22, `zchoice.py`;** pool of 3,303 formulas over three position atoms, horizon 3, all 15 prefixes of the
binary tree; re-run 2026-12-20):

- *For a lawless sequence the stage court is ZTL's global supervaluation*: 49,545 formula–prefix pairs (3,303 formulas
  × 15 prefixes), 0 mismatches. In ZTL's judge this supervaluation is the reading behind "true in every cleaning" —
  EARNED, or UNEARNED, CLASSICALLY TRUE, where only it decides: the two definitions are the same (both take every completion of
  the marked atoms by T or F, one value per atom), so the count checks the implementations, and the theorem below
  states it for VR's spread. As a reading: zero trust is assertability against a maximally ignorant future.
- *A law is knowledge* (measured only; no Lean statement for the lawful case): under the law "exactly one 1" the stage
  court forces, at stage 0, disjunctions the supervaluation refuses (1,968 cells). As a reading: Brouwer's
  lawless/lawful divide is which set of worlds the supervaluation ranges over.
- *The ladder runs through the warranty*: "matrix T ⇒ stage T" fails (2,027 of 27,905 matrix T-verdicts assert what no
  prefix forces; witness ¬¬a₀ at the root), while "sound T ⇒ stage T" has 0 violations of 25,878 — which follows
  from the coincidence above, since a sound T is one every completion agrees with; the stand checks it separately.
- *Stage verdicts are never revoked* by a revealed bit (0 revocations, against 1,371 matrix T-verdicts revoked on this
  pool); `forces_mono` below proves the first.
- *Equality and apartness of streams*, each read as a ZTL value at a stage: 227 cells where "not apart" differs from
  "equal" — apartness is not the ZTL negation of equality; on an undecided pair, ¬Z = F, not Z.

**Proved** (`VR/ZTL/Stages.lean`, against VR's own `Branch` of the binary spread; under the guard, so on the empty axiom
list): the stage verdict of a lawless sequence equals the global supervaluation (`stage_eq_super`); stage verdicts
persist under extension (`forces_mono`) — Kripke persistence [9] as a theorem of the stage court, which the matrix does not
have and which ZTL sells back as the hereditary grade; at the root every branch satisfies p → p
(`identity_forced_at_root`) while the matrix gives `Z → Z = F` (`identity_greedy_abstains`): p → p holds in every
continuation and in every completion, but not in the matrix on a mark — the difference between the two readings of §2; equality of branches is never forced at a finite stage
of the full spread (`eq_never_forced`, two explicit continuations diverge below any node), and apartness is earned by one disagreeing
reveal and persists (`apart_earned`).

## 6. Step (c): an axiom-free core

v1.0.0 asked what it means for a proof to *survive* the move onto ZTL and answered: it stands below the classical floor
— no `Classical.choice` in its axiom footprint — because ZTL's fallen laws are the laws of free truth, whose Lean
fingerprint is classical case analysis, while premised constructive inference keeps what ZTL keeps (§3: 14 of 14). It
then audited 405 objects. Since 2026-09-12 that audit is a property of the build:

- The library `VR` — arithmetic, numbers, the operational set universe, forms, topology, the continuum, the apparatus,
  and ZTL's layer (`VR.ZTL`) — imports no Mathlib, and `VR/Guard.lean` fails the build if any declaration of it depends on
  any axiom at all — the test is that the set of axioms a declaration reaches is empty, not a list of forbidden names:
  Lean's three (`propext`, `Quot.sound`, `Classical.choice`), `sorryAx`, a declared `axiom`, and the auxiliary axiom
  that `native_decide` introduces are all caught. Every constant is checked, private and generated ones included. The only exemption is the tool code of two instrument modules (`VR.Meta.CSRNorm`, `VR.Meta.DependsOn`: tactic
  metaprograms and elaborators), not their theorems. The guard is itself a metaprogram; its correctness is not proved.
  This is stronger than the criterion of v1.0.0: not only no choice, but no axiom at all.
- The classical register — Mathlib-based numbers, the ZFC/ZFA set registers, the audit of classical theorems, the
  bridges — lives in `VRClassical`, which depends on the core and is not covered by the guard. It stays on the classical
  shore by design: choice is its subject matter or its substrate.
- Built on 2026-12-20 at VRCycle commit `398b959`, the guard reports 5,554 constants of `VR` checked, all on the
  empty axiom list (1,380 of them internal, private or auxiliary, 86 meta); besides these, 73 constants are exempt as
  the tool code of 26 tool definitions in the two instrument modules. The repository's continuous integration builds
  both libraries.

**A second kernel: the Agda twins.** VR's theorems and most of ZTL's Lean library are re-proved in Agda, in the
repository QZ (public at github.com/inventor1975/QZ). Every module there is checked under `--safe --without-K
--exact-split`, and the guard `tools/guard.sh` fails on any `postulate`. Agda has no built-in `propext`, `Quot.sound`
or choice; under `--safe` none can be postulated, so a module that checks there uses no axiom at all. `--without-K`
also excludes uniqueness of identity proofs, and the `Prop` sort is not enabled, so these proofs are predicative. Some
modules (coinductive sets and streams, two of them in `VR/ZTL`) use `--guardedness`: guarded corecursion, which Agda
checks and which `--safe` admits; it is not an axiom.

- *What is twinned.* All fifteen Lean names this paper cites for steps (a)–(c) (`stage_eq_super`, `forces_mono`,
  `identity_forced_at_root`, `identity_greedy_abstains`, `eq_never_forced`, `apart_earned`,
  `earned_register_classical`, `earned_register_ne_Z`, `earned_register_T_iff`, `composeT`, `vnVerdict`, `sound_T`,
  `extVerdict`, `afaVerdict`, `memCongrVerdict`) are marked "ported" in `Crosswalk.tsv`, in
  `VR/ZTL/{Atoms,Stages,Survival}.agda`. The map has 9,129 entries. For the library `VR`, no entry is "not ported" (the
  rest are ported, identified, or marked as a lemma Agda does not need). For ZTL's Lean library, 117 entries are "not
  ported", by design: numeric practice (for example `ZNet`, `ZRealExp`, `ZRound`) stays in Lean.
- *Checked.* On 2026-12-20, `tools/guard.sh` (Agda 2.9.0, 378 modules from `Everything.agda`) was green: no postulate,
  no warning, every module type-checked.
- *What this does not prove.* The twin of a theorem is a separate statement in another language. That it says the
  same as the Lean statement is checked by reading the map, not by a machine. Where the types had to differ, the
  row is marked "CHANGED" and says how.

**The reading discipline.** The guard bounds the *given* proofs, never the theorems: a theorem of `VRClassical` is not
thereby false on ZTL, only not moved. And neither the guard nor ZTL says anything about impredicativity: Lean's `Prop` is
impredicative, and an empty axiom list does not change that — a shared boundary (§8). The Agda twins (above) are
predicative proofs of their own statements.

## 7. The stitch runs both ways

v1.0.0 said ZTL never depends on VR. Since 2026-10-10 it does: ZTL's Lean library `VRNumbers` reads (not copies) the
import closure of VR's operational real numbers — seven VR modules and core Lean, no Mathlib — from a pinned VRCycle
commit (the seven include the ring normaliser `VR.Meta.CSRNorm`). Twelve ZTL modules import VR. `ZSlope` discharges, over VR's operational rationals and on the empty axiom
list, the two premises of the rule by which ZTL's kernel checks a numeric certificate (an interval enclosure, and
monotonicity from the sign of a derivative, classically the mean value theorem); `ZExp` and `ZRealCF` also read VR's
real numbers; `ZQuad`, `ZNumBin`, `ZElim` and the quantum layer QZ use VR's ring normaliser (`VR.Meta.CSRNorm`), a
tactic whose proofs the kernel checks and ZTL's own axiom audit covers. VR never depends on ZTL.

Beside the stitch, recent VR results read the "price" of classical statements in this setting (theorems XLVIII–LI on
[ztljudge.com/ztl/theorems](https://ztljudge.com/ztl/theorems/)): from a uniform test "is this real exactly zero?"
WLPO follows, and from a sign test LPO (`VR/Numbers/RealsOmniscience.lean`; the converses are not stated); no list of real numbers given with its rules contains
them all (`reals_not_enumerable`); in every dimension a point moved by less than any given tolerance is defined
explicitly by Sperner's lemma, while from an exact fixed point of every such map of the square LLPO would follow. These
are known results of constructive analysis [8], checked on VR's own numbers on the empty axiom list; their link to ZTL's mark is
a reading, not a theorem.

## 8. What this paper does not claim

- The counts of §3 are relative to their batteries; the incomparability itself is existential and so robust.
- The warranty ladder is measured in ZTL's corpus; its Lean form belongs there, not here.
- That the stage court and the supervaluation coincide is proved for lawless sequences on VR's binary spread and
  measured on a pool; that every ZTL verdict has a Brouwerian reading is not claimed.
- The axiom-free claims are about Lean's axioms. Lean's `Prop` is impredicative, and the Lean guard does not control
  impredicativity. The Agda twins are predicative, but they are twins of the statements, not checked translations of
  them.
- The guard is a metaprogram, tested here only by one negative probe (2026-12-20, a temporary module run under the
  same guard and then removed): it failed the build on a declared `axiom`, on a theorem proved through it, and on a
  theorem proved by `native_decide`, and passed a theorem proved by `rfl`. That is a test, not a proof of the guard.
- "VR stands on ZTL" means what §4–§6 show: identity atoms are ZTL atoms, the stage court is the supervaluation, and the
  core is axiom-free. It does not mean that ZTL was derived from VR or VR from ZTL, and nothing is claimed about
  classical mathematics being wrong: every theorem of `VR`, read classically, is also a classical theorem. Not
  everything in the VR cycle stands on ZTL: the classical register stays in `VRClassical`, not moved.

## 9. How to check

    # VR: builds the core under the guard and the classical register
    git clone https://github.com/inventor1975/VRCycle && cd VRCycle && lake build VR VRClassical
    # ZTL: the three expeditions (commit cb30c2e)
    git clone https://github.com/inventor1975/ZTL && cd ZTL
    python3 zipc.py      # E20, §3
    python3 zopsets.py   # E21, §4
    python3 zchoice.py   # E22, §5
    # Agda twins: no postulate, --safe --without-K, every module (§6)
    git clone https://github.com/inventor1975/QZ && cd QZ && bash tools/guard.sh

## AI participation

The author is Vitaly Reznik. The Lean code, the stands and the text were written with substantial help from AI, Anthropic's Claude
(Fable 5 for v1.0.0; Opus 5.5 for v2.0.0, with a Sonnet 5.5 model as a reviewer of the text; Opus 5.6 for v2.0.1), in a dialogue with the author, who directs the work and bears the responsibility for
it. Every MEASURED claim is reproducible by the repositories' stands, and every Lean claim is checked by the Lean 4
kernel; the agreement of this prose with the formal statements is not machine-checked.

## References

1. V. Reznik, *ZTL — Zero-Trust Logic*, v2.1.8. Zenodo, 2026. DOI 10.5281/zenodo.25849371;
   https://github.com/inventor1975/ZTL.
2. V. Reznik, *VR-SetsOp: An Operational Set Theory Unifying ZFC and ZFA (Brouwer Edition)*. Zenodo, 2026. DOI
   10.5281/zenodo.20639851.
3. K. Gödel, *Zum intuitionistischen Aussagenkalkül*, Anzeiger Akad. Wiss. Wien 69, 1932.
4. V. Glivenko, *Sur quelques points de la logique de M. Brouwer*, Bull. Acad. Sci. Belgique 15, 1929.
5. R. Dyckhoff, *Contraction-free sequent calculi for intuitionistic logic*, J. Symbolic Logic 57(3), 1992.
6. V. A. Jankov, *The calculus of the weak "law of excluded middle"*, Math. USSR Izvestija 2, 1968.
7. P. Aczel, *Non-Well-Founded Sets*, CSLI Lecture Notes 14, 1988.
8. D. Bridges, F. Richman, *Varieties of Constructive Mathematics*, Cambridge University Press, 1987.
9. S. A. Kripke, *Semantical analysis of intuitionistic logic I*, in *Formal Systems and Recursive Functions*, 1965.
