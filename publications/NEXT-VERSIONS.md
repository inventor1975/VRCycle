# What the next editions must correct

On 2027-01-01 adversarial readers compared every paper of the cycle with its Lean (see `CHANGELOG.md`). No Lean theorem was found false; what did not hold is in the prose, in a few definitions,
and in the two "open conjectures". The papers already issued stay as they are; a new edition of each goes out when enough has gathered. Two corrections are already written into drafts:
`04-sets-zfa/…v1_0_2_no_published.tex`, section (D), and `12-choice/…v1_0_1_no_published.tex`, the demarcation section. The others are listed here. Where a passage is replaced, the old
wording goes: it must not stand beside the sentence that corrects it.

## 01 VR. A Formal System (issued: v1.1.1)

| where | says | should say |
|---|---|---|
| §11, §15 | "The Lean companion realises this"; "The metatheoretic equivalence is realised as an explicit type isomorphism" | The isomorphism of two Lean types gives the same true arithmetical statements on both sides. That the two systems prove the same theorems is the metatheoretic claim and is not formalised. Induction in Lean ranges over every property, so the formalised object is not first-order PA. |

## 02 VR-Numbers (issued: v1.1.1)

| where | says | should say |
|---|---|---|
| VI.3, Summary | every arithmetical theorem provable with actual infinity is provable here, and conversely | **False.** VR proves the arithmetical theorems of first-order PA; set theory proves more: the consistency of PA (Gödel), Goodstein's theorem (Kirby and Paris). |
| IV.2, VIII.6 | Lean has no type-level predicate separating computable functions from the others | It has one, Mathlib's `Computable`; we did not use it. `IsRecursiveReal` (`Audit/RecursiveReal.lean`) does: the computable reals are countable and some real is not among them. The isomorphism of ℝ_VR with the computable reals is not formalised; the Lean ℝ_VR is isomorphic to all of ℝ. |
| IV.1, Remark 1 | the computable reals are operationally countable; uncountability has no counterpart here | Countable classically, and no rule lists them: from a list with its moduli the diagonal computes one that is missing. Lean has this for its own reals (`reals_not_enumerable`). |
| Theorems 1–3 with VIII | the isomorphisms are of ordered structures, and "Parts II–V are formalised" | The order was missing from Lean. It is there now, defined by each system's own operations, and kept both ways (`leZ_iff`, `leQ_iff`, `leR_iff`, `Numbers/Order.lean`). That ℝ_VR is real closed is argued, apart from square roots (`sqrt_exists`). Division in the Lean ℝ_VR is carried over from Mathlib, not built by apartness as in IV.5. |
| abstract, VIII.7 | `[propext, Quot.sound]` above ℕ, choice only through the bridges; `omega` is free of choice | For ℝ_VR and ℂ_VR the type itself carries choice. `omega` may bring it. Since 2026-09 ℤ, ℚ and ℝ exist without quotients on `[]` (`VR/Numbers/*Op`). |

## 03 VR-Sets (issued: v1.1.0)

| where | says | should say |
|---|---|---|
| abstract, §3.3, §7 | every axiom of ZF without Foundation | …with Replacement for a given rule, over intuitionistic logic. For a functional relation the image exists exactly when some set bounds it (`image_iff_bound`). |
| §4.1, §7 | holds ZFC and ZFA natively | Holds well-founded and non-well-founded sets on one carrier. Closure of the well-founded part under pairs, power set and ω is not proved. AC is not a theorem here (§6.3). |
| §2.2, §4.1 | to form the quotient one must Skolemise; the price of turning a bisimulation into an equality is choice | **False.** The quotient of `OpSet` is extensional and has Anti-Foundation with equality on `[propext, Quot.sound]` (`SetsZFA/QuotientNoChoice.lean`). Choice came with the M-types of VR-Sets-ZFA. |
| abstract, §6.3, §6.4 | dependent choice yes, full choice no; hence Solovay's territory | What is proved is recursion along a given rule (`operational_dependent_choice`), less than DC. The comparison with Solovay's model loses its premise. Banach–Tarski needs less than full choice. |
| §6.3 | free choice and an uncountable continuum are two settings of one switch; AC is therefore not a theorem | ZFC has both. Say: AC is not derived here. |
| §6.3 | WC-N holds for finite-information functionals and is classically false | Two statements. Every finite-information functional is continuous, classically too; that every functional is, is false (`not_continuity`). |
| §7 | every operation carries a congruence lemma | For union, power set, separation and replacement there is none by name; they follow from the membership laws. |
| Remark 6.5, §7 | `[propext, …]` for `describable_countable` and others | All on `[]` now. |
| §4.1 | cites Conjecture IV.2 as open | A theorem, with the sizes put right. |

## 04 VR-Sets-ZFA (issued: v1.0.1; the draft v1.0.2 has more)

| where | says | should say |
|---|---|---|
| abstract, §V.3 | the omega chain has no self-membered element and is a second, distinct mode of non-well-foundedness | **False.** Every set of the chain is the Quine atom (`omegaChain_eq_quineAtom`): the graph has no cycle, the sets collapse. A second mode needs another graph, such as xₙ = {n, xₙ₊₁} (to be checked). |
| §II.4 | the two presentations of {∅} "are strongly bisimilar" | are not. |
| §IV.3, Obs. 5 | "bisimulation-free" | free of induction; the proof is a bisimulation. |
| §V.2 | shapes Bool and Unit; strong bisimulation tells them apart | One-element subtypes; that it tells them apart is not proved. |
| Obs. 1, 3, 4, 7; §II.5 | uniqueness by `corec_unique`; equality as cobisimulation by definition; `dest_corec` by `rfl` | AFA.lean explains why `corec_unique` is not used; `OSetZFA.eq_iff` is a theorem; Mathlib proves `dest_corec` by rewriting. |
| Obs. 2 | multisets of children match | sets: {∅, ∅} = {∅}. |
| §VII.1 | Paulson's work described as Isabelle/HOL | The cited title says ZF set theory; look it up. |

## 05 VR-Forms (issued: v1.0.3)

| where | says | should say |
|---|---|---|
| §II.5, §III.2–III.3, §V.4 | ⌜R⌝ ∈ ⌜R⌝ ↔ ⌜R⌝ ∉ ⌜R⌝ is derivable, and "no global contradiction follows" | True or false according to the logic, and the paper must say which. With the ordinary rules of derivation, which T₁ has, ⊥ follows (`unrestricted_is_inconsistent`; no excluded middle is used), and T₁ is not conservative. Read ZTL's way, by what grounds a membership, it does not: naive sets with Russell's among them are consistent, and R ∈ R stays in quarantine (`consistent`, `russell_quarantine`, `VR/SetsNaive/Ground.lean`). Nothing is wrong with the sets: nesting and self-membership are native (`OpSet.quine_self_mem`). DECIDED by the curator, 2027-01-01: VR stands on ZTL, and VR-Forms stands there too. The formal register is read by what is earned (`VR/Forms/OnZTL.lean`, `[]`): any description whatever; a ∈ ⌜{x : ψ}⌝ has exactly the status of ψ(a) (`comprehension`); nothing is earned and refuted (`consistent`); ⌜R⌝ ∈ ⌜R⌝ is open for good (`russell_permanent`); **Theorem III.1 holds with no hypothesis** (`conservative`: an operational statement has in the formal register exactly the status it has by itself). Corollary III.3 and §V.4 then stand as the paper means them, with "derivable" read as "earned". The ordinary calculus goes into a remark: its first axiom is not earned at R (`first_axiom_open`), and with it the theory is ruined. |
| §IV (realisability) | Russell's class is not realisable | In `Examples.lean` this is a label in a closed list. Now a theorem: a set realises a description if it has exactly the members the description earns; ∅, {a, b} and ⋃a are realised, and no set of VR realises R (`russell_not_realised`). R does its work on VR's sets: ∅ is in it, the set that is its own member is out (`empty_in_russell`, `quine_not_in_russell`). |
| §V.5 | ⋃ₙ tⁿ(ω) is not an operational set | **False.** It is one (`OpSet.mem_omegaTwice`, `[]`). |
| §I.3 | infinity and power set are Things; power set has profile `[propext]` | By the paper's own test both are Acts now: `OpSet.omega`, `OpSet.powerset`, `mem_powerset` are on `[]`. |
| §II.7 | lists ⌜℘_VR(ω)⌝ and ⌜ℝ_VR⌝ as realisable | The Lean predicate knows four names and says `False` of these. |
| §II.6, §V.1 | exactly one formal term for each set; Liouville's theorem needs uncountability | Several descriptions can name one set; Liouville's numbers are explicit. |
| §IX, Obs. 2, 6, 9 | AFA is not realisable | It is, in the core (`isRealisable_AFA`); what is refuted is its reading in Mathlib's well-founded sets. |
| §IX.4 | eighteen objects | The table sums to twenty-one. |
| Part IX, Observation 2 and 7(b) | "the open Conjecture cases"; the content "is mathematically open" | As first formalised both statements are false; as the preprint means them both are theorems: `conjecture_IV_1_definable` (a countable model of ZFC), `conjecture_IV_2_sized`. |
| Observation 3 | conservativity "is not formalised in the Lean cycle" | Since 2026-06 it is, in three storeys (`Forms/Conservativity*.lean`), under the hypothesis that the translation sends every axiom of T₁ to a theorem of T₀. The worked instances are small; the one for the whole of VR-Sets is not formalised. |
| Observation 5 | "The converse (existential → specific) is not provable from the existential alone" | On the closed list of the Lean predicate the converse holds too (`realisable_iff_translate`): the four named sets are in hand. That an existential in general yields no witness is a remark about extraction, not a theorem there. |
| Observation 6, Level 1 | "non-realisability is by absence from the realisability list" | Right, and so it says nothing of the objects: the core itself builds a power set of ω with its full membership law (`OpSet.powerset`). |

## 06 VR-Audit (issued: v1.0.1)

| where | says | should say |
|---|---|---|
| II.1, II.2 | predicates "select operational sub-collections"; "A classical real is computable if there exists …" | In Lean the predicate selects nothing: `IsComputableReal` holds of every real (`isComputableReal_of_any`), because its witnesses are any functions. That it means computability is a reading outside Lean. `IsRecursiveReal` does select; the audit has not been redone with it. |
| III.1 | "g is operational: its values … are computable, and its operator norm is computable" | What the theorem proves is an extension with the same norm; the two other conclusions hold of any functional. That the construction is computable, given computable data, is argued, not checked. |
| III.1, III.3 | with computable data the extension is computable | **False once "computable" selects.** With `IsRecursiveReal` all the hypotheses can hold and the only extension not be computable (`audit_fails_recursively`, `Audit/Limits.lean`): nothing links the dense sequence of the subspace to that of the space. The statement needs uniformly computable data and computable inner products between the two sequences; that this is enough is not proved. |
| III.5, Obs. 4 | the Specker obstruction is avoided; the projection is not a limit | Not shown. Mathlib gets the projection as the limit of a minimising sequence. |
| III.6–7 | 1427 lines against a total of about 600 | Count again. |

## 07 VR-Apparatus (issued: v1.0.0)

| where | says | should say |
|---|---|---|
| II | "`IsComputableReal x : Prop` selects those reals carrying an explicit computable approximation" | It selects every real. As an example of a predicate that cuts something out it does not serve. |
| IV.2–IV.4 | `Factorisable` asserts a computable g and records the computational content | On an operational operand it says exactly that the result is operational (`factorisable_iff`): g may be constant. The witness in IV.4 is `riesz_extension_map` itself. |
| III.1 | `IsModeAOp (f : Q → Q)` for the reference apparatus | In Lean f : Q → Quotient s; the lift is on `[]`. |
| III.5, VI.5 | neither apparatus subsumes the other | The reference form of Mode A is, by definition, a morphism into the quotient with equality. |
| V.2 | the asymmetry of axioms between ZFC and ZFA is structural and irreducible | Overtaken: Anti-Foundation is on `[]` in the core (`OpSet.afa`) and on `[propext, Quot.sound]` with equality. |
| V.5 | membership `fun _ _ => False` as an instance | It cannot be one: extensionality would collapse the quotient. Equality can. |
| VII.2 | twenty-one inherit the standard ceiling | Seventeen; four are `[propext, Quot.sound]`. |

## 08 VR-Algebra (issued: v1.0.0)

| where | says | should say |
|---|---|---|
| I.3, I.4, V.4 | the Hahn–Banach audit gets its witness from Zorn's lemma, for a normed space; Hahn–Banach is equivalent to the Boolean Prime Ideal theorem | The audit is for Hilbert spaces and goes by the Riesz representation (07, IV.7 describes it rightly). Hahn–Banach is weaker than the Boolean Prime Ideal theorem (Pincus; to be looked up before it is printed). |
| VII.3, findings A15, A16 | the choice in two objects is structural and cannot be removed | **False**; removed (`unit_inv_eq`). |
| II.5 | an operational module combines an operational ring and an operational group | The Lean class did not say that they are the module's own ring and group, and admitted a module whose operational elements are not closed under its addition. Repaired (`ring_agrees`, `group_agrees`, `OperationalModule.add_isOperational`). |
| III, I.3 | reuse without change is the strongest confirmation of generality | The marker has no fields and applies to any type and predicate; the content is in the closure laws. There is no "IsOperational field" in it. |
| VII.2, A10 | depth does not raise the axioms | `Ring` is on `[]`, `Field` on `[propext, Quot.sound]`. |
| IV.6, I.3 | thirteen theorems at `[]`; fifteen in all | Eleven; count again before printing. |
| II.1, II.2 | details of the classes | `sub_isOperational` is not a field; additive closure is part of `OperationalRing`; the ZMod instances need n ≠ 0; `instOperationalRingRat` does not exist; `IsOperationalSubgroup` is `IsOperationalAddSubgroup`; nine files, not eight. |

## 12 Choice as an Act (issued: v1.0; the draft v1.0.1 has more)

| where | says | should say |
|---|---|---|
| §1, §3, Finding 6.2 | performed comparisons yield a partial order | A preorder. Antisymmetry up to a bijection is Cantor–Bernstein, which for carriers with an identity relation of their own gives the excluded middle (`bernstein_gives_em`). |
| Table 1, Finding 6.5 | dependent choice carries `[propext]` | `[]` now; the files have moved to `VR/Continuum`. |

## 11 VR on Zero-Trust Logic (issued: v2.0.1)

| where | says | should say |
|---|---|---|
| §6 (new) | VR-Forms is named among the wings that moved | Its proofs moved; the calculus it describes did not, until `VR/Forms/OnZTL.lean` (2027-01-01, `[]`). Add a section: the formal register on ZTL, unrestricted descriptions, Russell open for good, Theorem III.1 without a hypothesis. |
| abstract, §2 | F carries a separation, at a finite stage | F carries a refutation. There are two different sets that no finite stage tells apart (`refuted_at_no_finite_stage`, `VR/SetsOp/NoFiniteStage.lean`, `[]`). |
| abstract, §5, §8 | the stage court "coincides with ZTL's global supervaluation", a theorem | The theorem (`stage_eq_super`) equates all branches through a stage with all words of a fixed length that extend it, for any property of words. That this is ZTL's supervaluation is a reading. |
| §7 | "in every dimension a point moved by less than any given tolerance … every such map" | Name the map: uniformly continuous with its modulus, sending the rational points of the cube into the cube (`brouwerN`). |
| §6 | no entry of the crosswalk for `VR` is "not ported" | Four are, by design (`tower…`, `SetsOp/PowerLimits`). |

## Read in full and compared

All ten, by three readers, on 2027-01-01. Not checked: the claims about the literature, the counts of lines, the old tags.
