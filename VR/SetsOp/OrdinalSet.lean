-- VR/SetsOp/OrdinalSet.lean
-- The tree-ordinals as real sets of VR: the ordinal `b` is the set of the ordinals below it (von Neumann's picture).
--
-- EARNED: membership is the strict order (`mem_iff_lt`), inclusion is the order (`subset_iff_le`), identity of the sets is
-- identity of the ordinals (`equiv_iff_eqv`); the ordinals of this kind form ONE set of VR (`allOrd`), it is transitive, it is
-- not one of them (`allOrd_not_ordinal`), and no list of names covers it (`allOrd_not_listed`).  No power set is used: the
-- index is the inductive type `Ord`, so the Agda twin stays at the lowest level too.
-- LIMIT: "no list" is about a sequence of NAMES (`Nat → Ord`).  From a sequence of bare sets, each merely known to be some
-- ordinal, picking the names is countable choice.  Nothing says that `allOrd` is ZFC's ω₁ or the next size after ω.
-- Prediction frozen first: notes_limits/PREDICTION_20261222.md, P8.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.SetsOp.Ordinal
import VR.SetsOp.Power

namespace VRCycle.SetsOp.Ord

set_option genInjectivity false

/-- `{R(a) | a < b}`, by recursion on the accessibility of `b`. -/
noncomputable def setOf (b : Ord) (h : Acc Lt b) : OpSet.{0} :=
  Acc.rec (motive := fun _ _ => OpSet.{0}) (fun b _ ih => OpSet.sup (fun p : {a : Ord // Lt a b} => ih p.1 p.2)) h

theorem setOf_eq (b : Ord) (h : Acc Lt b) :
    setOf b h = OpSet.sup (fun p : {a : Ord // Lt a b} => setOf p.1 (h.inv p.2)) := by
  cases h; rfl

/-- The ordinal `b` as a set. -/
noncomputable def toSet (b : Ord) : OpSet.{0} := setOf b (lt_wf.apply b)

theorem mem_toSet (z : OpSet.{0}) (b : Ord) : z.Mem (toSet b) ↔ ∃ a, Lt a b ∧ z.Equiv (toSet a) := by
  have e : toSet b = OpSet.sup (fun p : {a : Ord // Lt a b} => toSet p.1) := setOf_eq b _
  rw [e]
  exact Iff.trans (OpSet.mem_sup _ z) ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨a, l, h⟩ => ⟨⟨a, l⟩, h⟩⟩

theorem mem_of_lt {a b : Ord} (h : Lt a b) : (toSet a).Mem (toSet b) :=
  (mem_toSet _ b).2 ⟨a, h, OpSet.Equiv.refl _⟩

theorem subset_of_le {a b : Ord} (h : Le a b) : (toSet a).Subset (toSet b) := fun z hz =>
  match (mem_toSet z a).1 hz with
  | ⟨c, hc, e⟩ => (mem_toSet z b).2 ⟨c, le_trans (a := succ c) hc h, e⟩

theorem subset_of_equiv {x y : OpSet.{0}} (h : x.Equiv y) : x.Subset y := fun z hz =>
  (OpSet.equiv_iff_same_mem.1 h z).1 hz

theorem le_of_subset : ∀ (a b : Ord), (toSet a).Subset (toSet b) → Le a b
  | zero, _, _ => True.intro
  | succ a, b, h =>
      match (mem_toSet _ b).1 (h _ (mem_of_lt (lt_succ a))) with
      | ⟨c, hc, e⟩ => le_trans (a := succ a) (b := succ c) (le_of_subset a c (subset_of_equiv e)) hc
  | lim f, b, h => fun n => le_of_subset (f n) b fun z hz => h z (subset_of_le (le_lim f n) z hz)

/-- **Inclusion is the order.** -/
theorem subset_iff_le (a b : Ord) : (toSet a).Subset (toSet b) ↔ Le a b := ⟨le_of_subset a b, subset_of_le⟩

/-- **Membership is the strict order.** -/
theorem mem_iff_lt (a b : Ord) : (toSet a).Mem (toSet b) ↔ Lt a b :=
  ⟨fun h => match (mem_toSet _ b).1 h with
    | ⟨c, hc, e⟩ => le_trans (a := succ a) (b := succ c) (le_of_subset a c (subset_of_equiv e)) hc, mem_of_lt⟩

/-- **The same set exactly when the same ordinal.** -/
theorem equiv_iff_eqv (a b : Ord) : (toSet a).Equiv (toSet b) ↔ Eqv a b :=
  ⟨fun h => ⟨le_of_subset a b (subset_of_equiv h), le_of_subset b a (subset_of_equiv h.symm)⟩,
   fun h => OpSet.equiv_iff_same_mem.2 fun z => ⟨subset_of_le h.1 z, subset_of_le h.2 z⟩⟩

/-- All these ordinals together, as one set. -/
noncomputable def allOrd : OpSet.{0} := OpSet.sup toSet

theorem mem_allOrd (z : OpSet.{0}) : z.Mem allOrd ↔ ∃ a, z.Equiv (toSet a) := OpSet.mem_sup toSet z

/-- Members of members are members: with `mem_iff_lt`, the picture of an ordinal. -/
theorem allOrd_transitive (y z : OpSet.{0}) (hy : y.Mem allOrd) (hz : z.Mem y) : z.Mem allOrd :=
  match (mem_allOrd y).1 hy with
  | ⟨b, e⟩ => match (mem_toSet z b).1 (subset_of_equiv e z hz) with
    | ⟨a, _, h⟩ => (mem_allOrd z).2 ⟨a, h⟩

/-- It is beyond all of them: not one of its own members. -/
theorem allOrd_not_ordinal (a : Ord) : ¬ allOrd.Equiv (toSet a) := fun h =>
  lt_irrefl a (le_of_lt ((mem_iff_lt (succ a) a).1 (subset_of_equiv h _ ((mem_allOrd _).2 ⟨succ a, OpSet.Equiv.refl _⟩))))

/-- **No list of names covers it.** -/
theorem allOrd_not_listed (e : Nat → Ord) : ∃ z : OpSet.{0}, z.Mem allOrd ∧ ∀ n, ¬ (toSet (e n)).Equiv z :=
  match ord_not_enumerable e with
  | ⟨a, h⟩ => ⟨toSet a, (mem_allOrd _).2 ⟨a, OpSet.Equiv.refl _⟩, fun n g => h n ((equiv_iff_eqv (e n) a).1 g)⟩

#print axioms mem_iff_lt
#print axioms subset_iff_le
#print axioms equiv_iff_eqv
#print axioms allOrd_transitive
#print axioms allOrd_not_ordinal
#print axioms allOrd_not_listed

end VRCycle.SetsOp.Ord
