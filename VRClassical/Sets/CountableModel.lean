-- VR-Sets: Question 1 of §IX.1, in the form the preprint asks it, and answered.
--
-- «Does there exist a countable set M, closed under all ZFC operations, such that the ZFC axioms hold when quantified over M?»
-- `Conjecture_IV_1_Statement` put replacement for ALL Lean functions M → M there, and so is false (`ConjecturesAsStated.lean`).
-- The axiom of ZFC is a schema: one axiom for every FORMULA of the language of ∈, with parameters.  So formalised
-- (`CountableZFC`) the answer is yes: `conjecture_IV_1_definable`.  The proof is the textbook one, Löwenheim–Skolem downward:
-- a countable elementary part of the universe, in which every axiom is then read off.
--
-- Classical through and through (Mathlib's model theory): [propext, Classical.choice, Quot.sound].  M is not claimed to be transitive.
import VRClassical.Sets.Modes
import Mathlib.ModelTheory.Satisfiability
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.ModelTheory.ElementaryMaps

namespace VR.Sets

open FirstOrder Language Cardinal

/-- the one symbol of set theory -/
inductive MemRel : ℕ → Type
  | mem : MemRel 2

/-- the language of ∈ -/
def LSet : Language.{0, 0} := ⟨fun _ => Empty, MemRel⟩

abbrev memR : LSet.Relations 2 := MemRel.mem

/-- a structure for the language of ∈ is a relation -/
@[reducible] def memStructure {M : Type*} (r : M → M → Prop) : LSet.Structure M where
  funMap := fun f => (f : Empty).elim
  RelMap := fun {_} R => match R with
    | MemRel.mem => fun v => r (v 0) (v 1)

/-- **ZFC holds when quantified over M**, where membership is that of the images under `embed`: extensionality, empty set,
foundation, pairing, union, power set, infinity, separation and replacement for every FORMULA with parameters from M, and choice
(a set that meets every member of a disjoint family of non-empty sets in exactly one element). -/
def ZFCOver (M : Type) (embed : M ↪ OSet.{0}) : Prop :=
  letI : LSet.Structure M := memStructure fun x y => embed x ∈ embed y
  (∀ a b : M, (∀ x : M, embed x ∈ embed a ↔ embed x ∈ embed b) → a = b) ∧
  (∃ e : M, ∀ x : M, embed x ∉ embed e) ∧
  (∀ a : M, (∃ x : M, embed x ∈ embed a) →
    ∃ x : M, embed x ∈ embed a ∧ ∀ y : M, embed y ∈ embed x → embed y ∉ embed a) ∧
  (∀ a b : M, ∃ p : M, ∀ x : M, embed x ∈ embed p ↔ (x = a ∨ x = b)) ∧
  (∀ a : M, ∃ u : M, ∀ x : M, embed x ∈ embed u ↔ ∃ c : M, embed c ∈ embed a ∧ embed x ∈ embed c) ∧
  (∀ a : M, ∃ p : M, ∀ x : M, embed x ∈ embed p ↔ ∀ y : M, embed y ∈ embed x → embed y ∈ embed a) ∧
  (∃ w : M, (∃ e : M, embed e ∈ embed w ∧ ∀ x : M, embed x ∉ embed e) ∧
    ∀ n : M, embed n ∈ embed w → ∃ s : M, embed s ∈ embed w ∧ ∀ x : M, embed x ∈ embed s ↔ (embed x ∈ embed n ∨ x = n)) ∧
  (∀ (k : ℕ) (φ : LSet.Formula (Fin k ⊕ Fin 1)) (p : Fin k → M) (a : M),
    ∃ b : M, ∀ x : M, embed x ∈ embed b ↔ (embed x ∈ embed a ∧ φ.Realize (Sum.elim p ![x]))) ∧
  (∀ (k : ℕ) (φ : LSet.Formula (Fin k ⊕ Fin 2)) (p : Fin k → M) (a : M),
    (∀ y : M, embed y ∈ embed a → ∃! x : M, φ.Realize (Sum.elim p ![y, x])) →
    ∃ b : M, ∀ x : M, embed x ∈ embed b ↔ ∃ y : M, embed y ∈ embed a ∧ φ.Realize (Sum.elim p ![y, x])) ∧
  (∀ a : M, (∀ x : M, embed x ∈ embed a → ∃ y : M, embed y ∈ embed x) →
    (∀ x y z : M, embed x ∈ embed a → embed y ∈ embed a → embed z ∈ embed x → embed z ∈ embed y → x = y) →
    ∃ c : M, ∀ x : M, embed x ∈ embed a → ∃! y : M, embed y ∈ embed x ∧ embed y ∈ embed c)

/-- **Question 1, as the preprint asks it**: a countable M over which ZFC holds. -/
def CountableZFC : Prop := ∃ (M : Type) (_ : Countable M) (embed : M ↪ OSet.{0}), ZFCOver M embed

/-! ## The universe itself, axiom by axiom, in the shape a formula can say -/

instance universeStructure : LSet.Structure ZFSet.{0} := memStructure (· ∈ ·)

section Proof

variable {n : ℕ} {α : Type}

/-- s ∈ t as a formula -/
abbrev mm (s t : LSet.Term (α ⊕ Fin n)) : LSet.BoundedFormula α n := Relations.boundedFormula₂ (L := LSet) memR s t
/-- a free variable -/
abbrev fr (i : α) : LSet.Term (α ⊕ Fin n) := Term.var (Sum.inl i)

/-- φ(parameters, ·…) set into a context of n bound variables, its own ones read at g -/
def place {k m : ℕ} (g : Fin m → Fin n) (φ : LSet.Formula (Fin k ⊕ Fin m)) : LSet.BoundedFormula (Fin (k + 1)) n :=
  BoundedFormula.relabel (n := n) (k := 0) (fun s => s.elim (fun i => Sum.inl i.castSucc) (fun j => Sum.inr (g j))) φ

theorem realize_place {M : Type*} [LSet.Structure M] {k m : ℕ} (g : Fin m → Fin n) (φ : LSet.Formula (Fin k ⊕ Fin m))
    (v : Fin (k + 1) → M) (xs : Fin n → M) :
    (place g φ).Realize v xs ↔ φ.Realize (Sum.elim (fun i => v i.castSucc) (xs ∘ g)) := by
  unfold place Formula.Realize
  rw [show (BoundedFormula.relabel (n := n) (k := 0) _ φ).Realize v xs ↔ _ from BoundedFormula.realize_relabel]
  refine iff_of_eq (congrArg₂ _ ?_ (Subsingleton.elim _ _))
  funext s
  rcases s with i | j <;> rfl

theorem replace_class (G : OSet.{0} → OSet.{0} → Prop) (a : OSet.{0}) (h : ∀ y ∈ a, ∃! x, G y x) :
    ∃ b : OSet.{0}, ∀ x, x ∈ b ↔ ∃ y, y ∈ a ∧ G y x := by
  classical
  let F : OSet.{0} → OSet.{0} := fun y => if e : ∃ x, G y x then e.choose else ∅
  have hF : ∀ y ∈ a, G y (F y) := fun y hy => by
    have e := (h y hy).exists
    show G y (if e : _ then _ else _)
    rw [dif_pos e]; exact e.choose_spec
  refine ⟨osetReplacement F a, fun x => (Theorem_III_7_Replacement F a x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, hF y hy⟩
  · rintro ⟨y, hy, g⟩; exact ⟨y, hy, (h y hy).unique (hF y hy) g⟩

/-! ## What an elementary part of the universe inherits -/

variable {M : Type} [LSet.Structure M] (f : M ↪ₑ[LSet] OSet.{0})

theorem rel_iff (x y : M) : Structure.RelMap (L := LSet) memR ![x, y] ↔ f x ∈ f y := by
  have h := f.map_rel memR ![x, y]
  have e : (f ∘ ![x, y] : Fin 2 → OSet.{0}) = ![f x, f y] := by funext i; exact match i with | 0 => rfl | 1 => rfl
  rw [e] at h
  exact h.symm

theorem real_mm {N : Type*} [LSet.Structure N] (s t : LSet.Term (α ⊕ Fin n)) (v : α → N) (xs : Fin n → N) :
    (mm s t).Realize v xs ↔ Structure.RelMap (L := LSet) memR ![s.realize (Sum.elim v xs), t.realize (Sum.elim v xs)] :=
  BoundedFormula.realize_rel₂

theorem univ_rel (x y : OSet.{0}) : Structure.RelMap (L := LSet) memR ![x, y] ↔ x ∈ y := Iff.rfl

/-- carry a formula with parameters from M down from the universe -/
theorem down {k : ℕ} (φ : LSet.Formula (Fin k)) (v : Fin k → M) (h : φ.Realize (f ∘ v)) : φ.Realize v := (f.map_formula φ v).1 h

theorem inh_ext (a b : M) (h : ∀ x : M, f x ∈ f a ↔ f x ∈ f b) : a = b := by
  let φ : LSet.Formula (Fin 2) := ∀' ((mm (&0) (fr 0)).iff (mm (&0) (fr 1)))
  have h1 : φ.Realize ![a, b] := by
    simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_iff, real_mm]
    intro x
    exact (rel_iff f x a).trans ((h x).trans (rel_iff f x b).symm)
  have h2 := (f.map_formula φ ![a, b]).2 h1
  simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_iff, real_mm] at h2
  exact f.injective (ZFSet.ext fun x => h2 x)

theorem inh_empty : ∃ e : M, ∀ x : M, f x ∉ f e := by
  let φ : LSet.Formula (Fin 0) := ∃' ∀' (mm (&1) (&0)).not
  have h1 : φ.Realize (f ∘ (![] : Fin 0 → M)) := by
    simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_not, real_mm]
    exact ⟨∅, fun x => ZFSet.notMem_empty x⟩
  have h2 := down f φ _ h1
  simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_not, real_mm] at h2
  obtain ⟨e, he⟩ := h2
  exact ⟨e, fun x hx => he x ((rel_iff f x e).2 hx)⟩

theorem inh_pair (a b : M) : ∃ p : M, ∀ x : M, f x ∈ f p ↔ (x = a ∨ x = b) := by
  let φ : LSet.Formula (Fin 2) := ∃' ∀' ((mm (&1) (&0)).iff ((&1 =' fr 0) ⊔ (&1 =' fr 1)))
  have h1 : φ.Realize (f ∘ ![a, b]) := by
    simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
      BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, real_mm]
    exact ⟨{f a, f b}, fun x => ZFSet.mem_pair⟩
  have h2 := down f φ _ h1
  simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
      BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, real_mm] at h2
  obtain ⟨p, hp⟩ := h2
  exact ⟨p, fun x => (rel_iff f x p).symm.trans (hp x)⟩

theorem inh_union (a : M) : ∃ u : M, ∀ x : M, f x ∈ f u ↔ ∃ c : M, f c ∈ f a ∧ f x ∈ f c := by
  let φ : LSet.Formula (Fin 1) := ∃' ∀' ((mm (&1) (&0)).iff (∃' (mm (&2) (fr 0) ⊓ mm (&1) (&2))))
  have h1 : φ.Realize (f ∘ ![a]) := by
    simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, real_mm]
    exact ⟨ZFSet.sUnion (f a), fun x => ZFSet.mem_sUnion⟩
  have h2 := down f φ _ h1
  simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, real_mm] at h2
  obtain ⟨u, hu⟩ := h2
  exact ⟨u, fun x => (rel_iff f x u).symm.trans ((hu x).trans
    (exists_congr fun c => and_congr (rel_iff f c a) (rel_iff f x c)))⟩

theorem inh_power (a : M) : ∃ p : M, ∀ x : M, f x ∈ f p ↔ ∀ y : M, f y ∈ f x → f y ∈ f a := by
  let φ : LSet.Formula (Fin 1) := ∃' ∀' ((mm (&1) (&0)).iff (∀' (mm (&2) (&1) ⟹ mm (&2) (fr 0))))
  have h1 : φ.Realize (f ∘ ![a]) := by
    simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
      BoundedFormula.realize_imp, real_mm]
    exact ⟨ZFSet.powerset (f a), fun x => ZFSet.mem_powerset.trans Iff.rfl⟩
  have h2 := down f φ _ h1
  simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
      BoundedFormula.realize_imp, real_mm] at h2
  obtain ⟨p, hp⟩ := h2
  exact ⟨p, fun x => (rel_iff f x p).symm.trans ((hp x).trans
    (forall_congr' fun y => imp_congr (rel_iff f y x) (rel_iff f y a)))⟩

theorem inh_infinity : ∃ w : M, (∃ e : M, f e ∈ f w ∧ ∀ x : M, f x ∉ f e) ∧
    ∀ n : M, f n ∈ f w → ∃ s : M, f s ∈ f w ∧ ∀ x : M, f x ∈ f s ↔ (f x ∈ f n ∨ x = n) := by
  let φ : LSet.Formula (Fin 0) := ∃' ((∃' (mm (&1) (&0) ⊓ ∀' (mm (&2) (&1)).not)) ⊓
    ∀' (mm (&1) (&0) ⟹ ∃' (mm (&2) (&0) ⊓ ∀' ((mm (&3) (&2)).iff (mm (&3) (&1) ⊔ (&3 =' &1))))))
  have h1 : φ.Realize (f ∘ (![] : Fin 0 → M)) := by
    simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_not,
      BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
      BoundedFormula.realize_bdEqual, real_mm]
    exact ⟨ZFSet.omega, ⟨∅, ZFSet.omega_zero, fun x => ZFSet.notMem_empty x⟩,
      fun n hn => ⟨insert n n, ZFSet.omega_succ hn, fun x => ZFSet.mem_insert_iff.trans or_comm⟩⟩
  have h2 := down f φ _ h1
  simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_not,
      BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
      BoundedFormula.realize_bdEqual, real_mm] at h2
  obtain ⟨w, ⟨e, he, hn⟩, hs⟩ := h2
  refine ⟨w, ⟨e, (rel_iff f e w).1 he, fun x hx => hn x ((rel_iff f x e).2 hx)⟩, fun n hn => ?_⟩
  obtain ⟨s, h, hx⟩ := hs n ((rel_iff f n w).2 hn)
  exact ⟨s, (rel_iff f s w).1 h, fun x => (rel_iff f x s).symm.trans ((hx x).trans (or_congr (rel_iff f x n) Iff.rfl))⟩

omit [LSet.Structure M] in
/-- the parameters and, last, the set a -/
theorem snoc_params {k : ℕ} (p : Fin k → M) (a : M) : (fun i : Fin k => (Fin.snoc p a : Fin (k + 1) → M) i.castSucc) = p := by
  funext i; exact Fin.snoc_castSucc (α := fun _ => M) a p i

omit [LSet.Structure M] in
theorem snoc_last {k : ℕ} (p : Fin k → M) (a : M) : (Fin.snoc p a : Fin (k + 1) → M) (Fin.last k) = a :=
  Fin.snoc_last (α := fun _ => M) a p

/-- the same values, written two ways -/
theorem same_values {N : Type*} [LSet.Structure N] {k m : ℕ} (φ : LSet.Formula (Fin k ⊕ Fin m)) (q : Fin k → N) {t t' : Fin m → N}
    (h : φ.Realize (Sum.elim q t)) (e : t = t') : φ.Realize (Sum.elim q t') := e ▸ h

theorem inh_separation {k : ℕ} (φ : LSet.Formula (Fin k ⊕ Fin 1)) (p : Fin k → M) (a : M) :
    ∃ b : M, ∀ x : M, f x ∈ f b ↔ (f x ∈ f a ∧ φ.Realize (Sum.elim p ![x])) := by
  let ψ : LSet.Formula (Fin (k + 1)) := ∃' ∀' ((mm (&1) (&0)).iff (mm (&1) (fr (Fin.last k)) ⊓ place ![1] φ))
  have h1 : ψ.Realize (f ∘ (Fin.snoc p a : Fin (k + 1) → M)) := by
    simp only [ψ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, real_mm]
    let P : OSet.{0} → Prop := fun x => φ.Realize (Sum.elim (fun i => (f ∘ (Fin.snoc p a : Fin (k + 1) → M)) i.castSucc) ![x])
    let A : OSet.{0} := f ((Fin.snoc p a : Fin (k + 1) → M) (Fin.last k))
    refine ⟨ZFSet.sep P A, fun x => ?_⟩
    rw [realize_place]
    constructor
    · intro h
      have h' : x ∈ ZFSet.sep P A := h
      exact ⟨(ZFSet.mem_sep.1 h').1, same_values φ _ (ZFSet.mem_sep.1 h').2 (by funext i; exact match i with | 0 => rfl)⟩
    · intro h
      have h' : x ∈ ZFSet.sep P A := ZFSet.mem_sep.2 ⟨h.1, same_values φ _ h.2 (by funext i; exact match i with | 0 => rfl)⟩
      exact h'
  have h2 := down f ψ _ h1
  simp only [ψ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, real_mm] at h2
  obtain ⟨b, hb⟩ := h2
  refine ⟨b, fun x => (rel_iff f x b).symm.trans ((hb x).trans (and_congr ?_ ?_))⟩
  · show Structure.RelMap (L := LSet) memR ![x, (Fin.snoc p a : Fin (k + 1) → M) (Fin.last k)] ↔ _
    rw [snoc_last]; exact rel_iff f x a
  · rw [realize_place, snoc_params]
    exact iff_of_eq (congrArg _ (congrArg _ (funext fun i => match i with | 0 => rfl)))

theorem inh_replacement {k : ℕ} (φ : LSet.Formula (Fin k ⊕ Fin 2)) (p : Fin k → M) (a : M)
    (h : ∀ y : M, f y ∈ f a → ∃! x : M, φ.Realize (Sum.elim p ![y, x])) :
    ∃ b : M, ∀ x : M, f x ∈ f b ↔ ∃ y : M, f y ∈ f a ∧ φ.Realize (Sum.elim p ![y, x]) := by
  let A {n : ℕ} : LSet.Term (Fin (k + 1) ⊕ Fin n) := fr (Fin.last k)
  let ψ : LSet.Formula (Fin (k + 1)) :=
    (∀' (mm (&0) A ⟹ ∃' (place ![0, 1] φ ⊓ ∀' (place ![0, 2] φ ⟹ (&2 =' &1))))) ⟹
      ∃' ∀' ((mm (&1) (&0)).iff (∃' (mm (&2) A ⊓ place ![2, 1] φ)))
  have h1 : ψ.Realize (f ∘ (Fin.snoc p a : Fin (k + 1) → M)) := by
    simp only [ψ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, real_mm, realize_place]
    intro fn
    obtain ⟨b, hb⟩ := replace_class (fun y x => φ.Realize (Sum.elim (fun i => (f ∘ (Fin.snoc p a : Fin (k + 1) → M)) i.castSucc) ![y, x]))
      (f ((Fin.snoc p a : Fin (k + 1) → M) (Fin.last k))) fun y hy => by
        obtain ⟨x, g, u⟩ := fn y hy
        exact ⟨x, same_values φ _ g (by funext i; exact match i with | 0 => rfl | 1 => rfl), fun z hz => u z (same_values φ _ hz (by funext i; exact match i with | 0 => rfl | 1 => rfl))⟩
    refine ⟨b, fun x => ?_⟩
    constructor
    · intro h
      obtain ⟨y, hy, g⟩ := (hb x).1 h
      exact ⟨y, hy, same_values φ _ g (by funext i; exact match i with | 0 => rfl | 1 => rfl)⟩
    · rintro ⟨y, hy, g⟩
      exact (hb x).2 ⟨y, hy, same_values φ _ g (by funext i; exact match i with | 0 => rfl | 1 => rfl)⟩
  have h2 := down f ψ _ h1
  simp only [ψ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, real_mm, realize_place,
      snoc_params] at h2
  have at_a : ∀ y : M, Structure.RelMap (L := LSet) memR ![y, (Fin.snoc p a : Fin (k + 1) → M) (Fin.last k)] ↔ f y ∈ f a := fun y => by
    rw [snoc_last]; exact rel_iff f y a
  obtain ⟨b, hb⟩ := h2 fun y hy => by
    obtain ⟨x, g, u⟩ := h y ((at_a y).1 hy)
    exact ⟨x, same_values φ _ g (by funext i; exact match i with | 0 => rfl | 1 => rfl), fun z hz => u z (same_values φ _ hz (by funext i; exact match i with | 0 => rfl | 1 => rfl))⟩
  refine ⟨b, fun x => (rel_iff f x b).symm.trans ((hb x).trans (exists_congr fun y => and_congr (at_a y) ?_))⟩
  exact ⟨fun g => same_values φ _ g (by funext i; exact match i with | 0 => rfl | 1 => rfl), fun g => same_values φ _ g (by funext i; exact match i with | 0 => rfl | 1 => rfl)⟩

theorem inh_choice (a : M) (ne : ∀ x : M, f x ∈ f a → ∃ y : M, f y ∈ f x)
    (dj : ∀ x y z : M, f x ∈ f a → f y ∈ f a → f z ∈ f x → f z ∈ f y → x = y) :
    ∃ c : M, ∀ x : M, f x ∈ f a → ∃! y : M, f y ∈ f x ∧ f y ∈ f c := by
  let φ : LSet.Formula (Fin 1) := (∀' (mm (&0) (fr 0) ⟹ ∃' mm (&1) (&0))) ⟹
    (∀' ∀' ∀' (mm (&0) (fr 0) ⟹ mm (&1) (fr 0) ⟹ mm (&2) (&0) ⟹ mm (&2) (&1) ⟹ (&0 =' &1))) ⟹
    ∃' ∀' (mm (&1) (fr 0) ⟹ ∃' ((mm (&2) (&1) ⊓ mm (&2) (&0)) ⊓ ∀' (mm (&3) (&1) ⟹ mm (&3) (&0) ⟹ (&3 =' &2))))
  have h1 : φ.Realize (f ∘ ![a]) := by
    simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, real_mm]
    intro ne dj
    have pk : ∀ x : OSet.{0}, x ∈ f a → Classical.epsilon (fun y : OSet.{0} => y ∈ x) ∈ x := fun x hx =>
      Classical.epsilon_spec (p := fun y : OSet.{0} => y ∈ x) (ne x hx)
    let e : OSet.{0} → OSet.{0} := fun x => Classical.epsilon (fun z : OSet.{0} => z ∈ x)
    let C : OSet.{0} := ZFSet.sep (fun y => ∃ x ∈ f a, y = e x) (ZFSet.sUnion (f a))
    have inC : ∀ x : OSet.{0}, x ∈ f a → e x ∈ C := fun x hx =>
      ZFSet.mem_sep.2 ⟨ZFSet.mem_sUnion.2 ⟨x, hx, pk x hx⟩, x, hx, rfl⟩
    have only : ∀ x z : OSet.{0}, x ∈ f a → z ∈ x → z ∈ C → z = e x := fun x z hx hz hc => by
      obtain ⟨_, x', hx', q⟩ := ZFSet.mem_sep.1 hc
      have hz' : z ∈ x' := by rw [q]; exact pk x' hx'
      have same : x = x' := dj x x' z hx hx' hz hz'
      rw [same]; exact q
    exact ⟨C, fun x hx => ⟨e x, ⟨pk x hx, inC x hx⟩, fun z hz hc => only x z hx hz hc⟩⟩
  have h2 := down f φ _ h1
  simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, real_mm] at h2
  obtain ⟨c, hc⟩ := h2 (fun x hx => (ne x ((rel_iff f x a).1 hx)).imp fun y hy => (rel_iff f y x).2 hy)
    (fun x y z hx hy hzx hzy => dj x y z ((rel_iff f x a).1 hx) ((rel_iff f y a).1 hy) ((rel_iff f z x).1 hzx) ((rel_iff f z y).1 hzy))
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨y, ⟨hy, hyc⟩, u⟩ := hc x ((rel_iff f x a).2 hx)
  exact ⟨y, ⟨(rel_iff f y x).1 hy, (rel_iff f y c).1 hyc⟩, fun z hz => u z ((rel_iff f z x).2 hz.1) ((rel_iff f z c).2 hz.2)⟩

theorem inh_foundation (a : M) (h : ∃ x : M, f x ∈ f a) :
    ∃ x : M, f x ∈ f a ∧ ∀ y : M, f y ∈ f x → f y ∉ f a := by
  have wf : WellFounded fun x y : M => f x ∈ f y := InvImage.wf f ZFSet.mem_wf
  exact ⟨wf.min {x | f x ∈ f a} h, wf.min_mem {x | f x ∈ f a} h, fun y hy hya => wf.not_lt_min {x | f x ∈ f a} hya hy⟩

end Proof

/-- two structures for the language of ∈ with the same relation are one -/
theorem structure_eq {M : Type} (S : LSet.Structure M) (r : M → M → Prop)
    (h : ∀ x y, @Structure.RelMap LSet M S 2 memR ![x, y] ↔ r x y) : S = memStructure r := by
  apply Structure.ext
  · funext n g; exact (g : Empty).elim
  · funext n R v
    cases R with
    | mem =>
      have e : v = ![v 0, v 1] := funext fun i => match i with | 0 => rfl | 1 => rfl
      refine propext ?_
      show @Structure.RelMap LSet M S 2 memR v ↔ r (v 0) (v 1)
      rw [e]; exact h _ _

/-- **An elementary part of the universe is a model of ZFC** -/
theorem zfc_over_elementary {M : Type} [S : LSet.Structure M] (f : M ↪ₑ[LSet] OSet.{0}) : ZFCOver M ⟨f, f.injective⟩ := by
  have e : S = memStructure fun x y : M => f x ∈ f y := structure_eq _ _ fun x y => rel_iff f x y
  refine ⟨inh_ext f, inh_empty f, inh_foundation f, inh_pair f, inh_union f, inh_power f, inh_infinity f, ?_, ?_, inh_choice f⟩
  · intro k φ p a
    change ∃ b : M, ∀ x : M, f x ∈ f b ↔
      (f x ∈ f a ∧ @Formula.Realize LSet M (memStructure fun x y => f x ∈ f y) _ φ (Sum.elim p ![x]))
    rw [← e]
    exact inh_separation f φ p a
  · intro k φ p a
    change (∀ y : M, f y ∈ f a → ∃! x : M, @Formula.Realize LSet M (memStructure fun x y => f x ∈ f y) _ φ (Sum.elim p ![y, x])) →
      ∃ b : M, ∀ x : M, f x ∈ f b ↔
        ∃ y : M, f y ∈ f a ∧ @Formula.Realize LSet M (memStructure fun x y => f x ∈ f y) _ φ (Sum.elim p ![y, x])
    rw [← e]
    exact inh_replacement f φ p a

/-- **Question 1 of the preprint (Conjecture IV.1, with replacement as ZFC has it) is answered: yes.** There is a countable M,
embedded in the universe of VR-Sets, over which every axiom of ZFC holds. -/
theorem conjecture_IV_1_definable : CountableZFC := by
  have small : LSet.card ≤ ℵ₀ := by
    have : Countable LSet.Symbols := by
      have h : ∀ n, Countable (LSet.Functions n) := fun n => (inferInstance : Countable Empty)
      have h' : ∀ n, Countable (LSet.Relations n) := fun n =>
        ⟨⟨fun _ => 0, fun a b _ => by cases a; cases b; rfl⟩⟩
      exact inferInstanceAs (Countable ((Σ n, LSet.Functions n) ⊕ (Σ n, LSet.Relations n)))
    exact Cardinal.mk_le_aleph0
  have : Infinite OSet.{0} := Infinite.of_injective (fun n : ℕ => (Ordinal.toZFSet (n : Ordinal.{0}) : OSet.{0}))
    fun a b h => by exact_mod_cast Ordinal.toZFSet_injective h
  obtain ⟨N, ⟨f⟩, hN⟩ := exists_elementaryEmbedding_card_eq_of_le LSet OSet.{0} (ℵ₀ : Cardinal.{0}) le_rfl
    (by simpa using small) (by simp)
  exact ⟨N, Cardinal.mk_le_aleph0_iff.1 hN.le, ⟨f, f.injective⟩, zfc_over_elementary f⟩

#print axioms conjecture_IV_1_definable

end VR.Sets
