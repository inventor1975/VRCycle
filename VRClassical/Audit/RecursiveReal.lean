-- VR-Audit: a predicate that does separate the computable reals.
--
-- `IsComputableReal` (Computable.lean) holds of every real, since its witnesses are any functions (`isComputableReal_of_any`).  The
-- texts of 2026 said that Lean has no predicate that separates computable functions from the others.  Mathlib has one, `Computable`.
-- With it the restriction is stated here in one definition, and it cuts: the reals it admits are countable, so some real is not
-- among them (`exists_not_recursive`), while every rational is (`isRecursiveReal_rat`).
-- Found by an adversarial reader on 2027-01-01.  The Hahn–Banach audit is NOT redone with this predicate.
import VRClassical.Audit.Computable
import Mathlib.Computability.PartrecCode
import Mathlib.Analysis.Real.Cardinality

namespace VR.Audit

/-- the fraction p/(q+1) -/
noncomputable def frac (a : ℤ × ℕ) : ℝ := (a.1 : ℝ) / ((a.2 : ℝ) + 1)

/-- **x is a computable real**: fractions found by a program, with a modulus of convergence found by a program. -/
def IsRecursiveReal (x : ℝ) : Prop :=
  ∃ (alg : ℕ → ℤ × ℕ) (mod : ℕ → ℕ), Computable alg ∧ Computable mod ∧
    ∀ n k : ℕ, mod n ≤ k → |frac (alg k) - x| ≤ 1 / 2 ^ n

theorem IsRecursiveReal.isComputableReal {x : ℝ} (_h : IsRecursiveReal x) : IsComputableReal x := isComputableReal_of_any x

theorem isRecursiveReal_frac (a : ℤ × ℕ) : IsRecursiveReal (frac a) :=
  ⟨fun _ => a, fun _ => 0, Computable.const a, Computable.const 0, fun n k _ => by simp⟩

theorem isRecursiveReal_rat (q : ℚ) : IsRecursiveReal (q : ℝ) := by
  have h : frac (q.num, q.den - 1) = (q : ℝ) := by
    have hd : ((q.den - 1 : ℕ) : ℝ) + 1 = (q.den : ℝ) := by
      have := q.den_pos
      exact_mod_cast Nat.sub_add_cancel this
    show (q.num : ℝ) / (((q.den - 1 : ℕ) : ℝ) + 1) = q
    rw [hd]; exact (Rat.cast_def q).symm
  exact h ▸ isRecursiveReal_frac _

/-- the programs are countably many, and so are the functions they compute -/
theorem countable_computable {σ : Type*} [Primcodable σ] : Countable {f : ℕ → σ // Computable f} := by
  let g : {f : ℕ → σ // Computable f} → Nat.Partrec.Code := fun f =>
    (Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 (Computable.encode.comp f.2))).choose
  have hg : Function.Injective g := fun a b hab => by
    have ha := (Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 (Computable.encode.comp a.2))).choose_spec
    have hb := (Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 (Computable.encode.comp b.2))).choose_spec
    have e : ((fun n => Encodable.encode (a.1 n) : ℕ → ℕ) : ℕ →. ℕ) = ((fun n => Encodable.encode (b.1 n) : ℕ → ℕ) : ℕ →. ℕ) := by
      rw [← ha, ← hb]; exact congrArg _ hab
    exact Subtype.ext (funext fun n => Encodable.encode_injective (Part.some_injective (congrFun e n)))
  exact hg.countable

/-- a sequence converges to one real only -/
theorem limit_unique {alg : ℕ → ℤ × ℕ} {m m' : ℕ → ℕ} {x y : ℝ} (hx : ∀ n k, m n ≤ k → |frac (alg k) - x| ≤ 1 / 2 ^ n)
    (hy : ∀ n k, m' n ≤ k → |frac (alg k) - y| ≤ 1 / 2 ^ n) : x = y := by
  by_contra ne
  have pos : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 ne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos pos) (by norm_num : (1 / 2 : ℝ) < 1)
  have a := hx n (max (m n) (m' n)) (le_max_left _ _)
  have b := hy n (max (m n) (m' n)) (le_max_right _ _)
  rw [← one_div_pow] at a b
  have t : |x - y| ≤ |frac (alg (max (m n) (m' n))) - x| + |frac (alg (max (m n) (m' n))) - y| := by
    have := abs_sub_abs_le_abs_sub (0 : ℝ) 0
    calc |x - y| = |(frac (alg (max (m n) (m' n))) - y) - (frac (alg (max (m n) (m' n))) - x)| := by congr 1; ring
      _ ≤ |frac (alg (max (m n) (m' n))) - y| + |frac (alg (max (m n) (m' n))) - x| := abs_sub _ _
      _ = _ := add_comm _ _
  linarith

/-- **the computable reals are countable** -/
theorem countable_recursive : Set.Countable {x : ℝ | IsRecursiveReal x} := by
  have : Countable {f : ℕ → ℤ × ℕ // Computable f} := countable_computable
  let g : {x : ℝ | IsRecursiveReal x} → {f : ℕ → ℤ × ℕ // Computable f} := fun x => ⟨x.2.choose, x.2.choose_spec.choose_spec.1⟩
  have hg : Function.Injective g := fun x y hxy => by
    have e : x.2.choose = y.2.choose := congrArg Subtype.val hxy
    have hx := x.2.choose_spec.choose_spec.2.2
    have hy := y.2.choose_spec.choose_spec.2.2
    exact Subtype.ext (limit_unique hx fun n k h => by have t := hy n k h; rwa [← congrFun e k] at t)
  exact hg.countable

/-- **and so some real is not computable**: this predicate, unlike `IsComputableReal`, cuts something out -/
theorem exists_not_recursive : ∃ x : ℝ, ¬ IsRecursiveReal x := by
  by_contra h
  push Not at h
  exact Cardinal.not_countable_real ((Set.eq_univ_of_forall h) ▸ countable_recursive)

#print axioms isRecursiveReal_rat
#print axioms countable_recursive
#print axioms exists_not_recursive

end VR.Audit
