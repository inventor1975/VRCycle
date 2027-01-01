-- VR-Numbers: the order, and that the isomorphisms keep it.
--
-- Theorems 1–3 of VR-Numbers call ℤ_VR, ℚ_VR and ℝ_VR isomorphic to ℤ, ℚ and ℝ as ORDERED structures; the Lean records of 2026 had the
-- operations only.  Here the order is defined in each system by its own operations, without looking at the classical side, and the
-- isomorphism is shown to keep it both ways.
--   ℤ_VR: z ≤ w when w is z and some steps more.   ℚ_VR: q is p and some fraction a/(b+1) more.   ℝ_VR: y is x and a square more.
-- Found missing by an adversarial reader on 2027-01-01.  [propext, Classical.choice, Quot.sound], as the isomorphism with ℝ itself.
import VRClassical.Numbers.Reals
import Mathlib.Data.Real.Sqrt

namespace VR.Numbers
open VR

/-- the isomorphisms, by short names -/
abbrev isoZ := Theorem_II_6_IntVR_Int
abbrev isoQ := Theorem_III_6_RatVR_Rat
noncomputable abbrev isoR := Theorem_IV_7_RealVR_Real

/-- z ≤ w in ℤ_VR: w is z and n steps more -/
def leZ (z w : ℤ_VR) : Prop := ∃ n : ℕ, iaddQ z (isoZ.backward n) = w

/-- **the isomorphism with ℤ keeps the order** -/
theorem leZ_iff (z w : ℤ_VR) : leZ z w ↔ isoZ.forward z ≤ isoZ.forward w := by
  constructor
  · rintro ⟨n, rfl⟩
    rw [isoZ.preserve_add, isoZ.right_inv]; omega
  · intro h
    obtain ⟨n, hn⟩ := Int.le.dest h
    refine ⟨n, ?_⟩
    rw [← isoZ.left_inv (iaddQ z (isoZ.backward n)), isoZ.preserve_add, isoZ.right_inv, hn, isoZ.left_inv]

/-- the fraction a/(b+1) in ℚ_VR -/
def fracQ (a b : ℕ) : ℚ_VR := ratDiv (embedZ (isoZ.backward a)) (embedZ (isoZ.backward (b + 1)))

/-- p ≤ q in ℚ_VR: q is p and a fraction a/(b+1) more -/
def leQ (p q : ℚ_VR) : Prop := ∃ a b : ℕ, ratAdd p (fracQ a b) = q


/-- the embedding ℤ_VR → ℚ_VR is the inclusion ℤ → ℚ -/
theorem forward_embedZ (z : ℤ_VR) : isoQ.forward (embedZ z) = (isoZ.forward z : ℚ) := by
  show forwardQ (embedZ z) = (forward z : ℚ)
  simp only [forwardQ, embedZ, Quotient.lift_mk, RatExpr.fst, RatExpr.snd, forward_one_Z]
  simp

theorem forward_fracQ (a b : ℕ) : isoQ.forward (fracQ a b) = (a : ℚ) / ((b : ℚ) + 1) := by
  unfold fracQ
  rw [isoQ.preserve_div, forward_embedZ, forward_embedZ, isoZ.right_inv, isoZ.right_inv]
  push_cast; rfl

/-- **the isomorphism with ℚ keeps the order** -/
theorem leQ_iff (p q : ℚ_VR) : leQ p q ↔ isoQ.forward p ≤ isoQ.forward q := by
  constructor
  · rintro ⟨a, b, rfl⟩
    rw [isoQ.preserve_add, forward_fracQ]
    have : (0 : ℚ) ≤ (a : ℚ) / ((b : ℚ) + 1) := by positivity
    linarith
  · intro h
    have h0 : 0 ≤ isoQ.forward q - isoQ.forward p := sub_nonneg.2 h
    set d := isoQ.forward q - isoQ.forward p with hd
    refine ⟨d.num.toNat, d.den - 1, ?_⟩
    have e : ((d.num.toNat : ℕ) : ℚ) / (((d.den - 1 : ℕ) : ℚ) + 1) = d := by
      have n0 : ((d.num.toNat : ℕ) : ℤ) = d.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 h0)
      have dd : ((d.den - 1 : ℕ) : ℚ) + 1 = (d.den : ℚ) := by exact_mod_cast Nat.sub_add_cancel d.den_pos
      rw [dd]
      have : ((d.num.toNat : ℕ) : ℚ) = (d.num : ℚ) := by exact_mod_cast n0
      rw [this]; exact Rat.num_div_den d
    rw [← isoQ.left_inv (ratAdd p _), isoQ.preserve_add, forward_fracQ, e, hd, add_sub_cancel, isoQ.left_inv]

/-- x ≤ y in ℝ_VR: y is x and a square more -/
def leR (x y : ℝ_VR) : Prop := ∃ z : ℝ_VR, realAdd x (realMul z z) = y

/-- **the isomorphism with ℝ keeps the order** -/
theorem leR_iff (x y : ℝ_VR) : leR x y ↔ isoR.forward x ≤ isoR.forward y := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [isoR.preserveAdd, isoR.preserveMul]
    have := mul_self_nonneg (isoR.forward z)
    linarith
  · intro h
    refine ⟨isoR.backward (Real.sqrt (isoR.forward y - isoR.forward x)), ?_⟩
    rw [← isoR.left_inv (realAdd x _), isoR.preserveAdd, isoR.preserveMul, isoR.right_inv,
      Real.mul_self_sqrt (sub_nonneg.2 h), add_sub_cancel, isoR.left_inv]

/-- **every positive element of ℝ_VR has a square root in it**, read in its own order -/
theorem sqrt_exists (x : ℝ_VR) (h : leR (embedQ zero_Q) x) : ∃ z : ℝ_VR, realMul z z = x := by
  have h' := (leR_iff _ _).1 h
  rw [isoR.preserveZero] at h'
  refine ⟨isoR.backward (Real.sqrt (isoR.forward x)), ?_⟩
  rw [← isoR.left_inv (realMul _ _), isoR.preserveMul, isoR.right_inv, Real.mul_self_sqrt h', isoR.left_inv]

#print axioms leZ_iff
#print axioms leQ_iff
#print axioms leR_iff
#print axioms sqrt_exists

end VR.Numbers
