-- VRCycle/Numbers/RealsNewtonLeibniz.lean
-- Newton–Leibniz (the curator, 2026-12-16 21:25: «да»).
--
-- Same acts (`UCFun`). An antiderivative of `f` is an act `g : ℚ → ℚ` with a uniform modulus `δ` (the operational,
-- Bishop-style derivative): for every `k` and `0 ≤ x ≤ y ≤ 1` with `y − x ≤ ε_{δ k}`,
-- `(f x − ε_k)(y − x) ≤ g y − g x ≤ (f x + ε_k)(y − x)`.
--   * N1 such `g` respects equality on [0,1] — from the hypothesis itself                         (`g_resp`)
--   * N2 every dyadic Riemann sum on a box, mesh ≤ ε_{δ k}, is within `ε_k·ε_d` of the chord of `g` (`chord`)
--   * N3 Newton–Leibniz: `∫₀¹ f = g 1 − g 0`                                                       (`newton_leibniz`)
--   * N4 non-vacuity: `f x = x` is a `UCFun`, `g x = x²/2` its antiderivative, so `∫₀¹ x dx = 1/2` (`integral_id`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 15, commit f0df6e8):
-- `∫ₐᵇ` for a general interval, `g` given only as a real-valued act, `∫₀^x f = g x − g 0` for every `x` — OPEN here.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsFTC

namespace VR.Numbers

open VR

set_option genInjectivity false

namespace UCFun

/-- `g` is an antiderivative of `f` on [0,1] with the uniform modulus `δ`. -/
def Antideriv (F : UCFun) (g : QExpr → QExpr) (δ : Nat → Nat) : Prop :=
  ∀ k x y, inUnit x → inUnit y → qle x y → qle (qsub y x) (qeps (δ k)) →
    qle (qmul (qsub (F.f x) (qeps k)) (qsub y x)) (qsub (g y) (g x)) ∧
    qle (qsub (g y) (g x)) (qmul (qadd (F.f x) (qeps k)) (qsub y x))

/-- **N1**: an antiderivative respects equality on [0,1]. -/
theorem g_resp (F : UCFun) {g : QExpr → QExpr} {δ : Nat → Nat} (hg : F.Antideriv g δ) {u v : QExpr}
    (hu : inUnit u) (hv : inUnit v) (h : qEq u v) : qEq (g u) (g v) := by
  have h1 := qle_of_qEq h
  have h2 := qle_of_qEq (qEq_symm h)
  have he := qeps_nonneg (δ 0)
  have hz : qEq (qsub v u) qzero := qle_antisymm (by unfold qsub; rat_linarith) (by unfold qsub; rat_linarith)
  have hs : qle (qsub v u) (qeps (δ 0)) := by unfold qsub at *; rat_linarith
  obtain ⟨b1, b2⟩ := hg 0 u v hu hv h1 hs
  have m1 := qmul_respects (qEq_refl (qsub (F.f u) (qeps 0))) hz
  have m2 := qmul_respects (qEq_refl (qadd (F.f u) (qeps 0))) hz
  have z1 : qEq (qmul (qsub (F.f u) (qeps 0)) qzero) qzero := by unfold qsub; rat_ring
  have z2 : qEq (qmul (qadd (F.f u) (qeps 0)) qzero) qzero := by rat_ring
  unfold qsub at b1 b2 m1 m2 z1
  exact qle_antisymm (by rat_linarith) (by rat_linarith)

/-- **N2**: on a box `[a, a + ε_d]` with mesh `ε_{d+n} ≤ ε_{δ k}`, the Riemann sum is within `ε_k·ε_d` of the chord. -/
theorem chord (F : UCFun) {g : QExpr → QExpr} {δ : Nat → Nat} (hg : F.Antideriv g δ) (k n : Nat) :
    ∀ (a : QExpr) (d : Nat), Box a d → δ k ≤ d + n →
    qle (F.R a d n) (qadd (qsub (g (qadd a (qeps d))) (g a)) (qmul (qeps k) (qeps d))) ∧
    qle (qsub (g (qadd a (qeps d))) (g a)) (qadd (F.R a d n) (qmul (qeps k) (qeps d))) := by
  induction n with
  | zero =>
    intro a d hb hk
    have hk' : δ k ≤ d := hk
    obtain ⟨b1, b2⟩ := hb
    have ed := qeps_nonneg d
    have ea := rc_qeps_anti hk'
    have hu : inUnit a := ⟨b1, by rat_linarith⟩
    have hv : inUnit (qadd a (qeps d)) := ⟨by rat_linarith, b2⟩
    have hs : qle (qsub (qadd a (qeps d)) a) (qeps (δ k)) := by unfold qsub; rat_linarith
    obtain ⟨c1, c2⟩ := hg k a (qadd a (qeps d)) hu hv (by rat_linarith) hs
    have r1 : qEq (qmul (qsub (F.f a) (qeps k)) (qsub (qadd a (qeps d)) a))
        (qadd (qmul (F.f a) (qeps d)) (qneg (qmul (qeps k) (qeps d)))) := by unfold qsub; rat_ring
    have r2 : qEq (qmul (qadd (F.f a) (qeps k)) (qsub (qadd a (qeps d)) a))
        (qadd (qmul (F.f a) (qeps d)) (qmul (qeps k) (qeps d))) := by unfold qsub; rat_ring
    change qle (qmul (F.f a) (qeps d)) (qadd (qsub (g (qadd a (qeps d))) (g a)) (qmul (qeps k) (qeps d))) ∧
      qle (qsub (g (qadd a (qeps d))) (g a)) (qadd (qmul (F.f a) (qeps d)) (qmul (qeps k) (qeps d)))
    unfold qsub at *
    exact ⟨by rat_linarith, by rat_linarith⟩
  | succ n ih =>
    intro a d hb hk
    rw [add_succ_eq] at hk
    obtain ⟨l1, l2⟩ := ih a (d + 1) (box_left hb) hk
    obtain ⟨r1, r2⟩ := ih (qadd a (qeps (d + 1))) (d + 1) (box_right hb) hk
    have e2 := qeps_succ_add d
    have hbr := box_right hb
    obtain ⟨b1, b2⟩ := hb
    obtain ⟨c1, c2⟩ := hbr
    have ed := qeps_nonneg (d + 1)
    have heq : qEq (qadd (qadd a (qeps (d + 1))) (qeps (d + 1))) (qadd a (qeps d)) :=
      qle_antisymm (by rat_linarith) (by rat_linarith)
    have hu : inUnit (qadd (qadd a (qeps (d + 1))) (qeps (d + 1))) := ⟨by rat_linarith, c2⟩
    have hv : inUnit (qadd a (qeps d)) := ⟨by have := qeps_nonneg d; rat_linarith, b2⟩
    have gq := F.g_resp hg hu hv heq
    have m := qmul_respects (qEq_refl (qeps k)) e2
    have r : qEq (qmul (qeps k) (qadd (qeps (d + 1)) (qeps (d + 1))))
        (qadd (qmul (qeps k) (qeps (d + 1))) (qmul (qeps k) (qeps (d + 1)))) := by rat_ring
    change qle (qadd (F.R a (d + 1) n) (F.R (qadd a (qeps (d + 1))) (d + 1) n))
        (qadd (qsub (g (qadd a (qeps d))) (g a)) (qmul (qeps k) (qeps d))) ∧
      qle (qsub (g (qadd a (qeps d))) (g a))
        (qadd (qadd (F.R a (d + 1) n) (F.R (qadd a (qeps (d + 1))) (d + 1) n)) (qmul (qeps k) (qeps d)))
    unfold qsub at *
    exact ⟨by rat_linarith, by rat_linarith⟩

/-- **N3, Newton–Leibniz**: `∫₀¹ f = g 1 − g 0`, for a rational-valued `g` with the quantitative antiderivative bound
`Antideriv` (`(f x − ε_k)(y − x) ≤ g y − g x ≤ (f x + ε_k)(y − x)` for `y − x ≤ ε_{δ k}`, `δ` given). -/
theorem newton_leibniz (F : UCFun) {g : QExpr → QExpr} {δ : Nat → Nat} (hg : F.Antideriv g δ) :
    rEq F.integral (rofQ (qsub (g qone) (g qzero))) := by
  intro k
  refine ⟨δ k, fun n hn => ?_⟩
  have hk : δ k ≤ 0 + n := by rw [zero_add']; exact hn
  obtain ⟨s1, s2⟩ := F.chord hg k n qzero 0 box0 hk
  have e0 : qEq (qeps 0) qone := qeps_zero
  have h01 : qEq (qadd qzero (qeps 0)) qone := qle_antisymm (by rat_linarith) (by rat_linarith)
  have z0 := qle_refl qzero
  have o0 : qle qzero qone := by have := qeps_nonneg 0; rat_linarith
  have gq := F.g_resp hg ⟨by have := qeps_nonneg 0; rat_linarith, by rat_linarith⟩ ⟨o0, qle_refl qone⟩ h01
  have m := qmul_respects (qEq_refl (qeps k)) e0
  have r : qEq (qmul (qeps k) qone) (qeps k) := by rat_ring
  change qclose (F.R qzero 0 n) (qsub (g qone) (g qzero)) (qeps k)
  unfold qclose qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

end UCFun

/-- The identity act `f x = x` on [0,1]. -/
def idF : UCFun where
  f := fun x => x
  ω := id
  hω := fun _ _ _ _ _ h => h

/-- `x²/2`, written `x·x·ε_1`. -/
def halfSq (x : QExpr) : QExpr := qmul (qmul x x) (qeps 1)

/-- **N4**: `x²/2` is an antiderivative of `x`, with `δ k = k`. -/
theorem halfSq_antideriv : idF.Antideriv halfSq id := by
  intro k x y _ _ hxy hs
  have t0 : qle qzero (qsub y x) := by unfold qsub; rat_linarith
  have tt := qmul_le_mul_of_nonneg t0 t0
  have e1 := qeps_nonneg 1
  have ek := qeps_nonneg k
  have s1 := qmul_le_mul_of_nonneg e1 (show qle qzero (qmul (qsub y x) (qsub y x)) by
    have : qEq (qmul qzero (qsub y x)) qzero := by rat_ring
    rat_linarith)
  have h1 : qle (qeps 1) qone := by have := qeps_succ_add 0; have := qeps_zero; rat_linarith
  have s2 := qmul_le_mul_of_nonneg h1 (show qle qzero (qmul (qsub y x) (qsub y x)) by
    have : qEq (qmul qzero (qsub y x)) qzero := by rat_ring
    rat_linarith)
  have s3 := qmul_le_mul_of_nonneg (show qle (qsub y x) (qeps k) from hs) t0
  have s4 := qmul_le_mul_of_nonneg ek t0
  have two := qmul_respects (qeps_succ_add 0) (qEq_refl (qmul x (qsub y x)))
  have one := qmul_respects (qeps_zero) (qEq_refl (qmul x (qsub y x)))
  change qle (qmul (qsub x (qeps k)) (qsub y x)) (qsub (qmul (qmul y y) (qeps 1)) (qmul (qmul x x) (qeps 1))) ∧
    qle (qsub (qmul (qmul y y) (qeps 1)) (qmul (qmul x x) (qeps 1))) (qmul (qadd x (qeps k)) (qsub y x))
  unfold qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- **N4**: `∫₀¹ x dx = 1/2` (`ε_1`). -/
theorem integral_id : rEq idF.integral (rofQ (qeps 1)) := by
  refine rEq_trans (idF.newton_leibniz halfSq_antideriv) (rEq_of_seq fun _ => ?_)
  change qEq (qsub (qmul (qmul qone qone) (qeps 1)) (qmul (qmul qzero qzero) (qeps 1))) (qeps 1)
  unfold qsub; rat_ring

end VR.Numbers

#print axioms VR.Numbers.UCFun.g_resp
#print axioms VR.Numbers.UCFun.chord
#print axioms VR.Numbers.UCFun.newton_leibniz
#print axioms VR.Numbers.halfSq_antideriv
#print axioms VR.Numbers.integral_id
