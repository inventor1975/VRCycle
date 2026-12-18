-- VRCycle/Numbers/RealsIntegralSmul.lean
-- A rational multiple of an act, and the integral law for it (2026-12-18, the holes queue).
--
--   * `c·F` is an act when the rational `c` comes with a bound `|c| ≤ 2^B` (B and its proof are DATA:
--     the modulus must absorb `c`, `ω k = F.ω (k + B)`, by `2^B·ε_{k+B} = ε_k`)          (`smul`)
--   * every Riemann sum of an act whose values are `c` times F's is `c` times F's sum, exactly — the
--     bound is not used here (stated for any act `G` with `G.f x ≈ c·F.f x`)              (`R_scale`, `I_scale`)
--   * `∫₀¹(c·F) ≈ c·∫₀¹F`, `∫₀ˣ(c·F) ≈ c·∫₀ˣF`, `∫ₐᵇ(c·F) ≈ c·∫ₐᵇF`           (`integral_smul`, `upTo_smul`, `between_smul`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 41, commit 6bd0828):
-- a real multiplier; finding `B` from `c` (it is supplied); real endpoints.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsBetween

namespace VR.Numbers

open VR

set_option genInjectivity false

namespace UCFun

/-- **`c·F` is an act**, given `|c| ≤ 2^B`. -/
def smul (c : QExpr) (B : Nat) (hB : qclose c qzero (qofInt (pow2 B))) (F : UCFun) : UCFun where
  f := fun x => qmul c (F.f x)
  ω := fun k => F.ω (k + B)
  hω := fun k x y hx hy h => by
    obtain ⟨f1, f2⟩ := F.hω (k + B) x y hx hy h
    have hD : qclose (qsub (F.f x) (F.f y)) qzero (qeps (k + B)) := by
      have s : qEq (qsub (qsub (F.f x) (F.f y)) qzero) (qsub (F.f x) (F.f y)) := by unfold qsub; rat_ring
      exact ⟨by rat_linarith, by rat_linarith⟩
    obtain ⟨m1, m2⟩ := qmul_abs_bound hD hB
    have e := qpow2_mul_eps B k
    have r1 : qEq (qsub (qmul (qsub (F.f x) (F.f y)) c) qzero) (qsub (qmul c (F.f x)) (qmul c (F.f y))) := by
      unfold qsub; rat_ring
    have r2 : qEq (qmul (qeps (k + B)) (qofInt (pow2 B))) (qmul (qofInt (pow2 B)) (qeps (k + B))) := by rat_ring
    exact ⟨by rat_linarith, by rat_linarith⟩

/-- **Riemann sums scale**, for any act `G` whose values are `c` times F's (no bound on `c` used). -/
theorem R_scale (c : QExpr) (F G : UCFun) (hG : ∀ x, qEq (G.f x) (qmul c (F.f x))) (n : Nat) :
    ∀ (a : QExpr) (d : Nat), qEq (G.R a d n) (qmul c (F.R a d n)) := by
  induction n with
  | zero =>
    intro a d
    change qEq (qmul (G.f a) (qeps d)) (qmul c (qmul (F.f a) (qeps d)))
    have h := qmul_respects (hG a) (qEq_refl (qeps d))
    have r : qEq (qmul (qmul c (F.f a)) (qeps d)) (qmul c (qmul (F.f a) (qeps d))) := by rat_ring
    exact qEq_trans h r
  | succ n ih =>
    intro a d
    have h1 := ih a (d + 1)
    have h2 := ih (qadd a (qeps (d + 1))) (d + 1)
    change qEq (qadd (G.R a (d + 1) n) (G.R (qadd a (qeps (d + 1))) (d + 1) n))
      (qmul c (qadd (F.R a (d + 1) n) (F.R (qadd a (qeps (d + 1))) (d + 1) n)))
    have r := qadd_respects h1 h2
    have r2 : qEq (qadd (qmul c (F.R a (d + 1) n)) (qmul c (F.R (qadd a (qeps (d + 1))) (d + 1) n)))
        (qmul c (qadd (F.R a (d + 1) n) (F.R (qadd a (qeps (d + 1))) (d + 1) n))) := by rat_ring
    exact qEq_trans r r2

/-- **Clipped sums scale** the same way. -/
theorem I_scale (c : QExpr) (F G : UCFun) (hG : ∀ x, qEq (G.f x) (qmul c (F.f x))) (x : QExpr) (n : Nat) :
    ∀ (a : QExpr) (d : Nat), qEq (G.I x a d n) (qmul c (F.I x a d n)) := by
  induction n with
  | zero =>
    intro a d
    change qEq (qmul (G.f a) (W x a d)) (qmul c (qmul (F.f a) (W x a d)))
    have h := qmul_respects (hG a) (qEq_refl (W x a d))
    have r : qEq (qmul (qmul c (F.f a)) (W x a d)) (qmul c (qmul (F.f a) (W x a d))) := by rat_ring
    exact qEq_trans h r
  | succ n ih =>
    intro a d
    have h1 := ih a (d + 1)
    have h2 := ih (qadd a (qeps (d + 1))) (d + 1)
    change qEq (qadd (G.I x a (d + 1) n) (G.I x (qadd a (qeps (d + 1))) (d + 1) n))
      (qmul c (qadd (F.I x a (d + 1) n) (F.I x (qadd a (qeps (d + 1))) (d + 1) n)))
    have r := qadd_respects h1 h2
    have r2 : qEq (qadd (qmul c (F.I x a (d + 1) n)) (qmul c (F.I x (qadd a (qeps (d + 1))) (d + 1) n)))
        (qmul c (qadd (F.I x a (d + 1) n) (F.I x (qadd a (qeps (d + 1))) (d + 1) n))) := by rat_ring
    exact qEq_trans r r2

theorem smul_f (c : QExpr) (B : Nat) (hB : qclose c qzero (qofInt (pow2 B))) (F : UCFun) (x : QExpr) :
    qEq ((F.smul c B hB).f x) (qmul c (F.f x)) := qEq_refl _

/-- **`∫₀¹(c·F) ≈ c·∫₀¹F`.** -/
theorem integral_smul (c : QExpr) (B : Nat) (hB : qclose c qzero (qofInt (pow2 B))) (F : UCFun) :
    rEq (F.smul c B hB).integral (rmul (rofQ c) F.integral) :=
  rEq_of_seq fun n => R_scale c F (F.smul c B hB) (smul_f c B hB F) n qzero 0

/-- **`∫₀ˣ(c·F) ≈ c·∫₀ˣF`.** -/
theorem upTo_smul (c : QExpr) (B : Nat) (hB : qclose c qzero (qofInt (pow2 B))) (F : UCFun) (x : QExpr) :
    rEq ((F.smul c B hB).upTo x) (rmul (rofQ c) (F.upTo x)) :=
  rEq_of_seq fun n => I_scale c F (F.smul c B hB) (smul_f c B hB F) x n qzero 0

/-- **`∫ₐᵇ(c·F) ≈ c·∫ₐᵇF`.** -/
theorem between_smul (c : QExpr) (B : Nat) (hB : qclose c qzero (qofInt (pow2 B))) (F : UCFun) (a b : QExpr) :
    rEq ((F.smul c B hB).between a b) (rmul (rofQ c) (F.between a b)) :=
  rEq_of_seq fun n => by
    have hb := I_scale c F (F.smul c B hB) (smul_f c B hB F) b n qzero 0
    have ha := I_scale c F (F.smul c B hB) (smul_f c B hB F) a n qzero 0
    change qEq (qadd ((F.smul c B hB).I b qzero 0 n) (qneg ((F.smul c B hB).I a qzero 0 n)))
      (qmul c (qadd (F.I b qzero 0 n) (qneg (F.I a qzero 0 n))))
    generalize (F.smul c B hB).I b qzero 0 n = Sb at hb ⊢
    generalize (F.smul c B hB).I a qzero 0 n = Sa at ha ⊢
    generalize F.I b qzero 0 n = Fb at hb ⊢
    generalize F.I a qzero 0 n = Fa at ha ⊢
    have r : qEq (qmul c (qadd Fb (qneg Fa))) (qadd (qmul c Fb) (qneg (qmul c Fa))) := by rat_ring
    exact qle_antisymm (by rat_linarith) (by rat_linarith)

end UCFun

end VR.Numbers

#print axioms VR.Numbers.UCFun.smul
#print axioms VR.Numbers.UCFun.R_scale
#print axioms VR.Numbers.UCFun.I_scale
#print axioms VR.Numbers.UCFun.smul_f
#print axioms VR.Numbers.UCFun.integral_smul
#print axioms VR.Numbers.UCFun.upTo_smul
#print axioms VR.Numbers.UCFun.between_smul
