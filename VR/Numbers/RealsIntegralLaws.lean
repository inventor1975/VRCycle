-- VRCycle/Numbers/RealsIntegralLaws.lean
-- Four laws of the integral: sum, negation, dyadic split, monotonicity (the curator, 2026-12-16 20:21: «идём далее»).
--
-- Same acts (`UCFun`), same Riemann trees (`RealsIntegral`).
--   * the sum of two acts is an act; `∫(f+g) = ∫f + ∫g`                                  (`integral_add`)
--   * `∫(−f) = −∫f`                                                                       (`integral_neg`)
--   * the integral over a dyadic box is a real, and it is the sum over the two halves     (`boxIntegral_split`)
--     — in particular `∫₀¹ = ∫₀^{1/2} + ∫_{1/2}^1`                                        (`integral_halves`)
--   * `f ≤ g` at every rational of [0,1] ⇒ `∫f ≤ ∫g`                                      (`integral_mono`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 11, commit 093eea1):
-- multiples by an arbitrary rational (later closed for a supplied bound |c| ≤ 2^B: `RealsIntegralSmul`, addendum 41),
-- the fundamental theorem (later: `RealsFTC`).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsIntegral

namespace VR.Numbers

open VR

set_option genInjectivity false

namespace UCFun

/-- **The sum of two acts is an act.** -/
def add (F G : UCFun) : UCFun where
  f := fun x => qadd (F.f x) (G.f x)
  ω := fun k => F.ω (k + 1) + G.ω (k + 1)
  hω := fun k x y hx hy h => by
    have hF := F.hω (k + 1) x y hx hy (qclose_mono h (rc_qeps_anti (Nat.le_add_right _ _)))
    have hG := G.hω (k + 1) x y hx hy (qclose_mono h (rc_qeps_anti (Nat.le_add_left _ _)))
    obtain ⟨f1, f2⟩ := hF
    obtain ⟨g1, g2⟩ := hG
    have e := qeps_succ_add k
    have s1 : qEq (qsub (F.f x) (F.f y)) (qadd (F.f x) (qneg (F.f y))) := by unfold qsub; rat_ring
    have s2 : qEq (qsub (G.f x) (G.f y)) (qadd (G.f x) (qneg (G.f y))) := by unfold qsub; rat_ring
    have s3 : qEq (qsub (qadd (F.f x) (G.f x)) (qadd (F.f y) (G.f y)))
        (qadd (qadd (F.f x) (G.f x)) (qneg (qadd (F.f y) (G.f y)))) := by unfold qsub; rat_ring
    exact ⟨by rat_linarith, by rat_linarith⟩

/-- **The negation of an act is an act.** -/
def neg (F : UCFun) : UCFun where
  f := fun x => qneg (F.f x)
  ω := F.ω
  hω := fun k x y hx hy h => by
    obtain ⟨f1, f2⟩ := F.hω k x y hx hy h
    have s1 : qEq (qsub (F.f x) (F.f y)) (qadd (F.f x) (qneg (F.f y))) := by unfold qsub; rat_ring
    have s2 : qEq (qsub (qneg (F.f x)) (qneg (F.f y))) (qadd (qneg (F.f x)) (qneg (qneg (F.f y)))) := by
      unfold qsub; rat_ring
    exact ⟨by rat_linarith, by rat_linarith⟩

theorem R_add (F G : UCFun) (n : Nat) : ∀ (a : QExpr) (d : Nat),
    qEq ((F.add G).R a d n) (qadd (F.R a d n) (G.R a d n)) := by
  induction n with
  | zero =>
    intro a d
    change qEq (qmul (qadd (F.f a) (G.f a)) (qeps d)) (qadd (qmul (F.f a) (qeps d)) (qmul (G.f a) (qeps d)))
    rat_ring
  | succ n ih =>
    intro a d
    have h1 := ih a (d + 1)
    have h2 := ih (qadd a (qeps (d + 1))) (d + 1)
    change qEq (qadd ((F.add G).R a (d + 1) n) ((F.add G).R (qadd a (qeps (d + 1))) (d + 1) n))
      (qadd (qadd (F.R a (d + 1) n) (F.R (qadd a (qeps (d + 1))) (d + 1) n))
        (qadd (G.R a (d + 1) n) (G.R (qadd a (qeps (d + 1))) (d + 1) n)))
    have r := qadd_respects h1 h2
    have r2 : qEq (qadd (qadd (F.R a (d + 1) n) (G.R a (d + 1) n))
        (qadd (F.R (qadd a (qeps (d + 1))) (d + 1) n) (G.R (qadd a (qeps (d + 1))) (d + 1) n)))
        (qadd (qadd (F.R a (d + 1) n) (F.R (qadd a (qeps (d + 1))) (d + 1) n))
          (qadd (G.R a (d + 1) n) (G.R (qadd a (qeps (d + 1))) (d + 1) n))) := by rat_ring
    exact qEq_trans r r2

theorem R_neg (F : UCFun) (n : Nat) : ∀ (a : QExpr) (d : Nat), qEq (F.neg.R a d n) (qneg (F.R a d n)) := by
  induction n with
  | zero =>
    intro a d
    change qEq (qmul (qneg (F.f a)) (qeps d)) (qneg (qmul (F.f a) (qeps d)))
    rat_ring
  | succ n ih =>
    intro a d
    have h1 := ih a (d + 1)
    have h2 := ih (qadd a (qeps (d + 1))) (d + 1)
    change qEq (qadd (F.neg.R a (d + 1) n) (F.neg.R (qadd a (qeps (d + 1))) (d + 1) n))
      (qneg (qadd (F.R a (d + 1) n) (F.R (qadd a (qeps (d + 1))) (d + 1) n)))
    have r := qadd_respects h1 h2
    have r2 : qEq (qadd (qneg (F.R a (d + 1) n)) (qneg (F.R (qadd a (qeps (d + 1))) (d + 1) n)))
        (qneg (qadd (F.R a (d + 1) n) (F.R (qadd a (qeps (d + 1))) (d + 1) n))) := by rat_ring
    exact qEq_trans r r2

/-- **`∫(f+g) = ∫f + ∫g`.** -/
theorem integral_add (F G : UCFun) : rEq (F.add G).integral (radd F.integral G.integral) :=
  rEq_of_seq fun n => R_add F G n qzero 0

/-- **`∫(−f) = −∫f`.** -/
theorem integral_neg (F : UCFun) : rEq F.neg.integral (rneg F.integral) :=
  rEq_of_seq fun n => R_neg F n qzero 0

theorem small_eps (k d : Nat) : qle (qmul (qeps k) (qeps d)) (qeps k) := by
  have h := qmul_le_mul_of_nonneg (rc_qeps_anti (Nat.zero_le d)) (qeps_nonneg k)
  have e0 : qEq (qeps 0) qone := qeps_zero
  have r1 : qEq (qmul (qeps d) (qeps k)) (qmul (qeps k) (qeps d)) := by rat_ring
  have r2 := qmul_respects e0 (qEq_refl (qeps k))
  have r3 : qEq (qmul qone (qeps k)) (qeps k) := by rat_ring
  rat_linarith

/-- **The integral over a dyadic box**, one act. -/
def boxIntegral (F : UCFun) (a : QExpr) (d : Nat) (hb : Box a d) : RExpr :=
  ⟨fun n => F.R a d n, fun k => ⟨F.ω k, fun m n hm hn => by
    have hm' : F.ω k ≤ d + m := Nat.le_trans hm (Nat.le_add_left m d)
    have hn' : F.ω k ≤ d + n := Nat.le_trans hn (Nat.le_add_left n d)
    have sm := small_eps k d
    have hs : qEq (qsub (F.R a d m) (F.R a d n)) (qadd (F.R a d m) (qneg (F.R a d n))) := by unfold qsub; rat_ring
    rcases Nat.le_total m n with h | h
    · obtain ⟨a1, a2⟩ := F.refine m n a d k h hb hm'
      exact ⟨by rat_linarith, by rat_linarith⟩
    · obtain ⟨a1, a2⟩ := F.refine n m a d k h hb hn'
      exact ⟨by rat_linarith, by rat_linarith⟩⟩⟩

/-- The box integral over [0,1] is the integral. -/
theorem boxIntegral_top (F : UCFun) : rEq (F.boxIntegral qzero 0 box0) F.integral := rEq_refl _

/-- **The integral over a box is the sum over its two halves.** -/
theorem boxIntegral_split (F : UCFun) (a : QExpr) (d : Nat) (hb : Box a d) :
    rEq (F.boxIntegral a d hb)
      (radd (F.boxIntegral a (d + 1) (box_left hb)) (F.boxIntegral (qadd a (qeps (d + 1))) (d + 1) (box_right hb))) := by
  intro k
  refine ⟨F.ω k, fun n hn => ?_⟩
  change qclose (F.R a d n) (F.R a d (n + 1)) (qeps k)
  have hn' : F.ω k ≤ d + n := Nat.le_trans hn (Nat.le_add_left n d)
  obtain ⟨a1, a2⟩ := F.refine n (n + 1) a d k (Nat.le_succ n) hb hn'
  have sm := small_eps k d
  have hs : qEq (qsub (F.R a d n) (F.R a d (n + 1))) (qadd (F.R a d n) (qneg (F.R a d (n + 1)))) := by
    unfold qsub; rat_ring
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- **`∫₀¹ = ∫₀^{1/2} + ∫_{1/2}^1`.** -/
theorem integral_halves (F : UCFun) :
    rEq F.integral (radd (F.boxIntegral qzero 1 (box_left box0)) (F.boxIntegral (qadd qzero (qeps 1)) 1 (box_right box0))) :=
  F.boxIntegral_split qzero 0 box0

theorem R_mono (F G : UCFun) (n : Nat) : ∀ (a : QExpr) (d : Nat),
    (∀ p, In p a d → qle (F.f p) (G.f p)) → qle (F.R a d n) (G.R a d n) := by
  induction n with
  | zero =>
    intro a d h
    exact qmul_le_mul_of_nonneg (h a (in_lo a d)) (qeps_nonneg d)
  | succ n ih =>
    intro a d h
    have h1 := ih a (d + 1) fun p hp => h p (in_left hp)
    have h2 := ih (qadd a (qeps (d + 1))) (d + 1) fun p hp => h p (in_right hp)
    change qle (qadd (F.R a (d + 1) n) (F.R (qadd a (qeps (d + 1))) (d + 1) n))
      (qadd (G.R a (d + 1) n) (G.R (qadd a (qeps (d + 1))) (d + 1) n))
    rat_linarith

/-- **`f ≤ g` on [0,1] ⇒ `∫f ≤ ∫g`.** -/
theorem integral_mono (F G : UCFun) (h : ∀ p, inUnit p → qle (F.f p) (G.f p)) : rle F.integral G.integral := by
  intro k
  refine ⟨0, fun n _ => ?_⟩
  change qle (qsub (F.R qzero 0 n) (G.R qzero 0 n)) (qeps k)
  have hm := R_mono F G n qzero 0 fun p hp => h p (in_unit box0 hp)
  have e := qeps_nonneg k
  have hs : qEq (qsub (F.R qzero 0 n) (G.R qzero 0 n)) (qadd (F.R qzero 0 n) (qneg (G.R qzero 0 n))) := by
    unfold qsub; rat_ring
  rat_linarith

end UCFun

end VR.Numbers

#print axioms VR.Numbers.UCFun.add
#print axioms VR.Numbers.UCFun.neg
#print axioms VR.Numbers.UCFun.integral_add
#print axioms VR.Numbers.UCFun.integral_neg
#print axioms VR.Numbers.UCFun.boxIntegral
#print axioms VR.Numbers.UCFun.boxIntegral_split
#print axioms VR.Numbers.UCFun.integral_halves
#print axioms VR.Numbers.UCFun.integral_mono
