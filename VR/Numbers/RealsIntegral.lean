-- VRCycle/Numbers/RealsIntegral.lean
-- The integral of every uniformly continuous act on [0,1], as a number (the curator, 2026-12-16 19:21: «да»).
--
-- Same act as `RealsIVT` (`UCFun`), same dyadic boxes as `RealsMax`.  `R(a,d,n)` = the left Riemann sum of `f` over
-- the dyadic tree of depth `n` on `[a, a + ε_d]`: `R(a,d,0) = f(a)·ε_d`, `R(a,d,n+1) = R(left half) + R(right half)`.
--   * `(R(0,0,n))` is Cauchy with modulus `ω`: a real `∫f`                                         (`integral`)
--   * if `lo ≤ f(p) ≤ hi` for every rational `p ∈ [0,1]`, then `lo ≤ R_n ≤ hi` for every `n`       (`integral_bounds`)
--   * the constant act `c` has every Riemann sum equal to `c`                                       (`integral_const`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 10, commit 5f0296f):
-- linearity, additivity over intervals, the fundamental theorem — OPEN.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsMax

namespace VR.Numbers

open VR

set_option genInjectivity false

namespace UCFun

variable (F : UCFun)

/-- The left Riemann sum of `f` over the dyadic tree of depth `n` on `[a, a + ε_d]`. -/
def R (F : UCFun) (a : QExpr) (d : Nat) : Nat → QExpr
  | 0 => qmul (F.f a) (qeps d)
  | n + 1 => qadd (F.R a (d + 1) n) (F.R (qadd a (qeps (d + 1))) (d + 1) n)

/-- Two halves of width `ε_{d+1}` make one of width `ε_d`, for any height `c`. -/
theorem halves (c : QExpr) (d : Nat) : qEq (qadd (qmul c (qeps (d + 1))) (qmul c (qeps (d + 1)))) (qmul c (qeps d)) := by
  have h := qmul_respects (qEq_refl c) (qeps_succ_add d)
  have r : qEq (qadd (qmul c (qeps (d + 1))) (qmul c (qeps (d + 1)))) (qmul c (qadd (qeps (d + 1)) (qeps (d + 1)))) := by
    rat_ring
  exact qEq_trans r h

/-- **A band on the box bounds every Riemann sum**: `lo ≤ f ≤ hi` on the box gives `lo·ε_d ≤ R ≤ hi·ε_d`. -/
theorem band (m : Nat) : ∀ (a : QExpr) (d : Nat) (lo hi : QExpr), (∀ p, In p a d → qle lo (F.f p) ∧ qle (F.f p) hi) →
    qle (qmul lo (qeps d)) (F.R a d m) ∧ qle (F.R a d m) (qmul hi (qeps d)) := by
  induction m with
  | zero =>
    intro a d lo hi h
    obtain ⟨h1, h2⟩ := h a (in_lo a d)
    exact ⟨qmul_le_mul_of_nonneg h1 (qeps_nonneg d), qmul_le_mul_of_nonneg h2 (qeps_nonneg d)⟩
  | succ m ih =>
    intro a d lo hi h
    obtain ⟨l1, l2⟩ := ih a (d + 1) lo hi fun p hp => h p (in_left hp)
    obtain ⟨r1, r2⟩ := ih (qadd a (qeps (d + 1))) (d + 1) lo hi fun p hp => h p (in_right hp)
    have e1 := halves lo d
    have e2 := halves hi d
    change qle (qmul lo (qeps d)) (qadd (F.R a (d + 1) m) (F.R (qadd a (qeps (d + 1))) (d + 1) m)) ∧
      qle (qadd (F.R a (d + 1) m) (F.R (qadd a (qeps (d + 1))) (d + 1) m)) (qmul hi (qeps d))
    exact ⟨by rat_linarith, by rat_linarith⟩

/-- On a box finer than the modulus every value is within `ε_k` of the left end's value. -/
theorem flat (k : Nat) (a : QExpr) (d : Nat) (hb : Box a d) (hk : F.ω k ≤ d) :
    ∀ p, In p a d → qle (qsub (F.f a) (qeps k)) (F.f p) ∧ qle (F.f p) (qadd (F.f a) (qeps k)) := by
  intro p hp
  obtain ⟨p1, p2⟩ := hp
  have hw := rc_qeps_anti hk
  have w0 := qeps_nonneg (F.ω k)
  have s1 : qEq (qsub p a) (qadd p (qneg a)) := by unfold qsub; rat_ring
  have s2 : qEq (qsub a p) (qadd a (qneg p)) := by unfold qsub; rat_ring
  have hc1 : qclose p a (qeps (F.ω k)) := ⟨by rat_linarith, by rat_linarith⟩
  have hc2 : qclose a p (qeps (F.ω k)) := ⟨by rat_linarith, by rat_linarith⟩
  have u1 := F.near (in_unit hb ⟨p1, p2⟩) (in_unit hb (in_lo a d)) k hc1
  have u2 := F.near (in_unit hb (in_lo a d)) (in_unit hb ⟨p1, p2⟩) k hc2
  have s3 : qEq (qsub (F.f a) (qeps k)) (qadd (F.f a) (qneg (qeps k))) := by unfold qsub; rat_ring
  exact ⟨by rat_linarith, u1⟩

/-- `ε_k·ε_d` splits in two halves as well. -/
theorem halvesK (k d : Nat) :
    qEq (qadd (qmul (qeps k) (qeps (d + 1))) (qmul (qeps k) (qeps (d + 1)))) (qmul (qeps k) (qeps d)) := halves (qeps k) d

/-- **Refining moves the Riemann sum by at most `ε_k·ε_d`**, once the mesh is below the modulus. -/
theorem refine (n : Nat) : ∀ (m : Nat) (a : QExpr) (d k : Nat), n ≤ m → Box a d → F.ω k ≤ d + n →
    qle (F.R a d m) (qadd (F.R a d n) (qmul (qeps k) (qeps d))) ∧
    qle (F.R a d n) (qadd (F.R a d m) (qmul (qeps k) (qeps d))) := by
  induction n with
  | zero =>
    intro m a d k _ hb hk
    have hk' : F.ω k ≤ d := hk
    obtain ⟨b1, b2⟩ := F.band m a d (qsub (F.f a) (qeps k)) (qadd (F.f a) (qeps k)) (F.flat k a d hb hk')
    have e1 : qEq (qmul (qsub (F.f a) (qeps k)) (qeps d)) (qadd (qmul (F.f a) (qeps d)) (qneg (qmul (qeps k) (qeps d)))) := by
      unfold qsub; rat_ring
    have e2 : qEq (qmul (qadd (F.f a) (qeps k)) (qeps d)) (qadd (qmul (F.f a) (qeps d)) (qmul (qeps k) (qeps d))) := by
      rat_ring
    change qle (F.R a d m) (qadd (qmul (F.f a) (qeps d)) (qmul (qeps k) (qeps d))) ∧
      qle (qmul (F.f a) (qeps d)) (qadd (F.R a d m) (qmul (qeps k) (qeps d)))
    exact ⟨by rat_linarith, by rat_linarith⟩
  | succ n ih =>
    intro m a d k hnm hb hk
    rw [add_succ_eq] at hk
    cases m with
    | zero => exact absurd hnm (Nat.not_succ_le_zero n)
    | succ m =>
      have hnm' : n ≤ m := Nat.le_of_succ_le_succ hnm
      obtain ⟨l1, l2⟩ := ih m a (d + 1) k hnm' (box_left hb) hk
      obtain ⟨r1, r2⟩ := ih m (qadd a (qeps (d + 1))) (d + 1) k hnm' (box_right hb) hk
      have e := halvesK k d
      change qle (qadd (F.R a (d + 1) m) (F.R (qadd a (qeps (d + 1))) (d + 1) m))
          (qadd (qadd (F.R a (d + 1) n) (F.R (qadd a (qeps (d + 1))) (d + 1) n)) (qmul (qeps k) (qeps d))) ∧
        qle (qadd (F.R a (d + 1) n) (F.R (qadd a (qeps (d + 1))) (d + 1) n))
          (qadd (qadd (F.R a (d + 1) m) (F.R (qadd a (qeps (d + 1))) (d + 1) m)) (qmul (qeps k) (qeps d)))
      exact ⟨by rat_linarith, by rat_linarith⟩

theorem one_eps (k : Nat) : qEq (qmul (qeps k) (qeps 0)) (qeps k) := by
  have h := qmul_respects (qEq_refl (qeps k)) (qeps_zero : qEq (qeps 0) qone)
  have r : qEq (qmul (qeps k) qone) (qeps k) := by rat_ring
  exact qEq_trans h r

/-- **The integral, one act**: the limit of the Riemann sums over [0,1]. -/
def integral : RExpr := ⟨fun n => F.R qzero 0 n, fun k => ⟨F.ω k, fun m n hm hn => by
  have hm' : F.ω k ≤ 0 + m := by rw [zero_add']; exact hm
  have hn' : F.ω k ≤ 0 + n := by rw [zero_add']; exact hn
  have e := one_eps k
  have hs : qEq (qsub (F.R qzero 0 m) (F.R qzero 0 n)) (qadd (F.R qzero 0 m) (qneg (F.R qzero 0 n))) := by
    unfold qsub; rat_ring
  rcases Nat.le_total m n with h | h
  · obtain ⟨a1, a2⟩ := F.refine m n qzero 0 k h box0 hm'
    exact ⟨by rat_linarith, by rat_linarith⟩
  · obtain ⟨a1, a2⟩ := F.refine n m qzero 0 k h box0 hn'
    exact ⟨by rat_linarith, by rat_linarith⟩⟩⟩

/-- **Bounds**: `lo ≤ f ≤ hi` on [0,1] puts every Riemann sum (each term `n` of the integral's sequence) in `[lo, hi]`. -/
theorem integral_bounds (lo hi : QExpr) (h : ∀ p, inUnit p → qle lo (F.f p) ∧ qle (F.f p) hi) (n : Nat) :
    qle lo (F.integral.seq n) ∧ qle (F.integral.seq n) hi := by
  obtain ⟨b1, b2⟩ := F.band n qzero 0 lo hi fun p hp => h p (in_unit box0 hp)
  have e1 := qmul_respects (qEq_refl lo) (qeps_zero : qEq (qeps 0) qone)
  have e2 := qmul_respects (qEq_refl hi) (qeps_zero : qEq (qeps 0) qone)
  have r1 : qEq (qmul lo qone) lo := by rat_ring
  have r2 : qEq (qmul hi qone) hi := by rat_ring
  change qle lo (F.R qzero 0 n) ∧ qle (F.R qzero 0 n) hi
  exact ⟨by rat_linarith, by rat_linarith⟩

end UCFun

/-- The constant act `c`. -/
def constF (c : QExpr) : UCFun where
  f := fun _ => c
  ω := id
  hω := fun k _ _ _ _ _ => qclose_refl c (qeps k) (qeps_nonneg k)

/-- **Non-vacuity**: every Riemann sum of the constant act `c` is `c`. -/
theorem integral_const (c : QExpr) (n : Nat) : qle c ((constF c).integral.seq n) ∧ qle ((constF c).integral.seq n) c :=
  (constF c).integral_bounds c c (fun _ _ => ⟨qle_refl c, qle_refl c⟩) n

end VR.Numbers

#print axioms VR.Numbers.UCFun.band
#print axioms VR.Numbers.UCFun.refine
#print axioms VR.Numbers.UCFun.integral
#print axioms VR.Numbers.UCFun.integral_bounds
#print axioms VR.Numbers.integral_const
