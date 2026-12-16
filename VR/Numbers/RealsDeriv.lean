-- VRCycle/Numbers/RealsDeriv.lean
-- Rules of the derivative for acts (the curator, 2026-12-16 23:21: «закрываем дыры»).
--
-- VR's derivative is `F.Antideriv g δ` (`RealsNewtonLeibniz`): uniformly on [0,1],
-- `(f x − ε_k)(y − x) ≤ g y − g x ≤ (f x + ε_k)(y − x)` whenever `x ≤ y`, `y − x ≤ ε_{δ k}`.
--   * D1 sum:      `g' = f`, `h' = f₂` ⇒ `(g + h)' = f + f₂`, `δ k = δ₁(k+1) + δ₂(k+1)`        (`antideriv_add`)
--   * D2 negation: `(−g)' = −f`                                                             (`antideriv_neg`)
--   * D3 linear:   `(c·x)' = c`                                                             (`antideriv_linear`)
--   * D4 two antiderivatives of one `f` have the same increment over [0,1]                   (`increment_unique`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 18, commit 5d3700d):
-- the product and chain rules (bounds on |f|, |g| with sign cases; a map into [0,1]); pointwise constancy of `g`
-- with zero derivative at an interior point.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsNewtonLeibniz
import VR.Numbers.RealsIntegralLaws

namespace VR.Numbers

open VR

set_option genInjectivity false

namespace UCFun

/-- **D1. The sum rule**: if `g' = f` and `h' = f₂` (as `Antideriv`), then `(g + h)' = f + f₂`. -/
theorem antideriv_add (F G : UCFun) {g h : QExpr → QExpr} {δ₁ δ₂ : Nat → Nat}
    (hg : F.Antideriv g δ₁) (hh : G.Antideriv h δ₂) :
    (F.add G).Antideriv (fun x => qadd (g x) (h x)) (fun k => δ₁ (k + 1) + δ₂ (k + 1)) := by
  intro k x y hx hy hxy hs
  have a1 := qle_trans hs (qeps_le_add (δ₁ (k + 1)) (δ₂ (k + 1)))
  have a2 := qle_trans hs (rc_qeps_anti (Nat.le_add_left (δ₂ (k + 1)) (δ₁ (k + 1))))
  obtain ⟨g1, g2⟩ := hg (k + 1) x y hx hy hxy a1
  obtain ⟨h1, h2⟩ := hh (k + 1) x y hx hy hxy a2
  have e := qmul_respects (qeps_succ_add k) (qEq_refl (qsub y x))
  change qle (qmul (qsub (qadd (F.f x) (G.f x)) (qeps k)) (qsub y x))
      (qsub (qadd (g y) (h y)) (qadd (g x) (h x))) ∧
    qle (qsub (qadd (g y) (h y)) (qadd (g x) (h x))) (qmul (qadd (qadd (F.f x) (G.f x)) (qeps k)) (qsub y x))
  have r1 : qEq (qmul (qsub (qadd (F.f x) (G.f x)) (qeps k)) (qsub y x))
      (qsub (qadd (qmul (F.f x) (qsub y x)) (qmul (G.f x) (qsub y x))) (qmul (qeps k) (qsub y x))) := by
    unfold qsub; rat_ring
  have r2 : qEq (qmul (qadd (qadd (F.f x) (G.f x)) (qeps k)) (qsub y x))
      (qadd (qadd (qmul (F.f x) (qsub y x)) (qmul (G.f x) (qsub y x))) (qmul (qeps k) (qsub y x))) := by
    unfold qsub; rat_ring
  have r3 : qEq (qmul (qsub (F.f x) (qeps (k + 1))) (qsub y x))
      (qsub (qmul (F.f x) (qsub y x)) (qmul (qeps (k + 1)) (qsub y x))) := by unfold qsub; rat_ring
  have r4 : qEq (qmul (qadd (F.f x) (qeps (k + 1))) (qsub y x))
      (qadd (qmul (F.f x) (qsub y x)) (qmul (qeps (k + 1)) (qsub y x))) := by unfold qsub; rat_ring
  have r5 : qEq (qmul (qsub (G.f x) (qeps (k + 1))) (qsub y x))
      (qsub (qmul (G.f x) (qsub y x)) (qmul (qeps (k + 1)) (qsub y x))) := by unfold qsub; rat_ring
  have r6 : qEq (qmul (qadd (G.f x) (qeps (k + 1))) (qsub y x))
      (qadd (qmul (G.f x) (qsub y x)) (qmul (qeps (k + 1)) (qsub y x))) := by unfold qsub; rat_ring
  have r7 : qEq (qmul (qadd (qeps (k + 1)) (qeps (k + 1))) (qsub y x))
      (qadd (qmul (qeps (k + 1)) (qsub y x)) (qmul (qeps (k + 1)) (qsub y x))) := by unfold qsub; rat_ring
  unfold qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- **D2. The negation rule**: if `g' = f`, then `(−g)' = −f`. -/
theorem antideriv_neg (F : UCFun) {g : QExpr → QExpr} {δ : Nat → Nat} (hg : F.Antideriv g δ) :
    F.neg.Antideriv (fun x => qneg (g x)) δ := by
  intro k x y hx hy hxy hs
  obtain ⟨g1, g2⟩ := hg k x y hx hy hxy hs
  change qle (qmul (qsub (qneg (F.f x)) (qeps k)) (qsub y x)) (qsub (qneg (g y)) (qneg (g x))) ∧
    qle (qsub (qneg (g y)) (qneg (g x))) (qmul (qadd (qneg (F.f x)) (qeps k)) (qsub y x))
  have r1 : qEq (qmul (qsub (qneg (F.f x)) (qeps k)) (qsub y x)) (qneg (qmul (qadd (F.f x) (qeps k)) (qsub y x))) := by
    unfold qsub; rat_ring
  have r2 : qEq (qmul (qadd (qneg (F.f x)) (qeps k)) (qsub y x)) (qneg (qmul (qsub (F.f x) (qeps k)) (qsub y x))) := by
    unfold qsub; rat_ring
  unfold qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

end UCFun

/-- **D3. The linear rule**: `(c·x)' = c`. -/
theorem antideriv_linear (c : QExpr) : (constF c).Antideriv (fun x => qmul c x) (fun k => k) := by
  intro k x y _ _ hxy _
  have d0 : qle qzero (qsub y x) := by unfold qsub; rat_linarith
  have m := qmul_nonneg (qeps_nonneg k) d0
  change qle (qmul (qsub c (qeps k)) (qsub y x)) (qsub (qmul c y) (qmul c x)) ∧
    qle (qsub (qmul c y) (qmul c x)) (qmul (qadd c (qeps k)) (qsub y x))
  have r1 : qEq (qmul (qsub c (qeps k)) (qsub y x)) (qsub (qsub (qmul c y) (qmul c x)) (qmul (qeps k) (qsub y x))) := by
    unfold qsub; rat_ring
  have r2 : qEq (qmul (qadd c (qeps k)) (qsub y x)) (qadd (qsub (qmul c y) (qmul c x)) (qmul (qeps k) (qsub y x))) := by
    unfold qsub; rat_ring
  unfold qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- **D4. The increment is unique**: two antiderivatives of the same act have the same increment over [0,1]. -/
theorem increment_unique (F : UCFun) {g₁ g₂ : QExpr → QExpr} {δ₁ δ₂ : Nat → Nat}
    (h₁ : F.Antideriv g₁ δ₁) (h₂ : F.Antideriv g₂ δ₂) :
    rEq (rofQ (qsub (g₁ qone) (g₁ qzero))) (rofQ (qsub (g₂ qone) (g₂ qzero))) :=
  rEq_trans (rEq_symm (F.newton_leibniz h₁)) (F.newton_leibniz h₂)

end VR.Numbers

#print axioms VR.Numbers.UCFun.antideriv_add
#print axioms VR.Numbers.UCFun.antideriv_neg
#print axioms VR.Numbers.antideriv_linear
#print axioms VR.Numbers.increment_unique
