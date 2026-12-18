-- VRCycle/Numbers/RealsProductUC.lean
-- The product's derivative `f·h + g·f₂` as an act, and integration by parts (2026-12-18, the holes queue).
--
-- VR proves every act bounded (`ucf_bound`) and every antiderivative bounded (`antideriv_bounded`) only as an
-- existence in Prop; a modulus is data, so the bounds here are SUPPLIED (as `|c| ≤ 2^B` in `RealsIntegralSmul`).
--   * U1 the product of two acts bounded by `2^BF`, `2^BG` is an act, `ω k = F.ω (k+1+BG) + G.ω (k+1+BF)`     (`mul`)
--   * U2 a raw `g` with `HasDeriv p g δ`, `|p| ≤ C`, `C + 1 ≤ 2^B` is an act with values `g`,
--     `ω n = δ 0 + (n + B)` (local Lipschitz bound, both orders by `qle_total`, no LEM)                      (`ofDeriv`)
--   * U3 with one `B` bounding `f, f₂, g, h`: `f·h + g·f₂` is an act, and it is the derivative of `g·h`
--     in VR's own sense                                                                  (`prodDeriv`, `prodDeriv_antideriv`)
--   * U4 integration by parts: `∫₀¹(f·h + g·f₂) ≈ g(1)h(1) − g(0)h(0)`, and split,
--     `∫₀¹ f·h ≈ (g(1)h(1) − g(0)h(0)) − ∫₀¹ g·f₂`                       (`integration_by_parts`, `integration_by_parts_split`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 42, commit a1f56fd):
-- the bounds found rather than supplied; real multipliers; endpoints other than 0 and 1.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsChain
import VR.Numbers.RealsNewtonLeibniz
import VR.Numbers.RealsIntegralLaws

namespace VR.Numbers

open VR

set_option genInjectivity false

/-- `2^B + 1 ≤ 2^(B+1)`. -/
theorem pow2_succ_ge (B : Nat) : qle (qadd (qofInt (pow2 B)) qone) (qofInt (pow2 (B + 1))) := by
  have h1 : qle qone (qofInt (pow2 B)) := qofInt_le (one_le_den (qeps B))
  have h2 : qle (qofInt (iadd (pow2 B) (pow2 B))) (qofInt (pow2 (B + 1))) :=
    qofInt_le (intLe_of_intEq (intEq_symm _ _ (pow2_succ B)))
  have h3 := qofInt_add (pow2 B) (pow2 B)
  rat_linarith

theorem qeps_le_one (k : Nat) : qle (qeps k) qone := by
  have h := rc_qeps_anti (Nat.zero_le k)
  have e := qeps_zero
  rat_linarith

namespace UCFun

/-- **U1. The product of two bounded acts is an act** (bounds as data). -/
def mul (F G : UCFun) (BF BG : Nat) (hF : ∀ x, inUnit x → qclose (F.f x) qzero (qofInt (pow2 BF)))
    (hG : ∀ x, inUnit x → qclose (G.f x) qzero (qofInt (pow2 BG))) : UCFun where
  f := fun x => qmul (F.f x) (G.f x)
  ω := fun k => F.ω (k + 1 + BG) + G.ω (k + 1 + BF)
  hω := fun k x y hx hy h => by
    obtain ⟨f1, f2⟩ := F.hω (k + 1 + BG) x y hx hy (qclose_mono h (rc_qeps_anti (Nat.le_add_right _ _)))
    obtain ⟨g1, g2⟩ := G.hω (k + 1 + BF) x y hx hy (qclose_mono h (rc_qeps_anti (Nat.le_add_left _ _)))
    have dF : qclose (qsub (F.f x) (F.f y)) qzero (qeps (k + 1 + BG)) := by
      have s : qEq (qsub (qsub (F.f x) (F.f y)) qzero) (qsub (F.f x) (F.f y)) := by unfold qsub; rat_ring
      exact ⟨by rat_linarith, by rat_linarith⟩
    have dG : qclose (qsub (G.f x) (G.f y)) qzero (qeps (k + 1 + BF)) := by
      have s : qEq (qsub (qsub (G.f x) (G.f y)) qzero) (qsub (G.f x) (G.f y)) := by unfold qsub; rat_ring
      exact ⟨by rat_linarith, by rat_linarith⟩
    obtain ⟨a1, a2⟩ := qmul_abs_bound dF (hG x hx)
    obtain ⟨b1, b2⟩ := qmul_abs_bound (hF y hy) dG
    have p1 := qpow2_mul_eps BG (k + 1)
    have p2 := qpow2_mul_eps BF (k + 1)
    have e := qeps_succ_add k
    have r1 : qEq (qmul (qeps (k + 1 + BG)) (qofInt (pow2 BG))) (qmul (qofInt (pow2 BG)) (qeps (k + 1 + BG))) := by
      rat_ring
    have r2 : qEq (qsub (qmul (F.f x) (G.f x)) (qmul (F.f y) (G.f y)))
        (qadd (qsub (qmul (qsub (F.f x) (F.f y)) (G.f x)) qzero)
          (qsub (qmul (F.f y) (qsub (G.f x) (G.f y))) qzero)) := by unfold qsub; rat_ring
    exact ⟨by rat_linarith, by rat_linarith⟩

end UCFun

/-- **U2. A raw function with a bounded derivative is an act** (its values are `g`). -/
def ofDeriv {p g : QExpr → QExpr} {δ : Nat → Nat} (hg : HasDeriv p g δ) (C : QExpr)
    (hC : ∀ x, inUnit x → qclose (p x) qzero C) (B : Nat) (hB : qle (qadd C qone) (qofInt (pow2 B))) : UCFun where
  f := g
  ω := fun n => δ 0 + (n + B)
  hω := fun n x y hx hy h => by
    have z1 : qle qzero qone := by have := qeps_nonneg 0; have := qeps_zero; rat_linarith
    have hz : inUnit qzero := ⟨qle_refl _, z1⟩
    obtain ⟨c1, c2⟩ := hC qzero hz
    have k0 : qle qzero (qadd C qone) := by unfold qsub at c1 c2; rat_linarith
    have e1 : qle (qeps (δ 0 + (n + B))) (qeps (δ 0)) := rc_qeps_anti (Nat.le_add_right _ _)
    have e2 : qle (qeps (δ 0 + (n + B))) (qeps (n + B)) := rc_qeps_anti (Nat.le_add_left _ _)
    obtain ⟨h1, h2⟩ := h
    rcases qle_total x y with hxy | hyx
    · have hΔ : qle (qsub y x) (qeps (δ 0)) := by unfold qsub at *; rat_linarith
      have L := hasDeriv_lip hg hx hy hxy hΔ (hC x hx) (qeps_le_one 0)
      have d0 : qle qzero (qsub y x) := by unfold qsub at *; rat_linarith
      have hd : qle (qsub y x) (qeps (n + B)) := by unfold qsub at *; rat_linarith
      obtain ⟨s1, s2⟩ := lip_small L k0 hB d0 hd
      unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
    · have hΔ : qle (qsub x y) (qeps (δ 0)) := by unfold qsub at *; rat_linarith
      have L := hasDeriv_lip hg hy hx hyx hΔ (hC y hy) (qeps_le_one 0)
      have d0 : qle qzero (qsub x y) := by unfold qsub at *; rat_linarith
      have hd : qle (qsub x y) (qeps (n + B)) := by unfold qsub at *; rat_linarith
      obtain ⟨s1, s2⟩ := lip_small L k0 hB d0 hd
      unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩

/-- **U3. `f·h + g·f₂` as an act**, with one `B` bounding `f, f₂, g, h` on [0,1]. -/
def prodDeriv (F F₂ : UCFun) {g h : QExpr → QExpr} {δ₁ δ₂ : Nat → Nat}
    (hg : F.Antideriv g δ₁) (hh : F₂.Antideriv h δ₂) (B : Nat)
    (bF : ∀ x, inUnit x → qclose (F.f x) qzero (qofInt (pow2 B)))
    (bF₂ : ∀ x, inUnit x → qclose (F₂.f x) qzero (qofInt (pow2 B)))
    (bg : ∀ x, inUnit x → qclose (g x) qzero (qofInt (pow2 B)))
    (bh : ∀ x, inUnit x → qclose (h x) qzero (qofInt (pow2 B))) : UCFun :=
  UCFun.add
    (UCFun.mul F (ofDeriv (hasDeriv_of_antideriv F₂ hh) _ bF₂ (B + 1) (pow2_succ_ge B)) B B bF bh)
    (UCFun.mul (ofDeriv (hasDeriv_of_antideriv F hg) _ bF (B + 1) (pow2_succ_ge B)) F₂ B B bg bF₂)

/-- Its values are `f·h + g·f₂`, by definition. -/
theorem prodDeriv_f (F F₂ : UCFun) {g h : QExpr → QExpr} {δ₁ δ₂ : Nat → Nat}
    (hg : F.Antideriv g δ₁) (hh : F₂.Antideriv h δ₂) (B : Nat) bF bF₂ bg bh (x : QExpr) :
    (prodDeriv F F₂ hg hh B bF bF₂ bg bh).f x = qadd (qmul (F.f x) (h x)) (qmul (g x) (F₂.f x)) := rfl

/-- **U3. It is the derivative of `g·h`**, in VR's own sense. -/
theorem prodDeriv_antideriv (F F₂ : UCFun) {g h : QExpr → QExpr} {δ₁ δ₂ : Nat → Nat}
    (hg : F.Antideriv g δ₁) (hh : F₂.Antideriv h δ₂) (B : Nat) bF bF₂ bg bh :
    ∃ δ : Nat → Nat, (prodDeriv F F₂ hg hh B bF bF₂ bg bh).Antideriv (fun x => qmul (g x) (h x)) δ := by
  obtain ⟨B', hd⟩ := product_rule F F₂ hg hh
  exact ⟨_, hd⟩

/-- `P ≈ X` and `P ≈ A + B` give `A ≈ X − B`. -/
theorem split_of_sum {P A Bi X : RExpr} (i1 : rEq P X) (i2 : rEq P (radd A Bi)) : rEq A (radd X (rneg Bi)) := by
  refine rEq_trans (rEq_symm (radd_zero A)) ?_
  refine rEq_trans (radd_respects (rEq_refl A) (rEq_symm (radd_neg Bi))) ?_
  refine rEq_trans (rEq_symm (radd_assoc A Bi (rneg Bi))) ?_
  exact radd_respects (rEq_trans (rEq_symm i2) i1) (rEq_refl _)

/-- **U4. Integration by parts**: `∫₀¹(f·h + g·f₂) ≈ g(1)h(1) − g(0)h(0)`. -/
theorem integration_by_parts (F F₂ : UCFun) {g h : QExpr → QExpr} {δ₁ δ₂ : Nat → Nat}
    (hg : F.Antideriv g δ₁) (hh : F₂.Antideriv h δ₂) (B : Nat) bF bF₂ bg bh :
    rEq (prodDeriv F F₂ hg hh B bF bF₂ bg bh).integral
      (rofQ (qsub (qmul (g qone) (h qone)) (qmul (g qzero) (h qzero)))) := by
  obtain ⟨δ, hd⟩ := prodDeriv_antideriv F F₂ hg hh B bF bF₂ bg bh
  exact UCFun.newton_leibniz _ hd

/-- **U4, split**: `∫₀¹ f·h ≈ (g(1)h(1) − g(0)h(0)) − ∫₀¹ g·f₂`. -/
theorem integration_by_parts_split (F F₂ : UCFun) {g h : QExpr → QExpr} {δ₁ δ₂ : Nat → Nat}
    (hg : F.Antideriv g δ₁) (hh : F₂.Antideriv h δ₂) (B : Nat) bF bF₂ bg bh :
    rEq (UCFun.mul F (ofDeriv (hasDeriv_of_antideriv F₂ hh) _ bF₂ (B + 1) (pow2_succ_ge B)) B B bF bh).integral
      (radd (rofQ (qsub (qmul (g qone) (h qone)) (qmul (g qzero) (h qzero))))
        (rneg (UCFun.mul (ofDeriv (hasDeriv_of_antideriv F hg) _ bF (B + 1) (pow2_succ_ge B)) F₂ B B bg bF₂).integral)) := by
  have i1 := integration_by_parts F F₂ hg hh B bF bF₂ bg bh
  have i2 := UCFun.integral_add
    (UCFun.mul F (ofDeriv (hasDeriv_of_antideriv F₂ hh) _ bF₂ (B + 1) (pow2_succ_ge B)) B B bF bh)
    (UCFun.mul (ofDeriv (hasDeriv_of_antideriv F hg) _ bF (B + 1) (pow2_succ_ge B)) F₂ B B bg bF₂)
  exact split_of_sum i1 i2

end VR.Numbers

#print axioms VR.Numbers.pow2_succ_ge
#print axioms VR.Numbers.qeps_le_one
#print axioms VR.Numbers.UCFun.mul
#print axioms VR.Numbers.ofDeriv
#print axioms VR.Numbers.prodDeriv
#print axioms VR.Numbers.prodDeriv_f
#print axioms VR.Numbers.prodDeriv_antideriv
#print axioms VR.Numbers.split_of_sum
#print axioms VR.Numbers.integration_by_parts
#print axioms VR.Numbers.integration_by_parts_split
