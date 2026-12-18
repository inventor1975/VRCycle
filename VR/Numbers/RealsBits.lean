-- VRCycle/Numbers/RealsBits.lean
-- Bounds FOUND, not supplied (2026-12-18, the holes queue, addendum 48).
--
-- `RealsIntegralSmul` and `RealsProductUC` take `|c| ≤ 2^B` and `|f| ≤ 2^B` as data from the caller, because
-- `qexpr_bound` and `ucf_bound` were existences in Prop. They are now corollaries of definitions:
--   * K1 `ibits e = O_inv (a + b)` for `e = a − b`, and `−2^B ≤ e ≤ 2^B`                       (`ibits`, `intExpr_bits`, RealsOp)
--   * K2 `qbits q = ibits q.num`, and `|q| ≤ 2^(qbits q)`                                      (`qbits`, `qexpr_bits`, RealsOp)
--   * K3 the bound of R2 as a definition                                                     (`ucfC`, `ucfC_spec`, RealsProduct)
--   * K4 the users, with nothing supplied: `c·F` and `∫(c·F) ≈ c·∫F`; `F·G` an act         (`smulQ`, `integral_smulQ`, `mulB`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 48, commit 8929851):
-- the SMALLEST B; bounds for real multipliers.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsIntegralSmul
import VR.Numbers.RealsProductUC

namespace VR.Numbers

open VR

set_option genInjectivity false

/-- `|F x| ≤ 2^B` on [0,1] with `B = qbits (ucfC F)` found. -/
theorem ucf_pow2 (F : UCFun) : ∀ x, inUnit x → qclose (F.f x) qzero (qofInt (pow2 (qbits (ucfC F)))) := by
  intro x hx
  obtain ⟨c1, c2⟩ := (ucfC_spec F).2 x hx
  obtain ⟨b1, b2⟩ := qexpr_bits (ucfC F)
  unfold qclose; unfold qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

namespace UCFun

/-- **K4** `c·F` with the bound of `c` found. -/
def smulQ (c : QExpr) (F : UCFun) : UCFun := F.smul c (qbits c) (qexpr_bits c)

/-- **K4** `∫₀¹ (c·F) ≈ c·∫₀¹ F`, nothing supplied. -/
theorem integral_smulQ (c : QExpr) (F : UCFun) : rEq (F.smulQ c).integral (rmul (rofQ c) F.integral) :=
  integral_smul c (qbits c) (qexpr_bits c) F

/-- **K4** the product of two acts, both bounds found. -/
def mulB (F G : UCFun) : UCFun := F.mul G (qbits (ucfC F)) (qbits (ucfC G)) (ucf_pow2 F) (ucf_pow2 G)

/-- The values of `mulB` are the products. -/
theorem mulB_f (F G : UCFun) (x : QExpr) : (F.mulB G).f x = qmul (F.f x) (G.f x) := rfl

end UCFun

end VR.Numbers

#print axioms VR.Numbers.ucf_pow2
#print axioms VR.Numbers.UCFun.smulQ
#print axioms VR.Numbers.UCFun.integral_smulQ
#print axioms VR.Numbers.UCFun.mulB
#print axioms VR.Numbers.UCFun.mulB_f
