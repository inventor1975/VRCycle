-- VRCycle/Numbers/RealsBrouwer.lean
-- Brouwer's fixed-point theorem on [0,1], for every uniformly continuous act (the curator, 2026-12-16 23:21:
-- «закрываем дыры»).
--
-- A function is an act: `f` on rationals with rational values and its modulus of uniform continuity on [0,1]
-- (`UCFun`, as in `RealsIVT`).  If `f` maps the rationals of [0,1] into [0,1], then `h(x) = x − f(x)` is again such an
-- act (modulus `k ↦ (k+1) + ω(k+1)`), `h(0) ≤ 0 ≤ h(1)`, and the IVT's bisection gives a real `c ∈ [0,1]` with
-- `h(c) ≈ 0`, i.e. `f(c) ≈ c` — EXACTLY: the sign of `h` at a rational is a rational comparison, an act.
--
-- MEASURED (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 16, commit 26a746a):
--   B1 `shift`          — `x − f(x)` is a UCFun;
--   B2 `brouwer`        — a fixed point, `rEq (f c) c`;
--   B3 `halfBack_fixed` — `f(x) = 1 − x/2`: the constructed c satisfies `c + c/2 = 1` (c = 2/3, written without
--                         the numeral 3).
-- Not claimed: `f` with REAL values at rationals (there the IVT costs LLPO), dimension ≥ 2 (Sperner — later).
-- Found while freezing: the ε-maximum was already proved (`RealsMax.sup_approached`, `max_exists`).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsIVT

namespace VR.Numbers

open VR

set_option genInjectivity false

namespace UCFun

variable (F : UCFun)

/-- **B1.** `h(x) = x − f(x)`, an act with modulus `k ↦ (k+1) + ω(k+1)`. -/
def shift : UCFun where
  f := fun x => qsub x (F.f x)
  ω := fun k => (k + 1) + F.ω (k + 1)
  hω := fun k x y hx hy hc => by
    have a1 : qle (qeps ((k + 1) + F.ω (k + 1))) (qeps (k + 1)) := qeps_le_add (k + 1) (F.ω (k + 1))
    have a2 : qle (qeps ((k + 1) + F.ω (k + 1))) (qeps (F.ω (k + 1))) := rc_qeps_anti (Nat.le_add_left _ _)
    have c1 := F.hω (k + 1) x y hx hy (qclose_mono hc a2)
    have c2 := qclose_mono hc a1
    have e := qeps_succ_add k
    obtain ⟨u1, u2⟩ := c1
    obtain ⟨v1, v2⟩ := c2
    constructor <;> (unfold qsub at *) <;> rat_linarith

/-- **B2. Brouwer on [0,1]**: an act mapping the rationals of [0,1] into [0,1] has a fixed point. -/
theorem brouwer (hmap : ∀ p, inUnit p → inUnit (F.f p)) :
    ∃ c : RExpr, ∃ hc : ∀ n, inUnit (c.seq n), rEq (F.onR c hc) c := by
  have h0 : qle ((F.shift).f qzero) qzero := by
    obtain ⟨a, _⟩ := hmap qzero ⟨qle_refl _, qle_of_qlt qone_pos⟩
    change qle (qsub qzero (F.f qzero)) qzero
    unfold qsub; rat_linarith
  have h1 : qle qzero ((F.shift).f qone) := by
    obtain ⟨_, b⟩ := hmap qone ⟨qle_of_qlt qone_pos, qle_refl _⟩
    change qle qzero (qsub qone (F.f qone))
    unfold qsub; rat_linarith
  obtain ⟨c, hc, hz⟩ := ivt F.shift h0 h1
  refine ⟨c, hc, fun k => ?_⟩
  obtain ⟨N, hN⟩ := hz k
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨u1, u2⟩ := hN n hn
  change qle (qsub (qsub (c.seq n) (F.f (c.seq n))) qzero) (qeps k) at u1
  change qle (qneg (qeps k)) (qsub (qsub (c.seq n) (F.f (c.seq n))) qzero) at u2
  change qle (qsub (F.f (c.seq n)) (c.seq n)) (qeps k) ∧ qle (qneg (qeps k)) (qsub (F.f (c.seq n)) (c.seq n))
  constructor <;> (unfold qsub at *) <;> rat_linarith

end UCFun

/-- `f(x) = 1 − x/2`. -/
def halfBack : UCFun where
  f := fun x => qsub qone (qmul x (qeps 1))
  ω := fun k => k
  hω := fun k x y _ _ hc => by
    obtain ⟨u1, u2⟩ := hc
    change qle (qsub x y) (qeps k) at u1
    change qle (qneg (qeps k)) (qsub x y) at u2
    have e1 := qeps_nonneg 1
    have ek := qeps_nonneg k
    have h1 : qle (qeps 1) qone := by have := qeps_succ_add 0; have := qeps_zero; rat_linarith
    have m1 := qmul_le_mul_of_nonneg u1 e1
    have m2 := qmul_le_mul_of_nonneg u2 e1
    have p1 := qmul_le_mul_of_nonneg h1 ek
    have r1 : qEq (qmul qone (qeps k)) (qeps k) := by rat_ring
    change qclose (qsub qone (qmul x (qeps 1))) (qsub qone (qmul y (qeps 1))) (qeps k)
    constructor <;> (unfold qsub at *) <;> rat_linarith

/-- B3. The fixed point of `1 − x/2` satisfies `c + c/2 = 1` (c = 2/3). -/
theorem halfBack_fixed : ∃ c : RExpr, ∃ hc : ∀ n, inUnit (c.seq n), rEq (halfBack.onR c hc) c ∧
    ∀ k, ∃ N, ∀ n, N ≤ n → qclose (qadd (c.seq n) (qmul (c.seq n) (qeps 1))) qone (qeps k) := by
  have hmap : ∀ p, inUnit p → inUnit (halfBack.f p) := fun p ⟨a, b⟩ => by
    have e1 := qeps_nonneg 1
    have h1 : qle (qeps 1) qone := by have := qeps_succ_add 0; have := qeps_zero; rat_linarith
    have m1 := qmul_le_mul_of_nonneg a e1
    have m2 := qmul_le_mul_of_nonneg b e1
    have r0 : qEq (qmul qzero (qeps 1)) qzero := by rat_ring
    have r1 : qEq (qmul qone (qeps 1)) (qeps 1) := by rat_ring
    change inUnit (qsub qone (qmul p (qeps 1)))
    constructor <;> (unfold qsub) <;> rat_linarith
  obtain ⟨c, hc, hf⟩ := halfBack.brouwer hmap
  refine ⟨c, hc, hf, fun k => ?_⟩
  obtain ⟨N, hN⟩ := hf k
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨u1, u2⟩ := hN n hn
  change qle (qsub (qsub qone (qmul (c.seq n) (qeps 1))) (c.seq n)) (qeps k) at u1
  change qle (qneg (qeps k)) (qsub (qsub qone (qmul (c.seq n) (qeps 1))) (c.seq n)) at u2
  constructor <;> (unfold qsub at *) <;> rat_linarith

end VR.Numbers

#print axioms VR.Numbers.UCFun.shift
#print axioms VR.Numbers.UCFun.brouwer
#print axioms VR.Numbers.halfBack
#print axioms VR.Numbers.halfBack_fixed
