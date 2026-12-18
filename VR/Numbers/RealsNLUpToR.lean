-- VRCycle/Numbers/RealsNLUpToR.lean
-- Newton–Leibniz at REAL points (2026-12-18, the holes queue).
--
-- `g` an antiderivative of the act `F` (`F.Antideriv g δ`, RealsNewtonLeibniz); reals with terms in [0,1].
--   * G0 the depth-`n` form of `nl_upTo`, uniform in the rational `x`                          (`nl_upTo_seq`, RealsNLUpTo)
--   * G1 `|x − y| ≤ d`, `|x − y| ≤ ε_{δ 0}`, `|f| ≤ C` on [0,1] ⇒ `|g x − g y| ≤ (C + 1)·d`        (`g_lip`)
--   * G2 `n ↦ g(x_n)` is a real, `g(x)` — the bound is opened inside the Prop Cauchy condition   (`gR`)
--   * G3 `∫₀ˣ f ≈ g(x) − g(0)` as reals, term by term from G0                                   (`nl_upToR`)
--   * G4 `∫ₐᵇ f ≈ g(b) − g(a)` for real `a, b`                                                   (`nl_betweenR`)
--   * G5 at a rational `q` it is `g q`                                                          (`gR_rat`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 46, commit 938daf0):
-- `g` given only on reals; endpoints whose terms leave [0,1].
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsNLUpTo
import VR.Numbers.RealsUpToR

namespace VR.Numbers

open VR

set_option genInjectivity false

namespace UCFun

/-- The linear end of G1 (`x ≤ y`): the antiderivative's band at `k = 0` with `|f x| ≤ C` gives `(C + 1)·d`. -/
theorem lip_of_band {gx gy fx C d e0 x y : QExpr} (b1 : qle (qmul (qsub fx e0) (qsub y x)) (qsub gy gx))
    (b2 : qle (qsub gy gx) (qmul (qadd fx e0) (qsub y x))) (hf : qclose fx qzero C) (he : qEq e0 qone)
    (hxy : qle x y) (hd : qle (qsub y x) d) : qclose gx gy (qmul (qadd C qone) d) := by
  obtain ⟨f1, f2⟩ := hf
  have C1 : qle qzero (qadd C qone) := by unfold qsub at *; have := qle_of_qlt qone_pos; rat_linarith
  have yx : qle qzero (qsub y x) := by unfold qsub at *; rat_linarith
  have m1 := qmul_le_mul_of_nonneg (show qle (qadd fx e0) (qadd C qone) by unfold qsub at *; rat_linarith) yx
  have m2 := qmul_le_mul_of_nonneg (show qle (qneg (qadd C qone)) (qsub fx e0) by unfold qsub at *; rat_linarith) yx
  have m3 := qmul_le_mul_of_nonneg hd C1
  have r1 : qEq (qmul (qadd C qone) (qsub y x)) (qmul (qsub y x) (qadd C qone)) := by rat_ring
  have r2 : qEq (qmul (qneg (qadd C qone)) (qsub y x)) (qneg (qmul (qsub y x) (qadd C qone))) := by rat_ring
  have r3 : qEq (qmul d (qadd C qone)) (qmul (qadd C qone) d) := by rat_ring
  unfold qclose
  constructor
  · unfold qsub at *; rat_linarith
  · unfold qsub at *; rat_linarith

/-- **G1**: an antiderivative is `(C + 1)`-Lipschitz between points at most `ε_{δ 0}` apart. -/
theorem g_lip (F : UCFun) {g : QExpr → QExpr} {δ : Nat → Nat} (hg : F.Antideriv g δ) {C : QExpr}
    (hC : ∀ p, inUnit p → qclose (F.f p) qzero C) {x y d : QExpr} (hx : inUnit x) (hy : inUnit y)
    (hxy : qclose x y d) (hs : qclose x y (qeps (δ 0))) : qclose (g x) (g y) (qmul (qadd C qone) d) := by
  obtain ⟨d1, d2⟩ := hxy
  obtain ⟨s1, s2⟩ := hs
  rcases qle_total x y with h | h
  · obtain ⟨b1, b2⟩ := hg 0 x y hx hy h (by unfold qsub at *; rat_linarith)
    exact lip_of_band b1 b2 (hC x hx) qeps_zero h (by unfold qsub at *; rat_linarith)
  · obtain ⟨b1, b2⟩ := hg 0 y x hy hx h (by unfold qsub at *; rat_linarith)
    exact qclose_symm (lip_of_band b1 b2 (hC y hy) qeps_zero h (by unfold qsub at *; rat_linarith))

/-- **G2. `g` at a real `x`** whose terms lie in [0,1]. -/
def gR (F : UCFun) {g : QExpr → QExpr} {δ : Nat → Nat} (hg : F.Antideriv g δ) (x : RExpr)
    (hx : ∀ n, inUnit (x.seq n)) : RExpr where
  seq := fun n => g (x.seq n)
  cauchy := fun k => by
    obtain ⟨C, _, hC⟩ := ucf_bound F
    obtain ⟨B, hB1, _⟩ := qexpr_bound (qadd C qone)
    have hB : qle (qadd C qone) (qofInt (pow2 B)) := by
      unfold qsub at hB1; have s := qadd_zero (qadd C qone); rat_linarith
    obtain ⟨N, hN⟩ := x.cauchy (k + B + δ 0)
    refine ⟨N, fun m n hm hn => ?_⟩
    have c := hN m n hm hn
    have e1 : qle (qeps (k + B + δ 0)) (qeps (k + B)) := qeps_le_add (k + B) (δ 0)
    have e2 : qle (qeps (k + B + δ 0)) (qeps (δ 0)) := rc_qeps_anti (Nat.le_add_left (δ 0) (k + B))
    have t := F.g_lip hg hC (hx m) (hx n) (qclose_mono c e1) (qclose_mono c e2)
    exact qclose_mono t (bound_eps hB k)

/-- **G3. Newton–Leibniz on [0, x] for a real `x`**: `∫₀ˣ f ≈ g(x) − g(0)`. -/
theorem nl_upToR (F : UCFun) {g : QExpr → QExpr} {δ : Nat → Nat} (hg : F.Antideriv g δ) (x : RExpr)
    (hx : ∀ n, inUnit (x.seq n)) : rEq (F.upToR x hx) (radd (F.gR hg x hx) (rneg (rofQ (g qzero)))) :=
  fun k => ⟨δ k, fun n hn => F.nl_upTo_seq hg (hx n) k n hn⟩

/-- **G4. Newton–Leibniz on [a, b] for real `a, b`**: `∫ₐᵇ f ≈ g(b) − g(a)`. -/
theorem nl_betweenR (F : UCFun) {g : QExpr → QExpr} {δ : Nat → Nat} (hg : F.Antideriv g δ) (a b : RExpr)
    (ha : ∀ n, inUnit (a.seq n)) (hb : ∀ n, inUnit (b.seq n)) :
    rEq (F.betweenR a b ha hb) (radd (F.gR hg b hb) (rneg (F.gR hg a ha))) := by
  intro k
  refine ⟨δ (k + 1), fun n hn => ?_⟩
  obtain ⟨c1a, c1b⟩ := F.nl_upTo_seq hg (hb n) (k + 1) n hn
  obtain ⟨c2a, c2b⟩ := F.nl_upTo_seq hg (ha n) (k + 1) n hn
  have e := qeps_succ_add k
  change qclose (qadd (F.I (b.seq n) qzero 0 n) (qneg (F.I (a.seq n) qzero 0 n)))
    (qadd (g (b.seq n)) (qneg (g (a.seq n)))) (qeps k)
  unfold qclose qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- **G5.** At a rational `q`, `g(q)`. -/
theorem gR_rat (F : UCFun) {g : QExpr → QExpr} {δ : Nat → Nat} (hg : F.Antideriv g δ) (q : QExpr) (hq : inUnit q) :
    rEq (F.gR hg (rofQ q) (fun _ => hq)) (rofQ (g q)) :=
  rEq_of_seq (fun _ => qEq_refl _)

end UCFun

end VR.Numbers

#print axioms VR.Numbers.UCFun.lip_of_band
#print axioms VR.Numbers.UCFun.g_lip
#print axioms VR.Numbers.UCFun.gR
#print axioms VR.Numbers.UCFun.nl_upToR
#print axioms VR.Numbers.UCFun.nl_betweenR
#print axioms VR.Numbers.UCFun.gR_rat
