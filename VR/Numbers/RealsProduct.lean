-- VRCycle/Numbers/RealsProduct.lean
-- The product rule for VR's derivative (the curator, 2026-12-16 23:21: «закрываем дыры»).
--
-- VR's derivative `F.Antideriv g δ` uses the UCFun `F` only through its values; the product's derivative
-- `f·h + g·f₂` is not yet packaged as a UCFun, so the rule is stated for the raw predicate `HasDeriv p g δ`
-- (`F.Antideriv g δ` is `HasDeriv F.f g δ` by definition: `hasDeriv_of_antideriv`).
--   * R1 `|u| ≤ c`, `|w| ≤ C` ⇒ `|u·w| ≤ c·C` — by cases on the sign of `w` (`qle_total`, no LEM)        (`qmul_close`)
--   * R2 every UCFun is bounded on [0,1]                                                                (`ucf_bound`)
--   * R3 an antiderivative moves by at most `(C+1)·ε_d` on a dyadic box; hence it is bounded on [0,1]
--                                                                                  (`antideriv_box`, `antideriv_bounded`)
--   * R4 product rule: `g' = f`, `h' = f₂` ⇒ `(g·h)' = f·h + g·f₂`, modulus `δ k = δ₁ j + (δ₂ j + j)`,
--     `j = k + 2 + B`, `2^B` above the bounds                                                           (`product_rule`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 21, commit 66fbefe):
-- that `f·h + g·f₂` is a UCFun (so no integration by parts yet); the chain rule.
-- Sabotage, measured: the wrong formula `f·h + h·f₂` is refused at the last linear step (no certificate). The predicted
-- sabotage «drop the +2 in j» was WRONG: the three error terms are bounded jointly by `2^B`, so `j = k + B` also
-- compiles — the `+2` is slack, kept as frozen.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsDeriv

namespace VR.Numbers

open VR

set_option genInjectivity false

/-- The derivative predicate on raw functions: `p` is the derivative of `g` on [0,1] with modulus `δ`. -/
def HasDeriv (p g : QExpr → QExpr) (δ : Nat → Nat) : Prop :=
  ∀ k x y, inUnit x → inUnit y → qle x y → qle (qsub y x) (qeps (δ k)) →
    qle (qmul (qsub (p x) (qeps k)) (qsub y x)) (qsub (g y) (g x)) ∧
    qle (qsub (g y) (g x)) (qmul (qadd (p x) (qeps k)) (qsub y x))

theorem hasDeriv_of_antideriv (F : UCFun) {g : QExpr → QExpr} {δ : Nat → Nat} (hg : F.Antideriv g δ) :
    HasDeriv F.f g δ := hg

/-- **R1**: `|u| ≤ c` and `|w| ≤ C` give `|u·w| ≤ c·C`. -/
theorem qmul_close {u w c C : QExpr} (hu : qclose u qzero c) (hw : qclose w qzero C) :
    qclose (qmul u w) qzero (qmul c C) := by
  obtain ⟨u1, u2⟩ := hu
  obtain ⟨w1, w2⟩ := hw
  unfold qsub at u1 u2 w1 w2
  have hc : qle qzero c := by rat_linarith
  have uc : qle u c := by rat_linarith
  have cu : qle (qneg c) u := by rat_linarith
  have wC : qle w qzero ∨ qle qzero w := qle_total w qzero
  unfold qclose qsub
  rcases wC with wn | wp
  · have nw : qle qzero (qneg w) := by rat_linarith
    have nC : qle (qneg w) C := by rat_linarith
    have h1 := qmul_le_mul_of_nonneg uc nw
    have h2 := qmul_le_mul_of_nonneg cu nw
    have h3 := qmul_le_mul_of_nonneg nC hc
    have i1 : qEq (qmul u (qneg w)) (qneg (qmul u w)) := by rat_ring
    have i2 : qEq (qmul c (qneg w)) (qneg (qmul c w)) := by rat_ring
    have i3 : qEq (qmul (qneg c) (qneg w)) (qmul c w) := by rat_ring
    have i4 : qEq (qmul (qneg w) c) (qneg (qmul c w)) := by rat_ring
    have i5 : qEq (qmul C c) (qmul c C) := by rat_ring
    exact ⟨by rat_linarith, by rat_linarith⟩
  · have wC' : qle w C := by rat_linarith
    have h1 := qmul_le_mul_of_nonneg uc wp
    have h2 := qmul_le_mul_of_nonneg cu wp
    have h3 := qmul_le_mul_of_nonneg wC' hc
    have i3 : qEq (qmul (qneg c) w) (qneg (qmul c w)) := by rat_ring
    have i4 : qEq (qmul w c) (qmul c w) := by rat_ring
    have i5 : qEq (qmul C c) (qmul c C) := by rat_ring
    exact ⟨by rat_linarith, by rat_linarith⟩

theorem in_of_unit {p : QExpr} (hp : inUnit p) : In p qzero 0 := by
  obtain ⟨p1, p2⟩ := hp
  have e : qEq (qeps 0) qone := qeps_zero
  exact ⟨p1, by rat_linarith⟩

/-- **R2**: every uniformly continuous act is bounded on [0,1]. -/
theorem ucf_bound (F : UCFun) : ∃ C, qle qzero C ∧ ∀ x, inUnit x → qclose (F.f x) qzero C := by
  let U := qadd (F.T qzero 0 (F.ω 0)) (qeps 0)
  let V := qadd ((UCFun.neg F).T qzero 0 ((UCFun.neg F).ω 0)) (qeps 0)
  have u1 := qmx_ge_l U qzero
  have u2 := qmx_ge_r U qzero
  have v1 := qmx_ge_l V qzero
  have v2 := qmx_ge_r V qzero
  refine ⟨qadd (qmx U qzero) (qmx V qzero), by rat_linarith, fun x hx => ?_⟩
  have hk : F.ω 0 ≤ 0 + F.ω 0 := Nat.le_of_eq (zero_add' _).symm
  have a := F.cover 0 (F.ω 0) qzero 0 UCFun.box0 x (in_of_unit hx) hk
  have b := (UCFun.neg F).cover 0 ((UCFun.neg F).ω 0) qzero 0 UCFun.box0 x (in_of_unit hx) hk
  change qle (qneg (F.f x)) V at b
  change qle (F.f x) U at a
  unfold qclose qsub
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- **R3**: on a dyadic box `[a, a + ε_d]` an antiderivative moves by at most `ε_d·(C+1)`. -/
theorem antideriv_box (F : UCFun) {g : QExpr → QExpr} {δ : Nat → Nat} (hg : F.Antideriv g δ) {C : QExpr}
    (hC : ∀ x, inUnit x → qclose (F.f x) qzero C) (n : Nat) :
    ∀ (a : QExpr) (d : Nat), Box a d → ∀ p, In p a d → δ 0 ≤ d + n →
      qclose (g p) (g a) (qmul (qeps d) (qadd C qone)) := by
  induction n with
  | zero =>
    intro a d hb p hp hk
    change δ 0 ≤ d at hk
    have hw := rc_qeps_anti hk
    have hpu := in_unit hb hp
    have hau := in_unit hb (in_lo a d)
    obtain ⟨p1, p2⟩ := hp
    have hs : qle (qsub p a) (qeps (δ 0)) := by unfold qsub; rat_linarith
    obtain ⟨g1, g2⟩ := hg 0 a p hau hpu p1 hs
    obtain ⟨c1, c2⟩ := hC a hau
    unfold qsub at c1 c2
    have hc : qle qzero C := by rat_linarith
    have e0 : qEq (qeps 0) qone := qeps_zero
    have d0 : qle qzero (qsub p a) := by unfold qsub; rat_linarith
    have dε : qle (qsub p a) (qeps d) := by unfold qsub; rat_linarith
    have k0 : qle qzero (qadd C qone) := by rat_linarith
    have m1 := qmul_le_mul_of_nonneg (show qle (qadd (F.f a) (qeps 0)) (qadd C qone) by rat_linarith) d0
    have m2 := qmul_le_mul_of_nonneg (show qle (qneg (qadd C qone)) (qsub (F.f a) (qeps 0)) by
      unfold qsub; rat_linarith) d0
    have m3 := qmul_le_mul_of_nonneg dε k0
    have i1 : qEq (qmul (qneg (qadd C qone)) (qsub p a)) (qneg (qmul (qsub p a) (qadd C qone))) := by rat_ring
    have i2 : qEq (qmul (qadd C qone) (qsub p a)) (qmul (qsub p a) (qadd C qone)) := by rat_ring
    unfold qclose
    unfold qsub at *
    exact ⟨by rat_linarith, by rat_linarith⟩
  | succ n ih =>
    intro a d hb p hp hk
    rw [add_succ_eq] at hk
    have e := qeps_succ_add d
    have en := qeps_nonneg (d + 1)
    obtain ⟨p1, p2⟩ := hp
    have hc : qle qzero C := by
      obtain ⟨c1, c2⟩ := hC a (in_unit hb (in_lo a d))
      unfold qsub at c1 c2; rat_linarith
    have k0 : qle qzero (qadd C qone) := by
      have := qeps_nonneg 0
      have e0 : qEq (qeps 0) qone := qeps_zero
      rat_linarith
    have half : qle (qeps (d + 1)) (qeps d) := by rat_linarith
    have mh := qmul_le_mul_of_nonneg half k0
    have two : qEq (qadd (qmul (qeps (d + 1)) (qadd C qone)) (qmul (qeps (d + 1)) (qadd C qone)))
        (qmul (qadd (qeps (d + 1)) (qeps (d + 1))) (qadd C qone)) := by rat_ring
    have mt := qmul_le_mul_of_nonneg (qle_of_qEq e) k0
    have mt' := qmul_le_mul_of_nonneg (qle_of_qEq (qEq_symm e)) k0
    rcases qle_total p (qadd a (qeps (d + 1))) with hl | hr
    · obtain ⟨b1, b2⟩ := ih a (d + 1) (box_left hb) p ⟨p1, hl⟩ hk
      have hm := qmul_nonneg en k0
      unfold qclose
      exact ⟨by rat_linarith, by rat_linarith⟩
    · have hp' : In p (qadd a (qeps (d + 1))) (d + 1) := ⟨hr, by rat_linarith⟩
      obtain ⟨b1, b2⟩ := ih (qadd a (qeps (d + 1))) (d + 1) (box_right hb) p hp' hk
      obtain ⟨c1, c2⟩ := ih a (d + 1) (box_left hb) (qadd a (qeps (d + 1))) (in_hi a (d + 1)) hk
      unfold qclose
      unfold qsub at *
      exact ⟨by rat_linarith, by rat_linarith⟩

/-- **R3′**: an antiderivative is bounded on [0,1]. -/
theorem antideriv_bounded (F : UCFun) {g : QExpr → QExpr} {δ : Nat → Nat} (hg : F.Antideriv g δ) :
    ∃ D, qle qzero D ∧ ∀ x, inUnit x → qclose (g x) qzero D := by
  obtain ⟨C, hc, hC⟩ := ucf_bound F
  let K := qmul (qeps 0) (qadd C qone)
  have k0 : qle qzero K := qmul_nonneg (qeps_nonneg 0) (by
    have e0 : qEq (qeps 0) qone := qeps_zero
    have := qeps_nonneg 0
    rat_linarith)
  have u1 := qmx_ge_l (g qzero) qzero
  have u2 := qmx_ge_r (g qzero) qzero
  have v1 := qmx_ge_l (qneg (g qzero)) qzero
  have v2 := qmx_ge_r (qneg (g qzero)) qzero
  refine ⟨qadd (qadd (qmx (g qzero) qzero) (qmx (qneg (g qzero)) qzero)) K, by rat_linarith, fun x hx => ?_⟩
  have hk : δ 0 ≤ 0 + δ 0 := Nat.le_of_eq (zero_add' _).symm
  obtain ⟨b1, b2⟩ := antideriv_box F hg hC (δ 0) qzero 0 UCFun.box0 x (in_of_unit hx) hk
  change qle (qsub (g x) (g qzero)) K at b1
  change qle (qneg K) (qsub (g x) (g qzero)) at b2
  unfold qclose
  unfold qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- **R4. Product rule**: `g' = f`, `h' = f₂` ⇒ `(g·h)' = f·h + g·f₂`, with the explicit modulus
`δ k = δ₁ j + (δ₂ j + j)`, `j = k + 2 + B`, where `2^B` bounds `|g| + |h| + (|f|+1)(|f₂|+1)` on [0,1]. -/
theorem product_rule (F G : UCFun) {g h : QExpr → QExpr} {δ₁ δ₂ : Nat → Nat}
    (hg : F.Antideriv g δ₁) (hh : G.Antideriv h δ₂) :
    ∃ B : Nat, HasDeriv (fun x => qadd (qmul (F.f x) (h x)) (qmul (g x) (G.f x))) (fun x => qmul (g x) (h x))
      (fun k => δ₁ (k + 2 + B) + (δ₂ (k + 2 + B) + (k + 2 + B))) := by
  obtain ⟨Cf, cf0, hCf⟩ := ucf_bound F
  obtain ⟨CG, cg0, hCG⟩ := ucf_bound G
  obtain ⟨Dg, dg0, hDg⟩ := antideriv_bounded F hg
  obtain ⟨Dh, dh0, hDh⟩ := antideriv_bounded G hh
  obtain ⟨B, hB, _⟩ := qexpr_bound (qadd (qadd Dh Dg) (qmul (qadd Cf qone) (qadd CG qone)))
  refine ⟨B, fun k x y hx hy hxy hΔ => ?_⟩
  change qle (qsub y x) (qeps (δ₁ (k + 2 + B) + (δ₂ (k + 2 + B) + (k + 2 + B)))) at hΔ
  change qle (qmul (qsub (qadd (qmul (F.f x) (h x)) (qmul (g x) (G.f x))) (qeps k)) (qsub y x))
      (qsub (qmul (g y) (h y)) (qmul (g x) (h x))) ∧
    qle (qsub (qmul (g y) (h y)) (qmul (g x) (h x)))
      (qmul (qadd (qadd (qmul (F.f x) (h x)) (qmul (g x) (G.f x))) (qeps k)) (qsub y x))
  have e1 := qle_trans hΔ (rc_qeps_anti (Nat.le_add_right (δ₁ (k + 2 + B)) (δ₂ (k + 2 + B) + (k + 2 + B))))
  have e2 := qle_trans hΔ (rc_qeps_anti (Nat.le_trans (Nat.le_add_right (δ₂ (k + 2 + B)) (k + 2 + B))
    (Nat.le_add_left _ (δ₁ (k + 2 + B)))))
  have e3 := qle_trans hΔ (rc_qeps_anti (Nat.le_trans (Nat.le_add_left (k + 2 + B) (δ₂ (k + 2 + B)))
    (Nat.le_add_left _ (δ₁ (k + 2 + B)))))
  obtain ⟨a1, a2⟩ := hg (k + 2 + B) x y hx hy hxy e1
  obtain ⟨b1, b2⟩ := hh (k + 2 + B) x y hx hy hxy e2
  have d0 : qle qzero (qsub y x) := by unfold qsub; rat_linarith
  have ej1 : qle (qeps (k + 2 + B)) qone := by
    have := rc_qeps_anti (Nat.zero_le (k + 2 + B)); have e0 : qEq (qeps 0) qone := qeps_zero; rat_linarith
  have en := qeps_nonneg (k + 2 + B)
  have ed0 := qmul_nonneg en d0
  -- the two increments, centred
  have ia1 : qEq (qmul (qsub (F.f x) (qeps (k + 2 + B))) (qsub y x))
      (qsub (qmul (F.f x) (qsub y x)) (qmul (qeps (k + 2 + B)) (qsub y x))) := by unfold qsub; rat_ring
  have ia2 : qEq (qmul (qadd (F.f x) (qeps (k + 2 + B))) (qsub y x))
      (qadd (qmul (F.f x) (qsub y x)) (qmul (qeps (k + 2 + B)) (qsub y x))) := by unfold qsub; rat_ring
  have ib1 : qEq (qmul (qsub (G.f x) (qeps (k + 2 + B))) (qsub y x))
      (qsub (qmul (G.f x) (qsub y x)) (qmul (qeps (k + 2 + B)) (qsub y x))) := by unfold qsub; rat_ring
  have ib2 : qEq (qmul (qadd (G.f x) (qeps (k + 2 + B))) (qsub y x))
      (qadd (qmul (G.f x) (qsub y x)) (qmul (qeps (k + 2 + B)) (qsub y x))) := by unfold qsub; rat_ring
  have ta : qclose (qsub (qsub (g y) (g x)) (qmul (F.f x) (qsub y x))) qzero (qmul (qeps (k + 2 + B)) (qsub y x)) := by
    unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
  have tb : qclose (qsub (qsub (h y) (h x)) (qmul (G.f x) (qsub y x))) qzero (qmul (qeps (k + 2 + B)) (qsub y x)) := by
    unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
  -- the increments themselves are O(Δ)
  obtain ⟨f1, f2⟩ := hCf x hx
  obtain ⟨g1, g2⟩ := hCG x hx
  have ua1 := qmul_le_mul_of_nonneg (show qle (qadd (F.f x) (qeps (k + 2 + B))) (qadd Cf qone) by
    unfold qsub at f1; rat_linarith) d0
  have ua2 := qmul_le_mul_of_nonneg (show qle (qneg (qadd Cf qone)) (qsub (F.f x) (qeps (k + 2 + B))) by
    unfold qsub at *; rat_linarith) d0
  have ub1 := qmul_le_mul_of_nonneg (show qle (qadd (G.f x) (qeps (k + 2 + B))) (qadd CG qone) by
    unfold qsub at g1; rat_linarith) d0
  have ub2 := qmul_le_mul_of_nonneg (show qle (qneg (qadd CG qone)) (qsub (G.f x) (qeps (k + 2 + B))) by
    unfold qsub at *; rat_linarith) d0
  have na : qEq (qmul (qneg (qadd Cf qone)) (qsub y x)) (qneg (qmul (qadd Cf qone) (qsub y x))) := by rat_ring
  have nb : qEq (qmul (qneg (qadd CG qone)) (qsub y x)) (qneg (qmul (qadd CG qone) (qsub y x))) := by rat_ring
  have sa : qclose (qsub (g y) (g x)) qzero (qmul (qadd Cf qone) (qsub y x)) := by
    unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
  have sb : qclose (qsub (h y) (h x)) qzero (qmul (qadd CG qone) (qsub y x)) := by
    unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
  -- the three error terms
  obtain ⟨t11, t12⟩ := qmul_close ta (hDh x hx)
  obtain ⟨t21, t22⟩ := qmul_close tb (hDg x hx)
  obtain ⟨t31, t32⟩ := qmul_close sa sb
  -- their bounds sum to at most ε_k·Δ
  have kk0 : qle qzero (qmul (qadd Cf qone) (qadd CG qone)) := by
    have := qeps_nonneg 0; have e0 : qEq (qeps 0) qone := qeps_zero
    exact qmul_nonneg (by rat_linarith) (by rat_linarith)
  have r2 := qmul_le_mul_of_nonneg e3 d0
  have r3 := qmul_le_mul_of_nonneg r2 kk0
  have r1 : qEq (qmul (qmul (qadd Cf qone) (qsub y x)) (qmul (qadd CG qone) (qsub y x)))
      (qmul (qmul (qsub y x) (qsub y x)) (qmul (qadd Cf qone) (qadd CG qone))) := by rat_ring
  have hM : qle (qadd (qadd Dh Dg) (qmul (qadd Cf qone) (qadd CG qone))) (qofInt (pow2 B)) := by
    unfold qsub at hB; rat_linarith
  have r5 := qmul_le_mul_of_nonneg hM ed0
  have r4 : qEq (qmul (qadd (qadd Dh Dg) (qmul (qadd Cf qone) (qadd CG qone))) (qmul (qeps (k + 2 + B)) (qsub y x)))
      (qadd (qadd (qmul (qmul (qeps (k + 2 + B)) (qsub y x)) Dh) (qmul (qmul (qeps (k + 2 + B)) (qsub y x)) Dg))
        (qmul (qmul (qeps (k + 2 + B)) (qsub y x)) (qmul (qadd Cf qone) (qadd CG qone)))) := by rat_ring
  have r6 : qEq (qmul (qofInt (pow2 B)) (qmul (qeps (k + 2 + B)) (qsub y x)))
      (qmul (qmul (qofInt (pow2 B)) (qeps (k + 2 + B))) (qsub y x)) := by rat_ring
  have r7 := qmul_le_mul_of_nonneg (qle_of_qEq (qpow2_mul_eps B (k + 2))) d0
  have r8 := qmul_le_mul_of_nonneg (qeps_le_add k 2) d0
  -- the exact decomposition of the increment of g·h
  have main : qEq (qsub (qmul (g y) (h y)) (qmul (g x) (h x)))
      (qadd (qadd (qadd (qmul (qadd (qmul (F.f x) (h x)) (qmul (g x) (G.f x))) (qsub y x))
        (qmul (qsub (qsub (g y) (g x)) (qmul (F.f x) (qsub y x))) (h x)))
        (qmul (qsub (qsub (h y) (h x)) (qmul (G.f x) (qsub y x))) (g x)))
        (qmul (qsub (g y) (g x)) (qsub (h y) (h x)))) := by unfold qsub; rat_ring
  have gl : qEq (qmul (qsub (qadd (qmul (F.f x) (h x)) (qmul (g x) (G.f x))) (qeps k)) (qsub y x))
      (qsub (qmul (qadd (qmul (F.f x) (h x)) (qmul (g x) (G.f x))) (qsub y x)) (qmul (qeps k) (qsub y x))) := by
    unfold qsub; rat_ring
  have gu : qEq (qmul (qadd (qadd (qmul (F.f x) (h x)) (qmul (g x) (G.f x))) (qeps k)) (qsub y x))
      (qadd (qmul (qadd (qmul (F.f x) (h x)) (qmul (g x) (G.f x))) (qsub y x)) (qmul (qeps k) (qsub y x))) := by
    rat_ring
  unfold qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

end VR.Numbers

#print axioms VR.Numbers.qmul_close
#print axioms VR.Numbers.ucf_bound
#print axioms VR.Numbers.antideriv_box
#print axioms VR.Numbers.antideriv_bounded
#print axioms VR.Numbers.product_rule
