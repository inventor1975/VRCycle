-- VRCycle/Numbers/RealsFTC.lean
-- The fundamental theorem of calculus (the curator, 2026-12-16 20:57: «Да»).
--
-- Same acts (`UCFun`), the clipped global grid of `RealsIntegralUpTo`; `S_n(x)` is the `n`-th clipped sum of `∫₀^x f`.
-- The difference `S_n(y) − S_n(x)` weighs each cell by the part of `[x,y]` it holds (`wcl` is monotone in its bound),
-- so only the cells meeting `[x − ε_n, y]` count — no partition-independence lemma is needed.
--   * D1 `0 ≤ x ≤ y ≤ 1`, `lo ≤ f(p) ≤ hi` for `p ∈ [0,1] ∩ [x − ε_n, y]` ⇒
--        `lo·(y − x) ≤ S_n(y) − S_n(x) ≤ hi·(y − x)`                                                    (`diff_band`)
--   * D2 `y − x ≤ ε_{ω k}`, `n ≥ ω k` ⇒ `(f x − ε_k)(y − x) ≤ S_n(y) − S_n(x) ≤ (f x + ε_k)(y − x)`      (`ftc_seq`)
--   * D3 the same for the reals `∫₀^y f − ∫₀^x f` (`rle`), endpoints `x ≤ y` rational                                                (`ftc`)
--   * L1/L2 the same with the base point `y` (`y − x ≤ ε_{ω k + 1}`, `n ≥ ω k + 1`)                  (`ftc_seq_left`, `ftc_left`)
--   So `(∫₀^y − ∫₀^x)/(y − x) → f(t)` as `[x,y]` shrinks to `t` from either side, with the explicit rate `ω`:
--   the derivative of `∫₀^t f` is `f(t)` (in this quantitative sense, `t` approached by rationals). L1/L2: ZTL addendum 14 (commit e11bd4c), frozen before them.
-- D2/D3 are proved under `ε_{ω k}` / `n ≥ ω k`, slightly weaker hypotheses than the frozen `ε_{ω k + 1}` / `ω k + 1`.
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 13, commit 9fb2fba):
-- Newton–Leibniz for a given antiderivative — OPEN here (proved afterwards in `RealsNewtonLeibniz`).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsIntegralUpTo

namespace VR.Numbers

open VR

set_option genInjectivity false

/-- The clipped weight grows with its bound. -/
theorem wcl_mono (a e : QExpr) {x y : QExpr} (he : qle qzero e) (hxy : qle x y) : qle (wcl a e x) (wcl a e y) := by
  rcases wcl_cases a e x with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  rcases wcl_cases a e y with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;>
  · (try unfold qsub at *); rat_linarith

/-- A cell `[a, a + e]` that misses `[x, y]` (left of `x` or right of `y`) carries the same weight at both bounds. -/
theorem wcl_same (a e : QExpr) {x y : QExpr} (he : qle qzero e) (hxy : qle x y)
    (h : qle y a ∨ qle (qadd a e) x) : ∃ c, qEq (wcl a e x) c ∧ qEq (wcl a e y) c := by
  rcases h with h | h
  · exact ⟨qzero, wcl_left he (qle_trans hxy h), wcl_left he h⟩
  · exact ⟨e, wcl_full he h, wcl_full he (qle_trans h hxy)⟩

namespace UCFun

/-- One leaf: `lo·(W y − W x) ≤ f a·(W y − W x) ≤ hi·(W y − W x)` once `lo ≤ f ≤ hi` near `[x,y]`. -/
theorem leafD (F : UCFun) {x y : QExpr} (hxy : qle x y) (a : QExpr) (d : Nat) (lo hi : QExpr) (hb : Box a d)
    (h : ∀ p, inUnit p → qle (qsub x (qeps d)) p → qle p y → qle lo (F.f p) ∧ qle (F.f p) hi) :
    qle (qsub (qmul lo (W y a d)) (qmul lo (W x a d))) (qsub (F.I y a d 0) (F.I x a d 0)) ∧
    qle (qsub (F.I y a d 0) (F.I x a d 0)) (qsub (qmul hi (W y a d)) (qmul hi (W x a d))) := by
  have he := qeps_nonneg d
  change qle (qsub (qmul lo (W y a d)) (qmul lo (W x a d))) (qsub (qmul (F.f a) (W y a d)) (qmul (F.f a) (W x a d))) ∧
    qle (qsub (qmul (F.f a) (W y a d)) (qmul (F.f a) (W x a d))) (qsub (qmul hi (W y a d)) (qmul hi (W x a d)))
  unfold W
  rcases qle_total y a with hy | hy
  · obtain ⟨c, ex, ey⟩ := wcl_same a (qeps d) he hxy (Or.inl hy)
    have l1 := qmul_respects (qEq_refl lo) ex; have l2 := qmul_respects (qEq_refl lo) ey
    have m1 := qmul_respects (qEq_refl (F.f a)) ex; have m2 := qmul_respects (qEq_refl (F.f a)) ey
    have h1 := qmul_respects (qEq_refl hi) ex; have h2 := qmul_respects (qEq_refl hi) ey
    unfold qsub; exact ⟨by rat_linarith, by rat_linarith⟩
  rcases qle_total (qadd a (qeps d)) x with hx | hx
  · obtain ⟨c, ex, ey⟩ := wcl_same a (qeps d) he hxy (Or.inr hx)
    have l1 := qmul_respects (qEq_refl lo) ex; have l2 := qmul_respects (qEq_refl lo) ey
    have m1 := qmul_respects (qEq_refl (F.f a)) ex; have m2 := qmul_respects (qEq_refl (F.f a)) ey
    have h1 := qmul_respects (qEq_refl hi) ex; have h2 := qmul_respects (qEq_refl hi) ey
    unfold qsub; exact ⟨by rat_linarith, by rat_linarith⟩
  have ha : inUnit a := in_unit hb (in_lo a d)
  have hxa : qle (qsub x (qeps d)) a := by unfold qsub; rat_linarith
  obtain ⟨f1, f2⟩ := h a ha hxa hy
  have dn : qle qzero (qsub (wcl a (qeps d) y) (wcl a (qeps d) x)) := by
    have := wcl_mono a (qeps d) he hxy; unfold qsub; rat_linarith
  have k1 := qmul_le_mul_of_nonneg f1 dn
  have k2 := qmul_le_mul_of_nonneg f2 dn
  have r1 : qEq (qmul lo (qsub (wcl a (qeps d) y) (wcl a (qeps d) x)))
      (qsub (qmul lo (wcl a (qeps d) y)) (qmul lo (wcl a (qeps d) x))) := by unfold qsub; rat_ring
  have r2 : qEq (qmul (F.f a) (qsub (wcl a (qeps d) y) (wcl a (qeps d) x)))
      (qsub (qmul (F.f a) (wcl a (qeps d) y)) (qmul (F.f a) (wcl a (qeps d) x))) := by unfold qsub; rat_ring
  have r3 : qEq (qmul hi (qsub (wcl a (qeps d) y) (wcl a (qeps d) x)))
      (qsub (qmul hi (wcl a (qeps d) y)) (qmul hi (wcl a (qeps d) x))) := by unfold qsub; rat_ring
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- The difference band on a box: only the leaves meeting `[x − ε_t, y]` (`t` = the leaf depth) are asked. -/
theorem bandD (F : UCFun) {x y : QExpr} (hxy : qle x y) (m : Nat) : ∀ (a : QExpr) (d t : Nat) (lo hi : QExpr),
    d + m = t → Box a d →
    (∀ p, inUnit p → qle (qsub x (qeps t)) p → qle p y → qle lo (F.f p) ∧ qle (F.f p) hi) →
    qle (qsub (qmul lo (W y a d)) (qmul lo (W x a d))) (qsub (F.I y a d m) (F.I x a d m)) ∧
    qle (qsub (F.I y a d m) (F.I x a d m)) (qsub (qmul hi (W y a d)) (qmul hi (W x a d))) := by
  induction m with
  | zero =>
    intro a d t lo hi ht hb h
    have ht' : d = t := ht
    subst ht'
    exact F.leafD hxy a d lo hi hb h
  | succ m ih =>
    intro a d t lo hi ht hb h
    have ht' : (d + 1) + m = t := by rw [← add_succ_eq]; exact ht
    obtain ⟨l1, l2⟩ := ih a (d + 1) t lo hi ht' (box_left hb) h
    obtain ⟨r1, r2⟩ := ih (qadd a (qeps (d + 1))) (d + 1) t lo hi ht' (box_right hb) h
    have e1 := cW_split lo y a d
    have e2 := cW_split lo x a d
    have e3 := cW_split hi y a d
    have e4 := cW_split hi x a d
    change qle (qsub (qmul lo (W y a d)) (qmul lo (W x a d)))
        (qsub (qadd (F.I y a (d + 1) m) (F.I y (qadd a (qeps (d + 1))) (d + 1) m))
          (qadd (F.I x a (d + 1) m) (F.I x (qadd a (qeps (d + 1))) (d + 1) m))) ∧
      qle (qsub (qadd (F.I y a (d + 1) m) (F.I y (qadd a (qeps (d + 1))) (d + 1) m))
          (qadd (F.I x a (d + 1) m) (F.I x (qadd a (qeps (d + 1))) (d + 1) m)))
        (qsub (qmul hi (W y a d)) (qmul hi (W x a d)))
    try unfold qsub at *
    exact ⟨by rat_linarith, by rat_linarith⟩

/-- **D1, the difference band**: `lo ≤ f ≤ hi` on `[0,1] ∩ [x − ε_n, y]` ⇒ `lo·(y−x) ≤ S_n(y) − S_n(x) ≤ hi·(y−x)`. -/
theorem diff_band (F : UCFun) {x y : QExpr} (hx : inUnit x) (hy : inUnit y) (hxy : qle x y) (lo hi : QExpr) (n : Nat)
    (h : ∀ p, inUnit p → qle (qsub x (qeps n)) p → qle p y → qle lo (F.f p) ∧ qle (F.f p) hi) :
    qle (qmul lo (qsub y x)) (qsub ((F.upTo y).seq n) ((F.upTo x).seq n)) ∧
    qle (qsub ((F.upTo y).seq n) ((F.upTo x).seq n)) (qmul hi (qsub y x)) := by
  obtain ⟨b1, b2⟩ := F.bandD hxy n qzero 0 n lo hi (Nat.zero_add n) box0 h
  have l1 := qmul_respects (qEq_refl lo) (W_top hy); have l2 := qmul_respects (qEq_refl lo) (W_top hx)
  have h1 := qmul_respects (qEq_refl hi) (W_top hy); have h2 := qmul_respects (qEq_refl hi) (W_top hx)
  have r1 : qEq (qmul lo (qsub y x)) (qsub (qmul lo y) (qmul lo x)) := by unfold qsub; rat_ring
  have r2 : qEq (qmul hi (qsub y x)) (qsub (qmul hi y) (qmul hi x)) := by unfold qsub; rat_ring
  change qle (qmul lo (qsub y x)) (qsub (F.I y qzero 0 n) (F.I x qzero 0 n)) ∧
    qle (qsub (F.I y qzero 0 n) (F.I x qzero 0 n)) (qmul hi (qsub y x))
  try unfold qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- Near `x` (within `[x − ε_{ω k}, x + ε_{ω k}]`) the act stays within `ε_k` of `f x`. -/
theorem near_x (F : UCFun) {x y : QExpr} (hx : inUnit x) (k n : Nat) (hyx : qle (qsub y x) (qeps (F.ω k)))
    (hn : F.ω k ≤ n) :
    ∀ p, inUnit p → qle (qsub x (qeps n)) p → qle p y →
      qle (qsub (F.f x) (qeps k)) (F.f p) ∧ qle (F.f p) (qadd (F.f x) (qeps k)) := by
  intro p hp p1 p2
  have ea := rc_qeps_anti hn
  have c : qclose p x (qeps (F.ω k)) := by unfold qclose qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
  obtain ⟨c1, c2⟩ := F.hω k p x hp hx c
  try unfold qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- **D2, the fundamental theorem, every sum**: `y − x ≤ ε_{ω k}`, `n ≥ ω k` ⇒
`(f x − ε_k)(y − x) ≤ S_n(y) − S_n(x) ≤ (f x + ε_k)(y − x)`. -/
theorem ftc_seq (F : UCFun) {x y : QExpr} (hx : inUnit x) (hy : inUnit y) (hxy : qle x y) (k n : Nat)
    (hyx : qle (qsub y x) (qeps (F.ω k))) (hn : F.ω k ≤ n) :
    qle (qmul (qsub (F.f x) (qeps k)) (qsub y x)) (qsub ((F.upTo y).seq n) ((F.upTo x).seq n)) ∧
    qle (qsub ((F.upTo y).seq n) ((F.upTo x).seq n)) (qmul (qadd (F.f x) (qeps k)) (qsub y x)) :=
  F.diff_band hx hy hxy _ _ n (F.near_x hx k n hyx hn)

/-- **D3, the fundamental theorem (difference-quotient form)** for the reals `∫₀^y f − ∫₀^x f`, rational `x ≤ y` in
[0,1], under D2's hypotheses
`(f x − ε_k)(y − x) ≤ ∫₀^y f − ∫₀^x f ≤ (f x + ε_k)(y − x)`. -/
theorem ftc (F : UCFun) {x y : QExpr} (hx : inUnit x) (hy : inUnit y) (hxy : qle x y) (k : Nat)
    (hyx : qle (qsub y x) (qeps (F.ω k))) :
    rle (rofQ (qmul (qsub (F.f x) (qeps k)) (qsub y x))) (radd (F.upTo y) (rneg (F.upTo x))) ∧
    rle (radd (F.upTo y) (rneg (F.upTo x))) (rofQ (qmul (qadd (F.f x) (qeps k)) (qsub y x))) := by
  refine ⟨fun j => ⟨F.ω k, fun n hn => ?_⟩, fun j => ⟨F.ω k, fun n hn => ?_⟩⟩
  · obtain ⟨s1, _⟩ := F.ftc_seq hx hy hxy k n hyx hn
    have ej := qeps_nonneg j
    change qle (qsub (qmul (qsub (F.f x) (qeps k)) (qsub y x))
      (qadd ((F.upTo y).seq n) (qneg ((F.upTo x).seq n)))) (qeps j)
    try unfold qsub at *
    rat_linarith
  · obtain ⟨_, s2⟩ := F.ftc_seq hx hy hxy k n hyx hn
    have ej := qeps_nonneg j
    change qle (qsub (qadd ((F.upTo y).seq n) (qneg ((F.upTo x).seq n)))
      (qmul (qadd (F.f x) (qeps k)) (qsub y x))) (qeps j)
    try unfold qsub at *
    rat_linarith

/-- Near `y` from the left: `p ∈ [x − ε_n, y]` with `y − x ≤ ε_{ω k + 1}`, `n ≥ ω k + 1` keeps `f p` within `ε_k` of `f y`. -/
theorem near_y (F : UCFun) {x y : QExpr} (hy : inUnit y) (k n : Nat) (hyx : qle (qsub y x) (qeps (F.ω k + 1)))
    (hn : F.ω k + 1 ≤ n) :
    ∀ p, inUnit p → qle (qsub x (qeps n)) p → qle p y →
      qle (qsub (F.f y) (qeps k)) (F.f p) ∧ qle (F.f p) (qadd (F.f y) (qeps k)) := by
  intro p hp p1 p2
  have ea := rc_qeps_anti hn
  have e2 := qeps_succ_add (F.ω k)
  have e0 := qeps_nonneg (F.ω k)
  have c : qclose p y (qeps (F.ω k)) := by unfold qclose qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
  obtain ⟨c1, c2⟩ := F.hω k p y hp hy c
  unfold qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- **L1, the fundamental theorem from the left, every sum**: `y − x ≤ ε_{ω k + 1}`, `n ≥ ω k + 1` ⇒
`(f y − ε_k)(y − x) ≤ S_n(y) − S_n(x) ≤ (f y + ε_k)(y − x)`. -/
theorem ftc_seq_left (F : UCFun) {x y : QExpr} (hx : inUnit x) (hy : inUnit y) (hxy : qle x y) (k n : Nat)
    (hyx : qle (qsub y x) (qeps (F.ω k + 1))) (hn : F.ω k + 1 ≤ n) :
    qle (qmul (qsub (F.f y) (qeps k)) (qsub y x)) (qsub ((F.upTo y).seq n) ((F.upTo x).seq n)) ∧
    qle (qsub ((F.upTo y).seq n) ((F.upTo x).seq n)) (qmul (qadd (F.f y) (qeps k)) (qsub y x)) :=
  F.diff_band hx hy hxy _ _ n (F.near_y hy k n hyx hn)

/-- **L2, the same from the left** (base point `y`), rational `x ≤ y` in [0,1], under L1's hypotheses
`(f y − ε_k)(y − x) ≤ ∫₀^y f − ∫₀^x f ≤ (f y + ε_k)(y − x)`. -/
theorem ftc_left (F : UCFun) {x y : QExpr} (hx : inUnit x) (hy : inUnit y) (hxy : qle x y) (k : Nat)
    (hyx : qle (qsub y x) (qeps (F.ω k + 1))) :
    rle (rofQ (qmul (qsub (F.f y) (qeps k)) (qsub y x))) (radd (F.upTo y) (rneg (F.upTo x))) ∧
    rle (radd (F.upTo y) (rneg (F.upTo x))) (rofQ (qmul (qadd (F.f y) (qeps k)) (qsub y x))) := by
  refine ⟨fun j => ⟨F.ω k + 1, fun n hn => ?_⟩, fun j => ⟨F.ω k + 1, fun n hn => ?_⟩⟩
  · obtain ⟨s1, _⟩ := F.ftc_seq_left hx hy hxy k n hyx hn
    have ej := qeps_nonneg j
    change qle (qsub (qmul (qsub (F.f y) (qeps k)) (qsub y x))
      (qadd ((F.upTo y).seq n) (qneg ((F.upTo x).seq n)))) (qeps j)
    try unfold qsub at *
    rat_linarith
  · obtain ⟨_, s2⟩ := F.ftc_seq_left hx hy hxy k n hyx hn
    have ej := qeps_nonneg j
    change qle (qsub (qadd ((F.upTo y).seq n) (qneg ((F.upTo x).seq n)))
      (qmul (qadd (F.f y) (qeps k)) (qsub y x))) (qeps j)
    try unfold qsub at *
    rat_linarith

end UCFun

end VR.Numbers

#print axioms VR.Numbers.wcl_mono
#print axioms VR.Numbers.UCFun.bandD
#print axioms VR.Numbers.UCFun.diff_band
#print axioms VR.Numbers.UCFun.ftc_seq
#print axioms VR.Numbers.UCFun.ftc
#print axioms VR.Numbers.UCFun.ftc_seq_left
#print axioms VR.Numbers.UCFun.ftc_left
