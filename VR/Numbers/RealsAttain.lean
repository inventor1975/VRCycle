-- VRCycle/Numbers/RealsAttain.lean
-- Attaining the maximum costs LLPO (the curator, 2026-12-18 13:00: «берем все, что идет нашим курсом»).
--
-- `RealsMax` proves the supremum `S` of every uniformly continuous act on [0,1] and leaves "a point `c` with
-- `f(c) = S`" OPEN.  The classical lower bound (`f(x) = a·x`, `a` a real of unknown sign) does not transfer: VR's acts
-- take RATIONAL values at rationals.  Here the bound is proved for VR's own class.  For two Boolean rows `α`, `β`:
--   * the act `hump α β`: tents of slope 1 on the bands `[1/4 + ε_{j+3}, 1/4 + ε_{j+2}]` for `α j = true`, and their
--     mirror image `x ↦ 1 − x` for `β j = true`; at a rational `x` only the bands `j < fuel x` (`den ≤ 2^fuel`)
--     can touch `x`, so the value is a finite maximum of rationals                    (`hump`, a `UCFun`, `ω k = k`)
--   * the peak: `α t = true` → the value is at least `ε_{t+4}` at `1/4 + 3·ε_{t+4}` (and the mirror) (`peak_l`, `peak_r`)
--   * near 1/2 (at least `1/2 − 1/64`) a cluster is at most 1/64, and 0 when its band 0 is empty  (`clu_near_half`)
-- and so
--   * if every act has a real `c ∈ [0,1]` above all its rational values, then LLPO (two rows)    (`llpo_of_dominate`)
--   * in particular if every act attains its supremum, `f(c) = S`                                (`llpo_of_attain`)
--   * the two-row and the one-row LLPO are the same principle (`llpo_of_llpo1`, `llpo1_of_llpo`), so the bound holds
--     in the one-row form too                                                                    (`llpo1_of_attain`).
-- NOT claimed: the converse (LLPO → attainment); that VR refutes attainment (it cannot: VR is consistent with classical
-- logic, where attainment holds); WKL or anything stronger.
--
-- MEASURED (predictions frozen before the code: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 38, commit 23edb0d;
-- §7: addendum 39, commit f053616).
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsMax

namespace VR.Numbers

open VR

set_option genInjectivity false

-- `qmx` decides `qle` on its arguments; a definitional check that unfolds it on symbolic pre-rationals runs the
-- integer decision and times out (measured 2026-12-18).  Here it is used only through `qmx_cases`, `qmx_le`, `qmx_ge_*`.
attribute [local irreducible] qmx

-- ============================================================
-- §1. One-Lipschitz acts
-- ============================================================

/-- `g` moves no two rationals further apart than they were. -/
def Lip1 (g : QExpr → QExpr) : Prop := ∀ x y e, qclose x y e → qclose (g x) (g y) e

theorem lip1_const (c : QExpr) : Lip1 (fun _ => c) := fun _ _ e h => by
  obtain ⟨h1, h2⟩ := h
  unfold qclose qsub at *
  have z : qEq (qadd c (qneg c)) qzero := qadd_neg c
  exact ⟨by rat_linarith, by rat_linarith⟩

theorem lip1_sub_r (c : QExpr) : Lip1 (fun x => qsub x c) := fun x y e h => by
  show qclose (qsub x c) (qsub y c) e
  obtain ⟨h1, h2⟩ := h
  unfold qclose qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

theorem lip1_sub_l (c : QExpr) : Lip1 (fun x => qsub c x) := fun x y e h => by
  show qclose (qsub c x) (qsub c y) e
  obtain ⟨h1, h2⟩ := h
  unfold qclose qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

theorem lip1_neg : Lip1 qneg := fun x y e h => by
  obtain ⟨h1, h2⟩ := h
  unfold qclose qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

theorem nle_flip {x y : QExpr} (h : ¬ qle x y) : qle y x := (qle_total x y).elim (fun h' => (h h').elim) id

theorem close_qmx {a a' b b' e : QExpr} (ha : qclose a a' e) (hb : qclose b b' e) :
    qclose (qmx a b) (qmx a' b') e := by
  obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
  unfold qclose qsub at *
  rcases qmx_cases a b with ⟨h, e1⟩ | ⟨h, e1⟩ <;> rcases qmx_cases a' b' with ⟨h', e2⟩ | ⟨h', e2⟩ <;>
    rewrite [e1, e2]
  · exact ⟨by rat_linarith, by rat_linarith⟩
  · have h'' := nle_flip h'; exact ⟨by rat_linarith, by rat_linarith⟩
  · have h'' := nle_flip h; exact ⟨by rat_linarith, by rat_linarith⟩
  · exact ⟨by rat_linarith, by rat_linarith⟩

theorem lip1_qmx {g h : QExpr → QExpr} (hg : Lip1 g) (hh : Lip1 h) : Lip1 (fun x => qmx (g x) (h x)) :=
  fun x y e c => close_qmx (hg x y e c) (hh x y e c)

theorem lip1_comp {g h : QExpr → QExpr} (hg : Lip1 g) (hh : Lip1 h) : Lip1 (fun x => g (h x)) :=
  fun x y e c => hg _ _ e (hh x y e c)

/-- The smaller of two rationals. -/
def qmn (x y : QExpr) : QExpr := qneg (qmx (qneg x) (qneg y))

theorem qmn_le_l (x y : QExpr) : qle (qmn x y) x := by
  have := qmx_ge_l (qneg x) (qneg y); unfold qmn; rat_linarith

theorem qmn_le_r (x y : QExpr) : qle (qmn x y) y := by
  have := qmx_ge_r (qneg x) (qneg y); unfold qmn; rat_linarith

theorem qmn_ge {x y z : QExpr} (hx : qle z x) (hy : qle z y) : qle z (qmn x y) := by
  have h : qle (qmx (qneg x) (qneg y)) (qneg z) := qmx_le (by rat_linarith) (by rat_linarith)
  unfold qmn; rat_linarith

theorem lip1_qmn {g h : QExpr → QExpr} (hg : Lip1 g) (hh : Lip1 h) : Lip1 (fun x => qmn (g x) (h x)) :=
  lip1_comp lip1_neg (lip1_qmx (lip1_comp lip1_neg hg) (lip1_comp lip1_neg hh))

-- ============================================================
-- §2. The tents and their finite maximum
-- ============================================================

/-- The band `j`: from `1/4 + ε_{j+3}` … -/
def lo (j : Nat) : QExpr := qadd (qeps 2) (qeps (j + 3))
/-- … to `1/4 + ε_{j+2}`. -/
def hi (j : Nat) : QExpr := qadd (qeps 2) (qeps (j + 2))

/-- The tent of slope 1 on the band `j`.  Irreducible: a definitional check through it can run into the
decision inside `qmx` on symbolic integers and time out (measured 2026-12-18: `exact h` with `h` of the goal's own
type timed out at 200000 heartbeats); the proofs below unfold it by its equation. -/
@[irreducible] def tent (j : Nat) (x : QExpr) : QExpr := qmx qzero (qmn (qsub x (lo j)) (qsub (hi j) x))

/-- The tent `j` if the row says so, else nothing. -/
def term (b : Nat → Bool) (j : Nat) (x : QExpr) : QExpr :=
  match b j with
  | true => tent j x
  | false => qzero

/-- The maximum of the first `N` terms. -/
def cmax (b : Nat → Bool) : Nat → QExpr → QExpr
  | 0, _ => qzero
  | N + 1, x => qmx (cmax b N x) (term b N x)

theorem term_t {b : Nat → Bool} {j : Nat} (h : b j = true) (x : QExpr) : term b j x = tent j x := by
  unfold term; rewrite [h]; rfl

theorem term_f {b : Nat → Bool} {j : Nat} (h : b j = false) (x : QExpr) : term b j x = qzero := by
  unfold term; rewrite [h]; rfl

theorem tent_eq (j : Nat) (x : QExpr) : tent j x = qmx qzero (qmn (qsub x (lo j)) (qsub (hi j) x)) := by
  unfold tent; rfl

theorem lip1_tent (j : Nat) : Lip1 (tent j) := by
  unfold tent
  exact lip1_qmx (lip1_const qzero) (lip1_qmn (lip1_sub_r (lo j)) (lip1_sub_l (hi j)))

theorem lip1_term (b : Nat → Bool) (j : Nat) : Lip1 (term b j) := fun x y e c => by
  cases h : b j
  · rewrite [term_f h x, term_f h y]; exact lip1_const qzero x y e c
  · rewrite [term_t h x, term_t h y]; exact lip1_tent j x y e c

theorem lip1_cmax (b : Nat → Bool) : ∀ N, Lip1 (cmax b N)
  | 0 => lip1_const qzero
  | N + 1 => lip1_qmx (lip1_cmax b N) (lip1_term b N)

theorem tent_nonneg (j : Nat) (x : QExpr) : qle qzero (tent j x) := by unfold tent; exact qmx_ge_l _ _

theorem term_nonneg (b : Nat → Bool) (j : Nat) (x : QExpr) : qle qzero (term b j x) := by
  cases h : b j
  · rewrite [term_f h]; exact qle_refl _
  · rewrite [term_t h]; exact tent_nonneg j x

theorem cmax_nonneg (b : Nat → Bool) (x : QExpr) : ∀ N, qle qzero (cmax b N x)
  | 0 => qle_refl _
  | N + 1 => qle_trans (cmax_nonneg b x N) (qmx_ge_l _ _)

-- ============================================================
-- §3. The fuel: past it, no band reaches the point
-- ============================================================

/-- A power of two above the denominator, read off its representation. -/
def fuel (q : QExpr) : Nat :=
  match q.den with
  | .mk p _ => O_inv p

theorem den_le_fuel (q : QExpr) : q.den ≤ᵢ pow2 (fuel q) := by
  unfold fuel
  match hq : q.den with
  | .mk p m =>
    change vle (vadd p VRObj.base) (vadd m (vpow2 (O_inv p)))
    have h1 := vle_O_vpow2 (O_inv p)
    rewrite [O_right_inv] at h1
    have h2 : vle (vadd VRObj.base (vpow2 (O_inv p))) (vadd m (vpow2 (O_inv p))) :=
      vle_add_right _ (vle_zero_left m)
    rewrite [vadd_zero_left] at h2
    exact vle_trans h1 h2

theorem pow2_mono (F : Nat) : ∀ i, pow2 F ≤ᵢ pow2 (F + i)
  | 0 => intLe_refl _
  | i + 1 => by
    have ih := pow2_mono F i
    have s := pow2_succ (F + i)
    have p := intLe_of_lt (pow2_pos (F + i))
    change pow2 F ≤ᵢ pow2 ((F + i) + 1)
    int_linarith

theorem pow2_two : pow2 2 ≈ᵢ iadd (iadd oneI oneI) (iadd oneI oneI) := by
  have s1 := pow2_succ 1
  have s0 := pow2_succ 0
  have z : pow2 0 ≈ᵢ oneI := intEq_refl _
  exact intLe_antisymm (by int_linarith) (by int_linarith)

/-- Past the fuel, the point is at most `1/4` or at least the band's top. -/
theorem past_fuel (x : QExpr) (i : Nat) :
    qle x (qeps 2) ∨ qle (hi (fuel x + i)) x := by
  cases qle.decidable x (qeps 2) with
  | isTrue h => exact Or.inl h
  | isFalse h =>
    refine Or.inr ?_
    -- in integers: `den < 4·num`, `den ≤ 2^fuel ≤ 2^(fuel+i)`
    have hlt : imul oneI x.den <ᵢ imul x.num (pow2 2) :=
      intLt_iff_le_not_le.mpr ⟨(intLe_total _ _).elim (fun h' => (h h').elim) id, h⟩
    have hd := den_le_fuel x
    have hm := pow2_mono (fuel x) i
    have P := pow2_pos (fuel x + i + 2)
    have m := intLe_mul_right P hlt
    have s1 := pow2_succ (fuel x + i + 1)
    have s0 := pow2_succ (fuel x + i)
    have h4 := pow2_two
    have h4d : imul (pow2 2) x.den ≈ᵢ imul (iadd (iadd oneI oneI) (iadd oneI oneI)) x.den := imul_congr_left h4
    change intLe (imul (iadd (imul oneI (pow2 (fuel x + i + 2))) (imul oneI (pow2 2))) x.den)
      (imul x.num (imul (pow2 2) (pow2 (fuel x + i + 2))))
    change intLe (imul (iadd (imul oneI x.den) oneI) (pow2 (fuel x + i + 2)))
      (imul (imul x.num (pow2 2)) (pow2 (fuel x + i + 2))) at m
    int_linarith

theorem mn_nonpos_past (x : QExpr) (i : Nat) :
    qle (qmn (qsub x (lo (fuel x + i))) (qsub (hi (fuel x + i)) x)) qzero := by
  rcases past_fuel x i with h | h
  · have e := qeps_nonneg (fuel x + i + 3)
    have m := qmn_le_l (qsub x (lo (fuel x + i))) (qsub (hi (fuel x + i)) x)
    have d : qEq (qsub x (lo (fuel x + i))) (qadd (qadd x (qneg (qeps 2))) (qneg (qeps (fuel x + i + 3)))) := by
      unfold qsub lo; rat_ring
    rat_linarith
  · have m := qmn_le_r (qsub x (lo (fuel x + i))) (qsub (hi (fuel x + i)) x)
    have d : qEq (qsub (hi (fuel x + i)) x) (qadd (hi (fuel x + i)) (qneg x)) := qEq_refl _
    rat_linarith

theorem qmx_zero_nonpos {m : QExpr} (hm : qle m qzero) : qEq (qmx qzero m) qzero := by
  rcases qmx_cases qzero m with ⟨h, e⟩ | ⟨_, e⟩ <;> rewrite [e]
  · exact qle_antisymm hm h
  · exact qEq_refl _

theorem qmx_zero_nonpos' {m t : QExpr} (ht : qmx qzero m = t) (hm : qle m qzero) : qEq t qzero := by
  rewrite [← ht]; exact qmx_zero_nonpos hm

theorem tent_zero_past (x : QExpr) (i : Nat) : qEq (tent (fuel x + i) x) qzero :=
  qmx_zero_nonpos' (tent_eq (fuel x + i) x).symm (mn_nonpos_past x i)

theorem term_zero_past (b : Nat → Bool) (x : QExpr) (i : Nat) : qEq (term b (fuel x + i) x) qzero := by
  cases h : b (fuel x + i)
  · rewrite [term_f h]; exact qEq_refl _
  · rewrite [term_t h]; exact tent_zero_past x i

/-- Past the fuel the maximum does not change. -/
theorem cmax_stable (b : Nat → Bool) (x : QExpr) : ∀ i, qEq (cmax b (fuel x + i) x) (cmax b (fuel x) x)
  | 0 => qEq_refl _
  | i + 1 => by
    have ih := cmax_stable b x i
    have z := term_zero_past b x i
    have c0 := cmax_nonneg b x (fuel x + i)
    change qEq (qmx (cmax b (fuel x + i) x) (term b (fuel x + i) x)) (cmax b (fuel x) x)
    rcases qmx_cases (cmax b (fuel x + i) x) (term b (fuel x + i) x) with ⟨h, e⟩ | ⟨_, e⟩ <;> rewrite [e]
    · exact qle_antisymm (by rat_linarith) (by rat_linarith)
    · exact ih

theorem add_comm' (a : Nat) : ∀ b, a + b = b + a
  | 0 => (zero_add' a).symm
  | b + 1 => by
    show (a + b) + 1 = b + 1 + a
    rewrite [add_comm' a b, ← add_succ_eq b a]; rfl

/-- The cluster at `1/4`: the maximum over the bands the point can touch. -/
def clu (b : Nat → Bool) (x : QExpr) : QExpr := cmax b (fuel x) x

theorem lip1_clu (b : Nat → Bool) : Lip1 (clu b) := fun x y e h => by
  have hx := cmax_stable b x (fuel y)
  have hy := cmax_stable b y (fuel x)
  rewrite [add_comm' (fuel y) (fuel x)] at hy
  have c := lip1_cmax b (fuel x + fuel y) x y e h
  obtain ⟨c1, c2⟩ := c
  unfold clu qclose qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

-- ============================================================
-- §4. Bounds of the cluster
-- ============================================================

theorem tent_le (j : Nat) (x U : QExpr) (h0 : qle qzero U) (h : qle (qsub (hi j) x) U) : qle (tent j x) U := by
  rewrite [tent_eq]
  exact qmx_le h0 (qle_trans (qmn_le_r _ _) h)

theorem term_le {b : Nat → Bool} {j : Nat} {x U : QExpr} (h0 : qle qzero U) (h : b j = true → qle (tent j x) U) :
    qle (term b j x) U := by
  cases hb : b j
  · rewrite [term_f hb]; exact h0
  · rewrite [term_t hb]; exact h hb

theorem cmax_le {b : Nat → Bool} {x U : QExpr} (h0 : qle qzero U) (h : ∀ j, qle (term b j x) U) :
    ∀ N, qle (cmax b N x) U
  | 0 => h0
  | N + 1 => qmx_le (cmax_le h0 h N) (h N)

theorem clu_le {b : Nat → Bool} {x U : QExpr} (h0 : qle qzero U) (h : ∀ j, qle (term b j x) U) :
    qle (clu b x) U := cmax_le h0 h (fuel x)

theorem cmax_ge_at (b : Nat → Bool) (x : QExpr) (t : Nat) : ∀ i, qle (term b t x) (cmax b (t + 1 + i) x)
  | 0 => qmx_ge_r _ _
  | i + 1 => qle_trans (cmax_ge_at b x t i) (qmx_ge_l _ _)

theorem clu_ge (b : Nat → Bool) (x : QExpr) (t : Nat) : qle (term b t x) (clu b x) := by
  have g := cmax_ge_at b x t (fuel x)
  rewrite [add_comm' (t + 1) (fuel x)] at g
  have st := cmax_stable b x (t + 1)
  unfold clu
  rat_linarith

/-- A row with no `1` gives a cluster of value `0`. -/
theorem clu_none {b : Nat → Bool} (hb : ∀ n, b n = false) (x : QExpr) : qle (clu b x) qzero :=
  clu_le (qle_refl _) fun j => term_le (qle_refl _) fun h => by rewrite [hb j] at h; exact Bool.noConfusion h

theorem qeps_le_3 : ∀ j, qle (qeps (j + 3)) (qeps 3)
  | 0 => qle_refl _
  | j + 1 => qle_trans (qeps_succ_le (j + 3)) (qeps_le_3 j)

/-- Near `1/2` (at least `1/2 − 1/64`) only the band `0` reaches, and below `1/64`. -/
theorem clu_near_half {b : Nat → Bool} {x : QExpr} (hx : qle (qsub (qeps 1) (qeps 6)) x) :
    qle (clu b x) (qeps 6) ∧ (b 0 = false → qle (clu b x) qzero) := by
  have p6 := qeps_nonneg 6
  have s3 : qle (qeps 6) (qeps 3) :=
    qle_trans (qeps_succ_le 5) (qle_trans (qeps_succ_le 4) (qeps_succ_le 3))
  have e1 : qEq (qadd (qeps 2) (qeps 2)) (qeps 1) := qeps_succ_add 1
  have e2 : qEq (qadd (qeps 3) (qeps 3)) (qeps 2) := qeps_succ_add 2
  have hx' : qle (qadd (qeps 2) (qeps 3)) x := by unfold qsub at hx; rat_linarith
  -- every band `j + 1` ends at or below `3/8`, below the point
  have far : ∀ j, qle (qsub (hi (j + 1)) x) qzero := fun j => by
    have h : qle (qeps (j + 1 + 2)) (qeps 3) := qeps_le_3 j
    have d : qEq (qsub (hi (j + 1)) x) (qadd (qadd (qeps 2) (qeps (j + 1 + 2))) (qneg x)) := qEq_refl _
    generalize qeps (j + 1 + 2) = E at h d
    generalize qsub (hi (j + 1)) x = D at d ⊢
    clear e1 e2 hx s3 p6
    rat_linarith
  have near0 : qle (qsub (hi 0) x) (qeps 6) := by
    have d : qEq (qsub (hi 0) x) (qadd (qadd (qeps 2) (qeps 2)) (qneg x)) := qEq_refl _
    generalize qsub (hi 0) x = D at d ⊢
    clear hx' s3 e2
    unfold qsub at hx; rat_linarith
  refine ⟨clu_le p6 fun j => ?_, fun hb0 => clu_le (qle_refl _) fun j => ?_⟩
  · refine term_le p6 fun _ => ?_
    cases j with
    | zero => exact tent_le 0 x _ p6 near0
    | succ j => exact tent_le (j + 1) x _ p6 (qle_trans (far j) p6)
  · cases j with
    | zero => exact term_le (qle_refl _) fun h => by rewrite [hb0] at h; exact Bool.noConfusion h
    | succ j => exact term_le (qle_refl _) fun _ => tent_le (j + 1) x _ (qle_refl _) (far j)

-- ============================================================
-- §5. The act and its peaks
-- ============================================================

/-- The value of the act: the cluster of `α` at `1/4`, and the mirror of the cluster of `β`. -/
def hv (α β : Nat → Bool) (x : QExpr) : QExpr := qmx (clu α x) (clu β (qsub qone x))

/-- **P1. The act** of a pair of rows: one-Lipschitz on all rationals, so a `UCFun` with `ω k = k`. -/
def hump (α β : Nat → Bool) : UCFun where
  f := hv α β
  ω := fun k => k
  hω := fun k x y _ _ h => lip1_qmx (lip1_clu α) (lip1_comp (lip1_clu β) (lip1_sub_l qone)) x y (qeps k) h

/-- The peak of the band `t`: `1/4 + 3·ε_{t+4}`. -/
def pk (t : Nat) : QExpr := qadd (qeps 2) (qadd (qeps (t + 3)) (qeps (t + 4)))

theorem tent_peak (t : Nat) {y : QExpr} (hy : qEq y (pk t)) : qle (qeps (t + 4)) (tent t y) := by
  have e3 := qeps_succ_add (t + 3); have e2 := qeps_succ_add (t + 2)
  have hA : qle (qeps (t + 4)) (qsub (pk t) (lo t)) := by unfold pk lo qsub; rat_linarith
  have hB : qle (qeps (t + 4)) (qsub (hi t) (pk t)) := by unfold pk hi qsub; rat_linarith
  have m := qmn_ge hA hB
  have atpk : qle (qeps (t + 4)) (tent t (pk t)) := by rewrite [tent_eq]; exact qle_trans m (qmx_ge_r _ _)
  have c : qclose y (pk t) qzero := by unfold qclose qsub; exact ⟨by rat_linarith, by rat_linarith⟩
  have c' := lip1_tent t y (pk t) qzero c
  obtain ⟨c1, c2⟩ := c'
  unfold qsub at c1 c2
  rat_linarith

theorem pk_unit (t : Nat) : inUnit (pk t) := by
  have a := qeps_le_add 3 t; have b := qeps_le_add 4 t
  have r3 : t + 3 = 3 + t := add_comm' t 3
  have r4 : t + 4 = 4 + t := add_comm' t 4
  have e1 := qeps_succ_add 0; have e2 := qeps_succ_add 1; have e3 := qeps_succ_add 2; have e4 := qeps_succ_add 3
  have z := qeps_zero
  have n3 := qeps_nonneg (t + 3); have n4 := qeps_nonneg (t + 4); have n2 := qeps_nonneg 2
  rewrite [← r3] at a; rewrite [← r4] at b
  unfold pk; exact ⟨by rat_linarith, by rat_linarith⟩

/-- **P2. The peak**, left: `α t = true` → the act is at least `ε_{t+4}` at `pk t`. -/
theorem peak_l {α β : Nat → Bool} {t : Nat} (ha : α t = true) : qle (qeps (t + 4)) (hv α β (pk t)) := by
  have g := clu_ge α (pk t) t
  rewrite [term_t ha] at g
  exact qle_trans (qle_trans (tent_peak t (qEq_refl _)) g) (qmx_ge_l _ _)

/-- **P2. The peak**, right: `β t = true` → the act is at least `ε_{t+4}` at `1 − pk t`. -/
theorem peak_r {α β : Nat → Bool} {t : Nat} (hb : β t = true) :
    qle (qeps (t + 4)) (hv α β (qsub qone (pk t))) := by
  have g := clu_ge β (qsub qone (qsub qone (pk t))) t
  rewrite [term_t hb] at g
  have hy : qEq (qsub qone (qsub qone (pk t))) (pk t) := by unfold qsub; rat_ring
  exact qle_trans (qle_trans (tent_peak t hy) g) (qmx_ge_r _ _)

theorem pkr_unit (t : Nat) : inUnit (qsub qone (pk t)) := by
  obtain ⟨a, b⟩ := pk_unit t
  unfold qsub; exact ⟨by rat_linarith, by rat_linarith⟩

-- ============================================================
-- §6. LLPO
-- ============================================================

/-- **LLPO**, in its two-row form: of two rows that do not both contain a `1`, one is all zeros. -/
def LLPO : Prop :=
  ∀ α β : Nat → Bool, (∀ m n, α m = true → β n = true → False) → (∀ n, α n = false) ∨ (∀ n, β n = false)

/-- A value `v` at a rational is not below a real `x` that stays at most `u`, when `u + 2ε_k ≤ v`. -/
theorem no_dom {v u : QExpr} {x : RExpr} (h : rle (rofQ v) x) (k N : Nat) (hu : ∀ m, N ≤ m → qle (x.seq m) u)
    (hv : qle (qadd (qadd u (qeps k)) (qeps k)) v) : False := by
  obtain ⟨N', h'⟩ := h k
  have a := h' (N + N') (Nat.le_add_left N' N)
  have b := hu (N + N') (Nat.le_add_right N N')
  change qle (qsub v (x.seq (N + N'))) (qeps k) at a
  unfold qsub at a
  have : qle (qeps k) qzero := by rat_linarith
  exact (qlt_iff_le_not_le.mp (qeps_pos k)).2 this

/-- **P3/P4.** If every act has a real `c ∈ [0,1]` above all its rational values, then LLPO. -/
theorem llpo_of_dominate
    (H : ∀ F : UCFun, ∃ c : RExpr, ∃ hc : ∀ n, inUnit (c.seq n), ∀ q, inUnit q → rle (rofQ (F.f q)) (F.onR c hc)) :
    LLPO := by
  intro α β hab
  obtain ⟨c, hc, hdom⟩ := H (hump α β)
  obtain ⟨N, hN⟩ := c.cauchy 6
  have e1 : qEq (qadd (qeps 2) (qeps 2)) (qeps 1) := qeps_succ_add 1
  have e2 : qEq (qadd (qeps 3) (qeps 3)) (qeps 2) := qeps_succ_add 2
  have e3 : qEq (qadd (qeps 4) (qeps 4)) (qeps 3) := qeps_succ_add 3
  have e4 : qEq (qadd (qeps 5) (qeps 5)) (qeps 4) := qeps_succ_add 4
  have e5 : qEq (qadd (qeps 6) (qeps 6)) (qeps 5) := qeps_succ_add 5
  have p6 := qeps_nonneg 6
  -- the value of the act at the point, for `m ≥ N`
  have val : ∀ m, ((hump α β).onR c hc).seq m = hv α β (c.seq m) := fun _ => rfl
  cases qle.decidable (c.seq N) (qeps 1) with
  | isTrue hle =>
    -- the point stays at most `1/2 + 1/64`: the right cluster is empty
    refine Or.inr fun n => ?_
    cases hbn : β n with
    | false => rfl
    | true =>
      exfalso
      have αz : ∀ m, α m = false := fun m => by
        cases ham : α m with
        | false => rfl
        | true => exact (hab m n ham hbn).elim
      have near : ∀ m, N ≤ m → qle (qsub (qeps 1) (qeps 6)) (qsub qone (c.seq m)) := fun m hm => by
        obtain ⟨c1, _⟩ := hN m N hm (Nat.le_refl N)
        have z := qeps_zero
        have e0 : qEq (qadd (qeps 1) (qeps 1)) (qeps 0) := qeps_succ_add 0
        unfold qsub at c1 ⊢; rat_linarith
      cases hb0 : β 0 with
      | true =>
        refine no_dom (hdom _ (pkr_unit 0)) 6 N (u := qeps 6) (fun m hm => ?_) ?_
        · rewrite [val]; exact qmx_le (qle_trans (clu_none αz _) p6) (clu_near_half (near m hm)).1
        · have pv := peak_r (α := α) hb0
          show qle _ (hv α β _); rat_linarith
      | false =>
        refine no_dom (hdom _ (pkr_unit n)) (n + 5) N (u := qzero) (fun m hm => ?_) ?_
        · rewrite [val]; exact qmx_le (clu_none αz _) ((clu_near_half (near m hm)).2 hb0)
        · have pv := peak_r (α := α) hbn
          have e := qeps_succ_add (n + 4)
          show qle _ (hv α β _); rat_linarith
  | isFalse hgt =>
    -- the point stays at least `1/2 − 1/64`: the left cluster is empty
    have hge := nle_flip hgt
    refine Or.inl fun n => ?_
    cases han : α n with
    | false => rfl
    | true =>
      exfalso
      have βz : ∀ m, β m = false := fun m => by
        cases hbm : β m with
        | false => rfl
        | true => exact (hab n m han hbm).elim
      have near : ∀ m, N ≤ m → qle (qsub (qeps 1) (qeps 6)) (c.seq m) := fun m hm => by
        obtain ⟨_, c2⟩ := hN m N hm (Nat.le_refl N)
        unfold qsub at c2 ⊢; rat_linarith
      cases ha0 : α 0 with
      | true =>
        refine no_dom (hdom _ (pk_unit 0)) 6 N (u := qeps 6) (fun m hm => ?_) ?_
        · rewrite [val]; exact qmx_le (clu_near_half (near m hm)).1 (qle_trans (clu_none βz _) p6)
        · have pv := peak_l (β := β) ha0
          show qle _ (hv α β _); rat_linarith
      | false =>
        refine no_dom (hdom _ (pk_unit n)) (n + 5) N (u := qzero) (fun m hm => ?_) ?_
        · rewrite [val]; exact qmx_le ((clu_near_half (near m hm)).2 ha0) (clu_none βz _)
        · have pv := peak_l (β := β) han
          have e := qeps_succ_add (n + 4)
          show qle _ (hv α β _); rat_linarith

/-- **P4.** In particular: if every act attains its supremum (`f(c) = S`, `RealsMax.sup`), then LLPO. -/
theorem llpo_of_attain (H : ∀ F : UCFun, ∃ c : RExpr, ∃ hc : ∀ n, inUnit (c.seq n), rEq (F.onR c hc) F.sup) :
    LLPO :=
  llpo_of_dominate fun F => by
    obtain ⟨c, hc, e⟩ := H F
    exact ⟨c, hc, fun q hq => rle_trans (F.sup_upper (rofQ q) (fun _ => hq)) (rle_of_rEq (rEq_symm e))⟩

-- ============================================================
-- §7. The one-row and the two-row LLPO
-- ============================================================

/-- LLPO in its one-row form: a row with at most one 1 has all even places 0 or all odd places 0. -/
def LLPO1 : Prop :=
  ∀ a : Nat → Bool, (∀ m n, a m = true → a n = true → m = n) →
    (∀ n, a (n + n) = false) ∨ (∀ n, a (n + n + 1) = false)

/-- Interleave two rows: `α n` at `n + n`, `β n` at `n + n + 1`. -/
def il (α β : Nat → Bool) : Nat → Bool
  | 0 => α 0
  | 1 => β 0
  | k + 2 => il (fun n => α (n + 1)) (fun n => β (n + 1)) k

theorem dbl_succ (n : Nat) : (n + 1) + (n + 1) = (n + n) + 2 := by
  rewrite [Nat.add_succ, Nat.succ_add]; rfl

theorem il_even (n : Nat) : ∀ α β : Nat → Bool, il α β (n + n) = α n := by
  induction n with
  | zero => intro α β; rfl
  | succ n ih => intro α β; rewrite [dbl_succ]; exact ih (fun n => α (n + 1)) (fun n => β (n + 1))

theorem il_odd (n : Nat) : ∀ α β : Nat → Bool, il α β (n + n + 1) = β n := by
  induction n with
  | zero => intro α β; rfl
  | succ n ih => intro α β; rewrite [dbl_succ]; exact ih (fun n => α (n + 1)) (fun n => β (n + 1))

/-- No 1 before the place `k`. -/
def noneBefore (s : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => noneBefore s k && !s k

/-- The first 1 of a row, alone: a row with at most one 1. -/
def first (s : Nat → Bool) (k : Nat) : Bool := s k && noneBefore s k

theorem first_s {s : Nat → Bool} {k : Nat} (h : first s k = true) : s k = true := by
  unfold first at h
  cases hs : s k with
  | false => rewrite [hs] at h; exact Bool.noConfusion h
  | true => rfl

theorem first_nb {s : Nat → Bool} {k : Nat} (h : first s k = true) : noneBefore s k = true := by
  unfold first at h
  rewrite [first_s h] at h; exact h

theorem nb_false_of_lt {s : Nat → Bool} {i : Nat} (hi : s i = true) : ∀ k, i < k → noneBefore s k = false := by
  intro k
  induction k with
  | zero => intro h; exact absurd h (Nat.not_lt_zero i)
  | succ k ih =>
    intro h
    show (noneBefore s k && !s k) = false
    cases Nat.lt_or_ge i k with
    | inl hl => rewrite [ih hl]; rfl
    | inr hg =>
      have e : i = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rewrite [← e, hi]; cases noneBefore s i <;> rfl

theorem nb_false_ex {s : Nat → Bool} : ∀ k, noneBefore s k = false → ∃ i, i < k ∧ s i = true := by
  intro k
  induction k with
  | zero => intro h; exact Bool.noConfusion h
  | succ k ih =>
    intro h
    change (noneBefore s k && !s k) = false at h
    cases hn : noneBefore s k with
    | false => obtain ⟨i, hik, hs⟩ := ih hn; exact ⟨i, Nat.lt_succ_of_lt hik, hs⟩
    | true =>
      rewrite [hn] at h
      cases hs : s k with
      | true => exact ⟨k, Nat.lt_succ_self k, hs⟩
      | false => rewrite [hs] at h; exact Bool.noConfusion h

theorem ex_first {s : Nat → Bool} : ∀ j, (∃ i, i ≤ j ∧ s i = true) → ∃ k, k ≤ j ∧ first s k = true := by
  intro j
  induction j with
  | zero =>
    intro ⟨i, hi, hs⟩
    have e : i = 0 := Nat.le_antisymm hi (Nat.zero_le i)
    rewrite [e] at hs
    exact ⟨0, Nat.le_refl 0, by show (s 0 && true) = true; rewrite [hs]; rfl⟩
  | succ j ih =>
    intro ⟨i, hi, hs⟩
    cases hn : noneBefore s (j + 1) with
    | false =>
      obtain ⟨i', hi', hs'⟩ := nb_false_ex (j + 1) hn
      obtain ⟨k, hk, hf⟩ := ih ⟨i', Nat.le_of_lt_succ hi', hs'⟩
      exact ⟨k, Nat.le_succ_of_le hk, hf⟩
    | true =>
      cases Nat.lt_or_ge i (j + 1) with
      | inl hl => rewrite [nb_false_of_lt hs (j + 1) hl] at hn; exact Bool.noConfusion hn
      | inr hg =>
        have e : i = j + 1 := Nat.le_antisymm hi hg
        rewrite [e] at hs
        exact ⟨j + 1, Nat.le_refl _, by unfold first; rewrite [hs, hn]; rfl⟩

theorem first_unique {s : Nat → Bool} {m n : Nat} (hm : first s m = true) (hn : first s n = true) : m = n := by
  cases Nat.lt_or_ge m n with
  | inl hl => have h := first_nb hn; rewrite [nb_false_of_lt (first_s hm) n hl] at h; exact Bool.noConfusion h
  | inr hg =>
    cases Nat.lt_or_ge n m with
    | inl hl => have h := first_nb hm; rewrite [nb_false_of_lt (first_s hn) m hl] at h; exact Bool.noConfusion h
    | inr hg' => exact Nat.le_antisymm hg' hg

theorem parity : ∀ k, (∃ i, k = i + i) ∨ (∃ i, k = i + i + 1) := by
  intro k
  induction k with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ k ih =>
    cases ih with
    | inl h => obtain ⟨i, e⟩ := h; exact Or.inr ⟨i, by rewrite [e]; rfl⟩
    | inr h => obtain ⟨i, e⟩ := h; exact Or.inl ⟨i + 1, by rewrite [e, dbl_succ]; rfl⟩

theorem even_ne_odd : ∀ m n : Nat, m + m = n + n + 1 → False := by
  intro m
  induction m with
  | zero => intro n h; exact Nat.noConfusion (show (0 : Nat) = Nat.succ (n + n) from h)
  | succ m ih =>
    intro n h
    rewrite [dbl_succ] at h
    cases n with
    | zero => exact Nat.noConfusion (Nat.succ.inj h)
    | succ n => rewrite [dbl_succ] at h; exact ih n (Nat.succ.inj (Nat.succ.inj h))

theorem allz {r : Nat → Bool} (h : ∀ n, r n = true → False) : ∀ n, r n = false := by
  intro n
  cases hr : r n with
  | false => rfl
  | true => exact absurd hr (h n)

/-- **P1. One-row ⇒ two-row**: interleave the rows and keep only the first 1. -/
theorem llpo_of_llpo1 (H : LLPO1) : LLPO := by
  intro α β hab
  have hmo : ∀ m n, first (il α β) m = true → first (il α β) n = true → m = n :=
    fun _ _ hm hn => first_unique hm hn
  cases H (first (il α β)) hmo with
  | inl hev =>
    refine Or.inl (allz fun n han => ?_)
    have hs : il α β (n + n) = true := by rewrite [il_even]; exact han
    obtain ⟨k, _, hf⟩ := ex_first (n + n) ⟨n + n, Nat.le_refl _, hs⟩
    cases parity k with
    | inl h => obtain ⟨i, e⟩ := h; rewrite [e, hev i] at hf; exact Bool.noConfusion hf
    | inr h =>
      obtain ⟨i, e⟩ := h
      have hb := first_s hf; rewrite [e, il_odd] at hb
      exact hab n i han hb
  | inr hod =>
    refine Or.inr (allz fun n hbn => ?_)
    have hs : il α β (n + n + 1) = true := by rewrite [il_odd]; exact hbn
    obtain ⟨k, _, hf⟩ := ex_first (n + n + 1) ⟨n + n + 1, Nat.le_refl _, hs⟩
    cases parity k with
    | inl h =>
      obtain ⟨i, e⟩ := h
      have ha := first_s hf; rewrite [e, il_even] at ha
      exact hab i n ha hbn
    | inr h => obtain ⟨i, e⟩ := h; rewrite [e, hod i] at hf; exact Bool.noConfusion hf

/-- **P2. Two-row ⇒ one-row**: the even and the odd places of the row. -/
theorem llpo1_of_llpo (H : LLPO) : LLPO1 := by
  intro a hmo
  exact H (fun n => a (n + n)) (fun n => a (n + n + 1)) fun m n ha hb => even_ne_odd m n (hmo _ _ ha hb)

/-- **Addendum 38 in its frozen one-row form**: attaining the maximum ⇒ LLPO (one row with at most one 1). -/
theorem llpo1_of_attain (H : ∀ F : UCFun, ∃ c : RExpr, ∃ hc : ∀ n, inUnit (c.seq n), rEq (F.onR c hc) F.sup) :
    LLPO1 :=
  llpo1_of_llpo (llpo_of_attain H)

#print axioms lip1_clu
#print axioms past_fuel
#print axioms hump
#print axioms peak_l
#print axioms peak_r
#print axioms clu_near_half
#print axioms llpo_of_dominate
#print axioms llpo_of_attain

#print axioms il_even
#print axioms ex_first
#print axioms even_ne_odd
#print axioms llpo_of_llpo1
#print axioms llpo1_of_llpo
#print axioms llpo1_of_attain

end VR.Numbers
