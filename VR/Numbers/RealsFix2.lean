-- VRCycle/Numbers/RealsFix2.lean
-- The EXACT fixed point on the square costs LLPO (the curator, 2026-12-19 13:55: «То, что нам лучше. Нас не
-- останавливают трудности.»).
--
-- In 1D VR has the exact fixed point free (`RealsBrouwer`: the sign of a rational is decidable, bisection); on the
-- square VR has it approximately (`RealsBrouwer2`: a rational point moved by ≤ ε_k, found by Sperner).  Here: if every
-- 2D act that maps the square into itself had a real point whose approximants' displacement tends to 0, then LLPO.
--   §1  √2 is irrational, by descent on VR's naturals: `2p² = q² → q = 0`                       (`sq2_descent`)
--       (VR's own copy, on `VRObj`; QZ already had it for its canonical rationals — research/qz/Sqrt2.lean and
--       Q/Sqrt2.agda, 2026-11-28 — which the search before the freeze missed)
--   §2  quantitatively: every rational `y` has `|y² − ½| ≥ ε_{2·fuel y + 1}`                       (`sq_half_gap`)
--   §3  the act `fixAct α β`: tents in `s`, a FINITE maximum at every rational (by §2), one modulus (`fixAct`),
--       mapping the square into itself                                                       (`fixAct_maps`)
--   §4  the cost: if every such act has a real point whose approximants' displacement tends to 0 (`IsFix2`;
--       an exact fixed point gives one), then LLPO                                           (`llpo_of_fix2`)
--   §5  the act on REAL points of the square (`UCFun2.on1`, `on2`), well defined on reals (`on_respects`); the
--       displacement form IS the equation `F(c) = c` (`isFix2_iff_fixR`); so the equation costs LLPO (`llpo_of_fixR`)
-- Not claimed: the converse (LLPO → exact 2D fixed points); that VR refutes `PFix2` (it cannot: classical models);
-- dimension ≥ 3; real points with approximants outside the square (the act's modulus speaks only inside).
--
-- MEASURED (prediction frozen before the code: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 50, commit acc1d07;
-- §5: addendum 51, commit d950c01).
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsAttain
import VR.Numbers.RealsBrouwer2

namespace VR.Numbers

open VR

set_option genInjectivity false

-- as in `RealsAttain`: a definitional check through `qmx` on symbolic pre-rationals runs the integer decision.
attribute [local irreducible] qmx

-- ============================================================
-- §1. √2 is irrational: descent on VR's naturals
-- ============================================================

/-- Every VR natural is even or odd. -/
theorem v_parity : ∀ v : VRObj, (∃ r, v = vadd r r) ∨ (∃ r, v = VRObj.succ (vadd r r))
  | VRObj.base => Or.inl ⟨VRObj.base, rfl⟩
  | VRObj.succ v => by
    rcases v_parity v with ⟨r, h⟩ | ⟨r, h⟩
    · exact Or.inr ⟨r, congrArg VRObj.succ h⟩
    · refine Or.inl ⟨VRObj.succ r, ?_⟩
      rewrite [h]
      change VRObj.succ (VRObj.succ (vadd r r)) = VRObj.succ (vadd (VRObj.succ r) r)
      rewrite [vadd_succ_left]
      rfl

/-- Even is not odd. -/
theorem v_even_ne_odd : ∀ a b : VRObj, vadd a a ≠ VRObj.succ (vadd b b)
  | VRObj.base, b, h => by
    have e : vadd VRObj.base VRObj.base = VRObj.base := rfl
    rewrite [e] at h
    exact VRObj.noConfusion h
  | VRObj.succ a, VRObj.base, h => by
    have e : vadd (VRObj.succ a) (VRObj.succ a) = VRObj.succ (VRObj.succ (vadd a a)) := by
      change VRObj.succ (vadd (VRObj.succ a) a) = _
      rewrite [vadd_succ_left]; rfl
    rewrite [e] at h
    have h1 := P4_succ_inj _ _ h
    exact VRObj.noConfusion h1
  | VRObj.succ a, VRObj.succ b, h => by
    have e : ∀ c : VRObj, vadd (VRObj.succ c) (VRObj.succ c) = VRObj.succ (VRObj.succ (vadd c c)) := fun c => by
      change VRObj.succ (vadd (VRObj.succ c) c) = _
      rewrite [vadd_succ_left]; rfl
    rewrite [e, e] at h
    exact v_even_ne_odd a b (P4_succ_inj _ _ (P4_succ_inj _ _ h))

/-- Doubling is injective. -/
theorem v_dbl_inj {a b : VRObj} (h : vadd a a = vadd b b) : a = b := by
  rcases vle_total a b with ⟨n, hn⟩ | ⟨n, hn⟩
  · have e : vadd b b = vadd (vadd a a) (vadd n n) := by rewrite [← hn]; vr_ring
    rewrite [e] at h
    have z : vadd n n = VRObj.base := (vadd_left_cancel (a := vadd a a) (h.symm.trans rfl)).trans rfl
    have z' : n = VRObj.base := vadd_eq_base_left z
    rewrite [← hn, z']; rfl
  · have e : vadd a a = vadd (vadd b b) (vadd n n) := by rewrite [← hn]; vr_ring
    rewrite [e] at h
    have z : vadd n n = VRObj.base := vadd_left_cancel (a := vadd b b) h
    have z' : n = VRObj.base := vadd_eq_base_left z
    rewrite [← hn, z']; rfl

theorem v_sq_even (r : VRObj) :
    vmul (vadd r r) (vadd r r) = vadd (vadd (vmul r r) (vmul r r)) (vadd (vmul r r) (vmul r r)) := by vr_ring

theorem v_sq_odd (r : VRObj) : vmul (VRObj.succ (vadd r r)) (VRObj.succ (vadd r r)) =
    VRObj.succ (vadd (vadd (vadd (vmul r r) (vmul r r)) (vadd r r)) (vadd (vadd (vmul r r) (vmul r r)) (vadd r r))) := by
  vr_ring

/-- **The descent**: `2p² = q²` forces `q = 0` (for `q` below any bound `n`, by induction on `n`). -/
theorem sq2_descent_le : ∀ n q p : VRObj, vle q n → vadd (vmul p p) (vmul p p) = vmul q q → q = VRObj.base
  | VRObj.base, q, _, hq, _ => vle_antisymm hq (vle_zero_left q)
  | VRObj.succ n, q, p, hq, h => by
    rcases v_parity q with ⟨r, hr⟩ | ⟨r, hr⟩
    · rewrite [hr, v_sq_even] at h
      have h1 : vmul p p = vadd (vmul r r) (vmul r r) := v_dbl_inj h
      rcases v_parity p with ⟨u, hu⟩ | ⟨u, hu⟩
      · rewrite [hu, v_sq_even] at h1
        have h2 : vadd (vmul u u) (vmul u u) = vmul r r := v_dbl_inj h1
        cases r with
        | base => rewrite [hr]; rfl
        | succ r' =>
          have hle : vle (VRObj.succ r') n := by
            have e : vadd (VRObj.succ r') (VRObj.succ r') = VRObj.succ (vadd (VRObj.succ r') r') := rfl
            rewrite [hr, e] at hq
            have h3 := vle_succ_succ_iff.mp hq
            exact vle_trans ⟨r', rfl⟩ h3
          have z := sq2_descent_le n (VRObj.succ r') u hle h2
          exact (VRObj.noConfusion z)
      · rewrite [hu, v_sq_odd] at h1
        exact (v_even_ne_odd _ _ h1.symm).elim
    · rewrite [hr, v_sq_odd] at h
      exact (v_even_ne_odd _ _ h).elim

theorem sq2_descent (q p : VRObj) (h : vadd (vmul p p) (vmul p p) = vmul q q) : q = VRObj.base :=
  sq2_descent_le q q p (vle_refl q) h

-- ============================================================
-- §2. Quantitatively: rationals keep away from y² = ½
-- ============================================================

/-- A square is the square of a VR natural; and the integer is that natural up to sign. -/
theorem int_sq_canon (e : IntExpr) : ∃ n : VRObj, intEq (imul e e) (.mk (vmul n n) VRObj.base) ∧
    (intEq e (.mk n VRObj.base) ∨ intEq e (.mk VRObj.base n)) := by
  rcases canonical_form e with ⟨n, hn⟩ | ⟨n, hn⟩
  · refine ⟨n, intEq_trans _ _ _ (imul_respects _ _ _ _ hn hn) ?_, Or.inl hn⟩
    change vadd (vadd (vmul n n) (vmul VRObj.base VRObj.base)) VRObj.base =
      vadd (vadd (vmul n VRObj.base) (vmul VRObj.base n)) (vmul n n)
    vr_ring
  · refine ⟨n, intEq_trans _ _ _ (imul_respects _ _ _ _ hn hn) ?_, Or.inr hn⟩
    change vadd (vadd (vmul VRObj.base VRObj.base) (vmul n n)) VRObj.base =
      vadd (vadd (vmul VRObj.base n) (vmul n VRObj.base)) (vmul n n)
    vr_ring

/-- `2P² ≠ Q²` for an integer `Q ≠ 0`. -/
theorem int_two_sq_ne (P Q : IntExpr) (hQ : intPos Q) :
    ¬ intEq (iadd (imul P P) (imul P P)) (imul Q Q) := by
  intro h
  obtain ⟨p, hp, _⟩ := int_sq_canon P
  obtain ⟨q, hq, hqs⟩ := int_sq_canon Q
  have h2 : intEq (iadd (.mk (vmul p p) VRObj.base) (.mk (vmul p p) VRObj.base)) (.mk (vmul q q) VRObj.base) :=
    intEq_trans _ _ _ (intEq_symm _ _ (iadd_respects _ _ _ _ hp hp)) (intEq_trans _ _ _ h hq)
  have h3 : vadd (vmul p p) (vmul p p) = vmul q q := by
    have h2' : vadd (vadd (vmul p p) (vmul p p)) VRObj.base = vadd (vadd VRObj.base VRObj.base) (vmul q q) := h2
    have e : vadd (vadd VRObj.base VRObj.base) (vmul q q) = vmul q q := by vr_ring
    rewrite [e] at h2'
    exact h2'
  have z := sq2_descent q p h3
  rewrite [z] at hqs
  rcases hqs with e | e
  · exact ne_zero_of_intPos hQ e
  · exact ne_zero_of_intPos hQ e

/-- The numerator of `y² − ½` is at least 1 or at most −1. -/
theorem sq_half_num (y : QExpr) :
    intLe oneI (qsub (qmul y y) (qeps 1)).num ∨ intLe (qsub (qmul y y) (qeps 1)).num (ineg oneI) := by
  have e1 : pow2 1 ≈ᵢ iadd oneI oneI := pow2_succ 0
  have m : imul (imul y.num y.num) (pow2 1) ≈ᵢ imul (imul y.num y.num) (iadd oneI oneI) :=
    imul_respects _ _ _ _ (intEq_refl _) e1
  change intLe oneI (iadd (imul (imul y.num y.num) (pow2 1)) (imul (ineg oneI) (imul y.den y.den))) ∨
    intLe (iadd (imul (imul y.num y.num) (pow2 1)) (imul (ineg oneI) (imul y.den y.den))) (ineg oneI)
  rcases intLt_trichotomy zeroI (iadd (imul (imul y.num y.num) (pow2 1)) (imul (ineg oneI) (imul y.den y.den))) with
    h | h | h
  · left
    change intLe (iadd zeroI oneI) _ at h
    int_linarith
  · exfalso
    apply int_two_sq_ne y.num y.den y.den_pos
    apply intLe_antisymm
    · have := intLe_of_intEq (intEq_symm _ _ h)
      int_linarith
    · have := intLe_of_intEq h
      int_linarith
  · right
    change intLe (iadd _ oneI) zeroI at h
    int_linarith

/-- **S1.** Every rational keeps a quantitative distance from the line `y² = ½`. -/
theorem sq_half_gap (y : QExpr) :
    qle (qeps (fuel y + fuel y + 1)) (qsub (qmul y y) (qeps 1)) ∨
    qle (qsub (qmul y y) (qeps 1)) (qneg (qeps (fuel y + fuel y + 1))) := by
  have hQ := den_le_fuel y
  have a1 := intLe_mul_right y.den_pos hQ
  have a2 := intLe_mul_right (pow2_pos (fuel y)) hQ
  have k1 := pow2_succ (fuel y + fuel y)
  have k2 := pow2_add (fuel y) (fuel y)
  have e1 : pow2 1 ≈ᵢ iadd oneI oneI := pow2_succ 0
  have hden : imul (imul y.den y.den) (pow2 1) ≈ᵢ imul (imul y.den y.den) (iadd oneI oneI) :=
    imul_respects _ _ _ _ (intEq_refl _) e1
  have P := pow2_pos (fuel y + fuel y + 1)
  rcases sq_half_num y with h | h
  · left
    have m := intLe_mul_right P h
    change intLe (imul oneI (imul (imul y.den y.den) (pow2 1)))
      (imul (iadd (imul (imul y.num y.num) (pow2 1)) (imul (ineg oneI) (imul y.den y.den))) (pow2 (fuel y + fuel y + 1)))
    change intLe (imul oneI (pow2 (fuel y + fuel y + 1)))
      (imul (iadd (imul (imul y.num y.num) (pow2 1)) (imul (ineg oneI) (imul y.den y.den))) (pow2 (fuel y + fuel y + 1))) at m
    int_linarith
  · right
    have m := intLe_mul_right P h
    change intLe (imul (iadd (imul (imul y.num y.num) (pow2 1)) (imul (ineg oneI) (imul y.den y.den))) (pow2 (fuel y + fuel y + 1)))
      (imul (ineg oneI) (imul (imul y.den y.den) (pow2 1)))
    change intLe (imul (iadd (imul (imul y.num y.num) (pow2 1)) (imul (ineg oneI) (imul y.den y.den))) (pow2 (fuel y + fuel y + 1)))
      (imul (ineg oneI) (pow2 (fuel y + fuel y + 1))) at m
    int_linarith

-- ============================================================
-- §3. The act: tents in `s = y² − ½`, a finite maximum, and the map
-- ============================================================

/-- `s(y) = y² − ½`: zero exactly on the line `y = 1/√2`, which carries no rational point. -/
def sq (y : QExpr) : QExpr := qsub (qmul y y) (qeps 1)

/-- The tent `t` in `s`: height `ε_{t+2}` at `s = 0`, slope 1, zero for `|s| ≥ ε_{t+2}`. Irreducible as `tent`. -/
@[irreducible] def gt (t : Nat) (s : QExpr) : QExpr :=
  qmx qzero (qmn (qsub (qeps (t + 2)) s) (qsub s (qneg (qeps (t + 2)))))

theorem gt_eq (t : Nat) (s : QExpr) :
    gt t s = qmx qzero (qmn (qsub (qeps (t + 2)) s) (qsub s (qneg (qeps (t + 2))))) := by unfold gt; rfl

def gterm (b : Nat → Bool) (t : Nat) (s : QExpr) : QExpr :=
  match b t with
  | true => gt t s
  | false => qzero

def gmax (b : Nat → Bool) : Nat → QExpr → QExpr
  | 0, _ => qzero
  | N + 1, s => qmx (gmax b N s) (gterm b N s)

theorem gterm_t {b : Nat → Bool} {t : Nat} (h : b t = true) (s : QExpr) : gterm b t s = gt t s := by
  unfold gterm; rewrite [h]; rfl

theorem gterm_f {b : Nat → Bool} {t : Nat} (h : b t = false) (s : QExpr) : gterm b t s = qzero := by
  unfold gterm; rewrite [h]; rfl

theorem lip1_gt (t : Nat) : Lip1 (gt t) := by
  unfold gt
  exact lip1_qmx (lip1_const qzero) (lip1_qmn (lip1_sub_l (qeps (t + 2))) (lip1_sub_r (qneg (qeps (t + 2)))))

theorem lip1_gterm (b : Nat → Bool) (t : Nat) : Lip1 (gterm b t) := fun x y e c => by
  cases h : b t
  · rewrite [gterm_f h x, gterm_f h y]; exact lip1_const qzero x y e c
  · rewrite [gterm_t h x, gterm_t h y]; exact lip1_gt t x y e c

theorem lip1_gmax (b : Nat → Bool) : ∀ N, Lip1 (gmax b N)
  | 0 => lip1_const qzero
  | N + 1 => lip1_qmx (lip1_gmax b N) (lip1_gterm b N)

theorem gt_nonneg (t : Nat) (s : QExpr) : qle qzero (gt t s) := by rewrite [gt_eq]; exact qmx_ge_l _ _

theorem gterm_nonneg (b : Nat → Bool) (t : Nat) (s : QExpr) : qle qzero (gterm b t s) := by
  cases h : b t
  · rewrite [gterm_f h]; exact qle_refl _
  · rewrite [gterm_t h]; exact gt_nonneg t s

theorem gmax_nonneg (b : Nat → Bool) (s : QExpr) : ∀ N, qle qzero (gmax b N s)
  | 0 => qle_refl _
  | N + 1 => qle_trans (gmax_nonneg b s N) (qmx_ge_l _ _)

/-- A tent is at most its height. -/
theorem gt_le (t : Nat) (s : QExpr) : qle (gt t s) (qeps (t + 2)) := by
  rewrite [gt_eq]
  have z := qeps_nonneg (t + 2)
  refine qmx_le z ?_
  cases qle.decidable qzero s with
  | isTrue h =>
    have m := qmn_le_l (qsub (qeps (t + 2)) s) (qsub s (qneg (qeps (t + 2))))
    unfold qsub at *; rat_linarith
  | isFalse h =>
    have h' := nle_flip h
    have m := qmn_le_r (qsub (qeps (t + 2)) s) (qsub s (qneg (qeps (t + 2))))
    unfold qsub at *; rat_linarith

theorem gterm_le (b : Nat → Bool) (t : Nat) (s : QExpr) : qle (gterm b t s) (qeps 2) := by
  have a := qeps_le_add 2 t
  rewrite [add_comm' 2 t] at a
  cases h : b t
  · rewrite [gterm_f h]; exact qeps_nonneg 2
  · rewrite [gterm_t h]; exact qle_trans (gt_le t s) a

theorem gmax_le (b : Nat → Bool) (s : QExpr) : ∀ N, qle (gmax b N s) (qeps 2)
  | 0 => qeps_nonneg 2
  | N + 1 => qmx_le (gmax_le b s N) (gterm_le b N s)

/-- A tent near its centre: `|s| ≤ d` gives at least `ε_{t+2} − d`. -/
theorem gt_ge (t : Nat) {s d : QExpr} (h : qclose s qzero d) : qle (qsub (qeps (t + 2)) d) (gt t s) := by
  rewrite [gt_eq]
  obtain ⟨h1, h2⟩ := h
  have g : qle (qsub (qeps (t + 2)) d) (qmn (qsub (qeps (t + 2)) s) (qsub s (qneg (qeps (t + 2))))) :=
    qmn_ge (by unfold qsub at *; rat_linarith) (by unfold qsub at *; rat_linarith)
  exact qle_trans g (qmx_ge_r _ _)

/-- The number of tents that can reach `y`. -/
def nf (y : QExpr) : Nat := fuel y + fuel y + 2

/-- **Past `nf y` no tent reaches `y`** — by S1. -/
theorem gt_zero_past (y : QExpr) (i : Nat) : qEq (gt (nf y + i) (sq y)) qzero := by
  have a : qle (qeps (nf y + i + 2)) (qeps (fuel y + fuel y + 1)) :=
    rc_qeps_anti (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ i) (Nat.le_add_right _ 2)))
  have z := gt_nonneg (nf y + i) (sq y)
  rewrite [gt_eq]
  rewrite [gt_eq] at z
  refine qle_antisymm ?_ z
  refine qmx_le (qle_refl _) ?_
  rcases sq_half_gap y with h | h
  · have m := qmn_le_l (qsub (qeps (nf y + i + 2)) (sq y)) (qsub (sq y) (qneg (qeps (nf y + i + 2))))
    unfold sq at *; unfold qsub at *; rat_linarith
  · have m := qmn_le_r (qsub (qeps (nf y + i + 2)) (sq y)) (qsub (sq y) (qneg (qeps (nf y + i + 2))))
    unfold sq at *; unfold qsub at *; rat_linarith

theorem gterm_zero_past (b : Nat → Bool) (y : QExpr) (i : Nat) : qEq (gterm b (nf y + i) (sq y)) qzero := by
  cases h : b (nf y + i)
  · rewrite [gterm_f h]; exact qEq_refl _
  · rewrite [gterm_t h]; exact gt_zero_past y i

theorem gmax_stable (b : Nat → Bool) (y : QExpr) : ∀ i, qEq (gmax b (nf y + i) (sq y)) (gmax b (nf y) (sq y))
  | 0 => qEq_refl _
  | i + 1 => by
    have ih := gmax_stable b y i
    have z := gterm_zero_past b y i
    have c0 := gmax_nonneg b (sq y) (nf y + i)
    change qEq (qmx (gmax b (nf y + i) (sq y)) (gterm b (nf y + i) (sq y))) (gmax b (nf y) (sq y))
    rcases qmx_cases (gmax b (nf y + i) (sq y)) (gterm b (nf y + i) (sq y)) with ⟨h, e⟩ | ⟨_, e⟩ <;> rewrite [e]
    · exact qle_antisymm (by rat_linarith) (by rat_linarith)
    · exact ih

/-- The row's weight at `y`: the maximum of the tents that can reach `y` — a finite maximum of rationals. -/
def gA (b : Nat → Bool) (y : QExpr) : QExpr := gmax b (nf y) (sq y)

theorem gA_close (b : Nat → Bool) {y y' e : QExpr} (h : qclose (sq y) (sq y') e) : qclose (gA b y) (gA b y') e := by
  have hx := gmax_stable b y (nf y')
  have hy := gmax_stable b y' (nf y)
  rewrite [add_comm' (nf y') (nf y)] at hy
  have c := lip1_gmax b (nf y + nf y') (sq y) (sq y') e h
  obtain ⟨c1, c2⟩ := c
  unfold gA qclose qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

theorem gA_nonneg (b : Nat → Bool) (y : QExpr) : qle qzero (gA b y) := gmax_nonneg b (sq y) (nf y)
theorem gA_le (b : Nat → Bool) (y : QExpr) : qle (gA b y) (qeps 2) := gmax_le b (sq y) (nf y)

theorem gmax_ge_at (b : Nat → Bool) (s : QExpr) (t : Nat) : ∀ i, qle (gterm b t s) (gmax b (t + 1 + i) s)
  | 0 => qmx_ge_r _ _
  | i + 1 => qle_trans (gmax_ge_at b s t i) (qmx_ge_l _ _)

theorem gA_ge (b : Nat → Bool) (y : QExpr) (t : Nat) : qle (gterm b t (sq y)) (gA b y) := by
  have g := gmax_ge_at b (sq y) t (nf y)
  rewrite [add_comm' (t + 1) (nf y)] at g
  have st := gmax_stable b y (t + 1)
  unfold gA
  rat_linarith

theorem gmax_none {b : Nat → Bool} (hb : ∀ n, b n = false) (s : QExpr) : ∀ N, qle (gmax b N s) qzero
  | 0 => qle_refl _
  | N + 1 => qmx_le (gmax_none hb s N) (by rewrite [gterm_f (hb N)]; exact qle_refl _)

theorem gA_none {b : Nat → Bool} (hb : ∀ n, b n = false) (y : QExpr) : qle (gA b y) qzero := gmax_none hb (sq y) (nf y)

/-- The first coordinate: pushed left by the row `α`, right by the row `β`, near the line. -/
def F1 (α β : Nat → Bool) (x y : QExpr) : QExpr := qadd (qsub x (qmul (gA α y) x)) (qmul (gA β y) (qsub qone x))
/-- The second coordinate: pulled to the line `y² = ½`. -/
def F2 (y : QExpr) : QExpr := qsub y (qmul (qeps 2) (sq y))

theorem qeps_zero_one : qEq (qeps 0) qone := qEq_refl _

-- |y² − y'²| ≤ 2δ on the unit interval.
theorem sq_close {y y' d : QExpr} (hy : inUnit y) (hy' : inUnit y') (h : qclose y y' d) :
    qclose (sq y) (sq y') (qadd d d) := by
  have a : qclose (qsub y y') qzero d := by
    obtain ⟨h1, h2⟩ := h; unfold qclose qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
  have c : qclose (qadd y y') qzero (qadd qone qone) := by
    obtain ⟨a0, a1⟩ := hy; obtain ⟨b0, b1⟩ := hy'; unfold qclose qsub; exact ⟨by rat_linarith, by rat_linarith⟩
  have m := qmul_abs_bound a c
  obtain ⟨m1, m2⟩ := m
  unfold sq qclose qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

-- A product with a small factor change: |a·u − a'·u'| ≤ M·e2 + e1 when |a| ≤ M, |a − a'| ≤ e1, |u − u'| ≤ e2, |u'| ≤ 1.
theorem prod_close {a a' u u' M e1 e2 : QExpr} (ha : qclose a qzero M) (haa : qclose a a' e1) (huu : qclose u u' e2)
    (hu : qclose u' qzero qone) : qclose (qmul a u) (qmul a' u') (qadd (qmul M e2) e1) := by
  have b1 : qclose (qsub u u') qzero e2 := by
    obtain ⟨h1, h2⟩ := huu; unfold qclose qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
  have b2 : qclose (qsub a a') qzero e1 := by
    obtain ⟨h1, h2⟩ := haa; unfold qclose qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
  obtain ⟨m1, m2⟩ := qmul_abs_bound ha b1
  obtain ⟨n1, n2⟩ := qmul_abs_bound b2 hu
  unfold qclose qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

theorem gA_small (b : Nat → Bool) (y : QExpr) : qclose (gA b y) qzero (qeps 2) := by
  have a := gA_nonneg b y; have c := gA_le b y
  unfold qclose qsub; exact ⟨by rat_linarith, by rat_linarith⟩

theorem unit_small {x : QExpr} (hx : inUnit x) : qclose x qzero qone := by
  obtain ⟨a, c⟩ := hx; unfold qclose qsub; exact ⟨by rat_linarith, by rat_linarith⟩

theorem unit_small' {x : QExpr} (hx : inUnit x) : qclose (qsub qone x) qzero qone := by
  obtain ⟨a, c⟩ := hx; unfold qclose qsub; exact ⟨by rat_linarith, by rat_linarith⟩

-- the final sums for the modulus, split off (a long rat_linarith overflows; MEASURED in RealsBrouwer2)
theorem close_mono {u v e e' : QExpr} (h : qclose u v e) (he : qle e e') : qclose u v e' := by
  obtain ⟨h1, h2⟩ := h; unfold qclose qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩

theorem close_sub_add {a a' b b' c c' e1 e2 e3 : QExpr} (ha : qclose a a' e1) (hb : qclose b b' e2)
    (hc : qclose c c' e3) : qclose (qadd (qsub a b) c) (qadd (qsub a' b') c') (qadd (qadd e1 e2) e3) := by
  obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb; obtain ⟨c1, c2⟩ := hc
  unfold qclose qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩

theorem close_sub2 {a a' b b' e1 e2 : QExpr} (ha : qclose a a' e1) (hb : qclose b b' e2) :
    qclose (qsub a b) (qsub a' b') (qadd e1 e2) := by
  obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
  unfold qclose qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩

theorem q2d_le (d : QExpr) (hd : qle qzero d) : qle (qadd (qmul (qeps 2) d) (qadd d d)) (qadd d (qadd d d)) := by
  have m := qmul_le_mul_of_nonneg (qeps_le_one 2) hd
  rat_linarith

theorem q2dd_le (d : QExpr) (hd : qle qzero d) : qle (qmul (qeps 2) (qadd d d)) (qadd d d) := by
  have h2 : qle qzero (qadd d d) := by rat_linarith
  have m := qmul_le_mul_of_nonneg (qeps_le_one 2) h2
  rat_linarith

theorem eps7 (k : Nat) : qle (qadd (qadd (qeps (k + 3)) (qadd (qeps (k + 3)) (qadd (qeps (k + 3)) (qeps (k + 3)))))
    (qadd (qeps (k + 3)) (qadd (qeps (k + 3)) (qeps (k + 3))))) (qeps k) := by
  have a := qeps_succ_add (k + 2); have b := qeps_succ_add (k + 1); have c := qeps_succ_add k
  have z := qeps_nonneg (k + 3)
  rat_linarith

theorem eps3 (k : Nat) : qle (qadd (qeps (k + 3)) (qadd (qeps (k + 3)) (qeps (k + 3)))) (qeps k) := by
  have a := qeps_succ_add (k + 2); have b := qeps_succ_add (k + 1); have c := qeps_succ_add k
  have z := qeps_nonneg (k + 3); have z1 := qeps_nonneg (k + 1)
  rat_linarith

/-- `ε_a · ε_b = ε_{a+b}`. -/
theorem qeps_mul (a b : Nat) : qEq (qmul (qeps a) (qeps b)) (qeps (a + b)) := by
  have h := pow2_add a b
  change intEq (imul (imul oneI oneI) (pow2 (a + b))) (imul oneI (imul (pow2 a) (pow2 b)))
  exact intLe_antisymm (by int_linarith) (by int_linarith)

/-- **S2.** The act for two rows: rational at rationals (a finite maximum), one modulus `ω k = k + 3`. -/
def fixAct (α β : Nat → Bool) : UCFun2 where
  f1 := F1 α β
  f2 := fun _ y => F2 y
  ω := fun k => k + 3
  hω := fun k x y x' y' hx hy hx' hy' cx cy => by
    have cs := sq_close hy hy' cy
    have pa := prod_close (gA_small α y) (gA_close α cs) cx (unit_small hx')
    have pb := prod_close (gA_small β y) (gA_close β cs)
      (by obtain ⟨c1, c2⟩ := cx; unfold qclose qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩ :
        qclose (qsub qone x) (qsub qone x') (qeps (k + 3))) (unit_small' hx')
    have q2 := qeps_le_one 2
    have hd := qeps_nonneg (k + 3)
    refine ⟨?_, ?_⟩
    · have pa' := close_mono pa (q2d_le _ hd)
      have pb' := close_mono pb (q2d_le _ hd)
      exact close_mono (close_sub_add cx pa' pb') (eps7 k)
    · have b : qclose (qsub (sq y) (sq y')) qzero (qadd (qeps (k + 3)) (qeps (k + 3))) := by
        obtain ⟨h1, h2⟩ := cs; unfold qclose qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
      have z2 : qclose (qeps 2) qzero (qeps 2) := by
        have z := qeps_nonneg 2; unfold qclose qsub; exact ⟨by rat_linarith, by rat_linarith⟩
      have hs : qclose (qmul (qeps 2) (sq y)) (qmul (qeps 2) (sq y')) (qmul (qeps 2) (qadd (qeps (k + 3)) (qeps (k + 3)))) := by
        obtain ⟨m1, m2⟩ := qmul_abs_bound z2 b
        unfold qclose qsub at *
        exact ⟨by rat_linarith, by rat_linarith⟩
      have hs' := close_mono hs (q2dd_le _ hd)
      exact close_mono (close_sub2 cy hs') (eps3 k)

/-- The act maps the square into the square. -/
theorem fixAct_maps (α β : Nat → Bool) (x y : QExpr) (hx : inUnit x) (hy : inUnit y) :
    inUnit (F1 α β x y) ∧ inUnit (F2 y) := by
  obtain ⟨x0, x1⟩ := hx; obtain ⟨y0, y1⟩ := hy
  have a0 := gA_nonneg α y; have a1 := gA_le α y; have b0 := gA_nonneg β y; have b1 := gA_le β y
  have q2 := qeps_le_one 2
  have h1x : qle qzero (qsub qone x) := by unfold qsub; rat_linarith
  have m1 := qmul_le_mul_of_nonneg a1 x0
  have m2 := qmul_nonneg a0 x0
  have m3 := qmul_le_mul_of_nonneg b1 h1x
  have m4 := qmul_nonneg b0 h1x
  have m5 := qmul_le_mul_of_nonneg q2 x0
  have m6 := qmul_le_mul_of_nonneg q2 h1x
  have yy := qmul_le_mul_of_nonneg y1 y0
  have y2 := qmul_nonneg y0 y0
  have h1y : qle qzero (qsub qone y) := by unfold qsub; rat_linarith
  have sqq := qmul_nonneg h1y h1y
  have e1 := qeps_succ_add 1; have e2 := qeps_succ_add 0; have e3 := qeps_succ_add 2
  have z3 := qeps_nonneg 3
  have m7 := qmul_le_mul_of_nonneg (qeps_nonneg 2) y2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold F1 qsub at *; rat_linarith
  · unfold F1 qsub at *; rat_linarith
  · have m8 := qmul_le_mul_of_nonneg yy (qeps_nonneg 2)
    have m11 := qmul_le_mul_of_nonneg q2 y0
    have e21 := qeps_mul 2 1
    unfold F2 sq qsub at *; rat_linarith
  · have m10 : qle qzero (qmul (qeps 2) (qmul (qsub qone y) (qsub qone y))) := qmul_nonneg (qeps_nonneg 2) sqq
    have e21 := qeps_mul 2 1
    have e0 := qeps_zero_one
    have z1 := qeps_nonneg 1
    have hc : qle qzero (qsub qone (qadd (qeps 2) (qeps 2))) := by unfold qsub; rat_linarith
    have H := qmul_le_mul_of_nonneg y1 hc
    unfold F2 sq qsub at *; rat_linarith

-- ============================================================
-- §4. The cost: an exact fixed point decides which row is empty
-- ============================================================

/-- A real point of the square whose approximants' displacement tends to 0 (an exact fixed point gives one). -/
def IsFix2 (F : UCFun2) (c1 c2 : RExpr) : Prop :=
  (∀ n, inUnit (c1.seq n) ∧ inUnit (c2.seq n)) ∧
  ∀ k, ∃ N, ∀ n, N ≤ n →
    qclose (F.f1 (c1.seq n) (c2.seq n)) (c1.seq n) (qeps k) ∧ qclose (F.f2 (c1.seq n) (c2.seq n)) (c2.seq n) (qeps k)

/-- **P_fix**: every 2D act mapping the square into itself has an exact fixed point (in the displacement form). -/
def PFix2 : Prop :=
  ∀ F : UCFun2, (∀ x y, inUnit x → inUnit y → inUnit (F.f1 x y) ∧ inUnit (F.f2 x y)) → ∃ c1 c2 : RExpr, IsFix2 F c1 c2

-- y almost fixed by F2: |s(y)| ≤ 4·ε_{t+6} = ε_{t+4}.
theorem sq_small {y : QExpr} {t : Nat} (h : qclose (F2 y) y (qeps (t + 6))) : qclose (sq y) qzero (qeps (t + 4)) := by
  have e1 := qeps_succ_add (t + 5); have e2 := qeps_succ_add (t + 4)
  have c4 : qEq (qmul (qeps 2) (qadd (qadd qone qone) (qadd qone qone))) qone := by
    have a := qeps_succ_add 1; have b := qeps_succ_add 0; have z := qeps_zero_one
    have m : qEq (qmul (qeps 2) (qadd (qadd qone qone) (qadd qone qone)))
        (qadd (qadd (qeps 2) (qeps 2)) (qadd (qeps 2) (qeps 2))) := by rat_ring
    exact qle_antisymm (by rat_linarith) (by rat_linarith)
  have K := qmul_respects c4 (qEq_refl (sq y))
  obtain ⟨h1, h2⟩ := h
  unfold F2 qclose qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

-- the tent of the firing place is at least ε_{t+3} there.
theorem fire_ge {b : Nat → Bool} {t : Nat} (hb : b t = true) {y : QExpr} (hs : qclose (sq y) qzero (qeps (t + 4))) :
    qle (qeps (t + 3)) (gA b y) := by
  have g := gt_ge t hs
  have a := gA_ge b y t
  rewrite [gterm_t hb] at a
  have e1 := qeps_succ_add (t + 2); have e2 := qeps_succ_add (t + 3)
  have z := qeps_nonneg (t + 4)
  unfold qsub at g
  rat_linarith

theorem eps_contra {t : Nat} (h : qle (qeps (t + 5)) (qeps (t + 6))) : False := by
  have e := qeps_succ_add (t + 5)
  have hle : qle (qeps (t + 6)) qzero := by rat_linarith
  exact (qlt_iff_le_not_le.mp (qeps_pos (t + 6))).2 hle

theorem eps_t5 (t : Nat) : qEq (qmul (qeps (t + 3)) (qeps 2)) (qeps (t + 5)) := qeps_mul (t + 3) 2

/-- **The right push**: `β` fires at `t`, `α` never, the point is left of `½ + ε₄` — then it cannot be nearly fixed. -/
theorem cost_right {α β : Nat → Bool} {t : Nat} (hα : ∀ m, α m = false) (hb : β t = true) {x y : QExpr}
    (hx : inUnit x) (hx2 : qle x (qadd (qeps 1) (qeps 4)))
    (h1 : qclose (F1 α β x y) x (qeps (t + 6))) (h2 : qclose (F2 y) y (qeps (t + 6))) : False := by
  obtain ⟨x0, x1⟩ := hx
  have hg := fire_ge hb (sq_small h2)
  have a0 := gA_nonneg α y; have a1 := gA_none hα y
  have p1 := qmul_le_mul_of_nonneg a1 x0
  have p2 := qmul_nonneg a0 x0
  have h1x : qle (qeps 2) (qsub qone x) := by
    have e1 := qeps_succ_add 0; have e2 := qeps_succ_add 1; have e3 := qeps_succ_add 2; have e4 := qeps_succ_add 3
    have z := qeps_zero_one; have z4 := qeps_nonneg 4
    unfold qsub; rat_linarith
  have h1x0 : qle qzero (qsub qone x) := qle_trans (qeps_nonneg 2) h1x
  have p3 := qmul_le_mul_of_nonneg hg h1x0
  have p4 := qmul_le_mul_of_nonneg h1x (qeps_nonneg (t + 3))
  have e5 := eps_t5 t
  have lo : qle (qeps (t + 5)) (qsub (F1 α β x y) x) := by
    unfold F1 qsub at *; rat_linarith
  obtain ⟨c1, _⟩ := h1
  exact eps_contra (qle_trans lo c1)

/-- **The left push**: `α` fires at `t`, `β` never, the point is right of `½ − ε₄`. -/
theorem cost_left {α β : Nat → Bool} {t : Nat} (ha : α t = true) (hβ : ∀ m, β m = false) {x y : QExpr}
    (hx : inUnit x) (hx2 : qle (qsub (qeps 1) (qeps 4)) x)
    (h1 : qclose (F1 α β x y) x (qeps (t + 6))) (h2 : qclose (F2 y) y (qeps (t + 6))) : False := by
  obtain ⟨x0, x1⟩ := hx
  have hg := fire_ge ha (sq_small h2)
  have b0 := gA_nonneg β y; have b1 := gA_none hβ y
  have h1x0 : qle qzero (qsub qone x) := by unfold qsub; rat_linarith
  have p1 := qmul_le_mul_of_nonneg b1 h1x0
  have p2 := qmul_nonneg b0 h1x0
  have hxq : qle (qeps 2) x := by
    have e2 := qeps_succ_add 1; have e3 := qeps_succ_add 2; have e4 := qeps_succ_add 3
    have z4 := qeps_nonneg 4
    unfold qsub at hx2; rat_linarith
  have p3 := qmul_le_mul_of_nonneg hg x0
  have p4 := qmul_le_mul_of_nonneg hxq (qeps_nonneg (t + 3))
  have e5 := eps_t5 t
  have hi : qle (qsub (F1 α β x y) x) (qneg (qeps (t + 5))) := by
    unfold F1 qsub at *; rat_linarith
  obtain ⟨_, c2⟩ := h1
  have h : qle (qeps (t + 5)) (qeps (t + 6)) := by unfold qsub at *; rat_linarith
  exact eps_contra h

/-- **S3. The exact fixed point on the square costs LLPO.** -/
theorem llpo_of_fix2 (H : PFix2) : LLPO := by
  intro α β hab
  obtain ⟨c1, c2, hu, hfix⟩ := H (fixAct α β) (fun x y hx hy => fixAct_maps α β x y hx hy)
  obtain ⟨N0, hN0⟩ := c1.cauchy 4
  cases qle.decidable (c1.seq N0) (qeps 1) with
  | isTrue hle =>
    refine Or.inr fun t => ?_
    cases hb : β t with
    | false => rfl
    | true =>
      exfalso
      have hα : ∀ m, α m = false := fun m => by
        cases ha : α m with
        | false => rfl
        | true => exact (hab m t ha hb).elim
      obtain ⟨N, hN⟩ := hfix (t + 6)
      obtain ⟨f1c, f2c⟩ := hN (N + N0) (Nat.le_add_right N N0)
      obtain ⟨c, _⟩ := hN0 (N + N0) N0 (Nat.le_add_left N0 N) (Nat.le_refl N0)
      have hx2 : qle (c1.seq (N + N0)) (qadd (qeps 1) (qeps 4)) := by unfold qsub at c; rat_linarith
      exact cost_right hα hb (hu (N + N0)).1 hx2 f1c f2c
  | isFalse hle =>
    refine Or.inl fun t => ?_
    cases ha : α t with
    | false => rfl
    | true =>
      exfalso
      have hβ : ∀ m, β m = false := fun m => by
        cases hb : β m with
        | false => rfl
        | true => exact (hab t m ha hb).elim
      have hge := nle_flip hle
      obtain ⟨N, hN⟩ := hfix (t + 6)
      obtain ⟨f1c, f2c⟩ := hN (N + N0) (Nat.le_add_right N N0)
      obtain ⟨_, c⟩ := hN0 (N + N0) N0 (Nat.le_add_left N0 N) (Nat.le_refl N0)
      have hx2 : qle (qsub (qeps 1) (qeps 4)) (c1.seq (N + N0)) := by unfold qsub at *; rat_linarith
      exact cost_left ha hβ (hu (N + N0)).1 hx2 f1c f2c

-- ── §5. The act on REAL points, and the cost for the equation F(c) = c (addendum 51) ───────────────────────────

namespace UCFun2

variable (F : UCFun2)

/-- One `N` for two reals: past it both are within `ε_k` of themselves. -/
theorem cauchy2 (c1 c2 : RExpr) (k : Nat) : ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
    qclose (c1.seq m) (c1.seq n) (qeps k) ∧ qclose (c2.seq m) (c2.seq n) (qeps k) :=
  (c1.cauchy k).elim fun N1 h1 => (c2.cauchy k).elim fun N2 h2 =>
    ⟨N1 + N2, fun m n hm hn =>
      ⟨h1 m n (Nat.le_trans (Nat.le_add_right N1 N2) hm) (Nat.le_trans (Nat.le_add_right N1 N2) hn),
       h2 m n (Nat.le_trans (Nat.le_add_left N2 N1) hm) (Nat.le_trans (Nat.le_add_left N2 N1) hn)⟩⟩

/-- The first component of `F` at a real point of the square. -/
def on1 (c1 c2 : RExpr) (hu : ∀ n, inUnit (c1.seq n) ∧ inUnit (c2.seq n)) : RExpr where
  seq := fun n => F.f1 (c1.seq n) (c2.seq n)
  cauchy := fun k => (cauchy2 c1 c2 (F.ω k)).elim fun N hN =>
    ⟨N, fun m n hm hn => (F.hω k _ _ _ _ (hu m).1 (hu m).2 (hu n).1 (hu n).2 (hN m n hm hn).1 (hN m n hm hn).2).1⟩

/-- The second component of `F` at a real point of the square. -/
def on2 (c1 c2 : RExpr) (hu : ∀ n, inUnit (c1.seq n) ∧ inUnit (c2.seq n)) : RExpr where
  seq := fun n => F.f2 (c1.seq n) (c2.seq n)
  cauchy := fun k => (cauchy2 c1 c2 (F.ω k)).elim fun N hN =>
    ⟨N, fun m n hm hn => (F.hω k _ _ _ _ (hu m).1 (hu m).2 (hu n).1 (hu n).2 (hN m n hm hn).1 (hN m n hm hn).2).2⟩

/-- Two pairs of reals, eventually close componentwise, at one `N`. -/
theorem rEq2 {c1 c2 d1 d2 : RExpr} (h1 : rEq c1 d1) (h2 : rEq c2 d2) (k : Nat) : ∃ N : Nat, ∀ n : Nat, N ≤ n →
    qclose (c1.seq n) (d1.seq n) (qeps k) ∧ qclose (c2.seq n) (d2.seq n) (qeps k) :=
  (h1 k).elim fun N1 g1 => (h2 k).elim fun N2 g2 =>
    ⟨N1 + N2, fun n hn => ⟨g1 n (Nat.le_trans (Nat.le_add_right N1 N2) hn), g2 n (Nat.le_trans (Nat.le_add_left N2 N1) hn)⟩⟩

/-- **R2.** `F` on reals is well defined: equal real points give equal values, in both components. -/
theorem on_respects {c1 c2 d1 d2 : RExpr} (hc : ∀ n, inUnit (c1.seq n) ∧ inUnit (c2.seq n))
    (hd : ∀ n, inUnit (d1.seq n) ∧ inUnit (d2.seq n)) (h1 : rEq c1 d1) (h2 : rEq c2 d2) :
    rEq (F.on1 c1 c2 hc) (F.on1 d1 d2 hd) ∧ rEq (F.on2 c1 c2 hc) (F.on2 d1 d2 hd) :=
  ⟨fun k => (rEq2 h1 h2 (F.ω k)).elim fun N hN =>
      ⟨N, fun n hn => (F.hω k _ _ _ _ (hc n).1 (hc n).2 (hd n).1 (hd n).2 (hN n hn).1 (hN n hn).2).1⟩,
   fun k => (rEq2 h1 h2 (F.ω k)).elim fun N hN =>
      ⟨N, fun n hn => (F.hω k _ _ _ _ (hc n).1 (hc n).2 (hd n).1 (hd n).2 (hN n hn).1 (hN n hn).2).2⟩⟩

/-- `F(c) = c` as reals, at a real point of the square. -/
def FixR (c1 c2 : RExpr) : Prop :=
  ∃ hu : (∀ n, inUnit (c1.seq n) ∧ inUnit (c2.seq n)), rEq (F.on1 c1 c2 hu) c1 ∧ rEq (F.on2 c1 c2 hu) c2

/-- **R3.** The displacement form of addendum 50 IS the equation `F(c) = c` on reals. -/
theorem isFix2_iff_fixR (c1 c2 : RExpr) : IsFix2 F c1 c2 ↔ F.FixR c1 c2 :=
  ⟨fun ⟨hu, h⟩ => ⟨hu, fun k => (h k).elim fun N hN => ⟨N, fun n hn => (hN n hn).1⟩,
                        fun k => (h k).elim fun N hN => ⟨N, fun n hn => (hN n hn).2⟩⟩,
   fun ⟨hu, h1, h2⟩ => ⟨hu, fun k => rEq2 h1 h2 k⟩⟩

/-- The equation is a property of the real point: it passes to every equal real point of the square. -/
theorem fixR_respects {c1 c2 d1 d2 : RExpr} (hd : ∀ n, inUnit (d1.seq n) ∧ inUnit (d2.seq n))
    (h1 : rEq c1 d1) (h2 : rEq c2 d2) (h : F.FixR c1 c2) : F.FixR d1 d2 := by
  obtain ⟨hc, e1, e2⟩ := h
  obtain ⟨r1, r2⟩ := F.on_respects hc hd h1 h2
  exact ⟨hd, rEq_trans (rEq_symm r1) (rEq_trans e1 h1), rEq_trans (rEq_symm r2) (rEq_trans e2 h2)⟩

end UCFun2

/-- P_fix for the equation: every 2D act mapping the square into itself has a real point with `F(c) = c`. -/
def PFixR : Prop :=
  ∀ F : UCFun2, (∀ x y, inUnit x → inUnit y → inUnit (F.f1 x y) ∧ inUnit (F.f2 x y)) → ∃ c1 c2 : RExpr, F.FixR c1 c2

/-- **R4. The exact fixed point on the square — as the equation `F(c) = c` on reals — costs LLPO.** -/
theorem llpo_of_fixR (H : PFixR) : LLPO :=
  llpo_of_fix2 fun F hF => (H F hF).elim fun c1 h => h.elim fun c2 hc =>
    ⟨c1, c2, (UCFun2.isFix2_iff_fixR F c1 c2).2 hc⟩

end VR.Numbers

#print axioms VR.Numbers.v_parity
#print axioms VR.Numbers.v_even_ne_odd
#print axioms VR.Numbers.v_dbl_inj
#print axioms VR.Numbers.sq2_descent
#print axioms VR.Numbers.int_two_sq_ne
#print axioms VR.Numbers.sq_half_num
#print axioms VR.Numbers.sq_half_gap
#print axioms VR.Numbers.gt_zero_past
#print axioms VR.Numbers.gmax_stable
#print axioms VR.Numbers.gA_close
#print axioms VR.Numbers.gA_ge
#print axioms VR.Numbers.fixAct
#print axioms VR.Numbers.fixAct_maps
#print axioms VR.Numbers.cost_right
#print axioms VR.Numbers.cost_left
#print axioms VR.Numbers.llpo_of_fix2
#print axioms VR.Numbers.UCFun2.on1
#print axioms VR.Numbers.UCFun2.on2
#print axioms VR.Numbers.UCFun2.on_respects
#print axioms VR.Numbers.UCFun2.isFix2_iff_fixR
#print axioms VR.Numbers.UCFun2.fixR_respects
#print axioms VR.Numbers.llpo_of_fixR
