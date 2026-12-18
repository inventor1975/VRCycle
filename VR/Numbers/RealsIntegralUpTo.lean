-- VRCycle/Numbers/RealsIntegralUpTo.lean
-- The integral over [0,x], x rational in [0,1] (the curator, 2026-12-16 20:33: «да»).
--
-- Same acts (`UCFun`), the SAME global dyadic grid on [0,1] as `RealsIntegral`; each cell `[a, a + ε_d]` is clipped
-- at `x`: its weight is `clip(x − a, 0, ε_d)` (`wcl`).  So `∫₀^y − ∫₀^x` is a sum over the cells that meet `[x,y]` —
-- the road to the fundamental theorem without a partition-independence lemma.
--   * for every rational `x` the clipped sums are Cauchy with modulus `ω`: a real `∫₀^x f`        (`upTo`)
--   * `∫₀^1 f = ∫f` and `∫₀^0 f = 0`                                                              (`upTo_one`, `upTo_zero`)
--   * `lo ≤ f ≤ hi` on [0,1], `0 ≤ x ≤ 1` ⇒ `lo·x ≤ ∫₀^x f ≤ hi·x`; the constant `c` gives `c·x`   (`upTo_bounds`, `upTo_const`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 12, commit e5ef210):
-- additivity in `x`, the fundamental theorem — OPEN here.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsIntegralLaws

namespace VR.Numbers

open VR

set_option genInjectivity false

/-- The part of `[a, a + e]` left of `x`: `clip(x − a, 0, e)` (two decisions). -/
def wcl (a e x : QExpr) : QExpr :=
  match qle.decidable x a with
  | isTrue _ => qzero
  | isFalse _ =>
    match qle.decidable (qadd a e) x with
    | isTrue _ => e
    | isFalse _ => qsub x a

theorem not_le_flip {x y : QExpr} (h : ¬ qle x y) : qle y x := (qle_total x y).elim (fun h' => (h h').elim) id

theorem wcl_cases (a e x : QExpr) :
    (qle x a ∧ qEq (wcl a e x) qzero) ∨ (qle a x ∧ qle (qadd a e) x ∧ qEq (wcl a e x) e) ∨
    (qle a x ∧ qle x (qadd a e) ∧ qEq (wcl a e x) (qsub x a)) := by
  unfold wcl
  cases qle.decidable x a with
  | isTrue h => exact Or.inl ⟨h, qEq_refl _⟩
  | isFalse h =>
    cases qle.decidable (qadd a e) x with
    | isTrue h2 => exact Or.inr (Or.inl ⟨not_le_flip h, h2, qEq_refl _⟩)
    | isFalse h2 => exact Or.inr (Or.inr ⟨not_le_flip h, not_le_flip h2, qEq_refl _⟩)

theorem wcl_nonneg (a e x : QExpr) (he : qle qzero e) : qle qzero (wcl a e x) := by
  have s : qEq (qsub x a) (qadd x (qneg a)) := by unfold qsub; rat_ring
  rcases wcl_cases a e x with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rat_linarith

theorem wcl_le (a e x : QExpr) (he : qle qzero e) : qle (wcl a e x) e := by
  have s : qEq (qsub x a) (qadd x (qneg a)) := by unfold qsub; rat_ring
  rcases wcl_cases a e x with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rat_linarith

theorem wcl_left {a e x : QExpr} (he : qle qzero e) (h : qle x a) : qEq (wcl a e x) qzero := by
  have s : qEq (qsub x a) (qadd x (qneg a)) := by unfold qsub; rat_ring
  rcases wcl_cases a e x with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  exact qle_antisymm (by rat_linarith) (by rat_linarith)

theorem wcl_full {a e x : QExpr} (he : qle qzero e) (h : qle (qadd a e) x) : qEq (wcl a e x) e := by
  have s : qEq (qsub x a) (qadd x (qneg a)) := by unfold qsub; rat_ring
  rcases wcl_cases a e x with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  exact qle_antisymm (by rat_linarith) (by rat_linarith)

theorem wcl_mid {a e x : QExpr} (h1 : qle a x) (h2 : qle x (qadd a e)) : qEq (wcl a e x) (qsub x a) := by
  have s : qEq (qsub x a) (qadd x (qneg a)) := by unfold qsub; rat_ring
  rcases wcl_cases a e x with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;>
  exact qle_antisymm (by rat_linarith) (by rat_linarith)

/-- **The clipped weight splits over the two halves.** -/
theorem wcl_add (a e' e x : QExpr) (h0 : qle qzero e') (hd : qEq (qadd e' e') e) :
    qEq (wcl a e x) (qadd (wcl a e' x) (wcl (qadd a e') e' x)) := by
  have he : qle qzero e := by rat_linarith
  have s1 : qEq (qsub x a) (qadd x (qneg a)) := by unfold qsub; rat_ring
  have s2 : qEq (qsub x (qadd a e')) (qadd x (qneg (qadd a e'))) := by unfold qsub; rat_ring
  rcases qle_total x (qadd a e') with hA | hB
  · have r := wcl_left (a := qadd a e') h0 hA
    rcases qle_total x a with h1 | h2
    · have w := wcl_left (e := e) he h1
      have w1 := wcl_left (e := e') h0 h1
      exact qle_antisymm (by rat_linarith) (by rat_linarith)
    · have w := wcl_mid (e := e) h2 (by rat_linarith)
      have w1 := wcl_mid (e := e') h2 hA
      exact qle_antisymm (by rat_linarith) (by rat_linarith)
  · have w1 := wcl_full (a := a) (x := x) h0 hB
    rcases qle_total x (qadd a e) with h1 | h2
    · have w := wcl_mid (e := e) (a := a) (x := x) (by rat_linarith) h1
      have r := wcl_mid (a := qadd a e') (e := e') (x := x) hB (by rat_linarith)
      exact qle_antisymm (by rat_linarith) (by rat_linarith)
    · have w := wcl_full (a := a) (x := x) he h2
      have r := wcl_full (a := qadd a e') (e := e') (x := x) h0 (by rat_linarith)
      exact qle_antisymm (by rat_linarith) (by rat_linarith)

namespace UCFun

/-- The weight of the cell `[a, a + ε_d]` left of `x`. -/
def W (x a : QExpr) (d : Nat) : QExpr := wcl a (qeps d) x

theorem W_add (x a : QExpr) (d : Nat) : qEq (W x a d) (qadd (W x a (d + 1)) (W x (qadd a (qeps (d + 1))) (d + 1))) :=
  wcl_add a (qeps (d + 1)) (qeps d) x (qeps_nonneg _) (qeps_succ_add d)

/-- The clipped Riemann sum of `f` over the dyadic tree of depth `n` on `[a, a + ε_d]`, left of `x`. -/
def I (F : UCFun) (x a : QExpr) (d : Nat) : Nat → QExpr
  | 0 => qmul (F.f a) (W x a d)
  | n + 1 => qadd (F.I x a (d + 1) n) (F.I x (qadd a (qeps (d + 1))) (d + 1) n)

/-- `c·W` splits like `W`. -/
theorem cW_split (c x a : QExpr) (d : Nat) :
    qEq (qmul c (W x a d)) (qadd (qmul c (W x a (d + 1))) (qmul c (W x (qadd a (qeps (d + 1))) (d + 1)))) := by
  have h := qmul_respects (qEq_refl c) (W_add x a d)
  have r : qEq (qmul c (qadd (W x a (d + 1)) (W x (qadd a (qeps (d + 1))) (d + 1))))
      (qadd (qmul c (W x a (d + 1))) (qmul c (W x (qadd a (qeps (d + 1))) (d + 1)))) := by rat_ring
  exact qEq_trans h r

/-- **A band on the box bounds every clipped sum**: `lo·W ≤ I ≤ hi·W`. -/
theorem bandC (F : UCFun) (x : QExpr) (m : Nat) : ∀ (a : QExpr) (d : Nat) (lo hi : QExpr),
    (∀ p, In p a d → qle lo (F.f p) ∧ qle (F.f p) hi) →
    qle (qmul lo (W x a d)) (F.I x a d m) ∧ qle (F.I x a d m) (qmul hi (W x a d)) := by
  induction m with
  | zero =>
    intro a d lo hi h
    obtain ⟨h1, h2⟩ := h a (in_lo a d)
    have w := wcl_nonneg a (qeps d) x (qeps_nonneg d)
    exact ⟨qmul_le_mul_of_nonneg h1 w, qmul_le_mul_of_nonneg h2 w⟩
  | succ m ih =>
    intro a d lo hi h
    obtain ⟨l1, l2⟩ := ih a (d + 1) lo hi fun p hp => h p (in_left hp)
    obtain ⟨r1, r2⟩ := ih (qadd a (qeps (d + 1))) (d + 1) lo hi fun p hp => h p (in_right hp)
    have e1 := cW_split lo x a d
    have e2 := cW_split hi x a d
    change qle (qmul lo (W x a d)) (qadd (F.I x a (d + 1) m) (F.I x (qadd a (qeps (d + 1))) (d + 1) m)) ∧
      qle (qadd (F.I x a (d + 1) m) (F.I x (qadd a (qeps (d + 1))) (d + 1) m)) (qmul hi (W x a d))
    exact ⟨by rat_linarith, by rat_linarith⟩

/-- **Refining moves the clipped sum by at most `ε_k·W`**, once the mesh is below the modulus. -/
theorem refineC (F : UCFun) (x : QExpr) (n : Nat) : ∀ (m : Nat) (a : QExpr) (d k : Nat), n ≤ m → Box a d →
    F.ω k ≤ d + n →
    qle (F.I x a d m) (qadd (F.I x a d n) (qmul (qeps k) (W x a d))) ∧
    qle (F.I x a d n) (qadd (F.I x a d m) (qmul (qeps k) (W x a d))) := by
  induction n with
  | zero =>
    intro m a d k _ hb hk
    have hk' : F.ω k ≤ d := hk
    obtain ⟨b1, b2⟩ := F.bandC x m a d (qsub (F.f a) (qeps k)) (qadd (F.f a) (qeps k)) (F.flat k a d hb hk')
    have e1 : qEq (qmul (qsub (F.f a) (qeps k)) (W x a d))
        (qadd (qmul (F.f a) (W x a d)) (qneg (qmul (qeps k) (W x a d)))) := by unfold qsub; rat_ring
    have e2 : qEq (qmul (qadd (F.f a) (qeps k)) (W x a d))
        (qadd (qmul (F.f a) (W x a d)) (qmul (qeps k) (W x a d))) := by rat_ring
    change qle (F.I x a d m) (qadd (qmul (F.f a) (W x a d)) (qmul (qeps k) (W x a d))) ∧
      qle (qmul (F.f a) (W x a d)) (qadd (F.I x a d m) (qmul (qeps k) (W x a d)))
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
      have e := cW_split (qeps k) x a d
      change qle (qadd (F.I x a (d + 1) m) (F.I x (qadd a (qeps (d + 1))) (d + 1) m))
          (qadd (qadd (F.I x a (d + 1) n) (F.I x (qadd a (qeps (d + 1))) (d + 1) n)) (qmul (qeps k) (W x a d))) ∧
        qle (qadd (F.I x a (d + 1) n) (F.I x (qadd a (qeps (d + 1))) (d + 1) n))
          (qadd (qadd (F.I x a (d + 1) m) (F.I x (qadd a (qeps (d + 1))) (d + 1) m)) (qmul (qeps k) (W x a d)))
      exact ⟨by rat_linarith, by rat_linarith⟩

theorem small_W (x : QExpr) (k : Nat) : qle (qmul (qeps k) (W x qzero 0)) (qeps k) := by
  have w1 := wcl_le qzero (qeps 0) x (qeps_nonneg 0)
  have e0 : qEq (qeps 0) qone := qeps_zero
  have w1' : qle (W x qzero 0) qone := by unfold W; rat_linarith
  have h := qmul_le_mul_of_nonneg w1' (qeps_nonneg k)
  have r1 : qEq (qmul (W x qzero 0) (qeps k)) (qmul (qeps k) (W x qzero 0)) := by rat_ring
  have r2 : qEq (qmul qone (qeps k)) (qeps k) := by rat_ring
  rat_linarith

/-- The clipped sums at `x` are Cauchy with modulus `F.ω k` — the same modulus for every rational `x`. -/
theorem upTo_cauchy (F : UCFun) (x : QExpr) (k m n : Nat) (hm : F.ω k ≤ m) (hn : F.ω k ≤ n) :
    qclose (F.I x qzero 0 m) (F.I x qzero 0 n) (qeps k) := by
  have hm' : F.ω k ≤ 0 + m := by rw [zero_add']; exact hm
  have hn' : F.ω k ≤ 0 + n := by rw [zero_add']; exact hn
  have sm := small_W x k
  have hs : qEq (qsub (F.I x qzero 0 m) (F.I x qzero 0 n)) (qadd (F.I x qzero 0 m) (qneg (F.I x qzero 0 n))) := by
    unfold qsub; rat_ring
  rcases Nat.le_total m n with h | h
  · obtain ⟨a1, a2⟩ := F.refineC x m n qzero 0 k h box0 hm'
    exact ⟨by rat_linarith, by rat_linarith⟩
  · obtain ⟨a1, a2⟩ := F.refineC x n m qzero 0 k h box0 hn'
    exact ⟨by rat_linarith, by rat_linarith⟩

/-- **`∫₀^x f`, one act**: the limit of the clipped sums. -/
def upTo (F : UCFun) (x : QExpr) : RExpr :=
  ⟨fun n => F.I x qzero 0 n, fun k => ⟨F.ω k, fun m n hm hn => upTo_cauchy F x k m n hm hn⟩⟩

/-- Inside [0,1] a cell is whole left of 1. -/
theorem W_one {a : QExpr} {d : Nat} (hb : Box a d) : qEq (W qone a d) (qeps d) := by
  obtain ⟨b1, b2⟩ := hb
  have p := qeps_nonneg d
  have s : qEq (qsub qone a) (qadd qone (qneg a)) := by unfold qsub; rat_ring
  unfold W
  rcases wcl_cases a (qeps d) qone with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  exact qle_antisymm (by rat_linarith) (by rat_linarith)

/-- Inside [0,1] no cell lies left of 0. -/
theorem W_zero {a : QExpr} {d : Nat} (hb : Box a d) : qEq (W qzero a d) qzero := by
  obtain ⟨b1, b2⟩ := hb
  have p := qeps_nonneg d
  have s : qEq (qsub qzero a) (qadd qzero (qneg a)) := by unfold qsub; rat_ring
  unfold W
  rcases wcl_cases a (qeps d) qzero with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  exact qle_antisymm (by rat_linarith) (by rat_linarith)

theorem I_one (F : UCFun) (n : Nat) : ∀ (a : QExpr) (d : Nat), Box a d → qEq (F.I qone a d n) (F.R a d n) := by
  induction n with
  | zero => intro a d hb; exact qmul_respects (qEq_refl _) (W_one hb)
  | succ n ih =>
    intro a d hb
    exact qadd_respects (ih a (d + 1) (box_left hb)) (ih (qadd a (qeps (d + 1))) (d + 1) (box_right hb))

theorem I_zero (F : UCFun) (n : Nat) : ∀ (a : QExpr) (d : Nat), Box a d → qEq (F.I qzero a d n) qzero := by
  induction n with
  | zero =>
    intro a d hb
    have h := qmul_respects (qEq_refl (F.f a)) (W_zero hb)
    have r : qEq (qmul (F.f a) qzero) qzero := by rat_ring
    exact qEq_trans h r
  | succ n ih =>
    intro a d hb
    have h := qadd_respects (ih a (d + 1) (box_left hb)) (ih (qadd a (qeps (d + 1))) (d + 1) (box_right hb))
    have r : qEq (qadd qzero qzero) qzero := by rat_ring
    exact qEq_trans h r

/-- **`∫₀^1 f = ∫f`.** -/
theorem upTo_one (F : UCFun) : rEq (F.upTo qone) F.integral := rEq_of_seq fun n => F.I_one n qzero 0 box0

/-- **`∫₀^0 f = 0`.** -/
theorem upTo_zero (F : UCFun) : rEq (F.upTo qzero) rzero := rEq_of_seq fun n => F.I_zero n qzero 0 box0

theorem W_top {x : QExpr} (hx : inUnit x) : qEq (W x qzero 0) x := by
  obtain ⟨x1, x2⟩ := hx
  have e0 : qEq (qeps 0) qone := qeps_zero
  have s : qEq (qsub x qzero) (qadd x (qneg qzero)) := by unfold qsub; rat_ring
  unfold W
  rcases wcl_cases qzero (qeps 0) x with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  exact qle_antisymm (by rat_linarith) (by rat_linarith)

/-- **Bounds**: `lo ≤ f ≤ hi` on [0,1] and `x ∈ [0,1]` put every clipped sum in `[lo·x, hi·x]`. -/
theorem upTo_bounds (F : UCFun) (x lo hi : QExpr) (hx : inUnit x)
    (h : ∀ p, inUnit p → qle lo (F.f p) ∧ qle (F.f p) hi) (n : Nat) :
    qle (qmul lo x) ((F.upTo x).seq n) ∧ qle ((F.upTo x).seq n) (qmul hi x) := by
  obtain ⟨b1, b2⟩ := F.bandC x n qzero 0 lo hi fun p hp => h p (in_unit box0 hp)
  have e1 := qmul_respects (qEq_refl lo) (W_top hx)
  have e2 := qmul_respects (qEq_refl hi) (W_top hx)
  change qle (qmul lo x) (F.I x qzero 0 n) ∧ qle (F.I x qzero 0 n) (qmul hi x)
  exact ⟨by rat_linarith, by rat_linarith⟩

end UCFun

/-- **Non-vacuity**: every clipped sum of the constant `c` up to `x ∈ [0,1]` is `c·x`. -/
theorem upTo_const (c x : QExpr) (hx : inUnit x) (n : Nat) :
    qle (qmul c x) (((constF c).upTo x).seq n) ∧ qle (((constF c).upTo x).seq n) (qmul c x) :=
  (constF c).upTo_bounds x c c hx (fun _ _ => ⟨qle_refl c, qle_refl c⟩) n

end VR.Numbers

#print axioms VR.Numbers.wcl_add
#print axioms VR.Numbers.UCFun.bandC
#print axioms VR.Numbers.UCFun.refineC
#print axioms VR.Numbers.UCFun.upTo_cauchy
#print axioms VR.Numbers.UCFun.upTo
#print axioms VR.Numbers.UCFun.upTo_one
#print axioms VR.Numbers.UCFun.upTo_zero
#print axioms VR.Numbers.UCFun.upTo_bounds
#print axioms VR.Numbers.upTo_const
