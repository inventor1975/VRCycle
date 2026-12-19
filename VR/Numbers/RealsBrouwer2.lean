-- VRCycle/Numbers/RealsBrouwer2.lean
-- Brouwer on the SQUARE, approximately, by Sperner (2026-12-19, the curator's «да»; stage S2 of addendum 49).
--
-- A 2D act is two rational functions `f1, f2` of a rational point with one modulus of uniform continuity on [0,1]²
-- (`UCFun2`). If it maps the rational points of the square into the square, then for every `k` the rational point
-- `afp k` of the square satisfies `|f1 − x| ≤ ε_k`, `|f2 − y| ≤ ε_k` — COMPUTED by the search of `Sperner`.
--   * shrink: `f' = f − ε_s·f + ε_{s+1}` (towards the centre), so `d' = f' − id` points strictly inward on the
--     boundary; labels from the signs of `d'` (`lab`) meet Sperner's boundary conditions on the grid of
--     step `ε_m`, `n = 2^m`                                                                         (`boundary`)
--   * in a fully labelled triangle the label-0 vertex has `0 ≤ d'_1, d'_2 ≤ η` (each component changes sign
--     inside a box of side `ε_m`)                                                                    (`tri_near`)
--   * `|f − id| ≤ |d'| + ε_{s+1}`; with `s = k+2`, `m = (k+3) + ω(k+3)` the total is `≤ ε_k`         (`brouwer2`)
-- Not claimed: an EXACT fixed point as a real; dimension ≥ 3; `f` with real values.
-- Prediction frozen before the code: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 49 (72b864c).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsBrouwer
import VR.Numbers.RealsComplete
import VR.Numbers.RealsProductUC
import VR.Numbers.Sperner

namespace VR.Numbers

open VR

set_option genInjectivity false

namespace Sperner

open Lab

/-- Is the label 0. -/
def is0 : Lab → Bool
  | l0 => true
  | l1 => false
  | l2 => false

/-- The vertex labelled 0 among three, by the labels of the first two. -/
def pickv {α : Type} (a b : Lab) (P Q R : α) : α := cond (is0 a) P (cond (is0 b) Q R)

theorem pick_map {α β : Type} (g : α → β) (a b : Lab) (P Q R : α) :
    g (pickv a b P Q R) = pickv a b (g P) (g Q) (g R) := by
  unfold pickv; cases is0 a <;> cases is0 b <;> rfl

theorem pick_mem {α : Type} (a b : Lab) (P Q R : α) :
    pickv a b P Q R = P ∨ pickv a b P Q R = Q ∨ pickv a b P Q R = R := by
  unfold pickv
  cases is0 a <;> cases is0 b
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- In a fully labelled triangle the picked label is 0, and labels 1 and 2 occur. -/
theorem full_pick (a b c : Lab) (h : full a b c = true) :
    pickv a b a b c = l0 ∧ (a = l1 ∨ b = l1 ∨ c = l1) ∧ (a = l2 ∨ b = l2 ∨ c = l2) := by
  revert h
  cases a <;> cases b <;> cases c <;> intro h <;>
    first
    | exact Bool.noConfusion h
    | exact ⟨rfl, by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl),
        by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)⟩

end Sperner

open Sperner

/-- Rational `≤` as a Boolean. -/
def qleB (a b : QExpr) : Bool :=
  match qle.decidable a b with
  | isTrue _ => true
  | isFalse _ => false

theorem qleB_true {a b : QExpr} : qleB a b = true → qle a b := by
  unfold qleB
  cases qle.decidable a b with
  | isTrue p => exact fun _ => p
  | isFalse _ => exact fun h => Bool.noConfusion h

theorem qleB_false {a b : QExpr} : qleB a b = false → ¬ qle a b := by
  unfold qleB
  cases qle.decidable a b with
  | isTrue _ => exact fun h => Bool.noConfusion h
  | isFalse p => exact fun _ => p

theorem qleB_of_le {a b : QExpr} (h : qle a b) : qleB a b = true := by
  unfold qleB
  cases qle.decidable a b with
  | isTrue _ => rfl
  | isFalse p => exact absurd h p

theorem qleB_of_not {a b : QExpr} (h : ¬ qle a b) : qleB a b = false := by
  unfold qleB
  cases qle.decidable a b with
  | isTrue p => exact absurd p h
  | isFalse _ => rfl

/-- The grid point `i·ε_m`, recursively. -/
def gp (m : Nat) : Nat → QExpr
  | 0 => qzero
  | i + 1 => qadd (gp m i) (qeps m)

theorem gp_double (m : Nat) : ∀ i, qEq (gp (m + 1) (2 * i)) (gp m i)
  | 0 => qEq_refl _
  | i + 1 => by
    show qEq (qadd (qadd (gp (m + 1) (2 * i)) (qeps (m + 1))) (qeps (m + 1))) (qadd (gp m i) (qeps m))
    have r : qEq (qadd (qadd (gp (m + 1) (2 * i)) (qeps (m + 1))) (qeps (m + 1)))
        (qadd (gp (m + 1) (2 * i)) (qadd (qeps (m + 1)) (qeps (m + 1)))) := by rat_ring
    exact qEq_trans r (qadd_respects (gp_double m i) (qeps_succ_add m))

/-- `2^m` steps of `ε_m` make 1. -/
theorem gp_pow : ∀ m, qEq (gp m (2 ^ m)) qone
  | 0 => by
    show qEq (qadd qzero (qeps 0)) qone
    have r : qEq (qadd qzero (qeps 0)) (qeps 0) := by rat_ring
    exact qEq_trans r qeps_zero
  | m + 1 => by
    have e : 2 ^ (m + 1) = 2 * 2 ^ m := Nat.mul_comm (2 ^ m) 2
    rw [e]
    exact qEq_trans (gp_double m (2 ^ m)) (gp_pow m)

theorem gp_nonneg (m : Nat) : ∀ i, qle qzero (gp m i)
  | 0 => qle_refl _
  | i + 1 => by
    have a := gp_nonneg m i
    have b := qeps_nonneg m
    show qle qzero (qadd (gp m i) (qeps m))
    rat_linarith

theorem gp_mono (m : Nat) {i n : Nat} (h : i ≤ n) : qle (gp m i) (gp m n) := by
  induction h with
  | refl => exact qle_refl _
  | step _ ih =>
    have b := qeps_nonneg m
    rename_i k _
    show qle (gp m i) (qadd (gp m k) (qeps m))
    rat_linarith

theorem gp_unit (m : Nat) {i : Nat} (h : i ≤ 2 ^ m) : inUnit (gp m i) := by
  have a := gp_mono m h
  have b := gp_pow m
  exact ⟨gp_nonneg m i, by rat_linarith⟩

/-- **A 2D act**: two rational functions of a rational point, one modulus of uniform continuity on [0,1]². -/
structure UCFun2 where
  f1 : QExpr → QExpr → QExpr
  f2 : QExpr → QExpr → QExpr
  ω : Nat → Nat
  hω : ∀ k x y x' y', inUnit x → inUnit y → inUnit x' → inUnit y' →
    qclose x x' (qeps (ω k)) → qclose y y' (qeps (ω k)) →
    qclose (f1 x y) (f1 x' y') (qeps k) ∧ qclose (f2 x y) (f2 x' y') (qeps k)

namespace UCFun2

variable (F : UCFun2)

/-- The shrunk displacement, first component: `f1 − ε_s·f1 + ε_{s+1} − x`. -/
def d1 (s : Nat) (p : QExpr × QExpr) : QExpr :=
  qsub (qadd (qsub (F.f1 p.1 p.2) (qmul (qeps s) (F.f1 p.1 p.2))) (qeps (s + 1))) p.1
/-- The shrunk displacement, second component. -/
def d2 (s : Nat) (p : QExpr × QExpr) : QExpr :=
  qsub (qadd (qsub (F.f2 p.1 p.2) (qmul (qeps s) (F.f2 p.1 p.2))) (qeps (s + 1))) p.2

/-- The label: 0 if `d'_1 ≥ 0 ∧ d'_2 ≥ 0`, 1 if `d'_1 < 0 ∧ d'_2 ≥ 0`, 2 if `d'_2 < 0`. -/
def lab (s : Nat) (p : QExpr × QExpr) : Lab :=
  cond (qleB qzero (F.d2 s p)) (cond (qleB qzero (F.d1 s p)) Lab.l0 Lab.l1) Lab.l2

theorem lab_l0 {s : Nat} {p : QExpr × QExpr} : F.lab s p = Lab.l0 → qle qzero (F.d1 s p) ∧ qle qzero (F.d2 s p) := by
  unfold lab
  cases h2 : qleB qzero (F.d2 s p) <;> cases h1 : qleB qzero (F.d1 s p) <;> intro e
  · exact Lab.noConfusion e
  · exact Lab.noConfusion e
  · exact Lab.noConfusion e
  · exact ⟨qleB_true h1, qleB_true h2⟩

theorem lab_l1 {s : Nat} {p : QExpr × QExpr} : F.lab s p = Lab.l1 → qle (F.d1 s p) qzero := by
  unfold lab
  cases h2 : qleB qzero (F.d2 s p) <;> cases h1 : qleB qzero (F.d1 s p) <;> intro e
  · exact Lab.noConfusion e
  · exact Lab.noConfusion e
  · exact (qle_total qzero (F.d1 s p)).resolve_left (qleB_false h1)
  · exact Lab.noConfusion e

theorem lab_l2 {s : Nat} {p : QExpr × QExpr} : F.lab s p = Lab.l2 → qle (F.d2 s p) qzero := by
  unfold lab
  cases h2 : qleB qzero (F.d2 s p) <;> cases h1 : qleB qzero (F.d1 s p) <;> intro e
  · exact (qle_total qzero (F.d2 s p)).resolve_left (qleB_false h2)
  · exact (qle_total qzero (F.d2 s p)).resolve_left (qleB_false h2)
  · exact Lab.noConfusion e
  · exact Lab.noConfusion e

theorem lab_ne_l2 {s : Nat} {p : QExpr × QExpr} (h2 : qleB qzero (F.d2 s p) = true) : F.lab s p ≠ Lab.l2 := by
  unfold lab; rw [h2]
  cases qleB qzero (F.d1 s p) <;> exact fun e => Lab.noConfusion e

theorem lab_ne_l1 {s : Nat} {p : QExpr × QExpr} (h1 : qleB qzero (F.d1 s p) = true) : F.lab s p ≠ Lab.l1 := by
  unfold lab; rw [h1]
  cases qleB qzero (F.d2 s p) <;> exact fun e => Lab.noConfusion e

theorem lab_ne_l0 {s : Nat} {p : QExpr × QExpr} (h1 : qleB qzero (F.d1 s p) = false) : F.lab s p ≠ Lab.l0 := by
  unfold lab; rw [h1]
  cases qleB qzero (F.d2 s p) <;> exact fun e => Lab.noConfusion e

theorem lab_eq_l2 {s : Nat} {p : QExpr × QExpr} (h2 : qleB qzero (F.d2 s p) = false) : F.lab s p = Lab.l2 := by
  unfold lab; rw [h2]; rfl

theorem lab_eq_l0 {s : Nat} {p : QExpr × QExpr} (h2 : qleB qzero (F.d2 s p) = true)
    (h1 : qleB qzero (F.d1 s p) = true) : F.lab s p = Lab.l0 := by
  unfold lab; rw [h2, h1]; rfl

theorem lab_eq_l1 {s : Nat} {p : QExpr × QExpr} (h2 : qleB qzero (F.d2 s p) = true)
    (h1 : qleB qzero (F.d1 s p) = false) : F.lab s p = Lab.l1 := by
  unfold lab; rw [h2, h1]; rfl

/-- The band of a shrunk displacement: `ε_{s+1} − x ≤ f − ε_s·f + ε_{s+1} − x ≤ 1 − ε_{s+1} − x` for `f ∈ [0,1]`. -/
theorem shrink_band (s : Nat) {f x : QExpr} (hf : inUnit f) :
    qle (qsub (qeps (s + 1)) x) (qsub (qadd (qsub f (qmul (qeps s) f)) (qeps (s + 1))) x) ∧
    qle (qsub (qadd (qsub f (qmul (qeps s) f)) (qeps (s + 1))) x) (qsub (qsub qone (qeps (s + 1))) x) := by
  obtain ⟨f0, f1⟩ := hf
  have a := qmul_le_mul_of_nonneg (qeps_le_one s) f0
  have h1 : qle qzero (qsub qone (qeps s)) := by have := qeps_le_one s; unfold qsub; rat_linarith
  have c := qmul_le_mul_of_nonneg f1 h1
  have e := qeps_succ_add s
  unfold qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- The sign at the left edge (`x = 0`) is `≥ 0`, at the right edge (`x ≈ 1`) `< 0`. -/
theorem sign_lo (s : Nat) {f x : QExpr} (hf : inUnit f) (hx : qEq x qzero) :
    qleB qzero (qsub (qadd (qsub f (qmul (qeps s) f)) (qeps (s + 1))) x) = true := by
  obtain ⟨b1, _⟩ := shrink_band s (x := x) hf
  have e := qeps_nonneg (s + 1)
  apply qleB_of_le
  unfold qsub at *; rat_linarith

theorem sign_hi (s : Nat) {f x : QExpr} (hf : inUnit f) (hx : qEq x qone) :
    qleB qzero (qsub (qadd (qsub f (qmul (qeps s) f)) (qeps (s + 1))) x) = false := by
  obtain ⟨_, b2⟩ := shrink_band s (x := x) hf
  apply qleB_of_not
  intro h
  exact (qlt_iff_le_not_le.mp (qeps_pos (s + 1))).2 (by unfold qsub at *; rat_linarith)

variable (hmap : ∀ x y, inUnit x → inUnit y → inUnit (F.f1 x y) ∧ inUnit (F.f2 x y))

/-- The labels on the grid of step `ε_m`. -/
def Lg (s m : Nat) (i j : Nat) : Lab := F.lab s (gp m i, gp m j)

include hmap in
/-- **Sperner's boundary conditions hold** for the labels of the shrunk displacement. -/
theorem boundary (s m : Nat) : Boundary (F.Lg s m) (2 ^ m) := by
  have u : ∀ i, i ≤ 2 ^ m → inUnit (gp m i) := fun i h => gp_unit m h
  have z : qEq (gp m 0) qzero := qEq_refl _
  have o := gp_pow m
  refine ⟨fun i hi => ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_, fun i hi => ?_⟩
  · exact F.lab_ne_l2 (sign_lo s (hmap _ _ (u i hi) (u 0 (Nat.zero_le _))).2 z)
  · exact F.lab_eq_l0 (sign_lo s (hmap _ _ (u 0 (Nat.zero_le _)) (u 0 (Nat.zero_le _))).2 z)
      (sign_lo s (hmap _ _ (u 0 (Nat.zero_le _)) (u 0 (Nat.zero_le _))).1 z)
  · exact F.lab_eq_l1 (sign_lo s (hmap _ _ (u _ (Nat.le_refl _)) (u 0 (Nat.zero_le _))).2 z)
      (sign_hi s (hmap _ _ (u _ (Nat.le_refl _)) (u 0 (Nat.zero_le _))).1 o)
  · exact F.lab_ne_l1 (sign_lo s (hmap _ _ (u 0 (Nat.zero_le _)) (u j hj)).1 z)
  · exact F.lab_ne_l0 (sign_hi s (hmap _ _ (u _ (Nat.le_refl _)) (u j hj)).1 o)
  · exact F.lab_eq_l2 (sign_hi s (hmap _ _ (u i hi) (u _ (Nat.le_refl _))).2 o)

/-- A point of the box `[i·ε_m, (i+1)·ε_m] × [j·ε_m, (j+1)·ε_m]` inside the square. -/
def InBox (m i j : Nat) (p : QExpr × QExpr) : Prop :=
  qle (gp m i) p.1 ∧ qle p.1 (gp m (i + 1)) ∧ qle (gp m j) p.2 ∧ qle p.2 (gp m (j + 1)) ∧ inUnit p.1 ∧ inUnit p.2

theorem close_sub {a b e : QExpr} (h : qclose a b e) : qclose (qsub a b) qzero e := by
  obtain ⟨h1, h2⟩ := h
  unfold qclose; unfold qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- **The displacement oscillates by at most `η = 2ε_{k'} + ε_m` in a box**, when `ε_m ≤ ε_{ω k'}`. -/
theorem osc {s k' m i j : Nat} (hm : qle (qeps m) (qeps (F.ω k'))) {U W : QExpr × QExpr}
    (hU : InBox m i j U) (hW : InBox m i j W) :
    qclose (F.d1 s U) (F.d1 s W) (qadd (qadd (qeps k') (qeps k')) (qeps m)) ∧
    qclose (F.d2 s U) (F.d2 s W) (qadd (qadd (qeps k') (qeps k')) (qeps m)) := by
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hU
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hW
  have cx : qclose U.1 W.1 (qeps (F.ω k')) := by
    change qle U.1 (qadd (gp m i) (qeps m)) at u2
    change qle W.1 (qadd (gp m i) (qeps m)) at w2
    unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
  have cy : qclose U.2 W.2 (qeps (F.ω k')) := by
    change qle U.2 (qadd (gp m j) (qeps m)) at u4
    change qle W.2 (qadd (gp m j) (qeps m)) at w4
    unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩
  obtain ⟨g1, g2⟩ := F.hω k' U.1 U.2 W.1 W.2 u5 u6 w5 w6 cx cy
  have he : qclose (qeps s) qzero qone := by
    have a := qeps_nonneg s; have b := qeps_le_one s
    unfold qclose; unfold qsub; exact ⟨by rat_linarith, by rat_linarith⟩
  obtain ⟨m1, m2⟩ := qmul_abs_bound he (close_sub g1)
  obtain ⟨n1, n2⟩ := qmul_abs_bound he (close_sub g2)
  obtain ⟨g11, g12⟩ := g1
  obtain ⟨g21, g22⟩ := g2
  change qle U.1 (qadd (gp m i) (qeps m)) at u2
  change qle W.1 (qadd (gp m i) (qeps m)) at w2
  change qle U.2 (qadd (gp m j) (qeps m)) at u4
  change qle W.2 (qadd (gp m j) (qeps m)) at w4
  unfold qclose d1 d2; unfold qsub at *
  exact ⟨⟨by rat_linarith, by rat_linarith⟩, ⟨by rat_linarith, by rat_linarith⟩⟩

/-- **In a fully labelled triangle the label-0 vertex is nearly fixed by the shrunk map.** -/
theorem tri_near {s k' m i j : Nat} (hm : qle (qeps m) (qeps (F.ω k'))) {P Q R : QExpr × QExpr}
    (hP : InBox m i j P) (hQ : InBox m i j Q) (hR : InBox m i j R)
    (hfull : full (F.lab s P) (F.lab s Q) (F.lab s R) = true) :
    InBox m i j (pickv (F.lab s P) (F.lab s Q) P Q R) ∧
    qle qzero (F.d1 s (pickv (F.lab s P) (F.lab s Q) P Q R)) ∧
    qle (F.d1 s (pickv (F.lab s P) (F.lab s Q) P Q R)) (qadd (qadd (qeps k') (qeps k')) (qeps m)) ∧
    qle qzero (F.d2 s (pickv (F.lab s P) (F.lab s Q) P Q R)) ∧
    qle (F.d2 s (pickv (F.lab s P) (F.lab s Q) P Q R)) (qadd (qadd (qeps k') (qeps k')) (qeps m)) := by
  obtain ⟨h0, h1, h2⟩ := full_pick _ _ _ hfull
  have hl : F.lab s (pickv (F.lab s P) (F.lab s Q) P Q R) = Lab.l0 :=
    (pick_map (F.lab s) (F.lab s P) (F.lab s Q) P Q R).trans h0
  obtain ⟨v1, v2⟩ := F.lab_l0 hl
  have hV : InBox m i j (pickv (F.lab s P) (F.lab s Q) P Q R) := by
    rcases pick_mem (F.lab s P) (F.lab s Q) P Q R with e | e | e <;> rw [e] <;> assumption
  have w1 : ∃ W, InBox m i j W ∧ qle (F.d1 s W) qzero := by
    rcases h1 with e | e | e
    · exact ⟨P, hP, F.lab_l1 e⟩
    · exact ⟨Q, hQ, F.lab_l1 e⟩
    · exact ⟨R, hR, F.lab_l1 e⟩
  have w2 : ∃ W, InBox m i j W ∧ qle (F.d2 s W) qzero := by
    rcases h2 with e | e | e
    · exact ⟨P, hP, F.lab_l2 e⟩
    · exact ⟨Q, hQ, F.lab_l2 e⟩
    · exact ⟨R, hR, F.lab_l2 e⟩
  obtain ⟨W1, hW1, e1⟩ := w1
  obtain ⟨W2, hW2, e2⟩ := w2
  obtain ⟨⟨o1, _⟩, _⟩ := F.osc (s := s) hm hV hW1
  obtain ⟨_, ⟨o2, _⟩⟩ := F.osc (s := s) hm hV hW2
  unfold qsub at o1 o2
  exact ⟨hV, v1, by rat_linarith, v2, by rat_linarith⟩

/-- The nearly fixed point found on the grid of step `ε_m` with shrink `s`, from the cell `(I, J)`. -/
def pickCell (s m I J : Nat) : QExpr × QExpr :=
  cond (fullLo (F.Lg s m) I J)
    (pickv (F.lab s (gp m I, gp m J)) (F.lab s (gp m (I + 1), gp m J))
      (gp m I, gp m J) (gp m (I + 1), gp m J) (gp m (I + 1), gp m (J + 1)))
    (pickv (F.lab s (gp m I, gp m J)) (F.lab s (gp m I, gp m (J + 1)))
      (gp m I, gp m J) (gp m I, gp m (J + 1)) (gp m (I + 1), gp m (J + 1)))

/-- The grid exponent for target `ε_k`. -/
def mK (k : Nat) : Nat := (k + 3) + F.ω (k + 3)

/-- **The approximate fixed point, computed.** -/
def afp (k : Nat) : QExpr × QExpr :=
  F.pickCell (k + 2) (F.mK k) (findI (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k)) (findJ (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k))

include hmap in
theorem afp_near (k : Nat) :
    InBox (F.mK k) (findI (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k)) (findJ (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k)) (F.afp k) ∧
    qle qzero (F.d1 (k + 2) (F.afp k)) ∧
    qle (F.d1 (k + 2) (F.afp k)) (qadd (qadd (qeps (k + 3)) (qeps (k + 3))) (qeps (F.mK k))) ∧
    qle qzero (F.d2 (k + 2) (F.afp k)) ∧
    qle (F.d2 (k + 2) (F.afp k)) (qadd (qadd (qeps (k + 3)) (qeps (k + 3))) (qeps (F.mK k))) := by
  obtain ⟨hI, hJ, hf⟩ := sperner (F.Lg (k + 2) (F.mK k)) (F.boundary hmap (k + 2) (F.mK k))
  have hm : qle (qeps (F.mK k)) (qeps (F.ω (k + 3))) := rc_qeps_anti (Nat.le_add_left _ _)
  have bx : ∀ a b, a ≤ 2 ^ F.mK k → b ≤ 2 ^ F.mK k → a ≤ findI (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k) + 1 →
      findI (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k) ≤ a → b ≤ findJ (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k) + 1 →
      findJ (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k) ≤ b →
      InBox (F.mK k) (findI (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k)) (findJ (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k))
        (gp (F.mK k) a, gp (F.mK k) b) :=
    fun a b ha hb a1 a2 b1 b2 =>
      ⟨gp_mono _ a2, gp_mono _ a1, gp_mono _ b2, gp_mono _ b1, gp_unit _ ha, gp_unit _ hb⟩
  have l := Nat.le_succ (findI (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k))
  have l' := Nat.le_succ (findJ (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k))
  have r := Nat.le_refl (findI (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k))
  have r' := Nat.le_refl (findJ (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k))
  have hP := bx _ _ (Nat.le_of_lt hI) (Nat.le_of_lt hJ) l r l' r'
  have hQ := bx _ _ hI (Nat.le_of_lt hJ) (Nat.le_refl _) l l' r'
  have hQ' := bx _ _ (Nat.le_of_lt hI) hJ l r (Nat.le_refl _) l'
  have hR := bx _ _ hI hJ (Nat.le_refl _) l (Nat.le_refl _) l'
  unfold afp pickCell
  cases hc : fullLo (F.Lg (k + 2) (F.mK k)) (findI (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k))
      (findJ (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k)) with
  | true => exact F.tri_near hm hP hQ hR hc
  | false =>
    have hu := hf.resolve_left (fun e => Bool.noConfusion (hc.symm.trans e))
    exact F.tri_near hm hP hQ' hR hu

/-- From the shrunk displacement back to the map: `0 ≤ A − e·A + e' − x ≤ η`, `0 ≤ A ≤ 1`, `e' + e' = e`,
`η + e' ≤ t`, `e' ≤ t` give `|A − x| ≤ t`. -/
theorem unshrink {A x e e' η t : QExpr} (h1 : qle qzero (qsub (qadd (qsub A (qmul e A)) e') x))
    (h2 : qle (qsub (qadd (qsub A (qmul e A)) e') x) η) (m1 : qle qzero (qmul e A)) (m2 : qle (qmul A e) (qmul qone e))
    (he : qEq (qadd e' e') e) (ht1 : qle (qadd η e') t) (ht2 : qle e' t) : qclose A x t := by
  unfold qclose; unfold qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- `2ε_{k+3} + ε_m + ε_{k+3} ≤ ε_k` when `ε_m ≤ ε_{k+3}`. -/
theorem total_eps (k : Nat) {em : QExpr} (h : qle em (qeps (k + 3))) :
    qle (qadd (qadd (qadd (qeps (k + 3)) (qeps (k + 3))) em) (qeps (k + 3))) (qeps k) ∧ qle (qeps (k + 3)) (qeps k) := by
  have s2 := qeps_succ_add (k + 2)
  have s1 := qeps_succ_add (k + 1)
  have s0 := qeps_succ_add k
  have z := qeps_nonneg (k + 1)
  have z2 := qeps_nonneg (k + 2)
  have z3 := qeps_nonneg (k + 3)
  exact ⟨by rat_linarith, by rat_linarith⟩

include hmap in
/-- **Brouwer on the square, approximately**: for every `k` the computed rational point `afp k` of the square is
moved by at most `ε_k` in each coordinate. -/
theorem brouwer2 (k : Nat) :
    inUnit (F.afp k).1 ∧ inUnit (F.afp k).2 ∧
    qclose (F.f1 (F.afp k).1 (F.afp k).2) (F.afp k).1 (qeps k) ∧
    qclose (F.f2 (F.afp k).1 (F.afp k).2) (F.afp k).2 (qeps k) := by
  obtain ⟨⟨_, _, _, _, x1, x2⟩, a1, a2, b1, b2⟩ := F.afp_near hmap k
  obtain ⟨⟨p0, p1⟩, ⟨q0, q1⟩⟩ := hmap _ _ x1 x2
  obtain ⟨t1, t2⟩ := total_eps k (qeps_le_add (k + 3) (F.ω (k + 3)))
  exact ⟨x1, x2,
    unshrink a1 a2 (qmul_nonneg (qeps_nonneg (k + 2)) p0) (qmul_le_mul_of_nonneg p1 (qeps_nonneg (k + 2)))
      (qeps_succ_add (k + 2)) t1 t2,
    unshrink b1 b2 (qmul_nonneg (qeps_nonneg (k + 2)) q0) (qmul_le_mul_of_nonneg q1 (qeps_nonneg (k + 2)))
      (qeps_succ_add (k + 2)) t1 t2⟩

end UCFun2

end VR.Numbers

#print axioms VR.Numbers.Sperner.full_pick
#print axioms VR.Numbers.gp_pow
#print axioms VR.Numbers.gp_mono
#print axioms VR.Numbers.UCFun2.boundary
#print axioms VR.Numbers.UCFun2.osc
#print axioms VR.Numbers.UCFun2.tri_near
#print axioms VR.Numbers.UCFun2.afp_near
#print axioms VR.Numbers.UCFun2.unshrink
#print axioms VR.Numbers.UCFun2.brouwer2
