-- VRCycle/Numbers/RealsBrouwer3.lean
-- Brouwer on the CUBE, approximately, by Sperner in 3D (2026-12-19, the curator's «Да делай все своим темпом»;
-- stage S2 of addendum 52). Shaped as `RealsBrouwer2`, one dimension more.
--
-- A 3D act is three rational functions `f1, f2, f3` of a rational point with one modulus of uniform continuity on
-- [0,1]³ (`UCFun3`). If it maps the rational points of the cube into the cube, then for every `k` the rational point
-- `afp3 k` of the cube satisfies `|f_i − x_i| ≤ ε_k`, i = 1, 2, 3 — COMPUTED by the search of `Sperner3`.
--   * shrink as in 2D (`d'_i = f_i − ε_s·f_i + ε_{s+1} − x_i`); labels: 3 if `d'_3 < 0`, else 2 if `d'_2 < 0`, else 1 if
--     `d'_1 < 0`, else 0 (`lab`); they meet the cube's boundary conditions on the grid of step `ε_m`  (`boundary3`)
--   * in a fully labelled tetrahedron the label-0 vertex has `0 ≤ d'_1, d'_2, d'_3 ≤ η`               (`tet_near`)
--   * `|f − id| ≤ |d'| + ε_{s+1}`; with `s = k+2`, `m = (k+3) + ω(k+3)` the total is `≤ ε_k`          (`brouwer3`)
-- Not claimed: an exact fixed point (addendum 50: already 2D exact costs LLPO); dimension ≥ 4; `f` with real values.
-- Prediction frozen before the code: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 52 (3e411c9).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsBrouwer2
import VR.Numbers.Sperner3

namespace VR.Numbers

open VR

set_option genInjectivity false

namespace Sperner3

open L4

/-- Is the label 0. -/
def is04 : L4 → Bool
  | a0 => true
  | a1 => false
  | a2 => false
  | a3 => false

/-- The vertex labelled 0 among four, by the labels of the first three. -/
def pick4 {α : Type} (a b c : L4) (P Q R S : α) : α := cond (is04 a) P (cond (is04 b) Q (cond (is04 c) R S))

theorem pick4_map {α β : Type} (g : α → β) (a b c : L4) (P Q R S : α) :
    g (pick4 a b c P Q R S) = pick4 a b c (g P) (g Q) (g R) (g S) := by
  unfold pick4; cases is04 a <;> cases is04 b <;> cases is04 c <;> rfl

theorem pick4_mem {α : Type} (a b c : L4) (P Q R S : α) :
    pick4 a b c P Q R S = P ∨ pick4 a b c P Q R S = Q ∨ pick4 a b c P Q R S = R ∨ pick4 a b c P Q R S = S := by
  unfold pick4
  cases is04 a <;> cases is04 b <;> cases is04 c
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- In a fully labelled tetrahedron the picked label is 0, and labels 1, 2, 3 occur. -/
theorem full4_pick (a b c d : L4) (h : full4 a b c d = true) :
    pick4 a b c a b c d = a0 ∧ (a = a1 ∨ b = a1 ∨ c = a1 ∨ d = a1) ∧ (a = a2 ∨ b = a2 ∨ c = a2 ∨ d = a2) ∧
      (a = a3 ∨ b = a3 ∨ c = a3 ∨ d = a3) := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> intro h <;>
    first
    | exact Bool.noConfusion h
    | exact ⟨rfl,
        by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)),
        by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)),
        by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))⟩

end Sperner3

open Sperner3 (L4 full4 tXYZ tXZY tYXZ tYZX tZXY tZYX Boundary3 sperner3 find3I find3J find3K pick4 pick4_map
  pick4_mem full4_pick)

/-- A point of the cube. -/
abbrev P3 : Type := QExpr × QExpr × QExpr

/-- **A 3D act**: three rational functions of a rational point, one modulus of uniform continuity on [0,1]³. -/
structure UCFun3 where
  f1 : QExpr → QExpr → QExpr → QExpr
  f2 : QExpr → QExpr → QExpr → QExpr
  f3 : QExpr → QExpr → QExpr → QExpr
  ω : Nat → Nat
  hω : ∀ k x y z x' y' z', inUnit x → inUnit y → inUnit z → inUnit x' → inUnit y' → inUnit z' →
    qclose x x' (qeps (ω k)) → qclose y y' (qeps (ω k)) → qclose z z' (qeps (ω k)) →
    qclose (f1 x y z) (f1 x' y' z') (qeps k) ∧ qclose (f2 x y z) (f2 x' y' z') (qeps k) ∧
      qclose (f3 x y z) (f3 x' y' z') (qeps k)

/-- The shrunk displacement of a value `A` at coordinate `u`. -/
def shr (s : Nat) (A u : QExpr) : QExpr := qsub (qadd (qsub A (qmul (qeps s) A)) (qeps (s + 1))) u

/-- Two coordinates in one grid interval are within its step. -/
theorem box_close {m i : Nat} {u w : QExpr} (u1 : qle (gp m i) u) (u2 : qle u (gp m (i + 1)))
    (w1 : qle (gp m i) w) (w2 : qle w (gp m (i + 1))) : qclose u w (qeps m) := by
  change qle u (qadd (gp m i) (qeps m)) at u2
  change qle w (qadd (gp m i) (qeps m)) at w2
  unfold qclose; unfold qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

/-- **One component's oscillation**: values within `e`, coordinates within `em` ⇒ shrunk displacements within `2e + em`. -/
theorem osc_one (s : Nat) {A A' u w e em : QExpr} (hA : qclose A A' e) (hu : qclose u w em) :
    qclose (shr s A u) (shr s A' w) (qadd (qadd e e) em) := by
  have he : qclose (qeps s) qzero qone := by
    have a := qeps_nonneg s; have b := qeps_le_one s
    unfold qclose; unfold qsub; exact ⟨by rat_linarith, by rat_linarith⟩
  obtain ⟨m1, m2⟩ := qmul_abs_bound he (UCFun2.close_sub hA)
  obtain ⟨g1, g2⟩ := hA
  obtain ⟨c1, c2⟩ := hu
  unfold qclose shr; unfold qsub at *
  exact ⟨by rat_linarith, by rat_linarith⟩

namespace UCFun3

variable (F : UCFun3)

def d1 (s : Nat) (p : P3) : QExpr := shr s (F.f1 p.1 p.2.1 p.2.2) p.1
def d2 (s : Nat) (p : P3) : QExpr := shr s (F.f2 p.1 p.2.1 p.2.2) p.2.1
def d3 (s : Nat) (p : P3) : QExpr := shr s (F.f3 p.1 p.2.1 p.2.2) p.2.2

/-- The label: 3 if `d'_3 < 0`; else 2 if `d'_2 < 0`; else 1 if `d'_1 < 0`; else 0. -/
def lab (s : Nat) (p : P3) : L4 :=
  cond (qleB qzero (F.d3 s p)) (cond (qleB qzero (F.d2 s p)) (cond (qleB qzero (F.d1 s p)) L4.a0 L4.a1) L4.a2) L4.a3

theorem lab_a0 {s : Nat} {p : P3} :
    F.lab s p = L4.a0 → qle qzero (F.d1 s p) ∧ qle qzero (F.d2 s p) ∧ qle qzero (F.d3 s p) := by
  unfold lab
  cases h3 : qleB qzero (F.d3 s p) <;> cases h2 : qleB qzero (F.d2 s p) <;> cases h1 : qleB qzero (F.d1 s p) <;>
    intro e <;> first | exact L4.noConfusion e | exact ⟨qleB_true h1, qleB_true h2, qleB_true h3⟩

theorem lab_a1 {s : Nat} {p : P3} : F.lab s p = L4.a1 → qle (F.d1 s p) qzero := by
  unfold lab
  cases h3 : qleB qzero (F.d3 s p) <;> cases h2 : qleB qzero (F.d2 s p) <;> cases h1 : qleB qzero (F.d1 s p) <;>
    intro e <;> first | exact L4.noConfusion e | exact (qle_total qzero (F.d1 s p)).resolve_left (qleB_false h1)

theorem lab_a2 {s : Nat} {p : P3} : F.lab s p = L4.a2 → qle (F.d2 s p) qzero := by
  unfold lab
  cases h3 : qleB qzero (F.d3 s p) <;> cases h2 : qleB qzero (F.d2 s p) <;> cases h1 : qleB qzero (F.d1 s p) <;>
    intro e <;> first | exact L4.noConfusion e | exact (qle_total qzero (F.d2 s p)).resolve_left (qleB_false h2)

theorem lab_a3 {s : Nat} {p : P3} : F.lab s p = L4.a3 → qle (F.d3 s p) qzero := by
  unfold lab
  cases h3 : qleB qzero (F.d3 s p) <;> cases h2 : qleB qzero (F.d2 s p) <;> cases h1 : qleB qzero (F.d1 s p) <;>
    intro e <;> first | exact L4.noConfusion e | exact (qle_total qzero (F.d3 s p)).resolve_left (qleB_false h3)

theorem lab_ne_a3 {s : Nat} {p : P3} (h3 : qleB qzero (F.d3 s p) = true) : F.lab s p ≠ L4.a3 := by
  unfold lab; rw [h3]
  cases qleB qzero (F.d2 s p) <;> cases qleB qzero (F.d1 s p) <;> exact fun e => L4.noConfusion e

theorem lab_eq_a3 {s : Nat} {p : P3} (h3 : qleB qzero (F.d3 s p) = false) : F.lab s p = L4.a3 := by
  unfold lab; rw [h3]; rfl

theorem lab_ne_a2 {s : Nat} {p : P3} (h2 : qleB qzero (F.d2 s p) = true) : F.lab s p ≠ L4.a2 := by
  unfold lab; rw [h2]
  cases qleB qzero (F.d3 s p) <;> cases qleB qzero (F.d1 s p) <;> exact fun e => L4.noConfusion e

theorem lab_ne_a1 {s : Nat} {p : P3} (h1 : qleB qzero (F.d1 s p) = true) : F.lab s p ≠ L4.a1 := by
  unfold lab; rw [h1]
  cases qleB qzero (F.d3 s p) <;> cases qleB qzero (F.d2 s p) <;> exact fun e => L4.noConfusion e

theorem lab_ne_a0 {s : Nat} {p : P3} (h1 : qleB qzero (F.d1 s p) = false) : F.lab s p ≠ L4.a0 := by
  unfold lab; rw [h1]
  cases qleB qzero (F.d3 s p) <;> cases qleB qzero (F.d2 s p) <;> exact fun e => L4.noConfusion e

theorem lab_ne_a0' {s : Nat} {p : P3} (h2 : qleB qzero (F.d2 s p) = false) : F.lab s p ≠ L4.a0 := by
  unfold lab; rw [h2]
  cases qleB qzero (F.d3 s p) <;> exact fun e => L4.noConfusion e

theorem lab_ne_a1' {s : Nat} {p : P3} (h2 : qleB qzero (F.d2 s p) = false) : F.lab s p ≠ L4.a1 := by
  unfold lab; rw [h2]
  cases qleB qzero (F.d3 s p) <;> exact fun e => L4.noConfusion e

variable (hmap : ∀ x y z, inUnit x → inUnit y → inUnit z →
  inUnit (F.f1 x y z) ∧ inUnit (F.f2 x y z) ∧ inUnit (F.f3 x y z))

/-- The labels on the grid of step `ε_m`. -/
def Lg (s m : Nat) (i j k : Nat) : L4 := F.lab s (gp m i, gp m j, gp m k)

include hmap in
/-- **The cube's boundary conditions hold** for the labels of the shrunk displacement. -/
theorem boundary3 (s m : Nat) : Boundary3 (F.Lg s m) (2 ^ m) := by
  have u : ∀ i, i ≤ 2 ^ m → inUnit (gp m i) := fun i h => gp_unit m h
  have z : qEq (gp m 0) qzero := qEq_refl _
  have o := gp_pow m
  have H := fun a b c (ha : a ≤ 2 ^ m) (hb : b ≤ 2 ^ m) (hc : c ≤ 2 ^ m) => hmap _ _ _ (u a ha) (u b hb) (u c hc)
  have z0 := Nat.zero_le (2 ^ m)
  have n0 := Nat.le_refl (2 ^ m)
  refine ⟨fun j k hj hk => ?_, fun j k hj hk => ?_, fun i k hi hk => ?_, fun i k hi hk => ?_, fun i k hi hk => ?_,
    fun i j hi hj => ?_, fun i j hi hj => ?_⟩
  · exact F.lab_ne_a1 (UCFun2.sign_lo s (H 0 j k z0 hj hk).1 z)
  · exact F.lab_ne_a0 (UCFun2.sign_hi s (H _ j k n0 hj hk).1 o)
  · exact F.lab_ne_a2 (UCFun2.sign_lo s (H i 0 k hi z0 hk).2.1 z)
  · exact F.lab_ne_a0' (UCFun2.sign_hi s (H i _ k hi n0 hk).2.1 o)
  · exact F.lab_ne_a1' (UCFun2.sign_hi s (H i _ k hi n0 hk).2.1 o)
  · exact F.lab_ne_a3 (UCFun2.sign_lo s (H i j 0 hi hj z0).2.2 z)
  · exact F.lab_eq_a3 (UCFun2.sign_hi s (H i j _ hi hj n0).2.2 o)

/-- A point of the box `[i, i+1] × [j, j+1] × [k, k+1]` (step `ε_m`) inside the cube. -/
def InBox3 (m i j k : Nat) (p : P3) : Prop :=
  (qle (gp m i) p.1 ∧ qle p.1 (gp m (i + 1))) ∧ (qle (gp m j) p.2.1 ∧ qle p.2.1 (gp m (j + 1))) ∧
    (qle (gp m k) p.2.2 ∧ qle p.2.2 (gp m (k + 1))) ∧ inUnit p.1 ∧ inUnit p.2.1 ∧ inUnit p.2.2

/-- **The displacement oscillates by at most `η = 2ε_{k'} + ε_m` in a box**, when `ε_m ≤ ε_{ω k'}`. -/
theorem osc3 {s k' m i j k : Nat} (hm : qle (qeps m) (qeps (F.ω k'))) {U W : P3}
    (hU : InBox3 m i j k U) (hW : InBox3 m i j k W) :
    qclose (F.d1 s U) (F.d1 s W) (qadd (qadd (qeps k') (qeps k')) (qeps m)) ∧
    qclose (F.d2 s U) (F.d2 s W) (qadd (qadd (qeps k') (qeps k')) (qeps m)) ∧
    qclose (F.d3 s U) (F.d3 s W) (qadd (qadd (qeps k') (qeps k')) (qeps m)) := by
  obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩, ⟨u5, u6⟩, ux, uy, uz⟩ := hU
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, wx, wy, wz⟩ := hW
  have cx := box_close u1 u2 w1 w2
  have cy := box_close u3 u4 w3 w4
  have cz := box_close u5 u6 w5 w6
  obtain ⟨g1, g2, g3⟩ := F.hω k' U.1 U.2.1 U.2.2 W.1 W.2.1 W.2.2 ux uy uz wx wy wz
    (qclose_mono cx hm) (qclose_mono cy hm) (qclose_mono cz hm)
  exact ⟨osc_one s g1 cx, osc_one s g2 cy, osc_one s g3 cz⟩

/-- **In a fully labelled tetrahedron the label-0 vertex is nearly fixed by the shrunk map.** -/
theorem tet_near {s k' m i j k : Nat} (hm : qle (qeps m) (qeps (F.ω k'))) {P Q R S : P3}
    (hP : InBox3 m i j k P) (hQ : InBox3 m i j k Q) (hR : InBox3 m i j k R) (hS : InBox3 m i j k S)
    (hfull : full4 (F.lab s P) (F.lab s Q) (F.lab s R) (F.lab s S) = true) :
    InBox3 m i j k (pick4 (F.lab s P) (F.lab s Q) (F.lab s R) P Q R S) ∧
    qle qzero (F.d1 s (pick4 (F.lab s P) (F.lab s Q) (F.lab s R) P Q R S)) ∧
    qle (F.d1 s (pick4 (F.lab s P) (F.lab s Q) (F.lab s R) P Q R S)) (qadd (qadd (qeps k') (qeps k')) (qeps m)) ∧
    qle qzero (F.d2 s (pick4 (F.lab s P) (F.lab s Q) (F.lab s R) P Q R S)) ∧
    qle (F.d2 s (pick4 (F.lab s P) (F.lab s Q) (F.lab s R) P Q R S)) (qadd (qadd (qeps k') (qeps k')) (qeps m)) ∧
    qle qzero (F.d3 s (pick4 (F.lab s P) (F.lab s Q) (F.lab s R) P Q R S)) ∧
    qle (F.d3 s (pick4 (F.lab s P) (F.lab s Q) (F.lab s R) P Q R S)) (qadd (qadd (qeps k') (qeps k')) (qeps m)) := by
  obtain ⟨h0, h1, h2, h3⟩ := full4_pick _ _ _ _ hfull
  have hl : F.lab s (pick4 (F.lab s P) (F.lab s Q) (F.lab s R) P Q R S) = L4.a0 :=
    (pick4_map (F.lab s) (F.lab s P) (F.lab s Q) (F.lab s R) P Q R S).trans h0
  obtain ⟨v1, v2, v3⟩ := F.lab_a0 hl
  have hV : InBox3 m i j k (pick4 (F.lab s P) (F.lab s Q) (F.lab s R) P Q R S) := by
    rcases pick4_mem (F.lab s P) (F.lab s Q) (F.lab s R) P Q R S with e | e | e | e <;> rw [e] <;> assumption
  have w1 : ∃ W, InBox3 m i j k W ∧ qle (F.d1 s W) qzero := by
    rcases h1 with e | e | e | e
    · exact ⟨P, hP, F.lab_a1 e⟩
    · exact ⟨Q, hQ, F.lab_a1 e⟩
    · exact ⟨R, hR, F.lab_a1 e⟩
    · exact ⟨S, hS, F.lab_a1 e⟩
  have w2 : ∃ W, InBox3 m i j k W ∧ qle (F.d2 s W) qzero := by
    rcases h2 with e | e | e | e
    · exact ⟨P, hP, F.lab_a2 e⟩
    · exact ⟨Q, hQ, F.lab_a2 e⟩
    · exact ⟨R, hR, F.lab_a2 e⟩
    · exact ⟨S, hS, F.lab_a2 e⟩
  have w3 : ∃ W, InBox3 m i j k W ∧ qle (F.d3 s W) qzero := by
    rcases h3 with e | e | e | e
    · exact ⟨P, hP, F.lab_a3 e⟩
    · exact ⟨Q, hQ, F.lab_a3 e⟩
    · exact ⟨R, hR, F.lab_a3 e⟩
    · exact ⟨S, hS, F.lab_a3 e⟩
  obtain ⟨W1, hW1, e1⟩ := w1
  obtain ⟨W2, hW2, e2⟩ := w2
  obtain ⟨W3, hW3, e3⟩ := w3
  obtain ⟨⟨o1, _⟩, _, _⟩ := F.osc3 (s := s) hm hV hW1
  obtain ⟨_, ⟨o2, _⟩, _⟩ := F.osc3 (s := s) hm hV hW2
  obtain ⟨_, _, ⟨o3, _⟩⟩ := F.osc3 (s := s) hm hV hW3
  unfold qsub at o1 o2 o3
  exact ⟨hV, v1, by rat_linarith, v2, by rat_linarith, v3, by rat_linarith⟩

/-- The grid point. -/
def pt (m i j k : Nat) : P3 := (gp m i, gp m j, gp m k)

/-- The label-0 vertex of a tetrahedron. -/
def p4 (s : Nat) (P Q R S : P3) : P3 := pick4 (F.lab s P) (F.lab s Q) (F.lab s R) P Q R S

/-- The nearly fixed point found on the grid of step `ε_m` with shrink `s`, from the cube `(I, J, K)`: the label-0
vertex of the first fully labelled Kuhn tetrahedron. -/
def pickCube (s m I J K : Nat) : P3 :=
  cond (tXYZ (F.Lg s m) I J K)
    (F.p4 s (pt m I J K) (pt m (I + 1) J K) (pt m (I + 1) (J + 1) K) (pt m (I + 1) (J + 1) (K + 1)))
  (cond (tXZY (F.Lg s m) I J K)
    (F.p4 s (pt m I J K) (pt m (I + 1) J K) (pt m (I + 1) J (K + 1)) (pt m (I + 1) (J + 1) (K + 1)))
  (cond (tYXZ (F.Lg s m) I J K)
    (F.p4 s (pt m I J K) (pt m I (J + 1) K) (pt m (I + 1) (J + 1) K) (pt m (I + 1) (J + 1) (K + 1)))
  (cond (tYZX (F.Lg s m) I J K)
    (F.p4 s (pt m I J K) (pt m I (J + 1) K) (pt m I (J + 1) (K + 1)) (pt m (I + 1) (J + 1) (K + 1)))
  (cond (tZXY (F.Lg s m) I J K)
    (F.p4 s (pt m I J K) (pt m I J (K + 1)) (pt m (I + 1) J (K + 1)) (pt m (I + 1) (J + 1) (K + 1)))
    (F.p4 s (pt m I J K) (pt m I J (K + 1)) (pt m I (J + 1) (K + 1)) (pt m (I + 1) (J + 1) (K + 1)))))))

/-- The grid exponent for target `ε_k`. -/
def mK (k : Nat) : Nat := (k + 3) + F.ω (k + 3)

/-- The cube of the search, for target `ε_k`. -/
def cI (k : Nat) : Nat := find3I (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k)
def cJ (k : Nat) : Nat := find3J (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k)
def cK (k : Nat) : Nat := find3K (F.Lg (k + 2) (F.mK k)) (2 ^ F.mK k)

/-- **The approximate fixed point, computed.** -/
def afp3 (k : Nat) : P3 := F.pickCube (k + 2) (F.mK k) (F.cI k) (F.cJ k) (F.cK k)

/-- A grid index in `[I, I+1]` inside `[0, n]`. -/
def Ax (I n a : Nat) : Prop := a ≤ n ∧ I ≤ a ∧ a ≤ I + 1

theorem ax_lo {I n : Nat} (h : I < n) : Ax I n I := ⟨Nat.le_of_lt h, Nat.le_refl I, Nat.le_succ I⟩
theorem ax_hi {I n : Nat} (h : I < n) : Ax I n (I + 1) := ⟨h, Nat.le_succ I, Nat.le_refl (I + 1)⟩

theorem corner {m I J K a b c : Nat} (ha : Ax I (2 ^ m) a) (hb : Ax J (2 ^ m) b) (hc : Ax K (2 ^ m) c) :
    InBox3 m I J K (pt m a b c) :=
  ⟨⟨gp_mono m ha.2.1, gp_mono m ha.2.2⟩, ⟨gp_mono m hb.2.1, gp_mono m hb.2.2⟩, ⟨gp_mono m hc.2.1, gp_mono m hc.2.2⟩,
    gp_unit m ha.1, gp_unit m hb.1, gp_unit m hc.1⟩

/-- The point lies in box `(I,J,K)` and its shrunk displacement is in `[0, η]`, `η = 2ε_{k'} + ε_m`. -/
def NearG (s k' m I J K : Nat) (p : P3) : Prop :=
  InBox3 m I J K p ∧
    qle qzero (F.d1 s p) ∧ qle (F.d1 s p) (qadd (qadd (qeps k') (qeps k')) (qeps m)) ∧
    qle qzero (F.d2 s p) ∧ qle (F.d2 s p) (qadd (qadd (qeps k') (qeps k')) (qeps m)) ∧
    qle qzero (F.d3 s p) ∧ qle (F.d3 s p) (qadd (qadd (qeps k') (qeps k')) (qeps m))

/-- One fully labelled tetrahedron of the box gives `NearG` for its label-0 vertex. -/
theorem near_of {s k' m I J K : Nat} (hm : qle (qeps m) (qeps (F.ω k'))) {P Q R S : P3}
    (hP : InBox3 m I J K P) (hQ : InBox3 m I J K Q) (hR : InBox3 m I J K R) (hS : InBox3 m I J K S)
    (h : full4 (F.lab s P) (F.lab s Q) (F.lab s R) (F.lab s S) = true) :
    F.NearG s k' m I J K (F.p4 s P Q R S) :=
  F.tet_near hm hP hQ hR hS h

/-- **The picked vertex of a box with a fully labelled tetrahedron is nearly fixed** (any box, any indices). -/
theorem pick_near {s k' m I J K : Nat} (hm : qle (qeps m) (qeps (F.ω k'))) (hI : I < 2 ^ m) (hJ : J < 2 ^ m)
    (hK : K < 2 ^ m)
    (hf : tXYZ (F.Lg s m) I J K = true ∨ tXZY (F.Lg s m) I J K = true ∨ tYXZ (F.Lg s m) I J K = true ∨
      tYZX (F.Lg s m) I J K = true ∨ tZXY (F.Lg s m) I J K = true ∨ tZYX (F.Lg s m) I J K = true) :
    F.NearG s k' m I J K (F.pickCube s m I J K) := by
  have v000 := corner (ax_lo hI) (ax_lo hJ) (ax_lo hK)
  have v100 := corner (ax_hi hI) (ax_lo hJ) (ax_lo hK)
  have v010 := corner (ax_lo hI) (ax_hi hJ) (ax_lo hK)
  have v001 := corner (ax_lo hI) (ax_lo hJ) (ax_hi hK)
  have v110 := corner (ax_hi hI) (ax_hi hJ) (ax_lo hK)
  have v101 := corner (ax_hi hI) (ax_lo hJ) (ax_hi hK)
  have v011 := corner (ax_lo hI) (ax_hi hJ) (ax_hi hK)
  have v111 := corner (ax_hi hI) (ax_hi hJ) (ax_hi hK)
  unfold pickCube
  cases h1 : tXYZ (F.Lg s m) I J K with
  | true => exact F.near_of hm v000 v100 v110 v111 h1
  | false =>
  cases h2 : tXZY (F.Lg s m) I J K with
  | true => exact F.near_of hm v000 v100 v101 v111 h2
  | false =>
  cases h3 : tYXZ (F.Lg s m) I J K with
  | true => exact F.near_of hm v000 v010 v110 v111 h3
  | false =>
  cases h4 : tYZX (F.Lg s m) I J K with
  | true => exact F.near_of hm v000 v010 v011 v111 h4
  | false =>
  cases h5 : tZXY (F.Lg s m) I J K with
  | true => exact F.near_of hm v000 v001 v101 v111 h5
  | false =>
  have h6 : tZYX (F.Lg s m) I J K = true := by
    rcases hf with e | e | e | e | e | e
    · exact absurd (h1.symm.trans e) (fun c => Bool.noConfusion c)
    · exact absurd (h2.symm.trans e) (fun c => Bool.noConfusion c)
    · exact absurd (h3.symm.trans e) (fun c => Bool.noConfusion c)
    · exact absurd (h4.symm.trans e) (fun c => Bool.noConfusion c)
    · exact absurd (h5.symm.trans e) (fun c => Bool.noConfusion c)
    · exact e
  exact F.near_of hm v000 v001 v011 v111 h6

include hmap in
theorem afp3_near (k : Nat) : F.NearG (k + 2) (k + 3) (F.mK k) (F.cI k) (F.cJ k) (F.cK k) (F.afp3 k) := by
  obtain ⟨hI, hJ, hK, hf⟩ := sperner3 (F.Lg (k + 2) (F.mK k)) (F.boundary3 hmap (k + 2) (F.mK k))
  exact F.pick_near (rc_qeps_anti (Nat.le_add_left _ _)) hI hJ hK hf

include hmap in
/-- **Brouwer on the cube, approximately**: for every `k` the computed rational point `afp3 k` of the cube is moved
by at most `ε_k` in each coordinate. -/
theorem brouwer3 (k : Nat) :
    inUnit (F.afp3 k).1 ∧ inUnit (F.afp3 k).2.1 ∧ inUnit (F.afp3 k).2.2 ∧
    qclose (F.f1 (F.afp3 k).1 (F.afp3 k).2.1 (F.afp3 k).2.2) (F.afp3 k).1 (qeps k) ∧
    qclose (F.f2 (F.afp3 k).1 (F.afp3 k).2.1 (F.afp3 k).2.2) (F.afp3 k).2.1 (qeps k) ∧
    qclose (F.f3 (F.afp3 k).1 (F.afp3 k).2.1 (F.afp3 k).2.2) (F.afp3 k).2.2 (qeps k) := by
  obtain ⟨⟨_, _, _, x1, x2, x3⟩, a1, a2, b1, b2, c1, c2⟩ := F.afp3_near hmap k
  obtain ⟨⟨p0, p1⟩, ⟨q0, q1⟩, ⟨r0, r1⟩⟩ := hmap _ _ _ x1 x2 x3
  obtain ⟨t1, t2⟩ := UCFun2.total_eps k (qeps_le_add (k + 3) (F.ω (k + 3)))
  have e := qeps_succ_add (k + 2)
  have z := qeps_nonneg (k + 2)
  exact ⟨x1, x2, x3,
    UCFun2.unshrink a1 a2 (qmul_nonneg z p0) (qmul_le_mul_of_nonneg p1 z) e t1 t2,
    UCFun2.unshrink b1 b2 (qmul_nonneg z q0) (qmul_le_mul_of_nonneg q1 z) e t1 t2,
    UCFun2.unshrink c1 c2 (qmul_nonneg z r0) (qmul_le_mul_of_nonneg r1 z) e t1 t2⟩

end UCFun3

end VR.Numbers

#print axioms VR.Numbers.Sperner3.full4_pick
#print axioms VR.Numbers.osc_one
#print axioms VR.Numbers.UCFun3.boundary3
#print axioms VR.Numbers.UCFun3.osc3
#print axioms VR.Numbers.UCFun3.tet_near
#print axioms VR.Numbers.UCFun3.pick_near
#print axioms VR.Numbers.UCFun3.afp3_near
#print axioms VR.Numbers.UCFun3.brouwer3
