-- VRCycle/Numbers/RealsBrouwerN.lean
-- Brouwer on the n-CUBE, approximately, for EVERY dimension n, by `SpernerN` (2026-12-19, the curator's «Общий
-- n-мерный Брауэр … — берись»; stage N3 of addendum 53). Shaped as `RealsBrouwer3`, the dimension a parameter.
--
-- A point is a list of `n` rationals. An n-dimensional act is `n` rational functions of a point (component `d` at
-- position `d`) with one modulus of uniform continuity on [0,1]ⁿ (`UCFunN`). If it maps the rational points of the
-- cube into the cube, then for every `k` the rational point `afpN k` of the cube satisfies `|f_d − x_d| ≤ ε_k` for
-- every `d < n` — COMPUTED by the search of `SpernerN`.
--   * shrink as in 2D/3D (`dq`); label = `n − d` for the FIRST position `d` with a negative shrunk displacement, `0`
--     if there is none (`labF`); the face conditions of `SpernerN` hold on the grid of step `ε_m`    (`boundaryN`)
--   * in a fully labelled cell the first label-0 vertex has `0 ≤ dq_d ≤ η` for every `d`: some vertex of the same
--     unit box has `dq_d ≤ 0`, and in a box `dq_d` moves by at most `η = 2ε_{k'} + ε_m`                   (`near`)
--   * `|f − id| ≤ |dq| + ε_{s+1}`; with `s = k+2`, `m = (k+3) + ω(k+3)` the total is `≤ ε_k`              (`brouwerN`)
-- Not claimed: an exact fixed point (addendum 50: already 2D exact costs LLPO); `f` with real values.
-- Prediction frozen before the code: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 53 (56c6760).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsBrouwer3
import VR.Numbers.SpernerN

namespace VR.Numbers

open VR
open SpernerN (G Cell InG InC InBoxN Bnd side_of nthN cov cnt cov_ge1 findCell spernerN AllL AllL_and beqN beqN_eq
  nb firstT add_rcancel)

set_option genInjectivity false

namespace NDim

/-- `n` coordinates, all in [0,1]. -/
def InCube : Nat → List QExpr → Prop
  | 0, [] => True
  | 0, _ :: _ => False
  | _ + 1, [] => False
  | n + 1, x :: p => inUnit x ∧ InCube n p

/-- Two points within `e` in every coordinate. -/
def CloseL (e : QExpr) : List QExpr → List QExpr → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | x :: p, y :: q => qclose x y e ∧ CloseL e p q

/-- The coordinate at position `d` (`0` beyond the end). -/
def nthQ : List QExpr → Nat → QExpr
  | [], _ => qzero
  | x :: _, 0 => x
  | _ :: p, d + 1 => nthQ p d

/-- The grid point `w·ε_m`. -/
def ptm (m : Nat) (w : List Nat) : List QExpr := w.map (gp m)

theorem nth_ptm (m : Nat) : ∀ (w : List Nat) d, nthQ (ptm m w) d = gp m (nthN w d)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: w, d + 1 => nth_ptm m w d

theorem ptm_cube (m : Nat) : ∀ n (w : List Nat), InG (2 ^ m) n w → InCube n (ptm m w)
  | 0, [], _ => trivial
  | 0, _ :: _, h => absurd h (fun h => h)
  | _ + 1, [], h => absurd h (fun h => h)
  | n + 1, _ :: w, ⟨hx, hw⟩ => ⟨gp_unit m hx, ptm_cube m n w hw⟩

theorem close_zero {e : QExpr} (he : qle qzero e) : qclose qzero qzero e := by
  unfold qclose; unfold qsub; exact ⟨by rat_linarith, by rat_linarith⟩

theorem close_nth {e : QExpr} (he : qle qzero e) : ∀ p q, CloseL e p q → ∀ d, qclose (nthQ p d) (nthQ q d) e
  | [], [], _, _ => close_zero he
  | [], _ :: _, h, _ => absurd h (fun h => h)
  | _ :: _, [], h, _ => absurd h (fun h => h)
  | _ :: _, _ :: _, ⟨c, _⟩, 0 => c
  | _ :: p, _ :: q, ⟨_, h⟩, d + 1 => close_nth he p q h d

theorem closeL_mono {e e' : QExpr} (he : qle e e') : ∀ p q, CloseL e p q → CloseL e' p q
  | [], [], _ => trivial
  | [], _ :: _, h => absurd h (fun h => h)
  | _ :: _, [], h => absurd h (fun h => h)
  | _ :: p, _ :: q, ⟨c, h⟩ => ⟨qclose_mono c he, closeL_mono he p q h⟩

theorem box_cl (m : Nat) {v a b : Nat} (ha : a = v ∨ a = v + 1) (hb : b = v ∨ b = v + 1) :
    qclose (gp m a) (gp m b) (qeps m) := by
  have lo : ∀ x, (x = v ∨ x = v + 1) → v ≤ x := fun x h => by
    rcases h with e | e <;> rw [e]
    · exact Nat.le_refl v
    · exact Nat.le_succ v
  have hi : ∀ x, (x = v ∨ x = v + 1) → x ≤ v + 1 := fun x h => by
    rcases h with e | e <;> rw [e]
    · exact Nat.le_succ v
    · exact Nat.le_refl (v + 1)
  exact box_close (gp_mono m (lo a ha)) (gp_mono m (hi a ha)) (gp_mono m (lo b hb)) (gp_mono m (hi b hb))

/-- **Two corners of one unit box are within one step** in every coordinate. -/
theorem box_closeL (m : Nat) : ∀ (v w w' : List Nat), InBoxN v w → InBoxN v w' → CloseL (qeps m) (ptm m w) (ptm m w')
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, h => absurd h (fun h => h)
  | [], _ :: _, _, h, _ => absurd h (fun h => h)
  | _ :: _, [], _, h, _ => absurd h (fun h => h)
  | _ :: _, _ :: _, [], _, h => absurd h (fun h => h)
  | _ :: vs, _ :: w, _ :: w', ⟨ha, hw⟩, ⟨hb, hw'⟩ => ⟨box_cl m ha hb, box_closeL m vs w w' hw hw'⟩

-- ── the label: `r` for the first negative position, counting down ─────────────────────────────────────────────────
/-- From position `i` with `r` positions left: `r` if position `i` is negative, else the label of the rest. -/
def labF (neg : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | i, r + 1 => cond (neg i) (r + 1) (labF neg (i + 1) r)

theorem labF_le (neg : Nat → Bool) : ∀ i r, labF neg i r ≤ r
  | _, 0 => Nat.le_refl 0
  | i, r + 1 => by
    show cond (neg i) (r + 1) (labF neg (i + 1) r) ≤ r + 1
    cases neg i
    · exact Nat.le_trans (labF_le neg (i + 1) r) (Nat.le_succ r)
    · exact Nat.le_refl _

theorem shift_idx (i d : Nat) : i + 1 + d = i + (d + 1) := Nat.succ_add i d

theorem labF_ne (neg : Nat → Bool) : ∀ d i c r, c + 1 + d = r → neg (i + d) = false → labF neg i r ≠ c + 1
  | 0, i, c, _, e, h => by
    rw [← e]
    show cond (neg i) (c + 1) (labF neg (i + 1) c) ≠ c + 1
    have h' : neg i = false := h
    rw [h']
    intro z
    have z' : labF neg (i + 1) c = c + 1 := z
    have a := labF_le neg (i + 1) c
    rw [z'] at a; exact Nat.lt_irrefl c a
  | d + 1, i, c, _, e, h => by
    rw [← e]
    show cond (neg i) (c + 1 + d + 1) (labF neg (i + 1) (c + 1 + d)) ≠ c + 1
    cases neg i
    · exact labF_ne neg d (i + 1) c (c + 1 + d) rfl (by rw [shift_idx]; exact h)
    · intro z
      have z' : c + 1 + d + 1 = c + 1 := z
      have a : c + 1 < c + 1 + d + 1 := Nat.lt_succ_of_le (Nat.le_add_right (c + 1) d)
      rw [z'] at a; exact Nat.lt_irrefl _ a

theorem labF_ge (neg : Nat → Bool) : ∀ d i c r, c + 1 + d = r → neg (i + d) = true → c + 1 ≤ labF neg i r
  | 0, i, c, _, e, h => by
    rw [← e]
    show c + 1 ≤ cond (neg i) (c + 1) (labF neg (i + 1) c)
    have h' : neg i = true := h
    rw [h']; exact Nat.le_refl _
  | d + 1, i, c, _, e, h => by
    rw [← e]
    show c + 1 ≤ cond (neg i) (c + 1 + d + 1) (labF neg (i + 1) (c + 1 + d))
    cases neg i
    · exact labF_ge neg d (i + 1) c (c + 1 + d) rfl (by rw [shift_idx]; exact h)
    · exact Nat.le_trans (Nat.le_add_right (c + 1) d) (Nat.le_succ _)

theorem labF_pos (neg : Nat → Bool) : ∀ r i c, labF neg i r = c + 1 → ∃ d, c + 1 + d = r ∧ neg (i + d) = true
  | 0, _, _, z => Nat.noConfusion z
  | r + 1, i, c, z => by
    revert z
    show cond (neg i) (r + 1) (labF neg (i + 1) r) = c + 1 → ∃ d, c + 1 + d = r + 1 ∧ neg (i + d) = true
    cases hn : neg i with
    | true => intro z; exact ⟨0, z.symm, hn⟩
    | false =>
      intro z
      obtain ⟨d, e, h⟩ := labF_pos neg r (i + 1) c z
      exact ⟨d + 1, congrArg Nat.succ e, by rw [← shift_idx]; exact h⟩

theorem labF_zero (neg : Nat → Bool) : ∀ r i, labF neg i r = 0 → ∀ d, d < r → neg (i + d) = false
  | 0, _, _, _, hd => absurd hd (Nat.not_succ_le_zero _)
  | r + 1, i, z, d, hd => by
    revert z
    show cond (neg i) (r + 1) (labF neg (i + 1) r) = 0 → neg (i + d) = false
    cases hn : neg i with
    | true => intro z; exact Nat.noConfusion z
    | false =>
      intro z
      cases d with
      | zero => exact hn
      | succ d => rw [← shift_idx]; exact labF_zero neg r (i + 1) z d (Nat.lt_of_succ_lt_succ hd)

theorem labF_ne0 (neg : Nat → Bool) {d c r : Nat} (e : c + 1 + d = r) (h : neg d = false) : labF neg 0 r ≠ c + 1 :=
  labF_ne neg d 0 c r e (by rw [Nat.zero_add]; exact h)

theorem labF_ge0 (neg : Nat → Bool) {d c r : Nat} (e : c + 1 + d = r) (h : neg d = true) : c + 1 ≤ labF neg 0 r :=
  labF_ge neg d 0 c r e (by rw [Nat.zero_add]; exact h)

-- ── small arithmetic ──────────────────────────────────────────────────────────────────────────────────────────────
theorem add_lcancel {a x y : Nat} (h : a + x = a + y) : x = y :=
  add_rcancel a (by rw [Nat.add_comm x a, Nat.add_comm y a]; exact h)

theorem lt_of_pos_add {c d n : Nat} (e : c + 1 + d = n) : d < n := by
  have a : d + 1 ≤ c + 1 + d := by rw [Nat.add_comm (c + 1) d]; exact Nat.succ_le_succ (Nat.le_add_right d c)
  rw [e] at a; exact a

theorem pos_add_of_lt {d n : Nat} (h : d < n) : ∃ c, c + 1 + d = n := by
  obtain ⟨k, e⟩ := Nat.le.dest h
  refine ⟨k, ?_⟩
  rw [← e, Nat.add_right_comm k 1 d, Nat.add_right_comm d 1 k, Nat.add_comm k d]

/-- The first entry with label `t`, when the count of `t` is positive. -/
theorem firstT_ex {P : List Nat → Prop} (L : List Nat → Nat) (t : Nat) (d : List Nat) :
    ∀ l, AllL P l → SpernerN.ge1 (cnt t (l.map L)) = true →
      P (firstT (fun w => beqN t (L w)) d l) ∧ L (firstT (fun w => beqN t (L w)) d l) = t
  | [], _, h => Bool.noConfusion h
  | a :: l, ⟨p, H⟩, h => by
    show P (cond (beqN t (L a)) a (firstT (fun w => beqN t (L w)) d l)) ∧
      L (cond (beqN t (L a)) a (firstT (fun w => beqN t (L w)) d l)) = t
    cases hb : beqN t (L a) with
    | true => exact ⟨p, (beqN_eq hb).symm⟩
    | false =>
      have h' : SpernerN.ge1 (cnt t (l.map L)) = true := by
        revert h
        show SpernerN.ge1 (cond (beqN t (L a)) (cnt t (l.map L) + 1) (cnt t (l.map L))) = true → _
        rw [hb]; exact id
      exact firstT_ex L t d l H h'

end NDim

open NDim

/-- **An n-dimensional act**: `n` rational functions of a point (component `d` at position `d`), one modulus of
uniform continuity on [0,1]ⁿ. -/
structure UCFunN (n : Nat) where
  f : Nat → List QExpr → QExpr
  ω : Nat → Nat
  hω : ∀ k p q, InCube n p → InCube n q → CloseL (qeps (ω k)) p q → ∀ d, d < n → qclose (f d p) (f d q) (qeps k)

namespace UCFunN

variable {n : Nat} (F : UCFunN n)

/-- The shrunk displacement at position `d`. -/
def dq (s : Nat) (p : List QExpr) (d : Nat) : QExpr := shr s (F.f d p) (nthQ p d)

/-- Position `d` is negative. -/
def neg (s : Nat) (p : List QExpr) (d : Nat) : Bool := nb (qleB qzero (F.dq s p d))

/-- The label: `n − d` for the first negative position `d`, `0` if none. -/
def lab (s : Nat) (p : List QExpr) : Nat := labF (F.neg s p) 0 n

/-- The labels on the grid of step `ε_m`. -/
def Lg (s m : Nat) (w : List Nat) : Nat := F.lab s (ptm m w)

variable (hmap : ∀ p, InCube n p → ∀ d, d < n → inUnit (F.f d p))

include hmap in
/-- **The face conditions of `SpernerN` hold** for the labels of the shrunk displacement. -/
theorem boundaryN (s m : Nat) : Bnd (2 ^ m) n (F.Lg s m) :=
  ⟨fun w _ => labF_le _ 0 n,
    side_of (2 ^ m) n (F.Lg s m) (fun c d w e hw => by
      have hf := hmap _ (ptm_cube m n w hw) d (lt_of_pos_add e)
      refine ⟨fun h0 => labF_ne0 (F.neg s (ptm m w)) e ?_, fun hN => labF_ge0 (F.neg s (ptm m w)) e ?_⟩
      · have hx : qEq (nthQ (ptm m w) d) qzero := by rw [nth_ptm, h0]; exact qEq_refl _
        show nb (qleB qzero (shr s (F.f d (ptm m w)) (nthQ (ptm m w) d))) = false
        unfold shr; rw [UCFun2.sign_lo s hf hx]; rfl
      · have hx : qEq (nthQ (ptm m w) d) qone := by rw [nth_ptm, hN]; exact gp_pow m
        show nb (qleB qzero (shr s (F.f d (ptm m w)) (nthQ (ptm m w) d))) = true
        unfold shr; rw [UCFun2.sign_hi s hf hx]; rfl)⟩

/-- **In a fully labelled cell a label-0 vertex is nearly fixed by the shrunk map**: `0 ≤ dq_d ≤ η` for every `d`. -/
theorem near {s k' m : Nat} (hm : qle (qeps m) (qeps (F.ω k'))) {v V : List Nat} (S : List (List Nat))
    (hS : AllL (fun w => InG (2 ^ m) n w ∧ InBoxN v w) S) (hcov : cov n (S.map (F.Lg s m)) = true)
    (hV : InG (2 ^ m) n V ∧ InBoxN v V) (hV0 : F.Lg s m V = 0) (d : Nat) (hd : d < n) :
    qle qzero (F.dq s (ptm m V) d) ∧ qle (F.dq s (ptm m V) d) (qadd (qadd (qeps k') (qeps k')) (qeps m)) := by
  obtain ⟨c, ec⟩ := pos_add_of_lt hd
  have hc : c + 1 ≤ n := by have a := Nat.le_add_right (c + 1) d; rw [ec] at a; exact a
  obtain ⟨⟨hWg, hWb⟩, hW⟩ := firstT_ex (F.Lg s m) (c + 1) [] S hS (cov_ge1 hcov hc)
  obtain ⟨d', e', hn⟩ := labF_pos _ n 0 c hW
  have dd : d' = d := add_lcancel (e'.trans ec.symm)
  rw [dd, Nat.zero_add] at hn
  have wneg : qle (F.dq s (ptm m (firstT (fun w => beqN (c + 1) (F.Lg s m w)) [] S)) d) qzero := by
    cases hq : qleB qzero (F.dq s (ptm m (firstT (fun w => beqN (c + 1) (F.Lg s m w)) [] S)) d) with
    | true =>
      have z : F.neg s (ptm m (firstT (fun w => beqN (c + 1) (F.Lg s m w)) [] S)) d = false := by
        show nb (qleB qzero _) = false; rw [hq]; rfl
      rw [z] at hn; exact Bool.noConfusion hn
    | false => exact (qle_total qzero _).resolve_left (qleB_false hq)
  have vz := labF_zero _ n 0 hV0 d hd
  rw [Nat.zero_add] at vz
  have vpos : qle qzero (F.dq s (ptm m V) d) := by
    cases hq : qleB qzero (F.dq s (ptm m V) d) with
    | true => exact qleB_true hq
    | false =>
      have z : F.neg s (ptm m V) d = true := by show nb (qleB qzero _) = true; rw [hq]; rfl
      rw [z] at vz; exact Bool.noConfusion vz
  have cl := box_closeL m v V _ hV.2 hWb
  have o := osc_one s (F.hω k' _ _ (ptm_cube m n V hV.1) (ptm_cube m n _ hWg) (closeL_mono hm _ _ cl) d hd)
    (close_nth (qeps_nonneg m) _ _ cl d)
  obtain ⟨o1, _⟩ := o
  unfold qsub at o1
  exact ⟨vpos, by unfold dq at *; rat_linarith⟩

/-- The grid exponent for precision `k`. -/
def mK (k : Nat) : Nat := (k + 3) + F.ω (k + 3)

/-- The fully labelled cell, FOUND by the search of `SpernerN`. -/
def cell (k : Nat) : List (List Nat) := findCell (2 ^ F.mK k) n (F.Lg (k + 2) (F.mK k))

/-- Its first label-0 vertex. -/
def v0 (k : Nat) : List Nat := firstT (fun w => beqN 0 (F.Lg (k + 2) (F.mK k) w)) [] (F.cell k)

/-- **The approximate fixed point**, computed. -/
def afpN (k : Nat) : List QExpr := ptm (F.mK k) (F.v0 k)

include hmap in
theorem afpN_near (k : Nat) : InCube n (F.afpN k) ∧ ∀ d, d < n →
    qle qzero (F.dq (k + 2) (F.afpN k) d) ∧
    qle (F.dq (k + 2) (F.afpN k) d) (qadd (qadd (qeps (k + 3)) (qeps (k + 3))) (qeps (F.mK k))) := by
  obtain ⟨⟨_, hg, v, _, hb⟩, hcov⟩ := spernerN (2 ^ F.mK k) n (F.Lg (k + 2) (F.mK k)) (F.boundaryN hmap (k + 2) (F.mK k))
  have hS := AllL_and _ hg hb
  obtain ⟨hV, hV0⟩ := firstT_ex (F.Lg (k + 2) (F.mK k)) 0 [] _ hS (cov_ge1 hcov (Nat.zero_le n))
  exact ⟨ptm_cube _ n _ hV.1, F.near (rc_qeps_anti (Nat.le_add_left _ _)) _ hS hcov hV hV0⟩

include hmap in
/-- **Brouwer on the n-cube, approximately**: for every `k` the computed rational point `afpN k` of the cube is
moved by at most `ε_k` in every coordinate. -/
theorem brouwerN (k : Nat) :
    InCube n (F.afpN k) ∧ ∀ d, d < n → qclose (F.f d (F.afpN k)) (nthQ (F.afpN k) d) (qeps k) := by
  obtain ⟨hc, H⟩ := F.afpN_near hmap k
  refine ⟨hc, fun d hd => ?_⟩
  obtain ⟨a1, a2⟩ := H d hd
  obtain ⟨p0, p1⟩ := hmap _ hc d hd
  obtain ⟨t1, t2⟩ := UCFun2.total_eps k (qeps_le_add (k + 3) (F.ω (k + 3)))
  have e := qeps_succ_add (k + 2)
  have z := qeps_nonneg (k + 2)
  exact UCFun2.unshrink a1 a2 (qmul_nonneg z p0) (qmul_le_mul_of_nonneg p1 z) e t1 t2

end UCFunN

end VR.Numbers

#print axioms VR.Numbers.NDim.labF_pos
#print axioms VR.Numbers.NDim.box_closeL
#print axioms VR.Numbers.UCFunN.boundaryN
#print axioms VR.Numbers.UCFunN.near
#print axioms VR.Numbers.UCFunN.afpN_near
#print axioms VR.Numbers.UCFunN.brouwerN
