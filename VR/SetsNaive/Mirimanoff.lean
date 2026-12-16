-- VR/SetsNaive/Mirimanoff.lean
-- VR-Sets, naive edition — Mirimanoff's paradox (the set of all well-founded sets), the core that Hurkens'
-- simplification of Girard's paradox (Type : Type) runs through.  The curator, 2026-12-16 16:28: «Делай конечно» —
-- does ZTL's ground take "the collection of all well-founded collections" without a ladder of universes?
--
-- WF(x) := ¬ ∃y ( x ∈ y ∧ ∀z ( z ∈ y → ∃w ( w ∈ z ∧ w ∈ y ) ) )   — no set containing x has every member meeting it.
-- W := { x : WF(x) }.
--
-- MEASURED (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum, commit fcb4f95):
--   * `mirimanoff_paradox` — W ∈ W is decided in NO consistent fixed point (a PARADOX, like Russell's R ∈ R).
--     T fails on the witness S = {z : z ∈ z}; F fails because a witness for W is a witness against a member of W.
--     No explosion: the paradox is one cell; every clean cell keeps its value (`grounded_absolute`).
--   * `empty_in_W_paradox` — and ∅ ∈ W is ALSO decided in no consistent fixed point.  ∅ ∉ W is impossible (∅ has no
--     member); ∅ ∈ W is impossible because WF(∅) quantifies over Y_R = {x : R ∈ R}, whose memberships are Russell's
--     cell.  The unbounded quantifier imports Russell's dirt (the N7 leak): well-foundedness is not alive on the naive
--     layer.  It belongs on the carrier (SetsOp), as arithmetic does (N10, N15).
--
-- Axiom profile: the empty axiom list (measured at the bottom).
import VR.SetsNaive.Passport
import VR.SetsNaive.Judge

namespace VRCycle.SetsNaive

set_option genInjectivity false

-- Implication `Fm.imp φ ψ := ¬(φ ∧ ¬ψ)` is Judge's (N8).
/-- Existence, defined: `∃ φ := ¬ ∀ ¬φ` (binds index 0). -/
def Fm.ex (φ : Fm) : Fm := .neg (.all (.neg φ))

/-- The descent condition on a closed `Y`: every member of `Y` meets `Y` (body in `z`). -/
def DescB (Y : Tm) : Fm := Fm.imp (.mem (.var 0) Y) (Fm.ex (.and (.mem (.var 0) (.var 1)) (.mem (.var 0) Y)))
/-- `Desc Y` : `∀z (z ∈ Y → ∃w (w ∈ z ∧ w ∈ Y))`. -/
def Desc (Y : Tm) : Fm := .all (DescB Y)

/-- The open body of WF: `x` is index 0. -/
def WFb : Fm :=
  .neg (Fm.ex (.and (.mem (.var 1) (.var 0))
    (.all (Fm.imp (.mem (.var 0) (.var 1)) (Fm.ex (.and (.mem (.var 0) (.var 1)) (.mem (.var 0) (.var 2))))))))

/-- Mirimanoff's set: all well-founded sets. -/
def W : Tm := .abs WFb
/-- The empty set `{x : ¬⊤}`. -/
def E0 : Tm := .abs (.neg .top)
/-- All or nothing on Russell's cell: `{x : R ∈ R}`. -/
def YR : Tm := .abs (.mem R R)

theorem W_cl : Cl W := rfl
theorem S_cl : Cl S := rfl
theorem E0_cl : Cl E0 := rfl
theorem YR_cl : Cl YR := rfl

/-- The body of WF at a closed `x`: `¬ ∃y (x ∈ y ∧ Desc y)`, before the inner instantiation. -/
def A1 (X : Tm) : Fm :=
  .and (.mem X (.var 0))
    (.all (Fm.imp (.mem (.var 0) (.var 1)) (Fm.ex (.and (.mem (.var 0) (.var 1)) (.mem (.var 0) (.var 2))))))

theorem WF_inst (X : Tm) : WFb.inst X = .neg (Fm.ex (A1 X)) := rfl

theorem A1_inst {X : Tm} (hX : Cl X) (Y : Tm) : (A1 X).inst Y = .and (.mem X Y) (Desc Y) := by
  show Fm.and (.mem (Tm.subst 0 Y X) Y) (Desc Y) = _
  rw [Cl.subst hX]

theorem DescB_inst {Y : Tm} (hY : Cl Y) (Z : Tm) :
    (DescB Y).inst Z = Fm.imp (.mem Z Y) (Fm.ex (.and (.mem (.var 0) Z) (.mem (.var 0) Y))) := by
  show Fm.imp (.mem Z (Tm.subst 0 Z Y)) (Fm.ex (.and (.mem (.var 0) Z) (.mem (.var 0) (Tm.subst 1 Z Y)))) = _
  rw [Cl.subst hY, Cl.subst hY]

theorem meet_inst {Z Y : Tm} (hZ : Cl Z) (hY : Cl Y) (w : Tm) :
    (Fm.and (.mem (.var 0) Z) (.mem (.var 0) Y)).inst w = .and (.mem w Z) (.mem w Y) := by
  show Fm.and (.mem w (Tm.subst 0 w Z)) (.mem w (Tm.subst 0 w Y)) = _
  rw [Cl.subst hZ, Cl.subst hY]

/-! ### One evaluation step inside a consistent fixed point -/

section Steps
variable (M : FixPt)

theorem P_mem {b : Bool} {a : Tm} {φ : Fm} (h : M.P b (.mem a (.abs φ))) : M.P b (φ.inst a) := by
  have := (M.fix b _).mp h; cases b <;> exact this
theorem P_negT {φ : Fm} (h : M.P true (.neg φ)) : M.P false φ := (M.fix true _).mp h
theorem P_negF {φ : Fm} (h : M.P false (.neg φ)) : M.P true φ := (M.fix false _).mp h
theorem P_andT {φ ψ : Fm} (h : M.P true (.and φ ψ)) : M.P true φ ∧ M.P true ψ := (M.fix true _).mp h
theorem P_andF {φ ψ : Fm} (h : M.P false (.and φ ψ)) : M.P false φ ∨ M.P false ψ := (M.fix false _).mp h
theorem P_allT {φ : Fm} (h : M.P true (.all φ)) : ∀ c, Cl c → M.P true (φ.inst c) := (M.fix true _).mp h
theorem P_allF {φ : Fm} (h : M.P false (.all φ)) : ∃ c, Cl c ∧ M.P false (φ.inst c) := (M.fix false _).mp h

theorem P_impT {φ ψ : Fm} (h : M.P true (Fm.imp φ ψ)) : M.P false φ ∨ M.P true ψ :=
  match P_andF M (P_negT M h) with
  | .inl h => .inl h
  | .inr h => .inr (P_negF M h)
theorem P_impF {φ ψ : Fm} (h : M.P false (Fm.imp φ ψ)) : M.P true φ ∧ M.P false ψ :=
  have h' := P_andT M (P_negF M h)
  ⟨h'.1, P_negT M h'.2⟩
theorem P_exT {φ : Fm} (h : M.P true (Fm.ex φ)) : ∃ c, Cl c ∧ M.P true (φ.inst c) :=
  match P_allF M (P_negT M h) with
  | ⟨c, hc, h⟩ => ⟨c, hc, P_negF M h⟩
theorem P_exF {φ : Fm} (h : M.P false (Fm.ex φ)) : ∀ c, Cl c → M.P false (φ.inst c) :=
  fun c hc => P_negT M (P_allT M (P_negF M h) c hc)

/-- Membership in `W`, unfolded: `X ∈ W` has the status of `¬ ∃y (X ∈ y ∧ Desc y)`. -/
theorem P_inW {b : Bool} {X : Tm} (h : M.P b (.mem X W)) : M.P b (.neg (Fm.ex (A1 X))) :=
  WF_inst X ▸ P_mem M h

/-- Membership in `S = {z : z ∈ z}` is self-membership. -/
theorem P_inS {b : Bool} {c : Tm} (h : M.P b (.mem c S)) : M.P b (.mem c c) := P_mem M h

end Steps

/-! ### W ∈ W -/

/-- If `X ∈ W` holds in `M`, no closed `Y` with `X ∈ Y` and `Desc Y` both holding exists — read as: every closed `Y`
makes `X ∈ Y ∧ Desc Y` false. -/
theorem inW_kills (M : FixPt) {X : Tm} (hX : Cl X) (h : M.P true (.mem X W)) :
    ∀ Y, Cl Y → M.P false (.mem X Y) ∨ M.P false (Desc Y) := by
  intro Y hY
  have h1 := P_exF M (P_negT M (P_inW M h)) Y hY
  rw [A1_inst hX] at h1
  exact P_andF M h1

/-- **Mirimanoff's paradox is a paradox**: `W ∈ W` is decided in no consistent fixed point. -/
theorem mirimanoff_paradox : Paradox (.mem W W) := by
  intro M b h
  cases b with
  | true =>
      -- the witness S = {z : z ∈ z}: W ∈ S is W ∈ W, and every member of S meets S (in itself)
      cases inW_kills M W_cl h S S_cl with
      | inl hS => exact M.cons true _ h (P_inS M hS)
      | inr hD =>
          match P_allF M hD with
          | ⟨Z, hZ, hz⟩ =>
              rw [DescB_inst S_cl] at hz
              have hz' := P_impF M hz
              have hZZ : M.P true (.mem Z Z) := P_inS M hz'.1
              have hm := P_exF M hz'.2 Z hZ
              rw [meet_inst hZ S_cl] at hm
              cases P_andF M hm with
              | inl h1 => exact M.cons true _ hZZ h1
              | inr h2 => exact M.cons true _ hZZ (P_inS M h2)
  | false =>
      -- a witness Y for W yields some w ∈ W ∩ Y, and Y is then a witness against w
      match P_exT M (P_negF M (P_inW M h)) with
      | ⟨Y, hY, hy⟩ =>
          rw [A1_inst W_cl] at hy
          have hWY := (P_andT M hy).1
          have hD := (P_andT M hy).2
          have hstep := P_allT M hD W W_cl
          rw [DescB_inst hY] at hstep
          cases P_impT M hstep with
          | inl hF => exact M.cons true _ hWY hF
          | inr hEx =>
              match P_exT M hEx with
              | ⟨w, hw, hm⟩ =>
                  rw [meet_inst W_cl hY] at hm
                  have hwW := (P_andT M hm).1
                  have hwY := (P_andT M hm).2
                  cases inW_kills M hw hwW Y hY with
                  | inl h1 => exact M.cons true _ hwY h1
                  | inr h2 => exact M.cons true _ hD h2

/-! ### ∅ ∈ W — the concept is not alive on the naive layer -/

/-- **∅ ∈ W is a paradox too**: decided in no consistent fixed point.  F fails because ∅ has no member; T fails on
`Y_R = {x : R ∈ R}`, whose memberships are Russell's cell (`russell_paradox`). -/
theorem empty_in_W_paradox : Paradox (.mem E0 W) := by
  intro M b h
  cases b with
  | true =>
      cases inW_kills M E0_cl h YR YR_cl with
      | inl hY => exact russell_paradox M false (P_mem M hY)
      | inr hD =>
          match P_allF M hD with
          | ⟨Z, _, hz⟩ =>
              rw [DescB_inst YR_cl] at hz
              exact russell_paradox M true (P_mem M (P_impF M hz).1)
  | false =>
      match P_exT M (P_negF M (P_inW M h)) with
      | ⟨Y, hY, hy⟩ =>
          rw [A1_inst E0_cl] at hy
          have hEY := (P_andT M hy).1
          have hstep := P_allT M (P_andT M hy).2 E0 E0_cl
          rw [DescB_inst hY] at hstep
          cases P_impT M hstep with
          | inl hF => exact M.cons true _ hEY hF
          | inr hEx =>
              match P_exT M hEx with
              | ⟨w, _, hm⟩ =>
                  rw [meet_inst E0_cl hY] at hm
                  have hwE : M.P true (.neg .top) := P_mem M (P_andT M hm).1
                  exact (M.fix false .top).mp (P_negT M hwE)

/-- Both, side by side: Mirimanoff's cell is a paradox, and so is the empty set's well-foundedness. -/
theorem mirimanoff_summary : Paradox (.mem W W) ∧ Paradox (.mem E0 W) :=
  ⟨mirimanoff_paradox, empty_in_W_paradox⟩

end VRCycle.SetsNaive

#print axioms VRCycle.SetsNaive.mirimanoff_paradox
#print axioms VRCycle.SetsNaive.empty_in_W_paradox
#print axioms VRCycle.SetsNaive.mirimanoff_summary
