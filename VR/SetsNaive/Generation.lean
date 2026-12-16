-- VR/SetsNaive/Generation.lean
-- VR-Sets — N20: a principle of ACTS, taken whole, is clean (the curator, 2026-12-16 16:56: «Делай»).
--
-- The thread: actual infinity = a principle taken by one act as a totality.  N15 measured the DESCRIPTION route:
-- ω à la Dedekind ("in every inductive set") has NO earned member at all — the description surveys the whole
-- universe and Russell's dirt leaks in; N19 (Mirimanoff) showed the same leak for "all well-founded sets".
-- Here the GENERATION route, on a carrier of objects made by acts:
--   a principle = a start and a step; membership in the generated totality is evaluated on ZTL ground —
--   the least fixed point of the jump  T: x is the start, or the step of a T;  F: x is not the start, and every
--   predecessor of x is F.  Nothing surveys the universe: the F side asks only about x's own predecessors.
--
-- MEASURED (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 2, commit d5c95f7):
--   * `consistent`        — any principle: no object is both T and F;
--   * `clean`             — a FREE principle (the step never returns to the start and is injective) over objects
--                           each made by finitely many acts (`Acc`): EVERY object is earned T or earned F;
--   * `absolute`          — a clean value is the same in EVERY consistent fixed point: the totality is one object,
--                           not a choice among models;
--   * `whole_induction`   — one act on the whole: what the start has and every step keeps, all of the totality has;
--   * `numerals_clean`    — instance: finite act-trees (`e`, `pair`), the numerals 0 = e, n+1 = pair n e;
--   * `loop_free`, `given_not_acc` — the loop principle IS free; what fails is Acc: freedom alone does not clean;
--   * `loop_quarantine`, `loop_underdetermined` — an object NOT made by acts (a self-loop: step c = c) sits in a dirty
--                           cell, and it is the truth-teller's kind (UNDERDETERMINED), not Russell's (PARADOX).
--   * `act_vs_description` — the three side by side, with N15.
-- Honest calibration: that freely generated, well-founded totalities have decided membership is known mathematics
-- (inductive definitions); what is new here is only its placement on ZTL's ground next to N15/N19 — description
-- leaks, generation does not, and the dirt sits exactly where acts do not reach.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.SetsNaive.OmegaN

namespace VRCycle.SetsNaive.Gen

set_option genInjectivity false

/-- A principle of acts: a start and a step. -/
structure Principle (α : Type) where
  start : α
  step : α → α

/-- The jump: one step of evaluation of "x is in the generated totality". -/
def Jump {α : Type} (G : Principle α) (P : Bool → α → Prop) : Bool → α → Prop
  | true, x => x = G.start ∨ ∃ y, x = G.step y ∧ P true y
  | false, x => ¬ x = G.start ∧ ∀ y, x = G.step y → P false y

/-- Membership on ZTL ground: the least fixed point of the jump. -/
inductive Mem {α : Type} (G : Principle α) : Bool → α → Prop where
  | inStart {x : α} : x = G.start → Mem G true x
  | inStep {x : α} (y : α) : x = G.step y → Mem G true y → Mem G true x
  | out {x : α} : ¬ x = G.start → (∀ y, x = G.step y → Mem G false y) → Mem G false x

section General
variable {α : Type} (G : Principle α)

theorem mem_fix : ∀ (b : Bool) (x : α), Mem G b x ↔ Jump G (Mem G) b x
  | true, _ => ⟨fun h => match h with
                  | .inStart e => Or.inl e
                  | .inStep y e h => Or.inr ⟨y, e, h⟩,
                fun h => match h with
                  | Or.inl e => .inStart e
                  | Or.inr ⟨y, e, h⟩ => .inStep y e h⟩
  | false, _ => ⟨fun h => match h with | .out a f => ⟨a, f⟩, fun h => .out h.1 h.2⟩

/-- **Consistency** (any principle): no object is both in and out. -/
theorem consistent : ∀ {b : Bool} {x : α}, Mem G b x → Mem G (!b) x → False := by
  intro b x h
  induction h with
  | inStart e => intro h'; cases h' with | out a _ => exact a e
  | inStep y e _ ih => intro h'; cases h' with | out _ f => exact ih (f y e)
  | out a _ ih => intro h'; cases h' with
      | inStart e => exact a e
      | inStep y e h => exact ih y e h

/-- A consistent fixed point of the jump. -/
structure Fix where
  P : Bool → α → Prop
  fix : ∀ b x, P b x ↔ Jump G P b x
  cons : ∀ x, P true x → P false x → False

/-- The grounded register as a fixed point. -/
def Fix.least : Fix G := ⟨Mem G, mem_fix G, fun _ h h' => consistent G h h'⟩

/-- `Mem` lies below every consistent fixed point. -/
theorem mem_least (M : Fix G) : ∀ {b : Bool} {x : α}, Mem G b x → M.P b x := by
  intro b x h
  induction h with
  | inStart e => exact (M.fix true _).mpr (Or.inl e)
  | inStep y e _ ih => exact (M.fix true _).mpr (Or.inr ⟨y, e, ih⟩)
  | out a _ ih => exact (M.fix false _).mpr ⟨a, ih⟩

/-- **Absoluteness**: a grounded value holds in every consistent fixed point, its opposite in none. -/
theorem absolute (M : Fix G) {b : Bool} {x : α} (h : Mem G b x) : M.P b x ∧ ¬ M.P (!b) x := by
  refine ⟨mem_least G M h, fun h' => ?_⟩
  cases b with
  | true => exact M.cons x (mem_least G M h) h'
  | false => exact M.cons x h' (mem_least G M h)

/-- **One act on the whole**: what the start has and every step keeps, the whole totality has. -/
theorem whole_induction (Q : α → Prop) (h0 : Q G.start) (hs : ∀ y, Q y → Q (G.step y)) :
    ∀ {x : α}, Mem G true x → Q x := by
  have key : ∀ {b : Bool} {x : α}, Mem G b x → b = true → Q x := by
    intro b x h
    induction h with
    | inStart e => intro _; subst e; exact h0
    | inStep y e _ ih => intro _; subst e; exact hs y (ih rfl)
    | out _ _ _ => intro hb; cases hb
  intro x h
  exact key h rfl

/-- `y` is an immediate predecessor of `x`: `x` is made from `y` by one step. -/
def Pred (y x : α) : Prop := x = G.step y

/-- A FREE principle: the step never returns to the start, the step is injective, and every object can be read as
the start, a step, or neither. -/
structure Free : Prop where
  disj : ∀ y, ¬ G.step y = G.start
  inj : ∀ {y y' : α}, G.step y = G.step y' → y = y'
  read : ∀ x, x = G.start ∨ (∃ y, x = G.step y) ∨ (¬ x = G.start ∧ ∀ y, ¬ x = G.step y)

/-- **A free principle over objects made by finitely many acts is clean**: every such object is earned T or
earned F — no dirty cell. -/
theorem clean (hF : Free G) : ∀ x, Acc (Pred G) x → Mem G true x ∨ Mem G false x := by
  intro x hx
  induction hx with
  | intro x _ ih =>
    match hF.read x with
    | Or.inl hs => exact Or.inl (.inStart hs)
    | Or.inr (Or.inl ⟨y, hy⟩) =>
        match ih y hy with
        | Or.inl hT => exact Or.inl (.inStep y hy hT)
        | Or.inr hFy =>
            exact Or.inr (.out (fun hs => hF.disj y (hy.symm.trans hs))
              (fun y' hy' => (hF.inj (hy.symm.trans hy')) ▸ hFy))
    | Or.inr (Or.inr ⟨hn, hns⟩) => exact Or.inr (.out hn (fun y hy => absurd hy (hns y)))

end General

/-! ### Instance: finite act-trees and the numerals -/

/-- Objects made by acts: the empty act and pairing. -/
inductive ActTree where
  | e : ActTree
  | pair : ActTree → ActTree → ActTree

/-- The numerals: 0 = e, n+1 = pair n e. -/
def NumG : Principle ActTree := ⟨.e, fun t => .pair t .e⟩

theorem num_free : Free NumG where
  disj := fun y h => by change ActTree.pair y .e = ActTree.e at h; cases h
  inj := fun {y y'} h => by change ActTree.pair y .e = ActTree.pair y' .e at h; cases h; rfl
  read := fun x => match x with
    | .e => Or.inl rfl
    | .pair a .e => Or.inr (Or.inl ⟨a, rfl⟩)
    | .pair a (.pair c d) => Or.inr (Or.inr
        ⟨fun h => (by change ActTree.pair a (.pair c d) = ActTree.e at h; cases h),
         fun y h => (by change ActTree.pair a (.pair c d) = ActTree.pair y .e at h; cases h)⟩)

/-- Every act-tree is made by finitely many acts. -/
theorem acc_all (t : ActTree) : Acc (Pred NumG) t := by
  induction t with
  | e => exact Acc.intro _ (fun y h => by change ActTree.e = ActTree.pair y .e at h; cases h)
  | pair a b iha _ =>
      exact Acc.intro _ (fun y h => by
        have hay : a = y := ActTree.noConfusion (h : ActTree.pair a b = ActTree.pair y .e) (fun ha _ => ha)
        subst hay; exact iha)

/-- **The numerals, taken whole, are clean**: every act-tree is earned in or earned out. -/
theorem numerals_clean : ∀ t : ActTree, Mem NumG true t ∨ Mem NumG false t :=
  fun t => clean NumG num_free t (acc_all t)

/-- 2 = pair (pair e e) e is in; pair e (pair e e) is out — both earned. -/
theorem two_in : Mem NumG true (.pair (.pair .e .e) .e) := .inStep _ rfl (.inStep _ rfl (.inStart rfl))
theorem junk_out : Mem NumG false (.pair .e (.pair .e .e)) :=
  .out (fun h => by change ActTree.pair .e (.pair .e .e) = ActTree.e at h; cases h)
    (fun y h => by change ActTree.pair .e (.pair .e .e) = ActTree.pair y .e at h; cases h)

/-! ### An object not made by acts: the self-loop -/

/-- A carrier with one object that is GIVEN, not made: its step is itself. -/
inductive LoopCarrier where
  | given : LoopCarrier
  | made : ActTree → LoopCarrier

def loopStep : LoopCarrier → LoopCarrier
  | .given => .given
  | .made t => .made (.pair t .e)

def LoopG : Principle LoopCarrier := ⟨.made .e, loopStep⟩

theorem loop_aux : ∀ {b : Bool} {x : LoopCarrier}, Mem LoopG b x → x = .given → False := by
  intro b x h
  induction h with
  | inStart e => intro hx; subst hx; change LoopCarrier.given = LoopCarrier.made .e at e; cases e
  | inStep y e _ ih =>
      intro hx; subst hx
      cases y with
      | given => exact ih rfl
      | made t => change LoopCarrier.given = LoopCarrier.made (.pair t .e) at e; cases e
  | out _ _ ih => intro hx; subst hx; exact ih .given rfl rfl

/-- **The given object is quarantined**: neither in nor out in the grounded register. -/
theorem loop_quarantine : ¬ Mem LoopG true .given ∧ ¬ Mem LoopG false .given :=
  ⟨fun h => loop_aux h rfl, fun h => loop_aux h rfl⟩

/-- The loop principle IS free — freedom alone does not clean; what fails is that the given object is not made by
finitely many acts. -/
theorem loop_free : Free LoopG where
  disj := fun y h => by cases y <;> cases h
  inj := fun {y y'} h => by
    cases y <;> cases y' <;> first | rfl | (cases h; rfl) | (cases h)
  read := fun x => match x with
    | .given => Or.inr (Or.inl ⟨.given, rfl⟩)
    | .made .e => Or.inl rfl
    | .made (.pair a .e) => Or.inr (Or.inl ⟨.made a, rfl⟩)
    | .made (.pair a (.pair c d)) => Or.inr (Or.inr
        ⟨fun h => (by cases h), fun y h => (by cases y <;> cases h)⟩)

/-- **The given object is not made by acts**: it has no finite construction (no `Acc`). -/
theorem given_not_acc : ∀ x, Acc (Pred LoopG) x → ¬ x = .given := by
  intro x hx
  induction hx with
  | intro x _ ih => intro hx; subst hx; exact ih .given rfl rfl

/-- The least fixed point above the seed "the given object has value `s`". -/
inductive MemS (s : Bool) : Bool → LoopCarrier → Prop where
  | seed : MemS s s .given
  | inStart {x : LoopCarrier} : x = LoopG.start → MemS s true x
  | inStep {x : LoopCarrier} (y : LoopCarrier) : x = LoopG.step y → MemS s true y → MemS s true x
  | out {x : LoopCarrier} : ¬ x = LoopG.start → (∀ y, x = LoopG.step y → MemS s false y) → MemS s false x

theorem memS_given {s : Bool} : ∀ {b : Bool} {x : LoopCarrier}, MemS s b x → x = .given → b = s := by
  intro b x h
  induction h with
  | seed => intro _; rfl
  | inStart e => intro hx; subst hx; change LoopCarrier.given = LoopCarrier.made .e at e; cases e
  | inStep y e _ ih =>
      intro hx; subst hx
      cases y with
      | given => exact ih rfl
      | made t => change LoopCarrier.given = LoopCarrier.made (.pair t .e) at e; cases e
  | out _ _ ih => intro hx; subst hx; exact ih .given rfl rfl

theorem given_ne_start : ¬ (LoopCarrier.given = LoopG.start) := by
  intro h; change LoopCarrier.given = LoopCarrier.made .e at h; cases h

theorem pred_given {y : LoopCarrier} (e : LoopCarrier.given = LoopG.step y) : y = .given := by
  cases y with
  | given => rfl
  | made t => change LoopCarrier.given = LoopCarrier.made (.pair t .e) at e; cases e

theorem memS_fix (s : Bool) : ∀ (b : Bool) (x : LoopCarrier), MemS s b x ↔ Jump LoopG (MemS s) b x := by
  intro b x
  constructor
  · intro h
    cases h with
    | seed =>
        cases s with
        | true => exact Or.inr ⟨.given, rfl, .seed⟩
        | false => exact ⟨given_ne_start, fun y e => by have := pred_given e; subst this; exact .seed⟩
    | inStart e => exact Or.inl e
    | inStep y e h => exact Or.inr ⟨y, e, h⟩
    | out a f => exact ⟨a, f⟩
  · intro h
    cases b with
    | true =>
        match h with
        | Or.inl e => exact .inStart e
        | Or.inr ⟨y, e, h⟩ => exact .inStep y e h
    | false => exact .out h.1 h.2

theorem memS_cons (s : Bool) : ∀ {b : Bool} {x : LoopCarrier}, MemS s b x → MemS s (!b) x → False := by
  intro b x h
  induction h with
  | seed => intro h'; have := memS_given h' rfl; cases s <;> cases this
  | inStart e => intro h'; cases h' with
      | out a _ => exact a e
      | seed => exact given_ne_start e
  | inStep y e _ ih => intro h'; cases h' with
      | out _ f => exact ih (f y e)
      | seed => have := pred_given e; subst this; exact ih .seed
  | out a _ ih => intro h'; cases h' with
      | inStart e => exact a e
      | inStep y e h => exact ih y e h
      | seed => exact ih .given rfl .seed

def Fix.seeded (s : Bool) : Fix LoopG :=
  ⟨MemS s, memS_fix s, fun _ h h' => memS_cons s h h'⟩

/-- **The given object is UNDERDETERMINED** (the truth-teller's kind, not a paradox): one consistent fixed point
puts it in, another keeps it out — a stipulation is owed, and either one is consistent. -/
theorem loop_underdetermined :
    (∃ M : Fix LoopG, M.P true .given) ∧ (∃ M : Fix LoopG, M.P false .given) :=
  ⟨⟨Fix.seeded true, MemS.seed⟩, ⟨Fix.seeded false, MemS.seed⟩⟩

/-- **Act versus description**, side by side: the numerals generated by acts are clean on every act-tree; ω by
description (N15) has no earned member at all; and the one object not made by acts is the only dirt. -/
theorem act_vs_description :
    (∀ t : ActTree, Mem NumG true t ∨ Mem NumG false t) ∧
    (∀ x : Tm, Cl x → ¬ Val true (.mem x natω)) ∧
    (¬ Mem LoopG true .given ∧ ¬ Mem LoopG false .given) :=
  ⟨numerals_clean, fun _ hx => omega_no_earned_member hx, loop_quarantine⟩

end VRCycle.SetsNaive.Gen

#print axioms VRCycle.SetsNaive.Gen.consistent
#print axioms VRCycle.SetsNaive.Gen.absolute
#print axioms VRCycle.SetsNaive.Gen.whole_induction
#print axioms VRCycle.SetsNaive.Gen.clean
#print axioms VRCycle.SetsNaive.Gen.numerals_clean
#print axioms VRCycle.SetsNaive.Gen.loop_quarantine
#print axioms VRCycle.SetsNaive.Gen.loop_free
#print axioms VRCycle.SetsNaive.Gen.given_not_acc
#print axioms VRCycle.SetsNaive.Gen.loop_underdetermined
#print axioms VRCycle.SetsNaive.Gen.act_vs_description
