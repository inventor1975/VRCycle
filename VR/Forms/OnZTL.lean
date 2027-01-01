-- VR-Forms on ZTL: the formal register read by what is earned.
--
-- The curator, 2027-01-01: VR stands on ZTL, and VR-Forms must stand there too.  Until this file the formal register T₁ had the ordinary rules
-- of derivation (`ConservativityComprehension.lean`), and with them Russell's class is ruinous unless comprehension is restricted
-- (`UnrestrictedComprehension.lean`).  Here nothing is restricted.  A description ⌜{x : ψ}⌝ may be ANY: nested, about descriptions, about
-- itself.  A statement is EARNED (`Val true`), REFUTED (`Val false`) or neither, which is ZTL's dirty cell: the least reading that
-- grounds every statement in the operational register below (the grounded register of `SetsNaive/Ground.lean`, now with VR's own sets under it).
--
-- The operational register is a parameter, `Base`: objects, with membership and identity earned or refuted.  `opBase` is VR's universe `OpSet`, where
-- sets are Aczel's graphs, nested and, if one likes, members of themselves.
--
-- PROVED, on `[]`:
--   `comprehension`      a ∈ ⌜{x : ψ}⌝ has exactly the status of ψ(a), for every ψ and every a, a itself a description or not;
--   `consistent`         nothing is both earned and refuted;
--   `russell_open`, `russell_permanent`   ⌜R⌝ ∈ ⌜R⌝ is neither, and no consistent reading whatever decides it;
--   `conservative`       THEOREM III.1 ON ZTL: a statement of the operational register has the same status in the formal one as by itself.  No
--                        hypothesis: the earlier form had to assume that π sends axioms to theorems;
--   `modus_ponens`, `first_axiom_open`    earned statements pass along an earned implication; the first axiom of the ordinary calculus, φ → (ψ → φ), is
--                        not earned at φ = ⌜R⌝ ∈ ⌜R⌝: this is where the ruinous derivation stops;
--   `Realises`           an operational set realises a description if it has the members the description earns.  `empty_realised`,
--                        `pair_realised`, `union_realised`; and `russell_not_realised` is now a THEOREM about R: no set of VR realises it.  (In
--                        `Examples.lean` the same words are a label of a closed list, proved by `id`.)
--   `quine_not_in_russell`, `empty_in_russell`   R does its work on VR's sets: the set that contains itself is out, ∅ is in.
--
-- NOT CLAIMED: identity of two descriptions, and a description as a member of an operational set, are left open here (never earned, never refuted).
import VR.SetsOp.Pointed
import VR.SetsOp.Builder
import VR.SetsOp.Closure

namespace VR.Forms.OnZTL

open VRCycle.SetsOp

set_option genInjectivity false

universe u

mutual
/-- Terms: a bound variable, an operational object, a description ⌜{x : φ}⌝ -/
inductive Tm (I : Type u) where
  | var : Nat → Tm I
  | op : I → Tm I
  | abs : Fm I → Tm I
/-- Statements.  `all` runs over the operational objects, `every` over all closed terms, descriptions included. -/
inductive Fm (I : Type u) where
  | top : Fm I
  | mem : Tm I → Tm I → Fm I
  | eq : Tm I → Tm I → Fm I
  | neg : Fm I → Fm I
  | and : Fm I → Fm I → Fm I
  | all : Fm I → Fm I
  | every : Fm I → Fm I
end

variable {I : Type u}

mutual
/-- put the closed term c for the index k -/
def Tm.subst (k : Nat) (c : Tm I) : Tm I → Tm I
  | .var n => if n = k then c else .var n
  | .op i => .op i
  | .abs φ => .abs (Fm.subst (k + 1) c φ)
def Fm.subst (k : Nat) (c : Tm I) : Fm I → Fm I
  | .top => .top
  | .mem a b => .mem (Tm.subst k c a) (Tm.subst k c b)
  | .eq a b => .eq (Tm.subst k c a) (Tm.subst k c b)
  | .neg φ => .neg (Fm.subst k c φ)
  | .and φ ψ => .and (Fm.subst k c φ) (Fm.subst k c ψ)
  | .all φ => .all (Fm.subst (k + 1) c φ)
  | .every φ => .every (Fm.subst (k + 1) c φ)
end

mutual
def Tm.closedAt (d : Nat) : Tm I → Bool
  | .var n => Nat.blt n d
  | .op _ => true
  | .abs φ => Fm.closedAt (d + 1) φ
def Fm.closedAt (d : Nat) : Fm I → Bool
  | .top => true
  | .mem a b => Tm.closedAt d a && Tm.closedAt d b
  | .eq a b => Tm.closedAt d a && Tm.closedAt d b
  | .neg φ => Fm.closedAt d φ
  | .and φ ψ => Fm.closedAt d φ && Fm.closedAt d ψ
  | .all φ => Fm.closedAt (d + 1) φ
  | .every φ => Fm.closedAt (d + 1) φ
end

/-- a closed term: an object of the formal register -/
def Cl (t : Tm I) : Prop := Tm.closedAt 0 t = true

abbrev Fm.inst (φ : Fm I) (c : Tm I) : Fm I := φ.subst 0 c

/-- THE OPERATIONAL REGISTER: what is earned and what is refuted of its objects -/
structure Base (I : Type u) where
  mem : Bool → I → I → Prop
  eq : Bool → I → I → Prop
  mem_one : ∀ i j, mem true i j → mem false i j → False
  eq_one : ∀ i j, eq true i j → eq false i j → False

/-- one step of evaluation from an assignment P -/
def Jump (B : Base I) (P : Bool → Fm I → Prop) : Bool → Fm I → Prop
  | b, .top => b = true
  | b, .mem a t => match t with
    | .abs φ => P b (φ.inst a)
    | .op j => match a with
      | .op i => B.mem b i j
      | .var _ => False
      | .abs _ => False
    | .var _ => False
  | b, .eq a t => match a with
    | .op i => match t with
      | .op j => B.eq b i j
      | .var _ => False
      | .abs _ => False
    | .var _ => False
    | .abs _ => False
  | b, .neg φ => P (!b) φ
  | b, .and φ ψ => match b with
    | true => P true φ ∧ P true ψ
    | false => P false φ ∨ P false ψ
  | b, .all φ => match b with
    | true => ∀ i, P true (φ.inst (.op i))
    | false => ∃ i, P false (φ.inst (.op i))
  | b, .every φ => match b with
    | true => ∀ c, Cl c → P true (φ.inst c)
    | false => ∃ c, Cl c ∧ P false (φ.inst c)

/-- **earned (true) and refuted (false)**: the least reading grounded in the operational register -/
inductive Val (B : Base I) : Bool → Fm I → Prop where
  | top : Val B true .top
  | opMem {b i j} : B.mem b i j → Val B b (.mem (.op i) (.op j))
  | opEq {b i j} : B.eq b i j → Val B b (.eq (.op i) (.op j))
  | comp {b a φ} : Val B b (φ.inst a) → Val B b (.mem a (.abs φ))
  | neg {b φ} : Val B (!b) φ → Val B b (.neg φ)
  | andT {φ ψ} : Val B true φ → Val B true ψ → Val B true (.and φ ψ)
  | andL {φ ψ} : Val B false φ → Val B false (.and φ ψ)
  | andR {φ ψ} : Val B false ψ → Val B false (.and φ ψ)
  | allT {φ} : (∀ i, Val B true (φ.inst (.op i))) → Val B true (.all φ)
  | allF {φ} (i : I) : Val B false (φ.inst (.op i)) → Val B false (.all φ)
  | everyT {φ} : (∀ c, Cl c → Val B true (φ.inst c)) → Val B true (.every φ)
  | everyF {φ} (c : Tm I) : Cl c → Val B false (φ.inst c) → Val B false (.every φ)

variable {B : Base I}

/-- the reading is a fixed point of the step -/
theorem val_step {b : Bool} {φ : Fm I} (h : Val B b φ) : Jump B (Val B) b φ := by
  cases h with
  | top => exact rfl
  | opMem h => exact h
  | opEq h => exact h
  | comp h => exact h
  | neg h => exact h
  | andT h1 h2 => exact ⟨h1, h2⟩
  | andL h => exact Or.inl h
  | andR h => exact Or.inr h
  | allT h => exact h
  | allF i h => exact ⟨i, h⟩
  | everyT h => exact h
  | everyF c hc h => exact ⟨c, hc, h⟩

/-- and the least one: below every reading closed under the step -/
theorem val_least (P : Bool → Fm I → Prop) (hP : ∀ b φ, Jump B P b φ → P b φ) : ∀ {b φ}, Val B b φ → P b φ := by
  intro b φ h
  induction h with
  | top => exact hP _ _ rfl
  | opMem h => exact hP _ _ h
  | opEq h => exact hP _ _ h
  | comp _ ih => exact hP _ _ ih
  | neg _ ih => exact hP _ _ ih
  | andT _ _ i1 i2 => exact hP true _ ⟨i1, i2⟩
  | andL _ ih => exact hP false _ (Or.inl ih)
  | andR _ ih => exact hP false _ (Or.inr ih)
  | allT _ ih => exact hP true _ ih
  | allF i _ ih => exact hP false _ ⟨i, ih⟩
  | everyT _ ih => exact hP true _ ih
  | everyF c hc _ ih => exact hP false _ ⟨c, hc, ih⟩

/-! ## 1. Comprehension without restriction, and consistency -/

/-- **a ∈ ⌜{x : ψ}⌝ has exactly the status of ψ(a)**, whatever ψ and a are -/
theorem comprehension (b : Bool) (a : Tm I) (ψ : Fm I) : Val B b (.mem a (.abs ψ)) ↔ Val B b (ψ.inst a) :=
  ⟨fun h => val_step h, .comp⟩

theorem val_neg (b : Bool) (φ : Fm I) : Val B b (.neg φ) ↔ Val B (!b) φ := ⟨fun h => val_step h, .neg⟩

theorem clash (B : Base I) : ∀ {b φ}, Val B b φ → Val B (!b) φ → False := by
  intro b φ h
  induction h with
  | top => intro h'; exact Bool.noConfusion (val_step h' : (!true) = true)
  | @opMem b i j h =>
    intro h'
    have h2 : B.mem (!b) i j := val_step h'
    cases b with
    | true => exact B.mem_one i j h h2
    | false => exact B.mem_one i j h2 h
  | @opEq b i j h =>
    intro h'
    have h2 : B.eq (!b) i j := val_step h'
    cases b with
    | true => exact B.eq_one i j h h2
    | false => exact B.eq_one i j h2 h
  | comp _ ih => intro h'; exact ih (val_step h')
  | neg _ ih => intro h'; exact ih (val_step h')
  | andT _ _ i1 i2 =>
    intro h'
    cases h' with
    | andL h => exact i1 h
    | andR h => exact i2 h
  | andL _ ih => intro h'; cases h' with | andT h _ => exact ih h
  | andR _ ih => intro h'; cases h' with | andT _ h => exact ih h
  | allT _ ih => intro h'; cases h' with | allF i h => exact ih i h
  | allF i _ ih => intro h'; cases h' with | allT h => exact ih (h i)
  | everyT _ ih => intro h'; cases h' with | everyF c hc h => exact ih c hc h
  | everyF c hc _ ih => intro h'; cases h' with | everyT h => exact ih (h c hc)

/-- **nothing is both earned and refuted**, Russell's class and all -/
theorem consistent (φ : Fm I) (h : Val B true φ) (h' : Val B false φ) : False := clash B h h'

/-! ## 2. Russell -/

/-- x ∉ x -/
def rus : Fm I := .neg (.mem (.var 0) (.var 0))
/-- ⌜R⌝ = ⌜{x : x ∉ x}⌝ -/
def R : Tm I := .abs rus

theorem R_inst : (rus : Fm I).inst R = .neg (.mem R R) := rfl

theorem R_closed : Cl (R : Tm I) := rfl

theorem bool_ne_not : ∀ b : Bool, b ≠ !b
  | true => fun h => Bool.noConfusion h
  | false => fun h => Bool.noConfusion h

/-- a consistent reading closed under evaluation, be it the least or not -/
structure Reading (B : Base I) where
  P : Bool → Fm I → Prop
  step : ∀ b φ, P b φ → Jump B P b φ
  back : ∀ b φ, Jump B P b φ → P b φ
  one : ∀ φ, P true φ → P false φ → False

/-- **no consistent reading decides whether R is a member of itself**: the refusal is permanent -/
theorem russell_permanent (M : Reading B) (b : Bool) : ¬ M.P b (.mem R R) := by
  intro h
  have h1 : M.P b (.neg (.mem R R)) := M.step b (.mem R R) h
  have h2 : M.P (!b) (.mem R R) := M.step b (.neg (.mem R R)) h1
  cases b with
  | true => exact M.one _ h h2
  | false => exact M.one _ h2 h

/-- the earned and refuted are such a reading -/
def least (B : Base I) : Reading B where
  P := Val B
  step := fun _ _ h => val_step h
  back := fun b φ h => by
    cases φ with
    | top => cases b with
      | true => exact .top
      | false => exact Bool.noConfusion (h : false = true)
    | mem a t => cases t with
      | var _ => exact False.elim h
      | abs φ => exact .comp h
      | op j => cases a with
        | op i => exact .opMem h
        | var _ => exact False.elim h
        | abs _ => exact False.elim h
    | eq a t => cases a with
      | var _ => exact False.elim h
      | abs _ => exact False.elim h
      | op i => cases t with
        | op j => exact .opEq h
        | var _ => exact False.elim h
        | abs _ => exact False.elim h
    | neg φ => exact .neg h
    | and φ ψ => cases b with
      | true => exact .andT h.1 h.2
      | false => cases h with
        | inl h => exact .andL h
        | inr h => exact .andR h
    | all φ => cases b with
      | true => exact .allT h
      | false => exact match h with | ⟨i, h⟩ => .allF i h
    | every φ => cases b with
      | true => exact .everyT h
      | false => exact match h with | ⟨c, hc, h⟩ => .everyF c hc h
  one := consistent

/-- **⌜R⌝ ∈ ⌜R⌝ is neither earned nor refuted** -/
theorem russell_open (b : Bool) : ¬ Val B b (.mem R R) := russell_permanent (least B) b

/-! ## 3. What still passes, and where the ruinous derivation stops -/

/-- φ → ψ, as not (φ and not ψ) -/
def imp (φ ψ : Fm I) : Fm I := .neg (.and φ (.neg ψ))

/-- **earned statements pass along an earned implication** -/
theorem modus_ponens {φ ψ : Fm I} (h : Val B true (imp φ ψ)) (hφ : Val B true φ) : Val B true ψ := by
  have h1 : Val B false (.and φ (.neg ψ)) := (val_neg true _).1 h
  cases h1 with
  | andL h2 => exact (consistent φ hφ h2).elim
  | andR h2 => exact (val_neg false ψ).1 h2

/-- **the first axiom of the ordinary calculus, φ → (ψ → φ), is not earned** where φ says ⌜R⌝ ∈ ⌜R⌝ and ψ is earned -/
theorem first_axiom_open : ¬ Val B true (imp (.mem R R) (imp .top (.mem (R : Tm I) R))) := by
  intro h
  have h1 := (val_neg true _).1 h
  cases h1 with
  | andL h2 => exact russell_open false h2
  | andR h2 =>
    have h3 : Val B true (imp .top (.mem R R)) := (val_neg false _).1 h2
    exact russell_open true (modus_ponens h3 .top)

/-! ## 4. Theorem III.1 on ZTL: the formal register adds nothing to the operational one -/

/-- a place in an operational statement: a variable or an object -/
inductive Pl (I : Type u) where
  | var : Nat → Pl I
  | op : I → Pl I

/-- the statements of the operational register: no descriptions in them -/
inductive F0 (I : Type u) where
  | top : F0 I
  | mem : Pl I → Pl I → F0 I
  | eq : Pl I → Pl I → F0 I
  | neg : F0 I → F0 I
  | and : F0 I → F0 I → F0 I
  | all : F0 I → F0 I

def put (i : I) (e : Nat → I) : Nat → I
  | 0 => i
  | n + 1 => e n

def Pl.at (e : Nat → I) : Pl I → I
  | .var n => e n
  | .op i => i

/-- their status BY ITSELF, without any formal register -/
def Status (B : Base I) : Bool → F0 I → (Nat → I) → Prop
  | b, .top, _ => b = true
  | b, .mem x y, e => B.mem b (x.at e) (y.at e)
  | b, .eq x y, e => B.eq b (x.at e) (y.at e)
  | b, .neg φ, e => Status B (!b) φ e
  | true, .and φ ψ, e => Status B true φ e ∧ Status B true ψ e
  | false, .and φ ψ, e => Status B false φ e ∨ Status B false ψ e
  | true, .all φ, e => ∀ i, Status B true φ (put i e)
  | false, .all φ, e => ∃ i, Status B false φ (put i e)

def shift : Tm I → Tm I
  | .var n => .var (n + 1)
  | .op i => .op i
  | .abs φ => .abs φ

/-- the variable n under d quantifiers: bound, or the object the environment gives it -/
def look : Nat → (Nat → I) → Nat → Tm I
  | 0, e, n => .op (e n)
  | _ + 1, _, 0 => .var 0
  | d + 1, e, n + 1 => shift (look d e n)

def upPl (d : Nat) (e : Nat → I) : Pl I → Tm I
  | .var n => look d e n
  | .op i => .op i

/-- the same statement in the formal register -/
def up (d : Nat) (e : Nat → I) : F0 I → Fm I
  | .top => .top
  | .mem x y => .mem (upPl d e x) (upPl d e y)
  | .eq x y => .eq (upPl d e x) (upPl d e y)
  | .neg φ => .neg (up d e φ)
  | .and φ ψ => .and (up d e φ) (up d e ψ)
  | .all φ => .all (up (d + 1) e φ)

theorem subst_shift (i : I) (d : Nat) : ∀ (d' : Nat) (e : Nat → I) (n : Nat),
    Tm.subst (d + 1) (.op i) (shift (look d' e n)) = shift (Tm.subst d (.op i) (look d' e n)) := by
  have key : ∀ t : Tm I, (∀ φ, t ≠ .abs φ) → Tm.subst (d + 1) (.op i) (shift t) = shift (Tm.subst d (.op i) t) := by
    intro t ht
    cases t with
    | var n =>
      show (if n + 1 = d + 1 then Tm.op i else .var (n + 1)) = shift (if n = d then .op i else .var n)
      by_cases h : n = d
      · rw [if_pos h, if_pos (congrArg Nat.succ h)]; rfl
      · rw [if_neg h, if_neg (fun e => h (Nat.succ.inj e))]; rfl
    | op _ => rfl
    | abs φ => exact absurd rfl (ht φ)
  have flat : ∀ (d' : Nat) (e : Nat → I) (n : Nat) (φ : Fm I), look d' e n ≠ .abs φ := by
    intro d'
    induction d' with
    | zero => intro e n φ h; have h' : Tm.op (e n) = .abs φ := h; cases h'
    | succ d' ih =>
      intro e n φ h
      cases n with
      | zero => have h' : (Tm.var 0 : Tm I) = .abs φ := h; cases h'
      | succ n =>
        have h' : shift (look d' e n) = .abs φ := h
        have q := ih e n
        revert h' q
        cases look d' e n with
        | var m => intro h' _; have h2 : (Tm.var (m + 1) : Tm I) = .abs φ := h'; cases h2
        | op j => intro h' _; have h2 : Tm.op j = .abs φ := h'; cases h2
        | abs ψ => intro _ q; exact q ψ rfl
  exact fun d' e n => key _ (flat d' e n)

theorem look_subst (i : I) (e : Nat → I) : ∀ d n, Tm.subst d (.op i) (look (d + 1) e n) = look d (put i e) n
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | d + 1, n + 1 => by
    show Tm.subst (d + 1) (.op i) (shift (look (d + 1) e n)) = shift (look d (put i e) n)
    rw [subst_shift i d (d + 1) e n, look_subst i e d n]

theorem upPl_subst (i : I) (e : Nat → I) (d : Nat) : ∀ x : Pl I, Tm.subst d (.op i) (upPl (d + 1) e x) = upPl d (put i e) x
  | .var n => look_subst i e d n
  | .op _ => rfl

theorem up_subst (i : I) (e : Nat → I) : ∀ (φ : F0 I) (d : Nat), Fm.subst d (.op i) (up (d + 1) e φ) = up d (put i e) φ
  | .top, _ => rfl
  | .mem x y, d => by
    show Fm.mem (Tm.subst d _ _) (Tm.subst d _ _) = Fm.mem _ _
    rw [upPl_subst, upPl_subst]
  | .eq x y, d => by
    show Fm.eq (Tm.subst d _ _) (Tm.subst d _ _) = Fm.eq _ _
    rw [upPl_subst, upPl_subst]
  | .neg φ, d => congrArg Fm.neg (up_subst i e φ d)
  | .and φ ψ, d => by
    show Fm.and (Fm.subst d _ _) (Fm.subst d _ _) = Fm.and _ _
    rw [up_subst i e φ d, up_subst i e ψ d]
  | .all φ, d => congrArg Fm.all (up_subst i e φ (d + 1))

theorem upPl_zero (e : Nat → I) : ∀ x : Pl I, upPl 0 e x = .op (x.at e)
  | .var _ => rfl
  | .op _ => rfl

/-- **THEOREM III.1 ON ZTL.**  A statement of the operational register is earned (refuted) in the formal register, with all its descriptions, exactly
when it is earned (refuted) by itself. -/
theorem conservative (B : Base I) : ∀ (φ : F0 I) (e : Nat → I) (b : Bool), Val B b (up 0 e φ) ↔ Status B b φ e := by
  intro φ
  induction φ with
  | top =>
    intro e b
    exact ⟨fun h => val_step h, fun h => by have h' : b = true := h; rw [h']; exact .top⟩
  | mem x y =>
    intro e b
    show Val B b (.mem (upPl 0 e x) (upPl 0 e y)) ↔ B.mem b (x.at e) (y.at e)
    rw [upPl_zero, upPl_zero]; exact ⟨fun h => val_step h, .opMem⟩
  | eq x y =>
    intro e b
    show Val B b (.eq (upPl 0 e x) (upPl 0 e y)) ↔ B.eq b (x.at e) (y.at e)
    rw [upPl_zero, upPl_zero]; exact ⟨fun h => val_step h, .opEq⟩
  | neg φ ih => intro e b; exact ⟨fun h => (ih e (!b)).1 (val_step h), fun h => .neg ((ih e (!b)).2 h)⟩
  | and φ ψ i1 i2 =>
    intro e b
    cases b with
    | true =>
      exact ⟨fun h => have j : _ ∧ _ := val_step h; ⟨(i1 e true).1 j.1, (i2 e true).1 j.2⟩,
        fun h => .andT ((i1 e true).2 h.1) ((i2 e true).2 h.2)⟩
    | false =>
      exact ⟨fun h => match (val_step h : _ ∨ _) with
          | .inl h => .inl ((i1 e false).1 h)
          | .inr h => .inr ((i2 e false).1 h),
        fun h => match h with
          | .inl h => .andL ((i1 e false).2 h)
          | .inr h => .andR ((i2 e false).2 h)⟩
  | all φ ih =>
    intro e b
    have one : ∀ i, (up 1 e φ).inst (.op i) = up 0 (put i e) φ := fun i => up_subst i e φ 0
    cases b with
    | true =>
      constructor
      · intro h i
        have j : Val B true ((up 1 e φ).inst (.op i)) := (val_step h : ∀ i, _) i
        rw [one i] at j; exact (ih _ true).1 j
      · intro h
        refine .allT fun i => ?_
        show Val B true ((up 1 e φ).inst (.op i))
        rw [one i]; exact (ih _ true).2 (h i)
    | false =>
      constructor
      · intro h
        have ⟨i, j⟩ := (val_step h : ∃ i, Val B false ((up 1 e φ).inst (.op i)))
        rw [one i] at j; exact ⟨i, (ih _ false).1 j⟩
      · intro ⟨i, h⟩
        refine .allF i ?_
        show Val B false ((up 1 e φ).inst (.op i))
        rw [one i]; exact (ih _ false).2 h

/-! ## 5. Over VR's own sets -/

/-- the operational register of VR: sets as graphs, membership and identity witnessed -/
def opBase : Base OpSet.{0} where
  mem := fun b x y => match b with
    | true => x.Mem y
    | false => ¬ x.Mem y
  eq := fun b x y => match b with
    | true => x.Equiv y
    | false => ¬ x.Equiv y
  mem_one := fun _ _ h h' => h' h
  eq_one := fun _ _ h h' => h' h

/-- **the operational set s realises the description ⌜{x : ψ}⌝**: its members are the objects the description earns -/
def Realises (s : OpSet.{0}) (ψ : Fm OpSet.{0}) : Prop := ∀ x : OpSet.{0}, Val opBase true (.mem (.op x) (.abs ψ)) ↔ x.Mem s

def or (φ ψ : Fm I) : Fm I := .neg (.and (.neg φ) (.neg ψ))

theorem val_or (φ ψ : Fm I) : Val B true (or φ ψ) ↔ Val B true φ ∨ Val B true ψ := by
  constructor
  · intro h
    have h1 := (val_neg true _).1 h
    cases h1 with
    | andL h => exact .inl ((val_neg false φ).1 h)
    | andR h => exact .inr ((val_neg false ψ).1 h)
  · intro h
    exact .neg (match h with
      | .inl h => .andL (.neg h)
      | .inr h => .andR (.neg h))

/-- ⌜∅⌝ = ⌜{x : not ⊤}⌝ -/
theorem empty_realised : Realises OpSet.empty (.neg .top) := fun x =>
  ⟨fun h => Bool.noConfusion (val_step ((val_neg true _).1 ((comprehension true _ _).1 h)) : (!true) = true),
    fun h => (OpSet.not_mem_empty x h).elim⟩

/-- ⌜{a, b}⌝ = ⌜{x : x = a or x = b}⌝ -/
theorem pair_realised (a b : OpSet.{0}) : Realises (OpSet.pair a b) (or (.eq (.var 0) (.op a)) (.eq (.var 0) (.op b))) := fun x =>
  (comprehension true _ _).trans ((val_or _ _).trans
    ⟨fun h => (OpSet.mem_pair x a b).2 (match h with
        | .inl h => .inl (val_step h)
        | .inr h => .inr (val_step h)),
      fun h => match (OpSet.mem_pair x a b).1 h with
        | .inl h => .inl (.opEq (B := opBase) (b := true) h)
        | .inr h => .inr (.opEq (B := opBase) (b := true) h)⟩)

/-- ⌜⋃a⌝ = ⌜{x : some y in a has x}⌝ -/
theorem union_realised (a : OpSet.{0}) :
    Realises a.union (.neg (.all (.neg (.and (.mem (.var 0) (.op a)) (.mem (.var 1) (.var 0)))))) := fun x => by
  refine (comprehension true _ _).trans ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (val_neg true _).1 h
    have ⟨y, h2⟩ := (val_step h1 : ∃ y, _)
    have h3 := (val_neg false _).1 h2
    have h4 : _ ∧ _ := val_step h3
    exact (OpSet.mem_union a x).2 ⟨y, val_step h4.1, val_step h4.2⟩
  · have ⟨y, hy, hx⟩ := (OpSet.mem_union a x).1 h
    exact .neg (.allF y (.neg (.andT (.opMem (B := opBase) (b := true) hy) (.opMem (B := opBase) (b := true) hx))))

/-- **no set of VR realises Russell's description** -/
theorem russell_not_realised (s : OpSet.{0}) : ¬ Realises s rus := by
  intro h
  have out : ¬ s.Mem s := fun m => by
    have h1 : Val opBase true (.mem (.op s) (.abs rus)) := (h s).2 m
    have h2 : Val opBase false (.mem (.op s) (.op s)) := (val_neg true _).1 ((comprehension true _ _).1 h1)
    exact (val_step h2 : ¬ s.Mem s) m
  exact out ((h s).1 (.comp (.neg (.opMem (B := opBase) (b := false) out))))

/-- R does its work on VR's sets: ∅ is not a member of itself, so it is in … -/
theorem empty_in_russell : Val opBase true (.mem (.op OpSet.empty) R) :=
  .comp (.neg (.opMem (B := opBase) (b := false) (OpSet.not_mem_empty OpSet.empty)))

/-- … and the set that is its own member is out -/
theorem quine_not_in_russell : Val opBase false (.mem (.op OpSet.quine) R) :=
  .comp (.neg (.opMem (B := opBase) (b := true) OpSet.quine_self_mem))

#print axioms comprehension
#print axioms consistent
#print axioms russell_permanent
#print axioms russell_open
#print axioms modus_ponens
#print axioms first_axiom_open
#print axioms conservative
#print axioms empty_realised
#print axioms pair_realised
#print axioms union_realised
#print axioms russell_not_realised
#print axioms empty_in_russell
#print axioms quine_not_in_russell

end VR.Forms.OnZTL
