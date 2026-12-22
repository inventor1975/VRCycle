-- VR/SetsOp/Boxes.lean
-- Boxes and their principles (the curator's view of operational infinity, 2026-12-22): from inside a box its infinity is only
-- potential; from outside there is the principle that builds it, finite and total.  If two principles are isomorphic, whatever
-- is in the boxes is equal.  Predictions frozen first: notes_limits/PREDICTION_20261222.md, B1–B5.
--
-- §1 SETS.  Isomorphic rules give the same set of VR (`equiv_of_sameRule`).  The converse fails: one set may have different
--    rules (`quine_equiv_loop2`, `quine_not_sameRule_loop2`).
-- §2 ACTIONS.  Any action goes through an isomorphism of boxes, the answers agree (`carry_agrees`), no other action agrees
--    (`carry_unique`), there-and-back is the original (`carry_back`), and the swap works both ways (`swap`).
-- §3 EVERYTHING ELSE.  Every first-order sentence about the actions holds in one box exactly when it holds in the other
--    (`sentence_iff`).
-- §4 THE EXAMPLE.  n ↔ 2n between the numbers and the even numbers keeps the ordinary addition (`double_add`); no isomorphism
--    keeps the ordinary multiplications (`no_iso_mul`); carried along, the multiplication does agree, and the unit goes with
--    the principle, not with the things in the box (`carried_unit`, `borrowed_no_unit`).
--
-- NOT CLAIMED: novelty (this is transport of structure); that an isomorphism can be found when nobody presents it; that it
-- answers a question about a whole box — it moves the answer from one box to the other, it does not give it.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.SetsOp.Pointed

namespace VRCycle.SetsOp

set_option genInjectivity false
universe u v w

-- ============================================================
-- §1.  Isomorphic rules, one set
-- ============================================================

/-- An isomorphism of the rules of two sets: of their graphs, point to point. -/
structure OpSet.SameRule (x y : OpSet.{u}) where
  to : x.V → y.V
  back : y.V → x.V
  back_to : ∀ a, back (to a) = a
  to_back : ∀ b, to (back b) = b
  edge : ∀ a b, x.E a b ↔ y.E (to a) (to b)
  point : to x.pt = y.pt

/-- **Isomorphic rules give the same set.** -/
theorem OpSet.equiv_of_sameRule {x y : OpSet.{u}} (h : x.SameRule y) : x.Equiv y := by
  refine ⟨fun a b => h.to a = b, h.point, ?_⟩
  intro a b hab
  subst hab
  refine ⟨fun a' e => ⟨h.to a', (h.edge a' a).1 e, rfl⟩, fun b' e => ⟨h.back b', ?_, h.to_back b'⟩⟩
  exact (h.edge (h.back b') a).2 (Eq.subst (motive := fun c => y.E c (h.to a)) (h.to_back b').symm e)

/-- A loop on two vertices: another rule than the Quine atom's. -/
def OpSet.loop2 : OpSet.{0} := ⟨Bool, fun _ _ => True, false⟩

/-- … and the same set. -/
theorem OpSet.quine_equiv_loop2 : OpSet.quine.{0}.Equiv OpSet.loop2 :=
  ⟨fun _ _ => True, trivial, fun _ _ _ =>
    ⟨fun _ _ => ⟨false, trivial, trivial⟩, fun _ _ => ⟨PUnit.unit, trivial, trivial⟩⟩⟩

/-- **The converse fails**: one set, two rules that are not isomorphic. -/
theorem OpSet.quine_not_sameRule_loop2 (h : OpSet.quine.{0}.SameRule OpSet.loop2) : False :=
  Bool.noConfusion ((h.to_back false).symm.trans (h.to_back true))

-- ============================================================
-- §2.  Boxes, actions, and the swap
-- ============================================================

/-- A box: its things, and when two of them count as the same. -/
structure Box where
  Thing : Type u
  same : Thing → Thing → Prop
  refl : ∀ a, same a a
  symm : ∀ {a b}, same a b → same b a
  trans : ∀ {a b c}, same a b → same b c → same a c

/-- An isomorphism of two boxes, presented as rules in both directions. -/
structure Pass (A : Box.{u}) (B : Box.{v}) where
  to : A.Thing → B.Thing
  back : B.Thing → A.Thing
  to_same : ∀ {a a'}, A.same a a' → B.same (to a) (to a')
  back_same : ∀ {b b'}, B.same b b' → A.same (back b) (back b')
  back_to : ∀ a, A.same (back (to a)) a
  to_back : ∀ b, B.same (to (back b)) b

/-- The same isomorphism, read the other way. -/
def Pass.flip {A : Box.{u}} {B : Box.{v}} (p : Pass A B) : Pass B A :=
  ⟨p.back, p.to, p.back_same, p.to_same, p.to_back, p.back_to⟩

/-- Actions on a box: for every name `k` a rule taking two things to a third, blind to the difference between same things. -/
structure Acts (K : Type w) (A : Box.{u}) where
  run : K → A.Thing → A.Thing → A.Thing
  run_same : ∀ k {a a' b b'}, A.same a a' → A.same b b' → A.same (run k a b) (run k a' b')

section
variable {K : Type w} {A : Box.{u}} {B : Box.{v}}

/-- The answers of `F` and `G` agree through `p`. -/
def Agrees (p : Pass A B) (F : Acts K A) (G : Acts K B) : Prop :=
  ∀ k a a', B.same (p.to (F.run k a a')) (G.run k (p.to a) (p.to a'))

/-- Two actions on one box that always answer the same. -/
def SameActs (F G : Acts K A) : Prop := ∀ k a a', A.same (F.run k a a') (G.run k a a')

/-- The action of `A` carried into `B`: go back, act there, return. -/
def carry (p : Pass A B) (F : Acts K A) : Acts K B where
  run k b b' := p.to (F.run k (p.back b) (p.back b'))
  run_same := fun k {_ _ _ _} h h' => p.to_same (F.run_same k (p.back_same h) (p.back_same h'))

/-- **The answers agree** after the action is carried. -/
theorem carry_agrees (p : Pass A B) (F : Acts K A) : Agrees p F (carry p F) := fun k a a' =>
  p.to_same (F.run_same k (A.symm (p.back_to a)) (A.symm (p.back_to a')))

/-- **Only the carried action agrees**: whether two GIVEN actions match through `p` is a question about them, not a gift of `p`. -/
theorem carry_unique (p : Pass A B) (F : Acts K A) (G : Acts K B) : Agrees p F G ↔ SameActs (carry p F) G :=
  ⟨fun h k b b' => B.trans (h k (p.back b) (p.back b')) (G.run_same k (p.to_back b) (p.to_back b')),
   fun h k a a' => B.trans (carry_agrees p F k a a') (h k (p.to a) (p.to a'))⟩

/-- **There and back** is the original action. -/
theorem carry_back (p : Pass A B) (F : Acts K A) : SameActs (carry p.flip (carry p F)) F := fun k a a' =>
  A.trans (p.back_to _) (F.run_same k (p.back_to a) (p.back_to a'))

/-- **The swap.**  Give each box the other's actions: `A` with the actions of `B` matches `B`, and `B` with the actions of `A`
matches `A`. -/
theorem swap (p : Pass A B) (F : Acts K A) (G : Acts K B) :
    Agrees p (carry p.flip G) G ∧ Agrees p.flip (carry p F) F :=
  ⟨(carry_unique p _ G).2 (carry_back p.flip G), (carry_unique p.flip _ F).2 (carry_back p F)⟩

theorem Agrees.flip {p : Pass A B} {F : Acts K A} {G : Acts K B} (h : Agrees p F G) : Agrees p.flip G F := fun k b b' =>
  A.trans (p.back_same (B.symm ((carry_unique p F G).1 h k b b'))) (p.back_to _)

end

-- ============================================================
-- §3.  Everything that can be said about the actions
-- ============================================================

/-- Expressions: a variable, or an action on two expressions. -/
inductive Expr (K : Type w) where
  | var : Nat → Expr K
  | act : K → Expr K → Expr K → Expr K

/-- Sentences about the actions; `all` and `some` bind variable 0. -/
inductive Sentence (K : Type w) where
  | eq : Expr K → Expr K → Sentence K
  | no : Sentence K
  | both : Sentence K → Sentence K → Sentence K
  | either : Sentence K → Sentence K → Sentence K
  | to : Sentence K → Sentence K → Sentence K
  | all : Sentence K → Sentence K
  | some : Sentence K → Sentence K

/-- Put `a` in front of the values of the variables. -/
def push {X : Type u} (a : X) (e : Nat → X) : Nat → X
  | 0 => a
  | n + 1 => e n

section
variable {K : Type w} {A : Box.{u}} {B : Box.{v}}

def Expr.value (F : Acts K A) (e : Nat → A.Thing) : Expr K → A.Thing
  | .var n => e n
  | .act k s t => F.run k (s.value F e) (t.value F e)

/-- What a sentence says about a box with its actions. -/
def Sentence.Holds (F : Acts K A) : Sentence K → (Nat → A.Thing) → Prop
  | .eq s t, e => A.same (s.value F e) (t.value F e)
  | .no, _ => False
  | .both φ ψ, e => φ.Holds F e ∧ ψ.Holds F e
  | .either φ ψ, e => φ.Holds F e ∨ ψ.Holds F e
  | .to φ ψ, e => φ.Holds F e → ψ.Holds F e
  | .all φ, e => ∀ a, φ.Holds F (push a e)
  | .some φ, e => ∃ a, φ.Holds F (push a e)

theorem value_moves {p : Pass A B} {F : Acts K A} {G : Acts K B} (h : Agrees p F G) {e : Nat → A.Thing} {e' : Nat → B.Thing}
    (he : ∀ n, B.same (p.to (e n)) (e' n)) : ∀ t : Expr K, B.same (p.to (t.value F e)) (t.value G e')
  | .var n => he n
  | .act k s t => B.trans (h k _ _) (G.run_same k (value_moves h he s) (value_moves h he t))

theorem push_moves {p : Pass A B} {e : Nat → A.Thing} {e' : Nat → B.Thing} (he : ∀ n, B.same (p.to (e n)) (e' n))
    {a : A.Thing} {b : B.Thing} (hab : B.same (p.to a) b) : ∀ n, B.same (p.to (push a e n)) (push b e' n)
  | 0 => hab
  | n + 1 => he n

/-- **Whatever is said of one box holds of the other**: every sentence, with matching values of its variables. -/
theorem sentence_moves {p : Pass A B} {F : Acts K A} {G : Acts K B} (h : Agrees p F G) :
    ∀ (φ : Sentence K) {e : Nat → A.Thing} {e' : Nat → B.Thing}, (∀ n, B.same (p.to (e n)) (e' n)) →
      (φ.Holds F e ↔ φ.Holds G e')
  | .eq s t, _, _, he =>
      ⟨fun q => B.trans (B.symm (value_moves h he s)) (B.trans (p.to_same q) (value_moves h he t)),
       fun q => A.trans (A.symm (p.back_to _)) (A.trans
         (p.back_same (B.trans (value_moves h he s) (B.trans q (B.symm (value_moves h he t))))) (p.back_to _))⟩
  | .no, _, _, _ => Iff.rfl
  | .both φ ψ, _, _, he =>
      ⟨fun q => ⟨(sentence_moves h φ he).1 q.1, (sentence_moves h ψ he).1 q.2⟩,
       fun q => ⟨(sentence_moves h φ he).2 q.1, (sentence_moves h ψ he).2 q.2⟩⟩
  | .either φ ψ, _, _, he =>
      ⟨fun q => q.elim (fun l => Or.inl ((sentence_moves h φ he).1 l)) fun r => Or.inr ((sentence_moves h ψ he).1 r),
       fun q => q.elim (fun l => Or.inl ((sentence_moves h φ he).2 l)) fun r => Or.inr ((sentence_moves h ψ he).2 r)⟩
  | .to φ ψ, _, _, he =>
      ⟨fun q l => (sentence_moves h ψ he).1 (q ((sentence_moves h φ he).2 l)),
       fun q l => (sentence_moves h ψ he).2 (q ((sentence_moves h φ he).1 l))⟩
  | .all φ, _, _, he =>
      ⟨fun q b => (sentence_moves h φ (push_moves he (p.to_back b))).1 (q (p.back b)),
       fun q a => (sentence_moves h φ (push_moves he (B.refl (p.to a)))).2 (q (p.to a))⟩
  | .some φ, _, _, he =>
      ⟨fun ⟨a, q⟩ => ⟨p.to a, (sentence_moves h φ (push_moves he (B.refl (p.to a)))).1 q⟩,
       fun ⟨b, q⟩ => ⟨p.back b, (sentence_moves h φ (push_moves he (p.to_back b))).2 q⟩⟩

/-- The curator's sentence: carry the actions with the principle, and everything said of the first box is true of the second. -/
theorem sentence_iff (p : Pass A B) (F : Acts K A) (φ : Sentence K) (e : Nat → A.Thing) :
    φ.Holds F e ↔ φ.Holds (carry p F) (fun n => p.to (e n)) :=
  sentence_moves (carry_agrees p F) φ fun _ => B.refl _

/-- `i` is a unit of the action `k`. -/
def IsUnit (F : Acts K A) (k : K) (i : A.Thing) : Prop := ∀ a, A.same (F.run k i a) a ∧ A.same (F.run k a i) a

theorem unit_moves {p : Pass A B} {F : Acts K A} {G : Acts K B} (h : Agrees p F G) {k : K} {i : A.Thing} (hi : IsUnit F k i) :
    IsUnit G k (p.to i) := fun b =>
  have back := fun c => B.symm (G.run_same k (B.refl (p.to i)) (p.to_back c))
  have back' := fun c => B.symm (G.run_same k (p.to_back c) (B.refl (p.to i)))
  ⟨B.trans (back b) (B.trans (B.symm (h k i _)) (B.trans (p.to_same (hi _).1) (p.to_back b))),
   B.trans (back' b) (B.trans (B.symm (h k _ i)) (B.trans (p.to_same (hi _).2) (p.to_back b)))⟩

end

-- ============================================================
-- §4.  The numbers and the even numbers
-- ============================================================

/-- The box of the numbers 0, 1, 2, … -/
def numbers : Box := ⟨Nat, Eq, fun _ => rfl, Eq.symm, Eq.trans⟩

/-- An even number, presented with its half. -/
structure EvenNumber where
  num : Nat
  half : Nat
  is_double : num = half + half

/-- The box of the even numbers 0, 2, 4, …: the same means the same number. -/
def evens : Box := ⟨EvenNumber, fun a b => a.num = b.num, fun _ => rfl, Eq.symm, Eq.trans⟩

theorem double_inj : ∀ {m n : Nat}, m + m = n + n → m = n
  | 0, 0, _ => rfl
  | 0, n + 1, h => Nat.noConfusion (h.trans (Nat.succ_add n (n + 1)))
  | m + 1, 0, h => Nat.noConfusion (h.symm.trans (Nat.succ_add m (m + 1)))
  | m + 1, n + 1, h =>
      congrArg Nat.succ (double_inj (Nat.succ.inj (Nat.succ.inj
        ((Nat.succ_add m (m + 1)).symm.trans (h.trans (Nat.succ_add n (n + 1)))))))

/-- n ↔ 2n. -/
def double : Pass numbers evens where
  to := fun (n : Nat) => ⟨n + n, n, rfl⟩
  back m := m.half
  to_same h := congrArg (fun n : Nat => n + n) h
  back_same {a b} h := double_inj (a.is_double.symm.trans (h.trans b.is_double))
  back_to _ := rfl
  to_back b := b.is_double.symm

theorem add_same {a a' b b' : Nat} (h : a = a') (h' : b = b') : a + b = a' + b' := congr (congrArg Nat.add h) h'
theorem mul_same {a a' b b' : Nat} (h : a = a') (h' : b = b') : a * b = a' * b' := congr (congrArg Nat.mul h) h'

/-- The ordinary addition of the numbers, … -/
def numAdd : Acts Unit numbers := ⟨fun _ m n => Nat.add m n, fun _ {_ _ _ _} h h' => add_same h h'⟩
/-- … and their ordinary multiplication. -/
def numMul : Acts Unit numbers := ⟨fun _ m n => Nat.mul m n, fun _ {_ _ _ _} h h' => mul_same h h'⟩

/-- The ordinary addition of the even numbers. -/
def evenAdd : Acts Unit evens where
  run _ a b := ⟨a.num + b.num, a.half + b.half,
    (add_same a.is_double b.is_double).trans (Nat.add_add_add_comm a.half a.half b.half b.half)⟩
  run_same := fun _ {_ _ _ _} h h' => add_same h h'

/-- The ordinary multiplication of the even numbers. -/
def evenMul : Acts Unit evens where
  run _ a b := ⟨a.num * b.num, a.num * b.half,
    (congrArg (Nat.mul a.num) b.is_double).trans (Nat.left_distrib a.num b.half b.half)⟩
  run_same := fun _ {_ _ _ _} h h' => mul_same h h'

/-- The addition goes through n ↔ 2n by itself. -/
theorem double_add : Agrees double numAdd evenAdd := fun _ (m n : Nat) => Nat.add_add_add_comm m n m n

theorem one_unit : IsUnit numMul () (1 : Nat) := fun a => ⟨Nat.one_mul a, Nat.mul_one a⟩

theorem one_not_double : ∀ h : Nat, h + h = 1 → False
  | 0, e => Nat.noConfusion e
  | h + 1, e => Nat.noConfusion ((Nat.succ_add h h).symm.trans (Nat.succ.inj e))

/-- No even number is a unit of the ordinary multiplication: it would have to be 1. -/
theorem evenMul_no_unit (i : EvenNumber) : ¬ IsUnit evenMul () i := fun h =>
  have e : i.num * 2 = 2 := (h ⟨2, 1, rfl⟩).1
  have e' : i.num + i.num = 1 + 1 := (congrArg (· + i.num) (Nat.zero_add i.num)).symm.trans e
  one_not_double i.half (i.is_double.symm.trans (double_inj e'))

/-- **The ordinary multiplications are not isomorphic**, by n ↔ 2n or by any other isomorphism of the two boxes. -/
theorem no_iso_mul (p : Pass numbers evens) : ¬ Agrees p numMul evenMul := fun h =>
  evenMul_no_unit _ (unit_moves h one_unit)

/-- The multiplication of the numbers, carried to the even numbers, … -/
def carriedMul : Acts Unit evens := carry double numMul
/-- … and the multiplication of the even numbers, carried to the numbers. -/
def borrowedMul : Acts Unit numbers := carry double.flip evenMul

/-- Carried: 4 and 6 give 12, the double of 2 · 3; the ordinary product of 4 and 6 is 24, the double of what 2 and 3 now give. -/
theorem carried_four_six : (carriedMul.run () ⟨4, 2, rfl⟩ ⟨6, 3, rfl⟩).num = 12 := rfl
theorem ordinary_four_six : (evenMul.run () ⟨4, 2, rfl⟩ ⟨6, 3, rfl⟩).num = 24 := rfl
theorem borrowed_two_three : borrowedMul.run () (2 : Nat) (3 : Nat) = (12 : Nat) := rfl

/-- **The unit goes with the principle**: 2 is the unit of the carried multiplication on the even numbers … -/
theorem carried_unit : IsUnit carriedMul () (⟨2, 1, rfl⟩ : EvenNumber) := unit_moves (carry_agrees double numMul) one_unit

/-- … and the numbers with the borrowed multiplication have none. -/
theorem borrowed_no_unit (i : Nat) : ¬ IsUnit borrowedMul () i := fun h =>
  evenMul_no_unit _ (unit_moves (swap double numMul evenMul).1 h)

#print axioms OpSet.equiv_of_sameRule
#print axioms OpSet.quine_equiv_loop2
#print axioms OpSet.quine_not_sameRule_loop2
#print axioms carry_agrees
#print axioms carry_unique
#print axioms carry_back
#print axioms swap
#print axioms sentence_moves
#print axioms sentence_iff
#print axioms double_add
#print axioms no_iso_mul
#print axioms carried_four_six
#print axioms ordinary_four_six
#print axioms borrowed_two_three
#print axioms carried_unit
#print axioms borrowed_no_unit

end VRCycle.SetsOp
