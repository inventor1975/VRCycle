-- VR-SetsOp: two different sets that no finite stage tells apart.
--
-- In "VR on Zero-Trust Logic" the refuted equality (F) was said to carry "a separation at a finite stage".  It carries a
-- refutation: `¬ x.Equiv y`.  Here are X = {c₀, c₁, c₂, …} and Y = X ∪ {Ω}: unfold both to any depth n and every member of one has a
-- match in the other, yet no bisimulation joins them, since Ω would have to be one of the cₙ.  On a finite carrier a finite stage does
-- separate; that is not proved here.
-- Found by an adversarial reader on 2027-01-01.  Everything on `[]`.
import VR.SetsOp.Pointed

namespace VRCycle.SetsOp.NoFiniteStage

set_option genInjectivity false

/-- the sets c₀ = ∅, cₙ₊₁ = {cₙ}; Ω = {Ω}; X = {c₀, c₁, …}; Y = X ∪ {Ω} -/
inductive Vt where | c (n : Nat) | om | X | Y
open Vt

/-- who is a member of whom (every case written out: overlapping ones would bring propext) -/
def Ed (a b : Vt) : Prop :=
  match b with
  | c k => match a with
    | c m => k = m + 1
    | om => False
    | X => False
    | Y => False
  | om => match a with
    | c _ => False
    | om => True
    | X => False
    | Y => False
  | X => match a with
    | c _ => True
    | om => False
    | X => False
    | Y => False
  | Y => match a with
    | c _ => True
    | om => True
    | X => False
    | Y => False

def gx : OpSet.{0} := ⟨Vt, Ed, X⟩
def gy : OpSet.{0} := ⟨Vt, Ed, Y⟩

/-- agreement up to finite stage n -/
def St : Nat → Vt → Vt → Prop
  | 0, _, _ => True
  | n+1, a, b => (∀ a', Ed a' a → ∃ b', Ed b' b ∧ St n a' b') ∧ (∀ b', Ed b' b → ∃ a', Ed a' a ∧ St n a' b')

theorem St_refl : ∀ n a, St n a a
  | 0, _ => trivial
  | n+1, _ => ⟨fun a' h => ⟨a', h, St_refl n a'⟩, fun a' h => ⟨a', h, St_refl n a'⟩⟩

theorem St_om : ∀ n k, St n (c (n+k)) om
  | 0, _ => trivial
  | n+1, k => by
    have e : n + 1 + k = (n + k) + 1 := Nat.succ_add n k
    rw [e]
    refine ⟨fun a' h => ⟨om, trivial, ?_⟩, fun b' h => ⟨c (n+k), rfl, ?_⟩⟩
    · cases a' with
      | c m => exact (Nat.succ.inj h : n + k = m) ▸ St_om n k
      | om => exact h.elim
      | X => exact h.elim
      | Y => exact h.elim
    · cases b' with
      | om => exact St_om n k
      | c m => exact h.elim
      | X => exact h.elim
      | Y => exact h.elim

/-- **no finite stage separates them** -/
theorem never_separated : ∀ n, St n X Y
  | 0 => trivial
  | n+1 => by
    refine ⟨fun a' h => ?_, fun b' h => ?_⟩
    · cases a' with
      | c m => exact ⟨c m, trivial, St_refl n _⟩
      | om => exact h.elim
      | X => exact h.elim
      | Y => exact h.elim
    · cases b' with
      | c m => exact ⟨c m, trivial, St_refl n _⟩
      | om => exact ⟨c n, trivial, St_om n 0⟩
      | X => exact h.elim
      | Y => exact h.elim

/-- **and they are different sets** -/
theorem not_equiv : ¬ gx.Equiv gy := by
  intro ⟨R, hp, hb⟩
  have key : ∀ n, R (c n) om → False := by
    intro n
    induction n with
    | zero => intro h
              obtain ⟨a', ha, _⟩ := (hb _ _ h).2 om trivial
              cases a' with
              | c m => exact Nat.noConfusion ha
              | om => exact ha
              | X => exact ha
              | Y => exact ha
    | succ n ih =>
      intro h
      obtain ⟨a', ha, hr⟩ := (hb _ _ h).2 om trivial
      cases a' with
      | c m => exact ih ((Nat.succ.inj ha : n = m) ▸ hr)
      | om => exact ha
      | X => exact ha
      | Y => exact ha
  obtain ⟨a', ha, hr⟩ := (hb _ _ hp).2 om trivial
  cases a' with
  | c m => exact key m hr
  | om => exact ha
  | X => exact ha
  | Y => exact ha

/-- both at once: refuted, and at no finite stage -/
theorem refuted_at_no_finite_stage : ¬ gx.Equiv gy ∧ ∀ n, St n X Y := ⟨not_equiv, never_separated⟩

#print axioms never_separated
#print axioms not_equiv
#print axioms refuted_at_no_finite_stage

end VRCycle.SetsOp.NoFiniteStage
