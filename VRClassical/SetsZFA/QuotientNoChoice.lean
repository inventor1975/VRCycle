-- VR-Sets-ZFA: what the quotient costs.
--
-- The texts of 2026 said that to form the quotient of VR's sets by identity "one must Skolemise", and that the price of turning a
-- performed bisimulation into an equality is Classical.choice.  That is so on the road VR-Sets-ZFA took, through Mathlib's M-types.  It is
-- not so in general: here the quotient of `OpSet` (the sets of the core) is taken directly, and extensionality, "a bisimulation is an
-- equality" and Aczel's axiom with exactly one decoration all stand on [propext, Quot.sound], no choice.
-- Found by an adversarial reader on 2027-01-01.
import VR.SetsOp.AFA
import VR.SetsOp.Extensionality

namespace VR.SetsZFA.NoChoice

open VRCycle.SetsOp

universe u

/-- identity of sets, as the core has it: a witnessed bisimulation -/
def setoid : Setoid OpSet.{u} := ⟨OpSet.Equiv, ⟨OpSet.Equiv.refl, OpSet.Equiv.symm, OpSet.Equiv.trans⟩⟩
def OpQuot := Quotient setoid.{u}
def mk (x : OpSet.{u}) : OpQuot.{u} := Quotient.mk setoid x
def mem (a b : OpQuot.{u}) : Prop := ∃ x y, mk x = a ∧ mk y = b ∧ x.Mem y
theorem of_mk_eq {x y : OpSet.{u}} (h : mk x = mk y) : x.Equiv y := Quotient.exact h
theorem mem_mk {x y : OpSet.{u}} : mem (mk x) (mk y) ↔ x.Mem y := by
  constructor
  · rintro ⟨x', y', hx, hy, h⟩
    exact OpSet.mem_congr (of_mk_eq hy) (OpSet.mem_congr_left (of_mk_eq hx) h)
  · intro h; exact ⟨x, y, rfl, rfl, h⟩
/-- equality of classes is equality of members -/
theorem quotient_ext {a b : OpQuot.{u}} (h : ∀ c, mem c a ↔ mem c b) : a = b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  exact Quotient.sound (OpSet.ext fun z => (mem_mk.symm.trans (h (mk z))).trans mem_mk)
/-- strong extensionality of the quotient: a bisimulation on classes is equality -/
theorem quotient_bisim (S : OpQuot.{u} → OpQuot.{u} → Prop)
    (h : ∀ a b, S a b → (∀ a', mem a' a → ∃ b', mem b' b ∧ S a' b') ∧ (∀ b', mem b' b → ∃ a', mem a' a ∧ S a' b'))
    {a b : OpQuot.{u}} (hab : S a b) : a = b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  refine Quotient.sound ⟨fun v w => S (mk (x.child v)) (mk (y.child w)), hab, ?_⟩
  intro v w hvw
  obtain ⟨f, g⟩ := h _ _ hvw
  constructor
  · intro v' hv'
    obtain ⟨b', hb', hs⟩ := f (mk (x.child v')) (mem_mk.2 ⟨v', hv', OpSet.Equiv.refl _⟩)
    induction b' using Quotient.ind with | _ z =>
    obtain ⟨w', hw', e⟩ := mem_mk.1 hb'
    have e' : mk z = mk (y.child w') := Quotient.sound e
    exact ⟨w', hw', (e' ▸ hs : S (mk (x.child v')) (mk (y.child w')))⟩
  · intro w' hw'
    obtain ⟨a', ha', hs⟩ := g (mk (y.child w')) (mem_mk.2 ⟨w', hw', OpSet.Equiv.refl _⟩)
    induction a' using Quotient.ind with | _ z =>
    obtain ⟨v', hv', e⟩ := mem_mk.1 ha'
    have e' : mk z = mk (x.child v') := Quotient.sound e
    exact ⟨v', hv', (e' ▸ hs : S (mk (x.child v')) (mk (y.child w')))⟩
def Decorates {V : Type u} (E : V → V → Prop) (d : V → OpQuot.{u}) : Prop := ∀ v z, mem z (d v) ↔ ∃ w, E w v ∧ z = d w
/-- AFA with real equality, on the quotient -/
theorem quotient_afa {V : Type u} (E : V → V → Prop) :
    ∃ d : V → OpQuot.{u}, Decorates E d ∧ ∀ d', Decorates E d' → d' = d := by
  have ex : Decorates E (fun v => mk (OpSet.decorate E v)) := by
    intro v z
    induction z using Quotient.ind with | _ z =>
    refine mem_mk.trans ⟨fun ⟨w, h, e⟩ => ⟨w, h, Quotient.sound e⟩, fun ⟨w, h, e⟩ => ⟨w, h, of_mk_eq e⟩⟩
  refine ⟨_, ex, fun d' hd' => funext fun v => ?_⟩
  refine quotient_bisim (fun a b => ∃ v, a = d' v ∧ b = mk (OpSet.decorate E v)) ?_ ⟨v, rfl, rfl⟩
  rintro _ _ ⟨v, rfl, rfl⟩
  constructor
  · intro a' ha'
    obtain ⟨w, hw, e⟩ := (hd' v a').1 ha'
    exact ⟨_, (ex v _).2 ⟨w, hw, rfl⟩, w, e, rfl⟩
  · intro b' hb'
    obtain ⟨w, hw, e⟩ := (ex v b').1 hb'
    exact ⟨_, (hd' v _).2 ⟨w, hw, rfl⟩, w, rfl, e⟩

/-- the members of f v are the images of v's neighbours -/
def Pictures {V : Type} {U : Type 1} (mem : U → U → Prop) (E : V → V → Prop) (f : V → U) : Prop :=
  ∀ v : V, ∀ x : U, mem x (f v) ↔ ∃ w : V, E v w ∧ f w = x

/-- **Conjecture IV.2, sized, without choice**: a universe with a self-member and extensionality in which every graph one universe below
has exactly one decoration. -/
theorem conjecture_IV_2_no_choice :
    ∃ (U : Type 1) (mem : U → U → Prop),
      (∃ q : U, mem q q) ∧ (∀ a b : U, (∀ x : U, mem x a ↔ mem x b) → a = b) ∧
      (∀ (V : Type) (E : V → V → Prop), ∃ f : V → U, Pictures mem E f ∧ ∀ g : V → U, Pictures mem E g → g = f) := by
  have every : ∀ (V : Type) (E : V → V → Prop),
      ∃ f : V → OpQuot.{0}, Pictures mem E f ∧ ∀ g : V → OpQuot.{0}, Pictures mem E g → g = f := fun V E => by
    obtain ⟨d, hd, only⟩ := quotient_afa (fun w v => E v w)
    have turn : ∀ f : V → OpQuot.{0}, Decorates (fun w v => E v w) f ↔ Pictures mem E f := fun f =>
      ⟨fun h v x => (h v x).trans ⟨fun ⟨w, e, q⟩ => ⟨w, e, q.symm⟩, fun ⟨w, e, q⟩ => ⟨w, e, q.symm⟩⟩,
        fun h v x => (h v x).trans ⟨fun ⟨w, e, q⟩ => ⟨w, e, q.symm⟩, fun ⟨w, e, q⟩ => ⟨w, e, q.symm⟩⟩⟩
    exact ⟨d, (turn d).1 hd, fun f hf => only f ((turn f).2 hf)⟩
  obtain ⟨q, hq, _⟩ := every Unit fun _ _ => True
  exact ⟨OpQuot.{0}, mem, ⟨q (), (hq () (q ())).2 ⟨(), trivial, rfl⟩⟩, fun _ _ h => quotient_ext h, every⟩

#print axioms quotient_ext
#print axioms quotient_bisim
#print axioms quotient_afa
#print axioms conjecture_IV_2_no_choice

end VR.SetsZFA.NoChoice
