-- VRClassical/Continuum/Vitali.lean
-- The boundary of VR/Continuum/Vitali.lean: with choice a Vitali selection EXISTS, so the core cannot refute it.
import VR.Continuum.Vitali

namespace VRCycle.Continuum.Vitali

def tailSetoid : Setoid Branch where
  r := Tail
  iseqv := ⟨Tail.refl, Tail.symm, Tail.trans⟩

/-- A Vitali selection by `Classical.choice`: one representative of each class, by no rule. -/
noncomputable def selectionByChoice : Selection where
  s a := (Quotient.exists_rep (Quotient.mk tailSetoid a)).choose
  inClass a := (Quotient.exact (Quotient.exists_rep (Quotient.mk tailSetoid a)).choose_spec : Tail _ a).symm
  same a b h k := by rw [show Quotient.mk tailSetoid a = Quotient.mk tailSetoid b from Quotient.sound h]

/-- … and no digit-by-digit reading can be behind it. -/
theorem selectionByChoice_not_finite : ¬ FiniteInfo selectionByChoice.s := no_selection selectionByChoice

#print axioms selectionByChoice

end VRCycle.Continuum.Vitali
