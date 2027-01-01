-- VR-Forms: Russell's class and the logic one reasons about it with.
--
-- The paper (§II.5, §V.4) gives x ∈ ⌜{y : ψ}⌝ ↔ ψ(x), and says of Russell's class that ⌜R⌝ ∈ ⌜R⌝ ↔ ⌜R⌝ ∉ ⌜R⌝ is derivable while "no global
-- contradiction follows".  Whether it follows depends on the LOGIC, not on the sets.  Sets inside sets, and sets that are members of
-- themselves, are native here (Aczel's graphs: `OpSet.quine_self_mem`, `OpSet.afa`).  And naive sets, Russell's among them, are consistent in
-- this library when they are read ZTL's way, by what grounds a membership (`VR/SetsNaive/Ground.lean`: `consistent`, `russell_quarantine`):
-- R ∈ R is then neither earned nor refuted, and nothing else is harmed.  What does not survive is the ordinary DERIVATION: on the syntax of `ConservativityComprehension.lean`, which admits
-- ⌜R⌝ ∈ ⌜R⌝, the theory with comprehension for EVERY term on the left proves ⊥ (`unrestricted_is_inconsistent`), while the theory without
-- axioms does not (`pure_logic_is_consistent`): so that extension is not conservative.  The theorem `conservativity` is not touched: its
-- hypothesis, that π sends each axiom to a theorem of the base, fails here.  Only the first two logical axioms and modus ponens are used, no
-- excluded middle.  Two ways out, both ours: let only operational terms stand on the left, or read the formal register by ZTL: done in `OnZTL.lean`, with Theorem III.1 proved there for descriptions without restriction.
-- Found by an adversarial reader on 2027-01-01.  Everything on `[]`.
import VR.Forms.ConservativityComprehension

namespace VR.Forms.UnrestrictedComprehension

open VR.Forms.ConservativityComprehension

set_option genInjectivity false

def neg (p : Fml) : Fml := .imp p .bot

/-- comprehension for any term on the left, both ways; nothing else -/
inductive Comp : Fml → Prop
  | to (a : Tm) (ψ : Fml) : Comp (.imp (.mem a (.setOf ψ)) (Fml.subst 0 a ψ))
  | fr (a : Tm) (ψ : Fml) : Comp (.imp (Fml.subst 0 a ψ) (.mem a (.setOf ψ)))

/-- x ∉ x, and the class it describes -/
def rus : Fml := neg (.mem (.var 0) (.var 0))
def R : Tm := .setOf rus

theorem inst : Fml.subst 0 R rus = neg (.mem R R) := rfl

/-- **Russell's class refutes the theory** -/
theorem unrestricted_is_inconsistent : Provable Comp .bot := by
  have a : Provable Comp (.imp (.mem R R) (neg (.mem R R))) := .ax (.to R rus)
  have b : Provable Comp (.imp (neg (.mem R R)) (.mem R R)) := .ax (.fr R rus)
  have n : Provable Comp (neg (.mem R R)) := .mp (.mp .s a) (imp_self _ _)
  exact .mp n (.mp b n)

/-- read every membership as false -/
def val : Fml → Bool
  | .mem _ _ => false
  | .bot => false
  | .imp p q => !(val p) || val q
  | .all p => val p

theorem val_subst : ∀ (φ : Fml) (j : Nat) (t : Tm), val (Fml.subst j t φ) = val φ
  | .mem _ _, _, _ => rfl
  | .bot, _, _ => rfl
  | .imp p q, j, t => by
    show (!(val (Fml.subst j t p)) || val (Fml.subst j t q)) = (!(val p) || val q)
    rw [val_subst p, val_subst q]
  | .all p, _, _ => val_subst p _ _

theorem val_provable {φ : Fml} (h : Provable (fun _ => False) φ) : val φ = true := by
  induction h with
  | ax h => exact h.elim
  | @k p q => show (!(val p) || (!(val q) || val p)) = true; cases val p <;> cases val q <;> rfl
  | @s p q r =>
    show (!(!(val p) || (!(val q) || val r)) || (!(!(val p) || val q) || (!(val p) || val r))) = true
    cases val p <;> cases val q <;> cases val r <;> rfl
  | @peirce p q => show (!(!(!(val p) || val q) || val p) || val p) = true; cases val p <;> cases val q <;> rfl
  | @mp p q _ _ a b =>
    have a' : (!(val p) || val q) = true := a
    rw [b] at a'; exact a'
  | @allElim p i _ a => exact (val_subst p _ _).trans a
  | @allDistrib p q => show (!(!(val p) || val q) || (!(val p) || val q)) = true; cases val p <;> cases val q <;> rfl
  | gen _ a => exact a

/-- **logic alone does not prove ⊥** -/
theorem pure_logic_is_consistent : ¬ Provable (fun _ => False) .bot := fun h => Bool.noConfusion (val_provable h : false = true)

#print axioms unrestricted_is_inconsistent
#print axioms pure_logic_is_consistent

end VR.Forms.UnrestrictedComprehension
