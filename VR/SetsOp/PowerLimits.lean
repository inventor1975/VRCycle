-- VR/SetsOp/PowerLimits.lean
-- What of the power set is earned, and what is a gift of the checker.
--
-- EARNED, with no power set at all: every set has a part that is not its member (`part_escapes`) — also in the
-- non-well-founded universe, where a set may contain itself; so no set has all its parts as members (`no_set_of_all_parts`).
-- WITH THE GIFT: the whole tower ω, 𝒫ω, 𝒫𝒫ω, … and its union are sets of one and the same universe (`tower_mem`).  The empty
-- axiom list does not show the gift: it is Lean's impredicative `Prop`, not an axiom.  Its exact price is the Agda module
-- VR.Sets.Op.PowerPrice: power sets at their own level hold exactly when the propositions of a level have a table IN that
-- level (`Small`), and the excluded middle is enough to pay for it.  In Agda without that table the power set climbs a level.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.SetsOp.Power
import VR.SetsOp.Omega

namespace VRCycle.SetsOp

set_option genInjectivity false
universe u

/-- Russell's part of `x`: its members that are not members of themselves. -/
def OpSet.russellPart (x : OpSet.{u}) : OpSet.{u} := OpSet.sep x fun z => ¬ z.Mem z

theorem OpSet.self_mem_congr {a b : OpSet.{u}} (h : a.Equiv b) : a.Mem a ↔ b.Mem b :=
  ⟨fun m => OpSet.mem_congr h (OpSet.mem_congr_left h m), fun m => OpSet.mem_congr h.symm (OpSet.mem_congr_left h.symm m)⟩

/-- **A part that is not a member**, for every set, well-founded or not. -/
theorem OpSet.part_escapes (x : OpSet.{u}) : (x.russellPart).Subset x ∧ ¬ (x.russellPart).Mem x := by
  have law := fun z => OpSet.mem_sep (x := x) (p := fun z => ¬ z.Mem z)
    (fun h => ⟨fun n m => n ((OpSet.self_mem_congr h).2 m), fun n m => n ((OpSet.self_mem_congr h).1 m)⟩) z
  refine ⟨fun z hz => ((law z).1 hz).1, fun hm => ?_⟩
  have no : ¬ (x.russellPart).Mem x.russellPart := fun h => ((law _).1 h).2 h
  exact no ((law _).2 ⟨hm, no⟩)

/-- No set has all its parts as members. -/
theorem OpSet.no_set_of_all_parts (x : OpSet.{u}) : ¬ ∀ z : OpSet.{u}, z.Subset x → z.Mem x := fun h =>
  (OpSet.part_escapes x).2 (h _ (OpSet.part_escapes x).1)

/-- The tower of power sets over ω, in one universe. -/
def tower : Nat → OpSet.{0}
  | 0 => OpSet.omega
  | n + 1 => OpSet.powerset (tower n)

/-- All floors of the tower at once: a set of the same universe. -/
def towerTop : OpSet.{0} := OpSet.sup tower

theorem tower_mem (n : Nat) : (tower n).Mem towerTop := (OpSet.mem_sup tower _).2 ⟨n, OpSet.Equiv.refl _⟩

/-- Every floor is new: the next one is not a part of it. -/
theorem tower_grows (n : Nat) : ¬ (tower (n + 1)).Subset (tower n) := fun h =>
  OpSet.no_set_of_all_parts (tower n) fun z hz => h z ((OpSet.mem_powerset (tower n) z).2 hz)

#print axioms OpSet.part_escapes
#print axioms OpSet.no_set_of_all_parts
#print axioms tower_mem
#print axioms tower_grows

end VRCycle.SetsOp
