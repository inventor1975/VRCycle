-- VR-SetsOp: the union of ω, ω+1, ω+2, … is a set of VR.
--
-- VR-Forms (§V.5) says that ⋃ₙ tⁿ(ω) "is not an operational set".  It is one, with the membership one expects.
-- Found by an adversarial reader on 2027-01-01.  On `[]`.
import VR.SetsOp.Omega
import VR.SetsOp.OrdinalSet
import VR.SetsOp.Closure

namespace VRCycle.SetsOp

/-- ω with n more successors -/
def OpSet.tower : Nat → OpSet.{0}
  | 0 => OpSet.omega
  | n + 1 => OpSet.succ (OpSet.tower n)

/-- their union, ω + ω -/
def OpSet.omegaTwice : OpSet.{0} := (OpSet.sup OpSet.tower).union

/-- **its members are the members of its stages** -/
theorem OpSet.mem_omegaTwice (z : OpSet.{0}) : z.Mem OpSet.omegaTwice ↔ ∃ n, z.Mem (OpSet.tower n) := by
  refine (OpSet.mem_union _ z).trans ⟨?_, ?_⟩
  · intro ⟨y, hy, hz⟩
    have ⟨n, hn⟩ := (OpSet.mem_sup OpSet.tower y).1 hy
    exact ⟨n, OpSet.mem_congr hn hz⟩
  · intro ⟨n, hz⟩
    exact ⟨OpSet.tower n, (OpSet.mem_sup OpSet.tower _).2 ⟨n, OpSet.Equiv.refl _⟩, hz⟩

#print axioms OpSet.mem_omegaTwice

end VRCycle.SetsOp
