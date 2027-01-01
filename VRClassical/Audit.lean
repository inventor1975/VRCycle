-- VR-Audit: Root file
-- Lean 4 formalisation of Hahn-Banach for Operational Hilbert Spaces
-- (v1.4-vr-audit-hb-hilbert)
--
-- Current stages:
--   Stage 1: Computability predicates (VRCycle.Audit.Computable)
--   Stage 2: OperationalHilbertSpace typeclass (VRCycle.Audit.Hilbert)
--   Stage 3: OperationalLocatedSubspace structure (VRCycle.Audit.Subspace)
--   Stage 4: OperationalNormableFunctional structure (VRCycle.Audit.Functional)
--   Stage 5: Main theorem HahnBanachOperational_Hilbert (VRCycle.Audit.HahnBanach)
--   Stages 6-7: TBD

import VRClassical.Audit.Computable
import VRClassical.Audit.RecursiveReal
import VRClassical.Audit.Hilbert
import VRClassical.Audit.Subspace
import VRClassical.Audit.Functional
import VRClassical.Audit.HahnBanach
import VRClassical.Audit.Example
import VRClassical.Audit.Limits
