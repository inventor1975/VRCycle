-- VR-Sets-ZFA (DOI placeholder)
-- Operational reference semantics for non-well-founded sets.
-- Lean 4 formalisation extending VR-Sets with coinductive type theory
-- and Aczel's Anti-Foundation Axiom as a theorem.
--
-- Stage layout:
--   Stage 1: CoPSet.lean       — coinductive pre-set type
--   Stage 2: Cobisimulation.lean — equivalence relation (planned)
--   Stage 3: OSetZFA.lean      — quotient type (planned)
--   Stage 4: Membership.lean   — ∈ on OSetZFA (planned)
--   Stage 5: AFA.lean          — AFA theorem (planned)
--   Stage 6: Embedding.lean    — OSet → OSetZFA (planned)
--   Stage 7: Examples.lean     — Quine atom + demonstrations (planned)
--   Stage 8: API.lean          — helper lemmas, polish (planned)

import VRClassical.SetsZFA.CoPSet
import VRClassical.SetsZFA.Cobisimulation
import VRClassical.SetsZFA.OSetZFA
import VRClassical.SetsZFA.Membership
import VRClassical.SetsZFA.AFA
import VRClassical.SetsZFA.Embedding
import VRClassical.SetsZFA.Examples
import VRClassical.SetsZFA.ConjectureSized
import VRClassical.SetsZFA.QuotientNoChoice
import VRClassical.SetsZFA.API
import VRClassical.SetsZFA.ZFAxioms
