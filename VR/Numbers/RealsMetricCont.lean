-- VRCycle/Numbers/RealsMetricCont.lean
-- Step 5b of the bridge: a uniformly continuous map of metric spaces is a continuous map of their ball topologies
-- (the curator, 2026-12-17 13:54: «Ок 5б»; 14:29 «Принято» after the locality repair).
--   * C1 `ucRel f b a` — f maps the closed ball a into the ball b with room ε_m
--   * C2 respects_le with b' = b (a smaller source ball maps into the same target)                 (`ucRel_shrink`)
--   * C3 preserves_cov by induction on the five rules of the target's generated cover; the source ball is first refined
--     to a radius ε_{ω(n+2)} (`fine_cover`, from `cov_localize` and `cov_radius`), then the image ball around f of the
--     centre is inside the target with room                                     (`rel_center`, `ucRel_mono`, …)
--   * C4 `ucContinuous` : UC f ω ⇒ ContinuousMap (ballTop M) (ballTop N)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 32, commit 5bc3cbc):
-- formal points; the operational layer (OpContinuous); the converse.
-- Sabotage, kinds named: (a) PROOF — without the refinement step the meet case has no ball of radius ε_{ω(·)} to start
-- from (said, not run separately); (b) CLAIM — without the room ε_m, roundness is not preserved at the boundary
-- (argued in the prediction by f = id on ℚ; a formal non-derivability proof is not attempted here).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsMetricBalls
import VR.Topology.Continuous

namespace VR.Numbers

open VR VRCycle VRCycle.Topology

set_option genInjectivity false

namespace MetricOp

-- ── facts about formal balls ────────────────────────────────────────────────────────────────────────────────────

theorem rle_self_add {X : RExpr} {e : QExpr} (he : qle qzero e) : rle X (radd X (rofQ e)) :=
  rle_of_seq_le fun n => by
    change qle (X.seq n) (qadd (X.seq n) e); rat_linarith

/-- The centre of a smaller ball lies in the bigger ball. -/
theorem ballLe_point (M : MetricOp) {c a : M.X × Nat} (h : M.ballLe c a) : rle (M.d a.1 c.1) (rofQ (qeps a.2)) :=
  rle_trans (rle_of_rEq (M.d_symm a.1 c.1)) (rle_trans (rle_self_add (qeps_nonneg c.2)) h)

/-- A point of a smaller ball lies in the bigger ball. -/
theorem ball_transfer (M : MetricOp) {c a : M.X × Nat} {z : M.X} (h : M.ballLe c a)
    (hz : rle (M.d c.1 z) (rofQ (qeps c.2))) : rle (M.d a.1 z) (rofQ (qeps a.2)) := by
  have t := M.d_tri a.1 c.1 z
  have u := radd_le_add (rle_of_rEq (M.d_symm a.1 c.1)) hz
  exact rle_trans t (rle_trans u h)

/-- A smaller ball has a smaller radius. -/
theorem radius_le (M : MetricOp) {c u : M.X × Nat} (h : M.ballLe c u) :
    rle (rofQ (qeps c.2)) (rofQ (qeps u.2)) := by
  have z := radd_le_add (M.d_nonneg c.1 u.1) (rle_refl (rofQ (qeps c.2)))
  exact rle_trans (rle_of_rEq (rEq_symm (rzero_add _))) (rle_trans z h)

/-- Any ball is covered by the balls below it of radius ε_K. -/
theorem fine_cover (M : MetricOp) (a : M.X × Nat) (K : Nat) :
    (M.ballTop).cov a (commonRefinement M.ballLe (fun c => c.2 = K) {a}) :=
  FormalTopology.cov_localize M.ballTop a a _ (M.ballLe_refl a) (M.cov_radius a K)

-- ── C1: the relator ─────────────────────────────────────────────────────────────────────────────────────────────

/-- `f` maps the closed ball `a` into the ball `b`, with room `ε_m`. -/
def ucRel (M N : MetricOp) (f : M.X → N.X) (b : N.X × Nat) (a : M.X × Nat) : Prop :=
  ∃ m, ∀ z, rle (M.d a.1 z) (rofQ (qeps a.2)) → rle (radd (N.d (f z) b.1) (rofQ (qeps m))) (rofQ (qeps b.2))

/-- A smaller source ball maps into the same target. -/
theorem ucRel_shrink {M N : MetricOp} {f : M.X → N.X} {b : N.X × Nat} {a a' : M.X × Nat}
    (h : ucRel M N f b a) (ha : M.ballLe a' a) : ucRel M N f b a' := by
  obtain ⟨m, H⟩ := h
  exact ⟨m, fun z hz => H z (M.ball_transfer ha hz)⟩

/-- A bigger target ball still receives the image, with the same room. -/
theorem ucRel_mono {M N : MetricOp} {f : M.X → N.X} {b b0 : N.X × Nat} {a : M.X × Nat}
    (h : ucRel M N f b a) (hb : N.ballLe b b0) : ucRel M N f b0 a := by
  obtain ⟨m, H⟩ := h
  refine ⟨m, fun z hz => ?_⟩
  have t := radd_le_add (N.d_tri (f z) b.1 b0.1) (rle_refl (rofQ (qeps m)))
  have r : rEq (radd (radd (N.d (f z) b.1) (N.d b.1 b0.1)) (rofQ (qeps m)))
      (radd (N.d b.1 b0.1) (radd (N.d (f z) b.1) (rofQ (qeps m)))) :=
    rEq_of_seq fun n => by
      change qEq (qadd (qadd ((N.d (f z) b.1).seq n) ((N.d b.1 b0.1).seq n)) (qeps m))
        (qadd ((N.d b.1 b0.1).seq n) (qadd ((N.d (f z) b.1).seq n) (qeps m)))
      rat_ring
  have u := radd_le_add (rle_refl (N.d b.1 b0.1)) (H z hz)
  have v : rle (radd (N.d b.1 b0.1) (rofQ (qeps b.2))) (rofQ (qeps b0.2)) := hb
  exact rle_trans t (rle_trans (rle_of_rEq r) (rle_trans u v))

/-- A source ball of radius at most ε_{ω(n+2)} maps into the ε_n-ball around the image of its centre, with room. -/
theorem rel_center {M N : MetricOp} {f : M.X → N.X} {ω : Nat → Nat} (hf : UC M N f ω) {c u : M.X × Nat} {n : Nat}
    (hcu : M.ballLe c u) (hu : u.2 = ω (n + 2)) : ucRel M N f (f c.1, n) c := by
  refine ⟨n + 1, fun z hz => ?_⟩
  have r := M.radius_le hcu
  rw [hu] at r
  have a := hf (n + 2) c.1 z (rle_trans hz r)
  have a' := rle_trans (rle_of_rEq (N.d_symm (f z) (f c.1))) a
  have s : qle (qadd (qeps (n + 2)) (qeps (n + 1))) (qeps n) := by
    have e1 := qeps_succ_add n
    have e2 := rc_qeps_anti (Nat.le_succ (n + 1))
    rat_linarith
  exact rle_trans (rle_add_q a' (rle_refl _)) (rle_rofQ s)

/-- `X + ε_m ≤ Y` gives `(X + ε_{m+1}) + ε_{m+1} ≤ Y`. -/
theorem room_split {X Y : RExpr} {m : Nat} (h : rle (radd X (rofQ (qeps m))) Y) :
    rle (radd (radd X (rofQ (qeps (m + 1)))) (rofQ (qeps (m + 1)))) Y := by
  have e : rEq (radd (radd X (rofQ (qeps (m + 1)))) (rofQ (qeps (m + 1)))) (radd X (rofQ (qeps m))) :=
    rEq_of_seq fun n => by
      change qEq (qadd (qadd (X.seq n) (qeps (m + 1))) (qeps (m + 1))) (qadd (X.seq n) (qeps m))
      have s := qeps_succ_add m
      exact qEq_trans (show qEq (qadd (qadd (X.seq n) (qeps (m + 1))) (qeps (m + 1)))
        (qadd (X.seq n) (qadd (qeps (m + 1)) (qeps (m + 1)))) by rat_ring) (qadd_respects (qEq_refl _) s)
  exact rle_trans (rle_of_rEq e) h

-- ── C3: covers are preserved ────────────────────────────────────────────────────────────────────────────────────

theorem ucPreservesCov {M N : MetricOp} {f : M.X → N.X} {ω : Nat → Nat} (hf : UC M N f ω)
    {b : N.X × Nat} {U : Set (N.X × Nat)} (hc : (N.ballTop).cov b U) :
    ∀ a : M.X × Nat, ucRel M N f b a → (M.ballTop).cov a (fun a' => ∃ b', b' ∈ U ∧ ucRel M N f b' a') := by
  change CoverGen N.ballLe N.ballCov b U at hc
  induction hc with
  | basic hb =>
    intro a hr
    rcases hb with hround | ⟨J, hJ⟩
    · -- roundness: refine a to radius ε_{ω(m+3)}, map each piece to (f centre, m+1) — strictly inside b
      obtain ⟨m, H⟩ := hr
      refine (M.ballTop).cov_trans a _ _ (M.fine_cover a (ω (m + 1 + 2))) ?_
      intro c ⟨u, hu, v, hv, hcu, hcv⟩
      have hv' : v = a := hv
      rw [hv'] at hcv
      refine (M.ballTop).cov_refl c _ ⟨(f c.1, m + 1), hround _ ⟨m + 1, ?_⟩, rel_center hf hcu hu⟩
      exact room_split (H c.1 (M.ballLe_point hcv))
    · -- radius: every piece maps into the ε_J-ball around its centre's image, which is in U
      refine (M.ballTop).cov_trans a _ _ (M.fine_cover a (ω (J + 2))) ?_
      intro c ⟨u, hu, _, _, hcu, _⟩
      exact (M.ballTop).cov_refl c _ ⟨(f c.1, J), hJ (f c.1), rel_center hf hcu hu⟩
  | mem hm =>
    intro a hr
    exact (M.ballTop).cov_refl a _ ⟨_, hm, hr⟩
  | trans _ _ ih1 ih2 =>
    intro a hr
    refine (M.ballTop).cov_trans a _ _ (ih1 a hr) ?_
    intro a' ⟨u, hu, hru⟩
    exact ih2 u hu a' hru
  | ref_mono hab _ ih =>
    intro a hr
    exact ih a (ucRel_mono hr hab)
  | meet _ _ ih1 ih2 =>
    intro a hr
    refine (M.ballTop).cov_trans a _ _ ((M.ballTop).cov_meet a _ _ (ih1 a hr) (ih2 a hr)) ?_
    intro c ⟨a1, ⟨u, hu, mu, Hu⟩, a2, ⟨v, hv, mv, Hv⟩, hc1, hc2⟩
    refine (M.ballTop).cov_trans c _ _ (M.fine_cover c (ω (mu + mv + 2))) ?_
    intro c' ⟨w0, hw0, c0, hc0, hcw, hcc⟩
    have hc0' : c0 = c := hc0
    rw [hc0'] at hcc
    have p1 := M.ballLe_point (M.ballLe_trans _ _ _ hcc hc1)
    have p2 := M.ballLe_point (M.ballLe_trans _ _ _ hcc hc2)
    have r1 : rle (rofQ (qeps (mu + mv))) (rofQ (qeps mu)) := rle_rofQ (rc_qeps_anti (Nat.le_add_right mu mv))
    have r2 : rle (rofQ (qeps (mu + mv))) (rofQ (qeps mv)) := rle_rofQ (rc_qeps_anti (Nat.le_add_left mv mu))
    refine (M.ballTop).cov_refl c' _ ⟨(f c'.1, mu + mv), ⟨u, hu, v, hv, ?_, ?_⟩, rel_center hf hcw hw0⟩
    · exact rle_trans (radd_le_add (rle_refl _) r1) (Hu c'.1 p1)
    · exact rle_trans (radd_le_add (rle_refl _) r2) (Hv c'.1 p2)

-- ── C4 ──────────────────────────────────────────────────────────────────────────────────────────────────────────

/-- **A uniformly continuous map is a continuous map of the ball topologies.** -/
def ucContinuous {M N : MetricOp} {f : M.X → N.X} {ω : Nat → Nat} (hf : UC M N f ω) :
    ContinuousMap M.ballTop N.ballTop where
  rel := ucRel M N f
  respects_le := fun {b _ _} h ha => ⟨b, N.ballLe_refl b, ucRel_shrink h ha⟩
  preserves_cov := fun {_ a _} h hc => ucPreservesCov hf hc a h

end MetricOp

end VR.Numbers

#print axioms VR.Numbers.MetricOp.ballLe_point
#print axioms VR.Numbers.MetricOp.ball_transfer
#print axioms VR.Numbers.MetricOp.radius_le
#print axioms VR.Numbers.MetricOp.fine_cover
#print axioms VR.Numbers.MetricOp.ucRel_mono
#print axioms VR.Numbers.MetricOp.rel_center
#print axioms VR.Numbers.MetricOp.room_split
#print axioms VR.Numbers.MetricOp.ucPreservesCov
#print axioms VR.Numbers.MetricOp.ucContinuous
