-- VRCycle/Numbers/RealsMetricLim.lean
-- Metric spaces on the empty axiom list, step 2 (the curator, 2026-12-17 12:48: «Ок, строй»).
--   * S1 subspaces: any predicate gives a metric space with the same distance; [0,1] in ℚ        (`MetricOp.sub`, `unitQ`)
--   * S2 limits: `IsLim`, `IsCauchy`; a limit is unique up to the space's equality; convergent ⇒ Cauchy;
--     the key lemma `0 ≤ a`, `a ≤ ε_k` for every k ⇒ `a ≈ 0`     (`rEq_zero_of_small`, `lim_unique`, `cauchy_of_lim`)
--   * S3 ℝ_VR is complete, for sequences that come with their terms' moduli (DATA: a VR real carries its own as a
--     Prop, and `reals_complete` asks for them); the outer modulus is shifted by one          (`rMetric_complete`)
--   * S4 uniform continuity: compositions; a UC map respects equality (extensional — not assumed); UC maps Cauchy
--     sequences to Cauchy sequences                                       (`UC`, `UC.comp`, `UC.respects`, `UC.cauchy`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 25, commit 68ca672):
-- products, Lipschitz maps, Banach (step 3); completeness of ℝ_VR without the inner moduli (that would need choice);
-- completeness of ℚ (false: √2).
-- Sabotage: (a) MEASURED — without the shift (outer modulus ν k, not ν (k+1)) `rcauchyOfMetric` is refused (no
-- certificate: rle leaves ε_k + ε_{k+1}, not ε_k). (b) ARGUED, not compiled — without `0 ≤ a` the key lemma is false:
-- a = −1 has a ≤ ε_k for every k and a ≉ 0.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsMetric
import VR.Numbers.RealsComplete
import VR.Numbers.RealsIVT

namespace VR.Numbers

open VR

set_option genInjectivity false

-- ── small facts about rle against rational bounds ───────────────────────────────────────────────────────────────

theorem rle_rofQ {a b : QExpr} (h : qle a b) : rle (rofQ a) (rofQ b) := rle_of_seq_le fun _ => h

theorem rzero_le_eps (k : Nat) : rle rzero (rofQ (qeps k)) := rle_rofQ (qeps_nonneg k)

/-- `a ≤ e₁` and `b ≤ e₂` give `a + b ≤ e₁ + e₂`. -/
theorem rle_add_q {a b : RExpr} {e1 e2 : QExpr} (ha : rle a (rofQ e1)) (hb : rle b (rofQ e2)) :
    rle (radd a b) (rofQ (qadd e1 e2)) := fun j => by
  obtain ⟨N1, h1⟩ := ha (j + 1)
  obtain ⟨N2, h2⟩ := hb (j + 1)
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have u := h1 n (Nat.le_trans (Nat.le_add_right N1 N2) hn)
  have v := h2 n (Nat.le_trans (Nat.le_add_left N2 N1) hn)
  change qle (qsub (a.seq n) e1) (qeps (j + 1)) at u
  change qle (qsub (b.seq n) e2) (qeps (j + 1)) at v
  change qle (qsub (qadd (a.seq n) (b.seq n)) (qadd e1 e2)) (qeps j)
  have e := qeps_succ_add j
  unfold qsub at *; rat_linarith

/-- **The key lemma**: `0 ≤ a` and `a ≤ ε_k` for every k give `a ≈ 0`. -/
theorem rEq_zero_of_small {a : RExpr} (h0 : rle rzero a) (h : ∀ k, rle a (rofQ (qeps k))) : rEq a rzero := by
  refine rle_antisymm (fun j => ?_) h0
  obtain ⟨N, hN⟩ := h (j + 1) (j + 1)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  change qle (qsub (a.seq n) (qeps (j + 1))) (qeps (j + 1)) at h1
  change qle (qsub (a.seq n) qzero) (qeps j)
  have e := qeps_succ_add j
  unfold qsub at *; rat_linarith

/-- Two halves of `ε_{k+1}` make `ε_k`. -/
theorem rle_two_halves {a b : RExpr} {k : Nat} (ha : rle a (rofQ (qeps (k + 1)))) (hb : rle b (rofQ (qeps (k + 1)))) :
    rle (radd a b) (rofQ (qeps k)) :=
  rle_trans (rle_add_q ha hb) (rle_rofQ (qle_of_qEq (qeps_succ_add k)))

namespace MetricOp

-- ── S1: subspaces ───────────────────────────────────────────────────────────────────────────────────────────────

/-- The subspace of the points satisfying `P`, with the same distance. -/
def sub (M : MetricOp) (P : M.X → Prop) : MetricOp where
  X := {x // P x}
  d := fun a b => M.d a.1 b.1
  d_self := fun a => M.d_self a.1
  d_symm := fun a b => M.d_symm a.1 b.1
  d_tri := fun a b c => M.d_tri a.1 b.1 c.1

-- ── S2: limits ──────────────────────────────────────────────────────────────────────────────────────────────────

/-- `s → L`: from some index on, within every `ε_k`. -/
def IsLim (M : MetricOp) (s : Nat → M.X) (L : M.X) : Prop :=
  ∀ k, ∃ I, ∀ i, I ≤ i → rle (M.d (s i) L) (rofQ (qeps k))

def IsCauchy (M : MetricOp) (s : Nat → M.X) : Prop :=
  ∀ k, ∃ I, ∀ i j, I ≤ i → I ≤ j → rle (M.d (s i) (s j)) (rofQ (qeps k))

/-- A limit is unique up to the space's equality. -/
theorem lim_unique (M : MetricOp) {s : Nat → M.X} {L L' : M.X} (h : M.IsLim s L) (h' : M.IsLim s L') :
    M.eqv L L' := by
  refine rEq_zero_of_small (M.d_nonneg L L') fun k => ?_
  obtain ⟨I1, h1⟩ := h (k + 1)
  obtain ⟨I2, h2⟩ := h' (k + 1)
  have a := h1 (I1 + I2) (Nat.le_add_right I1 I2)
  have b := h2 (I1 + I2) (Nat.le_add_left I2 I1)
  have a' := rle_respects (M.d_symm _ _) (rEq_refl _) a
  exact rle_trans (M.d_tri L (s (I1 + I2)) L') (rle_two_halves a' b)

/-- A convergent sequence is Cauchy. -/
theorem cauchy_of_lim (M : MetricOp) {s : Nat → M.X} {L : M.X} (h : M.IsLim s L) : M.IsCauchy s := by
  intro k
  obtain ⟨I, hI⟩ := h (k + 1)
  refine ⟨I, fun i j hi hj => ?_⟩
  have b := rle_respects (M.d_symm _ _) (rEq_refl _) (hI j hj)
  exact rle_trans (M.d_tri (s i) L (s j)) (rle_two_halves (hI i hi) b)

-- ── S4: uniform continuity ──────────────────────────────────────────────────────────────────────────────────────

/-- `f` is uniformly continuous with modulus `ω`. -/
def UC (M N : MetricOp) (f : M.X → N.X) (ω : Nat → Nat) : Prop :=
  ∀ k x y, rle (M.d x y) (rofQ (qeps (ω k))) → rle (N.d (f x) (f y)) (rofQ (qeps k))

theorem UC.comp {M N P : MetricOp} {f : M.X → N.X} {g : N.X → P.X} {ωf ωg : Nat → Nat}
    (hf : UC M N f ωf) (hg : UC N P g ωg) : UC M P (fun x => g (f x)) (fun k => ωf (ωg k)) :=
  fun k x y h => hg k _ _ (hf (ωg k) x y h)

/-- A UC map respects equality — extensional, not assumed. -/
theorem UC.respects {M N : MetricOp} {f : M.X → N.X} {ω : Nat → Nat} (hf : UC M N f ω) {x y : M.X}
    (h : M.eqv x y) : N.eqv (f x) (f y) :=
  rEq_zero_of_small (N.d_nonneg _ _) fun k => hf k x y (rle_trans (rle_of_rEq h) (rzero_le_eps _))

/-- A UC map sends Cauchy sequences to Cauchy sequences. -/
theorem UC.cauchy {M N : MetricOp} {f : M.X → N.X} {ω : Nat → Nat} (hf : UC M N f ω) {s : Nat → M.X}
    (hs : M.IsCauchy s) : N.IsCauchy (fun i => f (s i)) := fun k => by
  obtain ⟨I, hI⟩ := hs (ω k)
  exact ⟨I, fun i j hi hj => hf k _ _ (hI i j hi hj)⟩

end MetricOp

/-- [0,1] in ℚ, as a metric space. -/
def unitQ : MetricOp := qMetric.sub inUnit

-- ── S3: ℝ_VR is complete ────────────────────────────────────────────────────────────────────────────────────────

/-- A metric Cauchy sequence of VR reals with its terms' moduli, as `RCauchySeq` (outer modulus shifted by one). -/
def rcauchyOfMetric (s : Nat → RExpr) (μ : Nat → Nat → Nat)
    (hμ : ∀ i k m n, μ i k ≤ m → μ i k ≤ n → qclose ((s i).seq m) ((s i).seq n) (qeps k))
    (ν : Nat → Nat) (ν_mono : ∀ k, ν k ≤ ν (k + 1))
    (hν : ∀ k i j, ν k ≤ i → ν k ≤ j → rle (rMetric.d (s i) (s j)) (rofQ (qeps k))) : RCauchySeq where
  x := s
  μ := μ
  hμ := hμ
  ν := fun k => ν (k + 1)
  ν_mono := fun k => ν_mono (k + 1)
  hν := fun k i j hi hj => by
    obtain ⟨N, hN⟩ := hν (k + 1) i j hi hj (k + 1)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    change qle (qsub (qabs (qadd ((s i).seq n) (qneg ((s j).seq n)))) (qeps (k + 1))) (qeps (k + 1)) at h1
    have a1 := qabs_ge (qadd ((s i).seq n) (qneg ((s j).seq n)))
    have a2 := qabs_ge_neg (qadd ((s i).seq n) (qneg ((s j).seq n)))
    have e := qeps_succ_add k
    unfold qclose; unfold qsub at *; exact ⟨by rat_linarith, by rat_linarith⟩

/-- **ℝ_VR is complete**: a metric Cauchy sequence of VR reals, with its terms' moduli in hand, has a limit. -/
theorem rMetric_complete (s : Nat → RExpr) (μ : Nat → Nat → Nat)
    (hμ : ∀ i k m n, μ i k ≤ m → μ i k ≤ n → qclose ((s i).seq m) ((s i).seq n) (qeps k))
    (ν : Nat → Nat) (ν_mono : ∀ k, ν k ≤ ν (k + 1))
    (hν : ∀ k i j, ν k ≤ i → ν k ≤ j → rle (rMetric.d (s i) (s j)) (rofQ (qeps k))) :
    ∃ L, rMetric.IsLim s L := by
  obtain ⟨L, hL, _⟩ := reals_complete (rcauchyOfMetric s μ hμ ν ν_mono hν)
  refine ⟨L, fun k => ?_⟩
  obtain ⟨I, hI⟩ := hL k
  refine ⟨I, fun i hi => ?_⟩
  obtain ⟨N, hN⟩ := hI i hi
  intro j
  refine ⟨N, fun n hn => ?_⟩
  have hc := hN n hn
  change qclose ((s i).seq n) (L.seq n) (qeps k) at hc
  obtain ⟨c1, c2⟩ := hc
  change qle (qsub (qabs (qadd ((s i).seq n) (qneg (L.seq n)))) (qeps k)) (qeps j)
  have u : qle (qabs (qadd ((s i).seq n) (qneg (L.seq n)))) (qeps k) := by
    unfold qsub at c1 c2; exact qabs_le (by rat_linarith) (by rat_linarith)
  have := qeps_nonneg j
  unfold qsub; rat_linarith

end VR.Numbers

#print axioms VR.Numbers.rle_add_q
#print axioms VR.Numbers.rEq_zero_of_small
#print axioms VR.Numbers.MetricOp.sub
#print axioms VR.Numbers.MetricOp.lim_unique
#print axioms VR.Numbers.MetricOp.cauchy_of_lim
#print axioms VR.Numbers.MetricOp.UC.comp
#print axioms VR.Numbers.MetricOp.UC.respects
#print axioms VR.Numbers.MetricOp.UC.cauchy
#print axioms VR.Numbers.unitQ
#print axioms VR.Numbers.rcauchyOfMetric
#print axioms VR.Numbers.rMetric_complete
