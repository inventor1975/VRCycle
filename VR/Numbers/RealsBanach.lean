-- VRCycle/Numbers/RealsBanach.lean
-- Metric spaces on the empty axiom list, step 3: reals with their modulus as DATA, completeness, Banach
-- (the curator, 2026-12-17 12:57: «идем твоим курсом» — path 2).
--
-- A VR real (`RExpr`) carries its Cauchy modulus as a Prop, so "every Cauchy sequence of VR reals converges" would need
-- choice to read the terms' moduli. The second layer `RMod` carries the modulus as data; for it completeness is the
-- full statement, and Banach's theorem has an instance.
--   * B1 `RMod`, `toR`, `RMod.ofQ`, `rModMetric`
--   * B2 `Complete` (a sequence with a monotone modulus as data converges); `RCauchySeq.lim_hmod` (the limit's
--     modulus is `k`, as data); `rMod_complete`
--   * B3 contraction by ½, written without multiplication: `d(f x, f y) + d(f x, f y) ≤ d(x, y)`; the iterates'
--     bounds `d(xₙ, xₙ₊₁) ≤ εₙ·2^E`, `d(xₙ, xₙ₊ₘ) ≤ 2·εₙ·2^E`; Cauchy with ν k = k + 2 + E   (`iter_step`, `iter_tail`)
--   * B4 Banach: a complete space, a contraction by ½ ⇒ a fixed point, unique up to the space's equality (`banach`)
-- Not claimed (prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 26, commit 7e5a223):
-- a general constant c < 1; products and Lipschitz maps; that ℝ_VR (Prop moduli) is Complete.
-- Sabotage: (a) MEASURED — the Cauchy modulus k + 1 + E (one short) is refused (no certificate: 4·ε_{k+1+E}·2^E is
-- 2ε_k). (b) ARGUED, not compiled — contraction by 1 is false for Banach: x ↦ x + 1 keeps every distance and has no
-- fixed point.
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.RealsMetricLim

namespace VR.Numbers

open VR

set_option genInjectivity false

-- ── the limit of RCauchySeq carries its modulus as data ─────────────────────────────────────────────────────────

/-- The modulus of `S.lim` is `k` — as data (the same proof as `lim`'s own, with the witness named). -/
theorem RCauchySeq.lim_hmod (S : RCauchySeq) :
    ∀ k m n, k ≤ m → k ≤ n → qclose (S.lim.seq m) (S.lim.seq n) (qeps k) := by
  intro k m n hm hn
  obtain ⟨N', hN'⟩ := S.hν (k + 2) (S.ν (m + 2)) (S.ν (n + 2))
    (S.ν_le (rc_le_add_two hm)) (S.ν_le (rc_le_add_two hn))
  have hpr : S.μ (S.ν (m + 2)) (m + 2) ≤ S.μ (S.ν (m + 2)) (m + 2) + S.μ (S.ν (n + 2)) (n + 2) + N' :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hqr : S.μ (S.ν (n + 2)) (n + 2) ≤ S.μ (S.ν (m + 2)) (m + 2) + S.μ (S.ν (n + 2)) (n + 2) + N' :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hNr : N' ≤ S.μ (S.ν (m + 2)) (m + 2) + S.μ (S.ν (n + 2)) (n + 2) + N' := Nat.le_add_left _ _
  have a1 := qclose_mono (S.hμ (S.ν (m + 2)) (m + 2) _ _ (Nat.le_refl _) hpr) (rc_qeps_anti (rc_le_add_two hm))
  have a2 := hN' _ hNr
  have a3 := qclose_mono (S.hμ (S.ν (n + 2)) (n + 2) _ _ hqr (Nat.le_refl _)) (rc_qeps_anti (rc_le_add_two hn))
  exact qclose_mono (qclose_trans (qclose_trans a1 a2) a3) (rc_three_eps k)

/-- `S.IsLim L` read in the metric of VR's reals. -/
theorem rMetric_isLim_of (S : RCauchySeq) {L : RExpr} (h : S.IsLim L) : rMetric.IsLim S.x L := by
  intro k
  obtain ⟨I, hI⟩ := h k
  refine ⟨I, fun i hi => ?_⟩
  obtain ⟨N, hN⟩ := hI i hi
  intro j
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨c1, c2⟩ := hN n hn
  change qle (qsub (qabs (qadd ((S.x i).seq n) (qneg (L.seq n)))) (qeps k)) (qeps j)
  have u : qle (qabs (qadd ((S.x i).seq n) (qneg (L.seq n)))) (qeps k) := by
    unfold qsub at c1 c2; exact qabs_le (by rat_linarith) (by rat_linarith)
  have := qeps_nonneg j
  unfold qsub; rat_linarith

-- ── B1: reals with their modulus as data ────────────────────────────────────────────────────────────────────────

/-- A real that carries its Cauchy modulus as DATA. -/
structure RMod where
  seq : Nat → QExpr
  μ : Nat → Nat
  hμ : ∀ k m n, μ k ≤ m → μ k ≤ n → qclose (seq m) (seq n) (qeps k)

/-- Forget the modulus. -/
def RMod.toR (x : RMod) : RExpr := ⟨x.seq, fun k => ⟨x.μ k, x.hμ k⟩⟩

/-- A rational, as a real with modulus 0. -/
def RMod.ofQ (q : QExpr) : RMod := ⟨fun _ => q, fun _ => 0, fun k _ _ _ _ => qclose_refl _ _ (qeps_nonneg k)⟩

/-- The metric space of reals with their modulus as data (the distance of VR's reals). -/
def rModMetric : MetricOp where
  X := RMod
  d := fun x y => rMetric.d x.toR y.toR
  d_self := fun x => rMetric.d_self x.toR
  d_symm := fun x y => rMetric.d_symm x.toR y.toR
  d_tri := fun x y z => rMetric.d_tri x.toR y.toR z.toR

namespace MetricOp

/-- **Complete**: every sequence with a monotone modulus (data) has a limit. -/
def Complete (M : MetricOp) : Prop :=
  ∀ (s : Nat → M.X) (ν : Nat → Nat), (∀ k, ν k ≤ ν (k + 1)) →
    (∀ k i j, ν k ≤ i → ν k ≤ j → rle (M.d (s i) (s j)) (rofQ (qeps k))) → ∃ L, M.IsLim s L

end MetricOp

/-- The RCauchySeq of a modulated sequence of RMod's. -/
def rmodSeq (s : Nat → RMod) (ν : Nat → Nat) (hm : ∀ k, ν k ≤ ν (k + 1))
    (hν : ∀ k i j, ν k ≤ i → ν k ≤ j → rle (rModMetric.d (s i) (s j)) (rofQ (qeps k))) : RCauchySeq :=
  rcauchyOfMetric (fun i => (s i).toR) (fun i k => (s i).μ k) (fun i k m n h1 h2 => (s i).hμ k m n h1 h2) ν hm hν

/-- **B2**: the reals with their modulus as data are complete. -/
theorem rMod_complete : rModMetric.Complete := by
  intro s ν hm hν
  refine ⟨⟨(rmodSeq s ν hm hν).lim.seq, fun k => k, (rmodSeq s ν hm hν).lim_hmod⟩, ?_⟩
  exact rMetric_isLim_of (rmodSeq s ν hm hν) (RCauchySeq.lim_isLim _)

-- ── B3: contraction by ½ and its iterates ───────────────────────────────────────────────────────────────────────

/-- `a + a ≤ c + c` gives `a ≤ c`. -/
theorem rle_half_of {a : RExpr} {c : QExpr} (h : rle (radd a a) (rofQ (qadd c c))) : rle a (rofQ c) := fun j => by
  obtain ⟨N, hN⟩ := h j
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  change qle (qsub (qadd (a.seq n) (a.seq n)) (qadd c c)) (qeps j) at h1
  change qle (qsub (a.seq n) c) (qeps j)
  have := qeps_nonneg j
  unfold qsub at *; rat_linarith

theorem le_ex' {m n : Nat} (h : m ≤ n) : ∃ k, n = m + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by rw [hk]; rfl⟩

namespace MetricOp

/-- Contraction by ½, without multiplication: `d(f x, f y) + d(f x, f y) ≤ d(x, y)`. -/
def Contr (M : MetricOp) (f : M.X → M.X) : Prop :=
  ∀ x y, rle (radd (M.d (f x) (f y)) (M.d (f x) (f y))) (M.d x y)

/-- The iterates `x₀, f x₀, f (f x₀), …`. -/
def iter (M : MetricOp) (f : M.X → M.X) (x0 : M.X) : Nat → M.X
  | 0 => x0
  | n + 1 => f (iter M f x0 n)

/-- `εₙ·P ≤ ε_{n+1}·P + ε_{n+1}·P` and back, for `P ≥ 0`. -/
theorem eps_P_split {P : QExpr} (p0 : qle qzero P) (n : Nat) :
    qEq (qmul (qeps n) P) (qadd (qmul (qeps (n + 1)) P) (qmul (qeps (n + 1)) P)) := by
  have e := qeps_succ_add n
  have m1 := qmul_le_mul_of_nonneg (qle_of_qEq e) p0
  have m2 := qmul_le_mul_of_nonneg (qle_of_qEq (qEq_symm e)) p0
  have i : qEq (qmul (qadd (qeps (n + 1)) (qeps (n + 1))) P)
      (qadd (qmul (qeps (n + 1)) P) (qmul (qeps (n + 1)) P)) := by rat_ring
  exact qle_antisymm (by rat_linarith) (by rat_linarith)

theorem iter_step (M : MetricOp) {f : M.X → M.X} (hf : M.Contr f) (x0 : M.X) {P : QExpr} (p0 : qle qzero P)
    (h0 : rle (M.d x0 (f x0)) (rofQ P)) :
    ∀ n, rle (M.d (M.iter f x0 n) (M.iter f x0 (n + 1))) (rofQ (qmul (qeps n) P))
  | 0 => by
    have e : qle P (qmul (qeps 0) P) := by
      have z : qEq (qeps 0) qone := qeps_zero
      have m := qmul_le_mul_of_nonneg (qle_of_qEq (qEq_symm z)) p0
      have i : qEq (qmul qone P) P := by rat_ring
      rat_linarith
    exact rle_trans h0 (rle_rofQ e)
  | n + 1 => by
    have ih := iter_step M hf x0 p0 h0 n
    have c := hf (M.iter f x0 n) (M.iter f x0 (n + 1))
    have s := eps_P_split p0 n
    exact rle_half_of (rle_trans c (rle_trans ih (rle_rofQ (qle_of_qEq s))))

theorem iter_tail (M : MetricOp) {f : M.X → M.X} (hf : M.Contr f) (x0 : M.X) {P : QExpr} (p0 : qle qzero P)
    (h0 : rle (M.d x0 (f x0)) (rofQ P)) :
    ∀ m n, rle (M.d (M.iter f x0 n) (M.iter f x0 (n + m))) (rofQ (qadd (qmul (qeps n) P) (qmul (qeps n) P)))
  | 0, n => by
    have z := qmul_nonneg (qeps_nonneg n) p0
    exact rle_trans (rle_of_rEq (M.d_self _)) (rle_rofQ (by rat_linarith))
  | m + 1, n => by
    have a := iter_step M hf x0 p0 h0 n
    have b := iter_tail M hf x0 p0 h0 m (n + 1)
    rw [Nat.succ_add] at b
    have t := M.d_tri (M.iter f x0 n) (M.iter f x0 (n + 1)) (M.iter f x0 (n + (m + 1)))
    have s := eps_P_split p0 n
    have z := qmul_nonneg (qeps_nonneg (n + 1)) p0
    exact rle_trans t (rle_trans (rle_add_q a b) (rle_rofQ (by rat_linarith)))

-- ── B4: Banach ──────────────────────────────────────────────────────────────────────────────────────────────────

/-- `a ≤ b`, `b + b ≤ a`, `0 ≤ a` give `a ≈ 0`. -/
theorem zero_of_le_half {a b : RExpr} (h1 : rle a b) (h2 : rle (radd b b) a) (h0 : rle rzero a) : rEq a rzero := by
  refine rEq_zero_of_small h0 fun k j => ?_
  obtain ⟨N1, u⟩ := h1 (k + 2)
  obtain ⟨N2, v⟩ := h2 (k + 2)
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have u1 := u n (Nat.le_trans (Nat.le_add_right N1 N2) hn)
  have v1 := v n (Nat.le_trans (Nat.le_add_left N2 N1) hn)
  change qle (qsub (a.seq n) (b.seq n)) (qeps (k + 2)) at u1
  change qle (qsub (qadd (b.seq n) (b.seq n)) (a.seq n)) (qeps (k + 2)) at v1
  change qle (qsub (a.seq n) (qeps k)) (qeps j)
  have t := rc_three_eps k
  have := qeps_nonneg j
  have := qeps_nonneg (k + 2)
  unfold qsub at *; rat_linarith

/-- **Banach's fixed point theorem** (contraction by ½): a complete metric space, `f` a contraction by ½ ⇒ a fixed
point `f L ≈ L`, unique up to the space's equality. -/
theorem banach (M : MetricOp) (hc : M.Complete) (f : M.X → M.X) (hf : M.Contr f) (x0 : M.X) :
    ∃ L, M.eqv (f L) L ∧ ∀ L', M.eqv (f L') L' → M.eqv L L' := by
  -- a power of two above d(x₀, f x₀)
  obtain ⟨E, N0, hE⟩ := rbounded (M.d x0 (f x0))
  have h0 : rle (M.d x0 (f x0)) (rofQ (qofInt (pow2 E))) := fun j => ⟨N0, fun n hn => by
    obtain ⟨c1, _⟩ := hE n hn
    have := qeps_nonneg j
    change qle (qsub ((M.d x0 (f x0)).seq n) (qofInt (pow2 E))) (qeps j)
    unfold qsub at *; rat_linarith⟩
  have p0 : qle qzero (qofInt (pow2 E)) := by
    obtain ⟨c1, c2⟩ := hE N0 (Nat.le_refl _)
    unfold qsub at c1 c2; rat_linarith
  -- the iterates are Cauchy with ν k = k + 2 + E
  have cauchy : ∀ k i j, k + 2 + E ≤ i → k + 2 + E ≤ j →
      rle (M.d (M.iter f x0 i) (M.iter f x0 j)) (rofQ (qeps k)) := by
    intro k i j hi hj
    obtain ⟨a, rfl⟩ := le_ex' hi
    obtain ⟨b, rfl⟩ := le_ex' hj
    have ta := iter_tail M hf x0 p0 h0 a (k + 2 + E)
    have tb := iter_tail M hf x0 p0 h0 b (k + 2 + E)
    have ta' := rle_respects (M.d_symm _ _) (rEq_refl _) ta
    have t := M.d_tri (M.iter f x0 (k + 2 + E + a)) (M.iter f x0 (k + 2 + E)) (M.iter f x0 (k + 2 + E + b))
    have pe := qpow2_mul_eps E (k + 2)
    have i1 : qEq (qmul (qeps (k + 2 + E)) (qofInt (pow2 E))) (qmul (qofInt (pow2 E)) (qeps (k + 2 + E))) := by
      rat_ring
    have s1 := qeps_succ_add (k + 1)
    have s0 := qeps_succ_add k
    refine rle_trans t (rle_trans (rle_add_q ta' tb) (rle_rofQ ?_))
    rat_linarith
  have mono : ∀ k, k + 2 + E ≤ (k + 1) + 2 + E := fun k =>
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_succ k) 2) E
  obtain ⟨L, hL⟩ := hc (M.iter f x0) (fun k => k + 2 + E) mono cauchy
  -- f L ≈ L
  have hLf : M.eqv (f L) L := by
    refine rEq_zero_of_small (M.d_nonneg _ _) fun k => ?_
    obtain ⟨I, hI⟩ := hL (k + 1)
    have a := rle_respects (M.d_symm _ _) (rEq_refl _) (hI I (Nat.le_refl I))
    have b := hI (I + 1) (Nat.le_succ I)
    have c := hf L (M.iter f x0 I)
    have s := qeps_succ_add (k + 1)
    have c' : rle (M.d (f L) (f (M.iter f x0 I))) (rofQ (qeps (k + 2))) :=
      rle_half_of (rle_trans c (rle_trans a (rle_rofQ (qle_of_qEq (qEq_symm s)))))
    have t := M.d_tri (f L) (f (M.iter f x0 I)) L
    have mn := rc_qeps_anti (Nat.le_succ (k + 1))
    have s0 := qeps_succ_add k
    exact rle_trans t (rle_trans (rle_add_q c' b) (rle_rofQ (by rat_linarith)))
  refine ⟨L, hLf, fun L' hL' => ?_⟩
  · -- uniqueness
    -- d(L, L') ≤ d(L, f L) + d(f L, f L') + d(f L', L'), the outer two ≈ 0
    have t1 := M.d_tri L (f L) L'
    have t2 := M.d_tri (f L) (f L') L'
    have z1 : rEq (M.d L (f L)) rzero := rEq_trans (M.d_symm _ _) hLf
    have h1 : rle (M.d L L') (M.d (f L) (f L')) := by
      have u := rle_drop_zero z1 t1
      have v := rle_respects (rEq_refl _) (radd_respects (rEq_refl _) hL') t2
      exact rle_trans u (rle_trans v (rle_of_rEq (radd_zero _)))
    exact zero_of_le_half h1 (hf L L') (M.d_nonneg L L')

end MetricOp

end VR.Numbers

#print axioms VR.Numbers.RCauchySeq.lim_hmod
#print axioms VR.Numbers.rMetric_isLim_of
#print axioms VR.Numbers.RMod.toR
#print axioms VR.Numbers.RMod.ofQ
#print axioms VR.Numbers.rModMetric
#print axioms VR.Numbers.rMod_complete
#print axioms VR.Numbers.rle_half_of
#print axioms VR.Numbers.le_ex'
#print axioms VR.Numbers.MetricOp.eps_P_split
#print axioms VR.Numbers.MetricOp.iter_step
#print axioms VR.Numbers.MetricOp.iter_tail
#print axioms VR.Numbers.MetricOp.zero_of_le_half
#print axioms VR.Numbers.MetricOp.banach
