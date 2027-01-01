-- VR-Audit: the audit does not survive a predicate that selects.
--
-- `HahnBanachOperational_Hilbert` says that the extension g of a computable f is computable.  With `IsComputableReal` that is no
-- claim at all, since it holds of every real.  Put in its place `IsRecursiveReal`, which does select, and the statement is FALSE: below all
-- the hypotheses of the audit hold (M = E = the plane, every distance to M is 0), the only extension is f itself, and f is not computable
-- on the ambient dense sequence.  The reason: nothing in the hypotheses links the dense sequence of the subspace to that of the space; here
-- one is the other turned by an angle that is not computable.
-- What remains true is the extension with the same norm.  Found by an adversarial reader on 2027-01-01.
import VRClassical.Audit.RecursiveReal
import VRClassical.Audit.HahnBanach
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

namespace VR.Audit.Limits

open VR.Audit ComplexConjugate

/-- a real between -1 and 1 that is not computable -/
theorem exists_small : ∃ x : ℝ, |x| ≤ 1 ∧ ¬ IsRecursiveReal x := by
  by_contra h
  push Not at h
  have hc : (Set.Icc (-1:ℝ) 1).Countable := countable_recursive.mono fun x hx => h x (abs_le.2 hx)
  have h1 := Cardinal.mk_Icc_real (show (-1:ℝ) < 1 by norm_num)
  have h2 := hc.le_aleph0
  rw [h1] at h2
  exact absurd Cardinal.aleph0_lt_continuum (not_lt.2 h2)

/-- the rational points of the plane, in a list -/
noncomputable def d (n : ℕ) : ℂ := ⟨((Denumerable.ofNat (ℚ × ℚ) n).1 : ℝ), ((Denumerable.ofNat (ℚ × ℚ) n).2 : ℝ)⟩

theorem d_dense : DenseRange d := by
  have h1 : DenseRange (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h2 : DenseRange (fun n => (((Denumerable.ofNat (ℚ × ℚ) n).1 : ℝ), ((Denumerable.ofNat (ℚ × ℚ) n).2 : ℝ))) := by
    have := h1.comp (Denumerable.eqv (ℚ × ℚ)).symm.surjective.denseRange (by fun_prop)
    exact this
  exact (Complex.equivRealProdCLM.symm.surjective.denseRange).comp h2 Complex.equivRealProdCLM.symm.continuous

/-- Every hypothesis of the audit (M = E, so every distance to M is 0), with computability that selects; and the
only extension (f itself) is not computable on the ambient dense sequence. -/
theorem audit_fails_recursively : ∃ (d s : ℕ → ℂ) (f : ℂ →L[ℝ] ℝ), DenseRange d ∧ DenseRange s ∧
    (∀ m n, IsRecursiveReal (inner ℝ (d m) (d n))) ∧ (∀ m, IsRecursiveReal (Metric.infDist (d m) ((⊤ : Submodule ℝ ℂ) : Set ℂ))) ∧
    (∀ n, IsRecursiveReal (f (s n))) ∧ IsRecursiveReal ‖f‖ ∧
    ∀ g : ℂ →L[ℝ] ℝ, (∀ x : (⊤ : Submodule ℝ ℂ), g x = f x) → ∃ n, ¬ IsRecursiveReal (g (d n)) := by
  obtain ⟨x, hx, hnr⟩ := exists_small
  have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) hx
  set y := Real.sqrt (1 - x ^ 2) with hy
  have hy2 : y * y = 1 - x ^ 2 := Real.mul_self_sqrt (by linarith)
  let u : ℂ := ⟨x, y⟩
  have hu : conj u * u = 1 := by
    apply Complex.ext
    · simp [u]; nlinarith
    · simp [u]; ring
  have hu0 : u ≠ 0 := by rintro h; rw [h] at hu; simp at hu
  have hnu : ‖u‖ = 1 := by
    have h : Complex.normSq u = 1 := by simp [u, Complex.normSq_apply]; nlinarith
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg u]
  let f : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj u))
  have hf : ∀ z, f z = (conj u * z).re := fun z => rfl
  refine ⟨d, fun n => u * d n, f, d_dense, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((mul_left_surjective₀ hu0).denseRange).comp d_dense (by fun_prop)
  · intro m n
    have : inner ℝ (d m) (d n) = (((Denumerable.ofNat (ℚ × ℚ) m).1 * (Denumerable.ofNat (ℚ × ℚ) n).1 +
        (Denumerable.ofNat (ℚ × ℚ) m).2 * (Denumerable.ofNat (ℚ × ℚ) n).2 : ℚ) : ℝ) := by
      rw [Complex.inner]; simp [d]; ring
    rw [this]; exact isRecursiveReal_rat _
  · intro m
    rw [Metric.infDist_zero_of_mem (by exact Submodule.mem_top)]
    exact_mod_cast isRecursiveReal_rat 0
  · intro n
    have : f (u * d n) = ((Denumerable.ofNat (ℚ × ℚ) n).1 : ℝ) := by
      rw [hf, ← mul_assoc, hu, one_mul]; rfl
    show IsRecursiveReal (f (u * d n))
    rw [this]; exact isRecursiveReal_rat _
  · have hn : ‖f‖ = 1 := by
      apply le_antisymm
      · refine f.opNorm_le_bound zero_le_one fun z => ?_
        rw [hf, Real.norm_eq_abs]
        calc |(conj u * z).re| ≤ ‖conj u * z‖ := Complex.abs_re_le_norm _
          _ = 1 * ‖z‖ := by rw [norm_mul, RCLike.norm_conj, hnu]
      · have h := f.le_opNorm u
        rw [hf, hu, hnu] at h; simpa using h
    rw [hn]; exact_mod_cast isRecursiveReal_rat 1
  · intro g hg
    obtain ⟨n, hn⟩ := (Denumerable.eqv (ℚ × ℚ)).symm.surjective (1, 0)
    refine ⟨n, ?_⟩
    have hd : d n = 1 := by
      have : Denumerable.ofNat (ℚ × ℚ) n = (1, 0) := hn
      unfold d; rw [this]; apply Complex.ext <;> simp
    have : g (d n) = x := by
      have h := hg ⟨d n, Submodule.mem_top⟩
      have h' : g (d n) = f (d n) := h
      rw [h', hf, hd, mul_one]; simp [u]
    rw [this]; exact hnr

#print axioms audit_fails_recursively

end VR.Audit.Limits
