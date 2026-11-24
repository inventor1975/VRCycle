-- VRCycle/Numbers/Division.lean
-- The integer words of VR numbers — Euclidean division, divisibility, factorial, binomial — with NO convention value,
-- on the empty axiom list.
--
-- 2026-11-24 (the curator: "VR как каркас"; ZTL's numeric floor takes its twin from here). A total function on ℕ must
-- return SOMETHING at a division by zero, and Lean returns 0: `7 / 0 = 0` is a convention, not arithmetic. Here the
-- divisor is `succ d` BY CONSTRUCTION: division by zero is not a value that was chosen, it is an application that cannot
-- be written. Every word below is a definition by structural recursion with its specification proved:
--   * `vdivmodS a d` = (q, r) with a = (d+1)·q + r and r ≤ d, and that pair is the ONLY one (`vdivmodS_unique`);
--   * `vdvd a b` := ∃ k, a·k = b — a witnessed divisibility (0 ∣ 0 holds by the definition, 0 ∣ b for b ≠ 0 does not:
--     the definition's own consequence, not a value picked to make a function total); decided through the remainder;
--   * `vfact`, `vchoose` (Pascal); `vchoose n k = 0` for k > n is the count of k-subsets, proved, not stipulated.
-- Every theorem on `[]`.
import VR.Numbers.IntegersOrd

namespace VR.Numbers

open VR

set_option genInjectivity false

-- ============================================================
-- §1. Euclidean division by `succ d`
-- ============================================================

/-- One step of the remainder: `r` grows by one, and wraps to 0 (with the quotient growing) when it reaches `d`. -/
def divStep (d : VRObj) (qr : VRObj × VRObj) : VRObj × VRObj :=
  match vleB d qr.2 with
  | true => (VRObj.succ qr.1, VRObj.base)
  | false => (qr.1, VRObj.succ qr.2)

/-- `(a / (d+1), a % (d+1))` by structural recursion on `a`. -/
def vdivmodS : VRObj → VRObj → VRObj × VRObj
  | VRObj.base, _ => (VRObj.base, VRObj.base)
  | VRObj.succ a, d => divStep d (vdivmodS a d)

/-- the quotient `a / (d+1)` -/
def vdivS (a d : VRObj) : VRObj := (vdivmodS a d).1
/-- the remainder `a % (d+1)` -/
def vmodS (a d : VRObj) : VRObj := (vdivmodS a d).2

theorem vmul_succ_right (a b : VRObj) : vmul a (VRObj.succ b) = vadd (vmul a b) a := rfl

/-- The specification: `a = (d+1)·q + r` and `r ≤ d`. -/
theorem vdivmodS_spec : ∀ a d : VRObj,
    vadd (vmul (VRObj.succ d) (vdivmodS a d).1) (vdivmodS a d).2 = a ∧ vle (vdivmodS a d).2 d := by
  intro a d
  induction a with
  | base => exact ⟨rfl, vle_zero_left d⟩
  | succ a ih =>
    obtain ⟨heq, hle⟩ := ih
    show vadd (vmul (VRObj.succ d) (divStep d (vdivmodS a d)).1) (divStep d (vdivmodS a d)).2 = VRObj.succ a
      ∧ vle (divStep d (vdivmodS a d)).2 d
    unfold divStep
    cases h : vleB d (vdivmodS a d).2 with
    | true =>
      have hdr : vle d (vdivmodS a d).2 := (vleB_iff _ _).mp h
      have hr : (vdivmodS a d).2 = d := vle_antisymm hle hdr
      refine ⟨?_, vle_zero_left d⟩
      show vmul (VRObj.succ d) (VRObj.succ (vdivmodS a d).1) = VRObj.succ a
      rw [vmul_succ_right]
      show VRObj.succ (vadd (vmul (VRObj.succ d) (vdivmodS a d).1) d) = VRObj.succ a
      rw [hr] at heq
      exact congrArg VRObj.succ heq
    | false =>
      have hne : (vdivmodS a d).2 ≠ d := fun he =>
        Bool.noConfusion (h.symm.trans ((vleB_iff _ _).mpr (by rw [he]; exact vle_refl d)))
      exact ⟨congrArg VRObj.succ heq, vlt_of_vle_of_ne hle hne⟩

/-- No `vadd (succ d) x` fits under `d`. -/
theorem not_vle_succ_add (d x : VRObj) : ¬ vle (vadd (VRObj.succ d) x) d := fun ⟨n, hn⟩ =>
  vlt_irrefl d ⟨vadd x n, by rw [← T2_vadd_assoc]; exact hn⟩

/-- Uniqueness of the pair: two representations `(d+1)·q + r` with `r ≤ d` of one number coincide. -/
theorem divmod_unique {d q r q' r' : VRObj} (hr : vle r d) (hr' : vle r' d)
    (h : vadd (vmul (VRObj.succ d) q) r = vadd (vmul (VRObj.succ d) q') r') : q = q' ∧ r = r' := by
  -- one of the quotients is the other plus t; t ≠ 0 would put (d+1) + … under d
  have key : ∀ {q r q' r' : VRObj}, vle r d → vle r' d → vle q q' →
      vadd (vmul (VRObj.succ d) q) r = vadd (vmul (VRObj.succ d) q') r' → q = q' ∧ r = r' := by
    intro q r q' r' hr _ ⟨t, ht⟩ h
    rw [← ht, T3_vmul_distrib, T2_vadd_assoc] at h
    have hc := vadd_left_cancel h
    cases t with
    | base => exact ⟨ht, hc.trans (vadd_zero_left r')⟩
    | succ t =>
      exfalso
      apply not_vle_succ_add d (vadd (vmul (VRObj.succ d) t) r')
      have e : vadd (vmul (VRObj.succ d) (VRObj.succ t)) r'
          = vadd (VRObj.succ d) (vadd (vmul (VRObj.succ d) t) r') := by
        rw [vmul_succ_right, T1_vadd_comm (vmul (VRObj.succ d) t) (VRObj.succ d), T2_vadd_assoc]
      rw [← e, ← hc]
      exact hr
  rcases vle_total q q' with hq | hq
  · exact key hr hr' hq h
  · have ⟨a, b⟩ := key hr' hr hq h.symm
    exact ⟨a.symm, b.symm⟩

/-- `vdivmodS` is the ONLY pair with its specification. -/
theorem vdivmodS_unique {a d q r : VRObj} (hr : vle r d) (h : vadd (vmul (VRObj.succ d) q) r = a) :
    vdivmodS a d = (q, r) := by
  have ⟨hs, hle⟩ := vdivmodS_spec a d
  have ⟨e1, e2⟩ := divmod_unique hle hr (hs.trans h.symm)
  exact Prod.ext e1 e2

-- ============================================================
-- §2. Divisibility, witnessed
-- ============================================================

/-- `a ∣ b` := some `k` with `a·k = b`. -/
def vdvd (a b : VRObj) : Prop := ∃ k : VRObj, vmul a k = b

/-- for a positive divisor: divisibility is a zero remainder -/
theorem vdvd_succ_iff (d b : VRObj) : vdvd (VRObj.succ d) b ↔ vmodS b d = VRObj.base := by
  constructor
  · intro ⟨k, hk⟩
    have := vdivmodS_unique (a := b) (d := d) (q := k) (r := VRObj.base) (vle_zero_left d) hk
    unfold vmodS
    rw [this]
  · intro h
    have ⟨hs, _⟩ := vdivmodS_spec b d
    refine ⟨vdivS b d, ?_⟩
    have hs' := hs
    unfold vmodS at h
    rw [h] at hs'
    exact hs'

theorem vmul_base_left : ∀ k : VRObj, vmul VRObj.base k = VRObj.base := by
  intro k
  induction k with
  | base => rfl
  | succ k ih => show vadd (vmul VRObj.base k) VRObj.base = VRObj.base; rw [ih]; rfl

/-- `0 ∣ b` exactly when `b = 0` — what the definition says, not a value chosen -/
theorem vdvd_base_iff (b : VRObj) : vdvd VRObj.base b ↔ b = VRObj.base :=
  ⟨fun ⟨k, hk⟩ => hk.symm.trans (vmul_base_left k), fun h => ⟨VRObj.base, h.symm⟩⟩

/-- divisibility is decided (by the remainder; at 0, by `b = 0`) -/
def vdvdB : VRObj → VRObj → Bool
  | VRObj.base, VRObj.base => true
  | VRObj.base, VRObj.succ _ => false
  | VRObj.succ d, b => match vmodS b d with
    | VRObj.base => true
    | VRObj.succ _ => false

theorem vdvdB_iff : ∀ a b : VRObj, vdvdB a b = true ↔ vdvd a b
  | VRObj.base, VRObj.base => ⟨fun _ => (vdvd_base_iff _).mpr rfl, fun _ => rfl⟩
  | VRObj.base, VRObj.succ b =>
    ⟨fun h => Bool.noConfusion h, fun h => VRObj.noConfusion ((vdvd_base_iff _).mp h)⟩
  | VRObj.succ d, b => by
    -- no `rw` with an ↔ here: it would bring `propext` (the VR library is guarded on `[]`)
    have key : ∀ m : VRObj, (match m with | VRObj.base => true | VRObj.succ _ => false) = true ↔ m = VRObj.base
      | VRObj.base => ⟨fun _ => rfl, fun _ => rfl⟩
      | VRObj.succ _ => ⟨fun h => Bool.noConfusion h, fun h => VRObj.noConfusion h⟩
    exact ⟨fun h => (vdvd_succ_iff d b).mpr ((key (vmodS b d)).mp h),
           fun h => (key (vmodS b d)).mpr ((vdvd_succ_iff d b).mp h)⟩

instance vdvd.decidable (a b : VRObj) : Decidable (vdvd a b) :=
  match h : vdvdB a b with
  | true => isTrue ((vdvdB_iff a b).mp h)
  | false => isFalse (fun hd => Bool.noConfusion (h.symm.trans ((vdvdB_iff a b).mpr hd)))

-- ============================================================
-- §3. Factorial and binomial
-- ============================================================

/-- `n!` -/
def vfact : VRObj → VRObj
  | VRObj.base => VRObj.succ VRObj.base
  | VRObj.succ n => vmul (VRObj.succ n) (vfact n)

/-- `C(n, k)` by Pascal's rule -/
def vchoose : VRObj → VRObj → VRObj
  | _, VRObj.base => VRObj.succ VRObj.base
  | VRObj.base, VRObj.succ _ => VRObj.base
  | VRObj.succ n, VRObj.succ k => vadd (vchoose n k) (vchoose n (VRObj.succ k))

/-- `C(n, k) = 0` for `k > n`: there is no k-subset of an n-set — proved from Pascal's rule, not stipulated -/
theorem vchoose_eq_base_of_lt : ∀ n k : VRObj, vlt n k → vchoose n k = VRObj.base := by
  intro n
  induction n with
  | base =>
    intro k hk
    cases k with
    | base => exact absurd hk (vlt_irrefl VRObj.base)
    | succ k => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | base => exact absurd (vle_of_vlt hk) (fun ⟨m, hm⟩ => VRObj.noConfusion ((vadd_succ_left n m).symm.trans hm))
    | succ k =>
      have hnk : vlt n k := vle_succ_succ_iff.mp hk
      show vadd (vchoose n k) (vchoose n (VRObj.succ k)) = VRObj.base
      rw [ih k hnk, ih (VRObj.succ k) (vle_trans hnk ⟨VRObj.succ VRObj.base, rfl⟩)]
      rfl

theorem vchoose_self : ∀ n : VRObj, vchoose n n = VRObj.succ VRObj.base := by
  intro n
  induction n with
  | base => rfl
  | succ n ih =>
    show vadd (vchoose n n) (vchoose n (VRObj.succ n)) = VRObj.succ VRObj.base
    rw [ih, vchoose_eq_base_of_lt n (VRObj.succ n) (vle_refl _)]
    rfl

theorem vfact_ne_base : ∀ n : VRObj, vfact n ≠ VRObj.base := by
  intro n
  induction n with
  | base => exact fun h => VRObj.noConfusion h
  | succ n ih =>
    intro h
    -- (n+1)·n! = (n+1)·(m+1) = (n+1)·m + (n+1), a successor
    cases hf : vfact n with
    | base => exact ih hf
    | succ m =>
      have : vmul (VRObj.succ n) (vfact n) = VRObj.succ (vadd (vmul (VRObj.succ n) m) n) := by
        rw [hf, vmul_succ_right]; rfl
      exact VRObj.noConfusion (this.symm.trans h)

end VR.Numbers

#print axioms VR.Numbers.divStep
#print axioms VR.Numbers.vdivmodS
#print axioms VR.Numbers.vdivS
#print axioms VR.Numbers.vmodS
#print axioms VR.Numbers.vdvd
#print axioms VR.Numbers.vdvdB
#print axioms VR.Numbers.vfact
#print axioms VR.Numbers.vchoose
#print axioms VR.Numbers.vmul_succ_right
#print axioms VR.Numbers.vdivmodS_spec
#print axioms VR.Numbers.not_vle_succ_add
#print axioms VR.Numbers.divmod_unique
#print axioms VR.Numbers.vdivmodS_unique
#print axioms VR.Numbers.vdvd_succ_iff
#print axioms VR.Numbers.vmul_base_left
#print axioms VR.Numbers.vdvd_base_iff
#print axioms VR.Numbers.vdvdB_iff
#print axioms VR.Numbers.vdvd.decidable
#print axioms VR.Numbers.vchoose_eq_base_of_lt
#print axioms VR.Numbers.vchoose_self
#print axioms VR.Numbers.vfact_ne_base
