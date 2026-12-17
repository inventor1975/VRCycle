-- VRCycle/Continuum/BarFree.lean
-- Operational Continuum (Path 1): full cover soundness of the binary spread, FREE — no bar induction.
--
-- After the locality repair of 2026-12-17 (VR 4eb4e91; the curator: «смысл VR … никаких аксиом»): the postulated rule
-- `local_` (a ≤ b, a ◁ U ⇒ a ◁ {c ∈ U | c ≤ b}) is gone. Finding CONT-2 (Cover.lean) said full soundness
-- `IsBar B → ∀ α, α.Meets B` is not free by induction on `CoverGen` because `local_` and `ref_mono` pull opposite ways,
-- and BarSound.lean put it under a `BarInduction` hypothesis. Without `local_` it IS free, by induction on `CoverGen`
-- with the motive "every branch through s meets U":
--   * basic — a branch through s continues through one child (`through_meets_children`);
--   * mem — the branch's segment of length |s| is s itself;
--   * trans — the branch passes through the node where it met U;
--   * ref_mono — through a longer node ⇒ through each prefix (`through_prefix`);
--   * meet — the two meeting segments of ONE branch are comparable; the longer lies below both (Nat.le_total — no LEM).
-- Said, a consequence for the old file: under the removed rule `BarInduction` was REFUTABLE (the root was covered by a
-- family with no member; BarInduction with Q := False gives False), so the old `cover_sound` held vacuously. Bar
-- induction is needed only for COMPLETENESS (every branch meets B ⇒ cov [] B) — the genuine bar theorem.
-- Prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 31 (4a5c745).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Continuum.Cover
import VR.Continuum.Spread
open scoped VRCycle.Set

namespace VRCycle.Continuum

open VRCycle.Topology

set_option genInjectivity false

theorem le_ex_nat {m n : Nat} (h : m ≤ n) : ∃ k, n = m + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by rw [hk]; rfl⟩

theorem Branch.length_take (α : Branch) (n : Nat) : (α.take n).length = n := by
  show ((List.range n).map α).length = n
  rw [ListCore.length_map', ListCore.length_range']

/-- A shorter segment of a branch is a prefix of a longer one. -/
theorem Branch.take_prefix (α : Branch) (n : Nat) : ∀ k, α.take n <+: α.take (n + k)
  | 0 => ⟨[], ListCore.append_nil' _⟩
  | k + 1 => by
    obtain ⟨x, hx⟩ := Branch.take_prefix α n k
    refine ⟨x ++ [α (n + k)], ?_⟩
    show α.take n ++ (x ++ [α (n + k)]) = α.take ((n + k) + 1)
    rw [Branch.take_succ, ← hx, ListCore.append_assoc']

/-- Two decompositions with left parts of the same length have the same left part. -/
theorem append_eq_left {β : Type _} : ∀ {l1 l2 r1 r2 : List β}, l1.length = l2.length →
    l1 ++ r1 = l2 ++ r2 → l1 = l2
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, hl, _ => by cases hl
  | _ :: _, [], _, _, hl, _ => by cases hl
  | a :: as, b :: bs, r1, r2, hl, h => by
    have h' : a :: (as ++ r1) = b :: (bs ++ r2) := h
    have e1 : a = b := (List.cons.inj h').1
    have e2 : as ++ r1 = bs ++ r2 := (List.cons.inj h').2
    have hl' : as.length = bs.length := Nat.succ.inj hl
    rw [e1, append_eq_left hl' e2]

/-- Through a node ⇒ through each prefix of it. -/
theorem through_prefix {α : Branch} {s t : List Bool} (hs : α.Through s) (hts : t <+: s) : α.Through t := by
  obtain ⟨x, hx⟩ := hts
  obtain ⟨y, hy⟩ := Branch.take_prefix α t.length x.length
  have e1 : α.take (t.length + x.length) = t ++ x := by
    have hl : s.length = t.length + x.length := by rw [← hx]; exact ListCore.length_append' t x
    have : α.take s.length = s := hs
    rw [hl] at this; rw [this, hx]
  have e2 : α.take t.length ++ y = t ++ x := by rw [hy, e1]
  exact append_eq_left (Branch.length_take α t.length) e2

/-- **Full cover soundness, free**: a formal cover of a node is met by every branch through the node. -/
theorem cov_sound_free {s : List Bool} {U : Set (List Bool)} (h : binarySpread.cov s U) :
    ∀ α : Branch, α.Through s → α.Meets U := by
  change CoverGen nodeLe spreadBasicCov s U at h
  induction h with
  | basic hb =>
    intro α hα
    have e : _ = children _ := hb
    rw [e]; exact through_meets_children α _ hα
  | mem hm =>
    intro α hα
    exact ⟨_, by rw [hα]; exact hm⟩
  | trans _ _ ih1 ih2 =>
    intro α hα
    obtain ⟨n, hn⟩ := ih1 α hα
    have ht : α.Through (α.take n) := by
      show α.take (α.take n).length = α.take n
      rw [Branch.length_take]
    exact ih2 _ hn α ht
  | ref_mono hab _ ih =>
    intro α hα
    exact ih α (through_prefix hα hab)
  | meet _ _ ih1 ih2 =>
    intro α hα
    obtain ⟨n, hn⟩ := ih1 α hα
    obtain ⟨m, hm⟩ := ih2 α hα
    rcases Nat.le_total n m with hnm | hmn
    · obtain ⟨k, rfl⟩ := le_ex_nat hnm
      exact ⟨n + k, _, hn, _, hm, Branch.take_prefix α n k, nodeLe_refl _⟩
    · obtain ⟨k, rfl⟩ := le_ex_nat hmn
      exact ⟨m + k, _, hn, _, hm, nodeLe_refl _, Branch.take_prefix α m k⟩

/-- **Bar soundness, free**: every branch meets a formal bar — no bar induction. -/
theorem bar_sound_free {B : Set (List Bool)} (hB : IsBar B) : ∀ α : Branch, α.Meets B :=
  fun α => cov_sound_free hB α rfl

end VRCycle.Continuum

#print axioms VRCycle.Continuum.Branch.take_prefix
#print axioms VRCycle.Continuum.append_eq_left
#print axioms VRCycle.Continuum.through_prefix
#print axioms VRCycle.Continuum.cov_sound_free
#print axioms VRCycle.Continuum.bar_sound_free
