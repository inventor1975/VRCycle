-- VRCycle/Numbers/SpernerN.lean
-- Sperner's lemma in EVERY dimension `n`, by parity, with the fully labelled cell FOUND by a search (2026-12-19, the
-- curator's «Общий n-мерный Брауэр … — берись»; stages N1–N2 of addendum 53).
--
-- Points are lists of naturals, the head coordinate first; the head coordinate goes with the top label `n`.
--   * N1, the parity of one simplex: `m+2` labels `≤ m+1` cover `0..m+1` iff the xor over the facets of "covers
--     `0..m`" is true — by counting (`cnt`, `rs`), no case table                                            (`parity`)
--   * the prism over a simplex `τ` between layers `k` and `k+1` (the staircase triangulation); its boundary, as an xor
--     over any test `g`, is the bottom, the top and the prisms over the facets of `τ`              (`prism_formula`)
--   * the grid `G N n` (every axis `0..N`) is built by prisms over `G N (n−1)`; its boundary `Bd N n`, face by face,
--     is what is left of the xor of all facets — every inner facet is met twice                         (`boundary`)
--   * every cell is `n+1` grid points, all corners of one unit box (`G_cell`); every boundary simplex lies on a face
--     (`Bd_face`)
--   * under the face conditions (`Bnd`: labels `≤ n`; head `= 0` → label `≠ n`, head `= N` → label `≥ n`, then the
--     same one dimension down at every head value) the count of fully labelled cells is odd: the bottom face is
--     Sperner one dimension down, every other face misses a label                                       (`odd_full`)
--   * `findCell` returns the first fully labelled cell                                                  (`spernerN`)
-- Booleans on Nat by full tables (no wildcard over an overlap — it brings `propext`), own cancellation (the core
-- `Nat.add_right_cancel` and `Nat.succ_ne_zero` carry `propext`, MEASURED 2026-12-19); no LEM, no `decide` on
-- propositions, no `omega`, no `simp`, no `funext`.
-- Not claimed: any triangulation but this prism (staircase) one; uniqueness or a count of the fully labelled cells
-- beyond its parity; speed — the search walks all N^n·n! cells.
-- Refuted in evaluation before landing (addendum 53): the parity without the length condition ([0,1,1]: cov true,
-- facet xor false); one simplex per prism (the prism formula fails on an indicator test); no top condition
-- (n = 1, N = 1, both labels 0: no full cell).
-- Prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 53 (56c6760).
--
-- Axiom profile: the empty axiom list (measured at the bottom; guarded by `VR/Guard.lean`).
import VR.Numbers.Sperner3

namespace VR.Numbers.SpernerN

open VR.Numbers.Sperner
open VR.Numbers.Sperner3 (ba bo)

set_option genInjectivity false

-- ── Booleans on Nat, by tables ────────────────────────────────────────────────────────────────────────────────────
def beqN : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | n + 1, m + 1 => beqN n m

def ltB : Nat → Nat → Bool
  | 0, 0 => false
  | 0, _ + 1 => true
  | _ + 1, 0 => false
  | n + 1, m + 1 => ltB n m

def nb : Bool → Bool
  | true => false
  | false => true

def ge1 : Nat → Bool
  | 0 => false
  | _ + 1 => true

def ge2 : Nat → Bool
  | 0 => false
  | n + 1 => ge1 n

def odd : Nat → Bool
  | 0 => false
  | n + 1 => nb (odd n)

theorem beqN_self : ∀ n, beqN n n = true
  | 0 => rfl
  | n + 1 => beqN_self n

theorem beqN_eq : ∀ {a b : Nat}, beqN a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beqN_eq (a := a) (b := b) h)

theorem beqN_lt : ∀ {a b : Nat}, a < b → beqN a b = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => beqN_lt (a := a) (b := b) (Nat.lt_of_succ_lt_succ h)

theorem beqN_gt : ∀ {a b : Nat}, b < a → beqN a b = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => beqN_gt (a := a) (b := b) (Nat.lt_of_succ_lt_succ h)

theorem ltB_true : ∀ {a b : Nat}, a < b → ltB a b = true
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => ltB_true (a := a) (b := b) (Nat.lt_of_succ_lt_succ h)

theorem ltB_false : ∀ {a b : Nat}, b ≤ a → ltB a b = false
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => ltB_false (a := a) (b := b) (Nat.le_of_succ_le_succ h)

theorem bo_true (a : Bool) : bo a true = true := by cases a <;> rfl
theorem bo_false (a : Bool) : bo a false = a := by cases a <;> rfl
theorem ba_true (a : Bool) : ba a true = a := by cases a <;> rfl

-- ── counts, sums over a range, lists ──────────────────────────────────────────────────────────────────────────────
/-- How many entries equal `t`. -/
def cnt (t : Nat) : List Nat → Nat
  | [] => 0
  | x :: l => cond (beqN t x) (cnt t l + 1) (cnt t l)

/-- `1` if `t = x`, else `0`. -/
def dl (t x : Nat) : Nat := cond (beqN t x) 1 0

theorem cnt_cons (t x : Nat) (l : List Nat) : cnt t (x :: l) = cnt t l + dl t x := by
  show cond (beqN t x) (cnt t l + 1) (cnt t l) = cnt t l + dl t x
  unfold dl; cases beqN t x <;> rfl

/-- The sum `f 0 + … + f (K−1)`. -/
def rs (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => rs f K + f K

theorem rs_congr {f g : Nat → Nat} : ∀ K, (∀ t, t < K → f t = g t) → rs f K = rs g K
  | 0, _ => rfl
  | K + 1, H => by
    show rs f K + f K = rs g K + g K
    rw [rs_congr K (fun t ht => H t (Nat.lt_of_lt_of_le ht (Nat.le_succ K))), H K (Nat.lt_succ_self K)]

theorem rs_add (f g : Nat → Nat) : ∀ K, rs (fun t => f t + g t) K = rs f K + rs g K
  | 0 => rfl
  | K + 1 => by
    show rs (fun t => f t + g t) K + (f K + g K) = (rs f K + f K) + (rs g K + g K)
    rw [rs_add f g K, Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (rs g K) (f K) (g K)]

theorem rs_zero : ∀ K, rs (fun _ => 0) K = 0
  | 0 => rfl
  | K + 1 => by show rs (fun _ => 0) K + 0 = 0; rw [rs_zero K]

theorem rs_single {x : Nat} : ∀ K, x < K → rs (fun t => dl t x) K = 1
  | 0, h => absurd h (Nat.not_succ_le_zero _)
  | K + 1, h => by
    show rs (fun t => dl t x) K + dl K x = 1
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | e
    · subst e
      have z : rs (fun t => dl t x) x = rs (fun _ => 0) x :=
        rs_congr x (fun t ht => by unfold dl; rw [beqN_lt ht]; rfl)
      have d : dl x x = 1 := by unfold dl; rw [beqN_self]; rfl
      rw [z, rs_zero, d]
    · have d : dl K x = 0 := by unfold dl; rw [beqN_gt e]; rfl
      rw [rs_single K e, d]

theorem rs_shift {f e : Nat → Nat} : ∀ K, (∀ t, t < K → f t = e t + 1) → rs f K = rs e K + K
  | 0, _ => rfl
  | K + 1, H => by
    show rs f K + f K = (rs e K + e K) + (K + 1)
    rw [rs_shift K (fun t ht => H t (Nat.lt_of_lt_of_le ht (Nat.le_succ K))), H K (Nat.lt_succ_self K),
      Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm K (e K) 1]

theorem term_le_rs (f : Nat → Nat) {u : Nat} : ∀ K, u < K → f u ≤ rs f K
  | 0, h => absurd h (Nat.not_succ_le_zero _)
  | K + 1, h => by
    show f u ≤ rs f K + f K
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | e
    · subst e; exact Nat.le_add_left (f u) (rs f u)
    · exact Nat.le_trans (term_le_rs f K e) (Nat.le_add_right _ _)

/-- Every entry is `< K`. -/
def AllLt (K : Nat) : List Nat → Prop
  | [] => True
  | x :: l => x < K ∧ AllLt K l

/-- **The counts below `K` add up to the length.** -/
theorem sum_cnt {K : Nat} : ∀ l, AllLt K l → rs (fun t => cnt t l) K = l.length
  | [], _ => rs_zero K
  | x :: l, ⟨hx, hl⟩ => by
    have e : rs (fun t => cnt t (x :: l)) K = rs (fun t => cnt t l + dl t x) K :=
      rs_congr K (fun t _ => cnt_cons t x l)
    rw [e, rs_add, sum_cnt l hl, rs_single K hx]; rfl

/-- Own cancellation (the core one carries `propext`, MEASURED 19.12). -/
theorem add_rcancel {a b : Nat} : ∀ k, a + k = b + k → a = b
  | 0, h => h
  | k + 1, h => add_rcancel k (Nat.succ.inj h)

-- ── xor over a list ───────────────────────────────────────────────────────────────────────────────────────────────
def xsumL {α : Type} (g : α → Bool) : List α → Bool
  | [] => false
  | a :: l => bx (g a) (xsumL g l)

/-- A property of every entry. -/
def AllL {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: l => P a ∧ AllL P l

theorem xsumL_congr {α : Type} {g h : α → Bool} : ∀ l, AllL (fun a => g a = h a) l → xsumL g l = xsumL h l
  | [], _ => rfl
  | a :: l, ⟨e, H⟩ => by show bx (g a) (xsumL g l) = bx (h a) (xsumL h l); rw [e, xsumL_congr l H]

theorem xsumL_map {α β : Type} (g : β → Bool) (f : α → β) : ∀ l, xsumL g (l.map f) = xsumL (fun a => g (f a)) l
  | [] => rfl
  | a :: l => by show bx (g (f a)) (xsumL g (l.map f)) = bx (g (f a)) (xsumL (fun a => g (f a)) l); rw [xsumL_map g f l]

theorem xsumL_false {α : Type} {g : α → Bool} : ∀ l, AllL (fun a => g a = false) l → xsumL g l = false
  | [], _ => rfl
  | a :: l, ⟨e, H⟩ => by show bx (g a) (xsumL g l) = false; rw [e, xsumL_false l H]; rfl

theorem AllL_map {α β : Type} {P : β → Prop} (f : α → β) : ∀ l, AllL (fun a => P (f a)) l → AllL P (l.map f)
  | [], _ => trivial
  | _ :: l, ⟨p, H⟩ => ⟨p, AllL_map f l H⟩

theorem AllL_imp {α : Type} {P Q : α → Prop} (H : ∀ a, P a → Q a) : ∀ l, AllL P l → AllL Q l
  | [], _ => trivial
  | a :: l, ⟨p, h⟩ => ⟨H a p, AllL_imp H l h⟩

-- ── facets ────────────────────────────────────────────────────────────────────────────────────────────────────────
/-- Every way to take one entry out: (the entry, the rest). -/
def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: l => (x, l) :: (picks l).map (fun p => (p.1, x :: p.2))

/-- The facets of a simplex: drop one vertex. -/
def facets {α : Type} (l : List α) : List (List α) := (picks l).map Prod.snd

theorem picks_fst {α : Type} (H : α → Bool) : ∀ l : List α, xsumL (fun p => H p.1) (picks l) = xsumL H l
  | [] => rfl
  | x :: l => by
    show bx (H x) (xsumL (fun p => H p.1) ((picks l).map (fun p => (p.1, x :: p.2)))) = bx (H x) (xsumL H l)
    rw [xsumL_map, picks_fst H l]

theorem picks_cnt : ∀ l : List Nat, AllL (fun p => ∀ t, cnt t l = cnt t p.2 + dl t p.1) (picks l)
  | [] => trivial
  | x :: l => ⟨fun t => cnt_cons t x l, AllL_map _ (picks l) (AllL_imp (fun p h t => by
      show cnt t (x :: l) = cnt t (x :: p.2) + dl t p.1
      rw [cnt_cons, cnt_cons, h t, Nat.add_right_comm]) (picks l) (picks_cnt l))⟩

-- ── covering ──────────────────────────────────────────────────────────────────────────────────────────────────────
/-- Every label `0..m` occurs. -/
def cov : Nat → List Nat → Bool
  | 0, l => ge1 (cnt 0 l)
  | m + 1, l => ba (cov m l) (ge1 (cnt (m + 1) l))

theorem ge1_add {a : Nat} (d : Nat) (h : ge1 a = true) : ge1 (a + d) = true := by
  cases a with
  | zero => exact Bool.noConfusion h
  | succ a => rw [Nat.succ_add]; rfl

theorem cov_mono {l r : List Nat} {x : Nat} (hc : ∀ t, cnt t l = cnt t r + dl t x) :
    ∀ m, cov m r = true → cov m l = true
  | 0, h => by show ge1 (cnt 0 l) = true; rw [hc 0]; exact ge1_add _ h
  | m + 1, h => by
    show ba (cov m l) (ge1 (cnt (m + 1) l)) = true
    have h1 : cov m r = true := by
      revert h; show ba (cov m r) (ge1 (cnt (m + 1) r)) = true → cov m r = true
      cases cov m r <;> intro h <;> first | rfl | exact h
    have h2 : ge1 (cnt (m + 1) r) = true := by
      revert h; show ba (cov m r) (ge1 (cnt (m + 1) r)) = true → ge1 (cnt (m + 1) r) = true
      rw [h1]; exact fun h => h
    rw [cov_mono hc m h1, hc (m + 1), ge1_add _ h2]; rfl

theorem cov_ge1 : ∀ {m t : Nat} {l : List Nat}, cov m l = true → t ≤ m → ge1 (cnt t l) = true
  | 0, 0, _, h, _ => h
  | 0, _ + 1, _, _, ht => absurd ht (Nat.not_succ_le_zero _)
  | m + 1, t, l, h, ht => by
    have h1 : cov m l = true := by
      revert h; show ba (cov m l) (ge1 (cnt (m + 1) l)) = true → cov m l = true
      cases cov m l <;> intro h <;> first | rfl | exact h
    have h2 : ge1 (cnt (m + 1) l) = true := by
      revert h; show ba (cov m l) (ge1 (cnt (m + 1) l)) = true → ge1 (cnt (m + 1) l) = true
      rw [h1]; exact fun h => h
    rcases Nat.eq_or_lt_of_le ht with e | e
    · rw [e]; exact h2
    · exact cov_ge1 h1 (Nat.le_of_lt_succ e)

theorem ge1_succ_cnt {a b : Nat} (h : a = b + 1) : ge1 b = ge2 a := by rw [h]; rfl

/-- **A facet covers `0..m` iff the dropped value occurred twice or is above `m`** (when the simplex covers `0..m`). -/
theorem pick_cov {l r : List Nat} {x : Nat} (hc : ∀ t, cnt t l = cnt t r + dl t x) :
    ∀ m, cov m l = true → cov m r = bo (ge2 (cnt x l)) (ltB m x)
  | 0, h => by
    show ge1 (cnt 0 r) = bo (ge2 (cnt x l)) (ltB 0 x)
    cases x with
    | zero =>
      rw [ge1_succ_cnt (hc 0)]; exact (bo_false _).symm
    | succ x =>
      have e : cnt 0 l = cnt 0 r := by rw [hc 0]; rfl
      show ge1 (cnt 0 r) = bo (ge2 (cnt (x + 1) l)) true
      rw [← e, bo_true]; exact h
  | m + 1, h => by
    have h1 : cov m l = true := by
      revert h; show ba (cov m l) (ge1 (cnt (m + 1) l)) = true → cov m l = true
      cases cov m l <;> intro h <;> first | rfl | exact h
    have h2 : ge1 (cnt (m + 1) l) = true := by
      revert h; show ba (cov m l) (ge1 (cnt (m + 1) l)) = true → ge1 (cnt (m + 1) l) = true
      rw [h1]; exact fun h => h
    show ba (cov m r) (ge1 (cnt (m + 1) r)) = bo (ge2 (cnt x l)) (ltB (m + 1) x)
    rw [pick_cov hc m h1]
    rcases Nat.lt_or_ge x (m + 1) with lt | ge
    · have d : dl (m + 1) x = 0 := by unfold dl; rw [beqN_gt lt]; rfl
      have e : cnt (m + 1) r = cnt (m + 1) l := by rw [hc (m + 1), d]; rfl
      rw [e, h2, ltB_false (Nat.le_of_lt_succ lt), ltB_false (Nat.le_of_lt lt), ba_true]
    · rcases Nat.eq_or_lt_of_le ge with eq | gt
      · subst eq
        have d : dl (m + 1) (m + 1) = 1 := by unfold dl; rw [beqN_self]; rfl
        have e : cnt (m + 1) l = cnt (m + 1) r + 1 := by rw [hc (m + 1), d]
        rw [ge1_succ_cnt e, ltB_true (Nat.lt_succ_self m), ltB_false (Nat.le_refl (m + 1)), bo_true, bo_false]; rfl
      · have d : dl (m + 1) x = 0 := by unfold dl; rw [beqN_lt gt]; rfl
        have e : cnt (m + 1) r = cnt (m + 1) l := by rw [hc (m + 1), d]; rfl
        rw [e, h2, ltB_true (Nat.lt_trans (Nat.lt_succ_self m) gt), ltB_true gt, bo_true]; rfl

-- ── grouping by value ─────────────────────────────────────────────────────────────────────────────────────────────
theorem xs_single (H : Nat → Bool) {x : Nat} : ∀ K, x < K → xs (fun t => ba (beqN t x) (H t)) K = H x
  | 0, h => absurd h (Nat.not_succ_le_zero _)
  | K + 1, h => by
    show bx (xs (fun t => ba (beqN t x) (H t)) K) (ba (beqN K x) (H K)) = H x
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | e
    · subst e
      rw [xs_false x (fun t ht => by rw [beqN_lt ht]; rfl), beqN_self]
      cases H x <;> rfl
    · rw [xs_single H K e, beqN_gt e]; exact bx_false _

theorem odd_flip (o b h : Bool) :
    ba (cond b (nb o) o) h = bx (ba o h) (ba b h) := by
  cases o <;> cases b <;> cases h <;> rfl

/-- **The xor of `H` over the entries, grouped by value**: each value counts with the parity of its count. -/
theorem group (H : Nat → Bool) {K : Nat} : ∀ l, AllLt K l → xsumL H l = xs (fun t => ba (odd (cnt t l)) (H t)) K
  | [], _ => (xs_false K (fun _ _ => rfl)).symm
  | x :: l, ⟨hx, hl⟩ => by
    show bx (H x) (xsumL H l) = xs (fun t => ba (odd (cnt t (x :: l))) (H t)) K
    have e : ∀ t, t < K → ba (odd (cnt t (x :: l))) (H t) = bx (ba (odd (cnt t l)) (H t)) (ba (beqN t x) (H t)) :=
      fun t _ => by
        have c : odd (cnt t (x :: l)) = cond (beqN t x) (nb (odd (cnt t l))) (odd (cnt t l)) := by
          show odd (cond (beqN t x) (cnt t l + 1) (cnt t l)) = cond (beqN t x) (nb (odd (cnt t l))) (odd (cnt t l))
          cases beqN t x <;> rfl
        rw [c]; exact odd_flip _ _ _
    rw [xs_congr K e, xs_bx, xs_single H K hx, group H l hl]
    cases H x <;> cases xs (fun t => ba (odd (cnt t l)) (H t)) K <;> rfl

-- ── the parity of one simplex ─────────────────────────────────────────────────────────────────────────────────────
theorem pred_succ_of_ge1 : ∀ {a : Nat}, ge1 a = true → a = Nat.pred a + 1
  | 0, h => Bool.noConfusion h
  | _ + 1, _ => rfl

theorem le_one_cases : ∀ {a : Nat}, a ≤ 1 → a = 0 ∨ a = 1
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl
  | _ + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)

/-- **The parity of a simplex in dimension `m+1`**: `m+2` labels, each `≤ m+1`, cover `0..m+1` iff the xor over the
facets of "covers `0..m`" is true. -/
theorem parity (m : Nat) (l : List Nat) (hlen : l.length = m + 2) (hb : AllLt (m + 2) l) :
    cov (m + 1) l = xsumL (cov m) (facets l) := by
  unfold facets
  rw [xsumL_map]
  cases hcl : cov m l with
  | false =>
    rw [xsumL_false (picks l) (AllL_imp (fun p (h : ∀ t, cnt t l = cnt t p.2 + dl t p.1) => by
      cases hr : cov m p.2 with
      | false => rfl
      | true => rw [cov_mono h m hr] at hcl; exact Bool.noConfusion hcl) (picks l) (picks_cnt l))]
    show ba (cov m l) (ge1 (cnt (m + 1) l)) = false
    rw [hcl]; rfl
  | true =>
    let H : Nat → Bool := fun v => bo (ge2 (cnt v l)) (ltB m v)
    rw [xsumL_congr (g := fun p => cov m p.2) (h := fun p => H p.1) (picks l)
      (AllL_imp (fun p (h : ∀ t, cnt t l = cnt t p.2 + dl t p.1) => pick_cov h m hcl) (picks l) (picks_cnt l)),
      picks_fst H l, group H l hb]
    -- the counting
    let e : Nat → Nat := fun t => Nat.pred (cnt t l)
    have he : ∀ t, t < m + 1 → cnt t l = e t + 1 :=
      fun t ht => pred_succ_of_ge1 (cov_ge1 hcl (Nat.le_of_lt_succ ht))
    have hs : rs (fun t => cnt t l) (m + 2) = m + 2 := by rw [sum_cnt l hb, hlen]
    have h1 : (rs e (m + 1) + cnt (m + 1) l) + (m + 1) = 1 + (m + 1) := by
      have a : rs (fun t => cnt t l) (m + 2) = rs (fun t => cnt t l) (m + 1) + cnt (m + 1) l := rfl
      rw [a, rs_shift (m + 1) he] at hs
      rw [Nat.add_right_comm, hs, Nat.add_comm 1 (m + 1)]
    have h2 : rs e (m + 1) + cnt (m + 1) l = 1 := add_rcancel (m + 1) h1
    have low : ∀ t, t < m + 1 → ba (odd (cnt t l)) (H t) = false := fun t ht => by
      have le : e t ≤ 1 := by
        have a : e t ≤ rs e (m + 1) + cnt (m + 1) l := Nat.le_trans (term_le_rs e (m + 1) ht) (Nat.le_add_right _ _)
        rw [h2] at a; exact a
      show ba (odd (cnt t l)) (bo (ge2 (cnt t l)) (ltB m t)) = false
      rw [ltB_false (Nat.le_of_lt_succ ht), bo_false, he t ht]
      rcases le_one_cases le with z | z <;> rw [z] <;> rfl
    have top : cnt (m + 1) l ≤ 1 := by
      have a : cnt (m + 1) l ≤ rs e (m + 1) + cnt (m + 1) l := Nat.le_add_left _ _
      rw [h2] at a; exact a
    show ba (cov m l) (ge1 (cnt (m + 1) l)) = bx (xs (fun t => ba (odd (cnt t l)) (H t)) (m + 1))
      (ba (odd (cnt (m + 1) l)) (H (m + 1)))
    rw [xs_false (m + 1) low, hcl]
    show ge1 (cnt (m + 1) l) = bx false (ba (odd (cnt (m + 1) l)) (bo (ge2 (cnt (m + 1) l)) (ltB m (m + 1))))
    rw [ltB_true (Nat.lt_succ_self m), bo_true, ba_true]
    rcases le_one_cases top with z | z <;> rw [z] <;> rfl

-- ══ N2: the grid, by prisms ══════════════════════════════════════════════════════════════════════════════════════
theorem xsumL_ext {α : Type} {g h : α → Bool} (H : ∀ a, g a = h a) : ∀ l, xsumL g l = xsumL h l
  | [] => rfl
  | a :: l => by show bx (g a) (xsumL g l) = bx (h a) (xsumL h l); rw [H a, xsumL_ext H l]

theorem xsumL_append {α : Type} (g : α → Bool) : ∀ l1 l2 : List α, xsumL g (l1 ++ l2) = bx (xsumL g l1) (xsumL g l2)
  | [], l2 => by show xsumL g l2 = bx false (xsumL g l2); cases xsumL g l2 <;> rfl
  | a :: l1, l2 => by
    show bx (g a) (xsumL g (l1 ++ l2)) = bx (bx (g a) (xsumL g l1)) (xsumL g l2)
    rw [xsumL_append g l1 l2]; cases g a <;> cases xsumL g l1 <;> cases xsumL g l2 <;> rfl

theorem xsumL_bx {α : Type} (g h : α → Bool) : ∀ l, xsumL (fun a => bx (g a) (h a)) l = bx (xsumL g l) (xsumL h l)
  | [] => rfl
  | a :: l => by
    show bx (bx (g a) (h a)) (xsumL (fun a => bx (g a) (h a)) l) = bx (bx (g a) (xsumL g l)) (bx (h a) (xsumL h l))
    rw [xsumL_bx g h l]; exact bx_swap4 _ _ _ _

/-- Concatenate the lists of every entry. -/
def cmap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | a :: l => f a ++ cmap f l

/-- `F 0 ++ … ++ F (K−1)`. -/
def lay {β : Type} (F : Nat → List β) : Nat → List β
  | 0 => []
  | K + 1 => lay F K ++ F K

theorem xsumL_cmap {α β : Type} (g : β → Bool) (f : α → List β) :
    ∀ l, xsumL g (cmap f l) = xsumL (fun a => xsumL g (f a)) l
  | [] => rfl
  | a :: l => by
    show xsumL g (f a ++ cmap f l) = bx (xsumL g (f a)) (xsumL (fun a => xsumL g (f a)) l)
    rw [xsumL_append, xsumL_cmap g f l]

theorem xsumL_lay {β : Type} (g : β → Bool) (F : Nat → List β) : ∀ K, xsumL g (lay F K) = xs (fun k => xsumL g (F k)) K
  | 0 => rfl
  | K + 1 => by
    show xsumL g (lay F K ++ F K) = bx (xs (fun k => xsumL g (F k)) K) (xsumL g (F K))
    rw [xsumL_append, xsumL_lay g F K]

theorem facets_cons {α : Type} (g : List α → Bool) (x : α) (s : List α) :
    xsumL g (facets (x :: s)) = bx (g s) (xsumL (fun f => g (x :: f)) (facets s)) := by
  show bx (g s) (xsumL g (((picks s).map (fun p => (p.1, x :: p.2))).map Prod.snd)) =
    bx (g s) (xsumL (fun f => g (x :: f)) ((picks s).map Prod.snd))
  rw [xsumL_map g Prod.snd, xsumL_map (fun a : α × List α => g a.2) (fun p : α × List α => (p.1, x :: p.2)),
    xsumL_map (fun f => g (x :: f)) Prod.snd]

theorem facets_map {α β : Type} (f : α → β) : ∀ (s : List α) (h : List β → Bool),
    xsumL h (facets (s.map f)) = xsumL (fun σ => h (σ.map f)) (facets s)
  | [], _ => rfl
  | x :: s, h => by
    show xsumL h (facets (f x :: s.map f)) = xsumL (fun σ => h (σ.map f)) (facets (x :: s))
    rw [facets_cons, facets_cons, facets_map f s (fun σ => h (f x :: σ))]; rfl

theorem map_map' {α β γ : Type} (f : α → β) (g : β → γ) : ∀ l : List α, (l.map f).map g = l.map (fun a => g (f a))
  | [] => rfl
  | a :: l => by show g (f a) :: (l.map f).map g = g (f a) :: l.map (fun a => g (f a)); rw [map_map' f g l]

theorem length_map' {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => by show (l.map f).length + 1 = l.length + 1; rw [length_map' f l]

/-- The points of a simplex lifted to layer `k`. -/
def low (k : Nat) (τ : List (List Nat)) : List (List Nat) := τ.map (fun w => k :: w)

/-- **The prism over `τ` between layers `k` and `k+1`**: the simplices `(k,w0)…(k,wp),(k+1,wp)…(k+1,wm)`. -/
def prism (k : Nat) : List (List Nat) → List (List (List Nat))
  | [] => []
  | a :: τ => ((k :: a) :: ((k + 1) :: a) :: low (k + 1) τ) :: (prism k τ).map (fun S => (k :: a) :: S)

theorem bool6 (a b c P X Y : Bool) :
    bx (bx b (bx c X)) (bx P (bx (bx a c) Y)) = bx (bx a b) (bx P (bx X Y)) := by
  cases a <;> cases b <;> cases c <;> cases P <;> cases X <;> cases Y <;> rfl

/-- **The prism formula** (over xor-sums): the boundary of the prism is the bottom, the top, and the prisms over the
boundary of `τ`. -/
theorem prism_formula (k : Nat) : ∀ (τ : List (List Nat)) (g : List (List Nat) → Bool),
    xsumL (fun S => xsumL g (facets S)) (prism k τ) =
      bx (bx (g (low k τ)) (g (low (k + 1) τ))) (xsumL (fun σ => xsumL g (prism k σ)) (facets τ))
  | [], g => by show false = bx (bx (g []) (g [])) false; cases g [] <;> rfl
  | a :: τ, g => by
    show bx (xsumL g (facets ((k :: a) :: ((k + 1) :: a) :: low (k + 1) τ)))
        (xsumL (fun S => xsumL g (facets S)) ((prism k τ).map (fun S => (k :: a) :: S))) =
      bx (bx (g ((k :: a) :: low k τ)) (g (((k + 1) :: a) :: low (k + 1) τ)))
        (xsumL (fun σ => xsumL g (prism k σ)) (facets (a :: τ)))
    have e2 : ∀ S, xsumL g (facets ((k :: a) :: S)) = bx (g S) (xsumL (fun f => g ((k :: a) :: f)) (facets S)) :=
      fun S => facets_cons g (k :: a) S
    have e3 : ∀ σ, xsumL g (prism k (a :: σ)) =
        bx (g ((k :: a) :: ((k + 1) :: a) :: low (k + 1) σ)) (xsumL (fun S => g ((k :: a) :: S)) (prism k σ)) :=
      fun σ => by
        show bx (g ((k :: a) :: ((k + 1) :: a) :: low (k + 1) σ)) (xsumL g ((prism k σ).map (fun S => (k :: a) :: S))) = _
        rw [xsumL_map]
    rw [facets_cons g, facets_cons (fun f => g ((k :: a) :: f)), xsumL_map, xsumL_ext e2, xsumL_bx,
      prism_formula k τ (fun f => g ((k :: a) :: f)),
      facets_cons (fun σ => xsumL g (prism k σ)) a τ, xsumL_ext e3, xsumL_bx]
    unfold low
    rw [facets_map (fun w => (k + 1) :: w) τ (fun f => g ((k :: a) :: ((k + 1) :: a) :: f))]
    exact bool6 _ _ _ _ _ _

/-- **The grid** `0..N` in every axis, triangulated by prisms: `G_0` is one point, `G_{n+1}` the prisms over `G_n`. -/
def G (N : Nat) : Nat → List (List (List Nat))
  | 0 => [[[]]]
  | n + 1 => lay (fun k => cmap (prism k) (G N n)) N

/-- Its boundary, face by face: bottom, top, and the prisms over the boundary of `G_n`. -/
def Bd (N : Nat) : Nat → List (List (List Nat))
  | 0 => [[]]
  | n + 1 => ((G N n).map (low 0) ++ (G N n).map (low N)) ++ lay (fun k => cmap (prism k) (Bd N n)) N

/-- **The boundary of the grid** (over xor-sums): every inner facet is met twice. -/
theorem boundary (N : Nat) : ∀ n (g : List (List Nat) → Bool),
    xsumL (fun s => xsumL g (facets s)) (G N n) = xsumL g (Bd N n)
  | 0, g => by
    show bx (bx (g []) false) false = bx (g []) false
    rw [bx_false]
  | n + 1, g => by
    show xsumL (fun s => xsumL g (facets s)) (lay (fun k => cmap (prism k) (G N n)) N) =
      xsumL g (((G N n).map (low 0) ++ (G N n).map (low N)) ++ lay (fun k => cmap (prism k) (Bd N n)) N)
    have per : ∀ k, k < N → xsumL (fun s => xsumL g (facets s)) (cmap (prism k) (G N n)) =
        bx (bx (xsumL (fun τ => g (low k τ)) (G N n)) (xsumL (fun τ => g (low (k + 1) τ)) (G N n)))
          (xsumL (fun σ => xsumL g (prism k σ)) (Bd N n)) := fun k _ => by
      rw [xsumL_cmap, xsumL_ext (fun τ => prism_formula k τ g), xsumL_bx, xsumL_bx,
        boundary N n (fun σ => xsumL g (prism k σ))]
    rw [xsumL_lay, xs_congr N per, xs_bx,
      xs_tele (fun k => xsumL (fun τ => g (low k τ)) (G N n)) N,
      xsumL_append, xsumL_append, xsumL_map, xsumL_map, xsumL_lay]
    rw [xs_congr N (fun k (_ : k < N) => xsumL_cmap g (prism k) (Bd N n))]

-- ── what every simplex of the grid is ─────────────────────────────────────────────────────────────────────────────
/-- A point of the grid: `n` coordinates, each `≤ N`. -/
def InG (N : Nat) : Nat → List Nat → Prop
  | 0, [] => True
  | 0, _ :: _ => False
  | _ + 1, [] => False
  | n + 1, x :: w => x ≤ N ∧ InG N n w

/-- A base corner of a unit box: `n` coordinates, each `< N`. -/
def InC (N : Nat) : Nat → List Nat → Prop
  | 0, [] => True
  | 0, _ :: _ => False
  | _ + 1, [] => False
  | n + 1, x :: w => x < N ∧ InC N n w

/-- `w` is a corner of the unit box at `v`. -/
def InBoxN : List Nat → List Nat → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | v :: vs, x :: w => (x = v ∨ x = v + 1) ∧ InBoxN vs w

theorem AllL_append {α : Type} {P : α → Prop} : ∀ l1 l2 : List α, AllL P l1 → AllL P l2 → AllL P (l1 ++ l2)
  | [], _, _, h => h
  | _ :: l1, l2, ⟨p, h1⟩, h2 => ⟨p, AllL_append l1 l2 h1 h2⟩

theorem AllL_cmap {α β : Type} {P : α → Prop} {Q : β → Prop} (f : α → List β) (H : ∀ a, P a → AllL Q (f a)) :
    ∀ l, AllL P l → AllL Q (cmap f l)
  | [], _ => trivial
  | a :: l, ⟨p, h⟩ => AllL_append _ _ (H a p) (AllL_cmap f H l h)

theorem AllL_lay {β : Type} {Q : β → Prop} (F : Nat → List β) : ∀ K, (∀ k, k < K → AllL Q (F k)) → AllL Q (lay F K)
  | 0, _ => trivial
  | K + 1, H => AllL_append _ _ (AllL_lay F K (fun k hk => H k (Nat.lt_of_lt_of_le hk (Nat.le_succ K)))) (H K (Nat.lt_succ_self K))

theorem AllL_mapP {α β : Type} {Q : β → Prop} (f : α → β) {P : α → Prop} (H : ∀ a, P a → Q (f a)) :
    ∀ l, AllL P l → AllL Q (l.map f)
  | [], _ => trivial
  | a :: l, ⟨p, h⟩ => ⟨H a p, AllL_mapP f H l h⟩

/-- Points of the prism's simplices: `k :: w` or `(k+1) :: w` for points `w` of `τ`. -/
theorem prism_pts {P Q : List Nat → Prop} (k : Nat) (H : ∀ w, P w → Q (k :: w) ∧ Q ((k + 1) :: w)) :
    ∀ τ, AllL P τ → AllL (AllL Q) (prism k τ)
  | [], _ => trivial
  | a :: τ, ⟨p, h⟩ =>
    ⟨⟨(H a p).1, (H a p).2, AllL_mapP (fun w => (k + 1) :: w) (fun w hw => (H w hw).2) τ h⟩,
      AllL_mapP (fun S => (k :: a) :: S) (fun _ hS => ⟨(H a p).1, hS⟩) (prism k τ) (prism_pts k H τ h)⟩

theorem prism_len (k : Nat) : ∀ τ : List (List Nat), AllL (fun S => S.length = τ.length + 1) (prism k τ)
  | [] => trivial
  | a :: τ => ⟨by
      show ((low (k + 1) τ).length + 1) + 1 = (τ.length + 1) + 1
      unfold low; rw [length_map'],
    AllL_mapP (fun S => (k :: a) :: S) (fun S (h : S.length = τ.length + 1) => by
      show S.length + 1 = (τ.length + 1) + 1; rw [h]) (prism k τ) (prism_len k τ)⟩

theorem AllL_and {α : Type} {P Q : α → Prop} : ∀ l, AllL P l → AllL Q l → AllL (fun a => P a ∧ Q a) l
  | [], _, _ => trivial
  | _ :: l, ⟨p, h⟩, ⟨q, h'⟩ => ⟨⟨p, q⟩, AllL_and l h h'⟩

/-- A simplex of the `n`-grid: `n+1` grid points, all corners of one unit box. -/
def Cell (N n : Nat) (s : List (List Nat)) : Prop :=
  s.length = n + 1 ∧ AllL (InG N n) s ∧ ∃ v, InC N n v ∧ AllL (InBoxN v) s

theorem G_cell (N : Nat) : ∀ n, AllL (Cell N n) (G N n)
  | 0 => ⟨⟨rfl, ⟨trivial, trivial⟩, [], trivial, ⟨trivial, trivial⟩⟩, trivial⟩
  | n + 1 => AllL_lay _ N (fun k hk => AllL_cmap (prism k) (fun τ (c : Cell N n τ) => by
      obtain ⟨hl, hg, v, hv, hb⟩ := c
      have h1 := prism_len k τ
      have h2 := prism_pts (Q := InG N (n + 1)) k (fun w hw => ⟨⟨Nat.le_of_lt hk, hw⟩, ⟨hk, hw⟩⟩) τ hg
      have h3 := prism_pts (Q := InBoxN (k :: v)) k (fun w hw => ⟨⟨Or.inl rfl, hw⟩, ⟨Or.inr rfl, hw⟩⟩) τ hb
      have h12 := AllL_and _ (AllL_and _ h1 h2) h3
      exact AllL_imp (fun S ⟨⟨a, b⟩, c⟩ => ⟨by rw [a, hl], b, k :: v, ⟨hk, hv⟩, c⟩) _ h12) (G N n) (G_cell N n))

-- ── the boundary conditions ───────────────────────────────────────────────────────────────────────────────────────
/-- Sperner's conditions on the faces (head coordinate ↔ the top label): `x = 0 → label ≠ n`, `x = N → label ≥ n`,
then the same one dimension down, at every head value. -/
def Side (N : Nat) : Nat → (List Nat → Nat) → Prop
  | 0, _ => True
  | n + 1, L => (∀ w, InG N n w → L (0 :: w) ≠ n + 1) ∧ (∀ w, InG N n w → n + 1 ≤ L (N :: w)) ∧
      ∀ x, x ≤ N → Side N n (fun w => L (x :: w))

/-- The labels are `0..n` and the face conditions hold. -/
def Bnd (N n : Nat) (L : List Nat → Nat) : Prop := (∀ w, InG N n w → L w ≤ n) ∧ Side N n L

/-- The coordinate at position `d` (0 beyond the end). -/
def nthN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: w, d + 1 => nthN w d

theorem succ_add_ne_zero (c : Nat) : ∀ d, c + 1 + d ≠ 0
  | 0 => fun h => Nat.noConfusion h
  | _ + 1 => fun h => Nat.noConfusion h

theorem side_top (N n : Nat) (L : List Nat → Nat) (h0 : ∀ w, InG N n w → L (0 :: w) ≠ n + 1)
    (hN : ∀ w, InG N n w → n + 1 ≤ L (N :: w)) (x : Nat) (w : List Nat) (hw : InG N n w) :
    (nthN (x :: w) 0 = 0 → L (x :: w) ≠ n + 1) ∧ (nthN (x :: w) 0 = N → n + 1 ≤ L (x :: w)) :=
  ⟨fun hx0 => by have hx' : x = 0 := hx0; rw [hx']; exact h0 w hw,
    fun hxN => by have hx' : x = N := hxN; rw [hx']; exact hN w hw⟩

theorem side_at (N : Nat) : ∀ n (L : List Nat → Nat), Side N n L → ∀ c d w, c + 1 + d = n → InG N n w →
    (nthN w d = 0 → L w ≠ c + 1) ∧ (nthN w d = N → c + 1 ≤ L w)
  | 0, _, _, c, d, _, e, _ => absurd e (succ_add_ne_zero c d)
  | _ + 1, _, _, _, 0, [], _, hw => absurd hw (fun h => h)
  | _ + 1, _, _, _, _ + 1, [], _, hw => absurd hw (fun h => h)
  | n + 1, L, hS, c, 0, x :: w, e, hw => by
    have ec : c = n := Nat.succ.inj e
    rw [ec]; exact side_top N n L hS.1 hS.2.1 x w hw.2
  | n + 1, L, hS, c, d + 1, x :: w, e, hw =>
    side_at N n (fun w => L (x :: w)) (hS.2.2 x hw.1) c d w (Nat.succ.inj e) hw.2

/-- **The face conditions from their positional form** (the converse of `side_at`). -/
theorem side_of (N : Nat) : ∀ n (L : List Nat → Nat), (∀ c d w, c + 1 + d = n → InG N n w →
    (nthN w d = 0 → L w ≠ c + 1) ∧ (nthN w d = N → c + 1 ≤ L w)) → Side N n L
  | 0, _, _ => trivial
  | n + 1, L, H =>
    ⟨fun w hw => (H n 0 (0 :: w) rfl ⟨Nat.zero_le N, hw⟩).1 rfl,
      fun w hw => (H n 0 (N :: w) rfl ⟨Nat.le_refl N, hw⟩).2 rfl,
      fun x hx => side_of N n (fun w => L (x :: w)) (fun c d w e hw =>
        H c (d + 1) (x :: w) (congrArg Nat.succ e) ⟨hx, hw⟩)⟩

theorem beqN_ne {a b : Nat} (h : a ≠ b) : beqN a b = false := by
  cases e : beqN a b with
  | false => rfl
  | true => exact absurd (beqN_eq e) h

theorem cnt_zero {t : Nat} : ∀ l, AllL (fun v => v ≠ t) l → cnt t l = 0
  | [], _ => rfl
  | x :: l, ⟨hx, h⟩ => by
    show cond (beqN t x) (cnt t l + 1) (cnt t l) = 0
    rw [beqN_ne (fun e => hx e.symm), cnt_zero l h]; rfl

theorem cov_false {m t : Nat} {l : List Nat} (ht : t ≤ m) (h0 : cnt t l = 0) : cov m l = false := by
  cases hc : cov m l with
  | false => rfl
  | true => have g := cov_ge1 hc ht; rw [h0] at g; exact Bool.noConfusion g

/-- A simplex of the boundary lies on one face: all its points have coordinate `d` equal to `0`, or all to `N`. -/
def OnFace (N n : Nat) (σ : List (List Nat)) : Prop :=
  AllL (InG N n) σ ∧ (σ = [] ∨ ∃ c d, c + 1 + d = n ∧ (AllL (fun w => nthN w d = 0) σ ∨ AllL (fun w => nthN w d = N) σ))

/-- The prism part of the boundary lies on faces at positions `≥ 1`, with the label bound `c + 1 ≤ n`. -/
def OnSide (N n : Nat) (T : List (List Nat)) : Prop :=
  AllL (InG N (n + 1)) T ∧ (T = [] ∨ ∃ c d, c + 1 + d = n ∧
    (AllL (fun w => nthN w (d + 1) = 0) T ∨ AllL (fun w => nthN w (d + 1) = N) T))

theorem rest_side (N n : Nat) (hB : AllL (OnFace N n) (Bd N n)) :
    AllL (OnSide N n) (lay (fun k => cmap (prism k) (Bd N n)) N) :=
  AllL_lay _ N (fun k hk => AllL_cmap (prism k) (fun σ hσ => by
    obtain ⟨hg, hf⟩ := hσ
    rcases hf with e | ⟨c, d, e, hz | hn⟩
    · subst e; exact trivial
    · have p := prism_pts (P := fun w => InG N n w ∧ nthN w d = 0)
        (Q := fun w => InG N (n + 1) w ∧ nthN w (d + 1) = 0) k
        (fun w hw => ⟨⟨⟨Nat.le_of_lt hk, hw.1⟩, hw.2⟩, ⟨⟨hk, hw.1⟩, hw.2⟩⟩) σ (AllL_and σ hg hz)
      exact AllL_imp (fun T hT => ⟨AllL_imp (fun _ h => h.1) T hT, Or.inr ⟨c, d, e,
        Or.inl (AllL_imp (fun _ h => h.2) T hT)⟩⟩) _ p
    · have p := prism_pts (P := fun w => InG N n w ∧ nthN w d = N)
        (Q := fun w => InG N (n + 1) w ∧ nthN w (d + 1) = N) k
        (fun w hw => ⟨⟨⟨Nat.le_of_lt hk, hw.1⟩, hw.2⟩, ⟨⟨hk, hw.1⟩, hw.2⟩⟩) σ (AllL_and σ hg hn)
      exact AllL_imp (fun T hT => ⟨AllL_imp (fun _ h => h.1) T hT, Or.inr ⟨c, d, e,
        Or.inr (AllL_imp (fun _ h => h.2) T hT)⟩⟩) _ p) _ hB)

theorem Bd_face (N : Nat) : ∀ n, AllL (OnFace N n) (Bd N n)
  | 0 => ⟨⟨trivial, Or.inl rfl⟩, trivial⟩
  | n + 1 => by
    have gc := G_cell N n
    refine AllL_append _ _ (AllL_append _ _ ?_ ?_) (AllL_imp (fun T (h : OnSide N n T) => ?_) _ (rest_side N n (Bd_face N n)))
    · exact AllL_mapP (low 0) (fun τ (c : Cell N n τ) =>
        ⟨AllL_mapP _ (fun w hw => ⟨Nat.zero_le N, hw⟩) τ c.2.1,
          Or.inr ⟨n, 0, rfl, Or.inl (AllL_mapP (Q := fun w => nthN w 0 = 0) (fun w => 0 :: w) (fun _ _ => rfl) τ c.2.1)⟩⟩) _ gc
    · exact AllL_mapP (low N) (fun τ (c : Cell N n τ) =>
        ⟨AllL_mapP _ (fun w hw => ⟨Nat.le_refl N, hw⟩) τ c.2.1,
          Or.inr ⟨n, 0, rfl, Or.inr (AllL_mapP (Q := fun w => nthN w 0 = N) (fun w => N :: w) (fun _ _ => rfl) τ c.2.1)⟩⟩) _ gc
    · obtain ⟨hg, hf⟩ := h
      rcases hf with e | ⟨c, d, e, hz⟩
      · exact ⟨hg, Or.inl e⟩
      · exact ⟨hg, Or.inr ⟨c, d + 1, congrArg Nat.succ e, hz⟩⟩

-- ── Sperner in dimension n ────────────────────────────────────────────────────────────────────────────────────────
theorem AllLt_of {K : Nat} : ∀ l : List Nat, AllL (fun x => x < K) l → AllLt K l
  | [], _ => trivial
  | _ :: l, ⟨h, H⟩ => ⟨h, AllLt_of l H⟩

theorem le_of_le_succ_ne {a n : Nat} (h : a ≤ n + 1) (ne : a ≠ n + 1) : a ≤ n := by
  rcases Nat.eq_or_lt_of_le h with e | e
  · exact absurd e ne
  · exact Nat.le_of_lt_succ e

theorem cov_nil (m : Nat) : cov m [] = false := cov_false (t := 0) (Nat.zero_le m) rfl

/-- **Odd count of full simplices** (Sperner's lemma in dimension `n`, on the `N`-grid). -/
theorem odd_full (N : Nat) : ∀ n (L : List Nat → Nat), Bnd N n L →
    xsumL (fun s => cov n (s.map L)) (G N n) = true
  | 0, L, ⟨hl, _⟩ => by
    have e : L [] = 0 := Nat.le_antisymm (hl [] trivial) (Nat.zero_le _)
    show bx (ge1 (cnt 0 [L []])) false = true
    rw [e]; rfl
  | n + 1, L, ⟨hl, hS⟩ => by
    have step1 : xsumL (fun s => cov (n + 1) (s.map L)) (G N (n + 1)) =
        xsumL (fun s => xsumL (fun f => cov n (f.map L)) (facets s)) (G N (n + 1)) :=
      xsumL_congr _ (AllL_imp (fun s (c : Cell N (n + 1) s) => by
        obtain ⟨hlen, hg, _⟩ := c
        have h1 : (s.map L).length = n + 2 := by rw [length_map', hlen]
        have h2 : AllLt (n + 2) (s.map L) :=
          AllLt_of _ (AllL_mapP L (fun w hw => Nat.lt_succ_of_le (hl w hw)) s hg)
        show cov (n + 1) (s.map L) = xsumL (fun f => cov n (f.map L)) (facets s)
        rw [parity n (s.map L) h1 h2, facets_map L s (cov n)]) _ (G_cell N (n + 1)))
    rw [step1, boundary N (n + 1) (fun σ => cov n (σ.map L))]
    show xsumL (fun σ => cov n (σ.map L))
      (((G N n).map (low 0) ++ (G N n).map (low N)) ++ lay (fun k => cmap (prism k) (Bd N n)) N) = true
    rw [xsumL_append, xsumL_append, xsumL_map, xsumL_map]
    obtain ⟨h0, hN, hs⟩ := hS
    -- the bottom face: Sperner one dimension down
    have bot : xsumL (fun τ => cov n ((low 0 τ).map L)) (G N n) = true := by
      have e : ∀ τ, cov n ((low 0 τ).map L) = cov n (τ.map (fun w => L (0 :: w))) := fun τ => by
        unfold low; rw [map_map']
      rw [xsumL_ext e]
      exact odd_full N n (fun w => L (0 :: w))
        ⟨fun w hw => le_of_le_succ_ne (hl (0 :: w) ⟨Nat.zero_le N, hw⟩) (h0 w hw), hs 0 (Nat.zero_le N)⟩
    -- the top face: no label 0
    have top : xsumL (fun τ => cov n ((low N τ).map L)) (G N n) = false :=
      xsumL_false _ (AllL_imp (fun τ (c : Cell N n τ) => by
        unfold low; rw [map_map']
        exact cov_false (t := 0) (Nat.zero_le n) (cnt_zero _ (AllL_mapP (Q := fun v => v ≠ 0) (fun w => L (N :: w)) (fun w hw (z : L (N :: w) = 0) => by
          have g := hN w hw; rw [z] at g; exact Nat.not_succ_le_zero _ g) τ c.2.1))) _ (G_cell N n))
    -- the other faces: a missing label
    have rest : xsumL (fun σ => cov n (σ.map L)) (lay (fun k => cmap (prism k) (Bd N n)) N) = false :=
      xsumL_false _ (AllL_imp (fun T (h : OnSide N n T) => by
        obtain ⟨hg, hf⟩ := h
        rcases hf with e | ⟨c, d, e, hz | hn⟩
        · rw [e]; exact cov_nil n
        · have cle : c + 1 ≤ n := by have a := Nat.le_add_right (c + 1) d; rw [e] at a; exact a
          exact cov_false (t := c + 1) cle (cnt_zero _ (AllL_mapP (Q := fun v => v ≠ c + 1) L (fun w (hw : InG N (n + 1) w ∧ nthN w (d + 1) = 0) =>
            (side_at N (n + 1) L ⟨h0, hN, hs⟩ c (d + 1) w (congrArg Nat.succ e) hw.1).1 hw.2) T (AllL_and T hg hz)))
        · exact cov_false (t := 0) (Nat.zero_le n) (cnt_zero _ (AllL_mapP (Q := fun v => v ≠ 0) L (fun w (hw : InG N (n + 1) w ∧ nthN w (d + 1) = N) (z : L w = 0) => by
            have g := (side_at N (n + 1) L ⟨h0, hN, hs⟩ c (d + 1) w (congrArg Nat.succ e) hw.1).2 hw.2
            rw [z] at g; exact Nat.not_succ_le_zero _ g) T (AllL_and T hg hn)))) _ (rest_side N n (Bd_face N n)))
    rw [bot, top, rest]; rfl

/-- The first entry passing the test (`d` if none). -/
def firstT {α : Type} (g : α → Bool) (d : α) : List α → α
  | [] => d
  | a :: l => cond (g a) a (firstT g d l)

theorem firstT_spec {α : Type} {P : α → Prop} {g : α → Bool} (d : α) :
    ∀ l, AllL P l → xsumL g l = true → P (firstT g d l) ∧ g (firstT g d l) = true
  | [], _, h => Bool.noConfusion h
  | a :: l, ⟨p, H⟩, h => by
    show P (cond (g a) a (firstT g d l)) ∧ g (cond (g a) a (firstT g d l)) = true
    cases ga : g a with
    | true => exact ⟨p, ga⟩
    | false =>
      have h' : xsumL g l = true := by
        revert h; show bx (g a) (xsumL g l) = true → xsumL g l = true; rw [ga]; intro h
        cases e : xsumL g l with
        | true => rfl
        | false => rw [e] at h; exact Bool.noConfusion h
      exact firstT_spec d l H h'

/-- **The search**: the first fully labelled cell of the grid. -/
def findCell (N n : Nat) (L : List Nat → Nat) : List (List Nat) := firstT (fun s => cov n (s.map L)) [] (G N n)

/-- **Sperner's lemma in dimension `n`**, the cell COMPUTED: under the face conditions the search returns a cell of
the `N`-grid — `n+1` grid points, all corners of one unit box — carrying every label `0..n`. -/
theorem spernerN (N n : Nat) (L : List Nat → Nat) (h : Bnd N n L) :
    Cell N n (findCell N n L) ∧ cov n ((findCell N n L).map L) = true :=
  firstT_spec [] _ (G_cell N n) (odd_full N n L h)

end VR.Numbers.SpernerN

#print axioms VR.Numbers.SpernerN.group
#print axioms VR.Numbers.SpernerN.pick_cov
#print axioms VR.Numbers.SpernerN.parity
#print axioms VR.Numbers.SpernerN.prism_formula
#print axioms VR.Numbers.SpernerN.boundary
#print axioms VR.Numbers.SpernerN.G_cell
#print axioms VR.Numbers.SpernerN.side_at
#print axioms VR.Numbers.SpernerN.side_of
#print axioms VR.Numbers.SpernerN.Bd_face
#print axioms VR.Numbers.SpernerN.odd_full
#print axioms VR.Numbers.SpernerN.spernerN
