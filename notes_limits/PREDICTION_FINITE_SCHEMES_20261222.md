# Parts written by a maze with a finite plan — prediction, written before the proof (2026-12-22)

The curator (14:34): yes, take the mazes with a finite plan; search the literature afterwards.

THE PLAN. Finitely many rooms; arrows from room to room, each carrying a digit; a start; some rooms are gates. The part is all the
branches written by the endless ways that pass gates again and again (with every room a gate: simply all the endless ways).

WHAT I TOLD HIM (14:33), before any work: for such parts the continuum hypothesis is settled fully and with no debt, and the plan shows
which of the two cases it is.

CORRECTED ON PAPER, before the proof and before the search. "With no debt" is too strong. Two rooms are enough: write zeros, at some
moment perhaps a one, then zeros. The list of these branches is plain (all zeros; a one at place 0, 1, 2, ...), and it misses
nobody. But to say WHERE in the list a given branch stands is to say whether the lamp is ever lit.

- F1. A finite test on the plan; "yes" gives room for the whole continuum by an act. Zero axioms [0.95].
- F2. "No" gives a list written out from the plan that misses nobody (for no member can it be shown that it is absent), and room is
  impossible. Zero axioms [0.9].
- F3. With LPO ("is a lamp lit in the endless row?") the place in the list is given: listed in the strict sense [0.9].
- F4. And back: the strict dichotomy for the plan with two rooms gives LPO. So the strict price of finite plans is exactly LPO, far
  below the maze question [0.85].
- F5. Hence where LPO is refuted (Brouwer's continuity), the two-room part is neither strictly listed nor roomy: an "infinity in
  between" by the strict word "listed", none by the word "misses nobody" [0.85].
- F6. The judge: "nothing in between, list = misses nobody" EARNED; "listed in the strict sense" OPEN on the lamp row; the promise of
  14:33 "no debt in the strict sense" OPEN, not EARNED.
- F7. Literature (searched after the proof): countable-or-continuum for omega-regular languages with a decision procedure is known
  [0.95]; a price of LPO for the strict listing of them stated somewhere [0.4].

## Measured (2026-12-22, 14:47)

- F1 as predicted: `big_roomy`, and exactly: `big_iff_roomy`. F2 as predicted: `misses_nobody`, `small_not_roomy`. Empty axiom list.
- F3, F4 as predicted: `small_listed`, `two_listed_gives_lpo`, `plan_price : PlanCH <-> LPO`. F5 as predicted: `two_in_between`.
- `lake build VR VRClassical` exit 0; the guard: 7212 constants, all on the empty list. Agda twin `VR/Continuum/FinitePlan.agda`: guard
  green, red with a planted mistake.
- F6 as predicted: ZTL `dilemmas/finite_plan.py`, 0 misses. The promise of 14:33 is OPEN, on the lamp row.
- F7, first half: known. Kuske and Lohrey 2006; Kaiser, Rubin, Barany (arXiv 0802.2866): a definable set is countable or of the size of
  the continuum; an omega-regular set is countable iff it is a finite union of U_j (w_j)^omega (their Corollary 2.6). That it is
  decidable which case holds follows from their effective elimination; as a separate sentence it was not found in the text read.
- F7, second half: the core is known, the whole was not found. nLab (extended natural number, read): every extended
  natural is finite or infinite iff LPO; our two-room part is the extended naturals written in digits. The price LPO for all finite plans: not found. Area searched: five web searches, the two
  papers named here and Diener's survey (arXiv 1804.05495, read in part).
