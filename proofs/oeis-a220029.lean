import OMAStatements.S_oeis_a220029

/-!
Proof of Hardin's formula and of Barker's g.f. and recurrence for A220029 (arrays of minima over
each cell and its horizontal and diagonal neighbours, for the n X 5 0..1 arrays with
lexicographically nondecreasing rows and lexicographically nonincreasing columns).

Rows. A row `r` has the binary code `rc r < 32` (column 0 is the highest bit; inverse `rowOf`);
the lexicographic order of rows is the order of the codes (`rowle_iff`).

The filter. Row `i` of the array of minima depends on the rows `i - 1, i, i + 1` of `A` only: it
is `G (prv A i) (A i) (pad A (i + 1))` (`M_eq`), a missing row being replaced by the row of ones,
which changes no minimum. Entry `j` of `G p c q` is the minimum of `c (j - 1), c j, c (j + 1)`,
of `q (j + 1)` (down-right) and of `p (j - 1)` (up-left). On codes `G` is a bitwise "and" of
shifted codes (`gm`, `rc_G`).

Sorted arrays. Rows are nondecreasing iff consecutive rows are. For each of the four pairs of
adjacent columns a state (`cs2`) says whether the two columns are equal so far (0), the right one
is already smaller (1), or the order is violated (2); `cs A` packs the four states in base 3 and
`fstep` updates it when a row is added at the bottom (`cs_snoc`). The columns are nonincreasing
iff every digit is at most 1 (`fok`, `colsAnti_iff`).

The automaton. For an array `A` with `m + 1` rows, `P A` is its array of minima without the last
row, and its tail `tl A` codes (row above the last row, last row, column state). Adding a row `x`
appends the letter `G (row above, last row, x)` to `P A` (`P_snoc`); the last row of the array of
minima is `G (row above, last row, ones)` (`M_last`). The sets of tails of the sorted arrays with
a given `P A` are the lists `tails s` of a deterministic automaton with 45 live states (`tau`,
`run`): `sound` and `complete`, by induction on the number of rows, each step a finite check on
codes (`chk_init_a`, `chk_init_b`, `chk_fwd`, `chk_bwd`). So an array `B` with `m + 1` rows is an
array of minima iff its last row is `G (p, b, ones)` for a tail `(p, b, f)` of the state reached
by its first `m` rows (`mem_image_iff`), and `a (m + 1) = Sum_s N m s * w s` (`a_succ`), `N m s`
being the number of words of length `m` that lead to the live state `s`.

Counting. `N (m + 1) = Mop (N m)` with the transfer counts `ct` (`N_succ`). Tables `nv m`
(`m ≤ 5`) and `K j` (`j < 5`) satisfy `nv 0 = N 0`, `Mop (nv m) = nv (m + 1)`, `K 0 = nv 3`,
`Mop (K j) = K j + K (j + 1)`, `K 5 = 0`; with Pascal's rule
`N (k + 3) = Sum_j C(k, j) K j`, which gives `a (k + 4)` as a combination of binomial
coefficients of `k` and hence `24 a(n) = n^4 + 10 n^3 + 11 n^2 + 122 n - 96` for `n ≥ 2`
(`closedQ`); the values `a 1, ..., a 6 = 5, 12, 30, 61, 111, 187` come from the tables
(`a_small`). The recurrence for `n > 6` follows by substitution, the generating function by
comparing coefficients.
-/

namespace OMA.Helpers

open OMA.S_oeis_a220029 Finset

/-- A row of an n X 5 array. -/
abbrev Row := Fin 5 → Fin 2

/-- The row of ones (used for a missing row). -/
def topR : Row := fun _ => 1

/-- The binary code of a row, column 0 being the highest bit. -/
def rc (r : Row) : ℕ :=
  16 * (r 0).val + 8 * (r 1).val + 4 * (r 2).val + 2 * (r 3).val + (r 4).val

/-- The row with code `c < 32`. -/
def rowOf (c : ℕ) : Row :=
  ![⟨c / 16 % 2, Nat.mod_lt _ (by norm_num)⟩, ⟨c / 8 % 2, Nat.mod_lt _ (by norm_num)⟩,
    ⟨c / 4 % 2, Nat.mod_lt _ (by norm_num)⟩, ⟨c / 2 % 2, Nat.mod_lt _ (by norm_num)⟩,
    ⟨c % 2, Nat.mod_lt _ (by norm_num)⟩]

theorem rc_lt (r : Row) : rc r < 32 := by
  unfold rc
  have h0 := (r 0).isLt
  have h1 := (r 1).isLt
  have h2 := (r 2).isLt
  have h3 := (r 3).isLt
  have h4 := (r 4).isLt
  omega

theorem bt_rc (r : Row) :
    rc r / 16 % 2 = (r 0).val ∧ rc r / 8 % 2 = (r 1).val ∧ rc r / 4 % 2 = (r 2).val ∧
      rc r / 2 % 2 = (r 3).val ∧ rc r % 2 = (r 4).val := by
  unfold rc
  have h0 := (r 0).isLt
  have h1 := (r 1).isLt
  have h2 := (r 2).isLt
  have h3 := (r 3).isLt
  have h4 := (r 4).isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem rowOf_rc (r : Row) : rowOf (rc r) = r := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := bt_rc r
  funext j
  fin_cases j
  · exact Fin.ext e0
  · exact Fin.ext e1
  · exact Fin.ext e2
  · exact Fin.ext e3
  · exact Fin.ext e4

theorem rc_rowOf : ∀ c < 32, rc (rowOf c) = c := by
  decide +kernel

theorem rc_inj {r s : Row} (h : rc r = rc s) : r = s := by
  rw [← rowOf_rc r, ← rowOf_rc s, h]

theorem rc_topR : rc topR = 31 := by
  decide +kernel

/-! ### The lexicographic order -/

theorem lexlt_iff {k : ℕ} (x y : Fin k → Fin 2) :
    toLex x < toLex y ↔ ∃ i, (∀ j, j < i → x j = y j) ∧ x i < y i := Iff.rfl

theorem lexle_iff' {k : ℕ} (x y : Fin k → Fin 2) :
    toLex x ≤ toLex y ↔ toLex x < toLex y ∨ x = y := by
  rw [le_iff_lt_or_eq, toLex_inj]
  exact Iff.rfl

theorem lexlt_irrefl {k : ℕ} (x : Fin k → Fin 2) : ¬ (toLex x < toLex x) := lt_irrefl _

theorem lex_chk : ∀ a < 32, ∀ b < 32,
    (((∃ i : Fin 5, (∀ j : Fin 5, j < i → rowOf a j = rowOf b j) ∧ rowOf a i < rowOf b i) ∨
      rowOf a = rowOf b) ↔ a ≤ b) := by
  decide +kernel

theorem rowle_iff (r s : Row) : toLex r ≤ toLex s ↔ rc r ≤ rc s := by
  have h := lex_chk (rc r) (rc_lt r) (rc s) (rc_lt s)
  rw [rowOf_rc, rowOf_rc] at h
  rw [lexle_iff', lexlt_iff]
  exact h

theorem lex_snoc_lt {k : ℕ} (u v : Fin k → Fin 2) (a b : Fin 2) :
    toLex (Fin.snoc u a : Fin (k + 1) → Fin 2) < toLex (Fin.snoc v b : Fin (k + 1) → Fin 2) ↔
      toLex u < toLex v ∨ (u = v ∧ a < b) := by
  rw [lexlt_iff, lexlt_iff]
  constructor
  · rintro ⟨i, hi, hlt⟩
    cases i using Fin.lastCases with
    | last =>
      refine Or.inr ⟨funext fun j => ?_, by simpa using hlt⟩
      simpa using hi j.castSucc (Fin.castSucc_lt_last j)
    | cast i =>
      refine Or.inl ⟨i, fun j hj => ?_, by simpa using hlt⟩
      simpa using hi j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
  · rintro (⟨i, hi, hlt⟩ | ⟨rfl, h⟩)
    · refine ⟨i.castSucc, fun j hj => ?_, by simpa using hlt⟩
      cases j using Fin.lastCases with
      | last => exact absurd hj (not_lt.mpr (Fin.le_last _))
      | cast j => simpa using hi j (Fin.castSucc_lt_castSucc_iff.mp hj)
    · refine ⟨Fin.last k, fun j hj => ?_, by simpa using h⟩
      cases j using Fin.lastCases with
      | last => exact absurd hj (lt_irrefl _)
      | cast j => simp

/-! ### The column states -/

/-- The state of the comparison of the columns `j` and `j'`: 0 if they are equal, 1 if column
`j'` is lexicographically smaller than column `j`, 2 otherwise. -/
noncomputable def cs2 {n : ℕ} (A : Fin n → Row) (j j' : Fin 5) : ℕ := by
  classical
  exact if (fun i => A i j) = (fun i => A i j') then 0
    else if toLex (fun i => A i j') < toLex (fun i => A i j) then 1 else 2

/-- The state of a pair of columns after adding a row with the entries `xj`, `xj'`. -/
def fstep1 (f xj xj' : ℕ) : ℕ :=
  if f = 0 then (if xj = xj' then 0 else if xj' < xj then 1 else 2) else f

theorem col_snoc {m : ℕ} (A : Fin m → Row) (x : Row) (j : Fin 5) :
    (fun i => (Fin.snoc A x : Fin (m + 1) → Row) i j) = Fin.snoc (fun i => A i j) (x j) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp
  | cast i => simp

theorem cs2_snoc {m : ℕ} (A : Fin m → Row) (x : Row) (j j' : Fin 5) :
    cs2 (Fin.snoc A x : Fin (m + 1) → Row) j j' =
      fstep1 (cs2 A j j') (x j).val (x j').val := by
  classical
  unfold cs2
  rw [col_snoc A x j, col_snoc A x j']
  unfold fstep1
  generalize (fun i => A i j) = u
  generalize (fun i => A i j') = v
  by_cases huv : u = v
  · subst huv
    simp only [Fin.snoc_inj, true_and, lex_snoc_lt, lexlt_irrefl, false_or, if_true]
    by_cases h1 : x j = x j'
    · rw [if_pos h1, if_pos (congrArg Fin.val h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (Fin.ext h))]
      by_cases h2 : x j' < x j
      · rw [if_pos h2, if_pos (show (x j').val < (x j).val from h2)]
      · rw [if_neg h2, if_neg (show ¬ (x j').val < (x j).val from h2)]
  · have hvu : ¬ v = u := fun h => huv h.symm
    simp only [Fin.snoc_inj, huv, hvu, false_and, if_false, lex_snoc_lt, or_false]
    split_ifs <;> simp_all

theorem cs2_le {n : ℕ} (A : Fin n → Row) (j j' : Fin 5) : cs2 A j j' ≤ 2 := by
  classical
  unfold cs2
  split_ifs <;> norm_num

theorem pair_iff {n : ℕ} (A : Fin n → Row) (j j' : Fin 5) :
    toLex (fun i => A i j') ≤ toLex (fun i => A i j) ↔ cs2 A j j' ≤ 1 := by
  classical
  rw [lexle_iff']
  unfold cs2
  split_ifs with ha hb
  · exact ⟨fun _ => by norm_num, fun _ => Or.inr ha.symm⟩
  · exact ⟨fun _ => by norm_num, fun _ => Or.inl hb⟩
  · constructor
    · rintro (h | h)
      · exact absurd h hb
      · exact absurd h.symm ha
    · intro h
      omega

/-- The four pair states, packed in base 3. -/
noncomputable def cs {n : ℕ} (A : Fin n → Row) : ℕ :=
  cs2 A 0 1 + 3 * cs2 A 1 2 + 9 * cs2 A 2 3 + 27 * cs2 A 3 4

/-- The packed column state after adding a row with code `x`. -/
def fstep (f x : ℕ) : ℕ :=
  fstep1 (f % 3) (x / 16 % 2) (x / 8 % 2) + 3 * fstep1 (f / 3 % 3) (x / 8 % 2) (x / 4 % 2) +
    9 * fstep1 (f / 9 % 3) (x / 4 % 2) (x / 2 % 2) + 27 * fstep1 (f / 27) (x / 2 % 2) (x % 2)

/-- Every pair state is 0 or 1: the columns are nonincreasing. -/
def fok (f : ℕ) : Prop := f % 3 ≤ 1 ∧ f / 3 % 3 ≤ 1 ∧ f / 9 % 3 ≤ 1 ∧ f / 27 ≤ 1

instance (f : ℕ) : Decidable (fok f) := by
  unfold fok
  infer_instance

theorem cs_digits {n : ℕ} (A : Fin n → Row) :
    cs A % 3 = cs2 A 0 1 ∧ cs A / 3 % 3 = cs2 A 1 2 ∧ cs A / 9 % 3 = cs2 A 2 3 ∧
      cs A / 27 = cs2 A 3 4 := by
  have b0 := cs2_le A 0 1
  have b1 := cs2_le A 1 2
  have b2 := cs2_le A 2 3
  have b3 := cs2_le A 3 4
  unfold cs
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem cs_lt {n : ℕ} (A : Fin n → Row) : cs A < 81 := by
  have b0 := cs2_le A 0 1
  have b1 := cs2_le A 1 2
  have b2 := cs2_le A 2 3
  have b3 := cs2_le A 3 4
  unfold cs
  omega

theorem cs_snoc {m : ℕ} (A : Fin m → Row) (x : Row) :
    cs (Fin.snoc A x : Fin (m + 1) → Row) = fstep (cs A) (rc x) := by
  obtain ⟨d0, d1, d2, d3⟩ := cs_digits A
  obtain ⟨e0, e1, e2, e3, e4⟩ := bt_rc x
  unfold fstep
  rw [d0, d1, d2, d3, e0, e1, e2, e3, e4]
  show cs2 (Fin.snoc A x : Fin (m + 1) → Row) 0 1 +
      3 * cs2 (Fin.snoc A x : Fin (m + 1) → Row) 1 2 +
      9 * cs2 (Fin.snoc A x : Fin (m + 1) → Row) 2 3 +
      27 * cs2 (Fin.snoc A x : Fin (m + 1) → Row) 3 4 = _
  rw [cs2_snoc, cs2_snoc, cs2_snoc, cs2_snoc]

theorem colsAnti_iff {n : ℕ} (A : Fin n → Row) :
    Antitone (fun j => toLex (fun i => A i j)) ↔ fok (cs A) := by
  obtain ⟨d0, d1, d2, d3⟩ := cs_digits A
  unfold fok
  rw [d0, d1, d2, d3, Fin.antitone_iff_succ_le]
  constructor
  · intro h
    exact ⟨(pair_iff A 0 1).mp (h 0), (pair_iff A 1 2).mp (h 1), (pair_iff A 2 3).mp (h 2),
      (pair_iff A 3 4).mp (h 3)⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i
    · exact (pair_iff A 0 1).mpr h0
    · exact (pair_iff A 1 2).mpr h1
    · exact (pair_iff A 2 3).mpr h2
    · exact (pair_iff A 3 4).mpr h3

theorem fok_back : ∀ f < 81, ∀ x < 32, fok (fstep f x) → fok f := by
  decide +kernel

theorem rowsMono_snoc {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    Monotone (fun i => toLex ((Fin.snoc A x : Fin (m + 2) → Row) i)) ↔
      Monotone (fun i => toLex (A i)) ∧ toLex (A (Fin.last m)) ≤ toLex x := by
  rw [Fin.monotone_iff_le_succ, Fin.monotone_iff_le_succ, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.succ_castSucc]

theorem sorted_snoc {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    Sorted (Fin.snoc A x : Fin (m + 2) → Row) ↔
      Sorted A ∧ rc (A (Fin.last m)) ≤ rc x ∧ fok (fstep (cs A) (rc x)) := by
  unfold Sorted
  rw [rowsMono_snoc, colsAnti_iff, colsAnti_iff, cs_snoc, rowle_iff]
  have : fok (fstep (cs A) (rc x)) → fok (cs A) := fok_back (cs A) (cs_lt A) (rc x) (rc_lt x)
  tauto

theorem cs_zero (A : Fin 0 → Row) : cs A = 0 := by
  have h : ∀ j j' : Fin 5, cs2 A j j' = 0 := by
    intro j j'
    unfold cs2
    rw [if_pos (funext fun i => Fin.elim0 i)]
  have e : cs A = cs2 A 0 1 + 3 * cs2 A 1 2 + 9 * cs2 A 2 3 + 27 * cs2 A 3 4 := rfl
  have h0 := h 0 1
  have h1 := h 1 2
  have h2 := h 2 3
  have h3 := h 3 4
  omega

theorem cs_one (A : Fin 1 → Row) : cs A = fstep 0 (rc (A 0)) := by
  have h := cs_snoc (Fin.init A) (A (Fin.last 0))
  rw [Fin.snoc_init_self, cs_zero] at h
  exact h

theorem sorted_one (A : Fin 1 → Row) : Sorted A ↔ fok (cs A) := by
  unfold Sorted
  rw [colsAnti_iff]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i j _ => ?_, h⟩
    rw [Subsingleton.elim i j]

/-! ### The filter -/

/-- Row `k` of `A`, or the row of ones if there is no such row. -/
def pad {n : ℕ} (A : Fin n → Row) (k : ℕ) : Row := if h : k < n then A ⟨k, h⟩ else topR

/-- The row above row `i`, or the row of ones if `i` is the first row. -/
def prv {n : ℕ} (A : Fin n → Row) (i : Fin n) : Row :=
  if i.val = 0 then topR else pad A (i.val - 1)

/-- The array of minima. -/
noncomputable def M {n : ℕ} (A : Fin n → Row) : Fin n → Row := fun i j => minNbr A (i, j)

/-- The entry to the left of column `j` in the row `r` (1 if there is none). -/
def evl (r : Row) (j : Fin 5) : Fin 2 :=
  if h : 0 < j.val then r ⟨j.val - 1, by omega⟩ else 1

/-- The entry to the right of column `j` in the row `r` (1 if there is none). -/
def evr (r : Row) (j : Fin 5) : Fin 2 :=
  if h : j.val + 1 < 5 then r ⟨j.val + 1, h⟩ else 1

/-- The minimum filter on one row, from the row above `p`, the row `c` and the row below `q`:
entry `j` is the minimum of `c (j - 1)`, `c j`, `c (j + 1)`, of `q (j + 1)` (down-right) and of
`p (j - 1)` (up-left). -/
def G (p c q : Row) : Row :=
  fun j => evl c j ⊓ c j ⊓ evr c j ⊓ evr q j ⊓ evl p j

/-- The function `G` on codes. -/
def gm (p c q : ℕ) : ℕ :=
  Nat.land (Nat.land (Nat.land (Nat.land (c / 2 + 16) c) (2 * c % 32 + 1)) (2 * q % 32 + 1))
    (p / 2 + 16)

theorem chk_inf : ∀ a < 32, ∀ b < 32,
    rc (fun j => rowOf a j ⊓ rowOf b j) = Nat.land a b := by
  decide +kernel

theorem chk_l : ∀ a < 32, rc (fun j => evl (rowOf a) j) = a / 2 + 16 := by
  decide +kernel

theorem chk_r : ∀ a < 32, rc (fun j => evr (rowOf a) j) = 2 * a % 32 + 1 := by
  decide +kernel

theorem rc_inf (r s : Row) : rc (fun j => r j ⊓ s j) = Nat.land (rc r) (rc s) := by
  have h := chk_inf (rc r) (rc_lt r) (rc s) (rc_lt s)
  rw [rowOf_rc, rowOf_rc] at h
  exact h

theorem rc_l (r : Row) : rc (fun j => evl r j) = rc r / 2 + 16 := by
  have h := chk_l (rc r) (rc_lt r)
  rw [rowOf_rc] at h
  exact h

theorem rc_r (r : Row) : rc (fun j => evr r j) = 2 * rc r % 32 + 1 := by
  have h := chk_r (rc r) (rc_lt r)
  rw [rowOf_rc] at h
  exact h

theorem rc_G (p c q : Row) : rc (G p c q) = gm (rc p) (rc c) (rc q) := by
  have h1 := rc_inf (fun j => evl c j ⊓ c j ⊓ evr c j ⊓ evr q j) (fun j => evl p j)
  have h2 := rc_inf (fun j => evl c j ⊓ c j ⊓ evr c j) (fun j => evr q j)
  have h3 := rc_inf (fun j => evl c j ⊓ c j) (fun j => evr c j)
  have h4 := rc_inf (fun j => evl c j) c
  rw [rc_l] at h4
  rw [h4, rc_r] at h3
  rw [h3, rc_r] at h2
  rw [h2, rc_l] at h1
  exact h1

theorem ev_top : ∀ j : Fin 5, evr topR j = 1 ∧ evl topR j = 1 := by
  decide +kernel

theorem isNbr_iff {n : ℕ} (p q : Fin n × Fin 5) : IsNbr p q ↔
    (((q.1 : ℤ) - p.1 = 0 ∧ (q.2 : ℤ) - p.2 = 0) ∨ ((q.1 : ℤ) - p.1 = 0 ∧ (q.2 : ℤ) - p.2 = 1) ∨
     ((q.1 : ℤ) - p.1 = 0 ∧ (q.2 : ℤ) - p.2 = -1) ∨ ((q.1 : ℤ) - p.1 = 1 ∧ (q.2 : ℤ) - p.2 = 1) ∨
     ((q.1 : ℤ) - p.1 = -1 ∧ (q.2 : ℤ) - p.2 = -1)) := by
  unfold IsNbr
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]

theorem inf_le_cell {n : ℕ} (A : Fin n → Row) (p q : Fin n × Fin 5) (h : IsNbr p q) :
    minNbr A p ≤ A q.1 q.2 := by
  classical
  unfold minNbr
  exact Finset.inf_le (f := fun q => A q.1 q.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem le_minNbr {n : ℕ} (A : Fin n → Row) (p : Fin n × Fin 5) (v : Fin 2)
    (h : ∀ q, IsNbr p q → v ≤ A q.1 q.2) : v ≤ minNbr A p := by
  classical
  unfold minNbr
  exact Finset.le_inf fun q hq => h q (Finset.mem_filter.mp hq).2

theorem cell_le {n : ℕ} (A : Fin n → Row) (i i' : Fin n) (j j' : Fin 5)
    (h : (i'.val = i.val ∧ (j'.val = j.val ∨ j'.val = j.val + 1 ∨ j'.val + 1 = j.val)) ∨
      (i'.val = i.val + 1 ∧ j'.val = j.val + 1) ∨ (i'.val + 1 = i.val ∧ j'.val + 1 = j.val)) :
    minNbr A (i, j) ≤ A i' j' := by
  have key : (((i' : ℤ) - i = 0 ∧ (j' : ℤ) - j = 0) ∨ ((i' : ℤ) - i = 0 ∧ (j' : ℤ) - j = 1) ∨
     ((i' : ℤ) - i = 0 ∧ (j' : ℤ) - j = -1) ∨ ((i' : ℤ) - i = 1 ∧ (j' : ℤ) - j = 1) ∨
     ((i' : ℤ) - i = -1 ∧ (j' : ℤ) - j = -1)) := by
    omega
  exact inf_le_cell A (i, j) (i', j') ((isNbr_iff _ _).mpr key)

theorem prv_eq {n : ℕ} (A : Fin n → Row) (i q : Fin n) (h : (q : ℤ) - i = -1) : prv A i = A q := by
  unfold prv pad
  rw [if_neg (by omega), dif_pos (by omega)]
  congr 1
  exact Fin.ext (by show i.val - 1 = q.val; omega)

theorem pad_eq {n : ℕ} (A : Fin n → Row) (i q : Fin n) (h : (q : ℤ) - i = 1) :
    pad A (i.val + 1) = A q := by
  unfold pad
  rw [dif_pos (by omega)]
  congr 1
  exact Fin.ext (by show i.val + 1 = q.val; omega)

theorem evl_eq (r : Row) (j q : Fin 5) (h : (q : ℤ) - j = -1) : evl r j = r q := by
  unfold evl
  rw [dif_pos (by omega)]
  congr 1
  exact Fin.ext (by show j.val - 1 = q.val; omega)

theorem evr_eq (r : Row) (j q : Fin 5) (h : (q : ℤ) - j = 1) : evr r j = r q := by
  unfold evr
  rw [dif_pos (by omega)]
  congr 1
  exact Fin.ext (by show j.val + 1 = q.val; omega)

theorem five_le : ∀ a b c d e : Fin 2,
    a ⊓ b ⊓ c ⊓ d ⊓ e ≤ a ∧ a ⊓ b ⊓ c ⊓ d ⊓ e ≤ b ∧ a ⊓ b ⊓ c ⊓ d ⊓ e ≤ c ∧
      a ⊓ b ⊓ c ⊓ d ⊓ e ≤ d ∧ a ⊓ b ⊓ c ⊓ d ⊓ e ≤ e := by
  decide +kernel

theorem minNbr_eq {n : ℕ} (A : Fin n → Row) (i : Fin n) (j : Fin 5) :
    minNbr A (i, j) =
      evl (A i) j ⊓ A i j ⊓ evr (A i) j ⊓ evr (pad A (i.val + 1)) j ⊓ evl (prv A i) j := by
  have hi := i.isLt
  have hj := j.isLt
  apply le_antisymm
  · refine le_inf (le_inf (le_inf (le_inf ?_ ?_) ?_) ?_) ?_
    · unfold evl
      split_ifs with h
      · exact cell_le A i i j ⟨j.val - 1, by omega⟩
          (Or.inl ⟨rfl, Or.inr (Or.inr (by show j.val - 1 + 1 = j.val; omega))⟩)
      · exact Fin.le_last _
    · exact cell_le A i i j j (Or.inl ⟨rfl, Or.inl rfl⟩)
    · unfold evr
      split_ifs with h
      · exact cell_le A i i j ⟨j.val + 1, h⟩ (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
      · exact Fin.le_last _
    · unfold pad
      split_ifs with h'
      · unfold evr
        split_ifs with h
        · exact cell_le A i ⟨i.val + 1, h'⟩ j ⟨j.val + 1, h⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Fin.le_last _
      · rw [(ev_top j).1]
        exact Fin.le_last _
    · unfold prv
      split_ifs with h0
      · rw [(ev_top j).2]
        exact Fin.le_last _
      · have h' : i.val - 1 < n := by omega
        unfold pad
        rw [dif_pos h']
        unfold evl
        split_ifs with h
        · exact cell_le A i ⟨i.val - 1, h'⟩ j ⟨j.val - 1, by omega⟩
            (Or.inr (Or.inr ⟨by show i.val - 1 + 1 = i.val; omega,
              by show j.val - 1 + 1 = j.val; omega⟩))
        · exact Fin.le_last _
  · apply le_minNbr
    rintro ⟨q1, q2⟩ hq0
    have hq : (((q1 : ℤ) - i = 0 ∧ (q2 : ℤ) - j = 0) ∨ ((q1 : ℤ) - i = 0 ∧ (q2 : ℤ) - j = 1) ∨
        ((q1 : ℤ) - i = 0 ∧ (q2 : ℤ) - j = -1) ∨ ((q1 : ℤ) - i = 1 ∧ (q2 : ℤ) - j = 1) ∨
        ((q1 : ℤ) - i = -1 ∧ (q2 : ℤ) - j = -1)) := (isNbr_iff _ _).mp hq0
    show _ ≤ A q1 q2
    have h1 := q1.isLt
    have h2 := q2.isLt
    obtain ⟨f1, f2, f3, f4, f5⟩ := five_le (evl (A i) j) (A i j) (evr (A i) j)
      (evr (pad A (i.val + 1)) j) (evl (prv A i) j)
    rcases hq with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have e1 : q1 = i := Fin.ext (by omega)
      have e2 : q2 = j := Fin.ext (by omega)
      rw [e1, e2]
      exact f2
    · have e1 : q1 = i := Fin.ext (by omega)
      rw [e1, ← evr_eq (A i) j q2 hb]
      exact f3
    · have e1 : q1 = i := Fin.ext (by omega)
      rw [e1, ← evl_eq (A i) j q2 hb]
      exact f1
    · rw [← pad_eq A i q1 ha, ← evr_eq (pad A (i.val + 1)) j q2 hb]
      exact f4
    · rw [← prv_eq A i q1 ha, ← evl_eq (prv A i) j q2 hb]
      exact f5

theorem M_eq {n : ℕ} (A : Fin n → Row) (i : Fin n) :
    M A i = G (prv A i) (A i) (pad A (i.val + 1)) := by
  funext j
  exact minNbr_eq A i j

/-! ### Adding a row at the bottom -/

theorem pad_snoc_lt {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) (k : ℕ) (hk : k < m + 1) :
    pad (Fin.snoc A x : Fin (m + 2) → Row) k = pad A k := by
  unfold pad
  rw [dif_pos (by omega), dif_pos hk]
  exact Fin.snoc_castSucc (α := fun _ => Row) (i := ⟨k, hk⟩) (p := A) (x := x)

theorem pad_snoc_last {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    pad (Fin.snoc A x : Fin (m + 2) → Row) (m + 1) = x := by
  unfold pad
  rw [dif_pos (by omega)]
  exact Fin.snoc_last (α := fun _ => Row) (p := A) (x := x)

theorem prv_snoc_cast {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) (i : Fin (m + 1)) :
    prv (Fin.snoc A x : Fin (m + 2) → Row) i.castSucc = prv A i := by
  have hi := i.isLt
  unfold prv
  simp only [Fin.val_castSucc]
  split_ifs with h
  · rfl
  · exact pad_snoc_lt A x _ (by omega)

theorem prv_snoc_last {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    prv (Fin.snoc A x : Fin (m + 2) → Row) (Fin.last (m + 1)) = A (Fin.last m) := by
  unfold prv
  simp only [Fin.val_last]
  rw [if_neg (by omega), show m + 1 - 1 = m by omega, pad_snoc_lt A x m (by omega)]
  unfold pad
  rw [dif_pos (by omega)]
  rfl

/-- The array of minima without its last row. -/
noncomputable def P {m : ℕ} (A : Fin (m + 1) → Row) : Fin m → Row := Fin.init (M A)

theorem P_snoc {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    P (Fin.snoc A x : Fin (m + 2) → Row) =
      Fin.snoc (P A) (G (prv A (Fin.last m)) (A (Fin.last m)) x) := by
  funext i
  unfold P
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    show M (Fin.snoc A x : Fin (m + 2) → Row) (Fin.last m).castSucc = _
    rw [M_eq, prv_snoc_cast, Fin.snoc_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pad_snoc_last]
  | cast i =>
    rw [Fin.snoc_castSucc]
    show M (Fin.snoc A x : Fin (m + 2) → Row) i.castSucc.castSucc = M A i.castSucc
    have hi := i.isLt
    rw [M_eq, M_eq, prv_snoc_cast, Fin.snoc_castSucc]
    simp only [Fin.val_castSucc]
    rw [pad_snoc_lt A x _ (by omega)]

theorem M_last {m : ℕ} (A : Fin (m + 1) → Row) :
    M A (Fin.last m) = G (prv A (Fin.last m)) (A (Fin.last m)) topR := by
  rw [M_eq]
  congr 1
  unfold pad
  rw [dif_neg (by simp)]

/-! ### The automaton -/

/-- The code of a tail: the row above the last row (`p`, the row of ones 31 if there is none),
the last row (`b`) and the column state (`f`). -/
def tc (p b f : ℕ) : ℕ := 81 * (32 * p + b) + f

theorem tc_dec (p b f : ℕ) (hb : b < 32) (hf : f < 81) :
    tc p b f / 2592 = p ∧ tc p b f / 81 % 32 = b ∧ tc p b f % 81 = f := by
  unfold tc
  omega

/-- The tail of an array with at least one row. -/
noncomputable def tl {m : ℕ} (A : Fin (m + 1) → Row) : ℕ :=
  tc (rc (prv A (Fin.last m))) (rc (A (Fin.last m))) (cs A)

theorem tl_snoc {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    tl (Fin.snoc A x : Fin (m + 2) → Row) =
      tc (rc (A (Fin.last m))) (rc x) (fstep (cs A) (rc x)) := by
  unfold tl
  rw [prv_snoc_last, Fin.snoc_last, cs_snoc]

theorem tl_one (A : Fin 1 → Row) : tl A = tc 31 (rc (A 0)) (fstep 0 (rc (A 0))) := by
  unfold tl
  rw [cs_one]
  have : prv A (Fin.last 0) = topR := by
    unfold prv
    rw [if_pos (Fin.val_last 0)]
  rw [this, rc_topR]
  rfl

/-- The tails of the 45 live states. -/
def TS : List (List ℕ) :=
  [[80352, 81649, 82299, 82629, 82809, 82863],
   [0, 1297, 1947, 2277, 2457, 2511, 42769, 43420, 43750, 43930, 43984],
   [74853, 75042, 75096],
   [82863],
   [80217, 80298],
   [64155, 64488, 64668, 64722],
   [64155, 64156, 64488, 64489, 64668, 64669, 64722, 64723, 74853, 75042, 75096, 80217, 80298, 82863],
   [74854, 75043, 75097, 80218, 80299, 82864],
   [82872],
   [80226, 80307],
   [82890],
   [74856, 75045, 75099],
   [80220, 80301, 82866],
   [64155, 64156, 64488, 64489, 64668, 64669, 64722, 64723],
   [80217, 80220, 80221, 80226, 80298, 80301, 80302, 80307, 82866, 82867],
   [74853, 74856, 74857, 75042, 75045, 75046, 75096, 75099, 75100],
   [82863, 82890],
   [82864, 82891],
   [80218, 80227, 80299, 80308],
   [74854, 75043, 75097],
   [82873],
   [82899],
   [82875],
   [80229, 80310],
   [82866, 82893],
   [80220, 80301],
   [74856, 74857, 75045, 75046, 75099, 75100],
   [80220, 80221, 80301, 80302, 82866, 82867],
   [80217, 80220, 80221, 80226, 80298, 80301, 80302, 80307],
   [82866, 82867, 82890, 82893, 82894, 82899],
   [80226, 80229, 80230, 80307, 80310, 80311],
   [82872, 82875, 82876],
   [82891, 82900],
   [80227, 80308],
   [82902],
   [82893],
   [80229, 80230, 80310, 80311],
   [82875, 82876],
   [82866, 82867, 82893, 82894],
   [80220, 80221, 80301, 80302],
   [82890, 82893, 82894, 82899],
   [82899, 82902, 82903],
   [82900],
   [82902, 82903],
   [82893, 82894]]

/-- The tails of the state `s` (none for the dead state 45). -/
def tails (s : ℕ) : List ℕ := if s < 45 then TS.getD s [] else []

/-- The transitions of the 45 live states on the letters 0..31. -/
def TT : List (List ℕ) :=
  [[1, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 5, 45, 45, 45, 45, 45, 45, 45, 2, 45, 45, 45, 4, 45, 45, 3],
   [1, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 6, 45, 45, 45, 45, 45, 45, 45, 7, 45, 45, 45, 45, 45, 45, 45],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 2, 45, 45, 45, 9, 45, 8, 45],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 3],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 4, 45, 45, 10],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 5, 45, 45, 45, 45, 45, 45, 45, 11, 45, 45, 45, 12, 45, 45, 45],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 13, 45, 45, 45, 45, 45, 45, 45, 15, 45, 45, 45, 14, 45, 8, 16],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 19, 45, 45, 45, 18, 45, 20, 17],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 8],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 9, 45, 45, 21],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 10],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 11, 45, 45, 45, 23, 45, 22, 45],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 25, 45, 45, 24],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 13, 45, 45, 45, 45, 45, 45, 45, 26, 45, 45, 45, 27, 45, 45, 45],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 28, 45, 45, 29],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 15, 45, 45, 45, 30, 45, 31, 45],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 16],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 17],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 18, 45, 45, 32],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 19, 45, 45, 45, 33, 45, 20, 45],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 20],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 21],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 22],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 23, 45, 45, 34],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 24],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 25, 45, 45, 35],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 26, 45, 45, 45, 36, 45, 37, 45],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 39, 45, 45, 38],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 28, 45, 45, 40],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 29],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 30, 45, 45, 41],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 31],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 32],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 33, 45, 45, 42],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 34],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 35],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 36, 45, 45, 43],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 37],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 38],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 39, 45, 45, 44],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 40],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 41],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 42],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 43],
   [45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 44]]

/-- The transition of the automaton (45 is the dead state). -/
def tau (s g : ℕ) : ℕ := if s < 45 ∧ g < 32 then (TT.getD s []).getD g 45 else 45

/-- The automaton read on the word `β` of rows of the array of minima. -/
def run : (m : ℕ) → (Fin m → Row) → ℕ
  | 0, _ => 0
  | m + 1, β => tau (run m (Fin.init β)) (rc (β (Fin.last m)))

theorem run_snoc {m : ℕ} (β : Fin m → Row) (γ : Row) :
    run (m + 1) (Fin.snoc β γ) = tau (run m β) (rc γ) := by
  show tau (run m (Fin.init (Fin.snoc β γ : Fin (m + 1) → Row)))
    (rc ((Fin.snoc β γ : Fin (m + 1) → Row) (Fin.last m))) = _
  rw [Fin.init_snoc, Fin.snoc_last]

theorem chk_init_a : ∀ r < 32, fok (fstep 0 r) → tc 31 r (fstep 0 r) ∈ tails 0 := by
  decide +kernel

theorem chk_init_b : ∀ t ∈ tails 0,
    t / 2592 = 31 ∧ fok (fstep 0 (t / 81 % 32)) ∧ t % 81 = fstep 0 (t / 81 % 32) := by
  decide +kernel

theorem chk_fwd : ∀ s < 45, ∀ t ∈ tails s, ∀ x < 32, t / 81 % 32 ≤ x →
    fok (fstep (t % 81) x) →
    tc (t / 81 % 32) x (fstep (t % 81) x) ∈ tails (tau s (gm (t / 2592) (t / 81 % 32) x)) := by
  decide +kernel

theorem chk_bwd : ∀ s < 45, ∀ g < 32, ∀ u ∈ tails (tau s g), ∃ t ∈ tails s,
    t / 81 % 32 ≤ u / 81 % 32 ∧ fok (fstep (t % 81) (u / 81 % 32)) ∧
      gm (t / 2592) (t / 81 % 32) (u / 81 % 32) = g ∧
      u = tc (t / 81 % 32) (u / 81 % 32) (fstep (t % 81) (u / 81 % 32)) := by
  decide +kernel

theorem ltNS_of_mem {s t : ℕ} (h : t ∈ tails s) : s < 45 := by
  by_contra hs
  unfold tails at h
  rw [if_neg hs] at h
  exact absurd h List.not_mem_nil

theorem sound : ∀ (m : ℕ) (A : Fin (m + 1) → Row), Sorted A → tl A ∈ tails (run m (P A)) := by
  intro m
  induction m with
  | zero =>
    intro A hA
    rw [sorted_one, cs_one] at hA
    rw [tl_one]
    exact chk_init_a (rc (A 0)) (rc_lt _) hA
  | succ m ih =>
    intro A hA
    obtain ⟨A0, x, rfl⟩ : ∃ (A0 : Fin (m + 1) → Row) (x : Row), A = Fin.snoc A0 x :=
      ⟨Fin.init A, A (Fin.last _), (Fin.snoc_init_self A).symm⟩
    rw [sorted_snoc] at hA
    obtain ⟨hA0, hle, hf⟩ := hA
    have ih' := ih A0 hA0
    rw [P_snoc, run_snoc, tl_snoc, rc_G]
    have key := chk_fwd _ (ltNS_of_mem ih') (tl A0) ih' (rc x) (rc_lt x)
    obtain ⟨d1, d2, d3⟩ := tc_dec (rc (prv A0 (Fin.last m))) (rc (A0 (Fin.last m))) (cs A0)
      (rc_lt _) (cs_lt A0)
    unfold tl at key
    rw [d1, d2, d3] at key
    exact key hle hf

theorem complete : ∀ (m : ℕ) (β : Fin m → Row) (t : ℕ), t ∈ tails (run m β) →
    ∃ A : Fin (m + 1) → Row, Sorted A ∧ P A = β ∧ tl A = t := by
  intro m
  induction m with
  | zero =>
    intro β t ht
    obtain ⟨h1, h2, h3⟩ := chk_init_b t ht
    have hr : t / 81 % 32 < 32 := Nat.mod_lt _ (by norm_num)
    refine ⟨fun _ => rowOf (t / 81 % 32), ?_, ?_, ?_⟩
    · rw [sorted_one, cs_one, rc_rowOf _ hr]
      exact h2
    · funext i
      exact Fin.elim0 i
    · rw [tl_one, rc_rowOf _ hr]
      unfold tc
      omega
  | succ m ih =>
    intro β u hu
    obtain ⟨β0, γ, rfl⟩ : ∃ (β0 : Fin m → Row) (γ : Row), β = Fin.snoc β0 γ :=
      ⟨Fin.init β, β (Fin.last _), (Fin.snoc_init_self β).symm⟩
    rw [run_snoc] at hu
    have hs : run m β0 < 45 := by
      by_contra h
      have : tau (run m β0) (rc γ) = 45 := by
        unfold tau
        rw [if_neg (by omega)]
      rw [this] at hu
      exact absurd (ltNS_of_mem hu) (lt_irrefl _)
    obtain ⟨t, ht, c1, c2, c3, c4⟩ := chk_bwd _ hs (rc γ) (rc_lt γ) u hu
    obtain ⟨A0, hA0, hP, htl⟩ := ih β0 t ht
    obtain ⟨d1, d2, d3⟩ := tc_dec (rc (prv A0 (Fin.last m))) (rc (A0 (Fin.last m))) (cs A0)
      (rc_lt _) (cs_lt A0)
    unfold tl at htl
    rw [htl] at d1 d2 d3
    have hx : u / 81 % 32 < 32 := Nat.mod_lt _ (by norm_num)
    refine ⟨Fin.snoc A0 (rowOf (u / 81 % 32)), ?_, ?_, ?_⟩
    · rw [sorted_snoc, rc_rowOf _ hx]
      refine ⟨hA0, ?_, ?_⟩
      · rw [← d2]
        exact c1
      · rw [← d3]
        exact c2
    · rw [P_snoc, hP]
      congr 1
      apply rc_inj
      rw [rc_G, rc_rowOf _ hx, ← d1, ← d2]
      exact c3
    · rw [tl_snoc, rc_rowOf _ hx, ← d2, ← d3]
      exact c4.symm

/-- The letter `g` (a row code) can end a word that leads to the state `s`. -/
def finOK (s g : ℕ) : Prop := ∃ t ∈ tails s, gm (t / 2592) (t / 81 % 32) 31 = g

instance (s g : ℕ) : Decidable (finOK s g) := by
  unfold finOK
  infer_instance

theorem mem_image_iff (m : ℕ) [DecidablePred fun A : Fin (m + 1) → Fin 5 → Fin 2 => Sorted A]
    [DecidableEq (Fin (m + 1) → Fin 5 → Fin 2)] (B : Fin (m + 1) → Row) :
    B ∈ (Finset.univ.filter (fun A : Fin (m + 1) → Fin 5 → Fin 2 => Sorted A)).image
      (fun A => fun i j => minNbr A (i, j)) ↔
      finOK (run m (Fin.init B)) (rc (B (Fin.last m))) := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    have hA' := (Finset.mem_filter.mp hA).2
    refine ⟨tl A, sound m A hA', ?_⟩
    obtain ⟨d1, d2, d3⟩ := tc_dec (rc (prv A (Fin.last m))) (rc (A (Fin.last m))) (cs A)
      (rc_lt _) (cs_lt A)
    unfold tl
    rw [d1, d2]
    show gm _ _ 31 = rc (M A (Fin.last m))
    rw [M_last, rc_G, rc_topR]
  · rintro ⟨t, ht, hg⟩
    obtain ⟨A, hA, hP, htl⟩ := complete m (Fin.init B) t ht
    refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, ?_⟩
    show M A = B
    obtain ⟨d1, d2, d3⟩ := tc_dec (rc (prv A (Fin.last m))) (rc (A (Fin.last m))) (cs A)
      (rc_lt _) (cs_lt A)
    unfold tl at htl
    rw [htl] at d1 d2 d3
    rw [← Fin.snoc_init_self (M A), ← Fin.snoc_init_self B]
    congr 1
    apply rc_inj
    rw [M_last, rc_G, rc_topR, ← d1, ← d2]
    exact hg

/-! ### Counting -/

theorem card_eq_sum {α : Type*} [Fintype α] [DecidableEq α] (I : Finset α) :
    I.card = ∑ x, if x ∈ I then 1 else 0 := by
  rw [← Finset.card_filter, Finset.filter_univ_mem]

theorem sum_snoc (m : ℕ) (F : (Fin m → Row) → Row → ℕ) :
    ∑ B : Fin (m + 1) → Row, F (Fin.init B) (B (Fin.last m)) =
      ∑ β : Fin m → Row, ∑ γ : Row, F β γ := by
  calc ∑ B : Fin (m + 1) → Row, F (Fin.init B) (B (Fin.last m))
      = ∑ p : Row × (Fin m → Row), F p.2 p.1 :=
        (Fintype.sum_equiv (Fin.snocEquiv (fun _ => Row)) (fun p => F p.2 p.1) _
          (fun p => by
            rw [show (Fin.snocEquiv (fun _ => Row)) p = Fin.snoc p.2 p.1 from rfl,
              Fin.init_snoc, Fin.snoc_last])).symm
    _ = ∑ γ : Row, ∑ β : Fin m → Row, F β γ := Fintype.sum_prod_type' (fun γ β => F β γ)
    _ = ∑ β : Fin m → Row, ∑ γ : Row, F β γ := Finset.sum_comm

theorem sum_row (F : ℕ → ℕ) : ∑ γ : Row, F (rc γ) = ∑ c ∈ range 32, F c :=
  Finset.sum_nbij' rc rowOf (fun γ _ => Finset.mem_range.mpr (rc_lt γ))
    (fun _ _ => Finset.mem_univ _) (fun γ _ => rowOf_rc γ)
    (fun c hc => rc_rowOf c (Finset.mem_range.mp hc)) (fun _ _ => rfl)

theorem sum_fiber {X : Type*} [Fintype X] (r : X → ℕ) (hr : ∀ x, r x < 46) (h : ℕ → ℕ) :
    ∑ x, h (r x) = ∑ s ∈ range 46, (∑ x, if r x = s then 1 else 0) * h s := by
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (hr x))]

theorem chk_tau : ∀ s < 45, ∀ g < 32, (TT.getD s []).getD g 45 < 46 := by
  decide +kernel

theorem tau_lt (s g : ℕ) : tau s g < 46 := by
  unfold tau
  split_ifs with h
  · exact chk_tau s h.1 g h.2
  · norm_num

theorem run_lt : ∀ (m : ℕ) (β : Fin m → Row), run m β < 46
  | 0, _ => by
    show 0 < 46
    norm_num
  | _ + 1, _ => tau_lt _ _

/-- The number of letters that can end a word leading to the state `s`. -/
def w (s : ℕ) : ℕ := ∑ c ∈ range 32, if finOK s c then 1 else 0

/-- The number of letters leading from the state `s` to the state `s'`. -/
def cnt (s s' : ℕ) : ℕ := ∑ c ∈ range 32, if tau s c = s' then 1 else 0

/-- The table of the numbers `cnt s s'` for the live states. -/
def CT : List (List ℕ) :=
  [[0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The entry `(s, s')` of the table `CT`. -/
def ct (s s' : ℕ) : ℕ := (CT.getD s []).getD s' 0

theorem chk_cnt : ∀ s < 45, ∀ s' < 45, cnt s s' = ct s s' := by
  decide +kernel

/-- The number of words of length `m` leading to the state `s`. -/
def N (m s : ℕ) : ℕ := ∑ β : Fin m → Row, if run m β = s then 1 else 0

/-- One step of the counts of the live states. -/
def Mop (f : ℕ → ℕ) (s' : ℕ) : ℕ := ∑ s ∈ range 45, f s * ct s s'

/-- The number of arrays of minima from the counts of the live states. -/
def Aop (f : ℕ → ℕ) : ℕ := ∑ s ∈ range 45, f s * w s

theorem w_dead : w 45 = 0 := by
  unfold w
  refine Finset.sum_eq_zero fun c _ => if_neg ?_
  rintro ⟨t, ht, -⟩
  exact absurd (ltNS_of_mem ht) (lt_irrefl _)

theorem cnt_dead (s' : ℕ) (hs' : s' < 45) : cnt 45 s' = 0 := by
  unfold cnt
  refine Finset.sum_eq_zero fun c _ => if_neg ?_
  unfold tau
  rw [if_neg (by omega)]
  omega

theorem a_succ (m : ℕ) : a (m + 1) = Aop (N m) := by
  classical
  have h1 : a (m + 1) = ∑ B : Fin (m + 1) → Row,
      if finOK (run m (Fin.init B)) (rc (B (Fin.last m))) then 1 else 0 := by
    unfold a
    rw [card_eq_sum]
    exact Finset.sum_congr rfl fun B _ => if_congr (mem_image_iff m B) rfl rfl
  have h2 : (∑ B : Fin (m + 1) → Row,
      if finOK (run m (Fin.init B)) (rc (B (Fin.last m))) then 1 else 0) =
      ∑ β : Fin m → Row, ∑ γ : Row, if finOK (run m β) (rc γ) then 1 else 0 :=
    sum_snoc m (fun β γ => if finOK (run m β) (rc γ) then 1 else 0)
  have h3 : ∀ β : Fin m → Row, (∑ γ : Row, if finOK (run m β) (rc γ) then 1 else 0) =
      w (run m β) := fun β => sum_row (fun c => if finOK (run m β) c then 1 else 0)
  rw [h1, h2, Finset.sum_congr rfl (fun β _ => h3 β),
    sum_fiber (fun β : Fin m → Row => run m β) (run_lt m) w, Finset.sum_range_succ, w_dead,
    mul_zero, add_zero]
  rfl

theorem N_zero (s : ℕ) : N 0 s = if s = 0 then 1 else 0 := by
  unfold N
  rw [Fintype.sum_unique]
  show (if 0 = s then 1 else 0) = _
  by_cases h : s = 0
  · subst h
    rfl
  · rw [if_neg (Ne.symm h), if_neg h]

theorem N_succ (m s' : ℕ) (hs' : s' < 45) : N (m + 1) s' = Mop (N m) s' := by
  have h1 : N (m + 1) s' = ∑ β : Fin m → Row, ∑ γ : Row,
      if tau (run m β) (rc γ) = s' then 1 else 0 :=
    sum_snoc m (fun β γ => if tau (run m β) (rc γ) = s' then 1 else 0)
  have h3 : ∀ β : Fin m → Row, (∑ γ : Row, if tau (run m β) (rc γ) = s' then 1 else 0) =
      cnt (run m β) s' := fun β => sum_row (fun c => if tau (run m β) c = s' then 1 else 0)
  have h4 : (∑ s ∈ range 45, N m s * cnt s s') = Mop (N m) s' := by
    unfold Mop
    exact Finset.sum_congr rfl fun s hs => by
      rw [chk_cnt s (Finset.mem_range.mp hs) s' hs']
  rw [h1, Finset.sum_congr rfl (fun β _ => h3 β),
    sum_fiber (fun β : Fin m → Row => run m β) (run_lt m) (fun s => cnt s s'),
    Finset.sum_range_succ, cnt_dead s' hs', mul_zero, add_zero, ← h4]
  rfl

/-- The counts `N m` of the live states for `m ≤ 5`. -/
def NV : List (List ℕ) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 5, 3, 3, 3, 1, 2, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 7, 4, 4, 4, 1, 3, 1, 3, 3, 3, 3, 3, 6, 6, 6, 6, 3, 3, 3, 2, 2, 2, 3, 3, 3, 3, 4, 3, 1, 1, 1, 1, 1, 1, 1, 0, 0]]

/-- The table of the counts `N m s` for `m ≤ 5`. -/
def nv (m s : ℕ) : ℕ := (NV.getD m []).getD s 0

/-- The coefficients `K j` of `N (k + 3) = Sum_j C(k, j) K j`. -/
def KT : List (List ℕ) :=
  [[0, 1, 1, 1, 1, 1, 1, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]]

/-- The table of the coefficients `K j s`. -/
def K (j s : ℕ) : ℕ := (KT.getD j []).getD s 0

theorem chk_nv0 : ∀ s < 45, nv 0 s = if s = 0 then 1 else 0 := by
  decide +kernel

theorem chk_nv : ∀ m < 5, ∀ s < 45, Mop (nv m) s = nv (m + 1) s := by
  decide +kernel

theorem chk_K0 : ∀ s < 45, K 0 s = nv 3 s := by
  decide +kernel

theorem chk_K : ∀ j < 5, ∀ s < 45, Mop (K j) s = K j s + K (j + 1) s := by
  decide +kernel

theorem chk_A : Aop (nv 0) = 5 ∧ Aop (nv 1) = 12 ∧ Aop (nv 2) = 30 ∧ Aop (nv 3) = 61 ∧ Aop (nv 4) = 111 ∧ Aop (nv 5) = 187 := by
  decide +kernel

theorem chk_AK : Aop (K 0) = 61 ∧ Aop (K 1) = 50 ∧ Aop (K 2) = 26 ∧ Aop (K 3) = 8 ∧ Aop (K 4) = 1 := by
  decide +kernel

theorem K_top (s : ℕ) : K 5 s = 0 := rfl

theorem Mop_congr {f g : ℕ → ℕ} (h : ∀ s < 45, f s = g s) (s' : ℕ) : Mop f s' = Mop g s' := by
  unfold Mop
  exact Finset.sum_congr rfl fun s hs => by rw [h s (Finset.mem_range.mp hs)]

theorem Aop_congr {f g : ℕ → ℕ} (h : ∀ s < 45, f s = g s) : Aop f = Aop g := by
  unfold Aop
  exact Finset.sum_congr rfl fun s hs => by rw [h s (Finset.mem_range.mp hs)]

theorem Mop_lin (S : Finset ℕ) (c : ℕ → ℕ) (F : ℕ → ℕ → ℕ) (s' : ℕ) :
    Mop (fun s => ∑ j ∈ S, c j * F j s) s' = ∑ j ∈ S, c j * Mop (F j) s' := by
  unfold Mop
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem Aop_lin (S : Finset ℕ) (c : ℕ → ℕ) (F : ℕ → ℕ → ℕ) :
    Aop (fun s => ∑ j ∈ S, c j * F j s) = ∑ j ∈ S, c j * Aop (F j) := by
  unfold Aop
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem N_small : ∀ m ≤ 5, ∀ s < 45, N m s = nv m s := by
  intro m
  induction m with
  | zero =>
    intro _ s hs
    rw [N_zero, chk_nv0 s hs]
  | succ m ih =>
    intro hm s hs
    rw [N_succ m s hs, Mop_congr (g := nv m) (fun s' hs' => ih (by omega) s' hs') s,
      chk_nv m (by omega) s hs]

theorem N_big (k : ℕ) : ∀ s < 45, N (k + 3) s = ∑ j ∈ range 5, k.choose j * K j s := by
  induction k with
  | zero =>
    intro s hs
    rw [Nat.zero_add, N_small 3 (by norm_num) s hs, ← chk_K0 s hs]
    simp [Finset.sum_range_succ]
  | succ k ih =>
    intro s hs
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, N_succ _ s hs,
      Mop_congr (g := fun s => ∑ j ∈ range 5, k.choose j * K j s) ih, Mop_lin]
    rw [Finset.sum_congr rfl (fun j hj => by rw [chk_K j (Finset.mem_range.mp hj) s hs])]
    have htop := K_top s
    have p1 : (k + 1).choose 1 = k.choose 0 + k.choose 1 := Nat.choose_succ_succ k 0
    have p2 : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
    have p3 : (k + 1).choose 3 = k.choose 2 + k.choose 3 := Nat.choose_succ_succ k 2
    have p4 : (k + 1).choose 4 = k.choose 3 + k.choose 4 := Nat.choose_succ_succ k 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, p1, p2, p3, p4,
      Nat.choose_zero_right, htop]
    ring

theorem a_small : a 1 = 5 ∧ a 2 = 12 ∧ a 3 = 30 ∧ a 4 = 61 ∧ a 5 = 111 ∧ a 6 = 187 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := chk_A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show a (0 + 1) = 5
    rw [a_succ, Aop_congr (fun s hs => N_small 0 (by norm_num) s hs), h0]
  · show a (1 + 1) = 12
    rw [a_succ, Aop_congr (fun s hs => N_small 1 (by norm_num) s hs), h1]
  · show a (2 + 1) = 30
    rw [a_succ, Aop_congr (fun s hs => N_small 2 (by norm_num) s hs), h2]
  · show a (3 + 1) = 61
    rw [a_succ, Aop_congr (fun s hs => N_small 3 (by norm_num) s hs), h3]
  · show a (4 + 1) = 111
    rw [a_succ, Aop_congr (fun s hs => N_small 4 (by norm_num) s hs), h4]
  · show a (5 + 1) = 187
    rw [a_succ, Aop_congr (fun s hs => N_small 5 (by norm_num) s hs), h5]

theorem a_big (k : ℕ) :
    a (k + 4) = 61 + 50 * k + 26 * k.choose 2 + 8 * k.choose 3 + 1 * k.choose 4 := by
  rw [show k + 4 = (k + 3) + 1 by omega, a_succ,
    Aop_congr (g := fun s => ∑ j ∈ range 5, k.choose j * K j s) (N_big k), Aop_lin]
  obtain ⟨c0, c1, c2, c3, c4⟩ := chk_AK
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4,
    Nat.choose_zero_right, Nat.choose_one_right]
  ring

theorem choose2 (m : ℕ) : (m.choose 2 : ℚ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, Nat.choose_one_right]
    push_cast
    ring

theorem choose3 (m : ℕ) : (m.choose 3 : ℚ) = m * (m - 1) * (m - 2) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose2]
    push_cast
    ring

theorem choose4 (m : ℕ) : (m.choose 4 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) / 24 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose3]
    push_cast
    ring

theorem closedQ (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = ((n : ℚ) ^ 4 + 10 * (n : ℚ) ^ 3 + 11 * (n : ℚ) ^ 2 + 122 * (n : ℚ) - 96) / 24 := by
  rcases Nat.lt_or_ge n 4 with h | h
  · obtain ⟨v1, v2, v3, v4, v5, v6⟩ := a_small
    interval_cases n <;> simp only [v2, v3] <;> norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    rw [a_big]
    push_cast
    simp only [choose2, choose3, choose4]
    ring

theorem hardin (n : ℕ) (hn : 1 < n) :
    (a n : ℚ) = (1 / 24) * (n : ℚ) ^ 4 + (5 / 12) * (n : ℚ) ^ 3 + (11 / 24) * (n : ℚ) ^ 2
      + (61 / 12) * (n : ℚ) - 4 := by
  rw [closedQ n hn]
  ring

theorem recurrence (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) -
      5 * a (n - 4) + a (n - 5) := by
  have h : ((a n : ℤ) : ℚ) = ((5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) -
      5 * a (n - 4) + a (n - 5) : ℤ) : ℚ) := by
    push_cast
    rw [closedQ n (by omega), closedQ (n - 1) (by omega), closedQ (n - 2) (by omega),
      closedQ (n - 3) (by omega), closedQ (n - 4) (by omega), closedQ (n - 5) (by omega)]
    push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show 5 ≤ n by omega]
    ring
  exact_mod_cast h

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
        X * (5 - 13 * X + 20 * X ^ 2 - 19 * X ^ 3 + 11 * X ^ 4 - 3 * X ^ 5) := by
  set F : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hF
  have key : PowerSeries.mk F * (1 - X) ^ 5 =
      C 1 * (PowerSeries.mk F * X ^ 0) - C 5 * (PowerSeries.mk F * X ^ 1) +
        C 10 * (PowerSeries.mk F * X ^ 2) - C 10 * (PowerSeries.mk F * X ^ 3) +
        C 5 * (PowerSeries.mk F * X ^ 4) - C 1 * (PowerSeries.mk F * X ^ 5) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (X : ℚ⟦X⟧) * (5 - 13 * X + 20 * X ^ 2 - 19 * X ^ 3 + 11 * X ^ 4 - 3 * X ^ 5) =
      C 5 * X ^ 1 - C 13 * X ^ 2 + C 20 * X ^ 3 - C 19 * X ^ 4 + C 11 * X ^ 5 - C 3 * X ^ 6 := by
    simp only [map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := a_small
  by_cases hk : k < 7
  · interval_cases k <;> norm_num [hF, v1, v2, v3, v4, v5, v6]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 7 := ⟨k - 7, by omega⟩
    simp only [show 0 ≤ j + 7 by omega, show 1 ≤ j + 7 by omega, show 2 ≤ j + 7 by omega,
      show 3 ≤ j + 7 by omega, show 4 ≤ j + 7 by omega, show 5 ≤ j + 7 by omega,
      show j + 7 - 0 = j + 7 by omega, show j + 7 - 1 = j + 6 by omega,
      show j + 7 - 2 = j + 5 by omega, show j + 7 - 3 = j + 4 by omega,
      show j + 7 - 4 = j + 3 by omega, show j + 7 - 5 = j + 2 by omega,
      show ¬ (j + 7 = 1) by omega, show ¬ (j + 7 = 2) by omega, show ¬ (j + 7 = 3) by omega,
      show ¬ (j + 7 = 4) by omega, show ¬ (j + 7 = 5) by omega, show ¬ (j + 7 = 6) by omega,
      show ¬ (j + 7 = 0) by omega, show ¬ (j + 6 = 0) by omega, show ¬ (j + 5 = 0) by omega,
      show ¬ (j + 4 = 0) by omega, show ¬ (j + 3 = 0) by omega, show ¬ (j + 2 = 0) by omega,
      if_true, if_false, hF]
    rw [closedQ (j + 7) (by omega), closedQ (j + 6) (by omega), closedQ (j + 5) (by omega),
      closedQ (j + 4) (by omega), closedQ (j + 3) (by omega), closedQ (j + 2) (by omega)]
    push_cast
    ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a220029.main :=
  ⟨OMA.Helpers.hardin, OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩
