import OMAStatements.S_oeis_a225977

/-!
Proof of Hardin's formula and of Barker's g.f. and recurrence for A225977 (binary n X 3 arrays
`B` such that `B + C` has lexicographically nondecreasing rows and columns for some binary `C`
with at most two 1s).

Pairs of rows. A row of `B` has the binary code `rc < 8`; a pair (row of `B`, row of `C`) has the
code `pc < 64`. The row of the sum has entries in 0..2 and the base 3 code `sc`; on codes it is
`scp`, and the lexicographic order of such rows is the order of the codes (`srow_le_iff`). The
number of 1s of the `C` row is `ck` on codes.

Arrays of pairs. For an array `D` of pairs of rows, `Sm D` is the array of sums and `nOnes D` the
number of 1s of its `C` part (a sum over the rows, `ones_eq`); `Valid D` says `nOnes D ≤ 2` and
`Sm D` sorted. For each pair of adjacent columns of the sum a state (`cs2`) says whether the two
columns are equal so far (0), the left one is already smaller (1), or the order is violated (2);
`cs` packs the two states in base 3 and `fstep` updates it (`cs_Sm_snoc`). Adding a pair of rows
`x` at the bottom keeps `Valid` iff the old array is valid, the new sum row is not smaller than
the last one, the column states stay 0 or 1 and the count of 1s stays at most 2 (`valid_snoc`).

The automaton. The tail `tl D` of an array `D` of pairs of rows codes (last row of the sums,
column state, number of 1s); for the empty array it is 0. `P D` is the `B` part. The sets of
tails of the valid arrays with a given `P D` are the lists `tails s` of a deterministic automaton
with 331 live states reading the rows of `B` (`tau`, `run`): `sound` and `complete`, by induction
on the number of rows, each step a finite check on codes (`chk_init0`, `chk_init1`, `chk_fwd`,
`chk_bwd`, the last two cut into lemmas of 64 states). So a binary array `B` is counted iff the
state reached by its rows has a tail (`mem_filter_iff`), that is, iff it is a live state.

Counting, backwards from the states. With `acc s` = 1 for a live state and 0 for the dead one, let
`Wm 0 = acc` and `Wm (m + 1) s = Sum_c Wm m (tau s c)` (`Wm_succ`); then `a m = Wm m 0` (`a_eq`,
`PW_eq`). Tables `wv m` (`m ≤ 2`) and `K j` (`j < 10`), over the live states and the dead one,
satisfy `wv 0 = acc`, `Sum_c wv m (tau s c) = wv (m + 1) s`, `K 0 = wv 2`,
`Sum_c K j (tau s c) = K j s + K (j + 1) s`, `K 10 = 0` (finite checks in small lemmas); with
Pascal's rule `Wm (k + 2) s = Sum_j C(k, j) K j s`, which gives `a (k + 2)` as a combination
of binomial coefficients of `k` (`a_big`) and hence the closed form `closedQ` for `n ≥ 2`,
which is Hardin's formula. The values `a 1, ..., a 11` =
8, 48, 252, 1178, 4722, 16361, 49811, 135672, 336189, 768900, 1642668
come from the tables and from `a_big` (`a_small`). The recurrence for `n > 11` follows by
substitution, the generating function by comparing coefficients.
-/

namespace OMA.Helpers

open OMA.S_oeis_a225977 Finset

/-- A row of a binary n X 3 array. -/
abbrev Row := Fin 3 → Fin 2

/-- A row of `B` together with the same row of `C`. -/
abbrev PRow := Row × Row

/-- The binary code of a row, column 0 being the highest bit. -/
def rc (r : Row) : ℕ := 4 * (r 0).val + 2 * (r 1).val + (r 2).val

/-- The row with code `c < 8`. -/
def rowOf (c : ℕ) : Row :=
  ![⟨c / 4 % 2, Nat.mod_lt _ (by norm_num)⟩, ⟨c / 2 % 2, Nat.mod_lt _ (by norm_num)⟩,
    ⟨c % 2, Nat.mod_lt _ (by norm_num)⟩]

theorem rc_lt (r : Row) : rc r < 8 := by
  unfold rc
  have h0 := (r 0).isLt
  have h1 := (r 1).isLt
  have h2 := (r 2).isLt
  omega

theorem bt_rc (r : Row) :
    rc r / 4 % 2 = (r 0).val ∧ rc r / 2 % 2 = (r 1).val ∧ rc r % 2 = (r 2).val := by
  unfold rc
  have h0 := (r 0).isLt
  have h1 := (r 1).isLt
  have h2 := (r 2).isLt
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem rowOf_rc (r : Row) : rowOf (rc r) = r := by
  obtain ⟨e0, e1, e2⟩ := bt_rc r
  funext j
  fin_cases j
  · exact Fin.ext e0
  · exact Fin.ext e1
  · exact Fin.ext e2

theorem rc_rowOf : ∀ c < 8, rc (rowOf c) = c := by
  decide +kernel

theorem rc_inj {r s : Row} (h : rc r = rc s) : r = s := by
  rw [← rowOf_rc r, ← rowOf_rc s, h]

/-- The code of a pair of rows: the row of `B` in the high bits, the row of `C` in the low
bits. -/
def pc (x : PRow) : ℕ := 8 * rc x.1 + rc x.2

/-- The pair of rows with code `p < 64`. -/
def pOf (p : ℕ) : PRow := (rowOf (p / 8), rowOf (p % 8))

theorem pc_lt (x : PRow) : pc x < 64 := by
  unfold pc
  have h1 := rc_lt x.1
  have h2 := rc_lt x.2
  omega

theorem pc_div (x : PRow) : pc x / 8 = rc x.1 := by
  unfold pc
  have h2 := rc_lt x.2
  omega

theorem pc_pOf : ∀ p < 64, pc (pOf p) = p := by
  decide +kernel

/-! ### The sum row of a pair of rows -/

/-- The row of the sum `B + C` for a pair of rows. -/
def srow (x : PRow) : Fin 3 → ℕ := fun j => (x.1 j).val + (x.2 j).val

/-- The base 3 code of a row with entries in 0..2. -/
def sc (y : Fin 3 → ℕ) : ℕ := 9 * y 0 + 3 * y 1 + y 2

/-- Entry 0 of the sum row, from the code of the pair. -/
def s0 (p : ℕ) : ℕ := p / 32 % 2 + p / 4 % 2

/-- Entry 1 of the sum row, from the code of the pair. -/
def s1 (p : ℕ) : ℕ := p / 16 % 2 + p / 2 % 2

/-- Entry 2 of the sum row, from the code of the pair. -/
def s2 (p : ℕ) : ℕ := p / 8 % 2 + p % 2

/-- The base 3 code of the sum row, from the code of the pair. -/
def scp (p : ℕ) : ℕ := 9 * s0 p + 3 * s1 p + s2 p

/-- The number of 1s of the `C` row, from the code of the pair. -/
def ck (p : ℕ) : ℕ := p / 4 % 2 + p / 2 % 2 + p % 2

theorem code_chk : ∀ r1 < 8, ∀ r2 < 8,
    s0 (8 * r1 + r2) = r1 / 4 % 2 + r2 / 4 % 2 ∧ s1 (8 * r1 + r2) = r1 / 2 % 2 + r2 / 2 % 2 ∧
      s2 (8 * r1 + r2) = r1 % 2 + r2 % 2 ∧
      ck (8 * r1 + r2) = r2 / 4 % 2 + r2 / 2 % 2 + r2 % 2 := by
  decide +kernel

theorem srow_pc (x : PRow) :
    srow x 0 = s0 (pc x) ∧ srow x 1 = s1 (pc x) ∧ srow x 2 = s2 (pc x) ∧
      (x.2 0).val + (x.2 1).val + (x.2 2).val = ck (pc x) := by
  obtain ⟨a0, a1, a2⟩ := bt_rc x.1
  obtain ⟨b0, b1, b2⟩ := bt_rc x.2
  obtain ⟨h0, h1, h2, h3⟩ := code_chk (rc x.1) (rc_lt x.1) (rc x.2) (rc_lt x.2)
  rw [a0, b0] at h0
  rw [a1, b1] at h1
  rw [a2, b2] at h2
  rw [b0, b1, b2] at h3
  exact ⟨h0.symm, h1.symm, h2.symm, h3.symm⟩

theorem srow_le (x : PRow) (j : Fin 3) : srow x j ≤ 2 := by
  have h1 := (x.1 j).isLt
  have h2 := (x.2 j).isLt
  show (x.1 j).val + (x.2 j).val ≤ 2
  omega

theorem sc_srow (x : PRow) : sc (srow x) = scp (pc x) := by
  obtain ⟨e0, e1, e2, -⟩ := srow_pc x
  unfold sc scp
  rw [e0, e1, e2]

/-! ### The lexicographic order -/

theorem lexlt_iff {k : ℕ} (x y : Fin k → ℕ) :
    toLex x < toLex y ↔ ∃ i, (∀ j, j < i → x j = y j) ∧ x i < y i := Iff.rfl

theorem lexle_iff' {k : ℕ} (x y : Fin k → ℕ) :
    toLex x ≤ toLex y ↔ toLex x < toLex y ∨ x = y := by
  rw [le_iff_lt_or_eq, toLex_inj]
  exact Iff.rfl

theorem lexlt_irrefl {k : ℕ} (x : Fin k → ℕ) : ¬ (toLex x < toLex x) := lt_irrefl _

theorem lt_imp (y z : Fin 3 → ℕ) (hy : ∀ j, y j ≤ 2) (hz : ∀ j, z j ≤ 2)
    (h : toLex y < toLex z) : sc y < sc z := by
  obtain ⟨⟨i, hiW⟩, hi, hlt⟩ := (lexlt_iff y z).mp h
  have hi' : ∀ (j : ℕ) (hj : j < 3), j < i → y ⟨j, hj⟩ = z ⟨j, hj⟩ :=
    fun j hj hji => hi ⟨j, hj⟩ hji
  have hlt' : y ⟨i, hiW⟩ < z ⟨i, hiW⟩ := hlt
  have E0 : 0 < i → y 0 = z 0 := hi' 0 (by norm_num)
  have E1 : 1 < i → y 1 = z 1 := hi' 1 (by norm_num)
  have a0 := hy 0
  have a1 := hy 1
  have a2 := hy 2
  have b0 := hz 0
  have b1 := hz 1
  have b2 := hz 2
  unfold sc
  interval_cases i
  · have q : y 0 < z 0 := hlt'
    omega
  · have q : y 1 < z 1 := hlt'
    have e0 := E0 (by norm_num)
    omega
  · have q : y 2 < z 2 := hlt'
    have e0 := E0 (by norm_num)
    have e1 := E1 (by norm_num)
    omega

theorem srow_le_iff (y z : Fin 3 → ℕ) (hy : ∀ j, y j ≤ 2) (hz : ∀ j, z j ≤ 2) :
    toLex y ≤ toLex z ↔ sc y ≤ sc z := by
  rw [lexle_iff']
  constructor
  · rintro (h | rfl)
    · exact (lt_imp y z hy hz h).le
    · exact le_refl _
  · intro hle
    rcases lt_trichotomy (toLex y) (toLex z) with h | h | h
    · exact Or.inl h
    · exact Or.inr (toLex_inj.mp h)
    · have h' := lt_imp z y hz hy h
      omega

theorem lex_snoc_lt {k : ℕ} (u v : Fin k → ℕ) (a b : ℕ) :
    toLex (Fin.snoc u a : Fin (k + 1) → ℕ) < toLex (Fin.snoc v b : Fin (k + 1) → ℕ) ↔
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

/-- The state of the comparison of the columns `j` and `j'` of an array of sums: 0 if they are
equal, 1 if column `j` is lexicographically smaller than column `j'`, 2 otherwise. -/
noncomputable def cs2 {n : ℕ} (S : Fin n → Fin 3 → ℕ) (j j' : Fin 3) : ℕ := by
  classical
  exact if (fun i => S i j) = (fun i => S i j') then 0
    else if toLex (fun i => S i j) < toLex (fun i => S i j') then 1 else 2

/-- The state of a pair of columns after adding a row with the entries `a`, `b`. -/
def fstep1 (f a b : ℕ) : ℕ :=
  if f = 0 then (if a = b then 0 else if a < b then 1 else 2) else f

theorem col_snoc {m : ℕ} (S : Fin m → Fin 3 → ℕ) (y : Fin 3 → ℕ) (j : Fin 3) :
    (fun i => (Fin.snoc S y : Fin (m + 1) → Fin 3 → ℕ) i j) =
      Fin.snoc (fun i => S i j) (y j) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp
  | cast i => simp

theorem cs2_snoc {m : ℕ} (S : Fin m → Fin 3 → ℕ) (y : Fin 3 → ℕ) (j j' : Fin 3) :
    cs2 (Fin.snoc S y : Fin (m + 1) → Fin 3 → ℕ) j j' = fstep1 (cs2 S j j') (y j) (y j') := by
  classical
  unfold cs2
  rw [col_snoc S y j, col_snoc S y j']
  unfold fstep1
  generalize (fun i => S i j) = u
  generalize (fun i => S i j') = v
  by_cases huv : u = v
  · subst huv
    by_cases h1 : y j = y j'
    · simp [h1]
    · by_cases h2 : y j < y j'
      · simp [Fin.snoc_inj, h1, h2, lex_snoc_lt, lexlt_irrefl]
      · simp [Fin.snoc_inj, h1, h2, lex_snoc_lt, lexlt_irrefl]
  · simp only [Fin.snoc_inj, huv, false_and, if_false, lex_snoc_lt, or_false]
    split_ifs <;> simp_all

theorem cs2_le {n : ℕ} (S : Fin n → Fin 3 → ℕ) (j j' : Fin 3) : cs2 S j j' ≤ 2 := by
  classical
  unfold cs2
  split_ifs <;> norm_num

theorem pair_iff {n : ℕ} (S : Fin n → Fin 3 → ℕ) (j j' : Fin 3) :
    toLex (fun i => S i j) ≤ toLex (fun i => S i j') ↔ cs2 S j j' ≤ 1 := by
  classical
  rw [lexle_iff']
  unfold cs2
  split_ifs with ha hb
  · exact ⟨fun _ => by norm_num, fun _ => Or.inr ha⟩
  · exact ⟨fun _ => by norm_num, fun _ => Or.inl hb⟩
  · constructor
    · rintro (h | h)
      · exact absurd h hb
      · exact absurd h ha
    · intro h
      omega

/-- The two pair states, packed in base 3. -/
noncomputable def cs {n : ℕ} (S : Fin n → Fin 3 → ℕ) : ℕ := cs2 S 0 1 + 3 * cs2 S 1 2

/-- The packed column state after adding a pair of rows with code `p`. -/
def fstep (f p : ℕ) : ℕ := fstep1 (f % 3) (s0 p) (s1 p) + 3 * fstep1 (f / 3) (s1 p) (s2 p)

/-- Both pair states are 0 or 1: the columns are nondecreasing. -/
def fok (f : ℕ) : Prop := f % 3 ≤ 1 ∧ f / 3 ≤ 1

instance (f : ℕ) : Decidable (fok f) := by
  unfold fok
  infer_instance

theorem cs_digits {n : ℕ} (S : Fin n → Fin 3 → ℕ) :
    cs S % 3 = cs2 S 0 1 ∧ cs S / 3 = cs2 S 1 2 := by
  have b0 := cs2_le S 0 1
  have b1 := cs2_le S 1 2
  unfold cs
  refine ⟨?_, ?_⟩ <;> omega

theorem cs_lt {n : ℕ} (S : Fin n → Fin 3 → ℕ) : cs S < 9 := by
  have b0 := cs2_le S 0 1
  have b1 := cs2_le S 1 2
  unfold cs
  omega

theorem cs_snoc_row {m : ℕ} (S : Fin m → Fin 3 → ℕ) (y : Fin 3 → ℕ) :
    cs (Fin.snoc S y : Fin (m + 1) → Fin 3 → ℕ) =
      fstep1 (cs S % 3) (y 0) (y 1) + 3 * fstep1 (cs S / 3) (y 1) (y 2) := by
  obtain ⟨d0, d1⟩ := cs_digits S
  rw [d0, d1]
  show cs2 (Fin.snoc S y : Fin (m + 1) → Fin 3 → ℕ) 0 1 +
      3 * cs2 (Fin.snoc S y : Fin (m + 1) → Fin 3 → ℕ) 1 2 = _
  rw [cs2_snoc, cs2_snoc]

theorem colsMono_iff {n : ℕ} (S : Fin n → Fin 3 → ℕ) :
    Monotone (fun j => toLex (fun i => S i j)) ↔ fok (cs S) := by
  obtain ⟨d0, d1⟩ := cs_digits S
  unfold fok
  rw [d0, d1, Fin.monotone_iff_le_succ]
  constructor
  · intro h
    exact ⟨(pair_iff S 0 1).mp (h 0), (pair_iff S 1 2).mp (h 1)⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact (pair_iff S 0 1).mpr h0
    · exact (pair_iff S 1 2).mpr h1

theorem fok_back : ∀ f < 9, ∀ p < 64, fok (fstep f p) → fok f := by
  decide +kernel

theorem rowsMono_snoc {m : ℕ} (S : Fin (m + 1) → Fin 3 → ℕ) (y : Fin 3 → ℕ) :
    Monotone (fun i => toLex ((Fin.snoc S y : Fin (m + 2) → Fin 3 → ℕ) i)) ↔
      Monotone (fun i => toLex (S i)) ∧ toLex (S (Fin.last m)) ≤ toLex y := by
  rw [Fin.monotone_iff_le_succ, Fin.monotone_iff_le_succ, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.succ_castSucc]

theorem cs_zero (S : Fin 0 → Fin 3 → ℕ) : cs S = 0 := by
  have h : ∀ j j' : Fin 3, cs2 S j j' = 0 := by
    intro j j'
    unfold cs2
    rw [if_pos (funext fun i => Fin.elim0 i)]
  have e : cs S = cs2 S 0 1 + 3 * cs2 S 1 2 := rfl
  have h0 := h 0 1
  have h1 := h 1 2
  omega

/-! ### Arrays of pairs of rows -/

/-- The array of sums `B + C` of an array of pairs of rows. -/
def Sm {n : ℕ} (D : Fin n → PRow) : Fin n → Fin 3 → ℕ := fun i => srow (D i)

/-- The number of 1s of the `C` part of an array of pairs of rows. -/
def nOnes {n : ℕ} (D : Fin n → PRow) : ℕ := ones (fun i => (D i).2)

/-- The `C` part has at most two 1s and the array of sums is sorted. -/
def Valid {n : ℕ} (D : Fin n → PRow) : Prop := nOnes D ≤ 2 ∧ Sorted (Sm D)

theorem Sm_snoc {m : ℕ} (D : Fin m → PRow) (x : PRow) :
    Sm (Fin.snoc D x : Fin (m + 1) → PRow) = Fin.snoc (Sm D) (srow x) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [Sm]
  | cast i => simp [Sm]

theorem fin2_val : ∀ v : Fin 2, (if v = 1 then 1 else 0) = v.val := by
  decide

theorem ones_eq {n : ℕ} (C : Fin n → Row) :
    ones C = ∑ i, ((C i 0).val + (C i 1).val + (C i 2).val) := by
  unfold ones
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three]
  simp only [fin2_val]

theorem nOnes_snoc {m : ℕ} (D : Fin m → PRow) (x : PRow) :
    nOnes (Fin.snoc D x : Fin (m + 1) → PRow) = nOnes D + ck (pc x) := by
  obtain ⟨-, -, -, e3⟩ := srow_pc x
  unfold nOnes
  rw [ones_eq, ones_eq, Fin.sum_univ_castSucc, ← e3]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem nOnes_zero (D : Fin 0 → PRow) : nOnes D = 0 := by
  unfold nOnes
  rw [ones_eq]
  exact Finset.sum_eq_zero fun i _ => Fin.elim0 i

theorem cs_Sm_snoc {m : ℕ} (D : Fin m → PRow) (x : PRow) :
    cs (Sm (Fin.snoc D x : Fin (m + 1) → PRow)) = fstep (cs (Sm D)) (pc x) := by
  obtain ⟨e0, e1, e2, -⟩ := srow_pc x
  rw [Sm_snoc, cs_snoc_row, e0, e1, e2]
  rfl

/-- The base 3 code of the last row of the sums (0 for the empty array). -/
def lastsc : {m : ℕ} → (Fin m → PRow) → ℕ
  | 0, _ => 0
  | m + 1, D => scp (pc (D (Fin.last m)))

theorem lastsc_snoc {m : ℕ} (D : Fin m → PRow) (x : PRow) :
    lastsc (Fin.snoc D x : Fin (m + 1) → PRow) = scp (pc x) := by
  show scp (pc ((Fin.snoc D x : Fin (m + 1) → PRow) (Fin.last m))) = _
  rw [Fin.snoc_last]

theorem rows_snoc {m : ℕ} (D : Fin m → PRow) (x : PRow) :
    Monotone (fun i => toLex (Sm (Fin.snoc D x : Fin (m + 1) → PRow) i)) ↔
      Monotone (fun i => toLex (Sm D i)) ∧ lastsc D ≤ scp (pc x) := by
  cases m with
  | zero =>
    constructor
    · intro _
      exact ⟨fun i => Fin.elim0 i, Nat.zero_le _⟩
    · intro _ i j _
      have hij : i = j := Fin.ext (by omega)
      rw [hij]
  | succ m =>
    have hrow : toLex (Sm D (Fin.last m)) ≤ toLex (srow x) ↔
        scp (pc (D (Fin.last m))) ≤ scp (pc x) := by
      show toLex (srow (D (Fin.last m))) ≤ toLex (srow x) ↔ _
      rw [srow_le_iff _ _ (srow_le (D (Fin.last m))) (srow_le x), sc_srow, sc_srow]
    rw [Sm_snoc, rowsMono_snoc, hrow]
    exact Iff.rfl

theorem valid_snoc {m : ℕ} (D : Fin m → PRow) (x : PRow) :
    Valid (Fin.snoc D x : Fin (m + 1) → PRow) ↔
      Valid D ∧ lastsc D ≤ scp (pc x) ∧ fok (fstep (cs (Sm D)) (pc x)) ∧
        nOnes D + ck (pc x) ≤ 2 := by
  have hc := cs_Sm_snoc D x
  have hb : fok (fstep (cs (Sm D)) (pc x)) → fok (cs (Sm D)) :=
    fok_back _ (cs_lt _) _ (pc_lt x)
  have hS : Sorted (Sm (Fin.snoc D x : Fin (m + 1) → PRow)) ↔
      Sorted (Sm D) ∧ lastsc D ≤ scp (pc x) ∧ fok (fstep (cs (Sm D)) (pc x)) := by
    unfold Sorted
    rw [colsMono_iff, colsMono_iff, hc, rows_snoc]
    tauto
  unfold Valid
  rw [hS, nOnes_snoc]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by omega, h2⟩, h3, h4, h1⟩
  · rintro ⟨⟨_, h2⟩, h3, h4, h5⟩
    exact ⟨h5, h2, h3, h4⟩

theorem fok_zero : fok 0 := by
  decide

theorem valid_zero (D : Fin 0 → PRow) : Valid D := by
  unfold Valid Sorted
  refine ⟨le_trans (le_of_eq (nOnes_zero D)) (by norm_num), fun i => Fin.elim0 i, ?_⟩
  rw [colsMono_iff, cs_zero]
  exact fok_zero

/-! ### The automaton -/

/-- The code of a tail: the base 3 code `y` of the last row of the sums, the column state `f`
and the number `k` of 1s used in `C`. -/
def tc (y f k : ℕ) : ℕ := 3 * (9 * y + f) + k

theorem tc_dec (y f k : ℕ) (hf : f < 9) (hk : k ≤ 2) :
    tc y f k / 27 = y ∧ tc y f k / 3 % 9 = f ∧ tc y f k % 3 = k := by
  unfold tc
  omega

/-- The tail of an array of pairs of rows. -/
noncomputable def tl {m : ℕ} (D : Fin m → PRow) : ℕ := tc (lastsc D) (cs (Sm D)) (nOnes D)

theorem tl_snoc {m : ℕ} (D : Fin m → PRow) (x : PRow) :
    tl (Fin.snoc D x : Fin (m + 1) → PRow) =
      tc (scp (pc x)) (fstep (cs (Sm D)) (pc x)) (nOnes D + ck (pc x)) := by
  unfold tl
  rw [lastsc_snoc, cs_Sm_snoc, nOnes_snoc]

theorem tl_zero (D : Fin 0 → PRow) : tl D = 0 := by
  have h : tl D = tc (lastsc D) (cs (Sm D)) (nOnes D) := rfl
  rw [h, cs_zero, nOnes_zero]
  exact rfl

/-- The `B` part of an array of pairs of rows. -/
def P {m : ℕ} (D : Fin m → PRow) : Fin m → Row := fun i => (D i).1

theorem P_snoc {m : ℕ} (D : Fin m → PRow) (x : PRow) :
    P (Fin.snoc D x : Fin (m + 1) → PRow) = Fin.snoc (P D) x.1 := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [P]
  | cast i => simp [P]

/-- The tails of the 331 live states. -/
def TS : List (List ℕ) :=
  [[0],
   [0, 37, 113],
   [36, 64, 112, 149, 353],
   [112, 353],
   [111, 148, 221, 352, 389],
   [353],
   [352, 389],
   [352],
   [351, 388, 464],
   [0, 37, 38, 95, 113],
   [36, 37, 64, 65, 112, 122, 149, 353],
   [94, 112, 122, 176, 335, 353],
   [111, 113, 121, 148, 149, 203, 221, 352, 362, 389],
   [248, 335, 353],
   [284, 352, 362, 389],
   [334, 352, 362, 419],
   [351, 356, 361, 388, 389, 446, 464],
   [37, 94, 95, 122, 248, 335],
   [36, 64, 65, 113, 121, 122, 149, 284, 362],
   [93, 94, 113, 121, 122, 175, 176, 203, 334, 335, 362, 419],
   [112, 120, 121, 148, 149, 202, 203, 230, 356, 361, 362, 389, 446],
   [247, 257, 284, 334, 335, 362, 491],
   [283, 284, 311, 356, 361, 362, 389, 527],
   [333, 334, 338, 356, 361, 362, 418, 419, 446, 659],
   [353, 355, 360, 361, 365, 388, 389, 392, 445, 446, 473, 599, 686],
   [248],
   [113, 284],
   [113],
   [112, 149, 356],
   [247, 284, 491],
   [283, 311, 356, 527],
   [356],
   [353, 355, 392, 599],
   [113, 247, 257, 284],
   [112, 149, 283, 284, 311, 356],
   [112, 176, 338, 356],
   [111, 148, 149, 203, 221, 353, 355, 365, 392],
   [246, 248, 256, 283, 284, 338, 356, 490, 500, 527],
   [282, 283, 284, 310, 311, 353, 355, 365, 392, 526, 527, 554, 599],
   [337, 353, 355, 365, 419, 581, 599],
   [352, 354, 356, 364, 389, 391, 392, 446, 464, 598, 608, 635],
   [352, 419],
   [351, 388, 389, 446, 464],
   [36, 37, 38, 64, 65, 112, 122, 149, 353],
   [94, 95, 112, 122, 176, 335, 353],
   [111, 113, 121, 122, 148, 149, 203, 221, 352, 362, 389],
   [248, 257, 335, 353],
   [334, 335, 338, 352, 362, 419],
   [351, 356, 361, 362, 365, 388, 389, 446, 464],
   [37, 38, 94, 95, 122, 248, 335],
   [36, 37, 64, 65, 113, 121, 122, 149, 284, 362],
   [93, 94, 95, 113, 121, 122, 175, 176, 203, 334, 335, 362, 419],
   [112, 120, 121, 122, 148, 149, 202, 203, 230, 356, 361, 362, 389, 446],
   [333, 334, 335, 338, 356, 361, 362, 418, 419, 446, 659],
   [353, 355, 360, 361, 362, 365, 388, 389, 392, 445, 446, 473, 599, 686],
   [95, 248, 257],
   [113, 122, 284],
   [94, 113, 122, 176, 338],
   [112, 121, 122, 149, 203, 356, 365],
   [247, 256, 257, 284, 338, 491, 500],
   [283, 284, 311, 356, 365, 527],
   [335, 337, 338, 356, 365, 419, 581],
   [353, 355, 362, 364, 365, 392, 446, 599, 608],
   [112, 122, 149, 283, 284, 311, 356],
   [112, 122, 176, 338, 356],
   [111, 113, 121, 148, 149, 203, 221, 353, 355, 365, 392],
   [246, 248, 256, 257, 283, 284, 338, 356, 490, 500, 527],
   [337, 338, 353, 355, 365, 419, 581, 599],
   [352, 354, 356, 362, 364, 365, 389, 391, 392, 446, 464, 598, 608, 635],
   [284],
   [335],
   [353, 356, 362],
   [284, 353],
   [338, 353],
   [352, 362, 365, 389],
   [353, 362],
   [334, 353, 362, 419],
   [352, 361, 362, 389, 446],
   [352, 362, 389],
   [352, 362, 419],
   [38, 95, 257],
   [37, 65, 122, 284],
   [94, 95, 122, 176, 335, 338],
   [121, 122, 149, 203, 362, 365],
   [248, 256, 257, 284, 335, 338, 500],
   [283, 284, 311, 362, 365, 527],
   [334, 335, 337, 338, 362, 365, 419, 581],
   [356, 361, 362, 364, 365, 389, 392, 446, 608],
   [37, 94, 95, 122, 257, 335],
   [36, 64, 65, 121, 122, 149, 284, 362],
   [93, 94, 95, 121, 122, 175, 176, 203, 334, 335, 338, 362, 419],
   [113, 120, 121, 122, 148, 149, 202, 203, 230, 361, 362, 365, 389, 446],
   [248, 256, 257, 284, 334, 335, 338, 362, 500],
   [283, 284, 311, 361, 362, 365, 389, 527],
   [333, 334, 335, 337, 338, 361, 362, 365, 418, 419, 446, 581, 659],
   [356, 360, 361, 362, 364, 365, 388, 389, 392, 445, 446, 473, 608, 686],
   [94, 95, 122, 256, 257, 284, 338],
   [121, 122, 149, 283, 284, 311, 365],
   [93, 94, 121, 122, 175, 176, 203, 335, 337, 338, 365, 419],
   [113, 120, 121, 122, 148, 149, 202, 203, 230, 362, 364, 365, 392, 446],
   [248, 255, 256, 257, 283, 284, 335, 337, 338, 365, 499, 500, 527, 581],
   [282, 283, 284, 310, 311, 362, 364, 365, 392, 526, 527, 554, 608],
   [334, 335, 336, 337, 338, 362, 364, 365, 418, 419, 446, 580, 581, 608, 662],
   [356, 361, 362, 363, 364, 365, 389, 391, 392, 445, 446, 473, 607, 608, 635, 689],
   [122, 248, 256, 257, 284, 338],
   [113, 121, 122, 149, 283, 284, 311, 365],
   [113, 121, 122, 175, 176, 203, 337, 338, 365, 419],
   [112, 120, 121, 148, 149, 202, 203, 230, 356, 362, 364, 365, 392, 446],
   [247, 255, 256, 257, 283, 284, 337, 338, 365, 491, 499, 500, 527, 581],
   [282, 283, 284, 310, 311, 356, 362, 364, 365, 392, 526, 527, 554, 608],
   [336, 337, 338, 356, 362, 364, 365, 418, 419, 446, 580, 581, 608, 662],
   [355, 356, 361, 362, 363, 364, 365, 389, 391, 392, 445, 446, 473, 599, 607, 608, 635, 689],
   [356, 362],
   [247, 257, 284, 335, 491],
   [283, 284, 311, 356, 362, 527],
   [334, 335, 338, 356, 362, 419],
   [355, 361, 362, 365, 389, 392, 446, 599],
   [338],
   [362, 365],
   [284, 338, 500],
   [337, 338, 362, 365, 419, 581],
   [362],
   [334, 335, 362, 419],
   [361, 362, 389, 446],
   [334, 335, 362, 500],
   [361, 362, 389, 527],
   [333, 334, 338, 361, 362, 418, 419, 446, 581, 659],
   [356, 360, 361, 362, 365, 388, 389, 445, 446, 473, 608, 686],
   [362, 419],
   [356, 361, 362, 389, 446],
   [362, 491, 500],
   [356, 361, 362, 389, 527],
   [356, 361, 362, 418, 419, 446, 581, 659],
   [353, 355, 360, 361, 365, 388, 389, 392, 445, 446, 473, 599, 608, 686],
   [356, 365],
   [247, 257, 284, 491],
   [283, 284, 311, 356, 527],
   [338, 356],
   [355, 356, 365, 392, 599],
   [355, 365, 392, 599],
   [365],
   [283, 311, 365, 527],
   [337, 338, 365, 419, 581],
   [356, 364, 365, 392, 446, 608],
   [491],
   [356, 527],
   [113, 356],
   [247, 248, 257, 284, 491],
   [113, 338],
   [112, 149, 356, 365],
   [247, 257, 284, 338, 491, 500],
   [337, 338, 356, 365, 419, 581],
   [355, 356, 364, 365, 392, 446, 599, 608],
   [111, 148, 149, 203, 221, 355, 356, 365, 392],
   [246, 248, 256, 257, 283, 284, 338, 356, 490, 491, 500, 527],
   [282, 283, 284, 310, 311, 355, 356, 365, 392, 526, 527, 554, 599],
   [337, 338, 355, 356, 365, 419, 581, 599],
   [353, 354, 355, 356, 364, 365, 391, 392, 446, 464, 598, 599, 608, 635],
   [247, 257, 284],
   [283, 284, 311, 356],
   [355, 365, 392],
   [246, 248, 256, 283, 284, 338, 356, 490, 491, 500, 527],
   [282, 283, 284, 310, 311, 355, 365, 392, 526, 527, 554, 599],
   [337, 338, 355, 365, 419, 581, 599],
   [354, 356, 364, 365, 391, 392, 446, 464, 598, 599, 608, 635],
   [284, 338],
   [283, 284, 311, 365],
   [337, 338, 365, 419],
   [356, 364, 365, 392, 446],
   [283, 284, 337, 338, 365, 491, 499, 500, 527, 581],
   [282, 283, 284, 310, 311, 356, 364, 365, 392, 526, 527, 554, 608],
   [336, 337, 338, 356, 364, 365, 418, 419, 446, 580, 581, 608, 662],
   [353, 355, 363, 364, 365, 391, 392, 445, 446, 473, 599, 607, 608, 635, 689],
   [338, 491, 500],
   [356, 365, 527],
   [337, 356, 365, 419, 581],
   [353, 355, 364, 365, 392, 446, 599, 608],
   [353, 355, 365, 392],
   [356, 490, 500, 527],
   [353, 355, 365, 392, 526, 527, 554, 599],
   [353, 355, 365, 419, 581, 599],
   [352, 354, 356, 364, 389, 391, 392, 446, 464, 598, 599, 608, 635],
   [36, 37, 38, 64, 65, 113, 121, 122, 149, 284, 362],
   [94, 95, 113, 122, 176, 338],
   [111, 113, 121, 122, 148, 149, 203, 221, 353, 355, 365, 392],
   [248, 257],
   [335, 338],
   [353, 356, 362, 365],
   [334, 335, 338, 353, 362, 419],
   [352, 361, 362, 365, 389, 446],
   [37, 38, 65, 122, 284],
   [37, 38, 94, 95, 122, 257, 335],
   [36, 37, 64, 65, 121, 122, 149, 284, 362],
   [93, 94, 95, 121, 122, 175, 176, 203, 335, 337, 338, 365, 419],
   [112, 120, 121, 122, 148, 149, 202, 203, 230, 356, 362, 364, 365, 392, 446],
   [333, 334, 335, 338, 361, 362, 418, 419, 446, 581, 659],
   [353, 355, 360, 361, 362, 365, 388, 389, 392, 445, 446, 473, 599, 608, 686],
   [95],
   [122],
   [113, 122],
   [95, 257],
   [122, 284],
   [94, 122, 176, 338],
   [113, 121, 122, 149, 203, 365],
   [248, 256, 257, 284, 338, 500],
   [283, 284, 311, 365, 527],
   [113, 122, 176, 338],
   [355, 364, 365, 392, 446, 599, 608],
   [338, 500],
   [365, 527],
   [335, 337, 338, 365, 419, 581],
   [356, 362, 364, 365, 392, 446, 608],
   [491, 500],
   [356, 365, 419, 581],
   [112, 122, 149, 356, 365],
   [112, 122, 149, 356],
   [111, 113, 121, 148, 149, 203, 221, 355, 356, 365, 392],
   [352, 354, 356, 362, 364, 365, 389, 391, 392, 446, 464, 598, 599, 608, 635],
   [353, 365],
   [334, 362, 419],
   [353, 361, 362, 389, 446],
   [353, 362, 419],
   [38],
   [257],
   [38, 95],
   [37, 65, 122],
   [94, 95, 122, 176, 335],
   [121, 122, 149, 203, 362],
   [257, 335],
   [284, 362],
   [334, 335, 338, 362, 419],
   [361, 362, 365, 389, 446],
   [94, 95, 122, 176, 338],
   [121, 122, 149, 203, 365],
   [256, 257, 284, 338, 500],
   [362, 364, 365, 392, 446, 608],
   [122, 176, 338],
   [335, 338, 500],
   [362, 365, 527],
   [361, 362, 364, 365, 389, 392, 446, 608],
   [500],
   [362, 365, 419, 581],
   [256, 257, 284, 335, 338, 500],
   [120, 121, 122, 148, 149, 202, 203, 230, 361, 362, 365, 389, 446],
   [256, 257, 284, 334, 335, 338, 362, 500],
   [360, 361, 362, 364, 365, 388, 389, 392, 445, 446, 473, 608, 686],
   [120, 121, 122, 148, 149, 202, 203, 230, 362, 364, 365, 392, 446],
   [255, 256, 257, 283, 284, 335, 337, 338, 365, 499, 500, 527, 581],
   [361, 362, 363, 364, 365, 389, 391, 392, 445, 446, 473, 607, 608, 635, 689],
   [122, 256, 257, 284, 338],
   [121, 122, 175, 176, 203, 337, 338, 365, 419],
   [248, 255, 256, 257, 283, 284, 337, 338, 365, 499, 500, 527, 581],
   [336, 337, 338, 362, 364, 365, 418, 419, 446, 580, 581, 608, 662],
   [334, 335, 338, 362, 500],
   [361, 362, 365, 389, 527],
   [362, 500],
   [361, 362, 365, 418, 419, 446, 581, 659],
   [364, 365, 392, 446, 608],
   [93, 94, 121, 122, 175, 176, 203, 337, 338, 365, 419],
   [120, 121, 122, 148, 149, 202, 203, 230, 364, 365, 392, 446],
   [255, 256, 257, 283, 284, 337, 338, 365, 499, 500, 527, 581],
   [282, 283, 284, 310, 311, 364, 365, 392, 526, 527, 554, 608],
   [335, 336, 337, 338, 364, 365, 418, 419, 446, 580, 581, 608, 662],
   [362, 363, 364, 365, 391, 392, 445, 446, 473, 607, 608, 635, 689],
   [113, 120, 121, 122, 148, 149, 202, 203, 230, 364, 365, 392, 446],
   [336, 337, 338, 364, 365, 418, 419, 446, 580, 581, 608, 662],
   [356, 362, 363, 364, 365, 391, 392, 445, 446, 473, 607, 608, 635, 689],
   [256, 257, 284, 338],
   [364, 365, 392, 446],
   [283, 284, 337, 338, 365, 499, 500, 527, 581],
   [335, 337, 338, 365, 419],
   [362, 364, 365, 392, 446],
   [335, 337, 338, 365, 499, 500, 527, 581],
   [362, 364, 365, 392, 526, 527, 554, 608],
   [365, 419],
   [365, 499, 500, 527, 581],
   [362, 364, 365, 418, 419, 446, 580, 581, 608, 662],
   [122, 365],
   [112, 120, 121, 148, 149, 202, 203, 230, 356, 364, 365, 392, 446],
   [355, 356, 362, 363, 364, 365, 391, 392, 445, 446, 473, 599, 607, 608, 635, 689],
   [248, 256, 257, 284, 338],
   [355, 363, 364, 365, 391, 392, 445, 446, 473, 599, 607, 608, 635, 689],
   [337, 338, 365, 499, 500, 527, 581],
   [364, 365, 392, 526, 527, 554, 608],
   [356, 362, 364, 365, 392, 446],
   [365, 491, 499, 500, 527, 581],
   [356, 362, 364, 365, 392, 526, 527, 554, 608],
   [356, 362, 364, 365, 418, 419, 446, 580, 581, 608, 662],
   [335, 338, 356],
   [355, 362, 365, 392, 599],
   [356, 361, 362, 365, 389, 446],
   [356, 362, 527],
   [356, 362, 419],
   [360, 361, 362, 365, 388, 389, 445, 446, 473, 608, 686],
   [361, 362, 418, 419, 446, 581, 659],
   [362, 527],
   [362, 419, 581],
   [356, 361, 362, 389, 446, 608],
   [365, 419, 581],
   [354, 355, 356, 364, 365, 391, 392, 446, 464, 598, 599, 608, 635],
   [355, 356, 363, 364, 365, 391, 392, 445, 446, 473, 599, 607, 608, 635, 689],
   [355, 356, 365, 392],
   [356, 490, 491, 500, 527],
   [355, 356, 365, 392, 526, 527, 554, 599],
   [355, 356, 365, 419, 581, 599],
   [355, 365, 392, 526, 527, 554, 599],
   [355, 365, 419, 581, 599],
   [356, 363, 364, 365, 391, 392, 445, 446, 473, 607, 608, 635, 689],
   [356, 364, 365, 392, 526, 527, 554, 608],
   [356, 364, 365, 418, 419, 446, 580, 581, 608, 662],
   [337, 365, 419, 581],
   [353, 355, 365, 392, 599],
   [527],
   [356, 599],
   [356, 581],
   [353, 355, 365, 392, 599, 608],
   [36, 37, 38, 64, 65, 121, 122, 149, 284, 362],
   [111, 113, 121, 122, 148, 149, 203, 221, 355, 356, 365, 392],
   [353, 361, 362, 365, 389, 446],
   [37, 38, 65, 122],
   [93, 94, 95, 121, 122, 175, 176, 203, 337, 338, 365, 419],
   [112, 120, 121, 122, 148, 149, 202, 203, 230, 356, 364, 365, 392, 446],
   [361, 362, 365, 389, 446, 608],
   [363, 364, 365, 391, 392, 445, 446, 473, 607, 608, 635, 689],
   [364, 365, 418, 419, 446, 580, 581, 608, 662],
   [581],
   [365, 608],
   [356, 362, 365],
   [361, 362, 389, 446, 608],
   [355, 356, 365, 392, 599, 608],
   [355, 365, 392, 599, 608]]

/-- The tails of the state `s` (none for the dead state 331). -/
def tails (s : ℕ) : List ℕ := if s < 331 then TS.getD s [] else []

/-- The transitions of the 331 live states on the letters 0..7. -/
def TT : List (List ℕ) :=
  [[1, 2, 3, 4, 5, 6, 7, 8],
   [9, 10, 11, 12, 13, 14, 15, 16],
   [17, 18, 19, 20, 21, 22, 23, 24],
   [25, 26, 27, 28, 29, 30, 31, 32],
   [33, 34, 35, 36, 37, 38, 39, 40],
   [331, 331, 331, 331, 331, 331, 331, 5],
   [331, 331, 331, 5, 331, 5, 5, 6],
   [331, 331, 331, 5, 331, 5, 5, 6],
   [331, 5, 5, 6, 5, 6, 41, 42],
   [9, 43, 44, 45, 46, 14, 47, 48],
   [49, 50, 51, 52, 21, 22, 53, 54],
   [55, 56, 57, 58, 59, 60, 61, 62],
   [33, 63, 64, 65, 66, 38, 67, 68],
   [331, 331, 331, 331, 25, 69, 70, 71],
   [331, 331, 331, 5, 331, 72, 73, 74],
   [331, 331, 70, 75, 70, 75, 76, 77],
   [331, 5, 5, 78, 5, 78, 79, 16],
   [80, 81, 82, 83, 84, 85, 86, 87],
   [88, 89, 90, 91, 92, 93, 94, 95],
   [96, 97, 98, 99, 100, 101, 102, 103],
   [104, 105, 106, 107, 108, 109, 110, 111],
   [25, 69, 70, 112, 113, 114, 115, 116],
   [331, 69, 117, 118, 119, 85, 120, 87],
   [70, 121, 122, 123, 124, 125, 126, 127],
   [331, 121, 128, 129, 130, 131, 132, 133],
   [331, 331, 331, 331, 25, 69, 331, 31],
   [331, 331, 331, 27, 25, 69, 117, 134],
   [331, 331, 331, 27, 25, 69, 331, 31],
   [25, 26, 27, 28, 135, 136, 137, 138],
   [25, 69, 331, 31, 29, 136, 137, 139],
   [331, 69, 117, 140, 119, 141, 142, 143],
   [331, 331, 331, 331, 331, 331, 331, 31],
   [331, 331, 331, 31, 144, 145, 31, 32],
   [25, 69, 331, 146, 147, 136, 137, 138],
   [25, 26, 148, 149, 150, 60, 151, 152],
   [25, 26, 27, 28, 135, 136, 137, 138],
   [33, 34, 35, 153, 154, 155, 156, 157],
   [158, 159, 137, 160, 161, 162, 163, 164],
   [165, 166, 167, 168, 169, 170, 171, 172],
   [331, 331, 117, 134, 173, 174, 175, 176],
   [331, 31, 31, 177, 178, 179, 180, 181],
   [331, 331, 331, 5, 331, 5, 5, 6],
   [331, 5, 5, 6, 5, 6, 41, 42],
   [49, 182, 51, 52, 21, 22, 53, 54],
   [55, 56, 183, 58, 59, 60, 61, 62],
   [33, 63, 64, 184, 66, 38, 67, 68],
   [331, 331, 331, 331, 185, 69, 186, 187],
   [331, 331, 70, 75, 70, 75, 188, 189],
   [331, 5, 5, 78, 5, 78, 79, 48],
   [80, 190, 82, 83, 84, 85, 86, 87],
   [191, 192, 90, 91, 92, 93, 94, 95],
   [96, 97, 193, 99, 100, 101, 102, 103],
   [104, 105, 106, 194, 108, 109, 110, 111],
   [70, 121, 122, 123, 124, 125, 195, 127],
   [331, 121, 128, 129, 130, 131, 132, 196],
   [331, 331, 197, 198, 185, 69, 117, 134],
   [331, 331, 331, 199, 185, 69, 117, 134],
   [200, 201, 202, 203, 204, 205, 142, 143],
   [185, 56, 206, 58, 59, 60, 151, 152],
   [185, 69, 117, 134, 59, 60, 151, 207],
   [331, 69, 117, 140, 119, 205, 142, 143],
   [331, 331, 117, 140, 208, 209, 210, 211],
   [331, 331, 331, 134, 212, 174, 213, 62],
   [25, 26, 148, 214, 150, 60, 151, 152],
   [25, 26, 27, 215, 135, 136, 137, 138],
   [33, 63, 64, 216, 154, 155, 156, 157],
   [158, 159, 137, 160, 154, 162, 163, 164],
   [331, 331, 117, 134, 173, 174, 151, 176],
   [331, 31, 31, 177, 178, 179, 180, 217],
   [331, 331, 331, 331, 331, 69, 117, 140],
   [331, 331, 331, 331, 331, 331, 70, 121],
   [331, 331, 331, 331, 331, 331, 331, 71],
   [331, 331, 331, 331, 331, 69, 117, 218],
   [331, 331, 331, 331, 331, 331, 117, 218],
   [331, 331, 331, 5, 331, 5, 5, 74],
   [331, 331, 331, 331, 331, 331, 331, 75],
   [331, 331, 70, 121, 70, 121, 219, 220],
   [331, 331, 331, 75, 331, 75, 221, 77],
   [331, 331, 331, 5, 331, 5, 5, 78],
   [331, 331, 331, 5, 331, 5, 5, 78],
   [331, 222, 197, 198, 223, 69, 186, 118],
   [224, 225, 226, 227, 228, 229, 230, 231],
   [200, 201, 232, 233, 234, 205, 210, 235],
   [223, 201, 236, 233, 234, 205, 142, 235],
   [223, 69, 117, 140, 204, 205, 210, 211],
   [331, 69, 117, 140, 119, 205, 142, 235],
   [331, 331, 186, 118, 237, 238, 86, 239],
   [331, 331, 331, 118, 240, 238, 241, 87],
   [80, 81, 82, 83, 242, 85, 86, 239],
   [88, 89, 90, 243, 244, 93, 94, 245],
   [96, 97, 193, 246, 247, 101, 102, 248],
   [249, 97, 250, 99, 251, 101, 252, 103],
   [223, 69, 186, 118, 84, 85, 86, 87],
   [331, 69, 117, 118, 119, 85, 120, 239],
   [70, 121, 230, 231, 253, 254, 94, 245],
   [331, 121, 128, 231, 255, 254, 256, 95],
   [200, 201, 232, 233, 234, 205, 142, 257],
   [223, 201, 236, 233, 234, 205, 142, 257],
   [96, 97, 258, 259, 260, 261, 262, 263],
   [249, 97, 250, 264, 251, 261, 265, 266],
   [267, 166, 167, 268, 251, 261, 262, 266],
   [165, 166, 167, 268, 269, 261, 265, 263],
   [117, 140, 270, 271, 272, 273, 102, 248],
   [331, 140, 274, 271, 275, 273, 276, 103],
   [223, 69, 117, 277, 204, 205, 142, 143],
   [223, 201, 236, 203, 204, 205, 142, 143],
   [223, 201, 236, 203, 204, 205, 142, 143],
   [104, 105, 106, 278, 108, 170, 171, 279],
   [280, 166, 167, 168, 108, 170, 171, 281],
   [165, 166, 167, 268, 269, 261, 265, 266],
   [117, 140, 167, 268, 282, 283, 265, 266],
   [331, 140, 274, 284, 285, 286, 287, 111],
   [331, 331, 331, 331, 331, 331, 331, 112],
   [25, 69, 331, 31, 135, 136, 288, 289],
   [331, 69, 117, 140, 119, 205, 142, 211],
   [331, 331, 70, 121, 70, 121, 230, 290],
   [331, 331, 331, 112, 144, 291, 292, 116],
   [331, 331, 331, 331, 331, 331, 117, 140],
   [331, 331, 331, 331, 331, 331, 331, 118],
   [331, 331, 331, 331, 331, 69, 117, 140],
   [331, 331, 117, 140, 208, 209, 142, 235],
   [331, 331, 331, 331, 331, 331, 331, 121],
   [331, 331, 70, 121, 70, 121, 122, 123],
   [331, 331, 331, 121, 331, 121, 128, 123],
   [331, 331, 70, 121, 70, 121, 122, 123],
   [331, 331, 331, 121, 331, 121, 128, 123],
   [70, 121, 122, 123, 124, 125, 126, 293],
   [331, 121, 128, 123, 255, 125, 294, 127],
   [331, 331, 331, 331, 331, 331, 331, 121],
   [331, 331, 331, 121, 331, 121, 128, 129],
   [331, 331, 331, 331, 331, 331, 331, 121],
   [331, 331, 331, 121, 331, 121, 128, 129],
   [331, 331, 331, 121, 240, 295, 296, 297],
   [331, 121, 128, 129, 130, 131, 132, 133],
   [331, 331, 331, 331, 331, 331, 331, 134],
   [25, 69, 331, 31, 135, 136, 137, 139],
   [331, 69, 117, 140, 119, 205, 142, 143],
   [331, 331, 331, 331, 331, 331, 117, 134],
   [331, 331, 331, 31, 144, 145, 31, 138],
   [331, 331, 331, 31, 144, 145, 31, 139],
   [331, 331, 331, 331, 331, 331, 331, 140],
   [331, 69, 117, 140, 119, 141, 142, 257],
   [331, 331, 117, 140, 208, 209, 142, 257],
   [331, 331, 331, 140, 240, 209, 298, 143],
   [331, 331, 331, 331, 331, 331, 331, 331],
   [331, 331, 331, 331, 331, 331, 331, 31],
   [331, 331, 331, 27, 25, 69, 331, 31],
   [25, 69, 331, 31, 147, 136, 137, 138],
   [331, 331, 331, 27, 25, 69, 117, 134],
   [25, 26, 27, 28, 135, 136, 137, 138],
   [25, 69, 331, 31, 135, 136, 137, 139],
   [331, 331, 117, 140, 208, 209, 142, 143],
   [331, 331, 331, 134, 212, 174, 213, 152],
   [33, 34, 35, 153, 154, 155, 156, 299],
   [158, 159, 137, 160, 154, 162, 163, 164],
   [165, 166, 167, 168, 169, 170, 171, 300],
   [331, 331, 117, 134, 173, 174, 151, 152],
   [331, 31, 31, 301, 302, 303, 304, 157],
   [25, 69, 331, 31, 135, 136, 137, 139],
   [331, 69, 117, 140, 119, 205, 142, 143],
   [331, 331, 331, 31, 144, 145, 31, 139],
   [158, 159, 137, 160, 161, 162, 163, 164],
   [165, 166, 167, 168, 169, 170, 171, 281],
   [331, 331, 117, 134, 173, 174, 151, 207],
   [331, 31, 31, 160, 178, 305, 306, 164],
   [331, 331, 331, 331, 331, 69, 117, 140],
   [331, 69, 117, 140, 119, 205, 142, 257],
   [331, 331, 117, 140, 208, 209, 142, 257],
   [331, 331, 331, 140, 240, 209, 298, 143],
   [331, 69, 117, 140, 119, 205, 142, 257],
   [165, 166, 167, 268, 269, 261, 265, 307],
   [117, 140, 167, 268, 282, 283, 265, 307],
   [331, 140, 274, 168, 285, 308, 309, 172],
   [331, 331, 331, 331, 331, 331, 117, 140],
   [331, 331, 331, 331, 331, 331, 331, 134],
   [331, 331, 117, 140, 208, 209, 310, 143],
   [331, 331, 331, 134, 212, 174, 213, 176],
   [331, 331, 331, 31, 144, 145, 31, 311],
   [331, 331, 331, 331, 144, 312, 331, 313],
   [331, 331, 331, 31, 144, 145, 314, 315],
   [331, 331, 331, 31, 144, 145, 31, 311],
   [331, 31, 31, 177, 178, 179, 180, 181],
   [191, 316, 90, 91, 92, 93, 94, 95],
   [200, 201, 232, 203, 204, 205, 142, 143],
   [33, 63, 64, 317, 154, 155, 156, 157],
   [331, 331, 331, 331, 185, 69, 117, 134],
   [331, 331, 331, 331, 331, 331, 186, 118],
   [331, 331, 331, 331, 331, 331, 331, 187],
   [331, 331, 70, 121, 70, 121, 230, 318],
   [331, 331, 331, 75, 331, 75, 221, 189],
   [224, 319, 226, 227, 228, 229, 230, 231],
   [80, 190, 82, 83, 242, 85, 86, 239],
   [191, 192, 90, 243, 244, 93, 94, 245],
   [96, 97, 320, 259, 260, 261, 262, 263],
   [104, 105, 106, 321, 108, 170, 171, 279],
   [70, 121, 122, 123, 124, 125, 195, 293],
   [331, 121, 128, 129, 130, 131, 132, 196],
   [331, 331, 197, 198, 223, 69, 117, 140],
   [331, 331, 331, 198, 223, 69, 117, 140],
   [331, 331, 331, 199, 185, 69, 117, 134],
   [331, 331, 197, 198, 223, 69, 117, 140],
   [331, 331, 331, 198, 223, 69, 117, 140],
   [200, 201, 202, 233, 234, 205, 142, 257],
   [223, 201, 236, 203, 204, 205, 142, 143],
   [223, 69, 117, 140, 204, 205, 142, 143],
   [331, 69, 117, 140, 119, 205, 142, 257],
   [331, 331, 331, 199, 185, 69, 117, 134],
   [331, 331, 331, 134, 212, 174, 213, 207],
   [331, 331, 331, 331, 331, 331, 117, 140],
   [331, 331, 331, 331, 331, 331, 331, 140],
   [331, 331, 117, 140, 208, 209, 210, 235],
   [331, 331, 331, 140, 240, 209, 298, 211],
   [331, 331, 331, 331, 331, 331, 331, 331],
   [331, 331, 331, 331, 331, 331, 331, 134],
   [25, 26, 27, 215, 135, 136, 137, 138],
   [25, 26, 27, 215, 135, 136, 137, 138],
   [33, 63, 64, 216, 154, 155, 156, 299],
   [331, 31, 31, 177, 178, 179, 180, 217],
   [331, 331, 331, 331, 331, 331, 331, 218],
   [331, 331, 70, 121, 70, 121, 219, 123],
   [331, 331, 331, 121, 331, 121, 128, 220],
   [331, 331, 331, 331, 331, 331, 331, 75],
   [331, 222, 197, 198, 331, 331, 70, 121],
   [331, 331, 331, 331, 223, 69, 117, 140],
   [331, 222, 197, 198, 223, 69, 186, 118],
   [224, 225, 226, 227, 228, 229, 230, 231],
   [200, 201, 232, 233, 234, 205, 210, 235],
   [223, 201, 236, 233, 234, 205, 142, 235],
   [331, 331, 331, 331, 223, 69, 186, 118],
   [331, 331, 331, 331, 331, 69, 117, 118],
   [331, 331, 70, 121, 70, 121, 230, 231],
   [331, 331, 331, 121, 331, 121, 128, 231],
   [200, 201, 232, 233, 234, 205, 142, 257],
   [223, 201, 236, 233, 234, 205, 142, 257],
   [223, 69, 117, 140, 234, 205, 142, 257],
   [331, 331, 331, 140, 240, 209, 298, 235],
   [331, 331, 331, 198, 223, 69, 117, 140],
   [331, 331, 331, 331, 331, 331, 186, 118],
   [331, 331, 331, 331, 331, 331, 331, 118],
   [331, 331, 331, 118, 240, 238, 241, 239],
   [331, 331, 331, 331, 331, 331, 331, 331],
   [331, 331, 331, 331, 331, 331, 331, 118],
   [223, 69, 117, 140, 234, 205, 210, 235],
   [249, 97, 250, 246, 260, 101, 252, 248],
   [223, 69, 186, 118, 242, 85, 86, 239],
   [331, 121, 128, 231, 255, 254, 256, 245],
   [249, 97, 250, 259, 260, 261, 265, 263],
   [267, 166, 167, 268, 260, 261, 262, 263],
   [331, 140, 274, 271, 275, 273, 276, 248],
   [223, 69, 117, 277, 234, 205, 142, 257],
   [223, 201, 236, 233, 234, 205, 142, 257],
   [267, 166, 167, 268, 251, 261, 265, 307],
   [117, 140, 167, 268, 282, 283, 265, 263],
   [331, 331, 70, 121, 70, 121, 230, 231],
   [331, 331, 331, 121, 331, 121, 128, 231],
   [331, 331, 331, 331, 331, 331, 331, 121],
   [331, 331, 331, 121, 240, 295, 296, 322],
   [331, 331, 331, 140, 240, 209, 298, 257],
   [96, 97, 258, 259, 260, 261, 265, 323],
   [249, 97, 250, 259, 260, 261, 265, 323],
   [267, 166, 167, 268, 260, 261, 265, 323],
   [165, 166, 167, 268, 269, 261, 265, 323],
   [117, 140, 167, 268, 282, 283, 262, 263],
   [331, 140, 274, 268, 275, 283, 324, 263],
   [249, 97, 250, 264, 251, 261, 265, 307],
   [117, 140, 167, 268, 282, 283, 265, 323],
   [331, 140, 274, 268, 275, 283, 324, 266],
   [223, 69, 117, 140, 234, 205, 142, 257],
   [331, 331, 331, 140, 240, 209, 298, 257],
   [331, 69, 117, 140, 119, 205, 142, 257],
   [331, 331, 117, 140, 208, 209, 210, 235],
   [331, 331, 331, 140, 240, 209, 298, 235],
   [331, 331, 117, 140, 208, 209, 210, 235],
   [331, 331, 331, 140, 240, 209, 298, 235],
   [331, 331, 331, 331, 331, 331, 331, 140],
   [331, 331, 331, 331, 240, 312, 325, 326],
   [331, 331, 331, 140, 240, 209, 298, 235],
   [331, 331, 331, 198, 223, 69, 117, 140],
   [104, 105, 106, 278, 108, 170, 171, 300],
   [331, 140, 274, 168, 285, 308, 309, 279],
   [223, 69, 117, 140, 204, 205, 142, 143],
   [331, 140, 274, 168, 285, 308, 309, 281],
   [331, 331, 117, 140, 208, 209, 142, 257],
   [331, 331, 331, 140, 240, 209, 298, 257],
   [331, 331, 331, 140, 240, 209, 298, 211],
   [331, 331, 331, 331, 240, 312, 325, 326],
   [331, 331, 331, 140, 240, 209, 298, 211],
   [331, 331, 331, 140, 240, 209, 298, 211],
   [331, 331, 331, 331, 331, 331, 186, 327],
   [331, 331, 331, 31, 144, 145, 31, 289],
   [331, 331, 331, 121, 331, 121, 128, 290],
   [331, 331, 331, 331, 331, 331, 331, 112],
   [331, 331, 331, 331, 331, 331, 331, 112],
   [331, 121, 128, 123, 255, 125, 294, 293],
   [331, 331, 331, 121, 240, 295, 296, 328],
   [331, 331, 331, 331, 331, 331, 331, 121],
   [331, 331, 331, 331, 331, 331, 331, 121],
   [331, 331, 331, 121, 331, 121, 128, 129],
   [331, 331, 331, 331, 331, 331, 331, 140],
   [331, 31, 31, 301, 302, 303, 304, 299],
   [331, 140, 274, 168, 285, 308, 309, 300],
   [331, 331, 331, 31, 144, 145, 31, 138],
   [331, 331, 331, 331, 144, 312, 331, 313],
   [331, 331, 331, 31, 144, 145, 314, 329],
   [331, 331, 331, 31, 144, 145, 31, 138],
   [331, 331, 331, 31, 144, 145, 314, 330],
   [331, 331, 331, 31, 144, 145, 31, 139],
   [331, 140, 274, 268, 275, 283, 324, 307],
   [331, 331, 331, 140, 240, 209, 298, 143],
   [331, 331, 331, 140, 240, 209, 298, 143],
   [331, 331, 117, 140, 208, 209, 310, 257],
   [331, 331, 331, 31, 144, 145, 31, 311],
   [331, 331, 331, 331, 331, 331, 331, 331],
   [331, 331, 331, 331, 331, 331, 331, 31],
   [331, 331, 331, 331, 331, 331, 331, 31],
   [331, 331, 331, 31, 144, 145, 31, 311],
   [191, 316, 90, 243, 244, 93, 94, 245],
   [33, 63, 64, 317, 154, 155, 156, 299],
   [331, 331, 331, 121, 331, 121, 128, 318],
   [224, 319, 226, 227, 228, 229, 230, 231],
   [96, 97, 320, 259, 260, 261, 265, 323],
   [104, 105, 106, 321, 108, 170, 171, 300],
   [331, 331, 331, 121, 331, 121, 128, 231],
   [331, 140, 274, 268, 275, 283, 324, 323],
   [331, 331, 331, 140, 240, 209, 298, 257],
   [331, 331, 331, 331, 331, 331, 331, 331],
   [331, 331, 331, 331, 331, 331, 331, 140],
   [331, 331, 331, 331, 331, 331, 331, 327],
   [331, 331, 331, 121, 331, 121, 128, 123],
   [331, 331, 331, 31, 144, 145, 31, 138],
   [331, 331, 331, 31, 144, 145, 31, 139]]

/-- The transition of the automaton (331 is the dead state). -/
def tau (s g : ℕ) : ℕ := if s < 331 ∧ g < 8 then (TT.getD s []).getD g 331 else 331

/-- The automaton read on the word `β` of rows of `B`. -/
def run : (m : ℕ) → (Fin m → Row) → ℕ
  | 0, _ => 0
  | m + 1, β => tau (run m (Fin.init β)) (rc (β (Fin.last m)))

theorem run_snoc {m : ℕ} (β : Fin m → Row) (γ : Row) :
    run (m + 1) (Fin.snoc β γ) = tau (run m β) (rc γ) := by
  show tau (run m (Fin.init (Fin.snoc β γ : Fin (m + 1) → Row)))
    (rc ((Fin.snoc β γ : Fin (m + 1) → Row) (Fin.last m))) = _
  rw [Fin.init_snoc, Fin.snoc_last]

theorem chk_init0 : 0 ∈ tails 0 := by
  decide +kernel

theorem chk_init1 : ∀ t ∈ tails 0, t = 0 := by
  decide +kernel

theorem chk_fwd_0 : ∀ r < 64,
    ∀ t ∈ tails (64 * 0 + r), ∀ p < 64, t / 27 ≤ scp p → fok (fstep (t / 3 % 9) p) →
    t % 3 + ck p ≤ 2 →
    tc (scp p) (fstep (t / 3 % 9) p) (t % 3 + ck p) ∈ tails (tau (64 * 0 + r) (p / 8)) := by
  decide +kernel

theorem chk_fwd_1 : ∀ r < 64,
    ∀ t ∈ tails (64 * 1 + r), ∀ p < 64, t / 27 ≤ scp p → fok (fstep (t / 3 % 9) p) →
    t % 3 + ck p ≤ 2 →
    tc (scp p) (fstep (t / 3 % 9) p) (t % 3 + ck p) ∈ tails (tau (64 * 1 + r) (p / 8)) := by
  decide +kernel

theorem chk_fwd_2 : ∀ r < 64,
    ∀ t ∈ tails (64 * 2 + r), ∀ p < 64, t / 27 ≤ scp p → fok (fstep (t / 3 % 9) p) →
    t % 3 + ck p ≤ 2 →
    tc (scp p) (fstep (t / 3 % 9) p) (t % 3 + ck p) ∈ tails (tau (64 * 2 + r) (p / 8)) := by
  decide +kernel

theorem chk_fwd_3 : ∀ r < 64,
    ∀ t ∈ tails (64 * 3 + r), ∀ p < 64, t / 27 ≤ scp p → fok (fstep (t / 3 % 9) p) →
    t % 3 + ck p ≤ 2 →
    tc (scp p) (fstep (t / 3 % 9) p) (t % 3 + ck p) ∈ tails (tau (64 * 3 + r) (p / 8)) := by
  decide +kernel

theorem chk_fwd_4 : ∀ r < 64,
    ∀ t ∈ tails (64 * 4 + r), ∀ p < 64, t / 27 ≤ scp p → fok (fstep (t / 3 % 9) p) →
    t % 3 + ck p ≤ 2 →
    tc (scp p) (fstep (t / 3 % 9) p) (t % 3 + ck p) ∈ tails (tau (64 * 4 + r) (p / 8)) := by
  decide +kernel

theorem chk_fwd_5 : ∀ r < 64,
    ∀ t ∈ tails (64 * 5 + r), ∀ p < 64, t / 27 ≤ scp p → fok (fstep (t / 3 % 9) p) →
    t % 3 + ck p ≤ 2 →
    tc (scp p) (fstep (t / 3 % 9) p) (t % 3 + ck p) ∈ tails (tau (64 * 5 + r) (p / 8)) := by
  decide +kernel

theorem chk_fwd (s : ℕ) (hs : s < 331) :
    ∀ t ∈ tails (s), ∀ p < 64, t / 27 ≤ scp p → fok (fstep (t / 3 % 9) p) →
    t % 3 + ck p ≤ 2 →
    tc (scp p) (fstep (t / 3 % 9) p) (t % 3 + ck p) ∈ tails (tau (s) (p / 8)) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 64 ∧ s = 64 * k + r :=
    ⟨s / 64, s % 64, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 6 := by omega
  interval_cases k
  · exact chk_fwd_0 r hr
  · exact chk_fwd_1 r hr
  · exact chk_fwd_2 r hr
  · exact chk_fwd_3 r hr
  · exact chk_fwd_4 r hr
  · exact chk_fwd_5 r hr

theorem chk_bwd_0 : ∀ r < 64,
    ∀ g < 8, ∀ u ∈ tails (tau (64 * 0 + r) g), ∃ t ∈ tails (64 * 0 + r), ∃ c < 8,
    t / 27 ≤ scp (8 * g + c) ∧ fok (fstep (t / 3 % 9) (8 * g + c)) ∧
      t % 3 + ck (8 * g + c) ≤ 2 ∧
      u = tc (scp (8 * g + c)) (fstep (t / 3 % 9) (8 * g + c)) (t % 3 + ck (8 * g + c)) := by
  decide +kernel

theorem chk_bwd_1 : ∀ r < 64,
    ∀ g < 8, ∀ u ∈ tails (tau (64 * 1 + r) g), ∃ t ∈ tails (64 * 1 + r), ∃ c < 8,
    t / 27 ≤ scp (8 * g + c) ∧ fok (fstep (t / 3 % 9) (8 * g + c)) ∧
      t % 3 + ck (8 * g + c) ≤ 2 ∧
      u = tc (scp (8 * g + c)) (fstep (t / 3 % 9) (8 * g + c)) (t % 3 + ck (8 * g + c)) := by
  decide +kernel

theorem chk_bwd_2 : ∀ r < 64,
    ∀ g < 8, ∀ u ∈ tails (tau (64 * 2 + r) g), ∃ t ∈ tails (64 * 2 + r), ∃ c < 8,
    t / 27 ≤ scp (8 * g + c) ∧ fok (fstep (t / 3 % 9) (8 * g + c)) ∧
      t % 3 + ck (8 * g + c) ≤ 2 ∧
      u = tc (scp (8 * g + c)) (fstep (t / 3 % 9) (8 * g + c)) (t % 3 + ck (8 * g + c)) := by
  decide +kernel

theorem chk_bwd_3 : ∀ r < 64,
    ∀ g < 8, ∀ u ∈ tails (tau (64 * 3 + r) g), ∃ t ∈ tails (64 * 3 + r), ∃ c < 8,
    t / 27 ≤ scp (8 * g + c) ∧ fok (fstep (t / 3 % 9) (8 * g + c)) ∧
      t % 3 + ck (8 * g + c) ≤ 2 ∧
      u = tc (scp (8 * g + c)) (fstep (t / 3 % 9) (8 * g + c)) (t % 3 + ck (8 * g + c)) := by
  decide +kernel

theorem chk_bwd_4 : ∀ r < 64,
    ∀ g < 8, ∀ u ∈ tails (tau (64 * 4 + r) g), ∃ t ∈ tails (64 * 4 + r), ∃ c < 8,
    t / 27 ≤ scp (8 * g + c) ∧ fok (fstep (t / 3 % 9) (8 * g + c)) ∧
      t % 3 + ck (8 * g + c) ≤ 2 ∧
      u = tc (scp (8 * g + c)) (fstep (t / 3 % 9) (8 * g + c)) (t % 3 + ck (8 * g + c)) := by
  decide +kernel

theorem chk_bwd_5 : ∀ r < 64,
    ∀ g < 8, ∀ u ∈ tails (tau (64 * 5 + r) g), ∃ t ∈ tails (64 * 5 + r), ∃ c < 8,
    t / 27 ≤ scp (8 * g + c) ∧ fok (fstep (t / 3 % 9) (8 * g + c)) ∧
      t % 3 + ck (8 * g + c) ≤ 2 ∧
      u = tc (scp (8 * g + c)) (fstep (t / 3 % 9) (8 * g + c)) (t % 3 + ck (8 * g + c)) := by
  decide +kernel

theorem chk_bwd (s : ℕ) (hs : s < 331) :
    ∀ g < 8, ∀ u ∈ tails (tau (s) g), ∃ t ∈ tails (s), ∃ c < 8,
    t / 27 ≤ scp (8 * g + c) ∧ fok (fstep (t / 3 % 9) (8 * g + c)) ∧
      t % 3 + ck (8 * g + c) ≤ 2 ∧
      u = tc (scp (8 * g + c)) (fstep (t / 3 % 9) (8 * g + c)) (t % 3 + ck (8 * g + c)) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 64 ∧ s = 64 * k + r :=
    ⟨s / 64, s % 64, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 6 := by omega
  interval_cases k
  · exact chk_bwd_0 r hr
  · exact chk_bwd_1 r hr
  · exact chk_bwd_2 r hr
  · exact chk_bwd_3 r hr
  · exact chk_bwd_4 r hr
  · exact chk_bwd_5 r hr

theorem ltNS_of_mem {s t : ℕ} (h : t ∈ tails s) : s < 331 := by
  by_contra hs
  unfold tails at h
  rw [if_neg hs] at h
  exact absurd h List.not_mem_nil

theorem sound : ∀ (m : ℕ) (D : Fin m → PRow), Valid D → tl D ∈ tails (run m (P D)) := by
  intro m
  induction m with
  | zero =>
    intro D _
    rw [tl_zero]
    exact chk_init0
  | succ m ih =>
    intro D hD
    obtain ⟨D0, x, rfl⟩ : ∃ (D0 : Fin m → PRow) (x : PRow), D = Fin.snoc D0 x :=
      ⟨Fin.init D, D (Fin.last _), (Fin.snoc_init_self D).symm⟩
    rw [valid_snoc] at hD
    obtain ⟨hD0, hle, hf, hk⟩ := hD
    have ih' := ih D0 hD0
    rw [P_snoc, run_snoc, tl_snoc]
    have key := chk_fwd _ (ltNS_of_mem ih') (tl D0) ih' (pc x) (pc_lt x)
    obtain ⟨d1, d2, d3⟩ := tc_dec (lastsc D0) (cs (Sm D0)) (nOnes D0) (cs_lt _) hD0.1
    unfold tl at key
    rw [d1, d2, d3, pc_div] at key
    exact key hle hf hk

theorem complete : ∀ (m : ℕ) (β : Fin m → Row) (t : ℕ), t ∈ tails (run m β) →
    ∃ D : Fin m → PRow, Valid D ∧ P D = β ∧ tl D = t := by
  intro m
  induction m with
  | zero =>
    intro β t ht
    have h0 : t = 0 := chk_init1 t ht
    refine ⟨fun i => Fin.elim0 i, valid_zero _, ?_, ?_⟩
    · funext i
      exact Fin.elim0 i
    · rw [tl_zero, h0]
  | succ m ih =>
    intro β u hu
    obtain ⟨β0, γ, rfl⟩ : ∃ (β0 : Fin m → Row) (γ : Row), β = Fin.snoc β0 γ :=
      ⟨Fin.init β, β (Fin.last _), (Fin.snoc_init_self β).symm⟩
    rw [run_snoc] at hu
    have hs : run m β0 < 331 := by
      by_contra h
      have : tau (run m β0) (rc γ) = 331 := by
        unfold tau
        rw [if_neg (by omega)]
      rw [this] at hu
      exact absurd (ltNS_of_mem hu) (lt_irrefl _)
    obtain ⟨t, ht, c, hc, c1, c2, c3, c5⟩ := chk_bwd _ hs (rc γ) (rc_lt γ) u hu
    obtain ⟨D0, hD0, hP, htl⟩ := ih β0 t ht
    obtain ⟨d1, d2, d3⟩ := tc_dec (lastsc D0) (cs (Sm D0)) (nOnes D0) (cs_lt _) hD0.1
    unfold tl at htl
    rw [htl] at d1 d2 d3
    have hp : pc (γ, rowOf c) = 8 * rc γ + c := by
      show 8 * rc γ + rc (rowOf c) = _
      rw [rc_rowOf c hc]
    refine ⟨Fin.snoc D0 (γ, rowOf c), ?_, ?_, ?_⟩
    · rw [valid_snoc, hp]
      refine ⟨hD0, ?_, ?_, ?_⟩
      · rw [← d1]
        exact c1
      · rw [← d2]
        exact c2
      · rw [← d3]
        exact c3
    · exact (P_snoc D0 (γ, rowOf c)).trans
        (congrArg (fun b : Fin m → Row => (Fin.snoc b γ : Fin (m + 1) → Row)) hP)
    · rw [tl_snoc, hp, ← d2, ← d3]
      exact c5.symm

theorem mem_filter_iff (m : ℕ) (B : Fin m → Row) :
    (∃ C : Fin m → Fin 3 → Fin 2, ones C ≤ 2 ∧
      Sorted (fun i j => (B i j).val + (C i j).val)) ↔ ∃ t, t ∈ tails (run m B) := by
  constructor
  · rintro ⟨C, hC, hS⟩
    have hV : Valid (fun i => (B i, C i)) := And.intro hC hS
    exact ⟨_, sound m (fun i => (B i, C i)) hV⟩
  · rintro ⟨t, ht⟩
    obtain ⟨D, hD, hP, -⟩ := complete m B t ht
    refine ⟨fun i => (D i).2, hD.1, ?_⟩
    rw [← hP]
    exact hD.2

/-! ### Counting -/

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

theorem sum_row (F : ℕ → ℕ) : ∑ γ : Row, F (rc γ) = ∑ c ∈ range 8, F c :=
  Finset.sum_nbij' rc rowOf (fun γ _ => Finset.mem_range.mpr (rc_lt γ))
    (fun _ _ => Finset.mem_univ _) (fun γ _ => rowOf_rc γ)
    (fun c hc => rc_rowOf c (Finset.mem_range.mp hc)) (fun _ _ => rfl)

theorem chk_tau : ∀ s < 331, ∀ g < 8, (TT.getD s []).getD g 331 < 332 := by
  decide +kernel

theorem tau_lt (s g : ℕ) : tau s g < 332 := by
  unfold tau
  split_ifs with h
  · exact chk_tau s h.1 g h.2
  · norm_num

/-- 1 for a state with at least one tail (a live state), 0 otherwise. -/
def acc (s : ℕ) : ℕ := if tails s = [] then 0 else 1

/-- One step back: the sum of `W` over the successors of a state. -/
def Tb (W : ℕ → ℕ) (s : ℕ) : ℕ := ∑ c ∈ range 8, W (tau s c)

/-- The sum of `W` over the states reached by all words of length `m`. -/
def PW (m : ℕ) (W : ℕ → ℕ) : ℕ := ∑ β : Fin m → Row, W (run m β)

theorem PW_zero (W : ℕ → ℕ) : PW 0 W = W 0 := by
  unfold PW
  rw [Fintype.sum_unique]
  exact rfl

theorem PW_succ (m : ℕ) (W : ℕ → ℕ) : PW (m + 1) W = PW m (Tb W) := by
  have h1 : PW (m + 1) W = ∑ β : Fin m → Row, ∑ γ : Row, W (tau (run m β) (rc γ)) :=
    sum_snoc m (fun β γ => W (tau (run m β) (rc γ)))
  rw [h1]
  show _ = ∑ β : Fin m → Row, ∑ c ∈ range 8, W (tau (run m β) c)
  exact Finset.sum_congr rfl fun β _ => sum_row (fun c => W (tau (run m β) c))

theorem PW_eq : ∀ (m : ℕ) (W : ℕ → ℕ), PW m W = (Tb^[m] W) 0 := by
  intro m
  induction m with
  | zero =>
    intro W
    exact PW_zero W
  | succ m ih =>
    intro W
    exact (PW_succ m W).trans (ih (Tb W))

theorem a_eq (m : ℕ) : a m = (Tb^[m] acc) 0 := by
  classical
  have h1 : a m = ∑ B : Fin m → Row, acc (run m B) := by
    unfold a
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun B _ => ?_
    unfold acc
    by_cases h : tails (run m B) = []
    · have hn : ¬ (∃ C : Fin m → Fin 3 → Fin 2, ones C ≤ 2 ∧
          Sorted (fun i j => (B i j).val + (C i j).val)) := by
        rw [mem_filter_iff]
        rintro ⟨t, ht⟩
        rw [h] at ht
        exact absurd ht List.not_mem_nil
      rw [if_pos h, if_neg hn]
    · have hp : ∃ C : Fin m → Fin 3 → Fin 2, ones C ≤ 2 ∧
          Sorted (fun i j => (B i j).val + (C i j).val) :=
        (mem_filter_iff m B).mpr (List.exists_mem_of_ne_nil _ h)
      rw [if_neg h, if_pos hp]
  rw [h1]
  exact PW_eq m acc

/-- `Wm m s`: the number of words of length `m` that lead from the state `s` to a live state. -/
def Wm (m : ℕ) : ℕ → ℕ := Tb^[m] acc

theorem Wm_succ (m s : ℕ) : Wm (m + 1) s = ∑ c ∈ range 8, Wm m (tau s c) :=
  congrFun (Function.iterate_succ_apply' Tb m acc) s

/-- The numbers `Wm m s` for `m ≤ 2` and the states `s ≤ 331` (0 for the dead state). -/
def WV : List (List ℕ) :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0],
   [8, 8, 8, 8, 8, 1, 4, 4, 7, 8, 8, 8, 8, 4, 4, 6, 7, 8, 8, 8, 8, 8, 7, 8, 7, 3, 5, 4, 8, 7, 7, 1, 5, 7, 8, 8, 8, 8, 8, 6, 7, 4, 7, 8, 8, 8, 4, 6, 7, 8, 8, 8, 8, 8, 7, 6, 5, 8, 8, 8, 7, 6, 5, 8, 8, 8, 8, 6, 7, 3, 2, 1, 3, 2, 4, 1, 6, 4, 4, 4, 7, 8, 8, 8, 8, 7, 6, 5, 8, 8, 8, 8, 8, 7, 8, 7, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 7, 1, 7, 7, 6, 5, 2, 1, 3, 6, 1, 6, 4, 6, 4, 8, 7, 1, 4, 1, 4, 5, 7, 1, 7, 7, 2, 5, 5, 1, 7, 6, 5, 0, 1, 4, 7, 5, 8, 7, 6, 5, 8, 8, 8, 6, 7, 7, 7, 5, 8, 8, 6, 7, 3, 7, 6, 5, 7, 8, 8, 7, 2, 1, 6, 5, 5, 3, 5, 5, 7, 8, 8, 8, 4, 2, 1, 6, 4, 8, 8, 8, 8, 8, 8, 7, 6, 5, 5, 6, 5, 8, 8, 8, 7, 5, 5, 2, 1, 6, 5, 0, 1, 8, 8, 8, 7, 1, 6, 4, 1, 5, 4, 7, 8, 8, 8, 4, 3, 6, 4, 8, 8, 8, 5, 5, 2, 1, 5, 0, 1, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 6, 4, 1, 5, 5, 8, 8, 8, 8, 8, 7, 8, 8, 7, 8, 5, 7, 6, 5, 6, 5, 1, 4, 5, 5, 8, 7, 8, 7, 6, 5, 5, 4, 5, 5, 2, 5, 4, 1, 1, 7, 5, 1, 1, 4, 1, 7, 7, 5, 3, 5, 5, 5, 5, 7, 5, 5, 6, 5, 0, 1, 1, 5, 8, 8, 4, 8, 8, 8, 4, 7, 5, 0, 1, 1, 4, 5, 5, 0],
   [48, 53, 62, 40, 60, 1, 7, 7, 22, 53, 62, 53, 60, 9, 10, 16, 22, 57, 62, 63, 63, 34, 27, 38, 23, 7, 13, 11, 41, 28, 27, 1, 8, 31, 46, 41, 60, 50, 51, 17, 27, 7, 22, 62, 53, 60, 10, 16, 22, 57, 62, 63, 63, 38, 23, 21, 15, 53, 48, 36, 27, 17, 8, 46, 41, 60, 50, 17, 27, 6, 3, 1, 6, 3, 7, 1, 16, 7, 7, 7, 26, 48, 53, 48, 36, 27, 17, 8, 57, 62, 63, 63, 36, 27, 38, 23, 53, 48, 63, 63, 57, 51, 40, 28, 40, 48, 48, 63, 57, 51, 40, 28, 1, 28, 27, 16, 8, 3, 1, 6, 17, 1, 16, 7, 16, 7, 38, 23, 1, 7, 1, 7, 7, 23, 1, 28, 27, 3, 8, 8, 1, 27, 17, 8, 0, 1, 11, 28, 13, 41, 28, 17, 8, 60, 50, 51, 17, 27, 28, 27, 8, 50, 51, 17, 27, 6, 27, 17, 8, 27, 51, 40, 28, 3, 1, 17, 8, 8, 1, 8, 8, 27, 62, 53, 60, 10, 3, 1, 16, 7, 48, 57, 62, 63, 63, 38, 23, 21, 15, 15, 21, 15, 53, 48, 36, 27, 15, 8, 3, 1, 17, 8, 0, 1, 41, 41, 60, 27, 1, 16, 7, 1, 19, 10, 26, 48, 53, 48, 10, 6, 16, 7, 53, 48, 36, 8, 15, 3, 1, 8, 0, 1, 36, 63, 36, 23, 63, 57, 28, 40, 48, 57, 40, 16, 7, 1, 7, 8, 63, 63, 57, 51, 40, 28, 63, 40, 28, 36, 8, 27, 17, 8, 17, 8, 1, 1, 8, 15, 63, 28, 36, 28, 17, 8, 8, 1, 8, 8, 3, 8, 7, 1, 1, 23, 7, 1, 1, 7, 1, 27, 28, 8, 1, 8, 8, 8, 8, 28, 8, 8, 17, 8, 0, 1, 1, 8, 62, 60, 7, 48, 63, 63, 7, 28, 8, 0, 1, 1, 7, 8, 8, 0]]

/-- The coefficients `K j s` of `Wm (k + 2) s = Sum_j C(k, j) K j s`. -/
def KT : List (List ℕ) :=
  [[48, 53, 62, 40, 60, 1, 7, 7, 22, 53, 62, 53, 60, 9, 10, 16, 22, 57, 62, 63, 63, 34, 27, 38, 23, 7, 13, 11, 41, 28, 27, 1, 8, 31, 46, 41, 60, 50, 51, 17, 27, 7, 22, 62, 53, 60, 10, 16, 22, 57, 62, 63, 63, 38, 23, 21, 15, 53, 48, 36, 27, 17, 8, 46, 41, 60, 50, 17, 27, 6, 3, 1, 6, 3, 7, 1, 16, 7, 7, 7, 26, 48, 53, 48, 36, 27, 17, 8, 57, 62, 63, 63, 36, 27, 38, 23, 53, 48, 63, 63, 57, 51, 40, 28, 40, 48, 48, 63, 57, 51, 40, 28, 1, 28, 27, 16, 8, 3, 1, 6, 17, 1, 16, 7, 16, 7, 38, 23, 1, 7, 1, 7, 7, 23, 1, 28, 27, 3, 8, 8, 1, 27, 17, 8, 0, 1, 11, 28, 13, 41, 28, 17, 8, 60, 50, 51, 17, 27, 28, 27, 8, 50, 51, 17, 27, 6, 27, 17, 8, 27, 51, 40, 28, 3, 1, 17, 8, 8, 1, 8, 8, 27, 62, 53, 60, 10, 3, 1, 16, 7, 48, 57, 62, 63, 63, 38, 23, 21, 15, 15, 21, 15, 53, 48, 36, 27, 15, 8, 3, 1, 17, 8, 0, 1, 41, 41, 60, 27, 1, 16, 7, 1, 19, 10, 26, 48, 53, 48, 10, 6, 16, 7, 53, 48, 36, 8, 15, 3, 1, 8, 0, 1, 36, 63, 36, 23, 63, 57, 28, 40, 48, 57, 40, 16, 7, 1, 7, 8, 63, 63, 57, 51, 40, 28, 63, 40, 28, 36, 8, 27, 17, 8, 17, 8, 1, 1, 8, 15, 63, 28, 36, 28, 17, 8, 8, 1, 8, 8, 3, 8, 7, 1, 1, 23, 7, 1, 1, 7, 1, 27, 28, 8, 1, 8, 8, 8, 8, 28, 8, 8, 17, 8, 0, 1, 1, 8, 62, 60, 7, 48, 63, 63, 7, 28, 8, 0, 1, 1, 7, 8, 8, 0],
   [204, 232, 305, 96, 263, 0, 3, 3, 24, 233, 305, 172, 263, 8, 7, 15, 24, 206, 307, 340, 312, 62, 41, 73, 24, 7, 15, 14, 97, 52, 41, 0, 3, 59, 108, 97, 263, 161, 153, 16, 27, 3, 24, 305, 172, 263, 10, 15, 24, 206, 307, 340, 312, 73, 24, 35, 20, 172, 128, 72, 41, 16, 3, 108, 97, 263, 161, 16, 27, 4, 1, 0, 4, 1, 3, 0, 15, 3, 3, 3, 49, 166, 172, 128, 72, 41, 16, 3, 206, 307, 340, 312, 72, 41, 73, 24, 172, 128, 340, 312, 207, 153, 82, 27, 82, 128, 128, 312, 207, 153, 82, 27, 0, 52, 41, 15, 3, 1, 0, 4, 16, 0, 15, 3, 15, 3, 73, 24, 0, 3, 0, 3, 3, 24, 0, 52, 41, 1, 3, 3, 0, 41, 16, 3, 0, 0, 14, 52, 15, 97, 52, 16, 3, 263, 161, 153, 16, 27, 52, 41, 3, 161, 153, 16, 27, 4, 41, 16, 3, 41, 153, 82, 27, 1, 0, 16, 3, 3, 0, 3, 3, 27, 307, 172, 263, 10, 1, 0, 15, 3, 166, 206, 307, 340, 312, 73, 24, 35, 20, 20, 35, 20, 172, 128, 72, 41, 20, 3, 1, 0, 16, 3, 0, 0, 97, 97, 263, 27, 0, 15, 3, 0, 40, 10, 49, 166, 172, 128, 10, 4, 15, 3, 172, 128, 72, 3, 20, 1, 0, 3, 0, 0, 72, 312, 72, 24, 312, 207, 27, 82, 128, 207, 82, 15, 3, 0, 3, 3, 340, 312, 207, 153, 82, 27, 312, 82, 27, 72, 3, 41, 16, 3, 16, 3, 0, 0, 3, 20, 312, 27, 72, 27, 16, 3, 3, 0, 3, 3, 1, 3, 3, 0, 0, 24, 3, 0, 0, 3, 0, 27, 27, 3, 0, 3, 3, 3, 3, 27, 3, 3, 16, 3, 0, 0, 0, 3, 307, 263, 3, 166, 340, 312, 3, 27, 3, 0, 0, 0, 3, 3, 3, 0],
   [722, 795, 1060, 133, 621, 0, 0, 0, 9, 796, 1060, 315, 621, 4, 1, 5, 9, 441, 1068, 1081, 807, 61, 28, 61, 9, 4, 11, 11, 133, 56, 28, 0, 0, 63, 138, 133, 621, 293, 214, 5, 9, 0, 9, 1060, 315, 621, 5, 5, 9, 441, 1068, 1081, 807, 61, 9, 35, 15, 315, 182, 75, 28, 5, 0, 138, 133, 621, 293, 5, 9, 1, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 61, 381, 315, 182, 75, 28, 5, 0, 441, 1068, 1081, 807, 75, 28, 61, 9, 315, 182, 1081, 807, 394, 214, 66, 9, 85, 182, 182, 807, 394, 214, 66, 9, 0, 56, 28, 5, 0, 0, 0, 1, 5, 0, 5, 0, 5, 0, 61, 9, 0, 0, 0, 0, 0, 9, 0, 56, 28, 0, 0, 0, 0, 28, 5, 0, 0, 0, 11, 56, 11, 133, 56, 5, 0, 621, 293, 214, 5, 9, 56, 28, 0, 293, 214, 5, 9, 1, 28, 5, 0, 28, 214, 66, 9, 0, 0, 5, 0, 0, 0, 0, 0, 9, 1068, 315, 621, 5, 0, 0, 5, 0, 381, 441, 1068, 1081, 807, 61, 9, 35, 15, 15, 35, 15, 315, 182, 75, 28, 15, 0, 0, 0, 5, 0, 0, 0, 133, 133, 621, 9, 0, 5, 0, 0, 56, 5, 61, 381, 315, 182, 5, 1, 5, 0, 315, 182, 75, 0, 15, 0, 0, 0, 0, 0, 75, 807, 75, 9, 807, 394, 9, 85, 182, 394, 66, 5, 0, 0, 0, 0, 1081, 807, 394, 214, 66, 9, 807, 66, 9, 75, 0, 28, 5, 0, 5, 0, 0, 0, 0, 15, 807, 9, 75, 9, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 9, 9, 0, 0, 0, 0, 0, 0, 9, 0, 0, 5, 0, 0, 0, 0, 0, 1068, 621, 0, 381, 1081, 807, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0],
   [1896, 2016, 2496, 110, 855, 0, 0, 0, 0, 2016, 2496, 340, 855, 1, 0, 0, 0, 606, 2502, 1987, 1132, 33, 7, 19, 0, 1, 5, 5, 110, 33, 7, 0, 0, 37, 110, 110, 855, 312, 137, 0, 0, 0, 0, 2496, 340, 855, 1, 0, 0, 606, 2502, 1987, 1132, 19, 0, 21, 6, 340, 143, 39, 7, 0, 0, 110, 110, 855, 312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51, 569, 340, 143, 39, 7, 0, 0, 606, 2502, 1987, 1132, 39, 7, 19, 0, 340, 143, 1987, 1132, 397, 137, 19, 0, 44, 143, 143, 1132, 397, 137, 19, 0, 0, 33, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 33, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 5, 33, 5, 110, 33, 0, 0, 855, 312, 137, 0, 0, 33, 7, 0, 312, 137, 0, 0, 0, 7, 0, 0, 7, 137, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2502, 340, 855, 1, 0, 0, 0, 0, 569, 606, 2502, 1987, 1132, 19, 0, 21, 6, 6, 21, 6, 340, 143, 39, 7, 6, 0, 0, 0, 0, 0, 0, 0, 110, 110, 855, 0, 0, 0, 0, 0, 50, 1, 51, 569, 340, 143, 1, 0, 0, 0, 340, 143, 39, 0, 6, 0, 0, 0, 0, 0, 39, 1132, 39, 0, 1132, 397, 0, 44, 143, 397, 19, 0, 0, 0, 0, 0, 1987, 1132, 397, 137, 19, 0, 1132, 19, 0, 39, 0, 7, 0, 0, 0, 0, 0, 0, 0, 6, 1132, 0, 39, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2502, 855, 0, 569, 1987, 1132, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [3581, 3692, 3790, 51, 706, 0, 0, 0, 0, 3692, 3790, 216, 706, 0, 0, 0, 0, 543, 3790, 2168, 883, 8, 0, 0, 0, 0, 1, 1, 51, 8, 0, 0, 0, 9, 51, 51, 706, 177, 33, 0, 0, 0, 0, 3790, 216, 706, 0, 0, 0, 543, 3790, 2168, 883, 0, 0, 7, 1, 216, 59, 8, 0, 0, 0, 51, 51, 706, 177, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 535, 216, 59, 8, 0, 0, 0, 543, 3790, 2168, 883, 8, 0, 0, 0, 216, 59, 2168, 883, 202, 33, 0, 0, 9, 59, 59, 883, 202, 33, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 1, 51, 8, 0, 0, 706, 177, 33, 0, 0, 8, 0, 0, 177, 33, 0, 0, 0, 0, 0, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3790, 216, 706, 0, 0, 0, 0, 0, 535, 543, 3790, 2168, 883, 0, 0, 7, 1, 1, 7, 1, 216, 59, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 51, 51, 706, 0, 0, 0, 0, 0, 27, 0, 27, 535, 216, 59, 0, 0, 0, 0, 216, 59, 8, 0, 1, 0, 0, 0, 0, 0, 8, 883, 8, 0, 883, 202, 0, 9, 59, 202, 0, 0, 0, 0, 0, 0, 2168, 883, 202, 33, 0, 0, 883, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 883, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3790, 706, 0, 535, 2168, 883, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [4658, 4712, 3602, 10, 321, 0, 0, 0, 0, 4712, 3602, 75, 321, 0, 0, 0, 0, 302, 3602, 1393, 362, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 10, 10, 321, 41, 0, 0, 0, 0, 0, 3602, 75, 321, 0, 0, 0, 302, 3602, 1393, 362, 0, 0, 1, 0, 75, 10, 0, 0, 0, 0, 10, 10, 321, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 302, 75, 10, 0, 0, 0, 0, 302, 3602, 1393, 362, 0, 0, 0, 0, 75, 10, 1393, 362, 41, 0, 0, 0, 0, 10, 10, 362, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 321, 41, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3602, 75, 321, 0, 0, 0, 0, 0, 302, 302, 3602, 1393, 362, 0, 0, 1, 0, 0, 1, 0, 75, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 10, 321, 0, 0, 0, 0, 0, 8, 0, 8, 302, 75, 10, 0, 0, 0, 0, 75, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 362, 0, 0, 362, 41, 0, 0, 10, 41, 0, 0, 0, 0, 0, 0, 1393, 362, 41, 0, 0, 0, 362, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 362, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3602, 321, 0, 302, 1393, 362, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [3987, 3998, 2057, 0, 61, 0, 0, 0, 0, 3998, 2057, 11, 61, 0, 0, 0, 0, 93, 2057, 488, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61, 0, 0, 0, 0, 0, 0, 2057, 11, 61, 0, 0, 0, 93, 2057, 488, 61, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 93, 11, 0, 0, 0, 0, 0, 93, 2057, 488, 61, 0, 0, 0, 0, 11, 0, 488, 61, 0, 0, 0, 0, 0, 0, 0, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2057, 11, 61, 0, 0, 0, 0, 0, 93, 93, 2057, 488, 61, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61, 0, 0, 0, 0, 0, 1, 0, 1, 93, 11, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61, 0, 0, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 488, 61, 0, 0, 0, 0, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2057, 61, 0, 93, 488, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2129, 2129, 642, 0, 0, 0, 0, 0, 0, 2129, 642, 0, 0, 0, 0, 0, 0, 12, 642, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 642, 0, 0, 0, 0, 0, 12, 642, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 12, 642, 72, 0, 0, 0, 0, 0, 0, 0, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 642, 0, 0, 0, 0, 0, 0, 0, 12, 12, 642, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 642, 0, 0, 12, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [642, 642, 84, 0, 0, 0, 0, 0, 0, 642, 84, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [84, 84, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The entry `(m, s)` of the table `WV`. -/
def wv (m s : ℕ) : ℕ := (WV.getD m []).getD s 0

/-- The entry `(j, s)` of the table `KT`. -/
def K (j s : ℕ) : ℕ := (KT.getD j []).getD s 0

theorem chk_w0_0 : ∀ r < 332,
    acc (332 * 0 + r) = wv 0 (332 * 0 + r) := by
  decide +kernel

theorem chk_w0 (s : ℕ) (hs : s < 332) :
    acc (s) = wv 0 (s) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 332 ∧ s = 332 * k + r :=
    ⟨s / 332, s % 332, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_w0_0 r hr

theorem chk_wv_0_0 : ∀ r < 332,
    (∑ c ∈ range 8, wv 0 (tau (332 * 0 + r) c)) = wv (0 + 1) (332 * 0 + r) := by
  decide +kernel

theorem chk_wv_0 (s : ℕ) (hs : s < 332) :
    (∑ c ∈ range 8, wv 0 (tau (s) c)) = wv (0 + 1) (s) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 332 ∧ s = 332 * k + r :=
    ⟨s / 332, s % 332, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_wv_0_0 r hr

theorem chk_wv_1_0 : ∀ r < 332,
    (∑ c ∈ range 8, wv 1 (tau (332 * 0 + r) c)) = wv (1 + 1) (332 * 0 + r) := by
  decide +kernel

theorem chk_wv_1 (s : ℕ) (hs : s < 332) :
    (∑ c ∈ range 8, wv 1 (tau (s) c)) = wv (1 + 1) (s) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 332 ∧ s = 332 * k + r :=
    ⟨s / 332, s % 332, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_wv_1_0 r hr

theorem chk_wv (m : ℕ) (hm : m < 2) (s : ℕ) (hs : s < 332) :
    (∑ c ∈ range 8, wv m (tau s c)) = wv (m + 1) s := by
  interval_cases m
  · exact chk_wv_0 s hs
  · exact chk_wv_1 s hs

theorem chk_K0 : ∀ s < 332, K 0 s = wv 2 s := by
  decide +kernel

theorem chk_K_0_0 : ∀ r < 332,
    (∑ c ∈ range 8, K 0 (tau (332 * 0 + r) c)) = K 0 (332 * 0 + r) + K (0 + 1) (332 * 0 + r) := by
  decide +kernel

theorem chk_K_0 (s : ℕ) (hs : s < 332) :
    (∑ c ∈ range 8, K 0 (tau (s) c)) = K 0 (s) + K (0 + 1) (s) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 332 ∧ s = 332 * k + r :=
    ⟨s / 332, s % 332, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_K_0_0 r hr

theorem chk_K_1_0 : ∀ r < 332,
    (∑ c ∈ range 8, K 1 (tau (332 * 0 + r) c)) = K 1 (332 * 0 + r) + K (1 + 1) (332 * 0 + r) := by
  decide +kernel

theorem chk_K_1 (s : ℕ) (hs : s < 332) :
    (∑ c ∈ range 8, K 1 (tau (s) c)) = K 1 (s) + K (1 + 1) (s) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 332 ∧ s = 332 * k + r :=
    ⟨s / 332, s % 332, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_K_1_0 r hr

theorem chk_K_2_0 : ∀ r < 332,
    (∑ c ∈ range 8, K 2 (tau (332 * 0 + r) c)) = K 2 (332 * 0 + r) + K (2 + 1) (332 * 0 + r) := by
  decide +kernel

theorem chk_K_2 (s : ℕ) (hs : s < 332) :
    (∑ c ∈ range 8, K 2 (tau (s) c)) = K 2 (s) + K (2 + 1) (s) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 332 ∧ s = 332 * k + r :=
    ⟨s / 332, s % 332, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_K_2_0 r hr

theorem chk_K_3_0 : ∀ r < 332,
    (∑ c ∈ range 8, K 3 (tau (332 * 0 + r) c)) = K 3 (332 * 0 + r) + K (3 + 1) (332 * 0 + r) := by
  decide +kernel

theorem chk_K_3 (s : ℕ) (hs : s < 332) :
    (∑ c ∈ range 8, K 3 (tau (s) c)) = K 3 (s) + K (3 + 1) (s) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 332 ∧ s = 332 * k + r :=
    ⟨s / 332, s % 332, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_K_3_0 r hr

theorem chk_K_4_0 : ∀ r < 332,
    (∑ c ∈ range 8, K 4 (tau (332 * 0 + r) c)) = K 4 (332 * 0 + r) + K (4 + 1) (332 * 0 + r) := by
  decide +kernel

theorem chk_K_4 (s : ℕ) (hs : s < 332) :
    (∑ c ∈ range 8, K 4 (tau (s) c)) = K 4 (s) + K (4 + 1) (s) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 332 ∧ s = 332 * k + r :=
    ⟨s / 332, s % 332, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_K_4_0 r hr

theorem chk_K_5_0 : ∀ r < 332,
    (∑ c ∈ range 8, K 5 (tau (332 * 0 + r) c)) = K 5 (332 * 0 + r) + K (5 + 1) (332 * 0 + r) := by
  decide +kernel

theorem chk_K_5 (s : ℕ) (hs : s < 332) :
    (∑ c ∈ range 8, K 5 (tau (s) c)) = K 5 (s) + K (5 + 1) (s) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 332 ∧ s = 332 * k + r :=
    ⟨s / 332, s % 332, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_K_5_0 r hr

theorem chk_K_6_0 : ∀ r < 332,
    (∑ c ∈ range 8, K 6 (tau (332 * 0 + r) c)) = K 6 (332 * 0 + r) + K (6 + 1) (332 * 0 + r) := by
  decide +kernel

theorem chk_K_6 (s : ℕ) (hs : s < 332) :
    (∑ c ∈ range 8, K 6 (tau (s) c)) = K 6 (s) + K (6 + 1) (s) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 332 ∧ s = 332 * k + r :=
    ⟨s / 332, s % 332, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_K_6_0 r hr

theorem chk_K_7_0 : ∀ r < 332,
    (∑ c ∈ range 8, K 7 (tau (332 * 0 + r) c)) = K 7 (332 * 0 + r) + K (7 + 1) (332 * 0 + r) := by
  decide +kernel

theorem chk_K_7 (s : ℕ) (hs : s < 332) :
    (∑ c ∈ range 8, K 7 (tau (s) c)) = K 7 (s) + K (7 + 1) (s) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 332 ∧ s = 332 * k + r :=
    ⟨s / 332, s % 332, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_K_7_0 r hr

theorem chk_K_8_0 : ∀ r < 332,
    (∑ c ∈ range 8, K 8 (tau (332 * 0 + r) c)) = K 8 (332 * 0 + r) + K (8 + 1) (332 * 0 + r) := by
  decide +kernel

theorem chk_K_8 (s : ℕ) (hs : s < 332) :
    (∑ c ∈ range 8, K 8 (tau (s) c)) = K 8 (s) + K (8 + 1) (s) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 332 ∧ s = 332 * k + r :=
    ⟨s / 332, s % 332, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_K_8_0 r hr

theorem chk_K_9_0 : ∀ r < 332,
    (∑ c ∈ range 8, K 9 (tau (332 * 0 + r) c)) = K 9 (332 * 0 + r) + K (9 + 1) (332 * 0 + r) := by
  decide +kernel

theorem chk_K_9 (s : ℕ) (hs : s < 332) :
    (∑ c ∈ range 8, K 9 (tau (s) c)) = K 9 (s) + K (9 + 1) (s) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 332 ∧ s = 332 * k + r :=
    ⟨s / 332, s % 332, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_K_9_0 r hr

theorem chk_K (j : ℕ) (hj : j < 10) (s : ℕ) (hs : s < 332) :
    (∑ c ∈ range 8, K j (tau s c)) = K j s + K (j + 1) s := by
  interval_cases j
  · exact chk_K_0 s hs
  · exact chk_K_1 s hs
  · exact chk_K_2 s hs
  · exact chk_K_3 s hs
  · exact chk_K_4 s hs
  · exact chk_K_5 s hs
  · exact chk_K_6 s hs
  · exact chk_K_7 s hs
  · exact chk_K_8 s hs
  · exact chk_K_9 s hs

theorem chk_A_1 : wv 1 0 = 8 := by
  decide +kernel

theorem chk_A_2 : wv 2 0 = 48 := by
  decide +kernel

theorem chk_AK : K 0 0 = 48 ∧ K 1 0 = 204 ∧ K 2 0 = 722 ∧ K 3 0 = 1896 ∧ K 4 0 = 3581 ∧ K 5 0 = 4658 ∧
    K 6 0 = 3987 ∧ K 7 0 = 2129 ∧ K 8 0 = 642 ∧ K 9 0 = 84 := by
  decide +kernel

theorem K_top (s : ℕ) : K 10 s = 0 := rfl

theorem Wm_small : ∀ m ≤ 2, ∀ s < 332, Wm m s = wv m s := by
  intro m
  induction m with
  | zero =>
    intro _ s hs
    exact chk_w0 s hs
  | succ m ih =>
    intro hm s hs
    rw [Wm_succ, Finset.sum_congr rfl (fun c _ => ih (by omega) (tau s c) (tau_lt s c))]
    exact chk_wv m (by omega) s hs

theorem Wm_big (k : ℕ) :
    ∀ s < 332, Wm (k + 2) s = ∑ j ∈ range 10, k.choose j * K j s := by
  induction k with
  | zero =>
    intro s hs
    rw [Nat.zero_add, Wm_small 2 (by norm_num) s hs, ← chk_K0 s hs]
    simp [Finset.sum_range_succ]
  | succ k ih =>
    intro s hs
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Wm_succ,
      Finset.sum_congr rfl (fun c _ => ih (tau s c) (tau_lt s c)), Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have step : ∀ j ∈ range 10, k.choose j * ∑ c ∈ range 8, K j (tau s c) =
        k.choose j * (K j s + K (j + 1) s) := fun j hj => by
      rw [chk_K j (Finset.mem_range.mp hj) s hs]
    rw [Finset.sum_congr rfl step]
    have htop := K_top s
    have p1 : (k + 1).choose 1 = k.choose 0 + k.choose 1 := Nat.choose_succ_succ k 0
    have p2 : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
    have p3 : (k + 1).choose 3 = k.choose 2 + k.choose 3 := Nat.choose_succ_succ k 2
    have p4 : (k + 1).choose 4 = k.choose 3 + k.choose 4 := Nat.choose_succ_succ k 3
    have p5 : (k + 1).choose 5 = k.choose 4 + k.choose 5 := Nat.choose_succ_succ k 4
    have p6 : (k + 1).choose 6 = k.choose 5 + k.choose 6 := Nat.choose_succ_succ k 5
    have p7 : (k + 1).choose 7 = k.choose 6 + k.choose 7 := Nat.choose_succ_succ k 6
    have p8 : (k + 1).choose 8 = k.choose 7 + k.choose 8 := Nat.choose_succ_succ k 7
    have p9 : (k + 1).choose 9 = k.choose 8 + k.choose 9 := Nat.choose_succ_succ k 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, p1, p2, p3, p4, p5, p6, p7, p8, p9,
      Nat.choose_zero_right, htop]
    ring

theorem a_wv (m : ℕ) (hm : m ≤ 2) : a m = wv m 0 := by
  have h : a m = Wm m 0 := a_eq m
  rw [h, Wm_small m hm 0 (by norm_num)]

theorem a_big (k : ℕ) :
    a (k + 2) = 48 + 204 * k + 722 * k.choose 2 + 1896 * k.choose 3 + 3581 * k.choose 4 +
      4658 * k.choose 5 + 3987 * k.choose 6 + 2129 * k.choose 7 + 642 * k.choose 8 +
      84 * k.choose 9 := by
  have h : a (k + 2) = Wm (k + 2) 0 := a_eq (k + 2)
  rw [h, Wm_big k 0 (by norm_num)]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := chk_AK
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9,
    Nat.choose_zero_right, Nat.choose_one_right]
  ring

theorem a_small : a 1 = 8 ∧ a 2 = 48 ∧ a 3 = 252 ∧ a 4 = 1178 ∧ a 5 = 4722 ∧ a 6 = 16361 ∧ a 7 = 49811 ∧
    a 8 = 135672 ∧ a 9 = 336189 ∧ a 10 = 768900 ∧ a 11 = 1642668 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (a_wv 1 (by norm_num)).trans chk_A_1
  · exact (a_wv 2 (by norm_num)).trans chk_A_2
  · exact (a_big 1).trans (by decide +kernel)
  · exact (a_big 2).trans (by decide +kernel)
  · exact (a_big 3).trans (by decide +kernel)
  · exact (a_big 4).trans (by decide +kernel)
  · exact (a_big 5).trans (by decide +kernel)
  · exact (a_big 6).trans (by decide +kernel)
  · exact (a_big 7).trans (by decide +kernel)
  · exact (a_big 8).trans (by decide +kernel)
  · exact (a_big 9).trans (by decide +kernel)

theorem choose2 (m : ℕ) :
    (m.choose 2 : ℚ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, Nat.choose_one_right]
    push_cast
    ring

theorem choose3 (m : ℕ) :
    (m.choose 3 : ℚ) = m * (m - 1) * (m - 2) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose2]
    push_cast
    ring

theorem choose4 (m : ℕ) :
    (m.choose 4 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) / 24 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose3]
    push_cast
    ring

theorem choose5 (m : ℕ) :
    (m.choose 5 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) / 120 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose4]
    push_cast
    ring

theorem choose6 (m : ℕ) :
    (m.choose 6 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) / 720 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose5]
    push_cast
    ring

theorem choose7 (m : ℕ) :
    (m.choose 7 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) * (m - 6) / 5040 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose6]
    push_cast
    ring

theorem choose8 (m : ℕ) :
    (m.choose 8 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) * (m - 6) * (m - 7) / 40320 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose7]
    push_cast
    ring

theorem choose9 (m : ℕ) :
    (m.choose 9 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) * (m - 6) * (m - 7) * (m - 8) / 362880 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose8]
    push_cast
    ring

theorem closedQ (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = (14 * (n : ℚ) ^ 9 + 207 * (n : ℚ) ^ 8 + 900 * (n : ℚ) ^ 7 - 210 * (n : ℚ) ^ 6 +
      27678 * (n : ℚ) ^ 5 + 9303 * (n : ℚ) ^ 4 + 179200 * (n : ℚ) ^ 3 - 372180 * (n : ℚ) ^ 2 +
      1062288 * (n : ℚ) - 362880) / 60480 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩ := a_small
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [a_big]
    push_cast
    simp only [choose2, choose3, choose4, choose5, choose6, choose7, choose8, choose9]
    ring

theorem hardin (n : ℕ) (hn : 1 < n) :
    (a n : ℚ) = (1 / 4320) * (n : ℚ) ^ 9 + (23 / 6720) * (n : ℚ) ^ 8 + (5 / 336) * (n : ℚ) ^ 7 -
      (1 / 288) * (n : ℚ) ^ 6 + (659 / 1440) * (n : ℚ) ^ 5 + (443 / 2880) * (n : ℚ) ^ 4 +
      (80 / 27) * (n : ℚ) ^ 3 - (6203 / 1008) * (n : ℚ) ^ 2 + (2459 / 140) * (n : ℚ) - 6 := by
  rw [closedQ n hn]
  ring

theorem recurrence (n : ℕ) (hn : 11 < n) :
    (a n : ℤ) = 10 * a (n - 1) - 45 * a (n - 2) + 120 * a (n - 3) - 210 * a (n - 4) + 252 * a (n - 5) -
      210 * a (n - 6) + 120 * a (n - 7) - 45 * a (n - 8) + 10 * a (n - 9) - a (n - 10) := by
  have h : ((a n : ℤ) : ℚ) = ((10 * a (n - 1) - 45 * a (n - 2) + 120 * a (n - 3) - 210 * a (n - 4) + 252 * a (n - 5) -
      210 * a (n - 6) + 120 * a (n - 7) - 45 * a (n - 8) + 10 * a (n - 9) - a (n - 10) : ℤ) : ℚ) := by
    push_cast
    rw [closedQ n (by omega), closedQ (n - 1) (by omega), closedQ (n - 2) (by omega),
      closedQ (n - 3) (by omega), closedQ (n - 4) (by omega), closedQ (n - 5) (by omega),
      closedQ (n - 6) (by omega), closedQ (n - 7) (by omega), closedQ (n - 8) (by omega),
      closedQ (n - 9) (by omega), closedQ (n - 10) (by omega)]
    push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
      show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega, show 8 ≤ n by omega,
      show 9 ≤ n by omega, show 10 ≤ n by omega]
    ring
  exact_mod_cast h

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 10 =
        X * (8 - 32 * X + 132 * X ^ 2 - 142 * X ^ 3 + 202 * X ^ 4 - 25 * X ^ 5 - 165 * X ^ 6 +
          163 * X ^ 7 - 72 * X ^ 8 + 16 * X ^ 9 - X ^ 10) := by
  set F : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hF
  have key : PowerSeries.mk F * (1 - X) ^ 10 =
      C 1 * (PowerSeries.mk F * X ^ 0) - C 10 * (PowerSeries.mk F * X ^ 1) +
        C 45 * (PowerSeries.mk F * X ^ 2) - C 120 * (PowerSeries.mk F * X ^ 3) +
        C 210 * (PowerSeries.mk F * X ^ 4) - C 252 * (PowerSeries.mk F * X ^ 5) +
        C 210 * (PowerSeries.mk F * X ^ 6) - C 120 * (PowerSeries.mk F * X ^ 7) +
        C 45 * (PowerSeries.mk F * X ^ 8) - C 10 * (PowerSeries.mk F * X ^ 9) +
        C 1 * (PowerSeries.mk F * X ^ 10) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (X : ℚ⟦X⟧) * (8 - 32 * X + 132 * X ^ 2 - 142 * X ^ 3 + 202 * X ^ 4 - 25 * X ^ 5 -
        165 * X ^ 6 + 163 * X ^ 7 - 72 * X ^ 8 + 16 * X ^ 9 - X ^ 10) =
      C 8 * X ^ 1 - C 32 * X ^ 2 + C 132 * X ^ 3 - C 142 * X ^ 4 + C 202 * X ^ 5 -
        C 25 * X ^ 6 - C 165 * X ^ 7 + C 163 * X ^ 8 - C 72 * X ^ 9 + C 16 * X ^ 10 -
        C 1 * X ^ 11 := by
    simp only [map_one, map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩ := a_small
  by_cases hk : k < 12
  · interval_cases k <;> norm_num [hF, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 12 := ⟨k - 12, by omega⟩
    simp only [show 0 ≤ j + 12 by omega, show 1 ≤ j + 12 by omega, show 2 ≤ j + 12 by omega,
      show 3 ≤ j + 12 by omega, show 4 ≤ j + 12 by omega, show 5 ≤ j + 12 by omega,
      show 6 ≤ j + 12 by omega, show 7 ≤ j + 12 by omega, show 8 ≤ j + 12 by omega,
      show 9 ≤ j + 12 by omega, show 10 ≤ j + 12 by omega, show j + 12 - 0 = j + 12 by omega,
      show j + 12 - 1 = j + 11 by omega, show j + 12 - 2 = j + 10 by omega,
      show j + 12 - 3 = j + 9 by omega, show j + 12 - 4 = j + 8 by omega,
      show j + 12 - 5 = j + 7 by omega, show j + 12 - 6 = j + 6 by omega,
      show j + 12 - 7 = j + 5 by omega, show j + 12 - 8 = j + 4 by omega,
      show j + 12 - 9 = j + 3 by omega, show j + 12 - 10 = j + 2 by omega,
      show ¬ (j + 12 = 1) by omega, show ¬ (j + 12 = 2) by omega, show ¬ (j + 12 = 3) by omega,
      show ¬ (j + 12 = 4) by omega, show ¬ (j + 12 = 5) by omega, show ¬ (j + 12 = 6) by omega,
      show ¬ (j + 12 = 7) by omega, show ¬ (j + 12 = 8) by omega, show ¬ (j + 12 = 9) by omega,
      show ¬ (j + 12 = 10) by omega, show ¬ (j + 12 = 11) by omega,
      show ¬ (j + 12 = 0) by omega, show ¬ (j + 11 = 0) by omega, show ¬ (j + 10 = 0) by omega,
      show ¬ (j + 9 = 0) by omega, show ¬ (j + 8 = 0) by omega, show ¬ (j + 7 = 0) by omega,
      show ¬ (j + 6 = 0) by omega, show ¬ (j + 5 = 0) by omega, show ¬ (j + 4 = 0) by omega,
      show ¬ (j + 3 = 0) by omega, show ¬ (j + 2 = 0) by omega, if_true, if_false, hF]
    rw [closedQ (j + 12) (by omega), closedQ (j + 11) (by omega), closedQ (j + 10) (by omega),
      closedQ (j + 9) (by omega), closedQ (j + 8) (by omega), closedQ (j + 7) (by omega),
      closedQ (j + 6) (by omega), closedQ (j + 5) (by omega), closedQ (j + 4) (by omega),
      closedQ (j + 3) (by omega), closedQ (j + 2) (by omega)]
    push_cast
    ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a225977.main :=
  ⟨OMA.Helpers.hardin, OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩
