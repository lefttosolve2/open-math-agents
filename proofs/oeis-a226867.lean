import OMAStatements.S_oeis_a226867

/-!
Proof of Hardin's formula and of Barker's g.f. and recurrence for A226867 (the number of n X 3
arrays of 2 X 2 determinants of the (n+1) X 4 binary arrays with lexicographically nondecreasing
rows and columns).

Rows. A row has the code `rc`, its four entries read as a binary number (`rowOf` is the inverse);
the lexicographic order of rows is the order of the codes (`rowle_iff`).

Letters. The three determinants of two consecutive rows `b` (upper) and `x` (lower) are coded
by the letter `Gl b x`, a number below 27 computed on codes by `dm`; `dec` decodes a letter
(`det_chk`, `dec_inj`). So the array of determinants of `A` is the decoded word `Pw A` of the
letters of its consecutive rows, and `a n` is the number of words `Pw A` (`a_card`).

Sorted arrays. The rows are nondecreasing iff consecutive rows are. For the columns, `csj A j k`
is the state of the comparison of the columns `j` and `k`: 0 if they are equal, 1 if column `j`
is lexicographically smaller, 2 otherwise; a new row `x` at the bottom changes it to
`fstep1 (csj A j k) (x j) (x k)` (`csj_snoc`). The columns are nondecreasing iff the three states
of adjacent columns are at most 1; `fc A` packs them in one number, `fn` and `fok` are the step
and the admissibility test on codes (`sorted_snoc`, `fc_snoc`).

The automaton. The tail `tl A` of an array is the code of (last row, column states). A new row
`x` appends the letter `Gl (last row) x` to `Pw A` (`Pw_snoc`). The sets of tails of the sorted
arrays `A` with a given word `Pw A` are the 77 lists `tails s` of a deterministic automaton
(`tau`; 77 is the dead state; `run` reads a word): `sound` and `complete`, inductions on the
number of rows whose steps are the finite checks `chk_init_a`, `chk_init_b`, `chk_fwd`,
`chk_bwd`. Hence a word is the word of a sorted array iff it leads to a live state
(`image_iff`).

Counting. With `W0 s = 1` for the live states and `T W s = Sum_c W (tau s c)`, removing the
last letter of a word gives `a m = (T^[m] W0) 0` (`a_eq`). Tables give `Wm m = T^[m] W0` for
`m ≤ 2` (`Wm_small`) and vectors `K j` with `K 0 = Wm 2`, `T (K j) = K j + K (j + 1)`,
`K 12 = 0`, so by Pascal's rule `Wm (k + 2) = Sum_{j < 12} C(k, j) K j` (`Wm_big`) and
`a (k + 2) = Sum_{j < 12} C(k, j) K j 0` (`a_big`), which is Hardin's formula for
`n = k + 2 > 1` (`closedQ`). The recurrence for `n > 13` follows by substitution, the g.f. by
comparing coefficients, with `a 1 = 7` from the tables. `controls` lists the first eight terms.
-/

namespace OMA.Helpers

open OMA.S_oeis_a226867 Finset

/-- A row of an n X 4 array. -/
abbrev Row := Fin 4 → Fin 2

/-- The code of a row: its entries read as a binary number. -/
def rc (r : Row) : ℕ := 8 * (r 0).val + 4 * (r 1).val + 2 * (r 2).val + (r 3).val

/-- The entry in column `j` of the row with code `c`. -/
def bitc (c j : ℕ) : ℕ :=
  if j = 0 then c / 8 % 2 else if j = 1 then c / 4 % 2 else if j = 2 then c / 2 % 2 else c % 2

theorem bitc_lt (c j : ℕ) : bitc c j < 2 := by
  unfold bitc
  split_ifs <;> omega

/-- The row with code `c`. -/
def rowOf (c : ℕ) : Row := fun j => ⟨bitc c j.val, bitc_lt c j.val⟩

theorem rc_lt : ∀ r : Row, rc r < 16 := by decide +kernel

theorem rowOf_rc : ∀ r : Row, rowOf (rc r) = r := by decide +kernel

theorem rc_rowOf : ∀ c < 16, rc (rowOf c) = c := by decide +kernel

theorem bit_rc : ∀ r : Row, bitc (rc r) 0 = (r 0).val ∧ bitc (rc r) 1 = (r 1).val ∧
    bitc (rc r) 2 = (r 2).val ∧ bitc (rc r) 3 = (r 3).val := by
  decide +kernel

theorem rc_inj {r s : Row} (h : rc r = rc s) : r = s := by
  rw [← rowOf_rc r, ← rowOf_rc s, h]

/-! ### The lexicographic order -/

theorem lexlt_iff {k : ℕ} (x y : Fin k → Fin 2) :
    toLex x < toLex y ↔ ∃ i, (∀ j, j < i → x j = y j) ∧ x i < y i := Iff.rfl

theorem lexle_iff' {k : ℕ} (x y : Fin k → Fin 2) :
    toLex x ≤ toLex y ↔ toLex x < toLex y ∨ x = y := by
  rw [le_iff_lt_or_eq, toLex_inj]
  exact Iff.rfl

theorem lexlt_irrefl {k : ℕ} (x : Fin k → Fin 2) : ¬ (toLex x < toLex x) := lt_irrefl _

theorem rowlt_chk : ∀ r s : Row,
    (∃ i, (∀ j, j < i → r j = s j) ∧ r i < s i) ↔ rc r < rc s := by
  decide +kernel

theorem rowle_iff (r s : Row) : toLex r ≤ toLex s ↔ rc r ≤ rc s := by
  rw [lexle_iff']
  constructor
  · rintro (h | h)
    · exact ((rowlt_chk r s).mp ((lexlt_iff r s).mp h)).le
    · rw [h]
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl ((lexlt_iff r s).mpr ((rowlt_chk r s).mpr h))
    · exact Or.inr (rc_inj h)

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

/-- The state of the comparison of two words: 0 if they are equal, 1 if the first one is
lexicographically smaller, 2 otherwise. -/
noncomputable def cst {n : ℕ} (u v : Fin n → Fin 2) : ℕ := by
  classical
  exact if u = v then 0 else if toLex u < toLex v then 1 else 2

/-- The state of a comparison after one more letter (`a` for the first word, `b` for the
second). -/
def fstep1 (f a b : ℕ) : ℕ := if f = 0 then (if a = b then 0 else if a < b then 1 else 2) else f

theorem cst_snoc {m : ℕ} (u v : Fin m → Fin 2) (a b : Fin 2) :
    cst (Fin.snoc u a : Fin (m + 1) → Fin 2) (Fin.snoc v b : Fin (m + 1) → Fin 2) =
      fstep1 (cst u v) a.val b.val := by
  classical
  unfold cst fstep1
  by_cases huv : u = v
  · subst huv
    simp only [Fin.snoc_inj, true_and, lex_snoc_lt, lexlt_irrefl, false_or, if_true]
    by_cases h1 : a = b
    · rw [if_pos h1, if_pos (congrArg Fin.val h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (Fin.ext h))]
      by_cases h2 : a < b
      · rw [if_pos h2, if_pos (show a.val < b.val from h2)]
      · rw [if_neg h2, if_neg (show ¬ a.val < b.val from h2)]
  · simp only [Fin.snoc_inj, huv, false_and, if_false, lex_snoc_lt, or_false]
    split_ifs <;> simp_all

theorem cst_le_iff {n : ℕ} (u v : Fin n → Fin 2) : toLex u ≤ toLex v ↔ cst u v ≤ 1 := by
  classical
  rw [lexle_iff']
  unfold cst
  split_ifs with ha hb
  · exact ⟨fun _ => by norm_num, fun _ => Or.inr ha⟩
  · exact ⟨fun _ => by norm_num, fun _ => Or.inl hb⟩
  · constructor
    · rintro (h | h)
      · exact absurd h hb
      · exact absurd h ha
    · intro h
      omega

theorem fstep1_le {f a b : ℕ} (h : fstep1 f a b ≤ 1) : f ≤ 1 := by
  unfold fstep1 at h
  split_ifs at h <;> omega

/-- The state of the comparison of the columns `j` and `k` of `A`. -/
noncomputable def csj {n : ℕ} (A : Fin n → Row) (j k : Fin 4) : ℕ :=
  cst (fun i => A i j) (fun i => A i k)

theorem col_snoc {m : ℕ} (A : Fin m → Row) (x : Row) (j : Fin 4) :
    (fun i => (Fin.snoc A x : Fin (m + 1) → Row) i j) = Fin.snoc (fun i => A i j) (x j) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp
  | cast i => simp

theorem csj_snoc {m : ℕ} (A : Fin m → Row) (x : Row) (j k : Fin 4) :
    csj (Fin.snoc A x : Fin (m + 1) → Row) j k = fstep1 (csj A j k) (x j).val (x k).val := by
  unfold csj
  rw [col_snoc A x j, col_snoc A x k, cst_snoc]

theorem csj_zero (A : Fin 0 → Row) (j k : Fin 4) : csj A j k = 0 := by
  unfold csj cst
  rw [if_pos (funext fun i => Fin.elim0 i)]

theorem csj_one (A : Fin 1 → Row) (j k : Fin 4) :
    csj A j k = fstep1 0 (A 0 j).val (A 0 k).val := by
  have h := csj_snoc (Fin.init A) (A (Fin.last 0)) j k
  rw [Fin.snoc_init_self, csj_zero] at h
  exact h

theorem colsMono_iff {n : ℕ} (A : Fin n → Row) :
    Monotone (fun j => toLex (fun i => A i j)) ↔
      csj A 0 1 ≤ 1 ∧ csj A 1 2 ≤ 1 ∧ csj A 2 3 ≤ 1 := by
  rw [Fin.monotone_iff_le_succ]
  constructor
  · intro h
    exact ⟨(cst_le_iff _ _).mp (h 0), (cst_le_iff _ _).mp (h 1), (cst_le_iff _ _).mp (h 2)⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · exact (cst_le_iff _ _).mpr h0
    · exact (cst_le_iff _ _).mpr h1
    · exact (cst_le_iff _ _).mpr h2

/-- The three states of the comparisons of adjacent columns, packed in one number. -/
noncomputable def fc {n : ℕ} (A : Fin n → Row) : ℕ :=
  4 * csj A 0 1 + 2 * csj A 1 2 + csj A 2 3

/-- The packed column states after a new row with code `c`. -/
def fn (f c : ℕ) : ℕ :=
  4 * fstep1 (f / 4) (bitc c 0) (bitc c 1) + 2 * fstep1 (f / 2 % 2) (bitc c 1) (bitc c 2) +
    fstep1 (f % 2) (bitc c 2) (bitc c 3)

/-- A new row with code `c` keeps the columns nondecreasing. -/
def fok (f c : ℕ) : Prop :=
  fstep1 (f / 4) (bitc c 0) (bitc c 1) ≤ 1 ∧ fstep1 (f / 2 % 2) (bitc c 1) (bitc c 2) ≤ 1 ∧
    fstep1 (f % 2) (bitc c 2) (bitc c 3) ≤ 1

instance (f c : ℕ) : Decidable (fok f c) := by
  unfold fok
  infer_instance

theorem fcode (a b c : ℕ) (_ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    (4 * a + 2 * b + c) / 4 = a ∧ (4 * a + 2 * b + c) / 2 % 2 = b ∧
      (4 * a + 2 * b + c) % 2 = c := by
  omega

theorem rowsMono_snoc {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    Monotone (fun i => toLex ((Fin.snoc A x : Fin (m + 2) → Row) i)) ↔
      Monotone (fun i => toLex (A i)) ∧ toLex (A (Fin.last m)) ≤ toLex x := by
  rw [Fin.monotone_iff_le_succ, Fin.monotone_iff_le_succ, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.succ_castSucc]

theorem sorted_snoc {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    Sorted (Fin.snoc A x : Fin (m + 2) → Row) ↔
      Sorted A ∧ rc (A (Fin.last m)) ≤ rc x ∧ fok (fc A) (rc x) := by
  obtain ⟨b0, b1, b2, b3⟩ := bit_rc x
  unfold Sorted
  rw [rowsMono_snoc, colsMono_iff, colsMono_iff, csj_snoc, csj_snoc, csj_snoc, rowle_iff]
  unfold fok fc
  rw [b0, b1, b2, b3]
  generalize csj A 0 1 = c0
  generalize csj A 1 2 = c1
  generalize csj A 2 3 = c2
  constructor
  · rintro ⟨⟨hm, hle⟩, h0, h1, h2⟩
    have l0 := fstep1_le h0
    have l1 := fstep1_le h1
    have l2 := fstep1_le h2
    obtain ⟨e0, e1, e2⟩ := fcode c0 c1 c2 l0 l1 l2
    rw [e0, e1, e2]
    exact ⟨⟨hm, l0, l1, l2⟩, hle, h0, h1, h2⟩
  · rintro ⟨⟨hm, l0, l1, l2⟩, hle, hf⟩
    obtain ⟨e0, e1, e2⟩ := fcode c0 c1 c2 l0 l1 l2
    rw [e0, e1, e2] at hf
    exact ⟨⟨hm, hle⟩, hf⟩

theorem fc_snoc {m : ℕ} (A : Fin m → Row) (x : Row) (h0 : csj A 0 1 ≤ 1) (h1 : csj A 1 2 ≤ 1)
    (h2 : csj A 2 3 ≤ 1) : fc (Fin.snoc A x : Fin (m + 1) → Row) = fn (fc A) (rc x) := by
  obtain ⟨b0, b1, b2, b3⟩ := bit_rc x
  obtain ⟨e0, e1, e2⟩ := fcode _ _ _ h0 h1 h2
  unfold fn
  rw [b0, b1, b2, b3]
  unfold fc
  rw [csj_snoc, csj_snoc, csj_snoc, e0, e1, e2]

theorem fc_one (A : Fin 1 → Row) : fc A = fn 0 (rc (A 0)) := by
  have h := fc_snoc (Fin.init A) (A (Fin.last 0)) (by simp [csj_zero]) (by simp [csj_zero])
    (by simp [csj_zero])
  have hz : fc (Fin.init A) = 0 := by simp [fc, csj_zero]
  rw [Fin.snoc_init_self, hz] at h
  exact h

theorem sorted_one (A : Fin 1 → Row) : Sorted A ↔ fok 0 (rc (A 0)) := by
  obtain ⟨b0, b1, b2, b3⟩ := bit_rc (A 0)
  have hf : fok 0 (rc (A 0)) ↔ (fstep1 0 (A 0 0).val (A 0 1).val ≤ 1 ∧
      fstep1 0 (A 0 1).val (A 0 2).val ≤ 1 ∧ fstep1 0 (A 0 2).val (A 0 3).val ≤ 1) := by
    unfold fok
    simp only [b0, b1, b2, b3, Nat.zero_div, Nat.zero_mod]
  unfold Sorted
  rw [hf, colsMono_iff, csj_one, csj_one, csj_one]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i j _ => ?_, h⟩
    rw [Subsingleton.elim i j]

theorem cs_le_of_sorted {n : ℕ} (A : Fin n → Row) (h : Sorted A) :
    csj A 0 1 ≤ 1 ∧ csj A 1 2 ≤ 1 ∧ csj A 2 3 ≤ 1 :=
  (colsMono_iff A).mp h.2

theorem fc_lt {n : ℕ} (A : Fin n → Row) (h : Sorted A) : fc A < 8 := by
  obtain ⟨h0, h1, h2⟩ := cs_le_of_sorted A h
  unfold fc
  omega

/-! ### Letters: the determinants of two consecutive rows -/

/-- The letter of two consecutive rows with codes `b` (upper) and `x` (lower): the three
determinants, each increased by 1, read as a number in base 3. -/
def dm (b x : ℕ) : ℕ :=
  9 * (1 + bitc b 0 * bitc x 1 - bitc b 1 * bitc x 0) +
    3 * (1 + bitc b 1 * bitc x 2 - bitc b 2 * bitc x 1) +
    (1 + bitc b 2 * bitc x 3 - bitc b 3 * bitc x 2)

theorem dm_lt : ∀ b < 16, ∀ x < 16, dm b x < 27 := by
  decide +kernel

/-- The letter of two consecutive rows. -/
def Gl (b x : Row) : Fin 27 := ⟨dm (rc b) (rc x), dm_lt _ (rc_lt b) _ (rc_lt x)⟩

/-- The determinant in column `j` coded by the letter `g`. -/
def dec (g : ℕ) (j : Fin 3) : ℤ :=
  ((if j.val = 0 then g / 9 % 3 else if j.val = 1 then g / 3 % 3 else g % 3 : ℕ) : ℤ) - 1

theorem det_chk : ∀ (b x : Row) (j : Fin 3),
    ((b j.castSucc).val : ℤ) * ((x j.succ).val : ℤ) -
      ((b j.succ).val : ℤ) * ((x j.castSucc).val : ℤ) = dec (dm (rc b) (rc x)) j := by
  decide +kernel

theorem dec_inj : ∀ g < 27, ∀ g' < 27, (∀ j : Fin 3, dec g j = dec g' j) → g = g' := by
  decide +kernel

/-- The word of the letters of the consecutive rows of an array. -/
def Pw {m : ℕ} (A : Fin (m + 1) → Row) : Fin m → Fin 27 := fun i => Gl (A i.castSucc) (A i.succ)

/-- The array of determinants coded by a word. -/
def decArr {m : ℕ} (w : Fin m → Fin 27) : Fin m → Fin 3 → ℤ := fun i j => dec (w i).val j

theorem decArr_inj {m : ℕ} : Function.Injective (decArr (m := m)) := by
  intro w w' h
  funext i
  apply Fin.ext
  exact dec_inj _ (w i).isLt _ (w' i).isLt (fun j => congrFun (congrFun h i) j)

theorem detArr_eq {m : ℕ} (A : Fin (m + 1) → Row) : detArr A = decArr (Pw A) := by
  funext i j
  exact det_chk (A i.castSucc) (A i.succ) j

theorem Pw_snoc {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    Pw (Fin.snoc A x : Fin (m + 2) → Row) = Fin.snoc (Pw A) (Gl (A (Fin.last m)) x) := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    show Gl ((Fin.snoc A x : Fin (m + 2) → Row) (Fin.last m).castSucc)
      ((Fin.snoc A x : Fin (m + 2) → Row) (Fin.last m).succ) = _
    rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  | cast i =>
    rw [Fin.snoc_castSucc]
    show Gl ((Fin.snoc A x : Fin (m + 2) → Row) i.castSucc.castSucc)
      ((Fin.snoc A x : Fin (m + 2) → Row) i.castSucc.succ) = Gl (A i.castSucc) (A i.succ)
    rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]

/-! ### The automaton -/

/-- The code of a tail: the last row (`b`) and the packed column states (`f`). -/
def tc (b f : ℕ) : ℕ := 8 * b + f

theorem tc_dec (b f : ℕ) (hf : f < 8) : tc b f / 8 = b ∧ tc b f % 8 = f := by
  unfold tc
  omega

/-- The tail of an array with at least one row. -/
noncomputable def tl {m : ℕ} (A : Fin (m + 1) → Row) : ℕ := tc (rc (A (Fin.last m))) (fc A)

theorem tl_snoc {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) (hA : Sorted A) :
    tl (Fin.snoc A x : Fin (m + 2) → Row) = tc (rc x) (fn (fc A) (rc x)) := by
  obtain ⟨h0, h1, h2⟩ := cs_le_of_sorted A hA
  unfold tl
  rw [Fin.snoc_last, fc_snoc A x h0 h1 h2]

theorem tl_one (A : Fin 1 → Row) : tl A = tc (rc (A 0)) (fn 0 (rc (A 0))) := by
  have h : tl A = tc (rc (A 0)) (fc A) := rfl
  rw [h, fc_one]

/-- The tails of the 77 live states. -/
def TS : List (List ℕ) :=
  [[0, 9, 26, 60, 120],
   [68, 124],
   [77],
   [94],
   [38, 62, 98, 122],
   [47, 107],
   [19, 27, 53, 61, 113, 121],
   [68, 77, 94, 124],
   [124],
   [87, 95],
   [117, 125],
   [102, 126],
   [111],
   [102],
   [70, 79, 102, 111, 126],
   [79],
   [94, 126],
   [38, 47, 62, 98, 107, 122],
   [62, 122],
   [71, 79, 103, 111],
   [87, 95, 119, 127],
   [55, 63, 115, 123],
   [117],
   [69, 117, 125],
   [77, 125],
   [87],
   [95],
   [55, 115],
   [39, 55, 63, 99, 115, 123],
   [47, 63, 107, 123],
   [27, 61, 121],
   [119],
   [103, 119, 127],
   [111, 127],
   [125],
   [102, 111, 126],
   [126],
   [119, 127],
   [102, 111],
   [70, 79, 94, 102, 111, 126],
   [102, 103, 111, 126],
   [103, 111],
   [70, 71, 79, 102, 103, 111, 126],
   [70, 126],
   [71, 79, 87, 95, 103, 111],
   [103, 111, 119, 127],
   [95, 127],
   [103],
   [71, 119, 127],
   [79, 127],
   [63, 123],
   [69, 77, 87, 95, 117, 125],
   [103, 119],
   [103, 127],
   [71, 119],
   [71, 79, 103, 111, 119, 127],
   [39, 47, 55, 63, 99, 107, 115, 123],
   [71, 79, 103, 111, 127],
   [69, 125],
   [39, 63, 99, 123],
   [127],
   [119, 126, 127],
   [70, 71, 79, 87, 94, 95, 102, 103, 111, 126],
   [102, 103, 111, 119, 126, 127],
   [70, 79, 94, 126],
   [71, 79, 87, 95, 119, 127],
   [71, 127],
   [95, 125],
   [103, 111, 119],
   [103, 111, 127],
   [71, 79, 87, 95, 119],
   [71, 79, 87, 95, 103, 111, 119, 127],
   [71, 79, 87, 95, 103, 111, 127],
   [69, 77, 87, 95, 125],
   [39, 47, 63, 99, 107, 123],
   [102, 103, 119, 126, 127],
   [71, 79, 87, 95, 127]]

/-- The transitions of the 77 live states on the letters 0..26 (77 is the dead state). -/
def TT : List (List ℕ) :=
  [[77, 77, 77, 77, 1, 2, 77, 3, 77, 77, 4, 5, 6, 0, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77,
    77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 7, 77, 77, 77, 77, 77, 77, 77, 77, 8,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 2, 77, 77, 77, 77, 77, 77, 77, 10, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 3, 77, 77, 77, 77, 77, 11, 12, 77, 77,
    77, 77, 77, 77],
   [77, 13, 12, 77, 14, 15, 77, 16, 77, 77, 77, 77, 77, 17, 77, 77, 18, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 19, 77, 20, 77, 77, 77, 77, 77, 77, 5, 77, 21, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 22, 23, 24, 25, 9, 26, 27, 28, 29, 77, 6, 30, 77, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 7, 77, 77, 77, 77, 77, 11, 12, 10, 8, 77,
    77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 8, 77, 77, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 26, 77, 77, 77, 31, 32, 33, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 10, 34, 77, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 35, 77, 77, 36, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 12, 77, 37, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 38, 77, 77, 36, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 39, 77, 37, 36, 77, 77, 77, 77, 37, 40,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 15, 77, 77, 77, 77, 77, 77, 77, 37, 41,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 16, 77, 77, 77, 77, 77, 11, 12, 77, 77,
    77, 77, 77, 77],
   [77, 13, 12, 77, 42, 15, 20, 16, 77, 77, 77, 77, 77, 17, 77, 21, 18, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 13, 12, 77, 43, 15, 77, 3, 77, 77, 77, 77, 77, 18, 77, 77, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 44, 77, 37, 37, 77, 77, 77, 77, 37, 45,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 20, 46, 77, 77, 77, 31, 32, 33, 77, 77,
    77, 77, 77, 77],
   [77, 47, 12, 31, 48, 49, 25, 9, 26, 77, 77, 77, 77, 21, 50, 77, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 22, 34, 77, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 51, 34, 77, 77, 77, 77, 77, 77, 77, 10,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 24, 77, 77, 77, 77, 77, 77, 77, 10, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 25, 26, 77, 77, 77, 77, 52, 33, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 26, 77, 77, 77, 77, 31, 53, 12, 77, 77,
    77, 77, 77, 77],
   [77, 47, 12, 77, 54, 49, 77, 25, 26, 77, 77, 77, 77, 27, 50, 77, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 47, 12, 31, 55, 49, 25, 20, 26, 77, 77, 77, 77, 56, 50, 77, 21, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 47, 12, 31, 57, 15, 20, 26, 77, 77, 77, 77, 77, 29, 77, 21, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 22, 58, 2, 25, 26, 77, 27, 59, 5, 77, 30, 77, 77, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 31, 60, 77, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 45, 60, 77, 37, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 33, 77, 37, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 34, 77, 77, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 35, 77, 37, 36, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 36, 77, 77, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 37, 60, 77, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 38, 77, 37, 36, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 39, 77, 37, 36, 77, 77, 11, 12, 37, 40,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 40, 77, 37, 61, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 41, 77, 37, 37, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 62, 77, 37, 61, 77, 77, 77, 77, 37, 63,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 64, 77, 77, 77, 77, 77, 77, 77, 77, 35,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 44, 26, 37, 37, 77, 31, 32, 33, 37, 45,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 45, 60, 37, 37, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 46, 77, 77, 77, 77, 31, 53, 12, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 41, 77, 77, 37, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 65, 60, 77, 77, 77, 77, 77, 77, 77, 45,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 49, 77, 77, 77, 77, 77, 77, 77, 37, 41,
    77, 77, 77, 77],
   [77, 47, 12, 31, 66, 15, 25, 26, 77, 77, 77, 77, 77, 50, 77, 77, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 51, 67, 77, 77, 77, 31, 32, 33, 10, 10,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 68, 60, 77, 37, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 69, 77, 77, 37, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 70, 60, 77, 77, 77, 77, 77, 77, 77, 45,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 71, 60, 37, 37, 77, 77, 77, 77, 37, 45,
    77, 77, 77, 77],
   [77, 47, 12, 31, 55, 49, 20, 20, 26, 77, 77, 77, 77, 56, 50, 21, 21, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 72, 77, 37, 37, 77, 77, 77, 77, 37, 45,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 73, 77, 77, 77, 77, 77, 77, 77, 77, 10,
    77, 77, 77, 77],
   [77, 47, 12, 31, 57, 15, 25, 20, 77, 77, 77, 77, 77, 74, 77, 77, 21, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 60, 77, 77, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 61, 60, 77, 77, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 62, 26, 37, 61, 77, 31, 75, 33, 37, 63,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 63, 60, 37, 61, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 64, 77, 77, 77, 77, 77, 11, 12, 37, 40,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 65, 46, 77, 77, 77, 31, 32, 33, 37, 45,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 76, 77, 77, 77, 77, 77, 77, 77, 77, 45,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 67, 77, 77, 77, 77, 31, 53, 12, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 68, 60, 37, 37, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 69, 77, 37, 37, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 70, 46, 77, 77, 77, 31, 32, 33, 37, 45,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 71, 46, 37, 37, 77, 31, 32, 33, 37, 45,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 72, 26, 37, 37, 77, 31, 32, 33, 37, 45,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 73, 26, 77, 77, 77, 31, 32, 33, 10, 10,
    77, 77, 77, 77],
   [77, 47, 12, 31, 57, 15, 20, 20, 77, 77, 77, 77, 77, 74, 77, 21, 21, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 63, 60, 77, 61, 77, 77, 77, 77, 77, 77,
    77, 77, 77, 77],
   [77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 9, 76, 26, 77, 77, 77, 31, 32, 33, 37, 45,
    77, 77, 77, 77]]

/-- The tails of the state `s` (none for the dead state 77). -/
def tails (s : ℕ) : List ℕ := if s < 77 then TS.getD s [] else []

/-- The transition of the automaton (77 is the dead state). -/
def tau (s g : ℕ) : ℕ := if s < 77 ∧ g < 27 then (TT.getD s []).getD g 77 else 77

/-- The automaton read on a word of letters. -/
def run : (m : ℕ) → (Fin m → Fin 27) → ℕ
  | 0, _ => 0
  | m + 1, β => tau (run m (Fin.init β)) (β (Fin.last m)).val

theorem run_snoc {m : ℕ} (β : Fin m → Fin 27) (γ : Fin 27) :
    run (m + 1) (Fin.snoc β γ) = tau (run m β) γ.val := by
  show tau (run m (Fin.init (Fin.snoc β γ : Fin (m + 1) → Fin 27)))
    ((Fin.snoc β γ : Fin (m + 1) → Fin 27) (Fin.last m)).val = _
  rw [Fin.init_snoc, Fin.snoc_last]

theorem chk_init_a : ∀ r < 16, fok 0 r → tc r (fn 0 r) ∈ tails 0 := by
  decide +kernel

theorem chk_init_b : ∀ t ∈ tails 0, fok 0 (t / 8) ∧ t / 8 < 16 ∧ t % 8 = fn 0 (t / 8) := by
  decide +kernel

theorem chk_fwd : ∀ s < 77, ∀ t ∈ tails s, ∀ x < 16, t / 8 ≤ x → fok (t % 8) x →
    tc x (fn (t % 8) x) ∈ tails (tau s (dm (t / 8) x)) := by
  decide +kernel

theorem chk_bwd : ∀ s < 77, ∀ g < 27, ∀ u ∈ tails (tau s g), ∃ t ∈ tails s,
    u / 8 < 16 ∧ t / 8 ≤ u / 8 ∧ dm (t / 8) (u / 8) = g ∧ fok (t % 8) (u / 8) ∧
      u = tc (u / 8) (fn (t % 8) (u / 8)) := by
  decide +kernel

theorem chk_ne : ∀ s < 77, tails s ≠ [] := by
  decide +kernel

theorem lt_of_mem {s t : ℕ} (h : t ∈ tails s) : s < 77 := by
  by_contra hs
  unfold tails at h
  rw [if_neg hs] at h
  exact absurd h List.not_mem_nil

theorem sound : ∀ (m : ℕ) (A : Fin (m + 1) → Row), Sorted A → tl A ∈ tails (run m (Pw A)) := by
  intro m
  induction m with
  | zero =>
    intro A hA
    rw [sorted_one] at hA
    rw [tl_one]
    exact chk_init_a (rc (A 0)) (rc_lt _) hA
  | succ m ih =>
    intro A hA
    obtain ⟨A0, x, rfl⟩ : ∃ (A0 : Fin (m + 1) → Row) (x : Row), A = Fin.snoc A0 x :=
      ⟨Fin.init A, A (Fin.last _), (Fin.snoc_init_self A).symm⟩
    rw [sorted_snoc] at hA
    obtain ⟨hA0, hle, hf⟩ := hA
    have ih' := ih A0 hA0
    rw [Pw_snoc, run_snoc, tl_snoc A0 x hA0]
    have key := chk_fwd _ (lt_of_mem ih') (tl A0) ih' (rc x) (rc_lt x)
    obtain ⟨d1, d2⟩ := tc_dec (rc (A0 (Fin.last m))) (fc A0) (fc_lt A0 hA0)
    unfold tl at key
    rw [d1, d2] at key
    exact key hle hf

theorem complete : ∀ (m : ℕ) (β : Fin m → Fin 27) (t : ℕ), t ∈ tails (run m β) →
    ∃ A : Fin (m + 1) → Row, Sorted A ∧ Pw A = β ∧ tl A = t := by
  intro m
  induction m with
  | zero =>
    intro β t ht
    obtain ⟨h1, hr, h3⟩ := chk_init_b t ht
    refine ⟨fun _ => rowOf (t / 8), ?_, ?_, ?_⟩
    · rw [sorted_one, rc_rowOf _ hr]
      exact h1
    · funext i
      exact Fin.elim0 i
    · rw [tl_one, rc_rowOf _ hr]
      unfold tc
      omega
  | succ m ih =>
    intro β u hu
    obtain ⟨β0, γ, rfl⟩ : ∃ (β0 : Fin m → Fin 27) (γ : Fin 27), β = Fin.snoc β0 γ :=
      ⟨Fin.init β, β (Fin.last _), (Fin.snoc_init_self β).symm⟩
    rw [run_snoc] at hu
    have hs : run m β0 < 77 := by
      by_contra h
      have : tau (run m β0) γ.val = 77 := by
        unfold tau
        rw [if_neg (by omega)]
      rw [this] at hu
      exact absurd (lt_of_mem hu) (lt_irrefl _)
    obtain ⟨t, ht, hx, c1, c3, c2, c4⟩ := chk_bwd _ hs γ.val γ.isLt u hu
    obtain ⟨A0, hA0, hP, htl⟩ := ih β0 t ht
    obtain ⟨d1, d2⟩ := tc_dec (rc (A0 (Fin.last m))) (fc A0) (fc_lt A0 hA0)
    unfold tl at htl
    rw [htl] at d1 d2
    refine ⟨Fin.snoc A0 (rowOf (u / 8)), ?_, ?_, ?_⟩
    · rw [sorted_snoc, rc_rowOf _ hx]
      refine ⟨hA0, ?_, ?_⟩
      · rw [← d1]
        exact c1
      · rw [← d2]
        exact c2
    · rw [Pw_snoc, hP]
      congr 1
      apply Fin.ext
      show dm (rc (A0 (Fin.last m))) (rc (rowOf (u / 8))) = γ.val
      rw [rc_rowOf _ hx, ← d1]
      exact c3
    · rw [tl_snoc A0 _ hA0, rc_rowOf _ hx, ← d2]
      exact c4.symm

theorem image_iff (m : ℕ) (β : Fin m → Fin 27) :
    (∃ A : Fin (m + 1) → Fin 4 → Fin 2, Sorted A ∧ Pw A = β) ↔ run m β < 77 := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact lt_of_mem (sound m A hA)
  · intro h
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (chk_ne _ h)
    obtain ⟨A, hA, hP, -⟩ := complete m β t ht
    exact ⟨A, hA, hP⟩

/-! ### Counting -/

theorem card_eq_sum {α : Type*} [Fintype α] [DecidableEq α] (I : Finset α) :
    I.card = ∑ x, if x ∈ I then 1 else 0 := by
  rw [← Finset.card_filter, Finset.filter_univ_mem]

theorem sum_snoc (m : ℕ) (F : (Fin m → Fin 27) → Fin 27 → ℕ) :
    ∑ B : Fin (m + 1) → Fin 27, F (Fin.init B) (B (Fin.last m)) =
      ∑ β : Fin m → Fin 27, ∑ γ : Fin 27, F β γ := by
  calc ∑ B : Fin (m + 1) → Fin 27, F (Fin.init B) (B (Fin.last m))
      = ∑ p : Fin 27 × (Fin m → Fin 27), F p.2 p.1 :=
        (Fintype.sum_equiv (Fin.snocEquiv (fun _ => Fin 27)) (fun p => F p.2 p.1) _
          (fun p => by
            rw [show (Fin.snocEquiv (fun _ => Fin 27)) p = Fin.snoc p.2 p.1 from rfl,
              Fin.init_snoc, Fin.snoc_last])).symm
    _ = ∑ γ : Fin 27, ∑ β : Fin m → Fin 27, F β γ :=
        Fintype.sum_prod_type' (fun γ β => F β γ)
    _ = ∑ β : Fin m → Fin 27, ∑ γ : Fin 27, F β γ := Finset.sum_comm

theorem chk_tau : ∀ s < 77, ∀ g < 27, (TT.getD s []).getD g 77 < 78 := by
  decide +kernel

theorem tau_lt (s g : ℕ) : tau s g < 78 := by
  unfold tau
  split_ifs with h
  · exact chk_tau s h.1 g h.2
  · norm_num

/-- 1 for the live states, 0 for the dead state. -/
def W0 (s : ℕ) : ℕ := if s < 77 then 1 else 0

/-- One step back: the sum of `W` over the 27 successors of a state. -/
def T (W : ℕ → ℕ) (s : ℕ) : ℕ := ∑ c ∈ range 27, W (tau s c)

/-- The sum of `W` over the states reached by all words of length `m`. -/
def PW (m : ℕ) (W : ℕ → ℕ) : ℕ := ∑ β : Fin m → Fin 27, W (run m β)

theorem PW_zero (W : ℕ → ℕ) : PW 0 W = W 0 := by
  unfold PW
  rw [Fintype.sum_unique]
  exact rfl

theorem PW_succ (m : ℕ) (W : ℕ → ℕ) : PW (m + 1) W = PW m (T W) := by
  have h1 : PW (m + 1) W = ∑ β : Fin m → Fin 27, ∑ γ : Fin 27, W (tau (run m β) γ.val) :=
    sum_snoc m (fun β γ => W (tau (run m β) γ.val))
  rw [h1]
  show _ = ∑ β : Fin m → Fin 27, ∑ c ∈ range 27, W (tau (run m β) c)
  exact Finset.sum_congr rfl fun β _ =>
    Fin.sum_univ_eq_sum_range (fun c => W (tau (run m β) c)) 27

theorem PW_eq : ∀ (m : ℕ) (W : ℕ → ℕ), PW m W = (T^[m] W) 0 := by
  intro m
  induction m with
  | zero =>
    intro W
    exact PW_zero W
  | succ m ih =>
    intro W
    exact (PW_succ m W).trans (ih (T W))

theorem a_card (m : ℕ) : a m = ∑ β : Fin m → Fin 27, if run m β < 77 then 1 else 0 := by
  classical
  have h0 : a m = ((Finset.univ.filter
      (fun A : Fin (m + 1) → Fin 4 → Fin 2 => Sorted A)).image Pw).card := by
    unfold a
    rw [← Finset.card_image_of_injective (Finset.image Pw _) decArr_inj, Finset.image_image]
    exact congrArg Finset.card (Finset.image_congr (fun A _ => detArr_eq A))
  have hmem : ∀ β : Fin m → Fin 27,
      β ∈ (Finset.univ.filter (fun A : Fin (m + 1) → Fin 4 → Fin 2 => Sorted A)).image Pw ↔
        run m β < 77 := by
    intro β
    rw [Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact image_iff m β
  rw [h0, card_eq_sum]
  exact Finset.sum_congr rfl fun β _ => if_congr (hmem β) rfl rfl

theorem a_eq (m : ℕ) : a m = (T^[m] W0) 0 := by
  rw [a_card]
  exact PW_eq m W0

/-- `Wm m s`: the number of words of length `m` that lead from the state `s` to a live state. -/
def Wm (m : ℕ) : ℕ → ℕ := T^[m] W0

theorem Wm_succ (m s : ℕ) : Wm (m + 1) s = ∑ c ∈ range 27, Wm m (tau s c) :=
  congrFun (Function.iterate_succ_apply' T m W0) s

/-- The numbers `Wm m s` for `m ≤ 2` and the live states `s`. -/
def WV : List (List ℕ) :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [7, 2, 3, 3, 7, 4, 11, 6, 1, 5, 2, 2, 2, 2, 6, 4, 3, 9, 6, 6, 5, 10, 2, 3, 3, 4, 4, 8, 11, 9,
    9, 2, 3, 2, 1, 3, 1, 2, 3, 8, 3, 3, 6, 2, 10, 4, 4, 2, 3, 4, 8, 8, 3, 2, 3, 7, 12, 6, 2,
    9, 1, 2, 10, 4, 6, 8, 2, 4, 4, 3, 8, 10, 10, 8, 10, 3, 8],
   [37, 7, 10, 7, 32, 25, 69, 18, 1, 16, 3, 4, 4, 4, 21, 14, 7, 47, 19, 25, 16, 44, 3, 11, 10,
    13, 10, 35, 60, 44, 45, 3, 7, 4, 1, 6, 1, 3, 6, 25, 7, 7, 25, 9, 36, 9, 10, 5, 13, 14,
    28, 28, 7, 5, 13, 26, 71, 25, 10, 45, 1, 3, 36, 9, 20, 30, 12, 10, 9, 7, 30, 36, 36, 28,
    56, 7, 30]]

/-- The coefficients `K j s` of `Wm (k + 2) s = Sum_j C(k, j) K j s`. -/
def KT : List (List ℕ) :=
  [[37, 7, 10, 7, 32, 25, 69, 18, 1, 16, 3, 4, 4, 4, 21, 14, 7, 47, 19, 25, 16, 44, 3, 11, 10,
    13, 10, 35, 60, 44, 45, 3, 7, 4, 1, 6, 1, 3, 6, 25, 7, 7, 25, 9, 36, 9, 10, 5, 13, 14,
    28, 28, 7, 5, 13, 26, 71, 25, 10, 45, 1, 3, 36, 9, 20, 30, 12, 10, 9, 7, 30, 36, 36, 28,
    56, 7, 30],
   [150, 12, 19, 8, 84, 85, 247, 28, 0, 24, 1, 3, 3, 3, 34, 26, 8, 133, 38, 45, 24, 106, 1, 21,
    19, 21, 12, 87, 174, 121, 151, 1, 6, 3, 0, 4, 0, 1, 4, 38, 6, 6, 45, 17, 58, 7, 12, 5,
    27, 26, 61, 46, 6, 5, 27, 45, 210, 45, 21, 135, 0, 1, 58, 7, 34, 52, 27, 12, 7, 6, 52,
    58, 58, 46, 171, 6, 52],
   [455, 16, 25, 6, 161, 175, 631, 31, 0, 22, 0, 1, 1, 1, 36, 31, 6, 253, 57, 47, 22, 180, 0,
    26, 25, 21, 9, 155, 340, 222, 381, 0, 2, 1, 0, 1, 0, 0, 1, 38, 2, 2, 47, 21, 56, 2, 9, 2,
    32, 31, 95, 48, 2, 2, 32, 47, 413, 47, 26, 267, 0, 0, 56, 2, 37, 54, 32, 9, 2, 2, 54, 56,
    56, 48, 340, 2, 54],
   [1014, 15, 22, 2, 224, 249, 1201, 24, 0, 12, 0, 0, 0, 0, 26, 24, 2, 345, 60, 33, 12, 213, 0,
    22, 22, 12, 3, 191, 481, 292, 678, 0, 0, 0, 0, 0, 0, 0, 0, 26, 0, 0, 33, 17, 36, 0, 3, 0,
    24, 24, 96, 34, 0, 0, 24, 33, 589, 33, 22, 377, 0, 0, 36, 0, 26, 36, 24, 3, 0, 0, 36, 36,
    36, 34, 485, 0, 36],
   [1713, 9, 12, 0, 233, 258, 1713, 12, 0, 3, 0, 0, 0, 0, 12, 12, 0, 344, 43, 15, 3, 171, 0, 12,
    12, 3, 0, 159, 501, 285, 876, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 15, 9, 15, 0, 0, 0, 12,
    12, 63, 15, 0, 0, 12, 15, 606, 15, 12, 402, 0, 0, 15, 0, 12, 15, 12, 0, 0, 0, 15, 15, 15,
    15, 507, 0, 15],
   [2225, 3, 3, 0, 178, 189, 1851, 3, 0, 0, 0, 0, 0, 0, 3, 3, 0, 244, 21, 3, 0, 93, 0, 3, 3, 0,
    0, 90, 372, 201, 846, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 3, 3, 0, 0, 0, 3, 3, 27, 3, 0,
    0, 3, 3, 438, 3, 3, 309, 0, 0, 3, 0, 3, 3, 3, 0, 0, 0, 3, 3, 3, 3, 375, 0, 3],
   [2224, 0, 0, 0, 93, 96, 1515, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 6, 0, 0, 33, 0, 0, 0, 0, 0,
    33, 192, 99, 594, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0,
    0, 219, 0, 0, 165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0],
   [1704, 0, 0, 0, 33, 33, 918, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39, 0, 0, 0, 6, 0, 0, 0, 0, 0, 6,
    66, 33, 294, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    72, 0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66, 0, 0],
   [984, 0, 0, 0, 6, 6, 399, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12,
    6, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0,
    0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0],
   [411, 0, 0, 0, 0, 0, 117, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [117, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The table of the numbers `Wm m s` for `m ≤ 2` (0 for the dead state). -/
def wv (m s : ℕ) : ℕ := (WV.getD m []).getD s 0

/-- The table of the coefficients `K j s` (0 for the dead state). -/
def K (j s : ℕ) : ℕ := (KT.getD j []).getD s 0

theorem chk_w0 : ∀ s < 78, W0 s = wv 0 s := by
  decide +kernel

theorem chk_wv : ∀ m < 2, ∀ s < 78, (∑ c ∈ range 27, wv m (tau s c)) = wv (m + 1) s := by
  decide +kernel

theorem chk_K0 : ∀ s < 78, K 0 s = wv 2 s := by
  decide +kernel

theorem chk_K : ∀ j < 12, ∀ s < 78,
    (∑ c ∈ range 27, K j (tau s c)) = K j s + K (j + 1) s := by
  decide +kernel

theorem chk_A : wv 0 0 = 1 ∧ wv 1 0 = 7 := by
  decide +kernel

theorem chk_AK : K 0 0 = 37 ∧ K 1 0 = 150 ∧ K 2 0 = 455 ∧ K 3 0 = 1014 ∧ K 4 0 = 1713 ∧
    K 5 0 = 2225 ∧ K 6 0 = 2224 ∧ K 7 0 = 1704 ∧ K 8 0 = 984 ∧ K 9 0 = 411 ∧ K 10 0 = 117 ∧
    K 11 0 = 18 := by
  decide +kernel

theorem K_twelve (s : ℕ) : K 12 s = 0 := rfl

theorem Wm_small : ∀ m ≤ 2, ∀ s < 78, Wm m s = wv m s := by
  intro m
  induction m with
  | zero =>
    intro _ s hs
    exact chk_w0 s hs
  | succ m ih =>
    intro hm s hs
    rw [Wm_succ, Finset.sum_congr rfl (fun c _ => ih (by omega) (tau s c) (tau_lt s c))]
    exact chk_wv m (by omega) s hs

theorem Wm_big (k : ℕ) : ∀ s < 78, Wm (k + 2) s = ∑ j ∈ range 12, k.choose j * K j s := by
  induction k with
  | zero =>
    intro s hs
    rw [Nat.zero_add, Wm_small 2 le_rfl s hs, ← chk_K0 s hs]
    simp [Finset.sum_range_succ]
  | succ k ih =>
    intro s hs
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Wm_succ,
      Finset.sum_congr rfl (fun c _ => ih (tau s c) (tau_lt s c)), Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have step : ∀ j ∈ range 12, k.choose j * ∑ c ∈ range 27, K j (tau s c) =
        k.choose j * (K j s + K (j + 1) s) := fun j hj => by
      rw [chk_K j (Finset.mem_range.mp hj) s hs]
    rw [Finset.sum_congr rfl step]
    have h12 := K_twelve s
    have p1 : (k + 1).choose 1 = k.choose 0 + k.choose 1 := Nat.choose_succ_succ k 0
    have p2 : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
    have p3 : (k + 1).choose 3 = k.choose 2 + k.choose 3 := Nat.choose_succ_succ k 2
    have p4 : (k + 1).choose 4 = k.choose 3 + k.choose 4 := Nat.choose_succ_succ k 3
    have p5 : (k + 1).choose 5 = k.choose 4 + k.choose 5 := Nat.choose_succ_succ k 4
    have p6 : (k + 1).choose 6 = k.choose 5 + k.choose 6 := Nat.choose_succ_succ k 5
    have p7 : (k + 1).choose 7 = k.choose 6 + k.choose 7 := Nat.choose_succ_succ k 6
    have p8 : (k + 1).choose 8 = k.choose 7 + k.choose 8 := Nat.choose_succ_succ k 7
    have p9 : (k + 1).choose 9 = k.choose 8 + k.choose 9 := Nat.choose_succ_succ k 8
    have p10 : (k + 1).choose 10 = k.choose 9 + k.choose 10 := Nat.choose_succ_succ k 9
    have p11 : (k + 1).choose 11 = k.choose 10 + k.choose 11 := Nat.choose_succ_succ k 10
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, p1, p2, p3, p4, p5, p6, p7, p8, p9,
      p10, p11, Nat.choose_zero_right, h12]
    ring

theorem a_zero_one : a 1 = 7 := by
  have h : a 1 = Wm 1 0 := a_eq 1
  rw [h, Wm_small 1 (by norm_num) 0 (by norm_num)]
  exact chk_A.2

theorem a_big (k : ℕ) :
    a (k + 2) = 37 + 150 * k + 455 * k.choose 2 + 1014 * k.choose 3 + 1713 * k.choose 4 +
      2225 * k.choose 5 + 2224 * k.choose 6 + 1704 * k.choose 7 + 984 * k.choose 8 +
      411 * k.choose 9 + 117 * k.choose 10 + 18 * k.choose 11 := by
  have h : a (k + 2) = Wm (k + 2) 0 := a_eq (k + 2)
  rw [h, Wm_big k 0 (by norm_num)]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := chk_AK
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8,
    c9, c10, c11, Nat.choose_zero_right, Nat.choose_one_right]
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
    (m.choose 8 : ℚ) =
      m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) * (m - 6) * (m - 7) / 40320 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose7]
    push_cast
    ring

theorem choose9 (m : ℕ) :
    (m.choose 9 : ℚ) =
      m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) * (m - 6) * (m - 7) * (m - 8) /
        362880 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose8]
    push_cast
    ring

theorem choose10 (m : ℕ) :
    (m.choose 10 : ℚ) =
      m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) * (m - 6) * (m - 7) * (m - 8) *
        (m - 9) / 3628800 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose9]
    push_cast
    ring

theorem choose11 (m : ℕ) :
    (m.choose 11 : ℚ) =
      m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) * (m - 6) * (m - 7) * (m - 8) *
        (m - 9) * (m - 10) / 39916800 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose10]
    push_cast
    ring

theorem closedQ (n : ℕ) (hn : 1 < n) :
    (a n : ℚ) = (1 / 2217600) * (n : ℚ) ^ 11 - (1 / 403200) * (n : ℚ) ^ 10 +
      (11 / 48384) * (n : ℚ) ^ 9 - (1 / 1344) * (n : ℚ) ^ 8 + (947 / 50400) * (n : ℚ) ^ 7 +
      (701 / 57600) * (n : ℚ) ^ 6 - (1447 / 80640) * (n : ℚ) ^ 5 +
      (7159 / 2688) * (n : ℚ) ^ 4 - (2391281 / 302400) * (n : ℚ) ^ 3 +
      (1074793 / 50400) * (n : ℚ) ^ 2 - (204143 / 9240) * (n : ℚ) + 14 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [a_big]
  push_cast
  rw [choose2, choose3, choose4, choose5, choose6, choose7, choose8, choose9, choose10,
    choose11]
  ring

theorem a_val (n : ℕ) (hn : 1 < n) (v : ℕ)
    (hv : (v : ℚ) = (1 / 2217600) * (n : ℚ) ^ 11 - (1 / 403200) * (n : ℚ) ^ 10 +
      (11 / 48384) * (n : ℚ) ^ 9 - (1 / 1344) * (n : ℚ) ^ 8 + (947 / 50400) * (n : ℚ) ^ 7 +
      (701 / 57600) * (n : ℚ) ^ 6 - (1447 / 80640) * (n : ℚ) ^ 5 +
      (7159 / 2688) * (n : ℚ) ^ 4 - (2391281 / 302400) * (n : ℚ) ^ 3 +
      (1074793 / 50400) * (n : ℚ) ^ 2 - (204143 / 9240) * (n : ℚ) + 14) : a n = v := by
  have h := closedQ n hn
  rw [← hv] at h
  exact_mod_cast h

theorem a_two : a 2 = 37 := a_val 2 (by norm_num) 37 (by norm_num)

theorem a_three : a 3 = 187 := a_val 3 (by norm_num) 187 (by norm_num)

theorem a_four : a 4 = 792 := a_val 4 (by norm_num) 792 (by norm_num)

theorem a_five : a 5 = 2866 := a_val 5 (by norm_num) 2866 (by norm_num)

theorem a_six : a 6 = 9136 := a_val 6 (by norm_num) 9136 (by norm_num)

theorem a_seven : a 7 = 26267 := a_val 7 (by norm_num) 26267 (by norm_num)

theorem a_eight : a 8 = 69311 := a_val 8 (by norm_num) 69311 (by norm_num)

theorem a_nine : a 9 = 170084 := a_val 9 (by norm_num) 170084 (by norm_num)

theorem a_ten : a 10 = 392159 := a_val 10 (by norm_num) 392159 (by norm_num)

theorem a_eleven : a 11 = 856558 := a_val 11 (by norm_num) 856558 (by norm_num)

theorem a_twelve : a 12 = 1784149 := a_val 12 (by norm_num) 1784149 (by norm_num)

theorem a_thirteen : a 13 = 3563340 := a_val 13 (by norm_num) 3563340 (by norm_num)

/-- The first eight terms listed in the entry, from the definition of `a`. -/
theorem controls :
    a 1 = 7 ∧ a 2 = 37 ∧ a 3 = 187 ∧ a 4 = 792 ∧ a 5 = 2866 ∧ a 6 = 9136 ∧ a 7 = 26267 ∧
      a 8 = 69311 :=
  ⟨a_zero_one, a_two, a_three, a_four, a_five, a_six, a_seven, a_eight⟩

theorem recurrence (n : ℕ) (hn : 13 < n) :
    (a n : ℤ) = 12 * a (n - 1) - 66 * a (n - 2) + 220 * a (n - 3) - 495 * a (n - 4) +
      792 * a (n - 5) - 924 * a (n - 6) + 792 * a (n - 7) - 495 * a (n - 8) +
      220 * a (n - 9) - 66 * a (n - 10) + 12 * a (n - 11) - a (n - 12) := by
  have h : ((a n : ℤ) : ℚ) =
      ((12 * a (n - 1) - 66 * a (n - 2) + 220 * a (n - 3) - 495 * a (n - 4) +
        792 * a (n - 5) - 924 * a (n - 6) + 792 * a (n - 7) - 495 * a (n - 8) +
        220 * a (n - 9) - 66 * a (n - 10) + 12 * a (n - 11) - a (n - 12) : ℤ) : ℚ) := by
    push_cast
    rw [closedQ n (by omega), closedQ (n - 1) (by omega), closedQ (n - 2) (by omega),
      closedQ (n - 3) (by omega), closedQ (n - 4) (by omega), closedQ (n - 5) (by omega),
      closedQ (n - 6) (by omega), closedQ (n - 7) (by omega), closedQ (n - 8) (by omega),
      closedQ (n - 9) (by omega), closedQ (n - 10) (by omega), closedQ (n - 11) (by omega),
      closedQ (n - 12) (by omega)]
    push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega,
      show 8 ≤ n by omega, show 9 ≤ n by omega, show 10 ≤ n by omega, show 11 ≤ n by omega,
      show 12 ≤ n by omega]
    ring
  exact_mod_cast h

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 12 =
      X * (7 - 47 * X + 205 * X ^ 2 - 550 * X ^ 3 + 1029 * X ^ 4 - 1353 * X ^ 5 +
        1280 * X ^ 6 - 857 * X ^ 7 + 409 * X ^ 8 - 136 * X ^ 9 + 34 * X ^ 10 - 2 * X ^ 11 -
        X ^ 12) := by
  set F : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hF
  have key : PowerSeries.mk F * (1 - X) ^ 12 =
      C 1 * (PowerSeries.mk F * X ^ 0) - C 12 * (PowerSeries.mk F * X ^ 1) +
        C 66 * (PowerSeries.mk F * X ^ 2) - C 220 * (PowerSeries.mk F * X ^ 3) +
        C 495 * (PowerSeries.mk F * X ^ 4) - C 792 * (PowerSeries.mk F * X ^ 5) +
        C 924 * (PowerSeries.mk F * X ^ 6) - C 792 * (PowerSeries.mk F * X ^ 7) +
        C 495 * (PowerSeries.mk F * X ^ 8) - C 220 * (PowerSeries.mk F * X ^ 9) +
        C 66 * (PowerSeries.mk F * X ^ 10) - C 12 * (PowerSeries.mk F * X ^ 11) +
        C 1 * (PowerSeries.mk F * X ^ 12) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (X : ℚ⟦X⟧) *
      (7 - 47 * X + 205 * X ^ 2 - 550 * X ^ 3 + 1029 * X ^ 4 - 1353 * X ^ 5 +
        1280 * X ^ 6 - 857 * X ^ 7 + 409 * X ^ 8 - 136 * X ^ 9 + 34 * X ^ 10 - 2 * X ^ 11 -
        X ^ 12) =
      C 7 * X ^ 1 - C 47 * X ^ 2 + C 205 * X ^ 3 - C 550 * X ^ 4 + C 1029 * X ^ 5 -
        C 1353 * X ^ 6 + C 1280 * X ^ 7 - C 857 * X ^ 8 + C 409 * X ^ 9 - C 136 * X ^ 10 +
        C 34 * X ^ 11 - C 2 * X ^ 12 - C 1 * X ^ 13 := by
    simp only [map_one, map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 14
  · interval_cases k <;>
      norm_num [hF, a_zero_one, a_two, a_three, a_four, a_five, a_six, a_seven, a_eight,
        a_nine, a_ten, a_eleven, a_twelve, a_thirteen]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 14 := ⟨k - 14, by omega⟩
    simp only [show 0 ≤ j + 14 by omega, show 1 ≤ j + 14 by omega, show 2 ≤ j + 14 by omega,
      show 3 ≤ j + 14 by omega, show 4 ≤ j + 14 by omega, show 5 ≤ j + 14 by omega,
      show 6 ≤ j + 14 by omega, show 7 ≤ j + 14 by omega, show 8 ≤ j + 14 by omega,
      show 9 ≤ j + 14 by omega, show 10 ≤ j + 14 by omega, show 11 ≤ j + 14 by omega,
      show 12 ≤ j + 14 by omega,
      show j + 14 - 0 = j + 14 by omega, show j + 14 - 1 = j + 13 by omega,
      show j + 14 - 2 = j + 12 by omega, show j + 14 - 3 = j + 11 by omega,
      show j + 14 - 4 = j + 10 by omega, show j + 14 - 5 = j + 9 by omega,
      show j + 14 - 6 = j + 8 by omega, show j + 14 - 7 = j + 7 by omega,
      show j + 14 - 8 = j + 6 by omega, show j + 14 - 9 = j + 5 by omega,
      show j + 14 - 10 = j + 4 by omega, show j + 14 - 11 = j + 3 by omega,
      show j + 14 - 12 = j + 2 by omega,
      show ¬ (j + 14 = 1) by omega, show ¬ (j + 14 = 2) by omega,
      show ¬ (j + 14 = 3) by omega, show ¬ (j + 14 = 4) by omega,
      show ¬ (j + 14 = 5) by omega, show ¬ (j + 14 = 6) by omega,
      show ¬ (j + 14 = 7) by omega, show ¬ (j + 14 = 8) by omega,
      show ¬ (j + 14 = 9) by omega, show ¬ (j + 14 = 10) by omega,
      show ¬ (j + 14 = 11) by omega, show ¬ (j + 14 = 12) by omega,
      show ¬ (j + 14 = 13) by omega,
      show ¬ (j + 14 = 0) by omega, show ¬ (j + 13 = 0) by omega,
      show ¬ (j + 12 = 0) by omega, show ¬ (j + 11 = 0) by omega,
      show ¬ (j + 10 = 0) by omega, show ¬ (j + 9 = 0) by omega, show ¬ (j + 8 = 0) by omega,
      show ¬ (j + 7 = 0) by omega, show ¬ (j + 6 = 0) by omega, show ¬ (j + 5 = 0) by omega,
      show ¬ (j + 4 = 0) by omega, show ¬ (j + 3 = 0) by omega, show ¬ (j + 2 = 0) by omega,
      if_true, if_false, hF]
    rw [closedQ (j + 14) (by omega), closedQ (j + 13) (by omega), closedQ (j + 12) (by omega),
      closedQ (j + 11) (by omega), closedQ (j + 10) (by omega), closedQ (j + 9) (by omega),
      closedQ (j + 8) (by omega), closedQ (j + 7) (by omega), closedQ (j + 6) (by omega),
      closedQ (j + 5) (by omega), closedQ (j + 4) (by omega), closedQ (j + 3) (by omega),
      closedQ (j + 2) (by omega)]
    push_cast
    ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a226867.main :=
  ⟨fun n hn => OMA.Helpers.closedQ n hn, OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩
