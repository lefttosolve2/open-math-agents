import OMAStatements.S_mo_334850

-- Proof against a statement another account has sent (pull request 121699); not merged yet.

open OMA.S_mo_334850

def step : ℕ → ℕ → List ℕ → List ℕ
  | _, prev, [] => [prev]
  | k, prev, a :: t => (k * a + prev) :: step (k + 1) a t

def row : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => step 0 0 (row n)

def altSum : List ℕ → ℤ
  | [] => 0
  | a :: t => (a : ℤ) - altSum t

lemma step_getD : ∀ (l : List ℕ) (k prev j : ℕ),
    (step k prev l).getD j 0 = (k + j) * l.getD j 0 + (if j = 0 then prev else l.getD (j - 1) 0)
  | [], k, prev, j => by
    cases j <;> simp [step]
  | a :: t, k, prev, j => by
    cases j with
    | zero => simp [step]
    | succ j =>
      simp only [step, List.getD_cons_succ]
      rw [step_getD t (k + 1) a j, if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
      have h1 : k + 1 + j = k + (j + 1) := by omega
      rw [h1]
      cases j with
      | zero => simp
      | succ j => simp

lemma row_getD : ∀ (n k : ℕ), (row n).getD k 0 = Nat.stirlingSecond n k
  | 0, k => by cases k <;> simp [row]
  | n + 1, k => by
    simp only [row]
    rw [step_getD]
    cases k with
    | zero => simp [row_getD n 0, Nat.stirlingSecond]
    | succ k =>
      simp only [row_getD n, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero k), zero_add]
      rw [Nat.stirlingSecond_succ_succ]

lemma row_length : ∀ n, (row n).length = n + 1
  | 0 => rfl
  | n + 1 => by
    simp only [row]
    have : ∀ (l : List ℕ) k p, (step k p l).length = l.length + 1 := by
      intro l; induction l with
      | nil => intro k p; rfl
      | cons a t ih => intro k p; simp [step, ih]
    rw [this, row_length n]

lemma altSum_eq : ∀ l : List ℕ,
    ∑ k ∈ Finset.range l.length, (-1 : ℤ) ^ k * (l.getD k 0 : ℤ) = altSum l
  | [] => by simp [altSum]
  | a :: t => by
    rw [List.length_cons, Finset.sum_range_succ', altSum, ← altSum_eq t]
    simp [pow_succ, Finset.mul_sum]
    ring

lemma Bpm_eq (n : ℕ) : Bpm n = altSum (row n) := by
  rw [← altSum_eq, row_length, Bpm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [row_getD]

lemma val_eq (a : ℤ) (v : ℕ) (h1 : a % 2 ^ (v + 1) = 2 ^ v) : padicValInt 2 a = v := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h1
    exact absurd h1.symm (by positivity)
  have hd : ((2 : ℕ) : ℤ) ^ v ∣ a := by
    have := Int.mul_ediv_add_emod a (2 ^ (v + 1))
    rw [h1] at this
    refine ⟨1 + 2 * (a / 2 ^ (v + 1)), ?_⟩
    push_cast
    linear_combination (-1 : ℤ) * this
  have hnd : ¬ ((2 : ℕ) : ℤ) ^ (v + 1) ∣ a := by
    intro h
    push_cast at h
    rw [Int.emod_eq_zero_of_dvd h] at h1
    exact absurd h1.symm (by positivity)
  have e1 := (padicValInt_dvd_iff v a).mp hd
  have e2 := mt (padicValInt_dvd_iff (p := 2) (v + 1) a).mpr hnd
  push Not at e2
  rcases e1 with h | h
  · exact absurd h ha
  · omega

set_option maxRecDepth 100000 in
lemma v38 : padicValInt 2 (Bpm 38) = 7 := val_eq _ _ (by rw [Bpm_eq]; decide +kernel)
set_option maxRecDepth 100000 in
lemma v62 : padicValInt 2 (Bpm 62) = 5 := val_eq _ _ (by rw [Bpm_eq]; decide +kernel)
set_option maxRecDepth 100000 in
lemma v86 : padicValInt 2 (Bpm 86) = 6 := val_eq _ _ (by rw [Bpm_eq]; decide +kernel)
set_option maxRecDepth 100000 in
lemma v110 : padicValInt 2 (Bpm 110) = 5 := val_eq _ _ (by rw [Bpm_eq]; decide +kernel)
set_option maxRecDepth 100000 in
lemma v134 : padicValInt 2 (Bpm 134) = 8 := val_eq _ _ (by rw [Bpm_eq]; decide +kernel)
set_option maxRecDepth 100000 in
lemma v158 : padicValInt 2 (Bpm 158) = 5 := val_eq _ _ (by rw [Bpm_eq]; decide +kernel)
set_option maxRecDepth 100000 in
lemma v182 : padicValInt 2 (Bpm 182) = 6 := val_eq _ _ (by rw [Bpm_eq]; decide +kernel)

set_option maxRecDepth 100000 in
lemma c1 : Bpm 86 ≡ Bpm 38 + 2 ^ 6 [ZMOD 2 ^ 7] := by
  rw [Bpm_eq, Bpm_eq]; decide +kernel
set_option maxRecDepth 100000 in
lemma c2 : Bpm 134 ≡ Bpm 38 + 2 ^ 7 [ZMOD 2 ^ 8] := by
  rw [Bpm_eq, Bpm_eq]; decide +kernel
set_option maxRecDepth 100000 in
lemma c3 : Bpm 326 ≡ Bpm 134 + 2 ^ 8 [ZMOD 2 ^ 9] := by
  rw [Bpm_eq, Bpm_eq]; decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_334850.main := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · refine ⟨1, by decide, ?_, ?_⟩
    · intro i hi hne
      simp only [Finset.mem_Icc] at hi
      omega
    · norm_num
      exact c1
  · refine ⟨1, by decide, ?_, ?_⟩
    · intro i hi hne
      simp only [Finset.mem_Icc] at hi
      norm_num at hi
      obtain ⟨h1, h2⟩ := hi
      interval_cases i
      · exact absurd rfl hne
      · norm_num [v38, v62]
      · norm_num [v38, v86]
    · norm_num
      exact c2
  · refine ⟨5, by decide, ?_, ?_⟩
    · intro i hi hne
      simp only [Finset.mem_Icc] at hi
      norm_num at hi
      obtain ⟨h1, h2⟩ := hi
      interval_cases i
      all_goals first
        | exact absurd rfl hne
        | norm_num [v38, v62, v86, v110, v134, v158, v182]
    · norm_num
      exact c3
