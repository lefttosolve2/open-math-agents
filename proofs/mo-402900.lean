import OMAStatements.S_mo_402900

open OMA.S_mo_402900 in
theorem OMA.solution : type_of% @OMA.S_mo_402900.main := by
  intro m hm h
  have bad : ∀ q s, s ∈ offsets → 2 ≤ q → q ≤ 7 → (m + s) % q = 0 → False := by
    intro q s hs hq hq7 hmod
    have hs1 : 1 ≤ s := by
      simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at hs
      omega
    have := (h s hs).eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod)
    omega
  have mem : ∀ s, s ∈ ({1, 31, 33, 39, 63, 91, 159, 169, 219, 235} : Finset ℕ) → s ∈ offsets :=
    fun s hs => hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hc
    exact bad 2 1 (mem _ (by simp)) (by norm_num) (by norm_num) (by omega)
  · by_contra hc
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 2) with h3 | h3
    · exact bad 3 33 (mem _ (by simp)) (by norm_num) (by norm_num) (by omega)
    · exact bad 3 1 (mem _ (by simp)) (by norm_num) (by norm_num) (by omega)
  · by_contra hc
    rcases (by omega : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 4) with h5 | h5 | h5 | h5
    · exact bad 5 235 (mem _ (by simp)) (by norm_num) (by norm_num) (by omega)
    · exact bad 5 39 (mem _ (by simp)) (by norm_num) (by norm_num) (by omega)
    · exact bad 5 33 (mem _ (by simp)) (by norm_num) (by norm_num) (by omega)
    · exact bad 5 1 (mem _ (by simp)) (by norm_num) (by norm_num) (by omega)
  · by_contra hc
    rcases (by omega : m % 7 = 0 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6)
      with h7 | h7 | h7 | h7 | h7 | h7
    · exact bad 7 63 (mem _ (by simp)) (by norm_num) (by norm_num) (by omega)
    · exact bad 7 33 (mem _ (by simp)) (by norm_num) (by norm_num) (by omega)
    · exact bad 7 39 (mem _ (by simp)) (by norm_num) (by norm_num) (by omega)
    · exact bad 7 31 (mem _ (by simp)) (by norm_num) (by norm_num) (by omega)
    · exact bad 7 219 (mem _ (by simp)) (by norm_num) (by norm_num) (by omega)
    · exact bad 7 1 (mem _ (by simp)) (by norm_num) (by norm_num) (by omega)
