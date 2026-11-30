import OMAStatements.S_mo_250529

namespace OMA.P_mo_250529

open OMA.S_mo_250529

private lemma primesIn_two_two : primesIn 2 2 = {2} := by
  ext p
  simp only [primesIn, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hfl]
  constructor
  · rintro ⟨hp1, _, hp3⟩
    have : 2 ≤ p := by exact_mod_cast hp3
    omega
  · rintro rfl
    exact ⟨by omega, Nat.prime_two, by norm_num⟩

private lemma natsIn_two_four : natsIn 2 (2 * 2) = {2, 3, 4} := by
  ext n
  simp only [natsIn, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  have hfl : ⌊(2 : ℝ) * 2⌋₊ = 4 := by norm_num
  rw [hfl]
  constructor
  · rintro ⟨h1, h2⟩
    have : 2 ≤ n := by exact_mod_cast h2
    omega
  · rintro (rfl | rfl | rfl) <;> exact ⟨by omega, by norm_num⟩

private lemma natsIn_one_two : natsIn (2 / (2 : ℕ)) (2 * 2 / (2 : ℕ)) = {1, 2} := by
  ext n
  simp only [natsIn, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  have hfl : ⌊(2 : ℝ) * 2 / (2 : ℕ)⌋₊ = 2 := by norm_num
  rw [hfl]
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : (1 : ℝ) ≤ (n : ℝ) := by linarith
    have : 1 ≤ n := by exact_mod_cast h2'
    omega
  · rintro (rfl | rfl) <;> exact ⟨by omega, by norm_num⟩

end OMA.P_mo_250529

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250529.main) := by
  intro h
  have hspec := h 2 2 2 (fun n => if n = 4 then (1 : ℂ) else 0) 0
    (by norm_num) (by norm_num) (by norm_num)
  rw [OMA.P_mo_250529.primesIn_two_two, OMA.P_mo_250529.natsIn_two_four] at hspec
  simp only [Finset.sum_singleton, Finset.prod_singleton, OMA.P_mo_250529.natsIn_one_two] at hspec
  have hfilt : ({2} : Finset ℕ).filter (fun q => q ∣ 2) = {2} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl; exact dvd_refl 2
  have hcop : ({2, 3, 4} : Finset ℕ).filter (fun n => Nat.Coprime n 2) = {3} := by
    ext n; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hc⟩
      · norm_num at hc
      · rfl
      · norm_num at hc
    · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by norm_num⟩
  rw [hcop] at hspec
  have hsumL : (∑ n ∈ ({2, 3, 4} : Finset ℕ), (if n = 4 then (1 : ℂ) else 0) / (n : ℂ) ^ (0 : ℂ)) = 1 := by
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hsumR1 : (∑ m ∈ ({1, 2} : Finset ℕ),
      (if 2 * m = 4 then (1 : ℂ) else 0) / ((2 * m : ℕ) : ℂ) ^ (0 : ℂ) *
        (1 / (((({2} : Finset ℕ).filter (fun q => q ∣ m)).card : ℂ) + 1))) = 1 / 2 := by
    norm_num [Finset.sum_insert, Finset.sum_singleton, hfilt]
  have hsumR2 : (∑ n ∈ ({3} : Finset ℕ), (if n = 4 then (1 : ℂ) else 0) / (n : ℂ) ^ (0 : ℂ)) = 0 := by
    norm_num
  rw [hsumL, hsumR1, hsumR2] at hspec
  norm_num at hspec
