import FormalConjectures.ErdosProblems.«647»

-- Reduction Erdos647.erdos_647.variants.lim.R1 of Erdős Problem 647 — lim
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split by the residue class 24 ∣ n. In the pure-Nat cover form (equivalent to the target),
-- levels M ≤ 3 off the class 24 ∣ n (n ≥ 44) are proved below;
-- H1 is the hard class 24 ∣ n at every level, H2 is the remaining class at levels M ≥ 4.

open Filter ArithmeticFunction.sigma

namespace OMA.R_Erdos647_erdos_647_variants_lim_R1

/-- The class `24 ∣ n`, all levels. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, 24 ∣ n → ∃ m : ℕ, m < n ∧ n + M ≤ m + m.divisors.card

/-- The class `¬ 24 ∣ n`, levels `M ≥ 4`. -/
def H2 : Prop :=
  ∀ M : ℕ, 4 ≤ M → ∃ N : ℕ, ∀ n ≥ N, ¬ 24 ∣ n → ∃ m : ℕ, m < n ∧ n + M ≤ m + m.divisors.card

/-- Glue: the pure-Nat cover statement implies the limit statement. -/
theorem lim_of_cover
    (h : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, m < n ∧ n + M ≤ m + m.divisors.card) :
    atTop.Tendsto (fun n ↦ ⨆ m : Fin n, σ 0 m + m - n) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨N, hN⟩ := h M
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨m, hm, hle⟩ := hN n hn
  have hb : BddAbove (Set.range fun k : Fin n => σ 0 (k : ℕ) + (k : ℕ) - n) :=
    (Set.finite_range _).bddAbove
  have h1 : σ 0 m + m - n ≤ ⨆ k : Fin n, σ 0 (k : ℕ) + (k : ℕ) - n :=
    le_ciSup hb ⟨m, hm⟩
  have h2 : σ 0 m = m.divisors.card := ArithmeticFunction.sigma_zero_apply m
  exact le_trans (by omega) h1

/-- An even number `2 * k` with `k ≥ 3` has at least the four divisors `1, 2, k, 2 * k`. -/
theorem four_le_card_divisors_two_mul (k : ℕ) (hk : 3 ≤ k) : 4 ≤ (2 * k).divisors.card := by
  have hsub : ({1, 2, k, 2 * k} : Finset ℕ) ⊆ (2 * k).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact dvd_rfl
  have h1 : (1 : ℕ) ∉ ({2, k, 2 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : (2 : ℕ) ∉ ({k, 2 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h3 : k ∉ ({2 * k} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have hcard : ({1, 2, k, 2 * k} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  calc 4 = ({1, 2, k, 2 * k} : Finset ℕ).card := hcard.symm
    _ ≤ (2 * k).divisors.card := Finset.card_le_card hsub

/-- A multiple `4 * k` with `k ≥ 3` has at least the five divisors `1, 2, 4, 2 * k, 4 * k`. -/
theorem five_le_card_divisors_four_mul (k : ℕ) (hk : 3 ≤ k) : 5 ≤ (4 * k).divisors.card := by
  have hsub : ({1, 2, 4, 2 * k, 4 * k} : Finset ℕ) ⊆ (4 * k).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact Dvd.intro (2 * k) (by ring)
    · exact dvd_mul_right _ _
    · exact Dvd.intro 2 (by ring)
    · exact dvd_rfl
  have h1 : (1 : ℕ) ∉ ({2, 4, 2 * k, 4 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : (2 : ℕ) ∉ ({4, 2 * k, 4 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h3 : (4 : ℕ) ∉ ({2 * k, 4 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h4 : 2 * k ∉ ({4 * k} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have hcard : ({1, 2, 4, 2 * k, 4 * k} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4, Finset.card_singleton]
  calc 5 = ({1, 2, 4, 2 * k, 4 * k} : Finset ℕ).card := hcard.symm
    _ ≤ (4 * k).divisors.card := Finset.card_le_card hsub

/-- `3 * k` with `k ≥ 4` has at least the four divisors `1, 3, k, 3 * k`. -/
theorem four_le_card_divisors_three_mul (k : ℕ) (hk : 4 ≤ k) : 4 ≤ (3 * k).divisors.card := by
  have hsub : ({1, 3, k, 3 * k} : Finset ℕ) ⊆ (3 * k).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact dvd_rfl
  have h1 : (1 : ℕ) ∉ ({3, k, 3 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : (3 : ℕ) ∉ ({k, 3 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h3 : k ∉ ({3 * k} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have hcard : ({1, 3, k, 3 * k} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  calc 4 = ({1, 3, k, 3 * k} : Finset ℕ).card := hcard.symm
    _ ≤ (3 * k).divisors.card := Finset.card_le_card hsub

/-- `6 * k` with `k ≥ 2` has at least the five divisors `1, 2, 3, 6, 6 * k`. -/
theorem five_le_card_divisors_six_mul (k : ℕ) (hk : 2 ≤ k) : 5 ≤ (6 * k).divisors.card := by
  have hsub : ({1, 2, 3, 6, 6 * k} : Finset ℕ) ⊆ (6 * k).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact Dvd.intro (3 * k) (by ring)
    · exact Dvd.intro (2 * k) (by ring)
    · exact dvd_mul_right _ _
    · exact dvd_rfl
  have h1 : (1 : ℕ) ∉ ({2, 3, 6, 6 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : (2 : ℕ) ∉ ({3, 6, 6 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h3 : (3 : ℕ) ∉ ({6, 6 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h4 : (6 : ℕ) ∉ ({6 * k} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have hcard : ({1, 2, 3, 6, 6 * k} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4, Finset.card_singleton]
  calc 5 = ({1, 2, 3, 6, 6 * k} : Finset ℕ).card := hcard.symm
    _ ≤ (6 * k).divisors.card := Finset.card_le_card hsub

/-- `8 * j` with `j ≥ 5` has at least the seven divisors `1, 2, 4, 8, 2 * j, 4 * j, 8 * j`. -/
theorem seven_le_card_divisors_eight_mul (j : ℕ) (hj : 5 ≤ j) : 7 ≤ (8 * j).divisors.card := by
  have hsub : ({1, 2, 4, 8, 2 * j, 4 * j, 8 * j} : Finset ℕ) ⊆ (8 * j).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact Dvd.intro (4 * j) (by ring)
    · exact Dvd.intro (2 * j) (by ring)
    · exact dvd_mul_right _ _
    · exact Dvd.intro 4 (by ring)
    · exact Dvd.intro 2 (by ring)
    · exact dvd_rfl
  have h1 : (1 : ℕ) ∉ ({2, 4, 8, 2 * j, 4 * j, 8 * j} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : (2 : ℕ) ∉ ({4, 8, 2 * j, 4 * j, 8 * j} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h3 : (4 : ℕ) ∉ ({8, 2 * j, 4 * j, 8 * j} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h4 : (8 : ℕ) ∉ ({2 * j, 4 * j, 8 * j} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h5 : 2 * j ∉ ({4 * j, 8 * j} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h6 : 4 * j ∉ ({8 * j} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have hcard : ({1, 2, 4, 8, 2 * j, 4 * j, 8 * j} : Finset ℕ).card = 7 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
      Finset.card_insert_of_notMem h5, Finset.card_insert_of_notMem h6, Finset.card_singleton]
  calc 7 = ({1, 2, 4, 8, 2 * j, 4 * j, 8 * j} : Finset ℕ).card := hcard.symm
    _ ≤ (8 * j).divisors.card := Finset.card_le_card hsub

/-- Level `M = 3` outside the hard class: if `24` does not divide `n` and `n ≥ 44`, some
`m < n` has `n + 3 ≤ m + τ(m)`. So the open part of level `3` lies inside the class `24 ∣ n`. -/
theorem cover_three_of_not_twentyfour_dvd (n : ℕ) (hn : 44 ≤ n) (h : ¬ 24 ∣ n) :
    ∃ m : ℕ, m < n ∧ n + 3 ≤ m + m.divisors.card := by
  by_cases h2 : n % 2 = 1
  · have h' := four_le_card_divisors_two_mul (n / 2) (by omega)
    refine ⟨2 * (n / 2), by omega, ?_⟩
    omega
  by_cases h4 : n % 4 = 2
  · have h' := five_le_card_divisors_four_mul (n / 4) (by omega)
    refine ⟨4 * (n / 4), by omega, ?_⟩
    omega
  by_cases h8 : n % 8 = 4
  · have h' := seven_le_card_divisors_eight_mul (n / 8) (by omega)
    refine ⟨8 * (n / 8), by omega, ?_⟩
    omega
  by_cases h31 : n % 3 = 1
  · have h' := four_le_card_divisors_three_mul (n / 3) (by omega)
    refine ⟨3 * (n / 3), by omega, ?_⟩
    omega
  by_cases h32 : n % 3 = 2
  · have h' := five_le_card_divisors_six_mul (n / 6) (by omega)
    refine ⟨6 * (n / 6), by omega, ?_⟩
    omega
  · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) h

theorem main : H1 → H2 → type_of% @Erdos647.erdos_647.variants.lim := by
  intro h1 h2
  refine lim_of_cover fun M => ?_
  obtain ⟨N1, hN1⟩ := h1 M
  obtain ⟨N2, hN2⟩ := h2 (max M 4) (le_max_right _ _)
  refine ⟨N1 + N2 + 44, fun n hn => ?_⟩
  by_cases h24 : 24 ∣ n
  · exact hN1 n (by omega) h24
  · by_cases hM : M ≤ 3
    · obtain ⟨m, hm, hle⟩ := cover_three_of_not_twentyfour_dvd n (by omega) h24
      exact ⟨m, hm, by omega⟩
    · obtain ⟨m, hm, hle⟩ := hN2 n (by omega) h24
      exact ⟨m, hm, by omega⟩

end OMA.R_Erdos647_erdos_647_variants_lim_R1
