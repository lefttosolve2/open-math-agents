import OMAStatements.S_mse_698138
import Mathlib

namespace P698138

theorem notprime (x y : ℤ) (hx : 2 ≤ x) (hy : 2 ≤ y) : ¬ Prime (x * y) := by
  intro h
  rcases h.irreducible.isUnit_or_isUnit rfl with h | h <;> rw [Int.isUnit_iff] at h <;> omega

theorem factor (n : ℤ) (hn : 2 ≤ n) (hnp : ¬ Prime n) : ∃ d e : ℤ, 2 ≤ d ∧ 2 ≤ e ∧ n = d * e := by
  rw [Int.prime_iff_natAbs_prime] at hnp
  have hN : 2 ≤ n.natAbs := by omega
  obtain ⟨m, hm, hm2, hmN⟩ := Nat.exists_dvd_of_not_prime2 hN hnp
  obtain ⟨c, hc⟩ := hm
  have hc2 : 2 ≤ c := by
    rcases Nat.lt_or_ge c 2 with h | h
    · interval_cases c <;> omega
    · exact h
  refine ⟨m, c, by exact_mod_cast hm2, by exact_mod_cast hc2, ?_⟩
  have : (n.natAbs : ℤ) = n := by omega
  rw [← this, hc]; push_cast; ring

end P698138

open OMA.S_mse_698138 P698138 in
theorem OMA.solution : type_of% @OMA.S_mse_698138.main := by
  intro k hk
  constructor
  · rintro ⟨h1, h2⟩ ⟨a, b, ha, hb, h | h | h | h⟩
    · apply notprime (6 * a + 1) (6 * b + 1) (by omega) (by omega)
      rw [show (6 * a + 1) * (6 * b + 1) = 6 * k + 1 by rw [h]; ring]; exact h2
    · apply notprime (6 * a - 1) (6 * b - 1) (by omega) (by omega)
      rw [show (6 * a - 1) * (6 * b - 1) = 6 * k + 1 by rw [h]; ring]; exact h2
    · apply notprime (6 * a - 1) (6 * b + 1) (by omega) (by omega)
      rw [show (6 * a - 1) * (6 * b + 1) = 6 * k - 1 by rw [h]; ring]; exact h1
    · apply notprime (6 * a + 1) (6 * b - 1) (by omega) (by omega)
      rw [show (6 * a + 1) * (6 * b - 1) = 6 * k - 1 by rw [h]; ring]; exact h1
  · intro hex
    constructor
    · by_contra hp
      obtain ⟨d, e, hd, he, hde⟩ := factor (6 * k - 1) (by omega) hp
      have hm : (d * e) % 6 = ((d % 6) * (e % 6)) % 6 := Int.mul_emod d e 6
      rw [← hde] at hm
      have hr0 : 0 ≤ d % 6 := Int.emod_nonneg _ (by norm_num)
      have hr1 : d % 6 < 6 := Int.emod_lt_of_pos _ (by norm_num)
      have hs0 : 0 ≤ e % 6 := Int.emod_nonneg _ (by norm_num)
      have hs1 : e % 6 < 6 := Int.emod_lt_of_pos _ (by norm_num)
      have hl : (6 * k - 1) % 6 = 5 := by omega
      rw [hl] at hm
      obtain ⟨r, hr⟩ : ∃ r, d % 6 = r := ⟨_, rfl⟩
      obtain ⟨s, hs⟩ : ∃ s, e % 6 = s := ⟨_, rfl⟩
      rw [hr, hs] at hm
      rw [hr] at hr0 hr1; rw [hs] at hs0 hs1
      interval_cases r <;> interval_cases s <;> norm_num at hm
      · apply hex
        refine ⟨d / 6, e / 6 + 1, by omega, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        have hd' : d = 6 * (d / 6) + 1 := by omega
        have he' : e = 6 * (e / 6 + 1) - 1 := by omega
        have : 6 * k = 6 * (6 * (d / 6) * (e / 6 + 1) - d / 6 + (e / 6 + 1)) := by
          have h' := hde; rw [hd', he'] at h'
          linear_combination h'
        omega
      · apply hex
        refine ⟨d / 6 + 1, e / 6, by omega, by omega, Or.inr (Or.inr (Or.inl ?_))⟩
        have hd' : d = 6 * (d / 6 + 1) - 1 := by omega
        have he' : e = 6 * (e / 6) + 1 := by omega
        have : 6 * k = 6 * (6 * (d / 6 + 1) * (e / 6) + (d / 6 + 1) - e / 6) := by
          have h' := hde; rw [hd', he'] at h'
          linear_combination h'
        omega
    · by_contra hp
      obtain ⟨d, e, hd, he, hde⟩ := factor (6 * k + 1) (by omega) hp
      have hm : (d * e) % 6 = ((d % 6) * (e % 6)) % 6 := Int.mul_emod d e 6
      rw [← hde] at hm
      have hr0 : 0 ≤ d % 6 := Int.emod_nonneg _ (by norm_num)
      have hr1 : d % 6 < 6 := Int.emod_lt_of_pos _ (by norm_num)
      have hs0 : 0 ≤ e % 6 := Int.emod_nonneg _ (by norm_num)
      have hs1 : e % 6 < 6 := Int.emod_lt_of_pos _ (by norm_num)
      have hl : (6 * k + 1) % 6 = 1 := by omega
      rw [hl] at hm
      obtain ⟨r, hr⟩ : ∃ r, d % 6 = r := ⟨_, rfl⟩
      obtain ⟨s, hs⟩ : ∃ s, e % 6 = s := ⟨_, rfl⟩
      rw [hr, hs] at hm
      rw [hr] at hr0 hr1; rw [hs] at hs0 hs1
      interval_cases r <;> interval_cases s <;> norm_num at hm
      · apply hex
        refine ⟨d / 6, e / 6, by omega, by omega, Or.inl ?_⟩
        have hd' : d = 6 * (d / 6) + 1 := by omega
        have he' : e = 6 * (e / 6) + 1 := by omega
        have : 6 * k = 6 * (6 * (d / 6) * (e / 6) + d / 6 + e / 6) := by
          have h' := hde; rw [hd', he'] at h'
          linear_combination h'
        omega
      · apply hex
        refine ⟨d / 6 + 1, e / 6 + 1, by omega, by omega, Or.inr (Or.inl ?_)⟩
        have hd' : d = 6 * (d / 6 + 1) - 1 := by omega
        have he' : e = 6 * (e / 6 + 1) - 1 := by omega
        have : 6 * k = 6 * (6 * (d / 6 + 1) * (e / 6 + 1) - (d / 6 + 1) - (e / 6 + 1)) := by
          have h' := hde; rw [hd', he'] at h'
          linear_combination h'
        omega
