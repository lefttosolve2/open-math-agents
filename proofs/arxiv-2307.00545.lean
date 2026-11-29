import OMAStatements.S_arxiv_2307_00545
import Mathlib

namespace OMA.Helpers
open Finset

variable {k : ℕ} {p u : ℕ → ℝ}

theorem sum_eq_one_of_le (hsum : ∑ l ∈ Icc 1 k, p l = 1) (hpk : ∀ l, k < l → p l = 0)
    {n : ℕ} (h : k ≤ n) : ∑ l ∈ Icc 1 n, p l = 1 := by
  rw [← hsum]
  symm
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl h)
  intro x hx hnx
  apply hpk
  simp only [Finset.mem_Icc] at hx hnx
  omega

theorem sum_le_one (hp0 : ∀ l, 0 ≤ p l) (hsum : ∑ l ∈ Icc 1 k, p l = 1)
    (hpk : ∀ l, k < l → p l = 0) (n : ℕ) : ∑ l ∈ Icc 1 n, p l ≤ 1 := by
  rcases le_total k n with h | h
  · exact (sum_eq_one_of_le hsum hpk h).le
  · rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl h)
      (fun i _ _ => hp0 i)

theorem bounds (hp0 : ∀ l, 0 ≤ p l) (hsum : ∑ l ∈ Icc 1 k, p l = 1)
    (hpk : ∀ l, k < l → p l = 0) (hu0 : u 0 = 1)
    (hu : ∀ n, 1 ≤ n → u n = ∑ l ∈ Icc 1 n, p l * u (n - l)) :
    ∀ n, 0 ≤ u n ∧ u n ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hu0]
    · rw [hu n hn]
      constructor
      · apply Finset.sum_nonneg
        intro l hl
        have hl' := Finset.mem_Icc.mp hl
        exact mul_nonneg (hp0 l) (ih (n - l) (by omega)).1
      · calc ∑ l ∈ Icc 1 n, p l * u (n - l) ≤ ∑ l ∈ Icc 1 n, p l := by
              apply Finset.sum_le_sum
              intro l hl
              have hl' := Finset.mem_Icc.mp hl
              have h2 := (ih (n - l) (by omega)).2
              nlinarith [hp0 l]
          _ ≤ 1 := sum_le_one hp0 hsum hpk n

theorem conv (hpk : ∀ l, k < l → p l = 0)
    (hu : ∀ n, 1 ≤ n → u n = ∑ l ∈ Icc 1 n, p l * u (n - l)) {n : ℕ} (hn : 1 ≤ n)
    (h : k ≤ n) : u n = ∑ j ∈ Icc 1 k, p j * u (n - j) := by
  rw [hu n hn]
  symm
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl h)
  intro x hx hnx
  simp only [Finset.mem_Icc] at hx hnx
  rw [hpk x (by omega), zero_mul]

theorem reach_one (hp0 : ∀ l, 0 ≤ p l) (hsum : ∑ l ∈ Icc 1 k, p l = 1)
    (hpk : ∀ l, k < l → p l = 0) (hu0 : u 0 = 1)
    (hu : ∀ n, 1 ≤ n → u n = ∑ l ∈ Icc 1 n, p l * u (n - l)) :
    ∀ n, 1 ≤ n → u n = 1 → ∃ j ∈ Icc 1 k, p j = 1 := by
  have hb := bounds hp0 hsum hpk hu0 hu
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hun
    by_cases hex : ∃ m, 1 ≤ m ∧ m < n ∧ u m = 1
    · obtain ⟨m, hm1, hmn, hum⟩ := hex
      exact ih m hmn hm1 hum
    · push Not at hex
      have hnn : ∀ j, 0 ≤ p j * (1 - u (n - j)) := fun j =>
        mul_nonneg (hp0 j) (by linarith [(hb (n - j)).2])
      have hS : ∑ j ∈ Icc 1 n, p j * (1 - u (n - j)) = 0 := by
        apply le_antisymm
        · have h1 : ∑ j ∈ Icc 1 n, p j * (1 - u (n - j))
              = ∑ j ∈ Icc 1 n, p j - ∑ j ∈ Icc 1 n, p j * u (n - j) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [h1, ← hu n hn, hun]
          linarith [sum_le_one hp0 hsum hpk n]
        · exact Finset.sum_nonneg fun j _ => hnn j
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hS
      have hpj : ∀ j ∈ Icc 1 n, j ≠ n → p j = 0 := by
        intro j hj hjn
        have hj' := Finset.mem_Icc.mp hj
        have hne : u (n - j) ≠ 1 := hex (n - j) (by omega) (by omega)
        rcases mul_eq_zero.mp (hz j hj) with h | h
        · exact h
        · exact absurd (by linarith) hne
      have hpn : p n = 1 := by
        have h1 := hu n hn
        rw [Finset.sum_eq_single n (fun j hj hjn => by rw [hpj j hj hjn, zero_mul])
          (fun h => absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) h), Nat.sub_self, hu0,
          mul_one] at h1
        rw [← h1, hun]
      refine ⟨n, Finset.mem_Icc.mpr ⟨hn, ?_⟩, hpn⟩
      by_contra hnk
      push Not at hnk
      rw [hpk n hnk] at hpn
      norm_num at hpn

end OMA.Helpers

open OMA.Helpers Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00545.main := by
  intro k hk p hp0 hsum hpk u hu0 hu
  have hb := bounds hp0 hsum hpk hu0 hu
  refine ⟨fun n _ => hb n, ?_, ?_, ?_, ?_⟩
  · obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image (Icc 1 k) u
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
    refine ⟨l, hl, ?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h : n ≤ k
      · exact hmax n (Finset.mem_Icc.mpr ⟨hn, h⟩)
      · push Not at h
        rw [conv hpk hu hn h.le]
        calc ∑ j ∈ Icc 1 k, p j * u (n - j) ≤ ∑ j ∈ Icc 1 k, p j * u l := by
              apply Finset.sum_le_sum
              intro j hj
              have hj' := Finset.mem_Icc.mp hj
              exact mul_le_mul_of_nonneg_left (ih (n - j) (by omega) (by omega)) (hp0 j)
          _ = u l := by rw [← Finset.sum_mul, hsum, one_mul]
  · intro hk2
    obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image (Icc 1 (k - 1)) u
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    refine ⟨l, hl, ?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h : n ≤ k - 1
      · exact hmin n (Finset.mem_Icc.mpr ⟨hn, h⟩)
      · have hkn : k ≤ n := by omega
        rw [conv hpk hu hn hkn]
        calc u l = ∑ j ∈ Icc 1 k, p j * u l := by rw [← Finset.sum_mul, hsum, one_mul]
          _ ≤ ∑ j ∈ Icc 1 k, p j * u (n - j) := by
              apply Finset.sum_le_sum
              intro j hj
              have hj' := Finset.mem_Icc.mp hj
              apply mul_le_mul_of_nonneg_left _ (hp0 j)
              rcases Nat.eq_zero_or_pos (n - j) with h0 | hpos
              · rw [h0, hu0]
                exact (hb l).2
              · exact ih (n - j) (by omega) hpos
  · constructor
    · rintro ⟨n, hn, hun⟩
      exact reach_one hp0 hsum hpk hu0 hu n hn hun
    · rintro ⟨j, hj, hpj⟩
      have hj' := Finset.mem_Icc.mp hj
      have herase : ∑ l ∈ (Icc 1 k).erase j, p l = 0 := by
        have := Finset.add_sum_erase (Icc 1 k) p hj
        linarith
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hp0 l)).mp herase
      refine ⟨j, hj'.1, ?_⟩
      rw [hu j hj'.1, Finset.sum_eq_single j, Nat.sub_self, hu0, hpj, mul_one]
      · intro l hl hlj
        have hl' := Finset.mem_Icc.mp hl
        rw [hz l (Finset.mem_erase.mpr ⟨hlj, Finset.mem_Icc.mpr ⟨hl'.1, by omega⟩⟩), zero_mul]
      · intro h
        exact absurd (Finset.mem_Icc.mpr ⟨hj'.1, le_rfl⟩) h
  · constructor
    · rintro ⟨n, hn, hun⟩
      by_contra hp1
      have hp1' : 0 < p 1 := lt_of_le_of_ne (hp0 1) (Ne.symm hp1)
      have hpos : ∀ m, 0 < u m := by
        intro m
        induction m with
        | zero => rw [hu0]; exact one_pos
        | succ m ih =>
          rw [hu (m + 1) (by omega)]
          have hle : p 1 * u (m + 1 - 1) ≤ ∑ l ∈ Icc 1 (m + 1), p l * u (m + 1 - l) :=
            Finset.single_le_sum (f := fun l => p l * u (m + 1 - l))
              (fun l _ => mul_nonneg (hp0 l) (hb _).1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
          have h2 : 0 < p 1 * u (m + 1 - 1) := by
            rw [Nat.add_sub_cancel]
            exact mul_pos hp1' ih
          linarith
      exact absurd hun (ne_of_gt (hpos n))
    · intro hp1
      refine ⟨1, le_rfl, ?_⟩
      rw [hu 1 le_rfl]
      simp [hp1]
