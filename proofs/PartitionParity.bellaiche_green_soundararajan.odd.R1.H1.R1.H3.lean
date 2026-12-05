-- Credit: @henry200803
import OMAReductions.R_PartitionParity_bellaiche_green_soundararajan_odd_R1_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PartitionSquarefreeSieve

open Finset
open scoped BigOperators

private lemma exists_prime_sq_dvd_of_not_squarefree {n : ℕ} (h : ¬ Squarefree n) :
    ∃ p : ℕ, p.Prime ∧ p * p ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  exact h

private lemma prime_bounds_of_sq_dvd_prog {K k p : ℕ} (hk : k < 2 * K) (hp : p.Prime)
    (hdvd : p * p ∣ 24 * k + 23) :
    5 ≤ p ∧ p ≤ Nat.sqrt (48 * K + 23) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hdvd
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hdvd
    omega
  have hp4 : p ≠ 4 := by
    rintro rfl
    exact absurd hp (by decide)
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hp5 : 5 ≤ p := by omega
  have hle : p * p ≤ 48 * K + 23 := by
    have hpos : 0 < 24 * k + 23 := by omega
    have h1 : p * p ≤ 24 * k + 23 := Nat.le_of_dvd hpos hdvd
    omega
  exact ⟨hp5, Nat.le_sqrt.mpr hle⟩

private lemma coprime_24_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p * p).Coprime 24 := by
  have hp_cop : p.Coprime 24 := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have hle : p < 25 := by have := Nat.le_of_dvd (by decide) hd; omega
    have hcheck : ∀ q : Fin 25, 5 ≤ q.val → q.val.Prime → ¬ q.val ∣ 24 := by decide
    exact hcheck ⟨p, hle⟩ hp5 hp hd
  exact hp_cop.mul_left hp_cop

private lemma fiber_card_le (K p : ℕ) (hp5 : 5 ≤ p) :
    ((Finset.Ico K (2 * K)).filter (fun k => p.Prime ∧ p * p ∣ 24 * k + 23)).card ≤
      K / (p * p) + 1 := by
  let F := (Finset.Ico K (2 * K)).filter (fun k => p.Prime ∧ p * p ∣ 24 * k + 23)
  by_cases hne : F.Nonempty
  · let k₀ := F.min' hne
    have hk₀_mem : k₀ ∈ F := Finset.min'_mem F hne
    have hk₀_Ico := (Finset.mem_filter.mp hk₀_mem).1
    have hp : p.Prime := (Finset.mem_filter.mp hk₀_mem).2.1
    have hd₀ : p * p ∣ 24 * k₀ + 23 := (Finset.mem_filter.mp hk₀_mem).2.2
    have hcop : (p * p).Coprime 24 := coprime_24_of_prime_ge_five hp hp5
    let f : ℕ → ℕ := fun k => (k - k₀) / (p * p)
    have hmaps : ∀ k ∈ F, f k ∈ Finset.range (K / (p * p) + 1) := by
      intro k hk
      have hk_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
      have hk₀_bounds := Finset.mem_Ico.mp hk₀_Ico
      have hdiff_le : k - k₀ ≤ K := by omega
      have hdiv_le : (k - k₀) / (p * p) ≤ K / (p * p) := Nat.div_le_div_right hdiff_le
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv_le)
    have hinj : Set.InjOn f F := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hk₁_ge : k₀ ≤ k₁ := Finset.min'_le F k₁ hk₁
      have hk₂_ge : k₀ ≤ k₂ := Finset.min'_le F k₂ hk₂
      have hd₁ : p * p ∣ 24 * k₁ + 23 := (Finset.mem_filter.mp hk₁).2.2
      have hd₂ : p * p ∣ 24 * k₂ + 23 := (Finset.mem_filter.mp hk₂).2.2
      have hsub1 : p * p ∣ 24 * (k₁ - k₀) := by
        have h : 24 * (k₁ - k₀) = (24 * k₁ + 23) - (24 * k₀ + 23) := by omega
        rw [h]
        exact Nat.dvd_sub hd₁ hd₀
      have hsub2 : p * p ∣ 24 * (k₂ - k₀) := by
        have h : 24 * (k₂ - k₀) = (24 * k₂ + 23) - (24 * k₀ + 23) := by omega
        rw [h]
        exact Nat.dvd_sub hd₂ hd₀
      have hdvd1 : p * p ∣ k₁ - k₀ := hcop.dvd_of_dvd_mul_left hsub1
      have hdvd2 : p * p ∣ k₂ - k₀ := hcop.dvd_of_dvd_mul_left hsub2
      have he1 : k₁ - k₀ = (p * p) * f k₁ := (Nat.mul_div_cancel' hdvd1).symm
      have he2 : k₂ - k₀ = (p * p) * f k₂ := (Nat.mul_div_cancel' hdvd2).symm
      have hdiff_eq : k₁ - k₀ = k₂ - k₀ := by rw [he1, he2, heq]
      omega
    have hcard := Finset.card_le_card_of_injOn f hmaps hinj
    simpa [F] using hcard
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [F, hne]

private lemma sum_inv_telescoping_eq (n : ℕ) :
    ∑ m ∈ Finset.Icc 5 (n + 5), ((1 : ℚ) / ((m : ℚ) - 1) - (1 : ℚ) / (m : ℚ)) =
      1 / 4 - 1 / ((n + 5 : ℕ) : ℚ) := by
  induction n with
  | zero =>
    have h5 : Finset.Icc 5 5 = {5} := by decide
    rw [h5]
    norm_num
  | succ k ih =>
    rw [show k + 1 + 5 = (k + 5) + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

private lemma sum_inv_telescoping_le : ∀ M : ℕ,
    ∑ m ∈ Finset.Icc 5 M, ((1 : ℚ) / ((m : ℚ) - 1) - (1 : ℚ) / (m : ℚ)) ≤ 1 / 4
  | 0 | 1 | 2 | 3 | 4 => by simp
  | n + 5 => by
    rw [sum_inv_telescoping_eq n]
    have hpos : (0 : ℚ) ≤ 1 / ((n + 5 : ℕ) : ℚ) := by positivity
    linarith

private lemma div_sq_le_telescoping (K m : ℕ) (hm : 5 ≤ m) :
    ((K / (m * m) : ℕ) : ℚ) ≤ (K : ℚ) * ((1 : ℚ) / ((m : ℚ) - 1) - (1 : ℚ) / (m : ℚ)) := by
  have hm_q : (5 : ℚ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℚ) < m := by linarith
  have hm1_pos : (0 : ℚ) < (m : ℚ) - 1 := by linarith
  have hdiv : ((K / (m * m) : ℕ) : ℚ) * ((m : ℚ) * (m : ℚ)) ≤ (K : ℚ) := by
    have hnat : (K / (m * m)) * (m * m) ≤ K := Nat.div_mul_le_self K (m * m)
    exact_mod_cast hnat
  have h1 : ((K / (m * m) : ℕ) : ℚ) ≤ (K : ℚ) / ((m : ℚ) * (m : ℚ)) :=
    (le_div_iff₀ (mul_pos hm_pos hm_pos)).mpr hdiv
  have h2 : (1 : ℚ) / ((m : ℚ) * (m : ℚ)) ≤ (1 : ℚ) / ((m : ℚ) - 1) - (1 : ℚ) / (m : ℚ) := by
    rw [div_sub_div _ _ hm1_pos.ne' hm_pos.ne',
      div_le_div_iff₀ (mul_pos hm_pos hm_pos) (mul_pos hm1_pos hm_pos)]
    nlinarith
  calc ((K / (m * m) : ℕ) : ℚ)
      ≤ (K : ℚ) * ((1 : ℚ) / ((m : ℚ) * (m : ℚ))) := by simpa [div_eq_mul_inv] using h1
    _ ≤ (K : ℚ) * ((1 : ℚ) / ((m : ℚ) - 1) - (1 : ℚ) / (m : ℚ)) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg K)

private lemma sqrt_prog_mul_four_le {K : ℕ} (hK : 1024 ≤ K) :
    4 * Nat.sqrt (48 * K + 23) ≤ K := by
  set M := Nat.sqrt (48 * K + 23)
  have hsq : M * M ≤ 48 * K + 23 := Nat.sqrt_le (48 * K + 23)
  by_contra hgt
  have hgt' : K + 1 ≤ 4 * M := by omega
  have h1 : (K + 1) * (K + 1) ≤ (4 * M) * (4 * M) := Nat.mul_le_mul hgt' hgt'
  nlinarith

theorem squarefree_prog_half_density
    (inst : DecidablePred (fun k : ℕ => Squarefree (24 * k + 23))) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      K ≤ 2 * (@Finset.filter ℕ (fun k => Squarefree (24 * k + 23)) inst (Finset.Ico K (2 * K))).card := by
  refine ⟨1024, fun K hK => ?_⟩
  let B := Finset.Ico K (2 * K)
  let good := B.filter (fun k => Squarefree (24 * k + 23))
  let bad := B.filter (fun k => ¬ Squarefree (24 * k + 23))
  have hgood_eq : @Finset.filter ℕ (fun k => Squarefree (24 * k + 23)) inst B = good := by
    apply Finset.filter_congr_decidable
  have hpart : good.card + bad.card = K := by
    have h1 : good.card + bad.card = B.card :=
      Finset.card_filter_add_card_filter_not (p := fun k => Squarefree (24 * k + 23)) (s := B)
    have hB : B.card = K := by simp [B, Nat.card_Ico]; omega
    omega
  let M := Nat.sqrt (48 * K + 23)
  let F : ℕ → Finset ℕ := fun p => B.filter (fun k => p.Prime ∧ p * p ∣ 24 * k + 23)
  have hcov : bad ⊆ (Finset.Icc 5 M).biUnion F := by
    intro k hk
    have hkB : k ∈ B := (Finset.mem_filter.mp hk).1
    have hk_not : ¬ Squarefree (24 * k + 23) := (Finset.mem_filter.mp hk).2
    have hk_lt : k < 2 * K := (Finset.mem_Ico.mp hkB).2
    obtain ⟨p, hp, hdvd⟩ := exists_prime_sq_dvd_of_not_squarefree hk_not
    have hbds := prime_bounds_of_sq_dvd_prog hk_lt hp hdvd
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr hbds, Finset.mem_filter.mpr ⟨hkB, hp, hdvd⟩⟩
  have hbad_nat : bad.card ≤ ∑ p ∈ Finset.Icc 5 M, (K / (p * p) + 1) := by
    calc bad.card ≤ ((Finset.Icc 5 M).biUnion F).card := Finset.card_le_card hcov
      _ ≤ ∑ p ∈ Finset.Icc 5 M, (F p).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ Finset.Icc 5 M, (K / (p * p) + 1) :=
          Finset.sum_le_sum fun p hp => fiber_card_le K p (Finset.mem_Icc.mp hp).1
  have hbad_q : (bad.card : ℚ) ≤ (K : ℚ) / 2 := by
    have hcast : (bad.card : ℚ) ≤ ∑ m ∈ Finset.Icc 5 M, (((K / (m * m) : ℕ) : ℚ) + 1) := by
      exact_mod_cast hbad_nat
    have hsum_split : (∑ m ∈ Finset.Icc 5 M, (((K / (m * m) : ℕ) : ℚ) + 1)) =
        (∑ m ∈ Finset.Icc 5 M, ((K / (m * m) : ℕ) : ℚ)) + ((Finset.Icc 5 M).card : ℚ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_main : (∑ m ∈ Finset.Icc 5 M, ((K / (m * m) : ℕ) : ℚ)) ≤ (K : ℚ) / 4 := by
      calc (∑ m ∈ Finset.Icc 5 M, ((K / (m * m) : ℕ) : ℚ))
          ≤ ∑ m ∈ Finset.Icc 5 M,
              (K : ℚ) * ((1 : ℚ) / ((m : ℚ) - 1) - (1 : ℚ) / (m : ℚ)) :=
            Finset.sum_le_sum fun m hm => div_sq_le_telescoping K m (Finset.mem_Icc.mp hm).1
        _ = (K : ℚ) * ∑ m ∈ Finset.Icc 5 M, ((1 : ℚ) / ((m : ℚ) - 1) - (1 : ℚ) / (m : ℚ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (K : ℚ) * (1 / 4 : ℚ) :=
            mul_le_mul_of_nonneg_left (sum_inv_telescoping_le M) (Nat.cast_nonneg K)
        _ = (K : ℚ) / 4 := by ring
    have hcard_Icc : (Finset.Icc 5 M).card ≤ M := by
      rw [Nat.card_Icc]; omega
    have h4M : 4 * M ≤ K := sqrt_prog_mul_four_le hK
    have hcard_q : ((Finset.Icc 5 M).card : ℚ) ≤ (K : ℚ) / 4 := by
      have h1 : ((Finset.Icc 5 M).card : ℚ) ≤ (M : ℚ) := by exact_mod_cast hcard_Icc
      have h2 : 4 * (M : ℚ) ≤ (K : ℚ) := by exact_mod_cast h4M
      linarith
    linarith
  have h2bad : 2 * bad.card ≤ K := by
    have hq : (2 : ℚ) * (bad.card : ℚ) ≤ (K : ℚ) := by linarith
    exact_mod_cast hq
  change K ≤ 2 * (@Finset.filter ℕ (fun k => Squarefree (24 * k + 23)) inst B).card
  rw [hgood_eq]
  omega

end PartitionSquarefreeSieve

theorem OMA.solution :
    OMA.R_PartitionParity_bellaiche_green_soundararajan_odd_R1_H1_R1.H3 :=
  PartitionSquarefreeSieve.squarefree_prog_half_density _
