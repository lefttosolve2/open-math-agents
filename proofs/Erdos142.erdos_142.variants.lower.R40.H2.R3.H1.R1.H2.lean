import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R3_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R40.H2.R3.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R40.H2.R3.H1.R1
-- Credit: @MatEE404
-- H2 := if every finite subset of A in [1, 2^j] has at most b j elements and sum b j / 2^j
-- converges, then the sum of 1/n over A converges.
-- Proof: partial sums are sums over finite subsets F of A; the block [2^t, 2^(t+1)) of F lies
-- in [1, 2^(t+1)], so it has at most b (t+1) elements, each with 1/n <= 1/2^t; hence the
-- partial sums are at most 2 * sum b (t+1) / 2^(t+1).

open Finset Real

lemma dyadic_sum (F : Finset ℕ) (w : ℕ → ℝ)
    (hblk : ∀ t, ((F ∩ Finset.Ico (2 ^ t) (2 ^ (t + 1))).card : ℝ) ≤ 2 ^ t * w t) :
    ∑ n ∈ F, ((n : ℝ))⁻¹ ≤ ∑ t ∈ Finset.range (F.sup id + 1), w t := by
  simp only [← one_div]
  rw [← Finset.sum_erase F (by simp : (1 : ℝ) / ((0 : ℕ) : ℝ) = 0)]
  set F' := F.erase 0 with hF'
  have hmaps : ∀ n ∈ F', Nat.log 2 n ∈ Finset.range (F.sup id + 1) := by
    intro n hn
    have h1 : n ≤ F.sup id := Finset.le_sup (f := id) (Finset.mem_of_mem_erase hn)
    have h2 := Nat.log_le_self 2 n
    exact mem_range.mpr (by omega)
  have hfib : ∀ t ∈ Finset.range (F.sup id + 1),
      ∑ n ∈ F' with Nat.log 2 n = t, (1 : ℝ) / n ≤ w t := by
    intro t _
    have hP : (0 : ℝ) < 2 ^ t := by positivity
    have hsub : (F'.filter fun n => Nat.log 2 n = t) ⊆ F ∩ Finset.Ico (2 ^ t) (2 ^ (t + 1)) := by
      intro n hn
      obtain ⟨hnA, hlog⟩ := mem_filter.mp hn
      have hn0 : n ≠ 0 := Finset.ne_of_mem_erase hnA
      refine mem_inter.mpr ⟨Finset.mem_of_mem_erase hnA, mem_Ico.mpr ⟨?_, ?_⟩⟩
      · rw [← hlog]
        exact Nat.pow_log_le_self 2 hn0
      · rw [← hlog]
        exact Nat.lt_pow_succ_log_self (by norm_num) n
    have hcard : ((F'.filter fun n => Nat.log 2 n = t).card : ℝ) ≤ 2 ^ t * w t :=
      le_trans (by exact_mod_cast Finset.card_le_card hsub) (hblk t)
    calc ∑ n ∈ F' with Nat.log 2 n = t, (1 : ℝ) / n
        ≤ ∑ n ∈ F' with Nat.log 2 n = t, (1 : ℝ) / 2 ^ t := by
          apply Finset.sum_le_sum
          intro n hn
          have h1 := (mem_Ico.mp (mem_inter.mp (hsub hn)).2).1
          have h2 : (2 : ℝ) ^ t ≤ n := by exact_mod_cast h1
          exact one_div_le_one_div_of_le hP h2
      _ = ((F'.filter fun n => Nat.log 2 n = t).card : ℝ) * (1 / 2 ^ t) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ t * w t) * (1 / 2 ^ t) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = w t := by field_simp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_le_sum hfib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R3_H1_R1.H2 := by
  intro A b hA hb
  classical
  have hw : Summable (fun t : ℕ => 2 * ((b (t + 1) : ℝ) / 2 ^ (t + 1))) :=
    ((summable_nat_add_iff 1).mpr hb).mul_left 2
  have hw0 : ∀ t : ℕ, 0 ≤ 2 * ((b (t + 1) : ℝ) / 2 ^ (t + 1)) := fun t => by positivity
  apply summable_of_sum_range_le (c := ∑' t : ℕ, 2 * ((b (t + 1) : ℝ) / 2 ^ (t + 1)))
  · intro x
    simp only [Set.indicator_apply]
    split_ifs <;> positivity
  · intro n
    simp only [Set.indicator_apply]
    rw [← Finset.sum_filter]
    refine (dyadic_sum _ (fun t => 2 * ((b (t + 1) : ℝ) / 2 ^ (t + 1))) ?_).trans
      (Summable.sum_le_tsum _ (fun t _ => hw0 t) hw)
    intro t
    have hS := hA (t + 1) ((Finset.range n).filter (fun x => x ∈ A) ∩ Finset.Ico (2 ^ t) (2 ^ (t + 1)))
      (by
        intro x hx
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_Ico] at hx
        have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (by
        intro x hx
        simp only [Finset.coe_inter, Finset.coe_filter, Set.mem_inter_iff, Set.mem_setOf_eq] at hx
        exact hx.1.2)
    calc (((Finset.range n).filter (fun x => x ∈ A) ∩ Finset.Ico (2 ^ t) (2 ^ (t + 1))).card : ℝ)
        ≤ b (t + 1) := by exact_mod_cast hS
      _ = 2 ^ t * (2 * ((b (t + 1) : ℝ) / 2 ^ (t + 1))) := by
          rw [pow_succ]
          field_simp
