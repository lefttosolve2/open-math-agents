import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2
import Mathlib

private lemma odd_sq_range_le (m : ℕ) :
    ∏ j ∈ Finset.range m, (1 + (((2 * j + 3 : ℕ) : ℚ) ^ 2)⁻¹) ≤
      (4 / 3 : ℚ) * ((2 * (m : ℚ) + 3) / (2 * (m : ℚ) + 4)) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have hfac_nonneg : (0 : ℚ) ≤ 1 + (((2 * m + 3 : ℕ) : ℚ) ^ 2)⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_right ih hfac_nonneg
    refine hmul.trans ?_
    have hcast : ((2 * m + 3 : ℕ) : ℚ) = 2 * (m : ℚ) + 3 := by push_cast; ring
    have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    have hd1 : (2 * (m : ℚ) + 3) ≠ 0 := by linarith
    have hd2 : (2 * (m : ℚ) + 4) ≠ 0 := by linarith
    rw [hcast]
    have hstep : ((2 * (m : ℚ) + 3) / (2 * (m : ℚ) + 4)) *
        (1 + ((2 * (m : ℚ) + 3) ^ 2)⁻¹) ≤
        (2 * ((m + 1 : ℕ) : ℚ) + 3) / (2 * ((m + 1 : ℕ) : ℚ) + 4) := by
      push_cast
      rw [le_div_iff₀ (by linarith : (0 : ℚ) < 2 * ((m : ℚ) + 1) + 4)]
      have hlin : (2 * (m : ℚ) + 3) / (2 * (m : ℚ) + 4) * (1 + ((2 * (m : ℚ) + 3) ^ 2)⁻¹) =
          ((2 * (m : ℚ) + 3) ^ 2 + 1) / ((2 * (m : ℚ) + 4) * (2 * (m : ℚ) + 3)) := by
        field_simp [hd1, hd2]
      rw [hlin, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℚ) < (2 * (m : ℚ) + 4) * (2 * (m : ℚ) + 3))]
      nlinarith
    linarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2.H3 := by

  intro n hn S hS
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
  have hab : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    have hprod_div : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) =
        (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) /
        (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp0 : ((p : ℚ) ^ n.factorization p) ≠ 0 := by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      field_simp [hp0]
      ring
    have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
      exact_mod_cast hbal
    have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
      exact_mod_cast hself
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [hprod_div, hnum, hden, mul_div_cancel_right₀ _ hn0]
  have hcore : (∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹)) ≤ 4 / 3 := by
    have hstep1 : (∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹)) ≤
        ∏ z ∈ S, (1 + ((z : ℚ) ^ 2)⁻¹) := by
      apply Finset.prod_le_prod
      · intro z _
        positivity
      · intro z hz
        obtain ⟨hp, _, hz2⟩ := (hS z).mp hz
        have he2 : 2 ≤ n.factorization z :=
          (hp.pow_dvd_iff_le_factorization hpos.ne').mp hz2
        have hz1 : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hp.one_lt.le
        have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z :=
          pow_le_pow_right₀ hz1 he2
        have hzpos : (0 : ℚ) < (z : ℚ) ^ 2 := by
          have := hp.pos
          positivity
        linarith [inv_anti₀ hzpos hpow]
    let M := S.sup id + 1
    let T := (Finset.range M).image (fun j => 2 * j + 3)
    have hST : S ⊆ T := by
      intro z hz
      obtain ⟨hp, hz2, _⟩ := (hS z).mp hz
      have hodd : z % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | h
        · exact absurd rfl hz2
        · exact h
      have hz3 : 3 ≤ z := by have := hp.two_le; omega
      have hzM : z ≤ S.sup id := Finset.le_sup (f := id) hz
      refine Finset.mem_image.mpr ⟨(z - 3) / 2, Finset.mem_range.mpr (by omega), by omega⟩
    have hstep2 : (∏ z ∈ S, (1 + ((z : ℚ) ^ 2)⁻¹)) ≤ ∏ z ∈ T, (1 + ((z : ℚ) ^ 2)⁻¹) := by
      rw [← Finset.prod_sdiff hST]
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity)
        (Finset.one_le_prod fun z _ => le_add_of_nonneg_right (by positivity))
    have hinj : Set.InjOn (fun j => 2 * j + 3) (Finset.range M : Set ℕ) := by
      intro a _ b _ h
      dsimp only at h
      omega
    have hT_eq : ∏ z ∈ T, (1 + ((z : ℚ) ^ 2)⁻¹) =
        ∏ j ∈ Finset.range M, (1 + (((2 * j + 3 : ℕ) : ℚ) ^ 2)⁻¹) :=
      Finset.prod_image (fun a ha b hb h => hinj ha hb h)
    have hstep3 := odd_sq_range_le M
    have hfrac : (2 * (M : ℚ) + 3) / (2 * (M : ℚ) + 4) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℚ) < 2 * (M : ℚ) + 4)]
      linarith
    have hstep4 : (4 / 3 : ℚ) * ((2 * (M : ℚ) + 3) / (2 * (M : ℚ) + 4)) ≤ 4 / 3 := by
      nlinarith
    exact hstep1.trans (hstep2.trans (hT_eq ▸ hstep3.trans hstep4))
  exact ⟨hab, hcore⟩
