import OMAStatements.S_mo_136781
import Mathlib

open OMA.S_mo_136781

private lemma tangent_rpow (γ t : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (ht : 0 ≤ t) :
    t ^ γ ≤ γ * t + (1 - γ) := by
  have h := Real.geom_mean_le_arith_mean2_weighted
    hγ (sub_nonneg.mpr hγ1) ht (by norm_num : (0:ℝ) ≤ 1)
    (show γ + (1 - γ) = 1 by ring)
  simpa using h

private lemma tangent_scaled (γ B C : ℝ)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hB : 0 < B) (hC : 0 ≤ C) :
    C ^ γ * B ≤ (γ * C + (1 - γ) * B) * B ^ γ := by
  have h0 := Real.geom_mean_le_arith_mean2_weighted
    hγ (sub_nonneg.mpr hγ1) hC hB.le
    (show γ + (1 - γ) = 1 by ring)
  have hpow : B ^ (1 - γ) * B ^ γ = B := by
    rw [← Real.rpow_add hB]
    simp
  have hpowPos : 0 ≤ B ^ γ := Real.rpow_nonneg hB.le _
  have hmul := mul_le_mul_of_nonneg_right h0 hpowPos
  calc
    C ^ γ * B = (C^γ * B^(1-γ)) * B^γ := by rw [mul_assoc, hpow]
    _ ≤ (γ*C + (1-γ)*B)*B^γ := hmul

private lemma missing_ratio_le
    (γ A B a b : ℝ)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 < B) (hb : 0 ≤ b)
    (hOpt : (A+a)/(B+b)^γ ≤ A/B^γ) :
    a * B ≤ γ * A * b := by
  have hC : 0 ≤ B+b := by linarith
  have hBpow : 0 < B^γ := Real.rpow_pos_of_pos hB _
  have hCpow : 0 < (B+b)^γ := Real.rpow_pos_of_pos (by linarith) _
  have hcmp : (A+a)*B^γ ≤ A*(B+b)^γ :=
    (div_le_div_iff₀ hCpow hBpow).mp hOpt
  have ht := tangent_scaled γ B (B+b) hγ hγ1 hB hC
  have hlim : ((A+a)*B) * B^γ ≤ (A*(B+γ*b)) * B^γ := by
    calc
      ((A+a)*B)*B^γ = ((A+a)*B^γ)*B := by ring
      _ ≤ (A*(B+b)^γ)*B := mul_le_mul_of_nonneg_right hcmp hB.le
      _ = A*((B+b)^γ*B) := by ring
      _ ≤ A*((γ*(B+b)+(1-γ)*B)*B^γ) :=
        mul_le_mul_of_nonneg_left ht hA
      _ = (A*(B+γ*b))*B^γ := by ring
  have hm := (mul_le_mul_iff_of_pos_right hBpow).mp hlim
  nlinarith

private lemma selected_ratio_ge
    (γ A B a b : ℝ)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 < B) (hbpos : 0 < B-b)
    (hOpt : (A-a)/(B-b)^γ ≤ A/B^γ) :
    γ * A * b ≤ a * B := by
  have hbB : 0 ≤ B-b := hbpos.le
  have hBpow : 0 < B^γ := Real.rpow_pos_of_pos hB _
  have hCpow : 0 < (B-b)^γ := Real.rpow_pos_of_pos hbpos _
  have hcmp : (A-a)*B^γ ≤ A*(B-b)^γ :=
    (div_le_div_iff₀ hCpow hBpow).mp hOpt
  have ht := tangent_scaled γ B (B-b) hγ hγ1 hB hbB
  have hlim : ((A-a)*B)*B^γ ≤ (A*(B-γ*b))*B^γ := by
    calc
      ((A-a)*B)*B^γ = ((A-a)*B^γ)*B := by ring
      _ ≤ (A*(B-b)^γ)*B := mul_le_mul_of_nonneg_right hcmp hB.le
      _ = A*((B-b)^γ*B) := by ring
      _ ≤ A*((γ*(B-b)+(1-γ)*B)*B^γ) :=
        mul_le_mul_of_nonneg_left ht hA
      _ = (A*(B-γ*b))*B^γ := by ring
  have hm := (mul_le_mul_iff_of_pos_right hBpow).mp hlim
  nlinarith



private theorem optimum_threshold
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (γ : ℝ)
    (hγ : 0 < γ) (hγ1 : γ < 1)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (S : Finset ι) (hSn : S.Nonempty)
    (hOpt : ∀ T : Finset ι, T.Nonempty → score a b γ T ≤ score a b γ S) :
    (∀ i ∈ S, γ * (∑ k ∈ S, a k) * (b i) ≤ (a i) * (∑ k ∈ S, b k)) ∧
    (∀ j ∉ S, (a j) * (∑ k ∈ S, b k) ≤ γ * (∑ k ∈ S, a k) * (b j)) := by
  let A : ℝ := ∑ k ∈ S, a k
  let B : ℝ := ∑ k ∈ S, b k
  have hA : 0 < A := Finset.sum_pos (fun k hk => ha k) hSn
  have hB : 0 < B := Finset.sum_pos (fun k hk => hb k) hSn
  constructor
  · intro i hi
    by_cases hErase : (S.erase i).Nonempty
    · have hAE : (∑ k ∈ S.erase i, a k) = A - a i := by
        have hh := Finset.sum_erase_add S a hi
        dsimp [A] at hh ⊢
        linarith
      have hBE : (∑ k ∈ S.erase i, b k) = B - b i := by
        have hh := Finset.sum_erase_add S b hi
        dsimp [B] at hh ⊢
        linarith
      have hBP : 0 < B - b i := by
        rw [← hBE]
        exact Finset.sum_pos (fun k hk => hb k) hErase
      have hScore : (A-a i)/(B-b i)^γ ≤ A/B^γ := by
        simpa only [score, hAE, hBE, A, B] using hOpt (S.erase i) hErase
      exact selected_ratio_ge γ A B (a i) (b i) hγ.le hγ1.le hA.le hB hBP hScore
    · have hS : S = {i} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        constructor
        · exact hi
        · intro j hj
          by_contra hji
          exact hErase (Finset.nonempty_iff_ne_empty.mpr (by
            intro hz
            have : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hji, hj⟩
            simpa [hz] using this))
      subst S
      simp only [Finset.sum_singleton, A, B]
      have hz : 0 ≤ (a i) * (b i) := mul_nonneg (ha i).le (hb i).le
      nlinarith [mul_nonneg (sub_nonneg.mpr hγ1.le) hz]
  · intro j hj
    have hAadd : (∑ k ∈ insert j S, a k) = A + a j := by
      rw [Finset.sum_insert hj]
      simp [A, add_comm]
    have hBadd : (∑ k ∈ insert j S, b k) = B + b j := by
      rw [Finset.sum_insert hj]
      simp [B, add_comm]
    have hScore : (A+a j)/(B+b j)^γ ≤ A/B^γ := by
      simpa only [score, hAadd, hBadd, A, B] using
        hOpt (insert j S) (⟨j, Finset.mem_insert_self j S⟩)
    exact missing_ratio_le γ A B (a j) (b j) hγ.le hγ1.le hA.le hB (hb j).le hScore

private theorem ratio_sorted_optimizer
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a b : ι → ℝ) (γ : ℝ)
    (hγ : 0 < γ) (hγ1 : γ < 1)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃ S : Finset ι,
      S.Nonempty ∧
      (∀ T : Finset ι, T.Nonempty → score a b γ T ≤ score a b γ S) ∧
      ∀ i ∈ S, ∀ j ∉ S, a j / b j ≤ a i / b i := by
  classical
  let candidates : Finset (Finset ι) :=
    Finset.univ.powerset.filter Finset.Nonempty
  have hc : candidates.Nonempty := by
    obtain ⟨i0⟩ := ‹Nonempty ι›
    refine ⟨{i0}, ?_⟩
    simp [candidates]
  obtain ⟨S, hSc, hMax⟩ := Finset.exists_max_image candidates (score a b γ) hc
  have hS : S.Nonempty := (Finset.mem_filter.mp hSc).2
  have hOpt (T : Finset ι) (hT : T.Nonempty) :
      score a b γ T ≤ score a b γ S := by
    apply hMax T
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_powerset.mpr (Finset.subset_univ T)
    · exact hT
  refine ⟨S, hS, hOpt, ?_⟩
  obtain ⟨hSelected, hMissing⟩ :=
    optimum_threshold a b γ hγ hγ1 ha hb S hS hOpt
  have hB : 0 < ∑ i ∈ S, b i := Finset.sum_pos (fun k hk => hb k) hS
  intro i hi j hj
  have hL := mul_le_mul_of_nonneg_right (hMissing j hj) (hb i).le
  have hR := mul_le_mul_of_nonneg_right (hSelected i hi) (hb j).le
  have hcross : (a j * b i) * (∑ k ∈ S, b k) ≤
      (a i * b j) * (∑ k ∈ S, b k) := by
    nlinarith
  have hratio : (a j * b i) ≤ a i * b j :=
    (mul_le_mul_iff_of_pos_right hB).mp hcross
  exact (div_le_div_iff₀ (hb j) (hb i)).2 hratio


theorem OMA.solution : type_of% @OMA.S_mo_136781.main := by
  intro ι _ _ _ a b γ hγ hγ1 ha hb
  exact ratio_sorted_optimizer a b γ hγ hγ1 ha hb
