import OMAStatements.S_mo_136781
import Mathlib

open OMA.S_mo_136781

lemma bern (A B x c γ : ℝ) (hA : 0 < A) (hB : 0 < B) (hBx : 0 < B + x) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (h : (A + c) / (B + x) ^ γ ≤ A / B ^ γ) : A + c ≤ A * (1 + γ * (x / B)) := by
  have hs : -1 ≤ x / B := by rw [le_div_iff₀ hB]; linarith
  have h1 : (B + x) ^ γ = B ^ γ * (1 + x / B) ^ γ := by
    rw [← Real.mul_rpow hB.le (by linarith)]
    congr 1
    field_simp
  have hpos : 0 < (B + x) ^ γ := Real.rpow_pos_of_pos hBx γ
  have hBg : 0 < B ^ γ := Real.rpow_pos_of_pos hB γ
  rw [div_le_div_iff₀ hpos hBg, h1] at h
  have h2 : A + c ≤ A * (1 + x / B) ^ γ := by
    have h' : (A + c) * B ^ γ ≤ (A * (1 + x / B) ^ γ) * B ^ γ := by nlinarith
    exact le_of_mul_le_mul_right h' hBg
  have h3 := rpow_one_add_le_one_add_mul_self hs hγ0.le hγ1.le
  nlinarith [mul_le_mul_of_nonneg_left h3 hA.le]

theorem OMA.solution : type_of% @OMA.S_mo_136781.main := by
  intro ι _ _ _ a b γ hγ0 hγ1 ha hb
  classical
  let U := (Finset.univ : Finset ι).powerset.filter (fun T => T.Nonempty)
  have hU : U.Nonempty := ⟨Finset.univ, by simp [U]⟩
  obtain ⟨S, hSU, hmax⟩ := Finset.exists_max_image U (score a b γ) hU
  have hSne : S.Nonempty := (Finset.mem_filter.mp hSU).2
  refine ⟨S, hSne, fun T hT => hmax T (by simp [U, hT]), ?_⟩
  intro i hi j hj
  have hA : 0 < ∑ k ∈ S, a k := Finset.sum_pos (fun k _ => ha k) hSne
  have hB : 0 < ∑ k ∈ S, b k := Finset.sum_pos (fun k _ => hb k) hSne
  set A := ∑ k ∈ S, a k with hAdef
  set B := ∑ k ∈ S, b k with hBdef
  have hadd := hmax (insert j S) (by simp [U])
  unfold score at hadd
  rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j), add_comm (b j)] at hadd
  have k1 := bern A B (b j) (a j) γ hA hB (by linarith [hb j]) hγ0 hγ1 hadd
  have hj' : a j / b j ≤ γ * A / B := by
    rw [div_le_iff₀ (hb j)]
    have : γ * A / B * b j = A * (γ * (b j / B)) := by field_simp
    rw [this]; linarith
  have hi' : γ * A / B ≤ a i / b i := by
    by_cases hS1 : (S.erase i).Nonempty
    · have hrem := hmax (S.erase i) (by simp [U, hS1])
      unfold score at hrem
      rw [Finset.sum_erase_eq_sub hi, Finset.sum_erase_eq_sub hi, sub_eq_add_neg, sub_eq_add_neg] at hrem
      have hBi : 0 < B + -b i := by
        have := Finset.sum_pos (fun k _ => hb k) hS1
        rw [Finset.sum_erase_eq_sub hi] at this; linarith
      have k2 := bern A B (-b i) (-a i) γ hA hB hBi hγ0 hγ1 hrem
      rw [le_div_iff₀ (hb i)]
      have : γ * A / B * b i = A * (γ * (b i / B)) := by field_simp
      rw [this]
      have : A * (1 + γ * (-b i / B)) = A - A * (γ * (b i / B)) := by ring
      linarith
    · have hSi : S = {i} := by
        rw [Finset.not_nonempty_iff_eq_empty] at hS1
        rw [← Finset.insert_erase hi, hS1]; rfl
      have eA : A = a i := by rw [hAdef, hSi, Finset.sum_singleton]
      have eB : B = b i := by rw [hBdef, hSi, Finset.sum_singleton]
      rw [eA, eB, mul_div_assoc]
      have : 0 < a i / b i := div_pos (ha i) (hb i)
      nlinarith
  linarith
