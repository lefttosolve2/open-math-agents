-- Upstream: statements/mo-314715.lean (declaration OMA.S_mo_314715.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_314715
import Mathlib

open OMA.S_mo_314715 Matrix

namespace SB314715

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

lemma real_mul {K : Type*} [Fintype K] (A : Matrix I J ℤ) (B : Matrix J K ℤ) :
    realEntries (A * B) = realEntries A * realEntries B := Matrix.map_mul

lemma real_one : realEntries (1 : Matrix I I ℤ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

lemma vec_incl (e : J ↪ I) (w : I → ℝ) : w ᵥ* realEntries (inclusion e) = w ∘ e := by
  funext j
  simp [vecMul, dotProduct, inclusion, realEntries]

lemma key (e : J ↪ I) (C : Matrix I I ℤ) (C' : Matrix J J ℤ) (A : Matrix I J ℤ)
    (hCA : C * A = inclusion e * C') (w : I → ℝ) :
    (w ∘ e) ᵥ* realEntries C' = (w ᵥ* realEntries C) ᵥ* realEntries A := by
  rw [vecMul_vecMul, ← real_mul, hCA, real_mul, ← vecMul_vecMul, vec_incl]

end SB314715

open SB314715 in
theorem OMA.solution : type_of% @OMA.S_mo_314715.main := by
  intro I J _ _ _ _ e C Cinv C' Cinv' h1 h2 h3 A
  have hA : A = Cinv * (inclusion e * C') := rfl
  have hCA : C * A = inclusion e * C' := by
    rw [hA, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  refine ⟨hCA, fun B hB => ?_, ⟨fun hw => ?_, fun hpos => ?_⟩⟩
  · rw [hA, ← hB, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  · intro i j
    by_contra hneg
    push_neg at hneg
    have hle : (A i j : ℝ) ≤ -1 := by exact_mod_cast (show A i j ≤ -1 by omega)
    set S : ℝ := ∑ k, |(A k j : ℝ)| with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun k _ => abs_nonneg _)
    set ε : ℝ := 1 / (S + 1) with hε
    have hε0 : 0 < ε := by rw [hε]; positivity
    set u : I → ℝ := fun k => ε + if k = i then 1 else 0 with hu
    have hupos : ∀ k, 0 < u k := by
      intro k; simp only [hu]; split_ifs <;> linarith
    have hwC : (u ᵥ* realEntries Cinv) ᵥ* realEntries C = u := by
      rw [vecMul_vecMul, ← real_mul, h2, real_one, vecMul_one]
    have hmem : (u ᵥ* realEntries Cinv) ∈ chamber C := by
      intro k; rw [hwC]; exact hupos k
    have hc := hw _ hmem j
    rw [key e C C' A hCA, hwC] at hc
    have hcalc : (u ᵥ* realEntries A) j = ε * ∑ k, (A k j : ℝ) + (A i j : ℝ) := by
      simp only [vecMul, dotProduct, hu, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, realEntries,
        Matrix.map_apply, eq_intCast]
    have hb1 : ε * ∑ k, (A k j : ℝ) ≤ ε * S :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => le_abs_self _)) hε0.le
    have hb2 : ε * S < 1 := by
      rw [hε, one_div, inv_mul_lt_iff₀ (by linarith)]; linarith
    linarith
  · intro w hw j
    rw [key e C C' A hCA w]
    have hcol : ∃ k, A k j ≠ 0 := by
      by_contra hz
      push_neg at hz
      have hC'0 : ∀ j', C' j' j = 0 := by
        intro j'
        have h4 := congrFun (congrFun hCA (e j')) j
        have h5 : (C * A) (e j') j = 0 := by
          simp only [Matrix.mul_apply, hz, mul_zero, Finset.sum_const_zero]
        rw [h5] at h4
        rw [h4]
        simp [Matrix.mul_apply, inclusion]
      have h6 := congrFun (congrFun h3 j) j
      simp only [Matrix.mul_apply, hC'0, mul_zero, Finset.sum_const_zero, Matrix.one_apply_eq] at h6
      exact zero_ne_one h6
    obtain ⟨k, hk⟩ := hcol
    simp only [vecMul, dotProduct]
    apply Finset.sum_pos'
    · intro l _
      exact mul_nonneg (hw l).le (by simp [realEntries]; exact_mod_cast hpos l j)
    · refine ⟨k, Finset.mem_univ _, mul_pos (hw k) ?_⟩
      have : 0 < A k j := lt_of_le_of_ne (hpos k j) (Ne.symm hk)
      simp [realEntries]; exact_mod_cast this
