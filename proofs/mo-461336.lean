import OMAStatements.S_mo_461336
import Mathlib

open OMA.S_mo_461336 in
theorem OMA.solution : type_of% @OMA.S_mo_461336.main := by
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  let p : Fin n → Fin n → ℝ := fun i j => if i = j then (n : ℝ)⁻¹ else 0
  let q : Fin n → Fin n → ℝ := fun _ _ => ((n : ℝ) ^ 2)⁻¹
  have rp : ∀ i, row p i = (n : ℝ)⁻¹ := by intro i; simp [row, p]
  have cp : ∀ j, col p j = (n : ℝ)⁻¹ := by intro j; simp [col, p]
  have rq : ∀ i, row q i = (n : ℝ)⁻¹ := by intro i; simp [row, q]; field_simp
  have cq : ∀ j, col q j = (n : ℝ)⁻¹ := by intro j; simp [col, q]; field_simp
  have hpr : ∀ δ, probable p δ = probable q δ := by
    intro δ; ext w; simp [probable, cp, cq]
  refine ⟨p, q, fun i j => ⟨by simp only [p]; split_ifs <;> positivity, by positivity⟩, ?_, ?_,
    fun i => ⟨rp i, rq i⟩, fun j => ⟨cp j, cq j⟩, hpr, fun δ ε => by rw [hpr δ], ?_, ?_, ?_⟩
  · simp [p]; field_simp
  · simp [q]; field_simp
  · have hlog : ∀ i : Fin n, ∑ j, p i j * Real.log (p i j / (row p i * col p j)) = (n : ℝ)⁻¹ * Real.log n := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [p, if_pos rfl, rp, cp]
        congr 2
        field_simp
      · intro j _ hj
        simp [p, Ne.symm hj]
      · simp
    simp only [mutualInfo, hlog]
    simp; field_simp
  · simp only [mutualInfo, rq, cq, q]
    have : ((n : ℝ) ^ 2)⁻¹ / ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) = 1 := by field_simp
    simp [this]
  · have h1 : mutualInfo p = Real.log n := by
      have hlog : ∀ i : Fin n, ∑ j, p i j * Real.log (p i j / (row p i * col p j)) = (n : ℝ)⁻¹ * Real.log n := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp only [p, if_pos rfl, rp, cp]
          congr 2
          field_simp
        · intro j _ hj
          simp [p, Ne.symm hj]
        · simp
      simp only [mutualInfo, hlog]
      simp; field_simp
    have h2 : mutualInfo q = 0 := by
      simp only [mutualInfo, rq, cq, q]
      have : ((n : ℝ) ^ 2)⁻¹ / ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) = 1 := by field_simp
      simp [this]
    rw [h1, h2]
    exact (Real.log_pos hn1).ne'
