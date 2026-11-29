import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R4.H1
-- Credit: @Lexovian

private noncomputable def shearEquiv (t : ℝ) : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v 0 + t * v 1, -t * v 0 + v 1]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring
  invFun w := ![(1 + t ^ 2)⁻¹ * (w 0 - t * w 1), (1 + t ^ 2)⁻¹ * (t * w 0 + w 1)]
  left_inv v := by
    have ht : 1 + t ^ 2 ≠ 0 := by positivity
    ext i
    fin_cases i <;> simp <;> field_simp [ht] <;> ring
  right_inv w := by
    have ht : 1 + t ^ 2 ≠ 0 := by positivity
    ext i
    fin_cases i <;> simp <;> field_simp [ht] <;> ring

private noncomputable def euclShear (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans
    ((shearEquiv t).trans (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.symm)

private lemma euclShear_zero (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (euclShear t p) 0 = p 0 + t * p 1 := rfl

private lemma euclShear_one (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (euclShear t p) 1 = -t * p 0 + p 1 := rfl

private lemma vec2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

open Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4.H1 := by
  intro S
  let Bad : Finset ℝ :=
    S.offDiag.image (fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)) ∪
    S.offDiag.image (fun pq => (pq.1 1 - pq.2 1) / (pq.1 0 - pq.2 0))
  let t : ℝ := if h : Bad.Nonempty then Bad.max' h + 1 else 0
  have ht_not_mem : t ∉ Bad := by
    intro hmem
    have hne : Bad.Nonempty := ⟨t, hmem⟩
    have hle : t ≤ Bad.max' hne := Finset.le_max' Bad t hmem
    have ht_def : t = Bad.max' hne + 1 := dif_pos hne
    linarith
  refine ⟨euclShear t, ?_⟩
  intro p hp q hq hpq
  have hpq_mem : (p, q) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩
  constructor
  · intro h0
    rw [euclShear_zero, euclShear_zero] at h0
    by_cases hd1 : p 1 - q 1 = 0
    · apply hpq
      have h1eq : p 1 = q 1 := sub_eq_zero.mp hd1
      have htmul : t * p 1 = t * q 1 := congrArg (fun x => t * x) h1eq
      rw [htmul] at h0
      exact vec2_ext (add_right_cancel h0) h1eq
    · have ht_eq : t = -(p 0 - q 0) / (p 1 - q 1) := by
        rw [eq_div_iff hd1]
        linarith
      apply ht_not_mem
      rw [ht_eq]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, q), hpq_mem, rfl⟩)
  · intro h1
    rw [euclShear_one, euclShear_one] at h1
    by_cases hd0 : p 0 - q 0 = 0
    · apply hpq
      have h0eq : p 0 = q 0 := sub_eq_zero.mp hd0
      have htmul : -t * p 0 = -t * q 0 := congrArg (fun x => -t * x) h0eq
      rw [htmul] at h1
      exact vec2_ext h0eq (add_left_cancel h1)
    · have ht_eq : t = (p 1 - q 1) / (p 0 - q 0) := by
        rw [eq_div_iff hd0]
        linarith
      apply ht_not_mem
      rw [ht_eq]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p, q), hpq_mem, rfl⟩)
