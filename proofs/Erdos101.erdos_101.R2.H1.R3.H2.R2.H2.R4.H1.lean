import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R4
-- Credit: @jaredwilder
-- H1 := ∀ T : Finset ℝ², ∃ e : ℝ² ≃ₗ[ℝ] ℝ²,     ∀ p ∈ T, ∀ q ∈ T, p ≠ q → (e p) 0 ≠ (e q) 0 ∧ (e p) 1 ≠ (e q) 1

private noncomputable def direct32 (t u : ℝ) (h : t ≠ u) : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p 0 + t * p 1, p 0 + u * p 1]
  invFun p := WithLp.toLp 2 ![(u*p 0-t*p 1)/(u-t), (p 1-p 0)/(u-t)]
  left_inv := by
    intro p
    ext i
    fin_cases i <;> dsimp
    · field_simp
      ring
    · field_simp
      ring
  right_inv := by
    intro p
    ext i
    fin_cases i <;> dsimp
    · field_simp
      ring
    · field_simp
      ring
  map_add' := by
    intro p q
    ext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' := by
    intro r p
    ext i
    fin_cases i <;> simp [Pi.smul_apply] <;> ring
private theorem direct32_apply0 (t u : ℝ) (h : t ≠ u) (p : EuclideanSpace ℝ (Fin 2)) :
    (direct32 t u h p) 0 = p 0 + t * p 1 := by rfl
private theorem direct32_apply1 (t u : ℝ) (h : t ≠ u) (p : EuclideanSpace ℝ (Fin 2)) :
    (direct32 t u h p) 1 = p 0 + u * p 1 := by rfl

private theorem slope32 (S : Finset (EuclideanSpace ℝ (Fin 2))) (avoid : ℝ) :
    ∃ t : ℝ, t ≠ avoid ∧ ∀ p ∈ S, ∀ q ∈ S,
      p 0 + t * p 1 = q 0 + t * q 1 → p = q := by
  classical
  let bad := (S ×ˢ S).image (fun pq => (pq.2 0-pq.1 0)/(pq.1 1-pq.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert avoid bad)
  have hne : t ≠ avoid := by
    intro he
    apply ht
    simpa [he]
  refine ⟨t, hne, ?_⟩
  intro p hp q hq he
  by_cases h : p 1 = q 1
  · have h0 : p 0 = q 0 := by rw [h] at he; linarith
    ext i
    fin_cases i <;> assumption
  · have hne : p 1-q 1 ≠ 0 := sub_ne_zero.mpr h
    have ht' : t = (q 0-p 0)/(p 1-q 1) := (eq_div_iff hne).mpr (by nlinarith [he])
    exact (ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,ht'.symm⟩))).elim

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4.H1 := by
  intro S
  obtain ⟨t, _, ht⟩ := slope32 S 0
  obtain ⟨u, hun, hu⟩ := slope32 S t
  refine ⟨direct32 t u hun.symm, ?_⟩
  intro p hp q hq hpq
  constructor
  · intro he
    apply hpq
    apply ht p hp q hq
    simpa only [direct32_apply0] using he
  · intro he
    apply hpq
    apply hu p hp q hq
    simpa only [direct32_apply1] using he
