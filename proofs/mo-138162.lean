import OMAStatements.S_mo_138162

open Matrix
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_138162.main := by
  classical
  intro n m A₀ P A _ ⟨w, hw⟩
  let C : Matrix (Fin n × Fin n) (Fin m) ℝ := fun p i => A i p.1 p.2
  obtain ⟨s, _, _, hs, hli⟩ := exists_linearIndepOn_extension
    (s := (∅ : Set (Fin m))) (t := Set.univ)
    (v := C.col) (K := ℝ) (by simp) (Set.empty_subset _)
  let S := s.toFinset
  have hsS : (↑S : Set (Fin m)) = s := Set.coe_toFinset s
  let B : Matrix (Fin n × Fin n) S ℝ := fun p i => A i p.1 p.2
  let v : Fin n × Fin n → ℝ := fun p => (P - A₀) p.1 p.2
  have hCv : C *ᵥ w = v := by
    funext p
    have hw' := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M p.1 p.2) hw
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hw'
    simp only [v, Matrix.sub_apply, mulVec, dotProduct, C]
    rw [Finset.sum_congr rfl (fun i _ => mul_comm (A i p.1 p.2) (w i))]
    linarith
  have hrange : LinearMap.range B.mulVecLin = LinearMap.range C.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    have hB : Set.range B.col = C.col '' (S : Set (Fin m)) := by
      ext z
      simp only [Set.mem_range, Set.mem_image]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, i.property, hi⟩,
        fun ⟨i, hi, hz⟩ => ⟨⟨i, hi⟩, hz⟩⟩
    rw [hB, hsS]
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_subset_range _ _)
    · apply Submodule.span_le.mpr
      simpa using hs
  have hv : v ∈ LinearMap.range B.mulVecLin := by
    rw [hrange]
    exact ⟨w, hCv⟩
  obtain ⟨y, hy⟩ := hv
  change B *ᵥ y = v at hy
  have hli' : LinearIndepOn ℝ C.col (S : Set (Fin m)) := hsS ▸ hli
  have hBli : LinearIndependent ℝ B.col := by
    change LinearIndependent ℝ (fun i : S => C.col i)
    exact hli'
  have hker : LinearMap.ker B.mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff.mpr hBli)
  have hunit : IsUnit (Bᵀ * B).det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    have hker' : LinearMap.ker (Bᵀ * B).mulVecLin = ⊥ := by
      rwa [Matrix.ker_mulVecLin_transpose_mul_self]
    exact LinearMap.ker_eq_bot.mp hker'
  have hformula : ((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ v = y := by
    rw [← hy, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hunit, one_mulVec]
  let x (i : Fin m) : ℝ := if h : i ∈ S then y ⟨i, h⟩ else 0
  refine ⟨S, x, hunit, fun i => ?_, fun i hi => by simp [x, hi], ?_⟩
  · change x i = (((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ v) i
    rw [hformula]
    simp [x, i.property]
  · ext p q
    have hpq := congrFun hy (p, q)
    simp only [mulVec, dotProduct, B, v, Matrix.sub_apply] at hpq
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show (∑ i, x i * A i p q) = ∑ i : S, A i p q * y i by
      calc
        _ = ∑ i ∈ S, x i * A i p q := by
          symm
          exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [x, hi])
        _ = ∑ i : S, x i * A i p q := by
          change _ = ∑ i ∈ S.attach, x i * A i p q
          exact (Finset.sum_attach S (fun i => x i * A i p q)).symm
        _ = _ := Finset.sum_congr rfl fun i _ => by simp [x, i.property, mul_comm]]
    linarith
