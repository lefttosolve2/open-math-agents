import OMAStatements.S_mo_262524

namespace OMA.S_mo_262524

lemma incl_apply (x : Seq 1) (n : ℕ) : (inclusion x) n = x n := rfl

lemma incl_inj : Function.Injective inclusion := by
  intro a b h
  ext n
  rw [← incl_apply, ← incl_apply, h]

lemma alg_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (z : ℂ)
    (T : E →L[ℂ] E) (v : E) :
    (algebraMap ℂ (E →L[ℂ] E) z - T) v = z • v - T v := by
  simp [Algebra.algebraMap_eq_smul_one]

lemma key (T₁ : Seq 1 →L[ℂ] Seq 1) (T₂ : Seq 2 →L[ℂ] Seq 2)
    (h1 : ∀ x, T₂ (inclusion x) = inclusion (T₁ x))
    (h2 : ∀ y, ∃ x, inclusion x = T₂ y) (z : ℂ) (hz : z ≠ 0) :
    Function.Bijective (fun v => z • v - T₂ v) ↔
      Function.Bijective (fun v => z • v - T₁ v) := by
  have comm : ∀ x, z • inclusion x - T₂ (inclusion x) = inclusion (z • x - T₁ x) := by
    intro x; rw [h1, map_sub, map_smul]
  -- every y with z y - T₂ y ∈ range ι lies in range ι
  have inRange : ∀ y v, z • y - T₂ y = inclusion v → ∃ x, inclusion x = y ∧
      z • x - T₁ x = v := by
    intro y v hy
    obtain ⟨s, hs⟩ := h2 y
    refine ⟨z⁻¹ • (v + s), ?_, ?_⟩
    · have : z • y = inclusion v + T₂ y := by rw [← hy]; abel
      rw [map_smul, map_add, hs, ← this, smul_smul, inv_mul_cancel₀ hz, one_smul]
    · apply incl_inj
      rw [← comm]
      have e : inclusion (z⁻¹ • (v + s)) = y := by
        have : z • y = inclusion v + T₂ y := by rw [← hy]; abel
        rw [map_smul, map_add, hs, ← this, smul_smul, inv_mul_cancel₀ hz, one_smul]
      rw [e, hy]
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨?_, ?_⟩
    · intro a b hab
      apply incl_inj
      apply hi
      simp only at hab ⊢
      rw [comm, comm, hab]
    · intro v
      obtain ⟨y, hy⟩ := hs (inclusion v)
      obtain ⟨x, -, hx⟩ := inRange y v hy
      exact ⟨x, hx⟩
  · rintro ⟨hi, hs⟩
    refine ⟨?_, ?_⟩
    · intro a b hab
      simp only at hab
      have hab' : z • (a - b) - T₂ (a - b) = 0 := by
        rw [smul_sub, map_sub, ← sub_eq_zero.mpr hab]; abel
      obtain ⟨x, hx, hx0⟩ := inRange (a - b) 0 (by rw [hab', map_zero])
      have : x = 0 := hi (by simp only; rw [hx0, smul_zero, map_zero, sub_zero])
      rw [← sub_eq_zero, ← hx, this, map_zero]
    · intro w
      obtain ⟨s, hs'⟩ := h2 w
      obtain ⟨u, hu⟩ := hs s
      refine ⟨z⁻¹ • (w + inclusion u), ?_⟩
      simp only at hu ⊢
      rw [map_smul, map_add, h1, ← hs', smul_smul, mul_inv_cancel₀ hz, one_smul]
      have : inclusion (T₁ u) = z • inclusion u - inclusion s := by
        rw [← map_smul, ← map_sub, ← hu]; congr 1; abel
      rw [this, smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hz, one_smul]
      abel_nf

end OMA.S_mo_262524

theorem OMA.solution : type_of% @OMA.S_mo_262524.main := by
  intro T₁ T₂ h1 h2 z hz
  rw [spectrum.mem_iff, spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.isUnit_iff_bijective, not_iff_not]
  have e1 : ⇑(algebraMap ℂ _ z - T₁) = fun v => z • v - T₁ v :=
    funext (OMA.S_mo_262524.alg_apply z T₁)
  have e2 : ⇑(algebraMap ℂ _ z - T₂) = fun v => z • v - T₂ v :=
    funext (OMA.S_mo_262524.alg_apply z T₂)
  rw [e1, e2]
  exact OMA.S_mo_262524.key T₁ T₂ h1 h2 z hz
