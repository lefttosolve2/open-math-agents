import OMAStatements.S_mo_262524

set_option maxHeartbeats 1500000 in
open OMA.S_mo_262524 in
theorem OMA.solution : type_of% @OMA.S_mo_262524.main := by
  intro T₁ T₂ hmap hrange z hz
  let F : Seq 1 →L[ℂ] Seq 1 := z • 1 - T₁
  let G : Seq 2 →L[ℂ] Seq 2 := z • 1 - T₂
  have hF (x : Seq 1) : F x = z • x - T₁ x := rfl
  have hG (y : Seq 2) : G y = z • y - T₂ y := rfl
  have hi : Function.Injective inclusion := fun x y h =>
    Subtype.ext (congrArg (fun y : Seq 2 => y.val) h)
  have hcomm (x : Seq 1) : G (inclusion x) = inclusion (F x) := by
    simp [hG, hF, hmap]
  have hcancel (y : Seq 2) : z⁻¹ • (z • y) = y := by
    rw [smul_smul, inv_mul_cancel₀ hz, one_smul]
  have hlift {y : Seq 2} {x : Seq 1} (he : G y = inclusion x) :
      ∃ w, inclusion w = y := by
    obtain ⟨v, hv⟩ := hrange y
    have hs : z • y = inclusion x + inclusion v := by
      rw [hG, ← hv, sub_eq_iff_eq_add] at he
      exact he
    refine ⟨z⁻¹ • (x + v), ?_⟩
    rw [map_smul, map_add, ← hs, hcancel]
  have hinj : Function.Injective F ↔ Function.Injective G := by
    constructor
    · intro h
      apply (injective_iff_map_eq_zero G).mpr
      intro y hy
      obtain ⟨w, rfl⟩ := hlift (y := y) (x := 0) (by simpa using hy)
      rw [hcomm, ← map_zero inclusion] at hy
      have hw : F w = F 0 := by simpa using hi hy
      rw [h hw, map_zero]
    · intro h x y he
      apply hi (h ?_)
      rw [hcomm, hcomm, he]
  have hsurj : Function.Surjective F ↔ Function.Surjective G := by
    constructor
    · intro h y
      obtain ⟨v, hv⟩ := hrange y
      obtain ⟨w, hw⟩ := h v
      have hs : G (inclusion w + y) = z • y := by
        rw [map_add, hcomm, hw, hv, hG]
        abel
      exact ⟨z⁻¹ • (inclusion w + y), by rw [map_smul, hs, hcancel]⟩
    · intro h x
      obtain ⟨y, hy⟩ := h (inclusion x)
      obtain ⟨w, rfl⟩ := hlift hy
      exact ⟨w, hi ((hcomm w).symm.trans hy)⟩
  have hunit : IsUnit F ↔ IsUnit G := by
    rw [ContinuousLinearMap.isUnit_iff_bijective, ContinuousLinearMap.isUnit_iff_bijective]
    exact and_congr hinj hsurj
  simpa only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, F, G] using hunit.not.symm
