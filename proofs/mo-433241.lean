import OMAStatements.S_mo_433241

open Set

private theorem affineSupport {n : ℕ} {S : Set (Fin n → ℝ)} (x : Fin n → ℝ)
    (hx : x ∈ S) (h : ¬ (interior (convexHull ℝ S)).Nonempty) :
    ∃ f : (Fin n → ℝ) →L[ℝ] ℝ, f ≠ 0 ∧ ∀ y ∈ S, f y = f x := by
  let A := affineSpan ℝ S
  have hxA : x ∈ A := subset_affineSpan ℝ S hx
  have hA : A ≠ ⊤ := fun he => h (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr he)
  have hdir : A.direction < ⊤ :=
    lt_top_iff_ne_top.mpr (fun he => hA ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x, hxA⟩).mp he))
  obtain ⟨g, hg, hker⟩ := A.direction.exists_le_ker_of_lt_top hdir
  let f := LinearMap.toContinuousLinearMap g
  refine ⟨f, ?_, ?_⟩
  · intro hf
    apply hg
    exact congrArg ContinuousLinearMap.toLinearMap hf
  · intro y hy
    have hsub : y - x ∈ A.direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hy) hxA
    have hz : g (y - x) = 0 := LinearMap.mem_ker.mp (hker hsub)
    change g y = g x
    rwa [map_sub, sub_eq_zero] at hz

private theorem halfspaceInterior {n : ℕ} (f : (Fin n → ℝ) →L[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) :
    interior (f ⁻¹' Iic c) = f ⁻¹' Iio c := by
  have hsurj : Function.Surjective f := by
    apply LinearMap.surjective (f := f.toLinearMap)
    intro he
    exact hf (ContinuousLinearMap.coe_injective he)
  rw [f.interior_preimage hsurj, interior_Iic]

theorem OMA.solution : type_of% @OMA.S_mo_433241.main := by
  intro n γ
  let S := range γ
  let H := convexHull ℝ S
  let P := ∃ K : Set (Fin n → ℝ), Convex ℝ K ∧ (interior K).Nonempty ∧ S ⊆ frontier K
  let Q := S ⊆ frontier H
  let R := ∀ x ∈ S, ∃ f : (Fin n → ℝ) →L[ℝ] ℝ, f ≠ 0 ∧ ∀ y ∈ S, f y ≤ f x
  change (P ↔ Q) ∧ (P ↔ R)
  have hSH : S ⊆ H := subset_convexHull ℝ S
  have hH : Convex ℝ H := convex_convexHull ℝ S
  have hp_r : P → R := by
    rintro ⟨K, hK, hKi, hSK⟩ x hx
    obtain ⟨f, hf, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point
      hK.closure (by
        rw [hK.interior_closure_eq_interior_of_nonempty_interior hKi]
        exact (hSK hx).2) (hKi.mono (interior_mono subset_closure))
    exact ⟨f, hf, fun y hy => hle y (hSK hy).1⟩
  have hr_q : R → Q := by
    intro hr x hx
    obtain ⟨f, hf, hle⟩ := hr x hx
    have hsub : H ⊆ f ⁻¹' Iic (f x) :=
      convexHull_min (fun y hy => hle y hy) ((convex_Iic _).linear_preimage f.toLinearMap)
    refine ⟨subset_closure (hSH hx), fun hi => ?_⟩
    have hxi := interior_mono hsub hi
    rw [halfspaceInterior f hf] at hxi
    exact (lt_irrefl (f x)) hxi
  have hq_p : Q → P := by
    intro hq
    by_cases hi : (interior H).Nonempty
    · exact ⟨H, hH, hi, hq⟩
    let x := γ 1
    have hx : x ∈ S := mem_range_self _
    obtain ⟨f, hf, heq⟩ := affineSupport x hx hi
    have hsurj : Function.Surjective f := by
      apply LinearMap.surjective (f := f.toLinearMap)
      intro he
      exact hf (ContinuousLinearMap.coe_injective he)
    refine ⟨f ⁻¹' Iic (f x), (convex_Iic _).linear_preimage f.toLinearMap, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := hsurj (f x - 1)
      refine ⟨z, ?_⟩
      rw [halfspaceInterior f hf]
      exact hz.trans_lt (sub_lt_self _ zero_lt_one)
    · intro y hy
      refine ⟨subset_closure (heq y hy).le, fun hyi => ?_⟩
      rw [halfspaceInterior f hf] at hyi
      exact (heq y hy).not_lt hyi
  exact ⟨⟨hr_q ∘ hp_r, hq_p⟩, ⟨hp_r, hq_p ∘ hr_q⟩⟩
