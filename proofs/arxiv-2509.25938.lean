import OMAStatements.S_arxiv_2509_25938

open OMA.S_arxiv_2509_25938

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25938.main := by
  intro n R _ _ Q₂ _ u C X P hP hPC hprod
  classical
  by_contra h
  push_neg at h
  obtain ⟨a₁, ha₁_supp, ha₁_nC⟩ := h
  let S : Finset (Exponent n) := X.support.filter (fun a => a ∉ C)
  have hS_ne : S.Nonempty := ⟨a₁, Finset.mem_filter.mpr ⟨ha₁_supp, ha₁_nC⟩⟩
  have hP_ne : P.support.Nonempty := Finsupp.support_nonempty_iff.mpr hP
  obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := S.exists_max_image id hS_ne
  obtain ⟨b₀, hb₀_mem, hb₀_max⟩ := P.support.exists_max_image id hP_ne
  have ha₀_supp : a₀ ∈ X.support := (Finset.mem_filter.mp ha₀_mem).1
  have ha₀_nC : a₀ ∉ C := (Finset.mem_filter.mp ha₀_mem).2
  have hb₀_C : b₀ ∈ C := hPC b₀ hb₀_mem
  have hk₀_nC : a₀ + b₀ ∉ C := by
    intro hk
    apply ha₀_nC
    simpa using C.sub_mem hk hb₀_C
  have hk₀_zero : productCoeff Q₂ u X P (a₀ + b₀) = 0 := by
    by_contra hne
    exact hk₀_nC (hprod (a₀ + b₀) hne)
  have hsum_single :
      productCoeff Q₂ u X P (a₀ + b₀) =
        X a₀ * P b₀ *
          (↑(u ^ (∑ i, ∑ j, ofLex a₀ i * Q₂ i j * ofLex (a₀ + b₀ - a₀) j)) : R) := by
    unfold productCoeff
    have h1 :
        ∑ a ∈ X.support, X a * P (a₀ + b₀ - a) *
          (↑(u ^ (∑ i, ∑ j, ofLex a i * Q₂ i j * ofLex (a₀ + b₀ - a) j)) : R) =
          X a₀ * P (a₀ + b₀ - a₀) *
            (↑(u ^ (∑ i, ∑ j, ofLex a₀ i * Q₂ i j * ofLex (a₀ + b₀ - a₀) j)) : R) := by
      refine Finset.sum_eq_single a₀ ?_ ?_
      · intro a ha hne
        have hPa : P (a₀ + b₀ - a) = 0 := by
          by_contra hPne
          have hb_supp : a₀ + b₀ - a ∈ P.support := Finsupp.mem_support_iff.mpr hPne
          have hb_C : a₀ + b₀ - a ∈ C := hPC _ hb_supp
          have ha_nC : a ∉ C := by
            intro haC
            apply ha₀_nC
            have hc1 : a + (a₀ + b₀ - a) ∈ C := C.add_mem haC hb_C
            rw [add_sub_cancel] at hc1
            simpa using C.sub_mem hc1 hb₀_C
          have ha_le : a ≤ a₀ := ha₀_max a (Finset.mem_filter.mpr ⟨ha, ha_nC⟩)
          have hb_le : a₀ + b₀ - a ≤ b₀ := hb₀_max (a₀ + b₀ - a) hb_supp
          have heq : a = a₀ := by
            have hlt : a < a₀ := lt_of_le_of_ne ha_le hne
            have hsum_lt : a + (a₀ + b₀ - a) < a₀ + b₀ := add_lt_add_of_lt_of_le hlt hb_le
            rw [add_sub_cancel] at hsum_lt
            exact absurd hsum_lt (lt_irrefl _)
          exact hne heq
        simp [hPa]
      · intro ha_not
        exact absurd ha₀_supp ha_not
    simpa [add_sub_cancel_left] using h1
  rw [hk₀_zero] at hsum_single
  have hXa₀ : X a₀ ≠ 0 := Finsupp.mem_support_iff.mp ha₀_supp
  have hPb₀ : P b₀ ≠ 0 := Finsupp.mem_support_iff.mp hb₀_mem
  have hu : (↑(u ^ (∑ i, ∑ j, ofLex a₀ i * Q₂ i j * ofLex (a₀ + b₀ - a₀) j)) : R) ≠ 0 :=
    Units.ne_zero _
  have hprod_ne :
      X a₀ * P b₀ *
        (↑(u ^ (∑ i, ∑ j, ofLex a₀ i * Q₂ i j * ofLex (a₀ + b₀ - a₀) j)) : R) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hXa₀ hPb₀) hu
  exact hprod_ne hsum_single.symm
