import OMAReductions.R_Erdos773_erdos_773_R1

-- Credit: @Oceanswave
/-! Monotonicity and Sidon-of-squares characterization (`Erdos773.erdos_773.R1.H1`). -/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos773_erdos_773_R1.H1 := by
  intro M N hMN
  constructor
  · unfold Finset.maxSidonSubsetCard
    refine Finset.sup_mono ?_
    intro B hB
    obtain ⟨hBpow, hBsid⟩ := Finset.mem_filter.mp hB
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hBsid⟩
    exact (Finset.mem_powerset.mp hBpow).trans
      (Finset.image_subset_image (Finset.Icc_subset_Icc_right hMN))
  · intro A hAM hsq
    let B : Finset ℕ := A.image (fun n : ℕ => n ^ 2)
    have hinj : Set.InjOn (fun n : ℕ => n ^ 2) (A : Set ℕ) := by
      intro x _ y _ hxy
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) hxy
    have hBcard : B.card = A.card := Finset.card_image_of_injOn hinj
    have hBsub : B ⊆ (Finset.Icc 1 M).image (fun n : ℕ => n ^ 2) := Finset.image_subset_image hAM
    have hBsid : IsSidon (B : Set ℕ) := by
      intro x1 hx1 x2 hx2 y1 hy1 y2 hy2 hsum
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx1)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx2)
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy1)
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy2)
      rcases hsq a ha c hc b hb d hd hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hBmem : B ∈ (((Finset.Icc 1 M).image (fun n : ℕ => n ^ 2)).powerset.filter
        fun S : Finset ℕ => IsSidon (S : Set ℕ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBsub, hBsid⟩
    rw [← hBcard]
    exact Finset.le_sup (f := Finset.card) hBmem
