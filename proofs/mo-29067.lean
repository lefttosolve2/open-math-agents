import OMAStatements.S_mo_29067

namespace OMA.P_mo_29067

theorem solution : type_of% @OMA.S_mo_29067.main := by
  intro X _ _ _ _ f hf hsurj hinj
  obtain ⟨x₀, hx₀⟩ := hsurj 0
  obtain ⟨x₁, hx₁⟩ := hsurj 1
  have hne : x₀ ≠ x₁ := by
    intro h
    rw [h] at hx₀
    omega
  have hex : ∃ a b : X, a < b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x₀, x₁, h⟩
    · exact ⟨x₁, x₀, h⟩
  obtain ⟨a, b, hab⟩ := hex
  obtain ⟨y, hay, hyb⟩ := exists_between hab
  have hopen : IsOpen ({y} : Set X) := by
    have hpre : f ⁻¹' ({f y} : Set ℕ) = {y} := by
      ext z
      simp [hinj.eq_iff]
    rw [← hpre]
    exact (isOpen_discrete _).preimage hf
  have hmem : ({y} : Set X) ∈ nhds y := hopen.mem_nhds rfl
  obtain ⟨u, v, huv, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨a, hay⟩ ⟨b, hyb⟩).mp hmem
  obtain ⟨z, huz, hzy⟩ := exists_between huv.1
  have hz_mem : z ∈ ({y} : Set X) := hsub ⟨huz, hzy.trans huv.2⟩
  exact hzy.ne hz_mem

end OMA.P_mo_29067

theorem OMA.solution : type_of% @OMA.S_mo_29067.main :=
  OMA.P_mo_29067.solution
