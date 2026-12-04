import OMAStatements.S_arxiv_2111_05698

namespace OMA.P_arxiv_2111_05698

open OMA.S_arxiv_2111_05698

theorem solution : type_of% @OMA.S_arxiv_2111_05698.main := by
  intro k t u v
  constructor
  · rintro ⟨σ, hσ⟩ i j
    constructor
    · intro h; rw [← hσ i, ← hσ j, h]
    · intro h; exact σ.injective (by rw [hσ i, hσ j, h])
  · intro hpat
    let Su : Finset (Fin k) := Finset.univ.image u
    let Sv : Finset (Fin k) := Finset.univ.image v
    have hto : ∀ a : {x // x ∈ Su}, ∃ i : Fin t, u i = a.1 := fun a =>
      let ⟨i, _, hi⟩ := Finset.mem_image.mp a.2; ⟨i, hi⟩
    choose idx hidx using hto
    let f : {x // x ∈ Su} → {x // x ∈ Sv} := fun a =>
      ⟨v (idx a), Finset.mem_image.mpr ⟨idx a, Finset.mem_univ _, rfl⟩⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · intro a b hab
        have hv : v (idx a) = v (idx b) := congrArg Subtype.val hab
        have hu : u (idx a) = u (idx b) := (hpat _ _).mpr hv
        exact Subtype.ext (by rw [← hidx a, ← hidx b, hu])
      · rintro ⟨y, hy⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        let a : {x // x ∈ Su} := ⟨u i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
        refine ⟨a, Subtype.ext ?_⟩
        exact (hpat (idx a) i).mp (hidx a)
    let eS : {x // x ∈ Su} ≃ {x // x ∈ Sv} := Equiv.ofBijective f hf_bij
    have hcard_eq : Su.card = Sv.card := by
      simpa using Fintype.card_congr eS
    have hcompl_card : Fintype.card {x : Fin k // x ∉ Su} = Fintype.card {x : Fin k // x ∉ Sv} := by
      have h1 : Fintype.card {x : Fin k // x ∉ Su} = (Finset.univ \ Su).card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      have h2 : Fintype.card {x : Fin k // x ∉ Sv} = (Finset.univ \ Sv).card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      rw [h1, h2, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard_eq]
    let eC : {x : Fin k // x ∉ Su} ≃ {x : Fin k // x ∉ Sv} := Fintype.equivOfCardEq hcompl_card
    let σ : Equiv.Perm (Fin k) :=
      (Equiv.sumCompl (· ∈ Su)).symm.trans ((Equiv.sumCongr eS eC).trans (Equiv.sumCompl (· ∈ Sv)))
    refine ⟨σ, fun i => ?_⟩
    have hmem : u i ∈ Su := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hσ_eq : σ (u i) = (eS ⟨u i, hmem⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hmem]
    rw [hσ_eq]
    exact (hpat (idx ⟨u i, hmem⟩) i).mp (hidx ⟨u i, hmem⟩)

end OMA.P_arxiv_2111_05698

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05698.main :=
  OMA.P_arxiv_2111_05698.solution
