import OMAStatements.S_arxiv_2409_17009

namespace OMA_arxiv_2409_17009

open OMA.S_arxiv_2409_17009

private lemma mulVar_le_zPower {m : Exponent} {δ : ℕ} (hδ : 1 ≤ δ) :
    mulVar m 2 ≤ zPower m δ := by
  intro i
  fin_cases i <;> simp [mulVar, zPower, Pi.single_apply] <;> omega

private lemma zPower_add_one (m : Exponent) (γ : ℕ) :
    mulVar (zPower m γ) 2 = zPower m (γ + 1) := by
  ext i
  fin_cases i <;> simp [mulVar, zPower, Pi.single_apply] <;> omega

private lemma zPower_zero (m : Exponent) : zPower m 0 = m := by
  ext i
  simp [zPower, Pi.single_apply]

end OMA_arxiv_2409_17009

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_17009.main := by
  classical
  intro I hfin hup hss
  have hray : ∀ m ∉ I, ∃ γ : ℕ,
      OMA.S_arxiv_2409_17009.zPower m γ ∉ I ∧
      (∀ δ, OMA.S_arxiv_2409_17009.zPower m δ ∉ I → δ ≤ γ) := by
    intro m hm
    let S : Set ℕ := {δ : ℕ | OMA.S_arxiv_2409_17009.zPower m δ ∉ I}
    have hS_inj : Set.InjOn (fun δ => OMA.S_arxiv_2409_17009.zPower m δ) S := by
      intro a _ b _ hab
      have h2 := congrFun hab 2
      simp only [OMA.S_arxiv_2409_17009.zPower, Pi.add_apply, Pi.single_apply,
        ↓reduceIte] at h2
      omega
    have hS_maps : Set.MapsTo (fun δ => OMA.S_arxiv_2409_17009.zPower m δ) S Iᶜ :=
      fun _ hδ => hδ
    have hS_fin : S.Finite := (hfin.subset hS_maps.image_subset).of_finite_image hS_inj
    have h0 : 0 ∈ S := by
      show OMA.S_arxiv_2409_17009.zPower m 0 ∉ I
      rwa [OMA_arxiv_2409_17009.zPower_zero]
    let fs := hS_fin.toFinset
    have hne : fs.Nonempty := ⟨0, hS_fin.mem_toFinset.mpr h0⟩
    refine ⟨fs.max' hne, ?_, ?_⟩
    · exact hS_fin.mem_toFinset.mp (fs.max'_mem hne)
    · intro δ hδ
      exact fs.le_max' δ (hS_fin.mem_toFinset.mpr hδ)
  refine ⟨hray, ?_⟩
  intro m
  constructor
  · rintro ⟨hm, hsucc⟩
    refine ⟨m, 0, hm, OMA_arxiv_2409_17009.zPower_zero m, hm, fun δ hδ => ?_⟩
    by_contra hlt
    have h1 : 1 ≤ δ := by omega
    have hmem : OMA.S_arxiv_2409_17009.zPower m δ ∈ I :=
      hup (OMA_arxiv_2409_17009.mulVar_le_zPower h1) (hsucc 2)
    exact hδ hmem
  · rintro ⟨m', γ, _, rfl, hm, hmax⟩
    refine ⟨hm, fun i => ?_⟩
    have hz : OMA.S_arxiv_2409_17009.mulVar (OMA.S_arxiv_2409_17009.zPower m' γ) 2 ∈ I := by
      by_contra hnin
      rw [OMA_arxiv_2409_17009.zPower_add_one] at hnin
      have := hmax (γ + 1) hnin
      omega
    rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hilt
    · exact hz
    · exact hss _ i 2 hilt hz
