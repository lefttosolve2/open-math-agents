import OMAStatements.S_arxiv_2301_08681

namespace OMA.P_arxiv_2301_08681
open OMA.S_arxiv_2301_08681 CategoryTheory

theorem solution : ∀ {Λ : Type*} [Ring Λ] (S : ShortComplex (ModuleCat Λ)),
    S.ShortExact → IsBrick S.X₁ → IsBrick S.X₃ →
    (∀ f : S.X₁ ⟶ S.X₃, f = 0) →
    (∀ f : S.X₃ ⟶ S.X₁, f = 0) →
    (¬ ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃) →
    IsBrick S.X₂ := by
  intro Λ _ S hSE hB1 hB3 h13 h31 hnosplit
  have hmono : Mono S.f := hSE.mono_f
  have hepi : Epi S.g := hSE.epi_g
  have hfinj : Function.Injective S.f := (ModuleCat.mono_iff_injective S.f).mp hmono
  have hgsurj : Function.Surjective S.g := (ModuleCat.epi_iff_surjective S.g).mp hepi
  have hexact : LinearMap.range S.f.hom = LinearMap.ker S.g.hom :=
    hSE.exact.moduleCat_range_eq_ker
  have hne0 : ¬ Limits.IsZero S.X₂ := by
    intro hZ
    apply hB1.1
    rw [Limits.IsZero.iff_id_eq_zero]
    have h0 : S.f = 0 := hZ.eq_of_tgt S.f 0
    have h1 : 𝟙 S.X₁ ≫ S.f = 0 ≫ S.f := by simp [h0]
    exact (cancel_mono S.f).mp h1
  refine ⟨hne0, fun φ => ?_⟩
  have hcomp0 : S.f ≫ φ ≫ S.g = 0 := h13 (S.f ≫ φ ≫ S.g)
  have hmem_range : ∀ x : S.X₁, ∃ y : S.X₁, S.f y = φ (S.f x) := by
    intro x
    have hker : φ (S.f x) ∈ LinearMap.ker S.g.hom := by
      change S.g (φ (S.f x)) = 0
      have := congrArg (fun k : S.X₁ ⟶ S.X₃ => k x) hcomp0
      simpa using this
    rw [← hexact] at hker
    exact hker
  choose f1_fun hf1_fun using hmem_range
  let f1_lin : S.X₁ →ₗ[Λ] S.X₁ := {
    toFun := f1_fun
    map_add' := fun x y => hfinj (by simp [hf1_fun])
    map_smul' := fun r x => hfinj (by simp [hf1_fun])
  }
  let f₁ : S.X₁ ⟶ S.X₁ := ModuleCat.ofHom f1_lin
  have hf1_comm : S.f ≫ φ = f₁ ≫ S.f := by
    ext x; exact (hf1_fun x).symm
  have hker_g : ∀ y : S.X₂, S.g y = 0 → S.g (φ y) = 0 := by
    intro y hy
    have hmem : y ∈ LinearMap.range S.f.hom := hexact ▸ hy
    obtain ⟨x, rfl⟩ := hmem
    have := congrArg (fun k : S.X₁ ⟶ S.X₃ => k x) hcomp0
    simpa using this
  let f3_fun : S.X₃ → S.X₃ := fun z => S.g (φ (hgsurj z).choose)
  have hf3_spec : ∀ y : S.X₂, f3_fun (S.g y) = S.g (φ y) := by
    intro y
    let y' := (hgsurj (S.g y)).choose
    have hy' : S.g y' = S.g y := (hgsurj (S.g y)).choose_spec
    have hdiff : S.g (y' - y) = 0 := by rw [map_sub, hy', sub_self]
    have h0 := hker_g (y' - y) hdiff
    rw [map_sub, map_sub] at h0
    exact sub_eq_zero.mp h0
  let f3_lin : S.X₃ →ₗ[Λ] S.X₃ := {
    toFun := f3_fun
    map_add' := fun z₁ z₂ => by
      obtain ⟨y₁, rfl⟩ := hgsurj z₁
      obtain ⟨y₂, rfl⟩ := hgsurj z₂
      rw [← map_add, hf3_spec, hf3_spec, hf3_spec, map_add, map_add]
    map_smul' := fun r z => by
      obtain ⟨y, rfl⟩ := hgsurj z
      rw [← map_smul, hf3_spec, hf3_spec, map_smul, map_smul]; rfl
  }
  let f₃ : S.X₃ ⟶ S.X₃ := ModuleCat.ofHom f3_lin
  have hf3_comm : φ ≫ S.g = S.g ≫ f₃ := by
    ext y; exact (hf3_spec y).symm
  rcases hB1.2 f₁ with hf1_0 | hf1_iso
  · -- f₁ = 0 → S.f ≫ φ = 0 → φ factors through S.g as S.g ≫ h
    have hφf : ∀ x : S.X₁, φ (S.f x) = 0 := by
      intro x
      have := congrArg (fun k : S.X₁ ⟶ S.X₂ => k x) hf1_comm
      simpa [hf1_0] using this
    let h_fun : S.X₃ → S.X₂ := fun z => φ (hgsurj z).choose
    have hh_spec : ∀ y : S.X₂, h_fun (S.g y) = φ y := by
      intro y
      let y' := (hgsurj (S.g y)).choose
      have hy' : S.g y' = S.g y := (hgsurj (S.g y)).choose_spec
      have hdiff : y' - y ∈ LinearMap.range S.f.hom := by
        rw [hexact]; change S.g (y' - y) = 0; rw [map_sub, hy', sub_self]
      obtain ⟨x, hx⟩ := hdiff
      have h0 : φ (y' - y) = 0 := by rw [← hx]; exact hφf x
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    let h_lin : S.X₃ →ₗ[Λ] S.X₂ := {
      toFun := h_fun
      map_add' := fun z₁ z₂ => by
        obtain ⟨y₁, rfl⟩ := hgsurj z₁
        obtain ⟨y₂, rfl⟩ := hgsurj z₂
        rw [← map_add, hh_spec, hh_spec, hh_spec, map_add]
      map_smul' := fun r z => by
        obtain ⟨y, rfl⟩ := hgsurj z
        rw [← map_smul, hh_spec, hh_spec, map_smul]; rfl
    }
    let h : S.X₃ ⟶ S.X₂ := ModuleCat.ofHom h_lin
    have hh_comm : S.g ≫ h = φ := by ext y; exact hh_spec y
    rcases hB3.2 f₃ with hf3_0 | hf3_iso
    · -- f₃ = 0 → h ≫ S.g = 0 → h factors through S.f as k ≫ S.f, k = 0 → φ = 0!
      have hhg : h ≫ S.g = 0 := by
        apply (cancel_epi S.g).mp
        rw [← Category.assoc, hh_comm, hf3_comm, hf3_0, Limits.comp_zero]
      have hk_ex : ∀ z : S.X₃, ∃ x : S.X₁, S.f x = h z := by
        intro z
        have hker : h z ∈ LinearMap.ker S.g.hom := by
          change S.g (h z) = 0
          have := congrArg (fun k : S.X₃ ⟶ S.X₃ => k z) hhg
          simpa using this
        rw [← hexact] at hker
        exact hker
      choose k_fun hk_fun using hk_ex
      let k_lin : S.X₃ →ₗ[Λ] S.X₁ := {
        toFun := k_fun
        map_add' := fun z₁ z₂ => hfinj (by simp [hk_fun])
        map_smul' := fun r z => hfinj (by simp [hk_fun])
      }
      let k : S.X₃ ⟶ S.X₁ := ModuleCat.ofHom k_lin
      have hk0 : k = 0 := h31 k
      left
      rw [← hh_comm]
      ext y
      have h1 := hk_fun (S.g y)
      have h2 : k_fun (S.g y) = 0 := by
        have := congrArg (fun m : S.X₃ ⟶ S.X₁ => m (S.g y)) hk0
        simpa [k, k_lin] using this
      rw [h2, map_zero] at h1
      simpa using h1.symm
    · -- IsIso f₃ → (inv f₃ ≫ h) ≫ S.g = 𝟙 S.X₃, contradicts hnosplit!
      have hhg : h ≫ S.g = f₃ := by
        apply (cancel_epi S.g).mp
        rw [← Category.assoc, hh_comm, hf3_comm]
      exfalso
      apply hnosplit
      refine ⟨inv f₃ ≫ h, ?_⟩
      rw [Category.assoc, hhg, IsIso.inv_hom_id]
  · -- IsIso f₁
    rcases hB3.2 f₃ with hf3_0 | hf3_iso
    · -- f₃ = 0 → φ ≫ S.g = 0 → φ factors through S.f as r ≫ S.f → retraction gives section!
      have hφg : φ ≫ S.g = 0 := by rw [hf3_comm, hf3_0, Limits.comp_zero]
      have hr_ex : ∀ y : S.X₂, ∃ x : S.X₁, S.f x = φ y := by
        intro y
        have hker : φ y ∈ LinearMap.ker S.g.hom := by
          change S.g (φ y) = 0
          have := congrArg (fun k : S.X₂ ⟶ S.X₃ => k y) hφg
          simpa using this
        rw [← hexact] at hker
        exact hker
      choose r_fun hr_fun using hr_ex
      let r_lin : S.X₂ →ₗ[Λ] S.X₁ := {
        toFun := r_fun
        map_add' := fun y₁ y₂ => hfinj (by simp [hr_fun])
        map_smul' := fun c y => hfinj (by simp [hr_fun])
      }
      let r : S.X₂ ⟶ S.X₁ := ModuleCat.ofHom r_lin
      have hrf : r ≫ S.f = φ := by ext y; exact hr_fun y
      have hfr : S.f ≫ r = f₁ := by
        apply (cancel_mono S.f).mp
        rw [Category.assoc, hrf, hf1_comm]
      let ret : S.X₂ ⟶ S.X₁ := r ≫ inv f₁
      have hret : S.f ≫ ret = 𝟙 S.X₁ := by
        dsimp only [ret]; rw [← Category.assoc, hfr, IsIso.hom_inv_id]
      let s_fun : S.X₃ → S.X₂ := fun z =>
        let y := (hgsurj z).choose
        y - S.f (ret y)
      have hs_spec : ∀ y : S.X₂, s_fun (S.g y) = y - S.f (ret y) := by
        intro y
        let y' := (hgsurj (S.g y)).choose
        have hy' : S.g y' = S.g y := (hgsurj (S.g y)).choose_spec
        have hdiff : y' - y ∈ LinearMap.range S.f.hom := by
          rw [hexact]; change S.g (y' - y) = 0; rw [map_sub, hy', sub_self]
        obtain ⟨x, hx⟩ := hdiff
        have hret_x : ret (S.f x) = x := by
          have := congrArg (fun m : S.X₁ ⟶ S.X₁ => m x) hret
          simpa using this
        have hsub : (y' - S.f (ret y')) - (y - S.f (ret y)) = (y' - y) - S.f (ret (y' - y)) := by
          rw [map_sub, map_sub]; abel
        rw [← hx, hret_x, sub_self] at hsub
        exact sub_eq_zero.mp hsub
      let s_lin : S.X₃ →ₗ[Λ] S.X₂ := {
        toFun := s_fun
        map_add' := fun z₁ z₂ => by
          obtain ⟨y₁, rfl⟩ := hgsurj z₁
          obtain ⟨y₂, rfl⟩ := hgsurj z₂
          rw [← map_add, hs_spec, hs_spec, hs_spec, map_add, map_add]; abel
        map_smul' := fun c z => by
          obtain ⟨y, rfl⟩ := hgsurj z
          rw [← map_smul, hs_spec, hs_spec, map_smul, map_smul, smul_sub]; rfl
      }
      let s : S.X₃ ⟶ S.X₂ := ModuleCat.ofHom s_lin
      exfalso
      apply hnosplit
      refine ⟨s, ?_⟩
      ext z
      obtain ⟨y, rfl⟩ := hgsurj z
      change S.g (s_fun (S.g y)) = S.g y
      have hgf0 : S.g (S.f (ret y)) = 0 :=
        congrArg (fun k : S.X₁ ⟶ S.X₃ => k (ret y)) S.zero
      rw [hs_spec, map_sub, hgf0, sub_zero]
    · -- Both f₁ and f₃ are isos → short five lemma: φ is bijective hence IsIso!
      right
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro y hy
        have h3 : f₃ (S.g y) = 0 := by
          have := congrArg (fun k : S.X₂ ⟶ S.X₃ => k y) hf3_comm
          simpa [hy] using this.symm
        have hgy : S.g y = 0 := ((ModuleCat.mono_iff_injective f₃).mp inferInstance) (by rwa [map_zero])
        have hmem : y ∈ LinearMap.range S.f.hom := hexact ▸ hgy
        obtain ⟨x, rfl⟩ := hmem
        have h1 : S.f (f₁ x) = 0 := by
          have := congrArg (fun k : S.X₁ ⟶ S.X₂ => k x) hf1_comm
          simpa [hy] using this.symm
        have hf1x : f₁ x = 0 := hfinj (by rwa [map_zero])
        have hx0 : x = 0 := ((ModuleCat.mono_iff_injective f₁).mp inferInstance) (by rwa [map_zero])
        rw [hx0, map_zero]
      have hφ_surj : Function.Surjective φ := by
        intro y
        have hf3_surj : Function.Surjective f₃ := (ModuleCat.epi_iff_surjective f₃).mp inferInstance
        have hf1_surj : Function.Surjective f₁ := (ModuleCat.epi_iff_surjective f₁).mp inferInstance
        obtain ⟨z, hz⟩ := hf3_surj (S.g y)
        obtain ⟨w, rfl⟩ := hgsurj z
        have hdiff : y - φ w ∈ LinearMap.ker S.g.hom := by
          change S.g (y - φ w) = 0
          have hgφ : S.g (φ w) = f₃ (S.g w) := by
            have := congrArg (fun k : S.X₂ ⟶ S.X₃ => k w) hf3_comm
            simpa using this
          rw [map_sub, hgφ, hz, sub_self]
        rw [← hexact] at hdiff
        obtain ⟨x', hx'⟩ := hdiff
        obtain ⟨x, rfl⟩ := hf1_surj x'
        refine ⟨w + S.f x, ?_⟩
        have hφf : φ (S.f x) = S.f (f₁ x) := by
          have := congrArg (fun k : S.X₁ ⟶ S.X₂ => k x) hf1_comm
          simpa using this
        rw [map_add, hφf, hx']
        abel
      exact (ConcreteCategory.isIso_iff_bijective φ).mpr ⟨hφ_inj, hφ_surj⟩

end OMA.P_arxiv_2301_08681

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08681.main := OMA.P_arxiv_2301_08681.solution
