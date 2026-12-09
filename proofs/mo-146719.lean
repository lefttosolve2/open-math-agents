import OMAStatements.S_mo_146719

open OMA.S_mo_146719
open AlgebraicGeometry CategoryTheory

lemma mo146719_sections {A : CommRingCat.{0}} (M : ModuleCat.{0} A) (f : A)
    (hM : ∀ m : M, ∃ n : ℕ, (f ^ n) • m = 0)
    (V : (Spec A).Opens) (hV : V ≤ PrimeSpectrum.basicOpen f)
    (s : Γ(tilde M, V)) : s = 0 := by
  let s' : ↥(StructureSheaf.sectionsSubmodule M V) := s
  have key : s' = 0 := by
    apply Subtype.ext
    funext x
    show s'.1 x = 0
    have hx : f ∉ x.1.asIdeal := hV x.2
    have : x.1.asIdeal.IsPrime := x.1.isPrime
    induction (s'.1 x) using LocalizedModule.induction_on with
    | h m t =>
      obtain ⟨n, hn⟩ := hM m
      rw [← LocalizedModule.zero_mk (1 : x.1.asIdeal.primeCompl) (M := M), LocalizedModule.mk_eq]
      refine ⟨⟨f ^ n, Submonoid.pow_mem _ hx n⟩, ?_⟩
      simp [Submonoid.smul_def, hn]
  exact key

lemma mo146719_zero {A : CommRingCat.{0}} (M : ModuleCat.{0} A) (f : A)
    (hM : ∀ m : M, ∃ n : ℕ, (f ^ n) • m = 0) :
    (Scheme.Modules.restrictFunctor
      (Scheme.Opens.ι (PrimeSpectrum.basicOpen f : (Spec A).Opens))).map (tilde.map (𝟙 M)) = 0 := by
  rw [tilde.map_id, CategoryTheory.Functor.map_id]
  apply Scheme.Modules.hom_ext
  intro U
  rw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app]
  ext x
  exact mo146719_sections M f hM _ (Scheme.Opens.ι_image_le _ U) x

theorem OMA.solution : type_of% @OMA.S_mo_146719.main := by
  have hM : ∀ m : (DirectSum ℕ (fun n : ℕ => ZMod (2 ^ (n + 1)))), ∃ n : ℕ, ((2 : ℤ) ^ n) • m = 0 := by
    intro m
    induction m using DirectSum.induction_on with
    | zero => exact ⟨0, by simp⟩
    | of i x =>
      refine ⟨i + 1, ?_⟩
      rw [← DirectSum.of_smul]
      have : ((2 : ℤ) ^ (i + 1)) • x = 0 := by
        rw [zsmul_eq_mul]
        have h2 : (((2 : ℤ) ^ (i + 1) : ℤ) : ZMod (2 ^ (i + 1))) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact_mod_cast dvd_refl _
        rw [h2, zero_mul]
      rw [this]; simp
    | add a b ha hb =>
      obtain ⟨n1, h1⟩ := ha
      obtain ⟨n2, h2⟩ := hb
      refine ⟨n1 + n2, ?_⟩
      have e1 : (2 : ℤ) ^ (n1 + n2) • a = 0 := by
        rw [pow_add, mul_comm, mul_smul, h1, smul_zero]
      have e2 : (2 : ℤ) ^ (n1 + n2) • b = 0 := by
        rw [pow_add, mul_smul, h2, smul_zero]
      rw [smul_add, e1, e2, add_zero]
  refine ⟨CommRingCat.of ℤ, ModuleCat.of (CommRingCat.of ℤ) (DirectSum ℕ (fun n : ℕ => ZMod (2 ^ (n + 1)))),
    ModuleCat.of (CommRingCat.of ℤ) (DirectSum ℕ (fun n : ℕ => ZMod (2 ^ (n + 1)))), (2 : ℤ), 𝟙 _,
    mo146719_zero _ _ hM, ?_⟩
  intro k h
  have h' := congrArg ModuleCat.Hom.hom h
  rw [ModuleCat.hom_smul, ModuleCat.hom_id, ModuleCat.hom_zero] at h'
  have h2 := LinearMap.congr_fun h' (DirectSum.of (fun n : ℕ => ZMod (2 ^ (n + 1))) k 1)
  rw [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply] at h2
  rw [← DirectSum.of_smul] at h2
  have h3 := congrArg (fun z => z k) h2
  simp only [DirectSum.of_eq_same, DirectSum.zero_apply] at h3
  rw [zsmul_eq_mul, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
  have h4 := Int.le_of_dvd (by positivity) h3
  have h5 : (2 : ℤ) ^ k < 2 ^ (k + 1) := by
    rw [pow_succ]
    have := pow_pos (two_pos : (0 : ℤ) < 2) k
    linarith
  push_cast at h4
  linarith
