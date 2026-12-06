import OMAStatements.S_arxiv_2610_28446
import Mathlib

open OMA.S_arxiv_2610_28446

theorem OMA.gen_mem {ι : Type} (reverse : ι → ι) (i : ι) :
    Finsupp.single i (1:ℚ) + Finsupp.single (reverse i) 1 ∈ orientationRelations reverse :=
  Submodule.subset_span ⟨i, rfl⟩

theorem OMA.fixed_mem {ι : Type} (reverse : ι → ι) (i : ι) (h : reverse i = i) :
    Finsupp.single i (1:ℚ) ∈ orientationRelations reverse := by
  have := OMA.gen_mem reverse i
  rw [h] at this
  have h2 : Finsupp.single i (1:ℚ) = (1/2 : ℚ) • (Finsupp.single i 1 + Finsupp.single i 1) := by
    rw [← Finsupp.single_add, Finsupp.smul_single]; norm_num
  rw [h2]; exact Submodule.smul_mem _ _ this

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_28446.main := by
  intro ι reverse T hinv hT1 hT2
  classical
  let f : ι → (T →₀ ℚ) := fun i => if h : i ∈ T then Finsupp.single ⟨i, h⟩ 1
    else if h' : reverse i ∈ T then -Finsupp.single ⟨reverse i, h'⟩ 1 else 0
  let phi : (ι →₀ ℚ) →ₗ[ℚ] (T →₀ ℚ) := Finsupp.linearCombination ℚ f
  have hphi : ∀ i, phi (Finsupp.single i 1) = f i := by
    intro i; simp [phi, Finsupp.linearCombination_single]
  have hker : orientationRelations reverse ≤ LinearMap.ker phi := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, hphi]
    by_cases hi : i ∈ T
    · have hne : reverse i ≠ i := fun e => hT1 i e hi
      have hri : reverse i ∉ T := (hT2 i hne).mp hi
      have hrri : reverse (reverse i) ∈ T := by rw [hinv i]; exact hi
      simp only [f, dif_pos hi, dif_neg hri, dif_pos hrri]
      have : (⟨reverse (reverse i), hrri⟩ : T) = ⟨i, hi⟩ := Subtype.ext (hinv i)
      rw [this]; simp
    · by_cases hri : reverse i ∈ T
      · simp only [f, dif_neg hi, dif_pos hri]; simp
      · have hrri : reverse (reverse i) ∉ T := by rw [hinv i]; exact hi
        simp only [f, dif_neg hi, dif_neg hri, dif_neg hrri]; simp
  let psi : ((ι →₀ ℚ) ⧸ orientationRelations reverse) →ₗ[ℚ] (T →₀ ℚ) :=
    (orientationRelations reverse).liftQ phi hker
  let chi : (T →₀ ℚ) →ₗ[ℚ] ((ι →₀ ℚ) ⧸ orientationRelations reverse) :=
    Finsupp.linearCombination ℚ (fun t : T => (orientationRelations reverse).mkQ (Finsupp.single t.val 1))
  have hpsi : ∀ i, psi ((orientationRelations reverse).mkQ (Finsupp.single i 1)) = f i := by
    intro i
    show (orientationRelations reverse).liftQ phi hker ((orientationRelations reverse).mkQ (Finsupp.single i 1)) = f i
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply]; exact hphi i
  have hchi : ∀ t : T, chi (Finsupp.single t 1) = (orientationRelations reverse).mkQ (Finsupp.single t.val 1) := by
    intro t; simp [chi, Finsupp.linearCombination_single]
  have h1 : psi ∘ₗ chi = LinearMap.id := by
    apply Finsupp.lhom_ext'
    intro t
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
    rw [hchi, hpsi]; simp [f, t.2]
  have h2 : chi ∘ₗ psi = LinearMap.id := by
    apply Submodule.linearMap_qext
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
    rw [hpsi]
    by_cases hi : i ∈ T
    · simp only [f, dif_pos hi]; rw [hchi]
    · by_cases hri : reverse i ∈ T
      · simp only [f, dif_neg hi, dif_pos hri, map_neg]
        rw [hchi, neg_eq_iff_add_eq_zero, ← map_add, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, add_comm]
        exact OMA.gen_mem reverse i
      · have hfix : reverse i = i := by
          by_contra hne
          exact hri (not_not.mp (mt (hT2 i hne).mpr hi))
        simp only [f, dif_neg hi, dif_neg hri, map_zero]
        rw [eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact OMA.fixed_mem reverse i hfix
  refine ⟨LinearEquiv.ofLinear psi chi h1 h2, fun i => ?_, fun i hi => ?_⟩
  · show psi _ = _
    rw [hpsi]; simp [f, i.2]
  · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact OMA.fixed_mem reverse i hi
