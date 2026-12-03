import OMAStatements.S_mo_42806

open Finset Module

theorem OMA.solution : type_of% @OMA.S_mo_42806.main := by
  classical
  intro n C
  let P := Submodule.span ℝ (C : Set (Fin n → ℝ))
  let f (x : ↥C) : P := ⟨x,Submodule.subset_span x.property⟩
  let S := Set.range f
  have himage : P.subtype '' S = (C : Set (Fin n → ℝ)) := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact y.property
    · intro hx
      exact ⟨f ⟨x,hx⟩,Set.mem_range_self _,rfl⟩
  have hspan : ⊤ ≤ Submodule.span ℝ S := by
    rw [← Submodule.map_le_map_iff_of_injective P.injective_subtype,Submodule.map_top,
      Submodule.range_subtype,Submodule.map_span,himage]
  let ι : Type := (linearIndepOn_empty ℝ id).extend (Set.empty_subset S)
  let b : Basis ι ℝ P := Basis.ofSpan hspan
  letI : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  have hcard : Fintype.card ι = Module.finrank ℝ P := (Module.finrank_eq_card_basis b).symm
  have hb (i : ι) : ∃ x : ↥C, f x = b i := (Basis.ofSpan_subset hspan) (Set.mem_range_self i)
  choose t₀ ht₀ using hb
  let D (t : ι → ↥C) : ℝ := b.det (f ∘ t)
  have ht₀' : D t₀ = 1 := by
    change b.det (f ∘ t₀) = _
    rw [show f ∘ t₀ = b from funext ht₀,b.det_self]
  obtain ⟨t,_,hmax⟩ := exists_max_image (univ : Finset (ι → ↥C)) (fun t => |D t|)
    ⟨t₀,mem_univ _⟩
  have hdet : D t ≠ 0 := by
    intro h
    have ht := hmax t₀ (mem_univ _)
    norm_num [ht₀',h] at ht
  obtain ⟨hli,hsp⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  let B : Basis ι ℝ P := Basis.mk hli hsp.ge
  have hB (i : ι) : (B i : Fin n → ℝ) = (t i : Fin n → ℝ) := by
    change ((Basis.mk hli hsp.ge i : P) : Fin n → ℝ) = _
    rw [Basis.coe_mk]
    rfl
  have hcoeff (y : ↥C) (i : ι) : |B.repr (f y) i| ≤ 1 := by
    have hc := congrArg (fun L : P →ₗ[ℝ] ℝ => L (f y)) (b.det_smul_mk_coord_eq_det_update hli hsp.ge i)
    change D t * B.repr (f y) i = b.det (Function.update (f ∘ t) i (f y)) at hc
    have hup : f ∘ Function.update t i y = Function.update (f ∘ t) i (f y) := by
      funext j
      by_cases h : j=i
      · subst j
        simp
      · simp [h]
    have h := hmax (Function.update t i y) (mem_univ _)
    change |b.det (f ∘ Function.update t i y)| ≤ |D t| at h
    rw [hup,← hc,abs_mul] at h
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using h) (abs_pos.mpr hdet)
  let I := univ.image fun i : ι => (t i : Fin n → ℝ)
  have hI (i : ι) : (t i : Fin n → ℝ) ∈ I := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hsub : I ⊆ C := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact (t i).property
  have hle : I.card ≤ Module.finrank ℝ P := (card_image_le.trans_eq card_univ).trans_eq hcard
  refine ⟨I,hsub,hle,?_⟩
  intro x x' α hα hIα y hy
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v ⬝ᵥ (x-x')
      map_add' := fun u v => add_dotProduct u v (x-x')
      map_smul' := fun c v => smul_dotProduct c v (x-x') }
  let g := L.comp P.subtype
  let Y : ↥C := ⟨y,hy⟩
  have hdecomp : L y = ∑ i, B.repr (f Y) i * L (t i : Fin n → ℝ) := by
    change g (f Y) = _
    nth_rw 1 [← B.sum_repr (f Y)]
    simp only [map_sum,map_smul,smul_eq_mul]
    apply sum_congr rfl
    intro i _
    change _ * L (B i : Fin n → ℝ) = _
    rw [hB]
  have hL (i : ι) : |L (t i : Fin n → ℝ)| ≤ α := by
    change |(t i : Fin n → ℝ) ⬝ᵥ (x-x')| ≤ α
    rw [dotProduct_sub]
    exact hIα _ (hI _)
  change |y ⬝ᵥ x - y ⬝ᵥ x'| ≤ (Module.finrank ℝ P : ℝ)*α
  rw [← dotProduct_sub]
  change |L y| ≤ _
  rw [hdecomp]
  calc
    _ ≤ ∑ i, |B.repr (f Y) i * L (t i : Fin n → ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, α := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,← one_mul α]
      exact mul_le_mul (hcoeff Y i) (hL i) (abs_nonneg _) zero_le_one
    _ = _ := by simp [hcard,nsmul_eq_mul]
