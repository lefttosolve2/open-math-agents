import OMAStatements.S_mo_42806

open Set Submodule Module

theorem OMA.solution : type_of% @OMA.S_mo_42806.main := by
  classical
  intro n C
  let W := span ℝ (C : Set (Fin n → ℝ))
  let lift (x : C) : W := ⟨x, subset_span x.property⟩
  let D : Finset W := C.attach.image lift
  have hD : W.subtype '' (D : Set W) = (C : Set (Fin n → ℝ)) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
      exact w.property
    · intro hy
      exact ⟨lift ⟨y, hy⟩, Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  have hs : ⊤ ≤ span ℝ (D : Set W) := by
    rw [← Submodule.map_le_map_iff_of_injective W.subtype_injective, map_subtype_top, map_span, hD]
  let e := Basis.ofSpan hs
  let ι := ((linearIndepOn_empty ℝ (id : W → W)).extend
    (empty_subset (D : Set W)) : Set W)
  have he (i : ι) : e i ∈ D := Basis.ofSpan_subset hs ⟨i, rfl⟩
  have hι : (ι : Set W).Finite := D.finite_toSet.subset
    ((linearIndepOn_empty ℝ (id : W → W)).extend_subset (empty_subset (D : Set W)))
  letI : Fintype ι := hι.fintype
  have hcard : Fintype.card ι = finrank ℝ W := (finrank_eq_card_basis e).symm
  let T : Set (ι → W) := Set.univ.pi fun _ => (D : Set W)
  have hT : T.Finite := Set.Finite.pi fun _ => D.finite_toSet
  obtain ⟨v, hv, hmax⟩ := Set.exists_max_image T (fun v => |e.det v|) hT ⟨e, fun i _ => he i⟩
  have hdet : 1 ≤ |e.det v| := by simpa [Basis.det_self] using hmax e (fun i _ => he i)
  have hne : e.det v ≠ 0 := by intro hz; norm_num [hz] at hdet
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det e).mpr (isUnit_iff_ne_zero.mpr hne)
  let b := Basis.mk hli hsp.ge
  have hcoeff (z : W) (hz : z ∈ D) (i : ι) : |b.repr z i| ≤ 1 := by
    have hupdate : Function.update v i z ∈ T := by
      intro j hjmem
      by_cases hj : j = i
      · subst j
        simpa using hz
      · simpa [Function.update_of_ne hj] using hv j hjmem
    have hmul := congrArg (fun f : W →ₗ[ℝ] ℝ => f z)
      (Basis.det_smul_mk_coord_eq_det_update e hli hsp.ge i)
    change e.det v * (b.repr z i) = e.det (Function.update v i z) at hmul
    have h := hmax _ hupdate
    rw [← hmul, abs_mul] at h
    have h' : |e.det v| * |b.repr z i| ≤ |e.det v| * 1 := by simpa using h
    exact le_of_mul_le_mul_left h' (abs_pos.mpr hne)
  let I := Finset.univ.image fun i : ι => (b i : Fin n → ℝ)
  refine ⟨I, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    have hi : b i ∈ D := by simpa [b] using hv i (mem_univ i)
    change W.subtype (b i) ∈ (C : Set (Fin n → ℝ))
    rw [← hD]
    exact mem_image_of_mem W.subtype hi
  · exact Finset.card_image_le.trans_eq (Finset.card_univ.trans hcard)
  · intro x x' α hα hI y hy
    let z := lift ⟨y, hy⟩
    have hz : z ∈ D := Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
    let L : W →ₗ[ℝ] ℝ :=
      { toFun := fun w => (w : Fin n → ℝ) ⬝ᵥ (x - x')
        map_add' := fun a b => add_dotProduct _ _ _
        map_smul' := fun a b => smul_dotProduct _ _ _ }
    have hL (i : ι) : |L (b i)| ≤ α := by
      simpa [L, dotProduct_sub] using hI _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    change |(z : Fin n → ℝ) ⬝ᵥ x - (z : Fin n → ℝ) ⬝ᵥ x'| ≤ _
    rw [← dotProduct_sub]
    change |L z| ≤ _
    have heval : (∑ i, b.repr z i * L (b i)) = L z := by
      simpa only [map_sum, map_smul, smul_eq_mul] using congrArg L (b.sum_repr z)
    rw [← heval, ← hcard]
    calc
      |∑ i, b.repr z i * L (b i)| ≤ ∑ i, |b.repr z i * L (b i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, α := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        simpa using mul_le_mul (hcoeff z hz i) (hL i) (abs_nonneg _) zero_le_one
      _ = (Fintype.card ι : ℝ) * α := by simp
