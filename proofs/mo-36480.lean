import OMAStatements.S_mo_36480

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_36480.main := by
  intro n V
  constructor
  · rintro ⟨m, d, a, ha⟩
    refine ⟨d, fun f hf => ?_⟩
    let W : Submodule OMA.S_mo_36480.K (OMA.S_mo_36480.J n d) :=
      Submodule.span OMA.S_mo_36480.K
        (OMA.S_mo_36480.jet d '' (↑V : Set (Fin n → OMA.S_mo_36480.K)))
    let W' : Submodule OMA.S_mo_36480.K (OMA.S_mo_36480.J n d) :=
      Submodule.span OMA.S_mo_36480.K
        (OMA.S_mo_36480.jet d '' insert f (↑V : Set (Fin n → OMA.S_mo_36480.K)))
    have hnot_mem : OMA.S_mo_36480.jet d f ∉ W := by
      have hex : ∃ i : Fin m, ∑ p, a i p * OMA.S_mo_36480.jet d f p ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hf ((ha f).mpr hall)
      rcases hex with ⟨i, hi⟩
      let L : OMA.S_mo_36480.J n d →ₗ[OMA.S_mo_36480.K] OMA.S_mo_36480.K :=
        { toFun := fun v => ∑ p, a i p * v p
          map_add' := fun u v => by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring }
      have hW_le : W ≤ LinearMap.ker L := by
        rw [Submodule.span_le]
        rintro _ ⟨g, hg, rfl⟩
        exact (ha g).mp hg i
      intro hmem
      exact hi (hW_le hmem)
    have hle : W ≤ W' := Submodule.span_mono (Set.image_mono (Set.subset_insert f _))
    have hlt : W < W' := lt_of_le_of_ne hle fun heq =>
      hnot_mem (heq ▸ Submodule.subset_span ⟨f, Set.mem_insert f _, rfl⟩)
    exact Submodule.finrank_lt_finrank_of_lt hlt
  · rintro ⟨d, hd⟩
    let W : Submodule OMA.S_mo_36480.K (OMA.S_mo_36480.J n d) :=
      Submodule.span OMA.S_mo_36480.K
        (OMA.S_mo_36480.jet d '' (↑V : Set (Fin n → OMA.S_mo_36480.K)))
    have hmem_iff : ∀ f : Fin n → OMA.S_mo_36480.K, f ∈ V ↔ OMA.S_mo_36480.jet d f ∈ W := by
      intro f
      constructor
      · intro hf
        exact Submodule.subset_span ⟨f, hf, rfl⟩
      · intro hjet
        by_contra hf
        have hlt := hd f hf
        have heq :
            Submodule.span OMA.S_mo_36480.K
              (OMA.S_mo_36480.jet d '' insert f (↑V : Set (Fin n → OMA.S_mo_36480.K))) = W := by
          rw [Set.image_insert_eq]
          exact le_antisymm
            (Submodule.span_le.mpr (Set.insert_subset hjet Submodule.subset_span))
            (Submodule.span_mono (Set.subset_insert _ _))
        change Module.finrank OMA.S_mo_36480.K W <
          Module.finrank OMA.S_mo_36480.K
            (Submodule.span OMA.S_mo_36480.K
              (OMA.S_mo_36480.jet d '' insert f (↑V : Set (Fin n → OMA.S_mo_36480.K)))) at hlt
        rw [heq] at hlt
        exact lt_irrefl _ hlt
    rcases Submodule.exists_isCompl W with ⟨W', hcompl⟩
    let π : OMA.S_mo_36480.J n d →ₗ[OMA.S_mo_36480.K] W' := W'.projectionOnto W hcompl.symm
    let m : ℕ := Module.finrank OMA.S_mo_36480.K W'
    let b : Module.Basis (Fin m) OMA.S_mo_36480.K W' := Module.finBasis OMA.S_mo_36480.K W'
    let a : Fin m → Fin n × Fin d → OMA.S_mo_36480.K :=
      fun i p => b.repr (π (Pi.single p 1)) i
    refine ⟨m, d, a, fun f => ?_⟩
    rw [hmem_iff f]
    have hker : OMA.S_mo_36480.jet d f ∈ W ↔ π (OMA.S_mo_36480.jet d f) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_projectionOnto hcompl.symm]
    have hrepr :
        ∀ (v : OMA.S_mo_36480.J n d) (i : Fin m), ∑ p, a i p * v p = b.repr (π v) i := by
      intro v i
      have hv : v = ∑ p : Fin n × Fin d, v p • Pi.single p (1 : OMA.S_mo_36480.K) := by
        ext q
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      rw [map_sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hker]
    constructor
    · intro h0 i
      rw [hrepr, h0, map_zero]
      rfl
    · intro hall
      apply b.repr.injective
      rw [map_zero]
      ext i
      rw [← hrepr, hall i]
      rfl
