import OMAStatements.S_mo_249816

open OMA.S_mo_249816
open scoped TensorProduct Pointwise

namespace OMA.P_mo_249816

variable {V : Type*} [LieRing V] [LieAlgebra F V]

instance : IsScalarTower O F V := IsScalarTower.restrictScalars O F V

abbrev restricted (T : LieSubalgebra F V) : LieSubalgebra O V where
  carrier := (T : Set V)
  zero_mem' := T.zero_mem
  add_mem' := T.add_mem
  smul_mem' := fun a _ hx => T.smul_mem (algebraMap O F a) hx
  lie_mem' := T.lie_mem

theorem restricted_solvable (T : LieSubalgebra F V) [LieAlgebra.IsSolvable T] :
    LieAlgebra.IsSolvable (restricted T) := by
  let f : restricted T →ₗ⁅ℤ⁆ T :=
    { toFun := fun x => ⟨x.val, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := rfl }
  exact (show Function.Injective f from fun x y h =>
    Subtype.ext (congrArg Subtype.val h)).lieAlgebra_isSolvable

noncomputable def scalarMap (S : LieSubalgebra O V) : F ⊗[O] S →ₗ[F] V :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a =>
        { toFun := fun s => a • (s : V)
          map_add' := fun x y => smul_add a (x : V) (y : V)
          map_smul' := fun b x => smul_comm a b (x : V) }
      map_add' := fun a b => LinearMap.ext fun s => add_smul a b (s : V)
      map_smul' := fun a b => LinearMap.ext fun s => mul_smul a b (s : V) }

theorem scalarMap_tmul (S : LieSubalgebra O V) (a : F) (s : S) :
    scalarMap S (a ⊗ₜ[O] s) = a • (s : V) := by
  unfold scalarMap
  rw [TensorProduct.AlgebraTensorModule.lift_tmul] <;> rfl

noncomputable def spanHom (S : LieSubalgebra O V) : F ⊗[O] S →ₗ⁅F⁆ V :=
  { scalarMap S with
    map_lie' := by
      intro x y
      change scalarMap S ⁅x, y⁆ = ⁅scalarMap S x, scalarMap S y⁆
      induction x using TensorProduct.induction_on with
      | zero =>
        have e : ⁅(0 : F ⊗[O] S), y⁆ = 0 := by
          apply add_left_cancel (a := ⁅(0 : F ⊗[O] S), y⁆)
          simpa only [zero_add, add_zero] using (LieRing.add_lie (0 : F ⊗[O] S) 0 y).symm
        simp [e]
      | add x z hx hz =>
        calc
          scalarMap S ⁅x + z, y⁆ = scalarMap S (⁅x, y⁆ + ⁅z, y⁆) :=
            congrArg (scalarMap S) (LieRing.add_lie x z y)
          _ = _ := by simp only [map_add, hx, hz, LieRing.add_lie]
      | tmul a s =>
        induction y using TensorProduct.induction_on with
        | zero =>
          let x : F ⊗[O] S := a ⊗ₜ[O] s
          have e : ⁅x, (0 : F ⊗[O] S)⁆ = 0 := by
            apply add_left_cancel (a := ⁅x, (0 : F ⊗[O] S)⁆)
            simpa only [zero_add, add_zero] using (LieRing.lie_add x 0 0).symm
          change scalarMap S ⁅x, (0 : F ⊗[O] S)⁆ = ⁅scalarMap S x, scalarMap S 0⁆
          simp [e]
        | add y z hy hz =>
          calc
            scalarMap S ⁅a ⊗ₜ[O] s, y + z⁆ =
                scalarMap S (⁅a ⊗ₜ[O] s, y⁆ + ⁅a ⊗ₜ[O] s, z⁆) :=
              congrArg (scalarMap S) (LieRing.lie_add (a ⊗ₜ[O] s) y z)
            _ = _ := by simp only [map_add, hy, hz, LieRing.lie_add]
        | tmul b t =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul, scalarMap_tmul, scalarMap_tmul,
            scalarMap_tmul, smul_lie, lie_smul, smul_smul]
          rfl }

theorem range_eq_span (S : LieSubalgebra O V) :
    (spanHom S).range.toSubmodule = Submodule.span F (S : Set V) := by
  apply le_antisymm
  · rintro x ⟨z, rfl⟩
    change scalarMap S z ∈ Submodule.span F (S : Set V)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a s =>
      rw [scalarMap_tmul]
      exact Submodule.smul_mem _ a (Submodule.subset_span s.property)
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · apply Submodule.span_le.mpr
    intro x hx
    refine ⟨1 ⊗ₜ[O] (⟨x, hx⟩ : S), ?_⟩
    change scalarMap S (1 ⊗ₜ[O] (⟨x, hx⟩ : S)) = x
    rw [scalarMap_tmul, one_smul]

theorem field_eq_range (S : LieSubalgebra O V) : fieldSpan S = (spanHom S).range := by
  apply le_antisymm
  · apply LieSubalgebra.lieSpan_le.mpr
    intro x hx
    refine ⟨1 ⊗ₜ[O] (⟨x, hx⟩ : S), ?_⟩
    change scalarMap S (1 ⊗ₜ[O] (⟨x, hx⟩ : S)) = x
    rw [scalarMap_tmul, one_smul]
  · change (spanHom S).range.toSubmodule ≤ (fieldSpan S).toSubmodule
    rw [range_eq_span]
    exact LieSubalgebra.submodule_span_le_lieSpan

theorem field_solvable (S : LieSubalgebra O V) :
    LieAlgebra.IsSolvable (fieldSpan S) ↔ LieAlgebra.IsSolvable S := by
  constructor
  · intro h
    let T := restricted (fieldSpan S)
    letI : LieAlgebra.IsSolvable T := restricted_solvable (fieldSpan S)
    have hST : S ≤ T := by
      intro x hx
      change x ∈ fieldSpan S
      exact LieSubalgebra.subset_lieSpan hx
    exact (LieSubalgebra.inclusion_injective hST).lieAlgebra_isSolvable
  · intro h
    rw [field_eq_range]
    infer_instance

theorem field_maximal (S : LieSubalgebra O V) :
    Maximal (fun T : LieSubalgebra O V => LieAlgebra.IsSolvable T) S ↔
      LieAlgebra.IsSolvable S ∧
        ∀ T : LieSubalgebra F V, LieAlgebra.IsSolvable T →
          (S : Set V) ⊆ T → (T : Set V) ⊆ S := by
  constructor
  · intro h
    refine ⟨h.1, fun T hT hST => ?_⟩
    have hle : S ≤ restricted T := by
      intro x hx
      change x ∈ T
      exact hST hx
    have hback := h.2 (y := restricted T) (restricted_solvable T) hle
    intro x hx
    exact hback (show x ∈ restricted T from hx)
  · rintro ⟨hs, h⟩
    refine ⟨hs, ?_⟩
    intro T hT hST
    exact (LieSubalgebra.subset_lieSpan (R := F) (L := V)).trans
      (h (fieldSpan T) ((field_solvable T).2 hT) (fun _ hx => LieSubalgebra.subset_lieSpan (hST hx)))

theorem uniformizer_ne : algebraMap O F PowerSeries.X ≠ 0 :=
  fun h => PowerSeries.X_ne_zero (HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm))

theorem finite_maximal (S : LieSubalgebra O V) [Module.Finite O S]
    (h : Maximal (fun T : LieSubalgebra O V => LieAlgebra.IsSolvable T) S) :
    Subsingleton V := by
  have hS := (field_maximal S).mp h
  have hs : (fieldSpan S : Set V) ⊆ S :=
    hS.2 _ ((field_solvable S).mpr hS.1) LieSubalgebra.subset_lieSpan
  have hdiv (x : S) : ∃ y : S, (PowerSeries.X : O) • y = x := by
    let a := algebraMap O F PowerSeries.X
    have hy : a⁻¹ • (x : V) ∈ S :=
      hs ((fieldSpan S).smul_mem a⁻¹ (LieSubalgebra.subset_lieSpan x.property))
    refine ⟨⟨_, hy⟩, Subtype.ext ?_⟩
    change a • (a⁻¹ • (x : V)) = x
    rw [smul_smul, mul_inv_cancel₀ uniformizer_ne, one_smul]
  have htop : (⊤ : Submodule O S) = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {PowerSeries.X})
      _ Module.Finite.fg_top
    · rw [Submodule.ideal_span_singleton_smul]
      intro x _
      obtain ⟨y, rfl⟩ := hdiv x
      exact Submodule.smul_mem_pointwise_smul y _ _ Submodule.mem_top
    · rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, PowerSeries.maximalIdeal_eq_span_X]
  have hz (x : S) : (x : V) = 0 := by
    have hx : x ∈ (⊥ : Submodule O S) := htop ▸ Submodule.mem_top
    exact congrArg Subtype.val ((Submodule.mem_bot O).mp hx)
  have all_zero (z : V) : z = 0 := by
    let T := LieSubalgebra.lieSpan F V {z}
    haveI : IsLieAbelian T := LieSubalgebra.isLieAbelian_lieSpan_iff.mpr (by simp)
    have hin : (S : Set V) ⊆ T := by
      intro w hw
      have e : w = 0 := hz ⟨w, hw⟩
      rw [e]
      exact T.zero_mem
    exact hz ⟨z, hS.2 T inferInstance hin (LieSubalgebra.subset_lieSpan (Set.mem_singleton z))⟩

  exact ⟨fun x y => (all_zero x).trans (all_zero y).symm⟩

end OMA.P_mo_249816

open OMA.P_mo_249816

theorem OMA.solution : type_of% @OMA.S_mo_249816.main := by
  intro g _ _
  constructor
  · intro S
    refine ⟨?_, field_solvable S, field_maximal S, ?_⟩
    · rw [field_eq_range, range_eq_span]
    · intro hf
      haveI := hf
      have same [Subsingleton (Loop g)] (T : LieSubalgebra O (Loop g)) : S = T := by
        ext x
        rw [Subsingleton.elim x 0]
        exact iff_of_true S.zero_mem T.zero_mem
      refine ⟨⟨finite_maximal S, ?_⟩, fun hm T => ?_⟩
      · intro h
        haveI := h
        haveI : IsLieAbelian S := ⟨fun x y => Subsingleton.elim _ _⟩
        exact ⟨inferInstance, fun {T} _ _ => (same T).ge⟩
      · haveI := finite_maximal S hm
        exact same T
  · intro I hI
    have htop : fieldSpan I = ⊤ := by
      suffices ∀ z : Loop g, z ∈ fieldSpan I from eq_top_iff.mpr fun z _ => this z
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact (fieldSpan I).zero_mem
      | add x y hx hy => exact (fieldSpan I).add_mem hx hy
      | tmul a x =>
        have h := (fieldSpan I).smul_mem (a * (algebraMap O F PowerSeries.X)⁻¹)
          (LieSubalgebra.subset_lieSpan (hI x))
        rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_assoc,
          inv_mul_cancel₀ uniformizer_ne, mul_one] at h
    constructor
    · intro h
      haveI : LieAlgebra.IsSolvable (⊤ : LieSubalgebra F (Loop g)) :=
        htop ▸ (field_solvable I).2 h
      exact (show Function.Surjective (⊤ : LieSubalgebra F (Loop g)).incl
        from fun x => ⟨⟨x, trivial⟩, rfl⟩).lieAlgebra_isSolvable
    · intro h
      exact (show Function.Injective I.incl from fun _ _ e => Subtype.ext e).lieAlgebra_isSolvable
