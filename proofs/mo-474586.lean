import OMAStatements.S_mo_474586

/-!
The counterexample exchanges two copies of the space of sequences vanishing at
infinity. One copy sits inside the bounded sequences. The obstruction is
Whitley's almost-disjoint-family proof that this inclusion has no bounded
projection (https://doi.org/10.2307/2315346).
-/

open Filter Set
open scoped BoundedContinuousFunction Topology ZeroAtInfty

noncomputable section

private local instance : TopologicalSpace (List Bool) := ⊥
private local instance : DiscreteTopology (List Bool) := ⟨rfl⟩

private abbrev E := List Bool →ᵇ ℝ

-- Use the additive and scalar structures from the normed-space instances
-- throughout the submodule and quotient constructions.
private local instance (priority := 1500) : AddCommMonoid E :=
  (inferInstance : AddCommGroup E).toAddCommMonoid

private local instance (priority := 1500) : Module ℝ E :=
  (inferInstance : NormedSpace ℝ E).toModule

private noncomputable def vanishingEmbedding : C₀(List Bool, ℝ) →ₗ[ℝ] E where
  toFun f := f.toBCF
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def vanishing : Submodule ℝ E := vanishingEmbedding.range

private theorem vanishing_closed : IsClosed (vanishing : Set E) :=
  ZeroAtInftyContinuousMap.isClosed_range_toBCF

private theorem mem_vanishing (f : E) :
    f ∈ vanishing ↔ Tendsto f cofinite (𝓝 0) := by
  change (∃ g : C₀(List Bool, ℝ), g.toBCF = f) ↔ _
  rw [← cocompact_eq_cofinite]
  constructor
  · rintro ⟨g, rfl⟩
    exact zero_at_infty g
  · intro h
    exact ⟨⟨f.toContinuousMap, h⟩, rfl⟩

private noncomputable def characteristic (A : Set (List Bool)) : E := by
  classical
  refine ⟨⟨fun i => if i ∈ A then 1 else 0, continuous_of_discreteTopology⟩, 1, ?_⟩
  intro i j
  change dist (if i ∈ A then (1 : ℝ) else 0) (if j ∈ A then 1 else 0) ≤ 1
  split_ifs <;> norm_num [Real.dist_eq]

private theorem characteristic_apply (A : Set (List Bool)) (i : List Bool) [Decidable (i ∈ A)] :
    characteristic A i = if i ∈ A then 1 else 0 := by
  classical
  by_cases h : i ∈ A <;> simp [characteristic, h]

private theorem norm_characteristic (A : Set (List Bool)) : ‖characteristic A‖ ≤ 1 := by
  classical
  apply (BoundedContinuousFunction.norm_le (show (0 : ℝ) ≤ 1 by norm_num)).2
  intro i
  rw [characteristic_apply]
  split_ifs <;> norm_num

private theorem characteristic_mem {A : Set (List Bool)} (hA : A.Finite) :
    characteristic A ∈ vanishing := by
  classical
  apply (mem_vanishing _).2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hA.eventually_cofinite_notMem] with i hi
  simp [characteristic_apply, hi]

private def bitPrefix (b : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn (fun i : Fin n => b i)

private def branch (b : ℕ → Bool) : Set (List Bool) := range (bitPrefix b)

private theorem prefix_injective (b : ℕ → Bool) : Function.Injective (bitPrefix b) := by
  intro i j h
  simpa [bitPrefix] using congrArg List.length h

private theorem branch_inter_finite {a b : ℕ → Bool} (hab : a ≠ b) :
    (branch a ∩ branch b).Finite := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := Function.ne_iff.mp hab
  apply (finite_range (fun n : Fin (i + 1) => bitPrefix a n)).subset
  rintro _ ⟨⟨n, rfl⟩, m, hm⟩
  have hmn : m = n := by simpa [bitPrefix] using congrArg List.length hm
  subst m
  have hn : n ≤ i := by
    by_contra! h
    have hlen : i < (bitPrefix b n).length := by simpa [bitPrefix] using h
    have hlen' : i < (bitPrefix a n).length := by simpa [bitPrefix] using h
    have hi' := congrArg (fun l : List Bool => l[i]?) hm
    rw [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hlen'] at hi'
    exact hi (by simpa [bitPrefix] using hi'.symm)
  exact ⟨⟨n, by omega⟩, rfl⟩

private theorem branch_infinite (b : ℕ → Bool) : (branch b).Infinite :=
  infinite_range_of_injective (prefix_injective b)

private theorem characteristic_union (A B : Set (List Bool)) :
    characteristic (A ∪ B) = characteristic A + characteristic B - characteristic (A ∩ B) := by
  classical
  ext i
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;>
    norm_num [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.sub_apply,
      characteristic_apply, hA, hB]

/-- No bounded projection onto the subspace of sequences vanishing at infinity exists. -/
private theorem no_projection (P : E →L[ℝ] E) (hP : ∀ x, P x ∈ vanishing)
    (hfix : ∀ x ∈ vanishing, P x = x) : False := by
  classical
  let Q : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - P
  have hkill (A : Set (List Bool)) (hA : A.Finite) : Q (characteristic A) = 0 := by
    simp [Q, hfix _ (characteristic_mem hA)]
  -- On a finite collection of branches, the union differs from the sum only at overlaps.
  have hunion (s : Finset (ℕ → Bool)) :
      Q (characteristic (⋃ b ∈ s, branch b)) = ∑ b ∈ s, Q (characteristic (branch b)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.notMem_empty, iUnion_false, iUnion_empty, Finset.sum_empty]
        using hkill ∅ finite_empty
    | @insert b s hb ih =>
        have hf : (branch b ∩ ⋃ c ∈ s, branch c).Finite := by
          rw [inter_iUnion₂]
          exact s.finite_toSet.biUnion fun c hc => branch_inter_finite (ne_of_mem_of_not_mem hc hb).symm
        rw [Finset.set_biUnion_insert, characteristic_union, map_sub, map_add, ih,
          hkill _ hf, sub_zero, Finset.sum_insert hb]
  let large (i : List Bool) : Set (ℕ → Bool) := {b | (1 / 2 : ℝ) < Q (characteristic (branch b)) i}
  have hlarge (i : List Bool) : (large i).Finite := by
    by_contra! h
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖Q‖)
    obtain ⟨s, hs, hcard⟩ := h.exists_subset_card_eq N
    have hsum : ∑ b ∈ s, (1 / 2 : ℝ) ≤ ∑ b ∈ s, Q (characteristic (branch b)) i :=
      Finset.sum_le_sum (fun b hb => (hs hb).le)
    have heval := DFunLike.congr_fun (hunion s) i
    have hbound : Q (characteristic (⋃ b ∈ s, branch b)) i ≤ ‖Q‖ :=
      calc
        _ ≤ ‖Q (characteristic (⋃ b ∈ s, branch b))‖ := BoundedContinuousFunction.apply_le_norm _ _
        _ ≤ ‖Q‖ * ‖characteristic (⋃ b ∈ s, branch b)‖ := Q.le_opNorm _
        _ ≤ ‖Q‖ := by simpa using mul_le_mul_of_nonneg_left (norm_characteristic _) (norm_nonneg Q)
    simp only [BoundedContinuousFunction.sum_apply] at heval
    rw [← heval, Finset.sum_const, nsmul_eq_mul, hcard] at hsum
    linarith
  have hcover : (⋃ i, large i) = univ := by
    apply eq_univ_of_forall
    intro b
    have ht := (mem_vanishing _).1 (hP (characteristic (branch b)))
    have hsmall := Metric.tendsto_nhds.mp ht (1 / 2) (by norm_num)
    obtain ⟨i, hi, hsmalli⟩ := (branch_infinite b).frequently_cofinite.and_eventually hsmall |>.exists
    apply mem_iUnion.mpr ⟨i, ?_⟩
    change (1 / 2 : ℝ) < Q (characteristic (branch b)) i
    simp only [Q, sub_apply, ContinuousLinearMap.id_apply,
      BoundedContinuousFunction.sub_apply, characteristic_apply, if_pos hi]
    rw [Real.dist_eq, sub_zero, abs_lt] at hsmalli
    linarith [hsmalli.2]
  have hcount : (⋃ i, large i).Countable := countable_iUnion (fun i => (hlarge i).countable)
  rw [hcover] at hcount
  let _ : Countable (ℕ → Bool) := countable_univ_iff.mp hcount
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun n => !(f n n))
  have h := congrFun hn n
  cases hfn : f n n <;> simp [hfn] at h

private theorem E_not_finiteDimensional : ¬ FiniteDimensional ℝ E := by
  classical
  intro h
  have hli : LinearIndependent ℝ (fun i : List Bool => characteristic {i}) := by
    apply linearIndependent_iff'.mpr
    intro s c hsum i hi
    have he := DFunLike.congr_fun hsum i
    simp only [BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply,
      smul_eq_mul, Pi.zero_apply, BoundedContinuousFunction.coe_zero, characteristic_apply,
      mem_singleton_iff, mul_ite, mul_one, mul_zero, eq_comm (a := i)] at he
    rw [Finset.sum_ite_eq' s i c, if_pos hi] at he
    exact he
  let _ : Infinite (List Bool) := Infinite.of_injective _ (prefix_injective (fun _ => false))
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

section Extension

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (Z : Submodule ℝ F)

private abbrev ExtensionSpace := (F × Z) × F

private def sourceSpace : Submodule ℝ (ExtensionSpace Z) := (Z.prod ⊤).prod ⊥

private theorem source_closed (hZ : IsClosed (Z : Set F)) :
    IsClosed (sourceSpace Z : Set (ExtensionSpace Z)) :=
  (hZ.prod isClosed_univ).prod isClosed_singleton

private def swapCopies : sourceSpace Z →L[ℝ] sourceSpace Z where
  toFun y :=
    let z : Z := ⟨y.1.1.1, y.2.1.1⟩
    ⟨((y.1.1.2.1, z), 0), ⟨⟨y.1.1.2.2, Submodule.mem_top⟩, Submodule.zero_mem _⟩⟩
  map_add' u v := by
    apply Subtype.ext
    change ((u.1.1.2.1 + v.1.1.2.1,
      (⟨u.1.1.1, u.2.1.1⟩ : Z) + ⟨v.1.1.1, v.2.1.1⟩), 0) =
      ((u.1.1.2.1 + v.1.1.2.1,
        (⟨u.1.1.1, u.2.1.1⟩ : Z) + ⟨v.1.1.1, v.2.1.1⟩), (0 : F) + 0)
    rw [add_zero]
  map_smul' c y := by
    apply Subtype.ext
    change ((c • y.1.1.2.1, c • (⟨y.1.1.1, y.2.1.1⟩ : Z)), 0) =
      ((c • y.1.1.2.1, c • (⟨y.1.1.1, y.2.1.1⟩ : Z)), c • (0 : F))
    rw [smul_zero]
  cont := by
    apply Continuous.subtype_mk
    refine ((?_: Continuous fun y : sourceSpace Z => ((y.1.1.2 : Z) : F)).prodMk ?_).prodMk
      continuous_const
    · exact continuous_subtype_val.comp (continuous_subtype_val.fst.snd)
    · exact continuous_subtype_val.fst.fst.subtype_mk _

private theorem swapCopies_involutive : Function.Involutive (swapCopies Z) := by
  intro y
  apply Subtype.ext
  change ((y.1.1.1, y.1.1.2), 0) = y.1
  exact Prod.ext rfl ((Submodule.mem_bot ℝ).1 y.2.2).symm

/-- Moving the second copy of `Z` into the last coordinate as well gives distinct
closed subspaces, related by an ambient shear. -/
private def shear : ExtensionSpace Z ≃L[ℝ] ExtensionSpace Z :=
  (ContinuousLinearEquiv.refl ℝ (F × Z)).skewProd (ContinuousLinearEquiv.refl ℝ F)
    (Z.subtypeL.comp (ContinuousLinearMap.snd ℝ F Z))

private theorem closed_image (e : ExtensionSpace Z ≃L[ℝ] ExtensionSpace Z)
    (M : Submodule ℝ (ExtensionSpace Z)) :
    IsClosed (M.map e.toLinearMap : Set (ExtensionSpace Z)) ↔
      IsClosed (M : Set (ExtensionSpace Z)) := by
  rw [Submodule.map_coe]
  exact e.toHomeomorph.isClosed_image

/-- Ambient automorphisms carry the entire lattice of closed superspaces and its
complemented elements to the corresponding objects for the image subspace. -/
private def superspaceIso (e : ExtensionSpace Z ≃L[ℝ] ExtensionSpace Z)
    (M : Submodule ℝ (ExtensionSpace Z)) :
    OMA.S_mo_474586.ClosedSuperspaces (X := ExtensionSpace Z) M ≃o
      OMA.S_mo_474586.ClosedSuperspaces (X := ExtensionSpace Z) (M.map e.toLinearMap) := by
  let i := Submodule.orderIsoMapComap e.toLinearEquiv
  have h (S : Submodule ℝ (ExtensionSpace Z)) :
      IsClosed (S : Set (ExtensionSpace Z)) ∧ M ≤ S ↔
        IsClosed (i S : Set (ExtensionSpace Z)) ∧ i M ≤ i S :=
    and_congr (closed_image Z e S).symm i.le_iff_le.symm
  exact { toEquiv := i.toEquiv.subtypeEquiv h, map_rel_iff' := i.le_iff_le }

private theorem codim_image (hF : ¬ FiniteDimensional ℝ F)
    (e : ExtensionSpace Z ≃L[ℝ] ExtensionSpace Z) :
    ¬ FiniteDimensional ℝ (ExtensionSpace Z ⧸ (sourceSpace Z).map e.toLinearMap) := by
  intro h
  let p := (LinearMap.snd ℝ (F × Z) F).comp e.symm.toLinearMap
  have hk : (sourceSpace Z).map e.toLinearMap ≤ LinearMap.ker p := by
    rintro _ ⟨y, hy, rfl⟩
    have hw : y.2 = 0 := (Submodule.mem_bot ℝ).1 hy.2
    change (e.symm (e y)).2 = 0
    simpa using hw
  have hsurj : Function.Surjective (((sourceSpace Z).map e.toLinearMap).liftQ p hk) := by
    intro w
    refine ⟨Submodule.Quotient.mk (e ((0, 0), w)), ?_⟩
    simp [p]
  exact hF (Module.Finite.of_surjective _ hsurj)

private theorem projection_from_extension [CompleteSpace F] (hZ : IsClosed (Z : Set F))
    (hF : ¬ FiniteDimensional ℝ F) (h : type_of% @OMA.S_mo_474586.main) :
    ∃ P : F →L[ℝ] F, (∀ x, P x ∈ Z) ∧ ∀ x ∈ Z, P x = x := by
  have _ : CompleteSpace ↥Z := hZ.isComplete.completeSpace_coe
  let S := shear Z
  let Y := sourceSpace Z
  let alpha := (ContinuousLinearEquiv.equivOfInverse (swapCopies Z) (swapCopies Z)
    (swapCopies_involutive Z) (swapCopies_involutive Z)).trans (S.submoduleMap Y)
  let psi := superspaceIso Z S Y
  have hpsi (M : OMA.S_mo_474586.ClosedSuperspaces (X := ExtensionSpace Z) Y)
      (hM : OMA.S_mo_474586.IsComplemented (X := ExtensionSpace Z) M.1) :
      OMA.S_mo_474586.IsComplemented (X := ExtensionSpace Z) (psi M).1 := by
    obtain ⟨N, hN, hMN⟩ := hM
    exact ⟨N.map S.toLinearMap, (closed_image Z S N).mpr hN,
      (Submodule.orderIsoMapComap S.toLinearEquiv).isCompl_iff.mp hMN⟩
  have hcodim : ¬ FiniteDimensional ℝ (ExtensionSpace Z ⧸ Y) := by
    have h' := codim_image Z hF (ContinuousLinearEquiv.refl ℝ (ExtensionSpace Z))
    change ¬ FiniteDimensional ℝ
      (ExtensionSpace Z ⧸ Y.map (LinearMap.id : ExtensionSpace Z →ₗ[ℝ] ExtensionSpace Z)) at h'
    rwa [Submodule.map_id] at h'
  have hY := source_closed Z hZ
  obtain ⟨beta, hbeta⟩ := h (ExtensionSpace Z) Y (Y.map S.toLinearMap) hY
    ((closed_image Z S Y).mpr hY) hcodim (codim_image Z hF S) alpha psi hpsi
  let incl : F →L[ℝ] ExtensionSpace Z := (ContinuousLinearMap.inl ℝ F Z).prod 0
  let proj : ExtensionSpace Z →L[ℝ] Z := (ContinuousLinearMap.snd ℝ F Z).comp
    (ContinuousLinearMap.fst ℝ (F × Z) F)
  let P := Z.subtypeL.comp (proj.comp (beta.toContinuousLinearMap.comp incl))
  refine ⟨P, fun x => (proj (beta (incl x))).2, ?_⟩
  intro x hx
  let y : Y := ⟨((x, 0), 0), ⟨⟨hx, Submodule.mem_top⟩, Submodule.zero_mem _⟩⟩
  exact congrArg (fun w : ExtensionSpace Z => (w.1.2 : F)) (hbeta y)

end Extension

/-- Swapping the two copies of the vanishing sequences could extend only if the
copy in the space of bounded sequences admitted a bounded projection. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474586.main) := by
  intro h
  obtain ⟨P, hP, hfix⟩ := projection_from_extension vanishing vanishing_closed
    E_not_finiteDimensional h
  exact no_projection P hP hfix
