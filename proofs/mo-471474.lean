import OMAStatements.S_mo_471474
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_471474.main := by
  classical
  intro M hM I U x
  refine Filter.Germ.inductionOn x ?_
  intro x
  let A (i : I) := ((x i).val : Type _)
  let lift (f : (i : I) → A i ⊕ Unit) : I → M := fun i =>
    match f i with
    | .inl z => ⟨z.val, hM (x i).val (x i).property z.val z.property⟩
    | .inr _ => x i
  let F (f : (i : I) → A i ⊕ Unit) : (U : Filter I).Germ M := lift f
  haveI : ∀ i, Small (A i) := fun i => ZFSet.small_coe (x i).val
  refine small_of_injective_of_exists F Subtype.val_injective ?_
  rintro ⟨y, hy⟩
  change ∃ f, F f = y
  revert hy
  refine Filter.Germ.inductionOn y ?_
  intro y hy
  have hmem : ∀ᶠ i in (U : Filter I), (y i).val ∈ (x i).val :=
    Filter.Germ.liftRel_coe.mp hy
  let f (i : I) : A i ⊕ Unit :=
    if hi : (y i).val ∈ (x i).val then .inl ⟨(y i).val, hi⟩ else .inr ()
  refine ⟨f, Filter.Germ.coe_eq.mpr ?_⟩
  filter_upwards [hmem] with i hi
  simp only [lift, f, dif_pos hi]
