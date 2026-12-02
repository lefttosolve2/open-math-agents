import OMAStatements.S_mo_235236

namespace LeftToSolve.MO235236

theorem strongOpenBasisTest {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) (J : Set ι) :
    @IsOpen (H →L[ℂ] H)
      (TopologicalSpace.induced (fun T : H →L[ℂ] H => fun x : H => T x) inferInstance)
      {T | ∃ j ∈ J, ‖T (e j)‖ < 1} := by
  let _ : TopologicalSpace (H →L[ℂ] H) :=
    TopologicalSpace.induced (fun T : H →L[ℂ] H => fun x : H => T x) inferInstance
  have heval : Continuous (fun T : H →L[ℂ] H => fun x : H => T x) :=
    continuous_induced_dom
  change IsOpen {T : H →L[ℂ] H | ∃ j ∈ J, ‖T (e j)‖ < 1}
  have hset : {T : H →L[ℂ] H | ∃ j ∈ J, ‖T (e j)‖ < 1} =
      ⋃ j : J, {T : H →L[ℂ] H | ‖T (e j)‖ < 1} := by
    ext T
    simp
  rw [hset]
  exact isOpen_iUnion fun j =>
    isOpen_lt ((continuous_apply (e j)).comp heval).norm continuous_const

end LeftToSolve.MO235236

open Set Filter Topology

namespace LeftToSolve.MO235236

private abbrev SequenceSpace (ι : Type*) := ι → OnePoint ℕ

private structure Cylinder (ι : Type*) where
  coordinates : Finset ι
  values : ι → ℕ

private def Cylinder.points {ι : Type*} (C : Cylinder ι) : Set (SequenceSpace ι) :=
  {x | ∀ i ∈ C.coordinates, x i = (C.values i : OnePoint ℕ)}

private theorem Cylinder.nonempty {ι : Type*} (C : Cylinder ι) : C.points.Nonempty :=
  ⟨fun i => (C.values i : OnePoint ℕ), fun _ _ => rfl⟩

private theorem Cylinder.isOpen {ι : Type*} (C : Cylinder ι) : IsOpen C.points := by
  have hopen (n : ℕ) : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    simpa only [Set.image_singleton] using OnePoint.isOpen_image_coe.mpr
      (isOpen_discrete ({n} : Set ℕ))
  have heq : C.points = ⋂ i ∈ (C.coordinates : Set ι),
      (fun x : SequenceSpace ι => x i) ⁻¹' ({(C.values i : OnePoint ℕ)} : Set _) := by
    ext x
    simp [Cylinder.points]
  rw [heq]
  exact C.coordinates.finite_toSet.isOpen_biInter
    (fun i _ => (hopen (C.values i)).preimage (continuous_apply i))

private theorem exists_cylinder {ι : Type*} (U : Set (SequenceSpace ι))
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ C : Cylinder ι, C.points ⊆ U := by
  classical
  obtain ⟨x, hx⟩ := hne
  have hnhds := hU.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨coordinates, neighborhoods, hmem, hsub⟩ := hnhds
  have h (i : ι) : ∃ n : ℕ, (n : OnePoint ℕ) ∈ neighborhoods i :=
    OnePoint.denseRange_coe.mem_nhds (hmem i)
  choose values hvalues using h
  refine ⟨⟨coordinates, values⟩, ?_⟩
  intro y hy
  exact hsub fun i hi => by
    change y i ∈ neighborhoods i
    rw [hy i hi]
    exact hvalues i

private theorem Cylinder.values_eq {ι : Type*} {C D : Cylinder ι}
    (h : D.points ⊆ C.points) {i : ι} (hi : i ∈ C.coordinates) :
    (D.values i : OnePoint ℕ) = (C.values i : OnePoint ℕ) :=
  h (show (fun j => (D.values j : OnePoint ℕ)) ∈ D.points from fun _ _ => rfl) i hi

private theorem exists_points_in_dense_opens {ι : Type*} (hι : ¬ Countable ι)
    (U : Set (SequenceSpace ι)) (hU : IsOpen U) (hne : U.Nonempty)
    (V : ℕ → Set (SequenceSpace ι)) (hVo : ∀ n, IsOpen (V n))
    (hVd : ∀ n, Dense (V n)) :
    ∃ x y : SequenceSpace ι, x ∈ U ∩ (⋂ n, V n) ∧ y ∈ U ∩ (⋂ n, V n) ∧
      (∀ i, x i ≠ OnePoint.infty) ∧ ∃ i, y i = OnePoint.infty := by
  classical
  obtain ⟨first, hfirst⟩ := exists_cylinder U hU hne
  have next (n : ℕ) (C : Cylinder ι) :
      ∃ D : Cylinder ι, D.points ⊆ C.points ∩ V n := by
    apply exists_cylinder _ (C.isOpen.inter (hVo n))
    simpa [inter_comm] using (hVd n).inter_open_nonempty C.points C.isOpen C.nonempty
  choose step hstep using next
  let C : ℕ → Cylinder ι := Nat.rec first fun n previous => step n previous
  have hs (n : ℕ) : (C (n + 1)).points ⊆ (C n).points ∩ V n := hstep n (C n)
  have hanti : Antitone (fun n => (C n).points) :=
    antitone_nat_of_succ_le fun n => (hs n).trans inter_subset_left
  let used : Set ι := ⋃ n : ℕ, ((C n).coordinates : Set ι)
  have hused : used.Countable :=
    countable_iUnion fun n => (C n).coordinates.finite_toSet.countable
  obtain ⟨spare, hspare⟩ : ∃ i, i ∉ used := by
    by_contra! h
    exact hι (Set.countable_univ_iff.mp (by simpa [Set.eq_univ_of_forall h] using hused))
  have occurrence (i : ι) (hi : i ∈ used) : ∃ n, i ∈ (C n).coordinates := by
    simpa [used] using hi
  let x : SequenceSpace ι := fun i =>
    if hi : i ∈ used then ((C (occurrence i hi).choose).values i : OnePoint ℕ) else (0 : ℕ)
  have hx (n : ℕ) : x ∈ (C n).points := by
    intro i hi
    have hu : i ∈ used := mem_iUnion.mpr ⟨n, hi⟩
    rw [show x i = ((C (occurrence i hu).choose).values i : OnePoint ℕ) by simp [x, hu]]
    let k := (occurrence i hu).choose
    have hk : i ∈ (C k).coordinates := (occurrence i hu).choose_spec
    rcases le_total n k with h | h
    · exact Cylinder.values_eq (hanti h) hi
    · exact (Cylinder.values_eq (hanti h) hk).symm
  let y : SequenceSpace ι := fun i => if i = spare then OnePoint.infty else x i
  have hy (n : ℕ) : y ∈ (C n).points := by
    intro i hi
    have hin : i ∈ used := mem_iUnion.mpr ⟨n, hi⟩
    have hne' : i ≠ spare := fun eq => hspare (eq ▸ hin)
    simpa [y, hne'] using hx n i hi
  have hboth (z : SequenceSpace ι) (hz : ∀ n, z ∈ (C n).points) :
      z ∈ U ∩ (⋂ n, V n) :=
    ⟨hfirst (hz 0), mem_iInter.mpr fun n => (hs n (hz (n + 1))).2⟩
  refine ⟨x, y, hboth x hx, hboth y hy, ?_, spare, by simp [y]⟩
  intro i
  by_cases hi : i ∈ used <;> simp [x, hi]

theorem allCoordinatesFinite_not_borel {ι : Type*} (hι : ¬ Countable ι) :
    ¬ @MeasurableSet (SequenceSpace ι) (borel (SequenceSpace ι))
      {x | ∀ i, x i ≠ OnePoint.infty} := by
  classical
  borelize (SequenceSpace ι)
  intro h
  obtain ⟨U, hU, hEq⟩ := h.residualEq_isOpen
  have residualEq : {x : SequenceSpace ι | (∀ i, x i ≠ OnePoint.infty) ↔ x ∈ U}
      ∈ residual (SequenceSpace ι) := by
    filter_upwards [hEq] with x hx
    exact Iff.of_eq hx
  obtain ⟨S, hSo, hSd, hSc, hS⟩ := mem_residual_iff.mp residualEq
  obtain ⟨V, hV⟩ := (hSc.insert univ).exists_eq_range (Set.insert_nonempty _ _)
  have hVm (n : ℕ) : V n ∈ insert univ S := hV ▸ mem_range_self n
  have hVo (n : ℕ) : IsOpen (V n) := by
    rcases (mem_insert_iff.mp (hVm n)) with he | hm
    · simp [he]
    · exact hSo _ hm
  have hVd (n : ℕ) : Dense (V n) := by
    rcases (mem_insert_iff.mp (hVm n)) with he | hm
    · simp [he]
    · exact hSd _ hm
  have agree {x : SequenceSpace ι} (hx : x ∈ ⋂ n, V n) :
      (∀ i, x i ≠ OnePoint.infty) ↔ x ∈ U := by
    apply hS
    apply mem_sInter.mpr
    intro W hW
    have hr : W ∈ range V := hV.symm ▸ mem_insert_of_mem _ hW
    obtain ⟨n, rfl⟩ := hr
    exact mem_iInter.mp hx n
  by_cases hn : U.Nonempty
  · obtain ⟨_, y, _, hy, _, i, hi⟩ :=
      exists_points_in_dense_opens hι U hU hn V hVo hVd
    exact ((agree hy.2).mpr hy.1 i) hi
  · obtain ⟨x, _, hx, _, hall, _⟩ :=
      exists_points_in_dense_opens hι univ isOpen_univ univ_nonempty V hVo hVd
    exact hn ⟨x, (agree hx.2).mp hall⟩

end LeftToSolve.MO235236

open Set Function Filter Topology
open scoped ENNReal

namespace LeftToSolve.MO235236

private noncomputable abbrev Coordinates (ι : Type*) := lp (fun _ : ι => ℂ) 2

/-- Move a subset of the input coordinates to distinct output coordinates, setting the rest to zero. -/
noncomputable def coordinateTransfer {ι : Type*} (S : Set ι) (j : S ↪ ι) :
    Coordinates ι →L[ℂ] Coordinates ι := by
  classical
  let output (f : Coordinates ι) : ι → ℂ :=
    Function.extend j (fun i : S => f i) (fun _ => 0)
  have he (f : Coordinates ι) (i : S) : output f (j i) = f i :=
    j.injective.extend_apply _ _ i
  have hz (f : Coordinates ι) {i : ι} (hi : i ∉ Set.range j) : output f i = 0 :=
    Function.extend_apply' _ _ _ hi
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum (f : Coordinates ι) : Summable (fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp f).summable hp
  have outSummable (f : Coordinates ι) :
      Summable (fun i => ‖output f i‖ ^ (2 : ℝ≥0∞).toReal) := by
    refine (j.injective.summable_iff (fun i hi => ?_)).mp ?_
    · simp [hz f hi]
    · simpa only [Function.comp_def, he] using (hsum f).comp_injective
        (i := (Subtype.val : S → ι)) Subtype.val_injective
  let L : Coordinates ι →ₗ[ℂ] Coordinates ι :=
    { toFun := fun f => ⟨output f, memℓp_gen (outSummable f)⟩
      map_add' := by
        intro f g
        ext i
        change output (f + g) i = output f i + output g i
        by_cases hi : i ∈ Set.range j
        · obtain ⟨a, rfl⟩ := hi
          simp [he]
        · simp [hz _ hi]
      map_smul' := by
        intro c f
        ext i
        change output (c • f) i = c • output f i
        by_cases hi : i ∈ Set.range j
        · obtain ⟨a, rfl⟩ := hi
          simp [he]
        · simp [hz _ hi] }
  refine L.mkContinuous 1 fun f => ?_
  rw [one_mul]
  apply lp.norm_le_of_tsum_le hp (norm_nonneg f)
  change (∑' i, ‖output f i‖ ^ (2 : ℝ≥0∞).toReal) ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal
  rw [← j.injective.tsum_eq (fun i hi => by
    by_contra hn
    simp [hz f hn] at hi)]
  simp only [he]
  rw [lp.norm_rpow_eq_tsum hp]
  exact Summable.tsum_le_tsum_of_inj (Subtype.val : S → ι) Subtype.val_injective
    (fun _ _ => by positivity) (fun _ => le_rfl) ((hsum f).comp_injective Subtype.val_injective)
    (hsum f)

theorem coordinateTransfer_norm_le {ι : Type*} (S : Set ι) (j : S ↪ ι) :
    ‖coordinateTransfer S j‖ ≤ 1 := by
  unfold coordinateTransfer
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem coordinateTransfer_apply {ι : Type*} (S : Set ι) (j : S ↪ ι)
    (f : Coordinates ι) (i : ι) :
    coordinateTransfer S j f i = Function.extend j (fun a : S => f a) (fun _ => 0) i :=
  rfl

theorem coordinateTransfer_single {ι : Type*} [DecidableEq ι] (S : Set ι) (j : S ↪ ι)
    (i : ι) (a : ℂ) (hi : i ∈ S) :
    coordinateTransfer S j (lp.single 2 i a) = lp.single 2 (j ⟨i, hi⟩) a := by
  classical
  ext k
  rw [coordinateTransfer_apply, lp.single_apply]
  by_cases hk : k ∈ Set.range j
  · obtain ⟨b, rfl⟩ := hk
    rw [j.injective.extend_apply, lp.single_apply]
    by_cases h : (b : ι) = i
    · have he : b = ⟨i, hi⟩ := Subtype.ext h
      subst b
      simp
    · have he : j b ≠ j ⟨i, hi⟩ := fun eq => h (congrArg Subtype.val (j.injective eq))
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne he]
  · have he : k ≠ j ⟨i, hi⟩ := fun eq => hk ⟨⟨i, hi⟩, eq.symm⟩
    rw [Function.extend_apply' _ _ _ hk, Pi.single_eq_of_ne he]

theorem coordinateTransfer_single_of_notMem {ι : Type*} [DecidableEq ι] (S : Set ι)
    (j : S ↪ ι) (i : ι) (a : ℂ) (hi : i ∉ S) :
    coordinateTransfer S j (lp.single 2 i a) = 0 := by
  classical
  ext k
  rw [coordinateTransfer_apply]
  by_cases hk : k ∈ Set.range j
  · obtain ⟨b, rfl⟩ := hk
    rw [j.injective.extend_apply, lp.single_apply]
    have he : (b : ι) ≠ i := fun eq => hi (eq ▸ b.property)
    simp [Pi.single_eq_of_ne he]
  · rw [Function.extend_apply' _ _ _ hk]
    rfl

theorem exists_column_embedding {ι : Type} [Infinite ι] (J : Set ι) :
    Nonempty ((J × ℕ) ↪ ι) := by
  apply (Cardinal.le_def _ _).mp
  rw [Cardinal.mk_prod]
  simp only [Cardinal.lift_id, Cardinal.mk_nat]
  calc
    Cardinal.mk J * Cardinal.aleph0 ≤ Cardinal.mk ι * Cardinal.aleph0 :=
      by gcongr; exact Cardinal.mk_subtype_le _
    _ = Cardinal.mk ι :=
      Cardinal.mul_eq_left (Cardinal.aleph0_le_mk _) (Cardinal.aleph0_le_mk _) Cardinal.aleph0_ne_zero

private abbrev ColumnChoice {ι : Type} {J : Set ι} (x : J → OnePoint ℕ) :=
  {p : J × ℕ // x p.1 = (p.2 : OnePoint ℕ)}

private def sourceIndex {ι : Type} {J : Set ι} {x : J → OnePoint ℕ}
    (p : ColumnChoice x) : ι := p.val.1.val

private theorem sourceIndex_injective {ι : Type} {J : Set ι} (x : J → OnePoint ℕ) :
    Function.Injective (sourceIndex (x := x)) := by
  intro p q hpq
  have hj : p.val.1 = q.val.1 := Subtype.ext hpq
  have hn : p.val.2 = q.val.2 :=
    OnePoint.coe_injective (p.property.symm.trans ((congrArg x hj).trans q.property))
  exact Subtype.ext (Prod.ext hj hn)

private noncomputable def targetIndex {ι : Type} {J : Set ι} (k : J × ℕ ↪ ι)
    (x : J → OnePoint ℕ) : Set.range (sourceIndex (x := x)) ↪ ι :=
  ((Equiv.ofInjective _ (sourceIndex_injective x)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)).trans k

noncomputable def columnFamily {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Set ι} (e : HilbertBasis ι ℂ H) (k : J × ℕ ↪ ι) (x : J → OnePoint ℕ) :
    H →L[ℂ] H :=
  e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((coordinateTransfer _ (targetIndex k x)).comp
      e.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem columnFamily_norm_le {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Set ι} (e : HilbertBasis ι ℂ H) (k : J × ℕ ↪ ι) (x : J → OnePoint ℕ) :
    ‖columnFamily e k x‖ ≤ 1 := by
  refine (columnFamily e k x).opNorm_le_bound zero_le_one ?_
  intro v
  change ‖e.repr.symm (coordinateTransfer _ (targetIndex k x) (e.repr v))‖ ≤ 1 * ‖v‖
  rw [e.repr.symm.norm_map, ← e.repr.norm_map v]
  exact ((coordinateTransfer _ (targetIndex k x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (coordinateTransfer_norm_le _ _) (norm_nonneg _))

theorem columnFamily_apply_coe {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Set ι} (e : HilbertBasis ι ℂ H) (k : J × ℕ ↪ ι) (x : J → OnePoint ℕ)
    (j : J) (n : ℕ) (hx : x j = (n : OnePoint ℕ)) :
    columnFamily e k x (e j) = e (k (j,n)) := by
  classical
  let p : ColumnChoice x := ⟨(j,n), hx⟩
  have hp : (j : ι) ∈ Set.range (sourceIndex (x := x)) := ⟨p, rfl⟩
  have htarget : targetIndex k x ⟨j, hp⟩ = k (j,n) := by
    change k (((Equiv.ofInjective _ (sourceIndex_injective x)).symm
      ((Equiv.ofInjective _ (sourceIndex_injective x)) p)).val) = k (j,n)
    rw [Equiv.symm_apply_apply]
  change e.repr.symm (coordinateTransfer _ _ (e.repr (e j))) = _
  rw [e.repr_self, coordinateTransfer_single _ _ _ _ hp, htarget, e.repr_symm_single]

theorem columnFamily_apply_zero {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Set ι} (e : HilbertBasis ι ℂ H) (k : J × ℕ ↪ ι) (x : J → OnePoint ℕ)
    (i : ι) (hi : ∀ j : J, (j : ι) = i → x j = OnePoint.infty) :
    columnFamily e k x (e i) = 0 := by
  classical
  have hp : i ∉ Set.range (sourceIndex (x := x)) := by
    rintro ⟨p, rfl⟩
    exact OnePoint.coe_ne_infty p.val.2 (p.property.symm.trans (hi p.val.1 rfl))
  change e.repr.symm (coordinateTransfer _ _ (e.repr (e i))) = _
  rw [e.repr_self, coordinateTransfer_single_of_notMem _ _ _ _ hp, map_zero]

theorem continuous_columnCoefficient {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Set ι} (e : HilbertBasis ι ℂ H) (k : J × ℕ ↪ ι) (i : ι) (v : H) :
    Continuous (fun x : J → OnePoint ℕ => inner ℂ (columnFamily e k x (e i)) v) := by
  classical
  by_cases hi : i ∈ J
  · let j : J := ⟨i, hi⟩
    let g : OnePoint ℕ → ℂ := fun z => z.elim 0 (fun n => inner ℂ (e (k (j,n))) v)
    have hg : Continuous g := by
      apply (OnePoint.continuous_iff_from_nat g).mpr
      change Tendsto (fun n : ℕ => inner ℂ (e (k (j,n))) v) atTop (𝓝 0)
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hsum : Summable (fun n : ℕ => ‖inner ℂ (e (k (j,n))) v‖ ^ 2) := by
        have h := (lp.memℓp (e.repr v)).summable hp
        have hinj : Function.Injective (fun n : ℕ => k (j,n)) :=
          fun _ _ he => congrArg Prod.snd (k.injective he)
        simpa [Function.comp_def, e.repr_apply_apply, Real.rpow_natCast] using
          h.comp_injective hinj
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlim := hsum.tendsto_cofinite_zero
      rw [Nat.cofinite_eq_atTop] at hlim
      filter_upwards [hlim.eventually_lt_const (sq_pos_of_pos hε)] with n hn
      rw [dist_zero_right]
      nlinarith [norm_nonneg (inner ℂ (e (k (j,n))) v)]
    have heq : (fun x : J → OnePoint ℕ => inner ℂ (columnFamily e k x (e i)) v) =
        fun x => g (x j) := by
      funext x
      by_cases hx : x j = OnePoint.infty
      · have hz : columnFamily e k x (e i) = 0 :=
          columnFamily_apply_zero e k x i fun j' hj' => by
            have heq' : j' = j := Subtype.ext hj'
            simpa [heq'] using hx
        rw [hz, hx]
        simp [g]
      · obtain ⟨n, hn⟩ := OnePoint.ne_infty_iff_exists.mp hx
        rw [show e i = e j by rfl, columnFamily_apply_coe e k x j n hn.symm, ← hn]
        rfl
    rw [heq]
    exact hg.comp (continuous_apply j)
  · have heq : (fun x : J → OnePoint ℕ => inner ℂ (columnFamily e k x (e i)) v) =
        fun _ => 0 := by
      funext x
      rw [columnFamily_apply_zero e k x i (fun j hj => False.elim (hi (hj ▸ j.property)))]
      exact inner_zero_left _
    rw [heq]
    exact continuous_const

theorem continuous_matrixCoefficient {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Set ι} (e : HilbertBasis ι ℂ H) (k : J × ℕ ↪ ι) (u v : H) :
    Continuous (fun x : J → OnePoint ℕ => inner ℂ (columnFamily e k x u) v) := by
  classical
  let approximation (s : Finset ι) : H := ∑ i ∈ s, (e.repr u i) • e i
  have converge : Tendsto approximation atTop (𝓝 u) := e.hasSum_repr u
  let F (s : Finset ι) (x : J → OnePoint ℕ) :=
    inner ℂ (columnFamily e k x (approximation s)) v
  have hF (s : Finset ι) : Continuous (F s) := by
    have heq : F s = fun x =>
        ∑ i ∈ s, inner ℂ (columnFamily e k x (e i)) v * star (e.repr u i) := by
      funext x
      simp [F, approximation, map_sum]
    rw [heq]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_columnCoefficient e k i v).mul continuous_const
  have hunif : TendstoUniformly F
      (fun x : J → OnePoint ℕ => inner ℂ (columnFamily e k x u) v) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hv : 0 < ‖v‖ + 1 := by positivity
    have hsmall := (Metric.tendsto_nhds.mp converge) (ε / (‖v‖ + 1)) (div_pos hε hv)
    filter_upwards [hsmall] with s hs
    intro x
    let A := columnFamily e k x
    have hA (w : H) : ‖A w‖ ≤ ‖w‖ :=
      (A.le_opNorm w).trans (by simpa using
        mul_le_mul_of_nonneg_right (columnFamily_norm_le e k x) (norm_nonneg w))
    change dist (inner ℂ (A u) v) (inner ℂ (A (approximation s)) v) < ε
    rw [dist_eq_norm, ← inner_sub_left, ← map_sub]
    rw [dist_comm, dist_eq_norm] at hs
    calc
      ‖inner ℂ (A (u - approximation s)) v‖ ≤ ‖A (u - approximation s)‖ * ‖v‖ :=
        norm_inner_le_norm _ _
      _ ≤ ‖u - approximation s‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)
      _ ≤ ‖u - approximation s‖ * (‖v‖ + 1) := by gcongr; linarith
      _ < ε := (lt_div_iff₀ hv).mp hs
  exact hunif.continuous (Eventually.of_forall hF).frequently

end LeftToSolve.MO235236
namespace LeftToSolve.MO235236

open Set Topology

theorem weaklyNonBorelBasisTest {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) (J : Set ι) (hJ : ¬ J.Countable) :
    ¬ @MeasurableSet (H →L[ℂ] H)
      (@borel (H →L[ℂ] H)
        (TopologicalSpace.induced
          (fun T : H →L[ℂ] H => fun uv : H × H => inner ℂ (T uv.1) uv.2) inferInstance))
      {T | ∃ j ∈ J, ‖T (e j)‖ < 1} := by
  classical
  have : Infinite ι := not_finite_iff_infinite.mp fun _ => hJ (Set.to_countable J)
  obtain ⟨k⟩ := exists_column_embedding J
  let _ : TopologicalSpace (H →L[ℂ] H) :=
    TopologicalSpace.induced
      (fun T : H →L[ℂ] H => fun uv : H × H => inner ℂ (T uv.1) uv.2) inferInstance
  borelize (H →L[ℂ] H) (J → OnePoint ℕ)
  intro h
  have hc : Continuous (columnFamily e k) :=
    continuous_induced_rng.mpr (continuous_pi fun uv =>
      continuous_matrixCoefficient e k uv.1 uv.2)
  have heq : columnFamily e k ⁻¹' ({T | ∃ j ∈ J, ‖T (e j)‖ < 1} : Set (H →L[ℂ] H)) =
      ({x | ∀ j, x j ≠ OnePoint.infty} : Set (J → OnePoint ℕ))ᶜ := by
    ext x
    constructor
    · rintro ⟨i, hi, hlt⟩ hall
      let j : J := ⟨i, hi⟩
      obtain ⟨n, hn⟩ := OnePoint.ne_infty_iff_exists.mp (hall j)
      change ‖columnFamily e k x (e j)‖ < 1 at hlt
      rw [columnFamily_apply_coe e k x j n hn.symm, e.orthonormal.norm_eq_one] at hlt
      exact (lt_irrefl _ hlt).elim
    · intro hx
      change ¬ (∀ j, x j ≠ OnePoint.infty) at hx
      push Not at hx
      obtain ⟨j, hj⟩ := hx
      refine ⟨j, j.property, ?_⟩
      rw [columnFamily_apply_zero e k x j (fun j' he => by
        have hje : j' = j := Subtype.ext he
        simpa [hje] using hj), norm_zero]
      exact zero_lt_one
  have hpre := hc.measurable h
  rw [heq] at hpre
  exact allCoordinatesFinite_not_borel (fun h => hJ (Set.countable_coe_iff.mp h)) (by simpa using hpre.compl)

end LeftToSolve.MO235236

theorem OMA.solution : type_of% @OMA.S_mo_235236.main := by
  intro ι H _ _ _ e J hJ _
  exact ⟨LeftToSolve.MO235236.strongOpenBasisTest e J,
    LeftToSolve.MO235236.weaklyNonBorelBasisTest e J hJ⟩
