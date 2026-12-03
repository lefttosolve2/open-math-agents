import OMAStatements.S_mo_188642

open Set Topology

private theorem extend_separator {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [NormalSpace Z] {e : Y → Z} (he : IsClosedEmbedding e)
    {A B : Set Z} (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)
    (f : C(Y, ℝ)) (ha : ∀ y, e y ∈ A → f y = 0) (hb : ∀ y, e y ∈ B → f y = 1) :
    ∃ F : C(Z, ℝ), F ∘ e = f ∧ EqOn F 0 A ∧ EqOn F 1 B := by
  classical
  obtain ⟨F, hF⟩ := f.exists_extension' he
  let r : Z → ℝ := fun z => if z ∈ range e then F z else if z ∈ B then 1 else 0
  have hrange : EqOn r F (range e) := fun z hz => if_pos hz
  have hrA : EqOn r 0 A := by
    intro z hz
    by_cases hs : z ∈ range e
    · rcases hs with ⟨y, rfl⟩
      rw [hrange (mem_range_self y)]
      exact (congrFun hF y).trans (ha y hz)
    · change r z = 0
      simp only [r, if_neg hs, if_neg (disjoint_left.mp hd hz)]
  have hrB : EqOn r 1 B := by
    intro z hz
    by_cases hs : z ∈ range e
    · rcases hs with ⟨y, rfl⟩
      rw [hrange (mem_range_self y)]
      exact (congrFun hF y).trans (hb y hz)
    · change r z = 1
      simp only [r, if_neg hs, if_pos hz]
  have hrCont : ContinuousOn r (range e ∪ A ∪ B) := by
    have h₁ : ContinuousOn r (range e) := F.continuous.continuousOn.congr hrange
    have h₂ : ContinuousOn r A := continuous_const.continuousOn.congr hrA
    have h₃ : ContinuousOn r B := continuous_const.continuousOn.congr hrB
    exact (h₁.union_of_isClosed h₂ he.isClosed_range hA).union_of_isClosed h₃
      (he.isClosed_range.union hA) hB
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq ((he.isClosed_range.union hA).union hB)
    ⟨_, continuousOn_iff_continuous_domRestrict.mp hrCont⟩
  have hGr (z : Z) (hz : z ∈ range e ∪ A ∪ B) : G z = r z :=
    congrArg (fun g : C((range e ∪ A ∪ B : Set Z), ℝ) => g ⟨z, hz⟩) hG
  refine ⟨G, ?_, ?_, ?_⟩
  · funext y
    exact (hGr _ (Or.inl (Or.inl (mem_range_self y)))).trans
      ((hrange (mem_range_self y)).trans (congrFun hF y))
  · intro z hz
    exact (hGr z (Or.inl (Or.inr hz))).trans (hrA hz)
  · intro z hz
    exact (hGr z (Or.inr hz)).trans (hrB hz)

private theorem paracompact_of_normal_lindelof {X : Type*} [TopologicalSpace X]
    [T1Space X] [NormalSpace X] [LindelofSpace X] : ParacompactSpace X := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · infer_instance
  constructor
  intro α U hU hcover
  choose i hi using iUnion_eq_univ_iff.mp hcover
  have hshrink (x : X) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U (i x) := by
    obtain ⟨V, hV, hxV, hcl⟩ :=
      normal_exists_closure_subset (isClosed_singleton (x := x)) (hU (i x))
        (singleton_subset_iff.mpr (hi x))
    exact ⟨V, hV, hxV (by simp), hcl⟩
  choose V hV hxV hcl using hshrink
  obtain ⟨s, hs, hsc⟩ := isLindelof_univ.elim_countable_subcover V hV
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩)
  obtain ⟨f, hf⟩ := countable_iff_exists_subset_range.mp hs
  have hsubcover (x : X) : ∃ n, x ∈ V (f n) := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hsc (mem_univ x))
    obtain ⟨n, rfl⟩ := hf hy
    exact ⟨n, hxy⟩
  -- Remove the closures at earlier indices to control which sets meet each shrinking.
  let C (n : ℕ) := ⋃ j ∈ Iio n, closure (V (f j))
  let W (n : ℕ) := U (i (f n)) \ C n
  have hC (n : ℕ) : IsClosed (C n) :=
    (finite_Iio n).isClosed_biUnion (fun _ _ ↦ isClosed_closure)
  refine ⟨ULift ℕ, fun n ↦ W n.down, fun n ↦ (hU _).sdiff (hC n.down), ?_, ?_, ?_⟩
  · apply iUnion_eq_univ_iff.mpr
    intro x
    have hx : ∃ n, x ∈ closure (V (f n)) := by
      obtain ⟨n, hn⟩ := hsubcover x
      exact ⟨n, subset_closure hn⟩
    refine ⟨ULift.up (Nat.find hx), hcl _ (Nat.find_spec hx), ?_⟩
    intro h
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp h
    exact Nat.find_min hx hj hxj
  · intro x
    obtain ⟨n, hn⟩ := hsubcover x
    refine ⟨V (f n), (hV _).mem_nhds hn, ((finite_Iic n).image ULift.up).subset ?_⟩
    intro j hj
    obtain ⟨y, hyW, hyV⟩ := hj
    use j.down
    refine ⟨?_, ULift.up_down _⟩
    exact Nat.le_of_not_gt (fun h ↦ hyW.2 <| mem_iUnion₂.mpr ⟨n, h, subset_closure hyV⟩)
  · exact fun n ↦ ⟨i (f n.down), sdiff_subset⟩

theorem OMA.solution : type_of% @OMA.S_mo_188642.main := by
  intro X _ Y _ _ _ g embedding hg hι hcomm hinj hcover hfinal
  classical
  have isClosed_of_stages {S : Set X} (hS : ∀ n, IsClosed (embedding n ⁻¹' S)) : IsClosed S := by
    rw [← isOpen_compl_iff]
    apply hfinal
    intro n
    exact (hS n).isOpen_compl
  have : T1Space X := by
    constructor
    intro x
    apply isClosed_of_stages
    intro n
    apply Set.Subsingleton.isClosed
    intro a ha b hb
    exact hinj n ((mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm)
  have hnormal : NormalSpace X := by
    constructor
    intro A B hA hB hd
    have hclosedA (n : ℕ) : IsClosed (embedding n ⁻¹' A) := hA.preimage (hι n)
    have hclosedB (n : ℕ) : IsClosed (embedding n ⁻¹' B) := hB.preimage (hι n)
    have hdisj (n : ℕ) : Disjoint (embedding n ⁻¹' A) (embedding n ⁻¹' B) := hd.preimage _
    let Stage (n : ℕ) := {f : C(Y n, ℝ) // EqOn f 0 (embedding n ⁻¹' A) ∧ EqOn f 1 (embedding n ⁻¹' B)}
    have hstart := exists_continuous_zero_one_of_isClosed (hclosedA 0) (hclosedB 0) (hdisj 0)
    let start : Stage 0 := ⟨Classical.choose hstart, (Classical.choose_spec hstart).1,
      (Classical.choose_spec hstart).2.1⟩
    have step (n : ℕ) (f : Stage n) : ∃ F : Stage (n + 1), F.val ∘ g n = f.val := by
      have hgi : Function.Injective (g n) := by
        intro a b hab
        apply hinj n
        rw [← congrFun (hcomm n) a, ← congrFun (hcomm n) b]
        exact congrArg (embedding (n + 1)) hab
      have hge := (hg n).isClosedEmbedding hgi
      have ha (y : Y n) (hy : g n y ∈ embedding (n + 1) ⁻¹' A) : f.val y = 0 := by
        apply f.property.1
        rw [mem_preimage, ← congrFun (hcomm n) y]
        exact hy
      have hb (y : Y n) (hy : g n y ∈ embedding (n + 1) ⁻¹' B) : f.val y = 1 := by
        apply f.property.2
        rw [mem_preimage, ← congrFun (hcomm n) y]
        exact hy
      obtain ⟨F, hF, h0, h1⟩ := extend_separator hge (hclosedA (n + 1)) (hclosedB (n + 1))
        (hdisj (n + 1)) f.val ha hb
      exact ⟨⟨F, h0, h1⟩, hF⟩
    let stage : (n : ℕ) → Stage n := Nat.rec start (fun n f => Classical.choose (step n f))
    have stage_step (n : ℕ) (y : Y n) : (stage (n + 1)).val (g n y) = (stage n).val y :=
      congrFun (Classical.choose_spec (step n (stage n))) y
    have lift_stage {n m : ℕ} (h : n ≤ m) (y : Y n) :
        ∃ z : Y m, embedding m z = embedding n y ∧ (stage m).val z = (stage n).val y := by
      induction h with
      | refl => exact ⟨y, rfl, rfl⟩
      | @step m _ ih =>
        obtain ⟨z, hz, hz'⟩ := ih
        exact ⟨g m z, (congrFun (hcomm m) z).trans hz, (stage_step m z).trans hz'⟩
    have presentation (x : X) : ∃ p : Sigma Y, embedding p.1 p.2 = x := by
      have hx : x ∈ ⋃ n, range (embedding n) := hcover.symm ▸ mem_univ x
      obtain ⟨n, y, hy⟩ := mem_iUnion.mp hx
      exact ⟨⟨n, y⟩, hy⟩
    let F (x : X) : ℝ :=
      let p := Classical.choose (presentation x)
      (stage p.1).val p.2
    have hglue (n : ℕ) (y : Y n) : F (embedding n y) = (stage n).val y := by
      let p := Classical.choose (presentation (embedding n y))
      have hp : embedding p.1 p.2 = embedding n y := Classical.choose_spec (presentation (embedding n y))
      change (stage p.1).val p.2 = (stage n).val y
      rcases le_total p.1 n with h | h
      · obtain ⟨z, hz, hz'⟩ := lift_stage h p.2
        have e : z = y := hinj n (hz.trans hp)
        simpa only [e] using hz'.symm
      · obtain ⟨z, hz, hz'⟩ := lift_stage h y
        have e : z = p.2 := hinj p.1 (hz.trans hp.symm)
        simpa only [e] using hz'
    have hF : Continuous F := by
      apply continuous_def.mpr
      intro U hU
      apply hfinal
      intro n
      have he : embedding n ⁻¹' (F ⁻¹' U) = (stage n).val ⁻¹' U := by
        ext y
        simp only [mem_preimage, hglue]
      rw [he]
      exact hU.preimage (stage n).val.continuous
    have hFA : EqOn F 0 A := by
      intro x hx
      obtain ⟨⟨n, y⟩, rfl⟩ := presentation x
      rw [hglue]
      exact (stage n).property.1 hx
    have hFB : EqOn F 1 B := by
      intro x hx
      obtain ⟨⟨n, y⟩, rfl⟩ := presentation x
      rw [hglue]
      exact (stage n).property.2 hx
    refine ⟨F ⁻¹' Iio (1 / 2 : ℝ), F ⁻¹' Ioi (1 / 2 : ℝ), isOpen_Iio.preimage hF,
      isOpen_Ioi.preimage hF, ?_, ?_, ?_⟩
    · intro x hx
      change F x < (1 / 2 : ℝ)
      rw [hFA hx]
      norm_num
    · intro x hx
      change (1 / 2 : ℝ) < F x
      rw [hFB hx]
      norm_num
    · apply disjoint_left.mpr
      intro x hx hy
      exact lt_asymm (show F x < (1 / 2 : ℝ) from hx) (show (1 / 2 : ℝ) < F x from hy)
  have : SigmaCompactSpace X := SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨fun n => range (embedding n), fun n => isCompact_range (hι n), hcover⟩
  have hparacompact : ParacompactSpace X := paracompact_of_normal_lindelof
  refine ⟨inferInstance, hnormal, hparacompact, ?_⟩
  intro κ U hU hUcover
  exact PartitionOfUnity.exists_isSubordinate isClosed_univ U hU hUcover.ge
