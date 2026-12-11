import OMAStatements.S_mo_463090
import Mathlib.Tactic

namespace OMA.P_mo_463090

open TopologicalSpace Cardinal

private lemma metric_pointCountableType (X : Type) [MetricSpace X] :
    OMA.S_mo_463090.PointCountableType X := by
  intro x
  refine ⟨{x}, isCompact_singleton, Set.mem_singleton x,
    fun n => Metric.ball x (1 / (n + 1 : ℝ)), ?_, ?_⟩
  · intro n
    exact ⟨Metric.isOpen_ball, Set.singleton_subset_iff.mpr (Metric.mem_ball_self (by positivity))⟩
  · intro U hU hxU
    rcases Metric.isOpen_iff.mp hU x (hxU rfl) with ⟨r, hr, hball⟩
    rcases exists_nat_one_div_lt hr with ⟨n, hn⟩
    exact ⟨n, (Metric.ball_subset_ball hn.le).trans hball⟩

private lemma exists_open_closure_subset {X : Type} [TopologicalSpace X] [T2Space X]
    {x : X} {C V₀ U : Set X} (hC : IsCompact C) (hV₀C : V₀ ⊆ C) (hV₀_open : IsOpen V₀)
    (hxV₀ : x ∈ V₀) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ V₀ ∧ closure V ⊆ U := by
  classical
  have hKU : IsCompact (C \ U) := hC.diff hU
  have hsep : ∀ y ∈ C \ U, ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧ Disjoint A B := by
    intro y hy
    have hxy : x ≠ y := fun h => hy.2 (h ▸ hxU)
    exact t2_separation hxy
  choose A B hA_open hB_open hxA hyB hAB using hsep
  have hcov : C \ U ⊆ ⋃ y : ↥(C \ U), B y.1 y.2 := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyB y hy⟩
  rcases hKU.elim_finite_subcover (fun y : ↥(C \ U) => B y.1 y.2) (fun y => hB_open y.1 y.2) hcov
    with ⟨F, hF⟩
  let V : Set X := V₀ ∩ ⋂ y ∈ F, A y.1 y.2
  let W : Set X := ⋃ y ∈ F, B y.1 y.2
  have hV_open : IsOpen V := hV₀_open.inter (isOpen_biInter_finset fun y _ => hA_open y.1 y.2)
  have hW_open : IsOpen W := isOpen_biUnion fun y _ => hB_open y.1 y.2
  have hxV : x ∈ V := ⟨hxV₀, Set.mem_iInter₂.mpr fun y _ => hxA y.1 y.2⟩
  have hVV₀ : V ⊆ V₀ := Set.inter_subset_left
  have hdisj : Disjoint V W := by
    rw [Set.disjoint_left]
    intro z hzV hzW
    rcases Set.mem_iUnion₂.mp hzW with ⟨y, hyF, hzB⟩
    have hzA : z ∈ A y.1 y.2 := Set.mem_iInter₂.mp hzV.2 y hyF
    exact Set.disjoint_left.mp (hAB y.1 y.2) hzA hzB
  have hdisj_cl : Disjoint (closure V) W := hdisj.closure_left hW_open
  have hclC : closure V ⊆ C := closure_minimal (hVV₀.trans hV₀C) hC.isClosed
  refine ⟨V, hV_open, hxV, hVV₀, ?_⟩
  intro z hz
  by_contra hzU
  have hzW : z ∈ W := hF ⟨hclC hz, hzU⟩
  exact Set.disjoint_left.mp hdisj_cl hz hzW

private lemma locallyCompact_pointCountableType (X : Type) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] : OMA.S_mo_463090.PointCountableType X := by
  intro x
  rcases exists_compact_mem_nhds x with ⟨C, hC, hC_nhds⟩
  rcases mem_nhds_iff.mp hC_nhds with ⟨V₀, hV₀C, hV₀_open, hxV₀⟩
  let State := {S : Set X // IsOpen S ∧ x ∈ S ∧ S ⊆ V₀}
  have step : ∀ s : State, ∃ t : State, closure t.1 ⊆ s.1 := by
    intro s
    rcases exists_open_closure_subset hC hV₀C hV₀_open hxV₀ s.2.1 s.2.2.1 with
      ⟨V, hV_open, hxV, hVV₀, hcl⟩
    exact ⟨⟨V, hV_open, hxV, hVV₀⟩, hcl⟩
  choose f hf using step
  let seq : ℕ → State := fun n => Nat.rec ⟨V₀, hV₀_open, hxV₀, subset_rfl⟩ (fun _ s => f s) n
  have hseq_step : ∀ n, closure (seq (n + 1)).1 ⊆ (seq n).1 := fun n => hf (seq n)
  let K : Set X := ⋂ n, closure (seq n).1
  refine ⟨K, ?_, ?_, fun n => (seq n).1, ?_, ?_⟩
  · exact hC.of_isClosed_subset (isClosed_iInter fun n => isClosed_closure)
      ((Set.iInter_subset _ 0).trans (closure_minimal ((seq 0).2.2.2.trans hV₀C) hC.isClosed))
  · exact Set.mem_iInter.mpr fun n => subset_closure (seq n).2.2.1
  · intro n
    exact ⟨(seq n).2.1, (Set.iInter_subset _ (n + 1)).trans (hseq_step n)⟩
  · intro U hU hKU
    by_contra hnot
    push Not at hnot
    let F : ℕ → Set X := fun n => closure (seq n).1 \ U
    have hF_anti : ∀ n, F (n + 1) ⊆ F n := fun n =>
      Set.sdiff_subset_sdiff_left ((hseq_step n).trans subset_closure)
    have hF_ne : ∀ n, (F n).Nonempty := by
      intro n
      rcases Set.not_subset.mp (hnot n) with ⟨z, hz, hzU⟩
      exact ⟨z, subset_closure hz, hzU⟩
    have hF_closed : ∀ n, IsClosed (F n) := fun n => isClosed_closure.sdiff hU
    have hF_comp : ∀ n, IsCompact (F n) := fun n =>
      hC.of_isClosed_subset (hF_closed n)
        (Set.sdiff_subset.trans (closure_minimal ((seq n).2.2.2.trans hV₀C) hC.isClosed))
    rcases IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        F hF_anti hF_ne (hF_comp 0) hF_closed with ⟨z, hz⟩
    have hzK : z ∈ K := Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hz n).1
    exact (Set.mem_iInter.mp hz 0).2 (hKU hzK)

private lemma weightLeCard_of_pointCountableType (X : Type) [TopologicalSpace X] [T2Space X]
    (hPC : OMA.S_mo_463090.PointCountableType X) : OMA.S_mo_463090.WeightLeCard X := by
  classical
  by_cases hfin : Finite X
  · have : Finite X := hfin
    have : DiscreteTopology X := Finite.instDiscreteTopology
    refine ⟨Set.range (fun x : X => ({x} : Set X)), ?_, Cardinal.mk_range_le⟩
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨x, rfl⟩; exact isOpen_discrete _
    · intro x U hxU _
      exact ⟨{x}, ⟨x, rfl⟩, Set.mem_singleton x, Set.singleton_subset_iff.mpr hxU⟩
  · have : Infinite X := not_finite_iff_infinite.mp hfin
    choose K hK_comp hxK W hW_open hW_base using hPC
    have hsep : ∀ a b : X, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
        (a ≠ b → a ∈ U ∧ b ∈ V ∧ Disjoint U V) := by
      intro a b
      by_cases hab : a = b
      · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, fun h => absurd hab h⟩
      · rcases t2_separation hab with ⟨U, V, hU, hV, haU, hbV, hUV⟩
        exact ⟨U, V, hU, hV, fun _ => ⟨haU, hbV, hUV⟩⟩
    choose Usep Vsep hU_open hV_open hsep_prop using hsep
    let idx := (X × X) ⊕ (X × X) ⊕ (X × ℕ)
    let S : idx → Set X := fun i =>
      match i with
      | Sum.inl (a, b) => Usep a b
      | Sum.inr (Sum.inl (a, b)) => Vsep a b
      | Sum.inr (Sum.inr (x, n)) => W x n
    have hS_open : ∀ i, IsOpen (S i) := by
      rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨x, n⟩)
      · exact hU_open a b
      · exact hV_open a b
      · exact (hW_open x n).1
    let B : Set (Set X) := Set.range (fun F : Finset idx => ⋂ i ∈ F, S i)
    refine ⟨B, ?_, ?_⟩
    · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro _ ⟨F, rfl⟩
        exact isOpen_biInter_finset fun i _ => hS_open i
      · intro x U hxU hU_open'
        have hKU : IsCompact (K x \ U) := (hK_comp x).diff hU_open'
        have hcov : K x \ U ⊆ ⋃ y : ↥(K x \ U), Vsep x y.1 := by
          intro y hy
          have hxy : x ≠ y := fun h => hy.2 (h ▸ hxU)
          exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, (hsep_prop x y hxy).2.1⟩
        rcases hKU.elim_finite_subcover (fun y : ↥(K x \ U) => Vsep x y.1)
            (fun y => hV_open x y.1) hcov with ⟨F, hF⟩
        let V : Set X := ⋃ y ∈ F, Vsep x y.1
        have hV_open' : IsOpen V := isOpen_biUnion fun y _ => hV_open x y.1
        have hK_sub : K x ⊆ U ∪ V := by
          intro z hz
          by_cases hzU : z ∈ U
          · exact Or.inl hzU
          · exact Or.inr (hF ⟨hz, hzU⟩)
        rcases hW_base x (U ∪ V) (hU_open'.union hV_open') hK_sub with ⟨n, hn⟩
        let G : Finset idx := insert (Sum.inr (Sum.inr (x, n))) (F.image fun y => Sum.inl (x, y.1))
        refine ⟨⋂ i ∈ G, S i, ⟨G, rfl⟩, ?_, ?_⟩
        · refine Set.mem_iInter₂.mpr fun i hi => ?_
          simp only [G, Finset.mem_insert, Finset.mem_image] at hi
          rcases hi with rfl | ⟨y, _, rfl⟩
          · exact (hW_open x n).2 (hxK x)
          · have hxy : x ≠ y.1 := fun h => y.2.2 (h ▸ hxU)
            exact (hsep_prop x y.1 hxy).1
        · intro z hz
          have hzW : z ∈ W x n := Set.mem_iInter₂.mp hz (Sum.inr (Sum.inr (x, n)))
            (Finset.mem_insert_self _ _)
          rcases hn hzW with hzU | hzV
          · exact hzU
          · exfalso
            rcases Set.mem_iUnion₂.mp hzV with ⟨y, hyF, hzVy⟩
            have hzUy : z ∈ Usep x y.1 := Set.mem_iInter₂.mp hz (Sum.inl (x, y.1))
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hyF))
            have hxy : x ≠ y.1 := fun h => y.2.2 (h ▸ hxU)
            exact Set.disjoint_left.mp (hsep_prop x y.1 hxy).2.2 hzUy hzVy
    · have hX_inf : ℵ₀ ≤ #X := Cardinal.aleph0_le_mk X
      have hidx_le : #idx ≤ #X := by
        have h1 : #(X × X) = #X := by
          rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self hX_inf]
        have h2 : #(X × ℕ) = #X := by
          rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_nat, Cardinal.lift_aleph0]
          exact Cardinal.mul_eq_left hX_inf hX_inf Cardinal.aleph0_ne_zero
        show #((X × X) ⊕ (X × X) ⊕ (X × ℕ)) ≤ #X
        rw [Cardinal.mk_sum, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.lift_id, h1, h2]
        rw [Cardinal.add_eq_self hX_inf, Cardinal.add_eq_self hX_inf]
      have hidx_inf : Infinite idx :=
        Infinite.of_injective (fun x : X => Sum.inl (x, x)) (fun _ _ h => by cases h; rfl)
      have hfin_le : #(Finset idx) ≤ #X := by
        rw [Cardinal.mk_finset_of_infinite]
        exact hidx_le
      exact Cardinal.mk_range_le.trans hfin_le

end OMA.P_mo_463090

theorem OMA.solution : type_of% @OMA.S_mo_463090.main :=
  ⟨OMA.P_mo_463090.metric_pointCountableType,
   OMA.P_mo_463090.locallyCompact_pointCountableType,
   OMA.P_mo_463090.weightLeCard_of_pointCountableType⟩
