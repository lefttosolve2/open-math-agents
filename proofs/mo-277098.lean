import OMAStatements.S_mo_277098
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open Set Topology

namespace OMA.S_mo_277098

@[simp] theorem zero_joinLength (t : I) : joinLength 0 t = t := by
  apply Subtype.ext
  simp [joinLength]

@[simp] theorem one_joinLength (t : I) : joinLength 1 t = 1 := by
  apply Subtype.ext
  simp [joinLength]

theorem joinLength_assoc (r s t : I) :
    joinLength r (joinLength s t) = joinLength (joinLength r s) t := by
  apply Subtype.ext
  simp only [joinLength]
  ring

theorem continuous_joinLength : Continuous (fun p : I × I ↦ joinLength p.1 p.2) := by
  apply Continuous.subtype_mk
  fun_prop

theorem StrictAction.binary_left_unit {X : Type} [TopologicalSpace X] (a : StrictAction X) (x : X) :
    a.eval (binaryTree (a.eval (.node .empty)) x) = x := by
  let rest : Forest I X := .cons 0 (.input x) .empty
  have hcut := a.cut_one .hole .empty rest .empty
  have hprune := a.prune_nullary .hole .empty rest 1
  have hlength := a.forget_external .hole .empty rest 0 1 (a.eval (.node .empty))
  change a.eval (AtEdge .empty 0 (.input (a.eval (.node .empty))) rest) = x
  rw [show ∀ t, Context.fill .hole t = t from fun _ ↦ rfl] at hcut hprune hlength
  rw [hlength, ← hcut, hprune]
  change a.eval (UnitVertex 0 (.input x)) = x
  rw [a.remove_root_unit, a.eval_input]

theorem StrictAction.binary_right_unit {X : Type} [TopologicalSpace X] (a : StrictAction X) (x : X) :
    a.eval (binaryTree x (a.eval (.node .empty))) = x := by
  let left : Forest I X := .cons 0 (.input x) .empty
  have hcut := a.cut_one .hole left .empty .empty
  have hprune := a.prune_nullary .hole left .empty 1
  have hlength := a.forget_external .hole left .empty 0 1 (a.eval (.node .empty))
  change a.eval (AtEdge left 0 (.input (a.eval (.node .empty))) .empty) = x
  rw [show ∀ t, Context.fill .hole t = t from fun _ ↦ rfl] at hcut hprune hlength
  rw [hlength, ← hcut, hprune]
  change a.eval (UnitVertex 0 (.input x)) = x
  rw [a.remove_root_unit, a.eval_input]

theorem StrictAction.continuous_binary {X : Type} [TopologicalSpace X]
    [CompactlyGeneratedSpace (X × X)] (a : StrictAction X) :
    Continuous (fun p : X × X ↦ a.eval (binaryTree p.1 p.2)) := by
  apply continuous_from_compactlyGeneratedSpace
  intro Y _ _ _ g hg
  let x : C(Y, X) := ⟨fun y ↦ (g y).1, continuous_fst.comp hg⟩
  let y : C(Y, X) := ⟨fun y ↦ (g y).2, continuous_snd.comp hg⟩
  exact a.continuous_eval (.node (.cons (ContinuousMap.const Y 0) (.input x)
    (.cons (ContinuousMap.const Y 0) (.input y) .empty)))



theorem noUnitOfObstruction {P : Type*} [Preorder P]
    (obstruction : ∀ e : P,
      (∃ a b, e ≤ a ∧ e ≤ b ∧ ¬ ∃ c, a ≤ c ∧ b ≤ c) ∨
      (∃ a b, a ≤ e ∧ b ≤ e ∧ ¬ ∃ c, c ≤ a ∧ c ≤ b))
    (m : P × P → P) (hm : Monotone m) (e : P)
    (leftUnit : ∀ x, m (e, x) = x) (rightUnit : ∀ x, m (x, e) = x) : False := by
  rcases obstruction e with ⟨a, b, ha, hb, hab⟩ | ⟨a, b, ha, hb, hab⟩
  · apply hab
    refine ⟨m (a, b), ?_, ?_⟩
    · simpa only [rightUnit] using hm (show (a, e) ≤ (a, b) from ⟨le_rfl, hb⟩)
    · simpa only [leftUnit] using hm (show (e, b) ≤ (a, b) from ⟨ha, le_rfl⟩)
  · apply hab
    refine ⟨m (a, b), ?_, ?_⟩
    · simpa only [rightUnit] using hm (show (a, b) ≤ (a, e) from ⟨le_rfl, hb⟩)
    · simpa only [leftUnit] using hm (show (a, b) ≤ (e, b) from ⟨ha, le_rfl⟩)

abbrev Face := {s : Finset (Fin 4) // s.Nonempty ∧ ¬ (1 ∈ s ∧ 2 ∈ s ∧ 3 ∈ s)}

def apex : Face := ⟨{0}, by decide⟩

def addApex (x : Face) : Face := ⟨insert 0 x.val, by
  constructor
  · exact ⟨0, Finset.mem_insert_self _ _⟩
  · simpa using x.property.2⟩

theorem addApex_mono : Monotone addApex := fun _ _ h ↦ Finset.insert_subset_insert _ h

theorem le_addApex (x : Face) : x ≤ addApex x := Finset.subset_insert _ _

theorem apex_le_addApex (x : Face) : apex ≤ addApex x :=
  Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)

@[simp] theorem addApex_idem (x : Face) : addApex (addApex x) = addApex x :=
  Subtype.ext (Finset.insert_idem _ _)

@[simp] theorem addApex_apex : addApex apex = apex := by
  apply Subtype.ext
  change insert 0 ({0} : Finset (Fin 4)) = {0}
  simp

def point (i : Fin 4) : Face := ⟨{i}, ⟨Finset.singleton_nonempty _, by
  simp only [Finset.mem_singleton]
  rintro ⟨h, h', _⟩
  exact (by decide : (1 : Fin 4) ≠ 2) (h.trans h'.symm)⟩⟩

def facet (i : Fin 4) (hi : i ≠ 0) : Face := ⟨Finset.univ.erase i, by
  constructor
  · exact ⟨0, Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩⟩
  · have h : i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp_all
    rintro ⟨h1, h2, h3⟩
    rcases h with rfl | rfl | rfl
    · exact (Finset.mem_erase.mp h1).1 rfl
    · exact (Finset.mem_erase.mp h2).1 rfl
    · exact (Finset.mem_erase.mp h3).1 rfl⟩

theorem no_common_upper_facet {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    ¬ ∃ c : Face, facet i hi ≤ c ∧ facet j hj ≤ c := by
  rintro ⟨c, hc, hc'⟩
  have h (k : Fin 4) : k ∈ c.val := by
    by_cases hk : k = i
    · exact hc' (Finset.mem_erase.mpr ⟨hk.trans_ne hij, Finset.mem_univ _⟩)
    · exact hc (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
  exact c.property.2 ⟨h 1, h 2, h 3⟩

theorem face_obstruction (e : Face) :
    (∃ a b : Face, e ≤ a ∧ e ≤ b ∧ ¬ ∃ c : Face, a ≤ c ∧ b ≤ c) ∨
    (∃ a b : Face, a ≤ e ∧ b ≤ e ∧ ¬ ∃ c : Face, c ≤ a ∧ c ≤ b) := by
  obtain ⟨i, hi⟩ := e.property.1
  by_cases hs : e.val = {i}
  · left
    obtain ⟨j, k, hj, hk, hji, hki, hjk⟩ :
        ∃ j k : Fin 4, j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      fin_cases i <;> decide
    refine ⟨facet j hj, facet k hk, ?_, ?_, no_common_upper_facet hj hk hjk⟩
    · change e.val ⊆ Finset.univ.erase j
      rw [hs, Finset.singleton_subset_iff]
      exact Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
    · change e.val ⊆ Finset.univ.erase k
      rw [hs, Finset.singleton_subset_iff]
      exact Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩
  · right
    have hex : ∃ j ∈ e.val, j ≠ i := by
      by_contra! he
      apply hs
      exact Finset.Subset.antisymm (fun x hx ↦ Finset.mem_singleton.mpr (he x hx))
        (Finset.singleton_subset_iff.mpr hi)
    obtain ⟨j, hj, hji⟩ := hex
    refine ⟨point i, point j, Finset.singleton_subset_iff.mpr hi,
      Finset.singleton_subset_iff.mpr hj, ?_⟩
    rintro ⟨c, hc, hc'⟩
    obtain ⟨k, hk⟩ := c.property.1
    exact hji ((Finset.mem_singleton.mp (hc' hk)).symm.trans (Finset.mem_singleton.mp (hc hk)))

theorem no_continuous_strict_unit (e : WithUpperSet Face)
    (m : WithUpperSet Face × WithUpperSet Face → WithUpperSet Face) (hm : Continuous m)
    (leftUnit : ∀ x, m (e, x) = x) (rightUnit : ∀ x, m (x, e) = x) : False := by
  apply noUnitOfObstruction face_obstruction m _ e leftUnit rightUnit
  intro a b hab
  exact (IsUpperSet.specializes_iff_le (α := WithUpperSet Face)).mp
    ((Specializes.prod ((IsUpperSet.specializes_iff_le (α := WithUpperSet Face)).mpr hab.1)
      ((IsUpperSet.specializes_iff_le (α := WithUpperSet Face)).mpr hab.2)).map hm)

abbrev X := WithUpperSet Face

def origin : X := apex
def extend (x : X) : X := addApex x

@[simp] theorem extend_extend (x : X) : extend (extend x) = extend x := addApex_idem x
@[simp] theorem extend_origin : extend origin = origin := addApex_apex

noncomputable def contraction (t : ℝ) (x : X) : X :=
  if (2 : ℝ) / 3 ≤ t then origin else if (1 : ℝ) / 3 < t then extend x else x

theorem contraction_max (s t : ℝ) (x : X) :
    contraction (max s t) x = contraction s (contraction t x) := by
  by_cases hs : (2 : ℝ) / 3 ≤ s
  · simp [contraction, hs]
  by_cases ht : (2 : ℝ) / 3 ≤ t
  · simp [contraction, hs, ht]
  by_cases hs' : (3 : ℝ)⁻¹ < s <;> by_cases ht' : (3 : ℝ)⁻¹ < t <;>
    simp [contraction, hs, ht, hs', ht']

@[simp] theorem contraction_zero (x : X) : contraction 0 x = x := by
  have h₁ : ¬ (2 : ℝ) / 3 ≤ 0 := by norm_num
  simp [contraction, h₁]

@[simp] theorem contraction_one (x : X) : contraction 1 x = origin := by
  have h : (2 : ℝ) / 3 ≤ 1 := by norm_num
  simp [contraction, h]

@[simp] theorem contraction_origin (t : ℝ) : contraction t origin = origin := by
  simp [contraction]

theorem continuous_contraction : Continuous (fun p : ℝ × X ↦ contraction p.1 p.2) := by
  have hg : Continuous (fun p : ℝ × X ↦ extend p.2) :=
    ((IsUpperSet.monotone_iff_continuous (α := X) (β := X)).mp (show Monotone extend from
      addApex_mono)).comp continuous_snd
  let s : Set (ℝ × X) := {p | (1 : ℝ) / 3 < p.1}
  let u : Set (ℝ × X) := {p | p.1 < (2 : ℝ) / 3}
  have hs : IsOpen s := isOpen_lt continuous_const continuous_fst
  have hu : IsOpen u := isOpen_lt continuous_fst continuous_const
  have h₁ : Continuous (s.piecewise (fun p ↦ extend p.2) Prod.snd) :=
    hs.continuous_piecewise_of_specializes hg continuous_snd fun p ↦
      (IsUpperSet.specializes_iff_le (α := X)).mpr (le_addApex p.2)
  have h₀ : Continuous (u.piecewise (fun p ↦ extend p.2) (fun _ ↦ origin)) :=
    hu.continuous_piecewise_of_specializes hg continuous_const fun p ↦
      (IsUpperSet.specializes_iff_le (α := X)).mpr (apex_le_addApex p.2)
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ u
  · apply h₁.continuousAt.congr_of_eventuallyEq
    filter_upwards [hu.mem_nhds hp] with q hq
    have hq' : ¬ (2 : ℝ) / 3 ≤ q.1 := not_le.mpr hq
    simp [s, Set.piecewise, contraction, hq']
  · have hp' : p ∈ s := by
      change ¬ p.1 < (2 : ℝ) / 3 at hp
      change (1 : ℝ) / 3 < p.1
      linarith [le_of_not_gt hp]
    apply h₀.continuousAt.congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds hp'] with q hq
    have hq' : (3 : ℝ)⁻¹ < q.1 := by simpa [s] using hq
    by_cases h : q.1 < (2 : ℝ) / 3
    · simp [u, Set.piecewise, contraction, h, not_le.mpr h, hq']
    · simp [u, Set.piecewise, contraction, h, le_of_not_gt h]


inductive Summary
  | empty : I → Summary
  | single : X → Summary
  | multiple

noncomputable def Summary.merge : Summary → Summary → Summary
  | .empty s, .empty t => .empty (max s t)
  | .empty s, .single x => .single (contraction s.val x)
  | .single x, .empty t => .single (contraction t.val x)
  | _, _ => .multiple

noncomputable def Summary.attach (s : I) : Summary → Summary
  | .empty t => .empty (joinLength s t)
  | a => a

def Summary.output : Summary → X
  | .single x => x
  | _ => origin

theorem Summary.merge_assoc (a b c : Summary) :
    (a.merge b).merge c = a.merge (b.merge c) := by
  cases a <;> cases b <;> cases c <;>
    simp [merge, ← contraction_max, max_left_comm, max_comm]

@[simp] theorem Summary.merge_empty_zero (a : Summary) : a.merge (.empty 0) = a := by
  cases a with
  | empty t => simp [merge]
  | single x => simp [merge]
  | multiple => rfl

@[simp] theorem Summary.attach_zero (a : Summary) : a.attach 0 = a := by
  cases a <;> simp [attach]

theorem Summary.attach_attach (a : Summary) (s t : I) :
    (a.attach t).attach s = a.attach (joinLength s t) := by
  cases a <;> simp [attach, joinLength_assoc]

@[simp] theorem Summary.output_attach (a : Summary) (s : I) :
    (a.attach s).output = a.output := by
  cases a <;> rfl

def Summary.IsConstant : Summary → Prop
  | .empty t => t = 1
  | .single x => x = origin
  | .multiple => True

theorem Summary.IsConstant.output {a : Summary} (h : a.IsConstant) : a.output = origin := by
  cases a <;> simp_all [Summary.IsConstant, Summary.output]

theorem Summary.IsConstant.attach {a : Summary} (h : a.IsConstant) (s : I) :
    (a.attach s).IsConstant := by
  cases a <;> simp_all [Summary.attach, Summary.IsConstant]
  apply Subtype.ext
  simp [joinLength]

theorem Summary.IsConstant.merge_right {a : Summary} (h : a.IsConstant) (b : Summary) :
    (a.merge b).IsConstant := by
  cases a <;> cases b <;> simp_all [Summary.merge, Summary.IsConstant, ← Subtype.coe_le_coe]
  rename_i _ t
  exact (show (t : I).val ∈ Set.Icc (0 : ℝ) 1 from t.property).2

theorem Summary.merge_comm (a b : Summary) : a.merge b = b.merge a := by
  cases a <;> cases b <;> simp [merge, max_comm]

def Summary.Equivalent (a b : Summary) : Prop := a = b ∨ a.IsConstant ∧ b.IsConstant

theorem Summary.Equivalent.attach {a b : Summary} (h : a.Equivalent b) (s : I) :
    (a.attach s).Equivalent (b.attach s) := by
  rcases h with rfl | ⟨ha, hb⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨ha.attach s, hb.attach s⟩

theorem Summary.Equivalent.merge_right {a b : Summary} (h : a.Equivalent b) (x : Summary) :
    (a.merge x).Equivalent (b.merge x) := by
  rcases h with rfl | ⟨ha, hb⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨ha.merge_right x, hb.merge_right x⟩

theorem Summary.Equivalent.merge_left {a b : Summary} (h : a.Equivalent b) (x : Summary) :
    (x.merge a).Equivalent (x.merge b) := by
  simpa only [x.merge_comm a, x.merge_comm b] using h.merge_right x

theorem Summary.Equivalent.output {a b : Summary} (h : a.Equivalent b) :
    a.output = b.output := by
  rcases h with rfl | ⟨ha, hb⟩
  · rfl
  · exact ha.output.trans hb.output.symm

theorem Summary.cut_one (a : Summary) : (a.attach 1).Equivalent (.single a.output) := by
  cases a with
  | empty t => exact Or.inr ⟨by simp [attach, IsConstant], rfl⟩
  | single x => exact Or.inl rfl
  | multiple => exact Or.inr ⟨trivial, rfl⟩

mutual
noncomputable def treeSummary : Tree I X → Summary
  | .input x => .single x
  | .node ts => forestSummary ts
noncomputable def forestSummary : Forest I X → Summary
  | .empty => .empty 0
  | .cons s t ts => ((treeSummary t).attach s).merge (forestSummary ts)
end

@[simp] theorem forestSummary_append (left right : Forest I X) :
    forestSummary (left ++ right) = (forestSummary left).merge (forestSummary right) := by
  cases left with
  | empty =>
    rw [Summary.merge_comm]
    exact (Summary.merge_empty_zero _).symm
  | cons s t ts =>
    change forestSummary (.cons s t (ts ++ right)) = _
    simp only [forestSummary, forestSummary_append ts right, Summary.merge_assoc]
termination_by sizeOf left

theorem context_preserves {t u : Tree I X} (h : (treeSummary t).Equivalent (treeSummary u))
    (c : Context I X) : (treeSummary (c.fill t)).Equivalent (treeSummary (c.fill u)) := by
  induction c with
  | hole => exact h
  | node left r inner right ih =>
    simpa only [Context.fill, treeSummary, forestSummary_append, forestSummary] using
      ((ih.attach r).merge_right (forestSummary right)).merge_left (forestSummary left)

noncomputable def operation (t : Tree I X) : X := (treeSummary t).output

inductive ContinuousSummary {Y : Type} [TopologicalSpace Y] : (Y → Summary) → Prop
  | empty {f : Y → I} (hf : Continuous f) : ContinuousSummary fun y ↦ .empty (f y)
  | single {f : Y → X} (hf : Continuous f) : ContinuousSummary fun y ↦ .single (f y)
  | multiple : ContinuousSummary fun _ ↦ .multiple

theorem ContinuousSummary.attach {Y : Type} [TopologicalSpace Y] {f : Y → Summary}
    {s : Y → I} (hf : ContinuousSummary f) (hs : Continuous s) :
    ContinuousSummary (fun y ↦ (f y).attach (s y)) := by
  cases hf with
  | empty ht => exact .empty (continuous_joinLength.comp (hs.prodMk ht))
  | single hx => exact .single hx
  | multiple => exact .multiple

theorem ContinuousSummary.merge {Y : Type} [TopologicalSpace Y] {f g : Y → Summary}
    (hf : ContinuousSummary f) (hg : ContinuousSummary g) :
    ContinuousSummary (fun y ↦ (f y).merge (g y)) := by
  cases hf with
  | empty hs =>
    cases hg with
    | empty ht => exact .empty (hs.max ht)
    | single hx => exact .single (continuous_contraction.comp ((continuous_subtype_val.comp hs).prodMk hx))
    | multiple => exact .multiple
  | single hx =>
    cases hg with
    | empty ht => exact .single (continuous_contraction.comp ((continuous_subtype_val.comp ht).prodMk hx))
    | single _ => exact .multiple
    | multiple => exact .multiple
  | multiple => cases hg <;> exact .multiple

theorem ContinuousSummary.output {Y : Type} [TopologicalSpace Y] {f : Y → Summary}
    (hf : ContinuousSummary f) : Continuous (fun y ↦ (f y).output) := by
  cases hf with
  | empty _ => exact continuous_const
  | single hx => exact hx
  | multiple => exact continuous_const

mutual
theorem continuousTree {Y : Type} [TopologicalSpace Y] (t : Tree C(Y, I) C(Y, X)) :
    ContinuousSummary (fun y ↦ treeSummary (t.map (· y) (· y))) := by
  cases t with
  | input v => exact .single v.continuous
  | node ts => exact continuousForest ts
theorem continuousForest {Y : Type} [TopologicalSpace Y] (ts : Forest C(Y, I) C(Y, X)) :
    ContinuousSummary (fun y ↦ forestSummary (ts.map (· y) (· y))) := by
  cases ts with
  | empty => exact .empty continuous_const
  | cons l t rest => exact ((continuousTree t).attach l.continuous).merge (continuousForest rest)
end

noncomputable def wuAction : Action X joinLength where
  eval := operation
  eval_input _ := rfl
  continuous_eval t := (continuousTree t).output
  forget_external c a b s t x := by
    apply Summary.Equivalent.output (context_preserves ?_ c)
    apply Or.inl
    simp only [AtEdge, treeSummary, forestSummary_append, forestSummary, Summary.attach]
  contract_zero c a t b := by
    apply Summary.Equivalent.output (context_preserves ?_ c)
    apply Or.inl
    simp only [AtEdge, treeSummary, forestSummary_append, forestSummary,
      Summary.attach_zero, Summary.merge_assoc]
  remove_root_unit s t := by
    simp only [operation, treeSummary, forestSummary, Summary.merge_empty_zero,
      Summary.output_attach]
  remove_inner_unit c a b s t child := by
    apply Summary.Equivalent.output (context_preserves ?_ c)
    apply Or.inl
    simp only [AtEdge, UnitVertex, treeSummary, forestSummary_append, forestSummary,
      Summary.merge_empty_zero, Summary.attach_attach]
  cut_one c a b t := by
    apply Summary.Equivalent.output (context_preserves ?_ c)
    simpa only [AtEdge, treeSummary, forestSummary_append, forestSummary, Summary.attach, operation] using
      (((treeSummary (.node t)).cut_one.merge_right (forestSummary b)).merge_left (forestSummary a))

end OMA.S_mo_277098

open OMA.S_mo_277098

theorem OMA.solution : type_of% @OMA.S_mo_277098.main := by
  refine ⟨X, inferInstance, inferInstance, ⟨wuAction⟩, ?_⟩
  rintro ⟨a⟩
  exact no_continuous_strict_unit _ _ a.continuous_binary a.binary_left_unit a.binary_right_unit
