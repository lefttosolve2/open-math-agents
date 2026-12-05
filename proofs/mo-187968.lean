import OMAStatements.S_mo_187968
import Mathlib

/-!
# A compact counterexample to MathOverflow 187968

In a product of cylinders, allow at most one coordinate outside its finite marked set.
The vertices acquire an intrinsic description from adjoining totally disconnected slices.
Cylinder components meet the vertices in distinct cardinalities, so homeomorphisms act
on a separating family of finite coordinate quotients. The order-two element of the
Prüfer group acts trivially on those quotients. Rotation of any one cylinder gives the
required free action of the cyclic group corresponding to its marks.

Source: https://mathoverflow.net/questions/187968
-/


namespace PruferCounterexample

open OMA.S_mo_187968

private lemma double_half_circle :
    (2 : ℕ) • ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  rw [← AddCircle.coe_nsmul]
  norm_num [nsmul_eq_mul]

noncomputable def half : Prufer2 :=
  ⟨((1 / 2 : ℝ) : AddCircle (1 : ℝ)), ⟨1, by simpa using double_half_circle⟩⟩

lemma half_ne_zero : half ≠ 0 := by
  intro h
  have h' := congrArg (fun a : Prufer2 => (a : AddCircle (1 : ℝ))) h
  change ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 at h'
  exact (by norm_num : (1 / 2 : ℝ) ≠ 0)
    ((AddCircle.coe_eq_zero_iff_of_mem_Ico (by constructor <;> norm_num)).mp h')

lemma two_smul_half : (2 : ℕ) • half = 0 :=
  Subtype.ext double_half_circle

lemma divide_by_two_power (k : ℕ) (x : Prufer2) : ∃ y : Prufer2, (2 ^ k : ℕ) • y = x := by
  have hn : ((2 ^ k : ℕ) : ℤ) ≠ 0 := by positivity
  obtain ⟨z, hz⟩ := DivisibleBy.surjective_smul (A := AddCircle (1 : ℝ)) ℤ hn
    (x : AddCircle (1 : ℝ))
  change ((2 ^ k : ℕ) : ℤ) • z = (x : AddCircle (1 : ℝ)) at hz
  rw [natCast_zsmul] at hz
  obtain ⟨a, ha⟩ := x.property
  refine ⟨⟨z, ⟨a + k, ?_⟩⟩, Subtype.ext hz⟩
  rw [pow_add, mul_smul, hz, ha]

/-- The same nonzero element lies in the kernel of every map to a finite group,
including nonabelian finite permutation groups. -/
theorem finite_quotient_kills_half {H : Type*} [AddGroup H] [Fintype H]
    (f : Prufer2 →+ H) : f half = 0 := by
  obtain ⟨k, m, hm, hc⟩ := Nat.exists_eq_two_pow_mul_odd (Fintype.card_ne_zero (α := H))
  obtain ⟨y, hy⟩ := divide_by_two_power k half
  have h : Fintype.card H • f y = 0 := card_nsmul_eq_zero
  rw [hc, Nat.mul_comm, mul_smul, ← map_nsmul, hy] at h
  obtain ⟨a, rfl⟩ := hm
  simpa [add_nsmul, Nat.mul_comm 2 a, mul_smul, ← map_nsmul, two_smul_half] using h

theorem fixed_on_finite_type {B : Type*} [Fintype B] [AddAction Prufer2 B] (b : B) :
    half +ᵥ b = b := by
  classical
  have h := finite_quotient_kills_half (AddAction.toPermHom Prufer2 B)
  exact congrArg (fun e : Additive (Equiv.Perm B) => e.toMul b) h

/-- A fiber-preserving action descends to the finite set of fibers, so the
order-two element fixes the coordinate of every point. -/
theorem fixes_finite_coordinate {V B : Type*} [AddAction Prufer2 V] [Fintype B]
    (p : V → B) (surj : Function.Surjective p)
    (pres : ∀ (g : Prufer2) (v w : V), p v = p w → p (g +ᵥ v) = p (g +ᵥ w))
    (v : V) : p (half +ᵥ v) = p v := by
  classical
  letI : VAdd Prufer2 B := ⟨fun g b => p (g +ᵥ (surj b).choose)⟩
  have equivariant (g : Prufer2) (x : V) : p (g +ᵥ x) = g +ᵥ p x :=
    pres g x _ (surj (p x)).choose_spec.symm
  letI : AddAction Prufer2 B := surj.addAction p equivariant
  exact (equivariant half v).trans (fixed_on_finite_type (p v))

/-- Every point is fixed by the same specified nonzero element whenever the
finite invariant quotient relations separate points. -/
theorem fixes_points_of_separating_coordinates {V J : Type*} [AddAction Prufer2 V]
    (B : J → Type*) [∀ j, Fintype (B j)] (p : ∀ j, V → B j)
    (surj : ∀ j, Function.Surjective (p j))
    (pres : ∀ j (g : Prufer2) (v w : V), p j v = p j w → p j (g +ᵥ v) = p j (g +ᵥ w))
    (separates : ∀ v w : V, (∀ j, p j v = p j w) → v = w)
    (v : V) : half +ᵥ v = v :=
  separates _ _ fun j => fixes_finite_coordinate (p j) (surj j) (pres j) v

end PruferCounterexample


namespace PruferCounterexample

open Filter Topology

/-- Finite-coordinate changes generate a dense subset of each relation
expressing agreement at one coordinate. -/
theorem coordinate_of_single_change (B : ℕ → Type*) [∀ i, TopologicalSpace (B i)]
    [∀ i, T2Space (B i)] (f : (∀ i, B i) → (∀ i, B i)) (hf : Continuous f)
    (single : ∀ k (x y : ∀ i, B i), (∀ i, i ≠ k → x i = y i) →
      ∀ i, i ≠ k → f x i = f y i) {v w : ∀ i, B i} (j : ℕ) (hj : v j = w j) :
    f v j = f w j := by
  let u (n i : ℕ) : B i := if i < n then w i else v i
  have hoff (n i : ℕ) (hi : i ≠ n) : u (n + 1) i = u n i := by
    have he : i < n + 1 ↔ i < n := by omega
    simp [u, he]
  have val (n : ℕ) : f (u n) j = f v j := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      refine Eq.trans ?_ ih
      by_cases hn : n = j
      · subst n
        have e : u (j + 1) = u j := by
          funext i
          by_cases hi : i = j
          · subst i; simp [u, hj]
          · exact hoff j i hi
        rw [e]
      · exact single n _ _ (hoff n) j (Ne.symm hn)
  have hlim : Tendsto u atTop (𝓝 w) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [u, hn]
  have hval : Tendsto (fun n : ℕ => f (u n) j) atTop (𝓝 (f w j)) :=
    ((continuous_apply j).comp hf).continuousAt.tendsto.comp hlim
  rw [show (fun n : ℕ => f (u n) j) = (fun _ => f v j) from funext val] at hval
  exact tendsto_nhds_unique tendsto_const_nhds hval

end PruferCounterexample

namespace PruferCounterexample.Model

open Set Filter Topology

abbrev Tag := ℕ → Bool

def zeroTag : Tag := fun _ => false

variable {L : Type} (A : ℕ → Set L)

def Marked (x : ℕ → L) : Prop := ∀ i, x i ∈ A i

def AtMostOne (x : ℕ → L) : Prop := ∀ i j, x i ∉ A i → x j ∉ A j → i = j

def ambientSet : Set ((ℕ → L) × Tag) :=
  {x | AtMostOne A x.1 ∧ (x.2 = zeroTag ∨ Marked A x.1)}

abbrev Space := ambientSet A

abbrev Vertex := ∀ i, A i

def vertex (v : Vertex A) : Space A :=
  ⟨(fun i => (v i : L), zeroTag), ⟨fun i _ hi _ => (hi (v i).property).elim, Or.inl rfl⟩⟩

def vertexAt (v : Vertex A) (t : Tag) : Space A :=
  ⟨(fun i => (v i : L), t), ⟨fun i _ hi _ => (hi (v i).property).elim,
    Or.inr fun i => (v i).property⟩⟩

def pointAt (j : ℕ) (v : Vertex A) (z : L) : Space A :=
  ⟨(Function.update (fun i => (v i : L)) j z, zeroTag), by
    refine ⟨?_, Or.inl rfl⟩
    intro a b ha hb
    have eq (i : ℕ) (hi : Function.update (fun k => (v k : L)) j z i ∉ A i) : i = j := by
      by_contra hn
      exact hi (by simpa [Function.update_of_ne hn] using (v i).property)
    exact (eq a ha).trans (eq b hb).symm⟩

def dummy : Set (Space A) := {x | x.val.2 ≠ zeroTag}

def allMarked : Set (Space A) := {x | Marked A x.val.1}

def vertexSet : Set (Space A) := {x | x.val.2 = zeroTag ∧ Marked A x.val.1}

def sheet (j : ℕ) (v : Vertex A) : Set (Space A) := pointAt A j v '' (A j)ᶜ

def fullSheet (j : ℕ) (v : Vertex A) : Set (Space A) := range (pointAt A j v)

variable [TopologicalSpace L]

lemma continuous_vertexAt (v : Vertex A) : Continuous (vertexAt A v) :=
  (continuous_const.prodMk continuous_id).subtype_mk _

lemma continuous_vertex : Continuous (vertex A) :=
  ((continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)).prodMk
    continuous_const).subtype_mk _

lemma continuous_pointAt (j : ℕ) (v : Vertex A) : Continuous (pointAt A j v) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk _ continuous_const
  apply continuous_pi
  intro i
  by_cases hi : i = j
  · subst i
    simp only [Function.update_self]
    fun_prop
  · simp [Function.update_of_ne hi, continuous_const]

lemma continuous_coord (i : ℕ) : Continuous (fun x : Space A => x.val.1 i) :=
  (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)

lemma continuous_tag : Continuous (fun x : Space A => x.val.2) :=
  continuous_snd.comp continuous_subtype_val

lemma isClosed_marked (hc : ∀ i, IsClosed (A i)) :
    IsClosed {x : ℕ → L | Marked A x} := by
  rw [show {x : ℕ → L | Marked A x} = ⋂ i, (fun x => x i) ⁻¹' A i by
    ext; simp [Marked]]
  exact isClosed_iInter fun i => (hc i).preimage (continuous_apply i)

lemma isClosed_atMostOne (hc : ∀ i, IsClosed (A i)) :
    IsClosed {x : ℕ → L | AtMostOne A x} := by
  have e : {x : ℕ → L | AtMostOne A x} =
      ⋂ i, ⋂ j, {x | i = j ∨ x i ∈ A i ∨ x j ∈ A j} := by
    ext x
    simp only [AtMostOne, mem_setOf_eq, mem_iInter]
    grind
  rw [e]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  by_cases h : i = j
  · simp [h]
  · simpa [h, Set.ofPred_or, Set.preimage] using
      ((hc i).preimage (continuous_apply i)).union ((hc j).preimage (continuous_apply j))

lemma isClosed_ambient (hc : ∀ i, IsClosed (A i)) : IsClosed (ambientSet A) :=
  ((isClosed_atMostOne A hc).preimage continuous_fst).inter
    ((isClosed_singleton.preimage continuous_snd).union
      ((isClosed_marked A hc).preimage continuous_fst))

lemma compactSpace_model [CompactSpace L] (hc : ∀ i, IsClosed (A i)) : CompactSpace (Space A) :=
  isCompact_iff_compactSpace.mp (isClosed_ambient A hc).isCompact

lemma isClosed_allMarked (hc : ∀ i, IsClosed (A i)) : IsClosed (allMarked A) :=
  (isClosed_marked A hc).preimage (continuous_fst.comp continuous_subtype_val)

lemma mem_fullSheet_iff {j : ℕ} {v : Vertex A} {x : Space A} :
    x ∈ fullSheet A j v ↔ x.val.2 = zeroTag ∧ ∀ i, i ≠ j → x.val.1 i = (v i : L) := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨rfl, fun i hi => by simp [pointAt, Function.update_of_ne hi]⟩
  · rintro ⟨ht, hx⟩
    refine ⟨x.val.1 j, Subtype.ext (Prod.ext ?_ ht.symm)⟩
    funext i
    by_cases hi : i = j
    · subst i; simp [pointAt]
    · simp [pointAt, Function.update_of_ne hi, hx i hi]

lemma mem_sheet_iff {j : ℕ} {v : Vertex A} {x : Space A} :
    x ∈ sheet A j v ↔ x ∈ fullSheet A j v ∧ x.val.1 j ∉ A j := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, rfl⟩, by simpa [pointAt] using hz⟩
  · rintro ⟨⟨z, rfl⟩, hz⟩
    exact ⟨z, by simpa [pointAt] using hz, rfl⟩

lemma isClosed_fullSheet [T2Space L] (j : ℕ) (v : Vertex A) : IsClosed (fullSheet A j v) := by
  rw [show fullSheet A j v = ((fun x : Space A => x.val.2) ⁻¹' {zeroTag}) ∩
      ⋂ (i : ℕ) (_ : i ≠ j), (fun x : Space A => x.val.1 i) ⁻¹' {(v i : L)} by
    ext x; simp [mem_fullSheet_iff]]
  exact (isClosed_singleton.preimage (continuous_tag A)).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_singleton.preimage (continuous_coord A i))

lemma closure_sheet [T2Space L] (j : ℕ) (v : Vertex A) (hd : Dense (A j)ᶜ) :
    closure (sheet A j v) = fullSheet A j v := by
  apply Subset.antisymm (closure_minimal (fun _ h => (mem_sheet_iff A).mp h |>.1)
    (isClosed_fullSheet A j v))
  rintro _ ⟨z, rfl⟩
  exact map_mem_closure (continuous_pointAt A j v) (hd z) (fun _ h => ⟨_, h, rfl⟩)

end PruferCounterexample.Model

namespace PruferCounterexample.Model

open Set Filter Topology

variable {L : Type} [TopologicalSpace L] (A : ℕ → Set L)

def solitary {T : Type*} [TopologicalSpace T] (x : T) : Prop :=
  ∀ s : Set T, IsPreconnected s → x ∈ s → s.Subsingleton

lemma solitary_map {T : Type*} [TopologicalSpace T] (e : T ≃ₜ T) {x : T}
    (h : solitary x) : solitary (e x) := by
  intro s hs hx y hy z hz
  apply e.symm.injective
  exact h (e.symm '' s) (hs.image e.symm e.symm.continuous.continuousOn)
    ⟨e x, hx, e.symm_apply_apply x⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩

lemma exists_sheet_of_unmarked (hn : ∀ i, (A i).Nonempty) {x : Space A}
    (hx : x ∉ allMarked A) : ∃ j v, x ∈ sheet A j v := by
  classical
  obtain ⟨j, hj⟩ : ∃ i, x.val.1 i ∉ A i := not_forall.mp hx
  let v : Vertex A := fun i =>
    if h : x.val.1 i ∈ A i then ⟨_, h⟩ else ⟨(hn i).choose, (hn i).choose_spec⟩
  refine ⟨j, v, (mem_sheet_iff A).mpr ⟨(mem_fullSheet_iff A).mpr ⟨x.property.2.resolve_right hx, ?_⟩,
    hj⟩⟩
  intro i hi
  have hm : x.val.1 i ∈ A i := by
    by_contra hn'
    exact hi (x.property.1 i j hn' hj)
  simp [v, hm]

lemma exists_fullSheet_at_zero (hn : ∀ i, (A i).Nonempty) {x : Space A}
    (hx : x.val.2 = zeroTag) : ∃ j v, x ∈ fullSheet A j v := by
  classical
  by_cases hm : x ∈ allMarked A
  · exact ⟨0, fun i => ⟨x.val.1 i, hm i⟩, (mem_fullSheet_iff A).mpr ⟨hx, fun _ _ => rfl⟩⟩
  · obtain ⟨j, v, hv⟩ := exists_sheet_of_unmarked A hn hm
    exact ⟨j, v, ((mem_sheet_iff A).mp hv).1⟩

lemma pointAt_injective (j : ℕ) (v : Vertex A) : Function.Injective (pointAt A j v) := by
  intro x y h
  simpa [pointAt] using congrArg (fun z : Space A => z.val.1 j) h

lemma dummy_iff_solitary [T2Space L] [PreconnectedSpace L] [Nontrivial L]
    (hf : ∀ i, (A i).Finite) (hn : ∀ i, (A i).Nonempty) {x : Space A} :
    x ∈ dummy A ↔ solitary x := by
  constructor
  · intro hd s hs hx y hy z hz
    have tags {p : Space A} (hp : p ∈ s) : p.val.2 = x.val.2 :=
      (hs.image (fun q : Space A => q.val.2) (continuous_tag A).continuousOn).subsingleton
        ⟨p, hp, rfl⟩ ⟨x, hx, rfl⟩
    have marked {p : Space A} (hp : p ∈ s) : Marked A p.val.1 :=
      p.property.2.resolve_left (fun eq => hd ((tags hp).symm.trans eq))
    apply Subtype.ext
    apply Prod.ext _ ((tags hy).trans (tags hz).symm)
    funext i
    exact hs.constant_of_mapsTo (hf i).isDiscrete (continuous_coord A i).continuousOn
      (fun p hp => marked hp i) hy hz
  · intro h
    by_contra H
    have ht : x.val.2 = zeroTag := not_ne_iff.mp H
    obtain ⟨j, v, hv⟩ := exists_fullSheet_at_zero A hn ht
    have hh := h (fullSheet A j v) (isPreconnected_range (continuous_pointAt A j v)) hv
    obtain ⟨a, b, hab⟩ := exists_pair_ne L
    exact hab (pointAt_injective A j v (hh ⟨a, rfl⟩ ⟨b, rfl⟩))

lemma closure_dummy (hc : ∀ i, IsClosed (A i)) : closure (dummy A) = allMarked A := by
  refine Subset.antisymm (closure_minimal (fun x hx => x.property.2.resolve_left hx)
    (isClosed_allMarked A hc)) ?_
  intro x hx
  by_cases ht : x.val.2 = zeroTag
  · let v : Vertex A := fun i => ⟨x.val.1 i, hx i⟩
    let pulse (n i : ℕ) : Bool := decide (n = i)
    have hp (n : ℕ) : pulse n ≠ zeroTag := by
      intro eq
      simpa [pulse, zeroTag] using congrFun eq n
    have hl : Tendsto pulse atTop (𝓝 zeroTag) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop i] with n hn
      simp [pulse, zeroTag, hn.ne']
    have he : vertexAt A v zeroTag = x := Subtype.ext (Prod.ext rfl ht.symm)
    rw [← he]
    exact mem_closure_of_tendsto ((continuous_vertexAt A v).continuousAt.tendsto.comp hl)
      (Eventually.of_forall fun n => hp n)
  · exact subset_closure ht

variable [T2Space L] [PreconnectedSpace L] [Nontrivial L]

lemma homeo_maps_dummy (hf : ∀ i, (A i).Finite) (hn : ∀ i, (A i).Nonempty)
    (e : Space A ≃ₜ Space A) : MapsTo e (dummy A) (dummy A) :=
  fun _ h => (dummy_iff_solitary A hf hn).mpr
    (solitary_map e ((dummy_iff_solitary A hf hn).mp h))

lemma homeo_maps_allMarked (hf : ∀ i, (A i).Finite) (hn : ∀ i, (A i).Nonempty)
    (e : Space A ≃ₜ Space A) : MapsTo e (allMarked A) (allMarked A) := by
  rw [← closure_dummy A (fun i => (hf i).isClosed)]
  exact (homeo_maps_dummy A hf hn e).closure e.continuous

lemma homeo_marked_iff (hf : ∀ i, (A i).Finite) (hn : ∀ i, (A i).Nonempty)
    (e : Space A ≃ₜ Space A) (x : Space A) : e x ∈ allMarked A ↔ x ∈ allMarked A :=
  ⟨fun h => by simpa using (homeo_maps_allMarked A hf hn e.symm h),
    fun h => homeo_maps_allMarked A hf hn e h⟩

lemma homeo_maps_vertices (hf : ∀ i, (A i).Finite) (hn : ∀ i, (A i).Nonempty)
    (e : Space A ≃ₜ Space A) : MapsTo e (vertexSet A) (vertexSet A) := by
  intro x hx
  refine ⟨?_, homeo_maps_allMarked A hf hn e hx.2⟩
  by_contra h
  have hd := homeo_maps_dummy A hf hn e.symm (show e x ∈ dummy A from h)
  exact (show x.val.2 ≠ zeroTag by simpa [dummy] using hd) hx.1

end PruferCounterexample.Model

namespace PruferCounterexample.Model

open Set Topology

variable {L : Type} [TopologicalSpace L] [T2Space L] (A : ℕ → Set L)

def layer (j : ℕ) : Set (Space A) := {x | x.val.1 j ∉ A j}

lemma isOpen_layer (hf : ∀ i, (A i).Finite) (j : ℕ) : IsOpen (layer A j) :=
  (hf j).isClosed.isOpen_compl.preimage (continuous_coord A j)

lemma sheet_unmarked {j : ℕ} {v : Vertex A} : sheet A j v ⊆ (allMarked A)ᶜ :=
  fun _ h hm => ((mem_sheet_iff A).mp h).2 (hm j)

lemma component_eq_sheet (hf : ∀ i, (A i).Finite) {j : ℕ} {v : Vertex A}
    (hcon : IsPreconnected (A j)ᶜ) {x : Space A} (hx : x ∈ sheet A j v) :
    connectedComponentIn (allMarked A)ᶜ x = sheet A j v := by
  let S := connectedComponentIn (allMarked A)ᶜ x
  have hS : IsPreconnected S := isPreconnected_connectedComponentIn
  have hSU : S ⊆ (allMarked A)ᶜ := connectedComponentIn_subset _ _
  have hxs : x ∈ S := mem_connectedComponentIn (sheet_unmarked A hx)
  have hxl : x ∈ layer A j := ((mem_sheet_iff A).mp hx).2
  let others := ⋃ i ∈ {i : ℕ | i ≠ j}, layer A i
  have ho : IsOpen others := isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_layer A hf i
  have hdis : Disjoint (layer A j) others := by
    rw [Set.disjoint_left]
    intro p hp he
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp he
    exact hi (p.property.1 i j hpi hp)
  have hcov : S ⊆ layer A j ∪ others := by
    intro p hp
    have hn : ¬ ∀ i, p.val.1 i ∈ A i := hSU hp
    obtain ⟨i, hi⟩ := not_forall.mp hn
    by_cases hij : i = j
    · exact Or.inl (hij ▸ hi)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, hij, hi⟩)
  have hsl : S ⊆ layer A j :=
    hS.subset_left_of_subset_union (isOpen_layer A hf j) ho hdis hcov ⟨x, hxs, hxl⟩
  have hs : IsPreconnected (sheet A j v) :=
    hcon.image (pointAt A j v) (continuous_pointAt A j v).continuousOn
  refine Subset.antisymm ?_ (hs.subset_connectedComponentIn hx (sheet_unmarked A))
  intro y hy
  refine (mem_sheet_iff A).mpr ⟨(mem_fullSheet_iff A).mpr ⟨y.property.2.resolve_right (hSU hy), ?_⟩,
    hsl hy⟩
  intro i hij
  have hmap : MapsTo (fun p : Space A => p.val.1 i) S (A i) := by
    intro p hp
    by_contra hh
    exact hij (p.property.1 i j hh (hsl hp))
  exact (hS.constant_of_mapsTo (hf i).isDiscrete (continuous_coord A i).continuousOn hmap hy hxs).trans
    (((mem_fullSheet_iff A).mp ((mem_sheet_iff A).mp hx).1).2 i hij)

lemma ncard_attachment (j : ℕ) (v : Vertex A) :
    (fullSheet A j v ∩ vertexSet A).ncard = Nat.card (A j) := by
  have he : fullSheet A j v ∩ vertexSet A = range (fun a : A j => pointAt A j v a) := by
    ext x
    constructor
    · rintro ⟨⟨z, rfl⟩, _, hm⟩
      refine ⟨⟨z, ?_⟩, rfl⟩
      simpa [pointAt] using hm j
    · rintro ⟨a, rfl⟩
      refine ⟨⟨a, rfl⟩, rfl, fun i => ?_⟩
      by_cases hi : i = j
      · subst i; simpa [pointAt] using a.property
      · simpa [pointAt, Function.update_of_ne hi] using (v i).property
  rw [he]
  exact ncard_range_of_injective (f := fun a : A j => pointAt A j v a)
    (fun a b eq => Subtype.ext (pointAt_injective A j v eq))

variable [PreconnectedSpace L] [Nontrivial L]

lemma homeo_image_unmarked (hf : ∀ i, (A i).Finite) (hn : ∀ i, (A i).Nonempty)
    (e : Space A ≃ₜ Space A) : e '' (allMarked A)ᶜ = (allMarked A)ᶜ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact fun h => hx ((homeo_marked_iff A hf hn e x).mp h)
  · intro hy
    exact ⟨e.symm y, fun h => hy ((homeo_marked_iff A hf hn e.symm y).mp h), e.apply_symm_apply y⟩

lemma homeo_image_vertexSet (hf : ∀ i, (A i).Finite) (hn : ∀ i, (A i).Nonempty)
    (e : Space A ≃ₜ Space A) : e '' vertexSet A = vertexSet A := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact homeo_maps_vertices A hf hn e hx
  · intro hy; exact ⟨e.symm y, homeo_maps_vertices A hf hn e.symm hy, e.apply_symm_apply y⟩

lemma homeo_image_same_fullSheet (hf : ∀ i, (A i).Finite) (hn : ∀ i, (A i).Nonempty)
    (hc : ∀ i, IsConnected (A i)ᶜ) (hd : ∀ i, Dense (A i)ᶜ)
    (distinct : Function.Injective (fun i => Nat.card (A i)))
    (e : Space A ≃ₜ Space A) (j : ℕ) (v : Vertex A) :
    ∃ w : Vertex A, e '' fullSheet A j v = fullSheet A j w := by
  obtain ⟨z, hz⟩ := (hc j).nonempty
  let x := pointAt A j v z
  have hx : x ∈ sheet A j v := ⟨z, hz, rfl⟩
  have hU : x ∈ (allMarked A)ᶜ := sheet_unmarked A hx
  have hUy : e x ∉ allMarked A := fun h => hU ((homeo_marked_iff A hf hn e x).mp h)
  obtain ⟨k, w, hy⟩ := exists_sheet_of_unmarked A hn hUy
  have hs : e '' sheet A j v = sheet A k w := calc
    _ = e '' connectedComponentIn (allMarked A)ᶜ x := by rw [component_eq_sheet A hf (hc j).isPreconnected hx]
    _ = connectedComponentIn (allMarked A)ᶜ (e x) := by
      rw [e.image_connectedComponentIn hU, homeo_image_unmarked A hf hn e]
    _ = _ := component_eq_sheet A hf (hc k).isPreconnected hy
  have hfull : e '' fullSheet A j v = fullSheet A k w := by
    rw [← closure_sheet A j v (hd j), e.image_closure, hs, closure_sheet A k w (hd k)]
  have he : e '' (fullSheet A j v ∩ vertexSet A) = fullSheet A k w ∩ vertexSet A := by
    rw [Set.image_inter e.injective, hfull, homeo_image_vertexSet A hf hn e]
  have heq := congrArg Set.ncard he
  rw [ncard_image_of_injective _ e.injective, ncard_attachment, ncard_attachment] at heq
  have hjk := distinct heq
  subst k
  exact ⟨w, hfull⟩

end PruferCounterexample.Model

namespace PruferCounterexample.Cylinder

open Set Topology

abbrev L := UnitAddCircle × unitInterval
abbrev Order (j : ℕ) := 2 ^ (j + 1)
abbrev GroupAt (j : ℕ) := ZMod (Order j)

noncomputable def mark (j : ℕ) (a : GroupAt j) : L := (ZMod.toAddCircle a, 0)

def marks (j : ℕ) : Set L := range (mark j)

lemma finite_marks (j : ℕ) : (marks j).Finite := finite_range _

lemma closed_marks (j : ℕ) : IsClosed (marks j) := (finite_marks j).isClosed

lemma nonempty_marks (j : ℕ) : (marks j).Nonempty := ⟨mark j 0, ⟨0, rfl⟩⟩

lemma mark_injective (j : ℕ) : Function.Injective (mark j) :=
  fun a b h => ZMod.toAddCircle_injective (Order j) (congrArg Prod.fst h)

lemma ncard_marks (j : ℕ) : (marks j).ncard = 2 ^ (j + 1) := by
  rw [marks, ncard_range_of_injective (mark_injective j), Nat.card_eq_fintype_card,
    ZMod.card]

lemma above_unmarked (j : ℕ) (a : UnitAddCircle) {t : unitInterval} (ht : 0 < t) :
    (a, t) ∉ marks j := by
  rintro ⟨u, hu⟩
  exact ht.ne (congrArg Prod.snd hu)

lemma dense_unmarked (j : ℕ) : Dense (marks j)ᶜ := by
  intro x
  by_cases hx : x ∈ marks j
  · obtain ⟨a, rfl⟩ := hx
    have h0 : (0 : unitInterval) ∈ closure (Ioi 0) := by
      rw [closure_Ioi' (show (Ioi (0 : unitInterval)).Nonempty from
        ⟨1, by change (0 : unitInterval) < 1; exact zero_lt_one⟩)]
      exact (show (0 : unitInterval) ≤ 0 from le_rfl)
    exact map_mem_closure (f := fun t : unitInterval => (ZMod.toAddCircle a, t))
      (show Continuous (fun t : unitInterval => (ZMod.toAddCircle a, t)) from
        continuous_const.prodMk continuous_id)
      h0 (fun t ht => above_unmarked j _ ht)
  · exact subset_closure hx

private def upPath (x : L) : Path x (x.1, 1) where
  toFun := fun t => (x.1, max x.2 t)
  continuous_toFun := continuous_const.prodMk (continuous_const.max continuous_id)
  source' := by simp
  target' := by simp [max_eq_right (show x.2 ≤ 1 from x.2.property.2)]

lemma connected_unmarked (j : ℕ) : IsConnected (marks j)ᶜ := by
  apply IsPathConnected.isConnected
  refine ⟨(0, 1), above_unmarked j _ zero_lt_one, ?_⟩
  intro x hx
  have ha : JoinedIn (marks j)ᶜ (0, 1) (x.1, 1) := by
    refine ⟨(PathConnectedSpace.somePath (0 : UnitAddCircle) x.1).prod (Path.refl 1), ?_⟩
    intro t
    exact above_unmarked j _ zero_lt_one
  have hb : JoinedIn (marks j)ᶜ x (x.1, 1) := by
    refine ⟨upPath x, ?_⟩
    intro t
    by_cases ht : t = 0
    · simpa [ht] using hx
    · exact above_unmarked j _ (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr ht) (le_max_right _ _))
  exact ha.trans hb.symm

end PruferCounterexample.Cylinder

namespace PruferCounterexample.Cylinder

open Set Topology OMA.S_mo_187968
open PruferCounterexample.Model

noncomputable def rotation (j : ℕ) (g : GroupAt j) (p : L) : L :=
  (ZMod.toAddCircle g + p.1, p.2)

lemma rotation_mark (j : ℕ) (g a : GroupAt j) :
    rotation j g (mark j a) = mark j (g + a) := by simp [rotation, mark]

lemma rotation_zero (j : ℕ) (p : L) : rotation j 0 p = p := by simp [rotation]

lemma rotation_add (j : ℕ) (g h : GroupAt j) (p : L) :
    rotation j (g + h) p = rotation j g (rotation j h p) := by
  simp [rotation, add_assoc]

lemma rotation_mem (j : ℕ) (g : GroupAt j) (p : L) :
    rotation j g p ∈ marks j ↔ p ∈ marks j := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨-g + a, ?_⟩
    rw [← rotation_mark, ha, ← rotation_add, neg_add_cancel, rotation_zero]
  · rintro ⟨a, rfl⟩
    exact ⟨g + a, (rotation_mark j g a).symm⟩

noncomputable def twist (j : ℕ) (g : GroupAt j) (x : ℕ → L) (i : ℕ) : L :=
  if i = j then rotation j g (x i) else x i

lemma twist_mem (j : ℕ) (g : GroupAt j) (x : ℕ → L) (i : ℕ) :
    twist j g x i ∈ marks i ↔ x i ∈ marks i := by
  by_cases hi : i = j
  · subst i; simpa [twist] using rotation_mem j g (x j)
  · simp [twist, hi]

noncomputable def move (j : ℕ) (g : GroupAt j) (x : Space marks) : Space marks :=
  ⟨(twist j g x.val.1, x.val.2), by
    refine ⟨fun i k hi hk => x.property.1 i k (fun h => hi ((twist_mem ..).mpr h))
      (fun h => hk ((twist_mem ..).mpr h)), ?_⟩
    exact x.property.2.imp_right fun hm i => (twist_mem ..).mpr (hm i)⟩

lemma continuous_move (j : ℕ) (g : GroupAt j) : Continuous (move j g) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk _ (continuous_tag marks)
  apply continuous_pi
  intro i
  by_cases hi : i = j
  · subst i
    change Continuous (fun x : Space marks => twist j g x.val.1 j)
    simp only [twist, if_pos rfl]
    exact ((continuous_const.add (continuous_fst.comp (continuous_coord marks j))).prodMk
      (continuous_snd.comp (continuous_coord marks j)))
  · simpa [twist, hi] using continuous_coord marks i

noncomputable def cyclicAction (j : ℕ) : AddAction (GroupAt j) (Space marks) where
  vadd := move j
  zero_vadd x := by
    change move j 0 x = x
    apply Subtype.ext
    apply Prod.ext
    · funext i
      by_cases h : i = j <;> simp [move, twist, h, rotation_zero]
    · rfl
  add_vadd g h x := by
    change move j (g + h) x = move j g (move j h x)
    apply Subtype.ext
    apply Prod.ext
    · funext i
      by_cases hi : i = j <;> simp [move, twist, hi, rotation_add]
    · rfl

lemma cyclicAction_free (j : ℕ) : IsFreeAction (GroupAt j) (Space marks) (cyclicAction j) := by
  refine ⟨continuous_move j, ?_⟩
  intro g hg x he
  have h := congrArg (fun u : Space marks => (u.val.1 j).1) he
  change (twist j g x.val.1 j).1 = (x.val.1 j).1 at h
  simp only [twist, if_pos rfl, rotation] at h
  exact hg ((ZMod.toAddCircle_injective (Order j)) (by simpa using add_eq_right.mp h))

theorem finite_cyclic_actions (n : ℕ) :
    ∃ a : AddAction (ZMod (2 ^ n)) (Space marks), IsFreeAction _ _ a := by
  cases n with
  | zero =>
    let trivial : AddAction (ZMod (2 ^ 0)) (Space marks) :=
      { vadd := fun _ x => x, zero_vadd := fun _ => rfl, add_vadd := fun _ _ _ => rfl }
    refine ⟨trivial, fun _ => continuous_id, fun g hg => ?_⟩
    exact (hg (Subsingleton.elim (α := ZMod 1) g 0)).elim
  | succ j => exact ⟨cyclicAction j, cyclicAction_free j⟩

end PruferCounterexample.Cylinder

namespace PruferCounterexample.Model

open Set Topology OMA.S_mo_187968

variable {L : Type} [TopologicalSpace L] [T2Space L] [PreconnectedSpace L] [Nontrivial L]
    (A : ℕ → Set L) (hf : ∀ i, (A i).Finite) (hn : ∀ i, (A i).Nonempty)

lemma vertex_injective : Function.Injective (vertex A) := by
  intro v w h
  funext i
  exact Subtype.ext (congrArg (fun x : Space A => x.val.1 i) h)

lemma vertex_mem (v : Vertex A) : vertex A v ∈ vertexSet A :=
  ⟨rfl, fun i => (v i).property⟩

def vertexMap (e : Space A ≃ₜ Space A) (v : Vertex A) : Vertex A :=
  fun i => ⟨(e (vertex A v)).val.1 i, (homeo_maps_vertices A hf hn e (vertex_mem A v)).2 i⟩

lemma vertexMap_continuous (e : Space A ≃ₜ Space A) : Continuous (vertexMap A hf hn e) :=
  continuous_pi fun i =>
    ((continuous_coord A i).comp (e.continuous.comp (continuous_vertex A))).subtype_mk _

lemma vertexMap_equivariant (e : Space A ≃ₜ Space A) (v : Vertex A) :
    vertex A (vertexMap A hf hn e v) = e (vertex A v) :=
  Subtype.ext (Prod.ext rfl (homeo_maps_vertices A hf hn e (vertex_mem A v)).1.symm)

lemma vertexMap_single (hc : ∀ i, IsConnected (A i)ᶜ) (hd : ∀ i, Dense (A i)ᶜ)
    (distinct : Function.Injective (fun i => Nat.card (A i))) (e : Space A ≃ₜ Space A)
    (j : ℕ) (v w : Vertex A) (agree : ∀ i, i ≠ j → v i = w i) (i : ℕ) (hi : i ≠ j) :
    vertexMap A hf hn e v i = vertexMap A hf hn e w i := by
  obtain ⟨z, hz⟩ := homeo_image_same_fullSheet A hf hn hc hd distinct e j v
  have hv : vertex A v ∈ fullSheet A j v := (mem_fullSheet_iff A).mpr ⟨rfl, fun _ _ => rfl⟩
  have hw : vertex A w ∈ fullSheet A j v := (mem_fullSheet_iff A).mpr
    ⟨rfl, fun k hk => congrArg (fun b : A k => (b : L)) (agree k hk).symm⟩
  have iv : e (vertex A v) ∈ fullSheet A j z := hz ▸ ⟨_, hv, rfl⟩
  have iw : e (vertex A w) ∈ fullSheet A j z := hz ▸ ⟨_, hw, rfl⟩
  exact Subtype.ext
    ((((mem_fullSheet_iff A).mp iv).2 i hi).trans (((mem_fullSheet_iff A).mp iw).2 i hi).symm)

include hf hn in
theorem no_free_action (hc : ∀ i, IsConnected (A i)ᶜ) (hd : ∀ i, Dense (A i)ᶜ)
    (distinct : Function.Injective (fun i => Nat.card (A i)))
    (a : AddAction Prufer2 (Space A)) : ¬ IsFreeAction _ _ a := by
  classical
  letI := a
  rintro ⟨hcont, hfree⟩
  let e (g : Prufer2) : Space A ≃ₜ Space A :=
    { toFun := fun x => g +ᵥ x
      invFun := fun x => (-g) +ᵥ x
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := hcont g
      continuous_invFun := hcont (-g) }
  letI : VAdd Prufer2 (Vertex A) := ⟨fun g => vertexMap A hf hn (e g)⟩
  have equivariant (g : Prufer2) (v : Vertex A) : vertex A (g +ᵥ v) = g +ᵥ vertex A v :=
    vertexMap_equivariant A hf hn (e g) v
  letI : AddAction Prufer2 (Vertex A) := (vertex_injective A).addAction (vertex A) equivariant
  letI (i : ℕ) : Fintype (A i) := (hf i).fintype
  let origin : Vertex A := fun i => ⟨(hn i).choose, (hn i).choose_spec⟩
  have hpres (i : ℕ) (g : Prufer2) (v w : Vertex A) (h : v i = w i) :
      (g +ᵥ v) i = (g +ᵥ w) i :=
    coordinate_of_single_change (fun k => A k) (vertexMap A hf hn (e g))
      (vertexMap_continuous A hf hn (e g)) (vertexMap_single A hf hn hc hd distinct (e g)) i h
  have fixed : half +ᵥ origin = origin :=
    fixes_points_of_separating_coordinates (fun i => A i) (fun i v => v i)
      (fun i b => ⟨Function.update origin i b, Function.update_self ..⟩)
      hpres (fun _ _ h => funext h) origin
  apply hfree half half_ne_zero (vertex A origin)
  rw [← equivariant, fixed]

end PruferCounterexample.Model

open PruferCounterexample Cylinder Model in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187968.main) := by
  intro claim
  letI := compactSpace_model marks closed_marks
  obtain ⟨a, ha⟩ := claim (Space marks) finite_cyclic_actions
  have distinct : Function.Injective fun j => Nat.card (marks j) := by
    intro i j H
    change (marks i).ncard = (marks j).ncard at H
    rw [ncard_marks, ncard_marks] at H
    exact Nat.succ_inj.mp (Nat.pow_right_injective (by decide : 2 ≤ 2) H)
  exact no_free_action marks finite_marks nonempty_marks connected_unmarked dense_unmarked distinct a ha

