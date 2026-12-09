/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @mjkang-estrella (upstream commit 374c033fe676f5343c0f5e3322035001ce3e38e9).
Proof from @bufoproover (PR #187542, commit c7e797976492451ff7395d417c3c285e44c385d4).
Source: https://github.com/bufoproover/open-math-agents/blob/c7e797976492451ff7395d417c3c285e44c385d4/proofs/mo-488197.lean
Changes: added source attribution, normalized line endings, and adapted the proof to the merged statement, and addressed Lean warnings.
-/

import OMAStatements.S_mo_488197

open Filter Set Topology TopologicalSpace
namespace OMA

abbrev Cube488 (Y : Set (ℕ → Bool)) := ↥(closure Y)

def row488 (Y : Set (ℕ → Bool)) (i : ℕ) (q : Cube488 Y) : Bool := q.val i

def inc488 (Y : Set (ℕ → Bool)) (y : Y) : Cube488 Y := ⟨y.val, subset_closure y.property⟩

def bit488 (b : Bool) : ℝ := if b = true then 1 else 0

lemma approx488 {I : Type*} {S : Set (I → Bool)} {r : I → Bool}
    (hr : r ∈ closure S) (u : ℕ → I) (m : ℕ) :
    ∃ s ∈ S, ∀ j ≤ m, s (u j) = r (u j) := by
  let U : Set (I → Bool) := ⋂ j ∈ Finset.range (m + 1), {z | z (u j) = r (u j)}
  have hU : IsOpen U := by
    apply isOpen_biInter_finset
    intro j _
    change IsOpen ((fun z : I → Bool => z (u j)) ⁻¹' ({r (u j)} : Set Bool))
    exact (isOpen_discrete _).preimage (continuous_apply (u j))
  have hm : r ∈ U := by simp [U]
  obtain ⟨s, hsU, hsS⟩ := mem_closure_iff_nhds.mp hr U (hU.mem_nhds hm)
  refine ⟨s, hsS, fun j hj => ?_⟩
  have hh : ∀ k < m + 1, s (u k) = r (u k) := by simpa [U] using hsU
  exact hh j (Nat.lt_succ_of_le hj)

lemma closureFiber488 {Y : Set (ℕ → Bool)} (h : S_mo_488197.DLC Y)
    {r : Cube488 Y → Bool} (hr : r ∈ closure (range (row488 Y)))
    {b : Bool} {q : Cube488 Y}
    (hq : q ∈ closure (inc488 Y '' {y : Y | r (inc488 Y y) = b})) : r q = b := by
  obtain ⟨z, hz, hzt⟩ := mem_closure_iff_seq_limit.mp hq
  choose y hy hyz using hz
  let u : ℕ → Cube488 Y := fun k => Nat.casesOn k q (fun n => z n)
  have H (m : ℕ) : ∃ i : ℕ, ∀ j ≤ m + 1, row488 Y i (u j) = r (u j) := by
    obtain ⟨s, ⟨i, rfl⟩, hi⟩ := approx488 hr u (m + 1)
    exact ⟨i, hi⟩
  choose x hx using H
  have ha (m : ℕ) : Tendsto (fun n => bit488 ((y n).val (x m))) atTop (nhds (bit488 (r q))) := by
    have hc : Continuous (fun p : Cube488 Y => bit488 (p.val (x m))) :=
      (continuous_of_discreteTopology : Continuous bit488).comp ((continuous_apply _).comp continuous_subtype_val)
    have he := (hc.tendsto q).comp hzt
    have hm : q.val (x m) = r q := hx m 0 (Nat.zero_le _)
    rw [hm] at he
    apply he.congr'
    filter_upwards with n
    change bit488 ((z n).val (x m)) = bit488 ((y n).val (x m))
    rw [← hyz n]
    rfl
  have hb (n : ℕ) : Tendsto (fun m => bit488 ((y n).val (x m))) atTop (nhds (bit488 b)) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
    apply congrArg bit488
    have he : row488 Y (x m) (z n) = r (z n) := hx m (n + 1) (Nat.succ_le_succ hm)
    rw [← hyz n] at he
    exact (he.trans (hy n)).symm
  have he := h x y (fun _ => bit488 (r q)) (fun _ => bit488 b) (bit488 (r q)) (bit488 b)
    ha hb tendsto_const_nhds tendsto_const_nhds
  revert he
  cases r q <;> cases b <;> simp [bit488]

lemma regular488 {Y : Set (ℕ → Bool)} (h : S_mo_488197.DLC Y)
    {r : Cube488 Y → Bool} (hr : r ∈ closure (range (row488 Y))) : Continuous r := by
  let T (b : Bool) := inc488 Y '' {y : Y | r (inc488 Y y) = b}
  have hd : DenseRange (inc488 Y) := (denseRange_inclusion_iff (subset_closure (s := Y))).2 subset_rfl
  have hu : range (inc488 Y) = T false ∪ T true := by
    ext q
    constructor
    · rintro ⟨y, rfl⟩
      cases he : r (inc488 Y y)
      · exact Or.inl ⟨y, he, rfl⟩
      · exact Or.inr ⟨y, he, rfl⟩
    · rintro (⟨y, _, rfl⟩ | ⟨y, _, rfl⟩) <;> exact ⟨y, rfl⟩
  have he (q : Cube488 Y) : q ∈ closure (T false) ∪ closure (T true) := by
    rw [← closure_union, ← hu]
    exact hd q
  have hf (b : Bool) : r ⁻¹' {b} = closure (T b) := by
    ext q
    change r q = b ↔ q ∈ closure (T b)
    refine ⟨fun hb => ?_, closureFiber488 h hr⟩
    rcases he q with hn | hn
    · have hh := closureFiber488 h hr hn
      rwa [← hb, hh]
    · have hh := closureFiber488 h hr hn
      rwa [← hb, hh]
  apply (continuous_bool_rng true).2
  refine ⟨hf true ▸ isClosed_closure, ?_⟩
  have hcomp : r ⁻¹' ({true} : Set Bool) = (r ⁻¹' ({false} : Set Bool))ᶜ := by
    ext q
    cases heq : r q <;> simp [heq]
  rw [hcomp, hf false]
  exact isClosed_closure.isOpen_compl

lemma maps488 (X : Type*) [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] :
    Countable C(X, Bool) := by
  let B := countableBasis X
  have hB : IsTopologicalBasis B := isBasis_countableBasis X
  let S : Set (Set X) := sUnion '' {s : Set (Set X) | s.Finite ∧ s ⊆ B}
  have hS : S.Countable := (countable_ofPred_finite_subset (countable_countableBasis X)).image _
  let : Countable S := hS.to_subtype
  have hm (f : C(X, Bool)) : (f : X → Bool) ⁻¹' ({true} : Set Bool) ∈ S := by
    have hc := (continuous_bool_rng true).1 f.continuous
    obtain ⟨s, hs⟩ := eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open B hB _ hc.1.isCompact hc.2
    exact ⟨Subtype.val '' (s : Set B), ⟨s.finite_toSet.image _, by rintro _ ⟨t, _, rfl⟩; exact t.property⟩, hs.symm⟩
  let F (f : C(X, Bool)) : S := ⟨_, hm f⟩
  refine Function.Injective.countable (f := F) ?_
  intro f g he
  have hfg : (f : X → Bool) ⁻¹' ({true} : Set Bool) = (g : X → Bool) ⁻¹' ({true} : Set Bool) := congrArg Subtype.val he
  ext q
  have hq : f q = true ↔ g q = true := by
    change q ∈ (f : X → Bool) ⁻¹' {true} ↔ q ∈ (g : X → Bool) ⁻¹' {true}
    rw [hfg]
  cases hf : f q <;> cases hg : g q <;> simp_all

lemma count488 {Y : Set (ℕ → Bool)} (h : S_mo_488197.DLC Y) : Y.Countable := by
  let R := ↥(closure (range (row488 Y)))
  let : CompactSpace R := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  obtain ⟨D, hD, hd⟩ := exists_countable_dense (Cube488 Y)
  let : Countable D := hD.to_subtype
  let e (r : R) (q : D) : Bool := r.val q.val
  have he : Continuous e := continuous_pi fun q => (continuous_apply q.val).comp continuous_subtype_val
  have hi : Function.Injective e := by
    intro r s hrs
    apply Subtype.ext
    exact Continuous.ext_on hd (regular488 h r.property) (regular488 h s.property)
      fun q hq => congrFun hrs ⟨q, hq⟩
  let : SecondCountableTopology R := (he.isClosedEmbedding hi).isEmbedding.secondCountableTopology
  let : Countable C(R, Bool) := maps488 R
  let F (y : Y) : C(R, Bool) := ⟨fun r => r.val (inc488 Y y),
    (continuous_apply (inc488 Y y)).comp continuous_subtype_val⟩
  refine Function.Injective.countable (f := F) ?_
  intro y z hyz
  apply Subtype.ext
  funext i
  exact congrArg (fun f : C(R, Bool) => f ⟨row488 Y i, subset_closure (mem_range_self i)⟩) hyz

lemma perfect488 {Y : Set (ℕ → Bool)} (hp : Perfect Y) (hn : Y.Nonempty) : ¬ Y.Countable := by
  intro hc
  let : Countable Y := hc.to_subtype
  let : CompactSpace Y := isCompact_iff_compactSpace.mp ((perfect_def Y).1 hp).1.isCompact
  have ho (p : Y) : ¬ IsOpen ({p} : Set Y) := by
    intro hs
    have hm : ({p} : Set Y) ∈ nhds p := hs.mem_nhds (mem_singleton p)
    rw [nhds_subtype_eq_comap] at hm
    obtain ⟨U, hU, hsub⟩ := mem_comap.mp hm
    obtain ⟨y, hy, hne⟩ := preperfect_iff_nhds.mp ((perfect_def Y).1 hp).2 p.val p.property U hU
    have hh : (⟨y, hy.2⟩ : Y) ∈ ({p} : Set Y) := hsub hy.1
    exact hne (congrArg Subtype.val (mem_singleton_iff.mp hh))
  have hd : Dense (⋂ p : Y, ({p} : Set Y)ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isClosed_singleton.isOpen_compl)
      (fun p => dense_compl_singleton_iff_not_open.mpr (ho p))
  obtain ⟨p, hpY⟩ := hn
  let : Nonempty Y := ⟨⟨p, hpY⟩⟩
  obtain ⟨q, hq⟩ := hd.nonempty
  exact (mem_iInter.mp hq q) (mem_singleton q)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_488197.main := by
  constructor
  · intro Y hd
    exact OMA.count488 hd
  · rintro ⟨Y, hn, hp, hd⟩
    exact OMA.perfect488 hp hn (OMA.count488 hd)
