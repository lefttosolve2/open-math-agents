import OMAReductions.R_arxiv_2309_16252_R3
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.Data.Finset.Union
import Mathlib.Topology.DenseEmbedding
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Equiv.List

/-!
# Countable dense perfect subgroups

Finite commutator witnesses give a countable perfect subgroup containing any specified finite set.
For a finite set generating densely, the subgroup is dense. The remaining B2 question is
whether a chain of witness sets can have bounded size. One repeated stage is already perfect.
Source: https://arxiv.org/html/2609.30200v1#S7
-/

namespace OMA.R_arxiv_2309_16252_R3_H2_R1
open scoped commutatorElement
open Subgroup

variable {G : Type*} [Group G]

/-- In an abstractly perfect group, every finite set has a finite enlargement
whose generated subgroup already contains commutator witnesses for the original set. -/
theorem finite_extension (perfect : _root_.commutator G = ⊤) (t : Finset G) :
    ∃ u : Finset G, t ⊆ u ∧ Subgroup.closure (t : Set G) ≤
      ⁅Subgroup.closure (u : Set G),Subgroup.closure (u : Set G)⁆ := by
  classical
  let K (f : Finset G) := Subgroup.closure (f : Set G)
  let D (f : Finset G) := ⁅K f,K f⁆
  have mono {f g : Finset G} (h : f ⊆ g) : D f ≤ D g :=
    Subgroup.commutator_mono (Subgroup.closure_mono h) (Subgroup.closure_mono h)
  have directed : Directed (· ≤ ·) D := fun f g =>
    ⟨f∪g,mono Finset.subset_union_left,mono Finset.subset_union_right⟩
  have cover : _root_.commutator G ≤ ⨆ f, D f := by
    rw [_root_.commutator_def,Subgroup.commutator_le]
    intro x _ y _
    apply le_iSup D ({x,y} : Finset G)
    apply Subgroup.commutator_mem_commutator <;> apply Subgroup.subset_closure <;> simp
  have each (x : G) : ∃ f : Finset G, x ∈ D f := by
    apply (Subgroup.mem_iSup_of_directed directed).mp
    exact cover (by rw [perfect]; trivial)
  choose F hF using each
  let u := t ∪ t.biUnion F
  refine ⟨u,Finset.subset_union_left,?_⟩
  rw [Subgroup.closure_le]
  intro x hx
  apply mono (f:=F x) (g:=u) _ (hF x)
  exact (Finset.subset_biUnion_of_mem F hx).trans Finset.subset_union_right

theorem internal_perfect (S : Subgroup G) (h : S ≤ ⁅S,S⁆) :
    _root_.commutator S = ⊤ := by
  apply top_unique
  intro x _
  have hx := h x.property
  rw [←S.map_subtype_commutator] at hx
  obtain ⟨y,hy,heq⟩ := hx
  have : y=x := Subtype.ext heq
  change y ∈ _root_.commutator S at hy
  exact this ▸ hy

/-- The union of the stages is abstractly perfect even when the stages never stabilize. -/
theorem union_perfect (t : ℕ → Finset G)
    (step : ∀ i, Subgroup.closure (t i : Set G) ≤
      ⁅Subgroup.closure (t (i+1) : Set G),Subgroup.closure (t (i+1) : Set G)⁆) :
    _root_.commutator (⨆ i, Subgroup.closure (t i : Set G) : Subgroup G) = ⊤ := by
  let K (i : ℕ) := Subgroup.closure (t i : Set G)
  let S := ⨆ i, K i
  apply internal_perfect S
  change (⨆ i, K i) ≤ ⁅S,S⁆
  apply iSup_le
  intro i
  exact (step i).trans (Subgroup.commutator_mono (le_iSup K (i+1)) (le_iSup K (i+1)))

theorem stage_existence (perfect : _root_.commutator G = ⊤) (seed : Finset G) :
    ∃ t : ℕ → Finset G, t 0 = seed ∧ (∀ i, t i ⊆ t (i+1)) ∧
      ∀ i, Subgroup.closure (t i : Set G) ≤
        ⁅Subgroup.closure (t (i+1) : Set G),Subgroup.closure (t (i+1) : Set G)⁆ := by
  choose next inc witness using finite_extension perfect
  let t : ℕ → Finset G := Nat.rec seed (fun _ old => next old)
  exact ⟨t,rfl,fun i => inc (t i),fun i => witness (t i)⟩

private theorem countable_closure {s : Set G} (hs : s.Countable) : Countable (Subgroup.closure s) := by
  let : Countable s := hs
  let : Countable (FreeGroup s) := by unfold FreeGroup; infer_instance
  rw [FreeGroup.closure_eq_range]
  exact (FreeGroup.lift ((↑) : s → G)).rangeRestrict_surjective.countable

/-- Any finite subset of an abstractly perfect group is contained in a countable
abstractly perfect subgroup. The subgroup is dense when the original set generates densely. -/
theorem countable_perfect_extension (perfect : _root_.commutator G = ⊤) (seed : Finset G) :
    ∃ S : Subgroup G, Subgroup.closure (seed : Set G) ≤ S ∧ Countable S ∧
      _root_.commutator S = ⊤ := by
  obtain ⟨t,h0,inc,step⟩ := stage_existence perfect seed
  let K (i : ℕ) := Subgroup.closure (t i : Set G)
  refine ⟨⨆ i, K i,?_,?_,union_perfect t step⟩
  · rw [←h0]
    exact le_iSup K 0
  · change Countable (⨆ i, Subgroup.closure (t i : Set G) : Subgroup G)
    rw [←Subgroup.closure_iUnion]
    exact countable_closure (Set.countable_iUnion fun i => (t i).finite_toSet.countable)

/-- Bounded sizes force one stage to agree with its successor, so that stage is already perfect. -/
theorem bounded_stage [TopologicalSpace G] (t : ℕ → Finset G)
    (dense : Dense (Subgroup.closure (t 0 : Set G) : Set G))
    (inc : ∀ i, t i ⊆ t (i+1))
    (step : ∀ i, Subgroup.closure (t i : Set G) ≤
      ⁅Subgroup.closure (t (i+1) : Set G),Subgroup.closure (t (i+1) : Set G)⁆)
    (bound : ∃ B : ℕ, ∀ i, (t i).card ≤ B) :
    ∃ S : Subgroup G, Dense (S : Set G) ∧ Group.FG S ∧ _root_.commutator S = ⊤ := by
  obtain ⟨B,hB⟩ := bound
  have plateau : ∃ i, t i=t (i+1) := by
    by_contra! forever
    have card_step (i : ℕ) : (t i).card < (t (i+1)).card :=
      Finset.card_lt_card (lt_of_le_of_ne (inc i) (forever i))
    have grow (i : ℕ) : i ≤ (t i).card := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (card_step i))
    have lo := grow (B+1)
    have hi := hB (B+1)
    omega
  obtain ⟨i,same⟩ := plateau
  let S := Subgroup.closure (t i : Set G)
  have mono : Monotone t := monotone_nat_of_le_succ inc
  have inside : Subgroup.closure (t 0 : Set G) ≤ S := Subgroup.closure_mono (mono (Nat.zero_le i))
  refine ⟨S,dense.mono inside,inferInstance,internal_perfect S ?_⟩
  simpa only [←same] using step i


/-- A dense finitely generated perfect subgroup gives constant stages. This proves
that the bounded-stage condition is also necessary. -/
theorem constant_stages [TopologicalSpace G] (S : Subgroup G) (dense : Dense (S : Set G))
    (fg : Group.FG S) (perfect : _root_.commutator S = ⊤) :
    ∃ t : ℕ → Finset G, Dense (Subgroup.closure (t 0 : Set G) : Set G) ∧
      (∀ i, t i ⊆ t (i+1)) ∧
      (∀ i, Subgroup.closure (t i : Set G) ≤
        ⁅Subgroup.closure (t (i+1) : Set G),Subgroup.closure (t (i+1) : Set G)⁆) ∧
      ∃ B : ℕ, ∀ i, (t i).card ≤ B := by
  obtain ⟨seed,hseed⟩ := (Group.fg_iff_subgroup_fg S).mp fg
  have eq : ⁅S,S⁆=S := by
    rw [←S.map_subtype_commutator,perfect,←MonoidHom.range_eq_map,S.range_subtype]
  refine ⟨fun _ => seed,?_,fun _ => Finset.Subset.refl _,?_,seed.card,fun _ => le_rfl⟩
  · simpa only [hseed] using dense
  · intro i
    simpa only [hseed,eq] using (le_refl S)

/-- The countable version of dense abstract perfectness. -/
def H1 : Prop :=
  ∀ P : ProfiniteGrp.{0}, (∃ seed : Finset P, Dense (Subgroup.closure (seed : Set P) : Set P)) →
    _root_.commutator P = ⊤ →
    ∃ S : Subgroup P, Dense (S : Set P) ∧ Countable S ∧ _root_.commutator S = ⊤

theorem H1_holds : H1 := by
  intro P hgen perfect
  obtain ⟨seed,hd⟩ := hgen
  obtain ⟨S,inside,count,hS⟩ := countable_perfect_extension perfect seed
  exact ⟨S,hd.mono inside,count,hS⟩

/-- The remaining question is whether a sequence of finite sets witnessing perfection
may be chosen with a uniform bound on their sizes. -/
def H2 : Prop :=
  ∀ P : ProfiniteGrp.{0}, (∃ seed : Finset P, Dense (Subgroup.closure (seed : Set P) : Set P)) →
    _root_.commutator P = ⊤ →
    (∃ S : Subgroup P, Dense (S : Set P) ∧ Countable S ∧ _root_.commutator S = ⊤) →
    ∃ t : ℕ → Finset P, Dense (Subgroup.closure (t 0 : Set P) : Set P) ∧
      (∀ i, t i ⊆ t (i+1)) ∧
      (∀ i, Subgroup.closure (t i : Set P) ≤
        ⁅Subgroup.closure (t (i+1) : Set P),Subgroup.closure (t (i+1) : Set P)⁆) ∧
      ∃ B : ℕ, ∀ i, (t i).card ≤ B

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3.H2 := by
  intro countable_case bounded P gen perfect
  obtain ⟨t,hd,inc,step,bound⟩ := bounded P gen perfect (countable_case P gen perfect)
  exact bounded_stage t hd inc step bound

/-- A solution of the original B2 condition supplies the required bounded stages. -/
theorem bounded_of_B2 (h : OMA.R_arxiv_2309_16252_R3.H2) : H2 := by
  intro P gen perfect _
  obtain ⟨S,dense,fg,hS⟩ := h P gen perfect
  exact constant_stages S dense fg hS

end OMA.R_arxiv_2309_16252_R3_H2_R1
