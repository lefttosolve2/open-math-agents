import OMAStatements.S_mo_488858
open Set
namespace Witness
abbrev X := ℝ × Bool
local instance (priority := high) topo : TopologicalSpace X where
  IsOpen s := IsOpen {r : ℝ | (r, false) ∈ s} ∧ ∀ r, (r,false) ∈ s → (r,true) ∈ s
  isOpen_univ := ⟨isOpen_univ, by simp⟩
  isOpen_inter s t hs ht := ⟨hs.1.inter ht.1, by intro r h; exact ⟨hs.2 r h.1, ht.2 r h.2⟩⟩
  isOpen_sUnion S hS := by
    constructor
    · have : {r : ℝ | (r,false) ∈ ⋃₀ S} = ⋃ s ∈ S, {r : ℝ | (r,false) ∈ s} := by ext; simp
      rw [this]; exact isOpen_biUnion fun s hs => (hS s hs).1
    · intro r ⟨s,hs,hr⟩; exact ⟨s,hs,(hS s hs).2 r hr⟩
lemma upper_open (r : ℝ) : IsOpen ({(r,true)} : Set X) := by
  constructor
  · have : {a : ℝ | (a,false) ∈ ({(r,true)} : Set X)} = ∅ := by ext; simp
    rw [this]; exact isOpen_empty
  · simp
lemma lift_mem {U : Set X} (hU : IsOpen U) (x : U) : (x.val.1,true) ∈ U := by
  rcases x with ⟨⟨r,b⟩,hx⟩; cases b
  · exact hU.2 r hx
  · exact hx
lemma lift_eq {U : Set X} (hU : IsOpen U) (f : C(U,ℝ)) (x : U) :
    f ⟨(x.val.1,true),lift_mem hU x⟩ = f x := by
  apply Specializes.eq
  apply f.map_specializes
  rw [specializes_iff_forall_open]
  intro s hs hx
  rcases isOpen_induced_iff.mp hs with ⟨t,ht,rfl⟩
  rcases x with ⟨⟨r,b⟩,hr⟩; cases b
  · exact ht.2 r hx
  · exact hx
lemma w : OMA.S_mo_488858.WLLPO X := by
  intro U hU f
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hn : f x ≤ 0 := by
    apply closure_minimal (s := {y : U | f y < 0}) (t := {y : U | f y ≤ 0})
    · intro y hy; change f y < 0 at hy; exact le_of_lt hy
    · exact isClosed_le f.continuous continuous_const
    · exact hx.1.1
  have hp : 0 ≤ f x := by
    apply closure_minimal (s := {y : U | 0 < f y}) (t := {y : U | 0 ≤ f y})
    · intro y hy; change 0 < f y at hy; exact le_of_lt hy
    · exact isClosed_le continuous_const f.continuous
    · exact hx.1.2
  have hz : f x = 0 := le_antisymm hn hp
  let y : U := ⟨(x.val.1,true),lift_mem hU x⟩
  have hy : f y = 0 := (lift_eq hU f x).trans hz
  have hspec : y ∈ interior (closure {z : U | f z ≠ 0}) := by
    have hxo : x ∈ interior (closure {z : U | f z ≠ 0}) := hx.2
    rcases isOpen_induced_iff.mp (isOpen_interior (s := closure {z : U | f z ≠ 0})) with ⟨t,ht,he⟩
    rw [← he] at hxo ⊢
    exact lift_mem ht ⟨x.val,hxo⟩
  have ho : IsOpen ({y} : Set U) := by
    have he : ({y} : Set U) = Subtype.val ⁻¹' {(x.val.1,true)} := by ext z; simp [y, Subtype.ext_iff]
    rw [he]; exact (upper_open _).preimage continuous_subtype_val
  have hc := mem_closure_iff.mp (interior_subset hspec) {y} ho (by simp)
  obtain ⟨z,hz1,hz2⟩ := hc
  have : z = y := hz1
  subst z
  exact hz2 hy
lemma proj_cont : Continuous (fun x : X => x.1) := by
  rw [continuous_def]
  intro s hs
  exact ⟨hs, by intro r hr; exact hr⟩
end Witness
open Witness
local instance : TopologicalSpace X := Witness.topo
theorem OMA.solution : type_of% @OMA.S_mo_488858.main := by
  refine ⟨X,Witness.topo,w,?_⟩
  intro h
  let f : C((Set.univ : Set X),ℝ) := ⟨fun x => x.val.1, proj_cont.comp continuous_subtype_val⟩
  have he := h Set.univ isOpen_univ f
  have hn : (⟨(0,false),Set.mem_univ _⟩ : (Set.univ : Set X)) ∈ closure {x | f x < 0} := by
    rw [mem_closure_iff]
    intro o ho hx
    rcases isOpen_induced_iff.mp ho with ⟨t,ht,rfl⟩
    have hz : (0:ℝ) ∈ {r : ℝ | (r,false) ∈ t} := hx
    obtain ⟨r,hr,hr0⟩ := (mem_closure_iff.mp (show (0:ℝ) ∈ closure (Set.Iio 0) by simp) _ ht.1 hz)
    exact ⟨⟨(r,false),Set.mem_univ _⟩,hr,hr0⟩
  have hp : (⟨(0,false),Set.mem_univ _⟩ : (Set.univ : Set X)) ∈ closure {x | 0 < f x} := by
    rw [mem_closure_iff]
    intro o ho hx
    rcases isOpen_induced_iff.mp ho with ⟨t,ht,rfl⟩
    have hz : (0:ℝ) ∈ {r : ℝ | (r,false) ∈ t} := hx
    obtain ⟨r,hr,hr0⟩ := (mem_closure_iff.mp (show (0:ℝ) ∈ closure (Set.Ioi 0) by simp) _ ht.1 hz)
    exact ⟨⟨(r,false),Set.mem_univ _⟩,hr,hr0⟩
  have : (⟨(0,false),Set.mem_univ _⟩ : (Set.univ : Set X)) ∈ (∅ : Set (Set.univ : Set X)) := he ▸ ⟨hn,hp⟩
  exact this
