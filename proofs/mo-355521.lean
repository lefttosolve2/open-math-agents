import OMAStatements.S_mo_355521
import Mathlib

open OMA.S_mo_355521

private theorem ub {L : Type} [PartialOrder L] {a b x : L} : x ∈ upperBounds {a,b} ↔ a ≤ x ∧ b ≤ x := by simp [upperBounds_insert, upperBounds_singleton]
private theorem lb {L : Type} [PartialOrder L] {a b x : L} : x ∈ lowerBounds {a,b} ↔ x ≤ a ∧ x ≤ b := by simp [lowerBounds_insert, lowerBounds_singleton]

private theorem extendAll {L A B : Type} [Finite L] [PartialOrder L] [PartialOrder A] [PartialOrder B] (h : IsLatticePoset L) (e : A ↪o B) : HasRightLifting L e := by
  classical
  obtain ⟨hn, h⟩ := h
  letI : Nonempty L := hn
  letI : Fintype L := Fintype.ofFinite L
  choose s hs using fun a b => (h a b).1
  choose m hm using fun a b => (h a b).2
  letI : Lattice L := { (inferInstance : PartialOrder L) with
    sup := s
    inf := m
    le_sup_left := fun a b => (ub.mp (hs a b).1).1
    le_sup_right := fun a b => (ub.mp (hs a b).1).2
    sup_le := fun a b c ha hb => (hs a b).2 (ub.mpr ⟨ha,hb⟩)
    inf_le_left := fun a b => (lb.mp (hm a b).1).1
    inf_le_right := fun a b => (lb.mp (hm a b).1).2
    le_inf := fun a b c hb hc => (hm b c).2 (lb.mpr ⟨hb,hc⟩) }
  letI := Fintype.toCompleteLatticeOfNonempty (α := L)
  intro f
  refine ⟨⟨fun b => ⨆ a, ⨆ (_ : e a ≤ b), f a, ?_⟩, ?_⟩
  · intro x y hxy
    exact iSup_le fun a => iSup_le fun ha => le_iSup_of_le a (le_iSup_of_le (ha.trans hxy) le_rfl)
  · intro a
    apply le_antisymm
    · exact iSup_le fun j => iSup_le fun hj => f.monotone (e.le_iff_le.mp hj)
    · exact le_iSup_of_le a (le_iSup_of_le le_rfl le_rfl)

private abbrev Grid := Fin 3 × Fin 3
private def pts : Fin 4 → Grid := ![(0,1),(1,0),(1,2),(2,1)]
private abbrev Lifts (L : Type) [PartialOrder L] := ∀ s : Set Grid, HasRightLifting L (OrderEmbedding.subtype (· ∈ s))

private theorem fit {L I : Type} [PartialOrder L] (h : Lifts L) (p : I → Grid) (v : I → L) (hv : ∀ i j, p i ≤ p j → v i ≤ v j) : ∃ g : Grid →o L, ∀ i, g (p i) = v i := by
  classical
  let r (x : Set.range p) := x.property.choose
  have hr (x : Set.range p) : p (r x) = x.val := x.property.choose_spec
  let f : Set.range p →o L := ⟨fun x => v (r x), by intro x y hxy; apply hv; rw [hr,hr]; exact hxy⟩
  obtain ⟨g,hg⟩ := h _ f
  refine ⟨g, fun i => ?_⟩
  let x : Set.range p := ⟨p i, ⟨i,rfl⟩⟩
  change g ((OrderEmbedding.subtype _) x) = _
  rw [hg]
  exact le_antisymm (hv _ _ (hr x).le) (hv _ _ (hr x).ge)

private theorem detect {L : Type} [Finite L] [PartialOrder L] (h : Lifts L) : IsLatticePoset L := by
  constructor
  · obtain ⟨g,_⟩ := fit (I := Empty) h isEmptyElim isEmptyElim (fun i => nomatch i)
    exact ⟨g (1,1)⟩
  intro a b
  let q : Fin 2 → Grid := ![(0,1),(1,0)]
  obtain ⟨g,hg⟩ := fit h q ![a,b] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact False.elim ((by decide : ¬ _) hij))
  have ha : g (0,1) = a := hg 0
  have hb : g (1,0) = b := hg 1
  have hu : (upperBounds {a,b}).Nonempty := ⟨g ⊤, ub.mpr (by rw [← ha, ← hb]; exact ⟨g.monotone le_top,g.monotone le_top⟩)⟩
  have hl : (lowerBounds {a,b}).Nonempty := ⟨g ⊥, lb.mpr (by rw [← ha, ← hb]; exact ⟨g.monotone bot_le,g.monotone bot_le⟩)⟩
  have mid (w x y z : L) (wy : w ≤ y) (wz : w ≤ z) (xy : x ≤ y) (xz : x ≤ z) : ∃ t, (w ≤ t ∧ x ≤ t) ∧ (t ≤ y ∧ t ≤ z) := by
    obtain ⟨f,hf⟩ := fit h pts ![w,x,y,z] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact le_rfl | assumption | exact False.elim ((by decide : ¬ _) hij))
    refine ⟨f (1,1), ⟨?_,?_⟩, ?_,?_⟩
    · change ![w,x,y,z] 0 ≤ _
      rw [← hf]; exact f.monotone (by decide)
    · change ![w,x,y,z] 1 ≤ _
      rw [← hf]; exact f.monotone (by decide)
    · change _ ≤ ![w,x,y,z] 2
      rw [← hf]; exact f.monotone (by decide)
    · change _ ≤ ![w,x,y,z] 3
      rw [← hf]; exact f.monotone (by decide)
  constructor
  · obtain ⟨u,hm⟩ := (Set.toFinite _).exists_minimal hu
    refine ⟨u,hm.1,?_⟩
    intro v hv
    obtain ⟨t,ht,htu,htv⟩ := mid a b u v (ub.mp hm.1).1 (ub.mp hv).1 (ub.mp hm.1).2 (ub.mp hv).2
    exact (hm.2 (ub.mpr ht) htu).trans htv
  · obtain ⟨u,hm⟩ := (Set.toFinite _).exists_maximal hl
    refine ⟨u,hm.1,?_⟩
    intro v hv
    obtain ⟨t,⟨hut,hvt⟩,ht⟩ := mid u v a b (lb.mp hm.1).1 (lb.mp hm.1).2 (lb.mp hv).1 (lb.mp hv).2
    exact hvt.trans (hm.2 (lb.mpr ht) hut)

theorem OMA.solution : type_of% @OMA.S_mo_355521.main := by
  classical
  let d := (Fintype.equivFin (Set Grid)).symm
  refine ⟨_, fun i => ↥(d i), fun _ => Grid, fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance, fun i => OrderEmbedding.subtype (· ∈ d i), ?_⟩
  intro L _ _
  constructor
  · exact fun h i => extendAll h _
  · intro h
    apply detect
    intro s
    obtain ⟨i,rfl⟩ := d.surjective s
    exact h i
