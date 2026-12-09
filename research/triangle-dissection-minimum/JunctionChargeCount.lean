import JunctionRayTargets
import LatticeJunctionValence

open Fig8 Finset TriLower.LatticeTable TriLower.DissectionEdges TriLower.JunctionValence
namespace TriLower.JunctionRay

theorem Trace.onOpenSide {p q : Point} {r : Fin 3} {t : Tile} (z : Trace p q r t) :
    OnOpenSide t q.1 q.2 := by
  have a := z.within 0
  have b := z.within 1
  have c := z.within 2
  simp [bary,base] at a b c
  refine ⟨?_,?_,?_⟩
  · unfold insideLattice
    split <;> omega
  · intro vertex
    obtain ⟨i,ei⟩ := (at_corner_iff _ _).mp vertex
    have same {j : Fin 3} (ne : j≠i) : bary q j=base t j := by
      rw [←ei,corner_height,if_neg ne,add_zero]
    by_cases hs : z.start=i
    · have ne : z.finish≠i := hs ▸ z.different.symm
      exact ((z.face _).mp (same ne)).2 rfl
    · exact ((z.face _).mp (same hs)).1 rfl
  · obtain ⟨i,hs,hf⟩ : ∃ i : Fin 3, i≠z.start ∧ i≠z.finish := by
      have pick : ∀ a b : Fin 3, ∃ i, i≠a ∧ i≠b := by decide
      exact pick _ _
    have line := (z.face _).mpr ⟨hs,hf⟩
    fin_cases i <;> simp [bary,base] at line <;> omega

/-- A collection of distinct points, each with m incident tile corners, identifies
that many distinct pairs of a tile and one of its corner labels. -/
theorem corner_block {α : Type*} {m n : ℕ} (T : Fin n → Tile) (p : α ↪ Point)
    (J : α → (Fin m ↪ Fin n)) (hit : ∀ i j, atVertex (T (J i j)) (p i).1 (p i).2) :
    ∃ A : α × Fin m ↪ Fin n × Fin 3, ∀ z, corner (T (A z).1) (A z).2=p z.1 := by
  classical
  choose c hc using fun i j => (at_corner_iff _ _).mp (hit i j)
  let a (z : α × Fin m) := (J z.1 z.2,c z.1 z.2)
  have loc (z : α × Fin m) : corner (T (a z).1) (a z).2=p z.1 := hc z.1 z.2
  refine ⟨⟨a,?_⟩,loc⟩
  rintro ⟨i,j⟩ ⟨v,w⟩ eq
  obtain rfl : i=v := p.injective ((loc (i,j)).symm.trans ((congrArg (fun z : Fin n × Fin 3 => corner (T z.1) z.2) eq).trans (loc (v,w))))
  exact Prod.ext rfl ((J i).injective (congrArg Prod.fst eq))

private theorem disjoint_sum {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (different : ∀ a b, f a ≠ g b) :
    Function.Injective (Sum.elim f g) := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (hf h)
  · exact (different a b h).elim
  · exact (different b a h.symm).elim
  · exact congrArg Sum.inr (hg h)

/-- Combine the sixfold marks, the three-corner junctions they charge, and a
disjoint collection of tile corners on the boundary. -/
theorem charge_count_with_boundary {D n k b : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    (p : Fin k ↪ Point)
    (six : ∀ j, ∃ J : Fin 6 ↪ Fin n, ∀ a, atVertex (T (J a)) (p j).1 (p j).2)
    (W : Fin (3*b) ↪ Fin n × Fin 3)
    (outside : ∀ i, ¬InteriorPoint D (corner (T (W i).1) (W i).2)) : 7*k+2*b ≤ 2*n := by
  classical
  choose J marks using six
  choose q idx inside cornerAt trace using fun u : Fin k × Fin 3 => mismatch_target C (J u.1) (marks u.1) u.2
  let pts := univ.image q
  let A := ↥pts
  let hit (u : Fin k × Fin 3) : A := ⟨q u,mem_image.mpr ⟨u,mem_univ _,rfl⟩⟩
  let loc (j : A) : Point := j.val
  have reach (j : A) : ∃ u, q u=loc j := by
    obtain ⟨u,_,e⟩ := mem_image.mp j.property
    exact ⟨u,e⟩
  have dataAt (j : A) :
      InteriorPoint D (loc j) ∧ (univ.filter (fun i => atVertex (T i) (loc j).1 (loc j).2)).card=3 ∧
      (univ.filter (fun i => OnOpenSide (T i) (loc j).1 (loc j).2)).card=1 := by
    obtain ⟨u,e⟩ := reach j
    rw [←e]
    obtain ⟨trc⟩ := trace u
    exact ⟨inside u,interior_junction_valence C _ _ (inside u).1 (inside u).2.1 (inside u).2.2
      (cornerAt u) ⟨idx u,trc.onOpenSide⟩⟩
  choose owner single using fun j => card_eq_one.mp (dataAt j).2.2
  have own (u : Fin k × Fin 3) : idx u=owner (hit u) := by
    have member : idx u ∈ univ.filter (fun i => OnOpenSide (T i) (loc (hit u)).1 (loc (hit u)).2) :=
      mem_filter.mpr ⟨mem_univ _,(trace u).some.onOpenSide⟩
    simpa [single (hit u)] using member
  obtain ⟨record⟩ := charge_embedding p loc (fun j => T (owner j)) hit
    (fun u => own u ▸ (trace u).some)
  have count := Fintype.card_le_of_injective record record.injective
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at count
  let marked : Fin k ↪ Point := p
  let junction : A ↪ Point := ⟨loc,fun _ _ h => Subtype.ext h⟩
  have cardS (j : A) : Fintype.card {i // atVertex (T i) (loc j).1 (loc j).2}=3 := by
    simpa [Fintype.card_subtype] using (dataAt j).2.1
  let E (j : A) := (Fintype.equivFinOfCardEq (cardS j)).symm
  let G (j : A) : Fin 3 ↪ Fin n := ⟨fun a => (E j a).val,fun _ _ eq => (E j).injective (Subtype.ext eq)⟩
  obtain ⟨M,hm⟩ := corner_block T p J marks
  obtain ⟨N,hn⟩ := corner_block T junction G (fun j a => (E j a).property)
  let atP (z : Fin n × Fin 3) := corner (T z.1) z.2
  have distinct (i : Fin k) (v : A) : p i≠loc v := by
    intro eq
    let f (a : Fin 6) : {j // atVertex (T j) (loc v).1 (loc v).2} := ⟨J i a,eq ▸ marks i a⟩
    have fi : Function.Injective f := fun _ _ eq => (J i).injective (congrArg Subtype.val eq)
    have c := Fintype.card_le_of_injective f fi
    simp [cardS v] at c
  have separate (a : Fin k × Fin 6) (v : A × Fin 3) : M a ≠ N v := by
    intro eq
    exact distinct a.1 v.1 ((hm a).symm.trans ((congrArg atP eq).trans (hn v)))
  have inner : ∀ a : (Fin k × Fin 6) ⊕ (A × Fin 3), ∀ z, Sum.elim M N a ≠ W z := by
    rintro (a|v) z eq
    · change M a = W z at eq
      apply outside z
      rw [←eq,hm]
      exact marked_interior C (J a.1) (marks a.1)
    · change N v = W z at eq
      apply outside z
      rw [←eq,hn]
      exact (dataAt v.1).1
  have all := disjoint_sum (disjoint_sum M.injective N.injective separate) W.injective inner
  have total := Fintype.card_le_of_injective _ all
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at total
  omega

end TriLower.JunctionRay
#print axioms TriLower.JunctionRay.charge_count_with_boundary
