import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Checked row placements for boards of side fifty.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open Finset
/-- At most eighteen arbitrary two-mark rows can be translated apart. -/
def H1 : Prop :=
  ∀(R : Fin 50 → Finset (Fin 50)) (ys : List (Fin 50)), ys.Nodup → ys.length ≤ 18 → (∀i∈ys,(R i).card=2) → ∃ h : Fin 50 → Fin 50, ∀ i∈(ys.toFinset : Finset (Fin 50)), ∀ j∈(ys.toFinset : Finset (Fin 50)), i≠j →
      Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- One three-mark row fits together with at most fifteen two-mark rows. -/
def H2 : Prop :=
  ∀(R : Fin 50 → Finset (Fin 50)) (x : Fin 50) (ys : List (Fin 50)), (x::ys).Nodup → (R x).card=3 → ys.length ≤ 15 → (∀i∈ys,(R i).card=2) → ∃ h : Fin 50 → Fin 50, ∀ i∈((x::ys).toFinset : Finset (Fin 50)), ∀ j∈((x::ys).toFinset : Finset (Fin 50)), i≠j →
      Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- Two three-mark rows fit together with at most thirteen two-mark rows. -/
def H3 : Prop :=
  ∀(R : Fin 50 → Finset (Fin 50)) (x y : Fin 50) (ys : List (Fin 50)), (x::y::ys).Nodup → (R x).card=3 → (R y).card=3 → ys.length ≤ 13 → (∀i∈ys,(R i).card=2) → ∃ h : Fin 50 → Fin 50, ∀ i∈((x::y::ys).toFinset : Finset (Fin 50)), ∀ j∈((x::y::ys).toFinset : Finset (Fin 50)), i≠j →
      Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- For three through seven triple rows, place up to the maximum required number of pair rows. -/
def H4 : Prop :=
  ∀t : ℕ, 3 ≤ t → t ≤ 7 → ∀(R : Fin 50 → Finset (Fin 50)) (P T : Finset (Fin 50)), Disjoint P T → P.card ≤ 17-2*t → T.card=t → (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) → ∃ h : Fin 50 → Fin 50, ∀ i∈(P ∪ T : Finset (Fin 50)), ∀ j∈(P ∪ T : Finset (Fin 50)), i≠j →
      Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro base1 base2 base3 groups R s r perm
  dsimp only
  intro ok
  obtain ⟨entries,triples,limit⟩:=ok
  have small : ∀(R : (Fin 50)→Finset (Fin 50)) (xs ys : List (Fin 50)), (xs++ys).Nodup → xs.length ≤ 2 →
    ys.length+2*xs.length ≤ 17 → (∀i∈xs,(R i).card=3) → (∀i∈ys,(R i).card=2) →
    ∃ h : Fin 50 → Fin 50, ∀ i∈((xs++ys).toFinset : Finset (Fin 50)), ∀ j∈((xs++ys).toFinset : Finset (Fin 50)), i≠j →
      Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding) := by
    intro R xs ys nd len limit tri pair
    cases xs with
    | nil =>
      exact base1 R ys nd (by simp at limit; omega) pair
    | cons x xs =>
      cases xs with
      | nil =>
        exact base2 R x ys nd (tri x (by simp))
          (by simp at limit; omega) pair
      | cons y xs =>
        have tail : xs=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
        subst xs
        exact base3 R x y ys nd (tri x (by simp))
          (tri y (by simp)) (by simp at limit; omega) pair
  let f := fun i => (R i).card
  let xs := s.toList.filter (fun i=> f i==3)
  let ys := s.toList.filter (fun i=>!(f i==3))
  have split : (xs++ys).Perm s.toList := List.filter_append_perm _ _
  have nd := split.nodup_iff.mpr s.nodup_toList
  have tx (i) (hi:i∈xs) : f i=3 := beq_iff_eq.mp (List.mem_filter.mp hi).2
  have py (i) (hi:i∈ys) : f i=2 := by
    have h:=List.mem_filter.mp hi
    have occ : f i∈r := perm.mem_iff.mpr (List.mem_map_of_mem (f:=f) h.1)
    rcases entries _ occ with e|e
    · exact e
    · simp [e] at h
  have mx : xs.map f=List.replicate xs.length 3 := List.eq_replicate_iff.mpr
    ⟨by simp,fun x hx=> by obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx; exact tx i hi⟩
  have my : ys.map f=List.replicate ys.length 2 := List.eq_replicate_iff.mpr
    ⟨by simp,fun x hx=> by obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx; exact py i hi⟩
  have both : r.Perm ((xs++ys).map f) := perm.trans (split.map f).symm
  rw [List.map_append,mx,my] at both
  have cx : r.count 3=xs.length := by simpa [List.count_replicate] using both.count_eq 3
  have cy : r.count 2=ys.length := by simpa [List.count_replicate] using both.count_eq 2
  have budget : ys.length+2*xs.length ≤ 17 := by omega
  have sets := (List.toFinset_eq_of_perm _ _ split).trans s.toList_toFinset
  rw [←sets]
  by_cases low : xs.length ≤ 2
  · exact small R xs ys nd low budget tx py
  obtain ⟨nx,ny,cross⟩:=List.nodup_append.mp nd
  have pc:=List.toFinset_card_of_nodup ny
  have tc:=List.toFinset_card_of_nodup nx
  have dis : Disjoint ys.toFinset xs.toFinset := disjoint_left.mpr (fun i iy ix=>
    cross i (List.mem_toFinset.mp ix) i (List.mem_toFinset.mp iy) rfl)
  rw [List.toFinset_append,union_comm]
  exact groups xs.length (by omega) (by omega) R _ _ dis (by omega) tc
    (fun i hi=> py i (List.mem_toFinset.mp hi)) (fun i hi=> tx i (List.mem_toFinset.mp hi))
end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
