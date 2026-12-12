import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Place the maximal families of pairs at each possible triple count.
Smaller families follow by adding temporary row labels and then removing them.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open Finset

/-- Maximal row families with 0 to 2 triples. -/
def H1 : Prop :=
  ∀(R : Fin 52→Finset (Fin 52)) (P T : Finset (Fin 52)), Disjoint P T →
  ((P.card=17 ∧ T.card=0) ∨ (P.card=16 ∧ T.card=1) ∨ (P.card=14 ∧ T.card=2)) →
  (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) →
  ∃h:Fin 52→Fin 52,∀i∈P∪T,∀j∈P∪T,i≠j →
    Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
             ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- Maximal row families with 3 to 5 triples. -/
def H2 : Prop :=
  ∀(R : Fin 52→Finset (Fin 52)) (P T : Finset (Fin 52)), Disjoint P T →
  ((P.card=12 ∧ T.card=3) ∨ (P.card=10 ∧ T.card=4) ∨ (P.card=7 ∧ T.card=5)) →
  (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) →
  ∃h:Fin 52→Fin 52,∀i∈P∪T,∀j∈P∪T,i≠j →
    Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
             ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- Maximal row families with 6 to 8 triples. -/
def H3 : Prop :=
  ∀(R : Fin 52→Finset (Fin 52)) (P T : Finset (Fin 52)), Disjoint P T →
  ((P.card=5 ∧ T.card=6) ∨ (P.card=3 ∧ T.card=7) ∨ (P.card=0 ∧ T.card=8)) →
  (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) →
  ∃h:Fin 52→Fin 52,∀i∈P∪T,∀j∈P∪T,i≠j →
    Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
             ((R j).map (Equiv.addRight (h j)).toEmbedding)

theorem main : H1 → H2 → H3 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro first second third
  let K:=Fin 52
  let Placed (R : K→Finset K) (s : Finset K) := ∃h:K→K,∀i∈s,∀j∈s,i≠j→
    Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding)
  let ExactRows (t p : ℕ) := ∀(R : K→Finset K) (P T : Finset K), Disjoint P T → P.card=p → T.card=t →
    (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) → Placed R (P∪T)
  have fewer_pairs {t p : ℕ} (solver : ExactRows t p) (space : t+p ≤ 52)
      (R : K→Finset K) (P T : Finset K) (dis : Disjoint P T) (pc : P.card ≤ p) (tc : T.card=t)
      (two : ∀i∈P,(R i).card=2) (three : ∀i∈T,(R i).card=3) : Placed R (P∪T) := by
    classical
    have subset : P⊆Tᶜ := fun _ hi=> mem_compl.mpr (disjoint_left.mp dis hi)
    have room : p ≤ Tᶜ.card := by rw [card_compl,Fintype.card_fin,tc]; omega
    obtain ⟨U,sub,away,uc⟩:=exists_subsuperset_card_eq subset pc room
    let RR (i:K) : Finset K := if i∈P∪T then R i else {0,1}
    have same (i : K) (hi:i∈P∪T) : RR i=R i := if_pos hi
    have clear : Disjoint U T := disjoint_left.mpr (fun _ hi=> mem_compl.mp (away hi))
    obtain ⟨h,hh⟩:=solver RR U T clear uc tc (by
      intro i hi
      by_cases inside:i∈P
      · rw [same i (mem_union_left _ inside)]
        exact two i inside
      · have outside : i∉P∪T := fun hx=>(mem_union.mp hx).elim inside (disjoint_left.mp clear hi)
        rw [show RR i=({0,1}:Finset K) from if_neg outside]
        decide) (fun i hi=> by rw [same i (mem_union_right _ hi)]; exact three i hi)
    have keep : P∪T⊆U∪T := fun _ hi=>(mem_union.mp hi).elim
      (fun hp=> mem_union_left _ (sub hp)) (mem_union_right _)
    refine ⟨h,fun i hi j hj ne=>?_⟩
    simpa only [same i hi,same j hj] using hh i (keep hi) j (keep hj) ne
  intro R s r perm _ ready
  obtain ⟨entries,allow⟩:=ready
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
  have sets := (List.toFinset_eq_of_perm _ _ split).trans s.toList_toFinset
  rw [←sets]
  obtain ⟨nx,ny,cross⟩:=List.nodup_append.mp nd
  have pc:=List.toFinset_card_of_nodup ny
  have tc:=List.toFinset_card_of_nodup nx
  have dis : Disjoint ys.toFinset xs.toFinset := disjoint_left.mpr (fun i iy ix=>
    cross i (List.mem_toFinset.mp ix) i (List.mem_toFinset.mp iy) rfl)
  rw [List.toFinset_append,union_comm]

  have py' (i) (hi:i∈ys.toFinset) := py i (List.mem_toFinset.mp hi)
  have tx' (i) (hi:i∈xs.toFinset) := tx i (List.mem_toFinset.mp hi)
  rw [cy,cx] at allow
  have bound : xs.length ≤ 8 := by rcases allow with h|h|h <;> omega
  generalize ht : xs.length=t0 at tc allow bound
  interval_cases t0
  · have solve : ExactRows 0 17 := fun R P T dis pc tc=> first R P T dis (Or.inl ⟨pc,tc⟩)
    exact fewer_pairs solve (by decide) R _ _ dis (by rcases allow with h|h|h <;> omega) tc py' tx'
  · have solve : ExactRows 1 16 := fun R P T dis pc tc=> first R P T dis (Or.inr (Or.inl ⟨pc,tc⟩))
    exact fewer_pairs solve (by decide) R _ _ dis (by rcases allow with h|h|h <;> omega) tc py' tx'
  · have solve : ExactRows 2 14 := fun R P T dis pc tc=> first R P T dis (Or.inr (Or.inr ⟨pc,tc⟩))
    exact fewer_pairs solve (by decide) R _ _ dis (by rcases allow with h|h|h <;> omega) tc py' tx'
  · have solve : ExactRows 3 12 := fun R P T dis pc tc=> second R P T dis (Or.inl ⟨pc,tc⟩)
    exact fewer_pairs solve (by decide) R _ _ dis (by rcases allow with h|h|h <;> omega) tc py' tx'
  · have solve : ExactRows 4 10 := fun R P T dis pc tc=> second R P T dis (Or.inr (Or.inl ⟨pc,tc⟩))
    exact fewer_pairs solve (by decide) R _ _ dis (by rcases allow with h|h|h <;> omega) tc py' tx'
  · have solve : ExactRows 5 7 := fun R P T dis pc tc=> second R P T dis (Or.inr (Or.inr ⟨pc,tc⟩))
    exact fewer_pairs solve (by decide) R _ _ dis (by rcases allow with h|h|h <;> omega) tc py' tx'
  · have solve : ExactRows 6 5 := fun R P T dis pc tc=> third R P T dis (Or.inl ⟨pc,tc⟩)
    exact fewer_pairs solve (by decide) R _ _ dis (by rcases allow with h|h|h <;> omega) tc py' tx'
  · have solve : ExactRows 7 3 := fun R P T dis pc tc=> third R P T dis (Or.inr (Or.inl ⟨pc,tc⟩))
    exact fewer_pairs solve (by decide) R _ _ dis (by rcases allow with h|h|h <;> omega) tc py' tx'
  · have solve : ExactRows 8 0 := fun R P T dis pc tc=> third R P T dis (Or.inr (Or.inr ⟨pc,tc⟩))
    exact fewer_pairs solve (by decide) R _ _ dis (by rcases allow with h|h|h <;> omega) tc py' tx'
end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
