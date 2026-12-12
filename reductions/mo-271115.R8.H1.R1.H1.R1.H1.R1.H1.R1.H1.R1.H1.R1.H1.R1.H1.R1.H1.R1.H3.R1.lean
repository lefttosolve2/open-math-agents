import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Split horizontal placement at side 54 by the number of three-mark rows.
Smaller families extend to the largest required number of pairs by adding
temporary rows. Restricting a placement then gives the original family.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open Finset

/-- Place the six maximal families containing two through seven triples. -/
def H1 : Prop :=
  ∀ t p : ℕ, (t,p)∈([(2,15),(3,13),(4,11),(5,9),(6,7),(7,4)]:List (ℕ×ℕ)) →
  ∀ (R : Fin 54 → Finset (Fin 54)) (P T : Finset (Fin 54)), Disjoint P T →
    P.card=p → T.card=t → (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) →
    ∃ h : Fin 54 → Fin 54, ∀ i∈P∪T, ∀ j∈P∪T, i≠j →
    Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
             ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- Any family of at most eighteen pairs has disjoint translates on the 54-cycle. -/
def H2 : Prop :=
  ∀ (R : Fin 54 → Finset (Fin 54)) (P : Finset (Fin 54)), P.card ≤ 18 →
    (∀i∈P,(R i).card=2) →
    ∃ h : Fin 54 → Fin 54, ∀ i∈P, ∀ j∈P, i≠j →
    Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
             ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- Place seventeen pairs and one triple on the 54-cycle. -/
def H3 : Prop :=
  ∀ (R : Fin 54 → Finset (Fin 54)) (P T : Finset (Fin 54)), Disjoint P T →
    P.card=17 → T.card=1 → (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) →
    ∃ h : Fin 54 → Fin 54, ∀ i∈P∪T, ∀ j∈P∪T, i≠j →
    Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
             ((R j).map (Equiv.addRight (h j)).toEmbedding)

theorem main : H1 → H2 → H3 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro multiple pairs single
  let K:=Fin 54
  let Placed (R : K→Finset K) (s : Finset K) : Prop :=
    ∃h : K→K,∀i∈s,∀j∈s,i≠j→Disjoint
      ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding)
  let ExactRows (t p : ℕ) : Prop :=
    ∀(R : K→Finset K) (P T : Finset K), Disjoint P T → P.card=p → T.card=t →
      (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) → Placed R (P∪T)
  have fewer_pairs {t p : ℕ} (solver : ExactRows t p) (space : t+p ≤ 54)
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
  intro R s r perm ready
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
  have bound:xs.length ≤ 7 := by rcases allow with h|h|h <;> omega
  generalize tN:xs.length=t0 at tc allow bound
  interval_cases t0
  · have empty : xs.toFinset=∅ := card_eq_zero.mp tc
    rw [empty,union_empty]
    exact pairs R _ (by rcases allow with h|h|h <;> omega) py'
  · exact fewer_pairs single (by decide : 1+17 ≤ 54) R _ _ dis (by rcases allow with h|h|h <;> omega) tc py' tx'
  · exact fewer_pairs (multiple 2 15 (by decide)) (by decide) R _ _ dis (by rcases allow with h|h|h <;> omega) tc py' tx'
  · exact fewer_pairs (multiple 3 13 (by decide)) (by decide) R _ _ dis (by rcases allow with h|h|h <;> omega) tc py' tx'
  · exact fewer_pairs (multiple 4 11 (by decide)) (by decide) R _ _ dis (by rcases allow with h|h|h <;> omega) tc py' tx'
  · exact fewer_pairs (multiple 5 9 (by decide)) (by decide) R _ _ dis (by rcases allow with h|h|h <;> omega) tc py' tx'
  · exact fewer_pairs (multiple 6 7 (by decide)) (by decide) R _ _ dis (by rcases allow with h|h|h <;> omega) tc py' tx'
  · exact fewer_pairs (multiple 7 4 (by decide)) (by decide) R _ _ dis (by rcases allow with h|h|h <;> omega) tc py' tx'
end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
