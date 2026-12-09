import OMAStatements.S_mo_462751

open scoped BigOperators
open OMA.S_mo_462751

namespace OMA.Mo462751

private theorem memN (G : SimpleGraph (Fin 24)) (u t : Fin 24) : t ∈ Nbr G u ↔ G.Adj u t := by
  classical
  simp [Nbr]

private noncomputable def closed (G : SimpleGraph (Fin 24)) (u : Fin 24) : Finset (Fin 24) :=
  insert u (Nbr G u)

private theorem closeM (G : SimpleGraph (Fin 24)) (u t : Fin 24) :
    t ∈ closed G u ↔ t = u ∨ G.Adj u t := by
  simp only [closed, Finset.mem_insert, memN]

private theorem closeSymm (G : SimpleGraph (Fin 24)) (u t : Fin 24) :
    t ∈ closed G u ↔ u ∈ closed G t := by
  simp only [closeM, eq_comm, G.adj_comm]

private theorem cardClosed (G : SimpleGraph (Fin 24))
    (hdeg : ∀ u, (Nbr G u).card = 12) (u : Fin 24) : (closed G u).card = 13 := by
  have hu : u ∉ Nbr G u := by rw [memN]; exact G.irrefl
  rw [closed, Finset.card_insert_of_notMem hu, hdeg]

private theorem loss (G : SimpleGraph (Fin 24)) (hc : ∀ u, (closed G u).card = 13)
    (hn : ∀ u v, G.Adj u v → 7 ≤ (Nbr G u ∩ Nbr G v).card)
    (u v : Fin 24) (h : G.Adj u v) : ((closed G u) \ (closed G v)).card ≤ 4 := by
  let I := Nbr G u ∩ Nbr G v
  have hu : u ∉ I := fun hu => G.irrefl ((memN _ _ _).mp (Finset.mem_inter.mp hu).1)
  have hv : v ∉ I := fun hv => G.irrefl ((memN _ _ _).mp (Finset.mem_inter.mp hv).2)
  have hu' : u ∉ insert v I := by simp [G.ne_of_adj h, hu]
  have hs : insert u (insert v I) ⊆ closed G u ∩ closed G v := by
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · simp [closeM, h.symm]
    · simp [closeM, h]
    · have hx := Finset.mem_inter.mp hx
      simp [closeM, (memN _ _ _).mp hx.1, (memN _ _ _).mp hx.2]
  have hb := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hu', Finset.card_insert_of_notMem hv] at hb
  have hd := Finset.card_sdiff_add_card_inter (closed G u) (closed G v)
  have he := hc u
  have hh := hn u v h
  change 7 ≤ I.card at hh
  omega

private theorem loss_triangle (A B C : Finset (Fin 24)) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  have h : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro t ht
    simp only [Finset.mem_sdiff, Finset.mem_union] at ht ⊢
    by_cases hb : t ∈ B
    · exact Or.inr ⟨hb, ht.2⟩
    · exact Or.inl ⟨ht.1, hb⟩
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

end OMA.Mo462751

open OMA.Mo462751 in
/-- Double-count edges across the cut from the closed neighborhood of one vertex.
The argument is due to the Sol2 worker, who identified the conflicting cut bounds. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462751.main) := by
  classical
  rintro ⟨G,hdeg,hN⟩
  let C := closed G
  have hc : ∀ u, (C u).card = 13 := cardClosed G hdeg
  let v : Fin 24 := 0
  let S := C v
  let T : Finset (Fin 24) := Finset.univ \ S
  have hS : S.card = 13 := hc v
  have hT : T.card = 11 := by
    dsimp only [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), hS]
    decide +kernel
  have cutS (u : Fin 24) (hu : u ∈ S) : (T ∩ C u).card ≤ 4 := by
    have heq : T ∩ C u = C u \ S := by ext x; simp [T, and_comm]
    rw [heq]
    rcases (closeM G v u).mp hu with rfl | hu
    · change (C v \ C v).card ≤ 4
      simp
    · exact loss G hc hN u v (hu.symm)
  have cutT (t : Fin 24) (ht : t ∈ T) : 5 ≤ (S ∩ C t).card := by
    have hout : t ∉ S := (Finset.mem_sdiff.mp ht).2
    have hpool := Finset.card_le_univ (S ∪ C t)
    simp only [Fintype.card_fin] at hpool
    have hun := Finset.card_union_add_card_inter S (C t)
    have htcard := hc t
    obtain ⟨w, hw, hwt⟩ : ∃ w, w ∈ S ∧ w ∈ C t := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (S ∩ C t).card by omega)
      exact ⟨w, (Finset.mem_inter.mp hw).1, (Finset.mem_inter.mp hw).2⟩
    have htw : G.Adj t w := by
      rcases (closeM G t w).mp hwt with rfl | h
      · exact False.elim (hout hw)
      · exact h
    have hvw : G.Adj v w := by
      rcases (closeM G v w).mp hw with rfl | h
      · exact False.elim (hout ((closeSymm G t v).mp hwt))
      · exact h
    have h1 := loss G hc hN v w hvw
    have h2 := loss G hc hN w t (htw.symm)
    have h3 := loss_triangle S (C w) (C t)
    change (S \ C w).card ≤ 4 at h1
    change (C w \ C t).card ≤ 4 at h2
    have he := Finset.card_sdiff_add_card_inter S (C t)
    omega
  have cs (u : Fin 24) : (∑ t ∈ T, if t ∈ C u then (1:ℕ) else 0) = (T ∩ C u).card := by
    rw [Finset.sum_boole]
    congr 1
  have ct (t : Fin 24) : (∑ u ∈ S, if t ∈ C u then (1:ℕ) else 0) = (S ∩ C t).card := by
    rw [Finset.sum_boole]
    have e : S.filter (fun u => t ∈ C u) = S ∩ C t := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact and_congr_right (fun _ => closeSymm G u t)
    simpa only [e, Nat.cast_id]
  have same : (∑ u ∈ S, (T ∩ C u).card) = ∑ t ∈ T, (S ∩ C t).card := by
    simp only [← cs, ← ct]
    exact Finset.sum_comm
  have upper : (∑ u ∈ S, (T ∩ C u).card) ≤ 52 :=
    (Finset.sum_le_sum cutS).trans_eq (by rw [Finset.sum_const, hS]; decide +kernel)
  have lower : 55 ≤ ∑ t ∈ T, (S ∩ C t).card := by
    have hh := Finset.sum_le_sum (s := T) (f := fun _ => 5) cutT
    simpa [Finset.sum_const, hT] using hh
  omega
