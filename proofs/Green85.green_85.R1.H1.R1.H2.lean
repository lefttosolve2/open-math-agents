import OMAReductions.R_Green85_green_85_R1_H1_R1

-- Step Green85.green_85.R1.H1.R1.H2: hypothesis H2 of reduction Green85.green_85.R1.H1.R1
-- Credit: @sbkoth
-- H2 := ∀ (N : ℕ) (S : Finset (ℕ × ℕ)), S ⊆ Finset.range N ×ˢ Finset.range N →     S.card = ∑ i ∈ Finset.range N, ((Finset.range N).filter fun j => (i, j) ∈ S).card

theorem OMA.solution : OMA.R_Green85_green_85_R1_H1_R1.H2 := by
  unfold OMA.R_Green85_green_85_R1_H1_R1.H2
  intro N S hS
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range N)
    (fun x hx => (Finset.mem_product.mp (hS hx)).1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    obtain ⟨hxS, rfl⟩ := hx
    exact ⟨(Finset.mem_product.mp (hS hxS)).2, by simpa using hxS⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_filter] at hx hy
    exact Prod.ext (hx.2.trans hy.2.symm) hxy
  · intro j hj
    simp only [Finset.mem_filter] at hj
    exact ⟨(i, j), by simp [hj.2], rfl⟩

