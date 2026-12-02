import OMAStatements.S_mo_107955

open OMA.S_mo_107955 Finset Function

theorem OMA.solution : type_of% @OMA.S_mo_107955.main := by
  intro n k G _
  classical
  let nbr (s : Finset (Fin n)) (u : Fin n) := s.filter (G.Adj u)
  let pot (s : Finset (Fin n)) := ∑ u ∈ s, gain k (nbr s u).card
  have hstep (d : ℕ) : gain k d + d * (gain k d - gain k (d - 1)) = (min k d : ℕ) := by
    cases d with
    | zero => simp [gain]
    | succ d => simp only [Nat.succ_sub_one, gain, sum_range_succ (n := d + 1)]; push_cast; field_simp <;> ring
  have build (s : Finset (Fin n)) :
      ∃ (r : Fin n → ℕ) (b : Fin n → Finset (Fin n)),
        (∀ u ∈ s, r u < s.card ∧ (b u).card ≤ k ∧ ∀ w ∈ b u, w ∈ s ∧ G.Adj u w ∧ r w < r u) ∧
        pot s ≤ ∑ u ∈ s, ((b u).card : ℚ) := by
    induction s using strongInduction with
    | H s ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨fun _ => 0, fun _ => ∅, by simp, by simp [pot]⟩
      let loss (u : Fin n) := gain k (nbr s u).card - gain k ((nbr s u).card - 1)
      have hbal (v : Fin n) (hv : v ∈ s) :
          pot s - pot (s.erase v) = gain k (nbr s v).card + ∑ u ∈ s, if G.Adj u v then loss u else 0 := by
        have hev (u : Fin n) : gain k (nbr (s.erase v) u).card =
            gain k (nbr s u).card - if G.Adj u v then loss u else 0 := by
          have hn : nbr (s.erase v) u = (nbr s u).erase v := by ext; simp [nbr]; tauto
          rw [hn]
          by_cases h : G.Adj u v
          · rw [card_erase_of_mem (mem_filter.mpr ⟨hv, h⟩)]; simp [h, loss, nbr]
          · simp [h, erase_eq_of_notMem (by simp [nbr, h] : v ∉ nbr s u)]
        have h0 := sum_erase_add s (fun u => gain k (nbr s u).card) hv
        have h1 := sum_erase_add s (fun u => if G.Adj u v then loss u else 0) hv
        simp only [G.loopless.irrefl, if_false, add_zero] at h1
        dsimp only [pot]; simp_rw [hev, sum_sub_distrib]; linarith
      have htot : ∑ v ∈ s, (pot s - pot (s.erase v)) = ∑ v ∈ s, ((min k (nbr s v).card : ℕ) : ℚ) := by
        rw [sum_congr rfl hbal, sum_add_distrib, sum_comm (s := s) (t := s), ← sum_add_distrib]
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]; exact hstep _
      obtain ⟨v, hv, hle⟩ := exists_le_of_sum_le hs htot.le
      obtain ⟨r, b, hb, hpot⟩ := ih (s.erase v) (erase_ssubset hv)
      obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq (s := nbr s v) (min_le_right k _)
      refine ⟨update r v (s.erase v).card, update b v B, fun u hu => ?_, ?_⟩
      · rcases eq_or_ne u v with rfl | he
        · simp only [update_self]
          refine ⟨card_lt_card (erase_ssubset hv), hcard.le.trans (min_le_left _ _), fun w hw => ?_⟩
          obtain ⟨hws, hadj⟩ := mem_filter.mp (hB hw)
          have hwv : w ≠ u := (G.ne_of_adj hadj).symm
          simpa [hwv] using ⟨hws, hadj, (hb w (mem_erase.mpr ⟨hwv, hws⟩)).1⟩
        · obtain ⟨hr, hk, hh⟩ := hb u (mem_erase.mpr ⟨he, hu⟩)
          simp only [update_of_ne he]
          refine ⟨hr.trans (card_lt_card (erase_ssubset hv)), hk, fun w hw => ?_⟩
          obtain ⟨hw', ha, ho⟩ := hh w hw
          simpa [(mem_erase.mp hw').1] using ⟨mem_of_mem_erase hw', ha, ho⟩
      · have hsum := sum_erase_add s (fun u => ((update b v B u).card : ℚ)) hv
        rw [sum_congr rfl (g := fun u => ((b u).card : ℚ)) fun u hu => by simp [(mem_erase.mp hu).1], update_self, hcard] at hsum
        linarith
  obtain ⟨r, b, hb, h⟩ := build univ
  refine ⟨r, b, fun v => ⟨(hb v (mem_univ _)).2.1, fun u hu => ((hb v (mem_univ _)).2.2 u hu).2⟩, ?_⟩
  have hd (v : Fin n) : (nbr univ v).card = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree v]; congr 1; ext; simp [nbr]
  simpa [pot, hd] using h
