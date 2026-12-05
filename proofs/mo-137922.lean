import OMAStatements.S_mo_137922

namespace OMA.S_mo_137922

lemma rot_rot_ne {n : ℕ} (hn : 3 ≤ n) (j : Fin n) : finRotate n (finRotate n j) ≠ j := by
  intro h
  have h1 : (finRotate n (finRotate n j)).val = ((j.val + 1 + 1) % n) := by
    have : ∀ k : Fin n, (finRotate n k).val = (k.val + 1) % n := by
      intro k
      rcases n with _ | n
      · exact k.elim0
      · rw [coe_finRotate]
        have := k.isLt
        by_cases hk : k.val = n
        · simp [Fin.ext_iff, hk]
        · rw [if_neg (by simpa [Fin.ext_iff] using hk), Nat.mod_eq_of_lt (by omega)]
    rw [this, this, Nat.mod_add_mod]
  rw [h] at h1
  have := j.isLt
  rcases Nat.lt_or_ge (j.val + 2) n with h2 | h2
  · rw [Nat.mod_eq_of_lt h2] at h1; omega
  · have : j.val + 2 = n ∨ j.val + 2 = n + 1 := by omega
    rcases this with h3 | h3
    · rw [h3, Nat.mod_self] at h1; omega
    · rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h1; omega

lemma card_cycle {n : ℕ} (hn : 3 ≤ n) (p : Equiv.Perm (Fin n)) : (cycleEdges n p).card = n := by
  unfold cycleEdges
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact p.injective h1
  · have a := p.injective h1
    have b := p.injective h2
    exfalso
    apply rot_rot_ne hn j
    rw [← a]; exact b


lemma fiber_card {m : ℕ} (v : Fin (m+1)) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin (m+1)) => π (Fin.last m) = v)).card
    = (Finset.univ.filter (fun π : Equiv.Perm (Fin (m+1)) => π (Fin.last m) = Fin.last m)).card := by
  apply Finset.card_nbij' (fun π => Equiv.swap v (Fin.last m) * π) (fun π => Equiv.swap v (Fin.last m) * π)
  · intro π hπ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
    simp [hπ]
  · intro π hπ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
    rw [Equiv.Perm.mul_apply, hπ, Equiv.swap_apply_right]
  · intro π _; simp [← mul_assoc]
  · intro π _; simp [← mul_assoc]

lemma perm_count (m : ℕ) (hm : 1 ≤ m) :
    let earlier := Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
            π (Fin.last m) < Fin.last m)
    0 < earlier.card ∧
    (m + 1) * earlier.card = m * Fintype.card (Equiv.Perm (Fin (m + 1))) := by
  intro earlier
  set c := (Finset.univ.filter (fun π : Equiv.Perm (Fin (m+1)) => π (Fin.last m) = Fin.last m)).card with hc
  have hcpos : 0 < c := by
    apply Finset.card_pos.mpr
    exact ⟨1, by simp⟩
  have htot : Fintype.card (Equiv.Perm (Fin (m + 1))) = (m+1) * c := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin (m+1)) => π (Fin.last m)) (t := Finset.univ) (by simp)]
    simp only [fiber_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rfl
  have hear : earlier.card = m * c := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin (m+1)) => π (Fin.last m)) (s := earlier) (t := Finset.univ.filter (fun v : Fin (m+1) => v < Fin.last m)) (by
      intro π hπ; simpa [earlier] using hπ)
    rw [h]
    have : ∀ v ∈ Finset.univ.filter (fun v : Fin (m+1) => v < Fin.last m),
        (earlier.filter (fun π => π (Fin.last m) = v)).card = c := by
      intro v hv
      rw [hc, ← fiber_card v]
      congr 1
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, earlier] at hv ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hv, h⟩
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    congr 1
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio, Fin.val_last]
  refine ⟨?_, ?_⟩
  · rw [hear]; exact Nat.mul_pos (by omega) hcpos
  · rw [hear, htot]; ring

lemma tour_card {n : ℕ} (hn : 3 ≤ n) (t : Tour n) : t.val.card = n := by
  obtain ⟨p, hp⟩ := t.property
  rw [← hp]; exact card_cycle hn p

lemma tour_better {n : ℕ} (hn : 3 ≤ n) (T : Tour n) :
    ∃ w : Sym2 (Fin n) → ℕ, (∀ a, w a = 1 ∨ w a = 2) ∧ ∀ t : Tour n, t ≠ T → cost w T < cost w t := by
  classical
  refine ⟨fun a => if a ∈ T.val then 1 else 2, fun a => by by_cases h : a ∈ T.val <;> simp [h], ?_⟩
  intro t ht
  have hT : cost (fun a => if a ∈ T.val then 1 else 2) T = n := by
    unfold cost
    rw [Finset.sum_congr rfl (fun a ha => if_pos ha)]
    simp [tour_card hn T]
  have ht' : cost (fun a => if a ∈ T.val then 1 else 2) t
      = t.val.card + (t.val.filter (fun a => a ∉ T.val)).card := by
    unfold cost
    rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : a ∈ T.val <;> simp [h]
  have hne : (t.val.filter (fun a => a ∉ T.val)).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    have hsub : t.val ⊆ T.val := fun a ha => by simpa using hcon ha
    exact ht (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [tour_card hn T, tour_card hn t])))
  rw [hT, ht', tour_card hn t]
  have := Finset.card_pos.mpr hne
  omega

end OMA.S_mo_137922

open OMA.S_mo_137922 in
theorem OMA.solution : type_of% @OMA.S_mo_137922.main := by
  intro n m hn hm e
  obtain ⟨w, hw, hb⟩ := tour_better (by omega) (e (Fin.last m))
  refine ⟨w, hw, ?_, perm_count m hm⟩
  intro i hi
  exact hb _ (fun h => hi (e.injective h))
