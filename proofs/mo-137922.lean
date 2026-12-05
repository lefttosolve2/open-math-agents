import OMAStatements.S_mo_137922
import Mathlib

theorem OMA.aux_card (n : ℕ) (hn : 3 ≤ n) (p : Equiv.Perm (Fin n)) :
    (OMA.S_mo_137922.cycleEdges n p).card = n := by
  unfold OMA.S_mo_137922.cycleEdges
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact p.injective h1
  · have e1 := congrArg Fin.val (p.injective h1)
    have e2 := congrArg Fin.val (p.injective h2)
    rw [coe_finRotate] at e1 e2
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    split_ifs at e1 e2 with c1 c2 c2
    · have := congrArg Fin.val c1
      have := congrArg Fin.val c2
      simp only [Fin.val_last] at *
      omega
    · have := congrArg Fin.val c1
      simp only [Fin.val_last] at *
      omega
    · have := congrArg Fin.val c2
      simp only [Fin.val_last] at *
      omega
    · omega

theorem OMA.aux_count (m : ℕ) (hm : 1 ≤ m) :
    0 < (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
      π (Fin.last m) < Fin.last m)).card ∧
    (m + 1) * (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
      π (Fin.last m) < Fin.last m)).card
      = m * Fintype.card (Equiv.Perm (Fin (m + 1))) := by
  have hFpos : 0 < Fintype.card (Equiv.Perm (Fin (m + 1))) := Fintype.card_pos
  have key : ∀ j : Fin (m + 1),
      (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) => π (Fin.last m) = j)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
        π (Fin.last m) = Fin.last m)).card := by
    intro j
    apply Finset.card_equiv (Equiv.mulLeft (Equiv.swap j (Fin.last m)))
    intro π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft,
      Equiv.Perm.mul_apply]
    constructor
    · intro h
      rw [h, Equiv.swap_apply_left]
    · intro h
      have := congrArg (Equiv.swap j (Fin.last m)) h
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
  have hsum : Fintype.card (Equiv.Perm (Fin (m + 1))) = (m + 1) *
      (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
        π (Fin.last m) = Fin.last m)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun π : Equiv.Perm (Fin (m + 1)) => π (Fin.last m)) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hsplit : (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
      π (Fin.last m) < Fin.last m)).card +
      (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
        π (Fin.last m) = Fin.last m)).card = Fintype.card (Equiv.Perm (Fin (m + 1))) := by
    have hfe : (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
        π (Fin.last m) = Fin.last m)) =
        (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
          ¬ π (Fin.last m) < Fin.last m)) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Fin.last_le_iff]
    rw [hfe, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have h3 : (m + 1) * (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
      π (Fin.last m) < Fin.last m)).card +
      (m + 1) * (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
        π (Fin.last m) = Fin.last m)).card
      = (m + 1) * Fintype.card (Equiv.Perm (Fin (m + 1))) := by
    rw [← Nat.mul_add, hsplit]
  rw [← hsum, Nat.succ_mul m (Fintype.card (Equiv.Perm (Fin (m + 1))))] at h3
  have h4 : (m + 1) * (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
      π (Fin.last m) < Fin.last m)).card
      = m * Fintype.card (Equiv.Perm (Fin (m + 1))) := by omega
  refine ⟨?_, h4⟩
  rcases Nat.eq_zero_or_pos (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
      π (Fin.last m) < Fin.last m)).card with h0 | h0
  · rw [h0, Nat.mul_zero] at h4
    have : 0 < m * Fintype.card (Equiv.Perm (Fin (m + 1))) := Nat.mul_pos (by omega) hFpos
    omega
  · exact h0

theorem OMA.solution : type_of% @OMA.S_mo_137922.main := by
  intro n m hn hm e
  classical
  have hcard : ∀ t : OMA.S_mo_137922.Tour n, t.val.card = n := by
    intro t
    obtain ⟨p, hp⟩ := t.2
    rw [← hp]
    exact OMA.aux_card n (by omega) p
  refine ⟨fun a => if a ∈ (e (Fin.last m)).val then 1 else 2, ?_, ?_, OMA.aux_count m hm⟩
  · intro a
    by_cases h : a ∈ (e (Fin.last m)).val <;> simp [h]
  · intro i hi
    have hne : (e i).val ≠ (e (Fin.last m)).val := by
      intro h
      exact hi (e.injective (Subtype.ext h))
    have hns : ¬ (e i).val ⊆ (e (Fin.last m)).val := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard]))
    obtain ⟨a₀, ha₀, ha₀'⟩ := Finset.not_subset.mp hns
    simp only [OMA.S_mo_137922.cost]
    have h1 : ∑ a ∈ (e (Fin.last m)).val,
        (if a ∈ (e (Fin.last m)).val then 1 else 2 : ℕ) = n := by
      rw [Finset.sum_congr rfl (fun a ha => if_pos ha)]
      simp [hcard]
    have h2 : n < ∑ a ∈ (e i).val, (if a ∈ (e (Fin.last m)).val then 1 else 2 : ℕ) := by
      calc n = ∑ a ∈ (e i).val, 1 := by simp [hcard]
        _ < _ := Finset.sum_lt_sum (fun a _ => by split_ifs <;> omega)
            ⟨a₀, ha₀, by simp [ha₀']⟩
    rw [h1]
    exact h2
