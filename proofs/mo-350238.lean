import OMAStatements.S_mo_350238
import Mathlib

theorem OMA.X_mo_350238.sign_eq_signAux {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [Equiv.Perm.sign_mul, Equiv.Perm.signAux_mul, Equiv.Perm.sign_swap hxy,
      Equiv.Perm.signAux_swap hxy, ih]

theorem OMA.X_mo_350238.sign_rev (n : ℕ) :
    Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) = (-1) ^ (Equiv.Perm.finPairsLT n).card := by
  rw [OMA.X_mo_350238.sign_eq_signAux, Equiv.Perm.signAux]
  rw [Finset.prod_congr rfl (g := fun _ => (-1 : ℤˣ)) (fun x hx => by
    rw [Equiv.Perm.mem_finPairsLT] at hx
    rw [if_pos]
    simp only [Fin.revPerm_apply]
    exact (Fin.rev_lt_rev.2 hx).le)]
  rw [Finset.prod_const]

theorem OMA.X_mo_350238.card_pairs (n : ℕ) : (Equiv.Perm.finPairsLT n).card * 2 = n * (n - 1) := by
  rw [Equiv.Perm.finPairsLT, Finset.card_sigma]
  simp only [Finset.card_attachFin, Finset.card_range]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id_mul_two]

open OMA.S_mo_350238 in
theorem OMA.solution : type_of% @OMA.S_mo_350238.main := by
  intro n _ hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show Subgroup.closure ({Equiv.addRight (1 : Fin (m + 1)), Equiv.neg (Fin (m + 1))} :
      Set (Equiv.Perm (Fin (m + 1)))) ≤ alternatingGroup (Fin (m + 1)) ↔ (m + 1) % 4 = 1
  have hrot : (Equiv.addRight (1 : Fin (m + 1)) : Equiv.Perm (Fin (m + 1))) = finRotate (m + 1) := by
    ext i
    simp only [Equiv.coe_addRight]
    rw [finRotate_succ_apply]
  have hneg : (Equiv.neg (Fin (m + 1)) : Equiv.Perm (Fin (m + 1))) =
      (finRotate (m + 1) * Fin.revPerm : Equiv.Perm (Fin (m + 1))) := by
    ext i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply, finRotate_succ_apply,
      Equiv.neg_apply]
    rw [Fin.coe_neg, Fin.val_add, Fin.val_rev, Fin.val_one']
    have hi := i.isLt
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
    · rw [h0]
      simp
    · rw [Nat.mod_eq_of_lt (show m + 1 - i < m + 1 by omega)]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · omega
      · rw [Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]
        rw [show m + 1 - (↑i + 1) + 1 = m + 1 - ↑i by omega]
        exact (Nat.mod_eq_of_lt (by omega)).symm
  have hs1 : Equiv.Perm.sign (Equiv.addRight (1 : Fin (m + 1)) : Equiv.Perm (Fin (m + 1))) =
      (-1) ^ m := by
    rw [hrot]
    exact (sign_finRotate (m + 1)).trans (by simp)
  have hs2 : Equiv.Perm.sign (Equiv.neg (Fin (m + 1)) : Equiv.Perm (Fin (m + 1))) =
      (-1) ^ m * (-1) ^ (Equiv.Perm.finPairsLT (m + 1)).card := by
    rw [hneg]
    rw [Equiv.Perm.sign_mul, sign_finRotate, OMA.X_mo_350238.sign_rev]
    simp
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, Equiv.Perm.mem_alternatingGroup, hs1, hs2,
    ← pow_add, neg_one_pow_eq_one_iff_even hne, neg_one_pow_eq_one_iff_even hne]
  have hc := OMA.X_mo_350238.card_pairs (m + 1)
  set c := (Equiv.Perm.finPairsLT (m + 1)).card
  simp only [Nat.add_sub_cancel] at hc
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ m = 4 * j + r := ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have hc' : c = 2 * (4 * j * j + 2 * j * r + j) + r * (r + 1) / 2 := by
    have : (4 * j + r + 1) * (4 * j + r) = 2 * (2 * (4 * j * j + 2 * j * r + j)) + r * (r + 1) := by ring
    rw [this] at hc
    interval_cases r <;> omega
  generalize 4 * j * j + 2 * j * r + j = K at hc'
  rw [hc']
  interval_cases r <;> simp only [Nat.even_add, Nat.even_iff] <;> omega
