import OMAStatements.S_oeis_a268318

namespace OMA.A268318H

open OMA.S_oeis_a268318

theorem total_eq (h w : ℕ) (hw : 0 < w) (hc : Nat.Coprime h w) :
    total h w = h + (w - 1) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have : w = 1 := by simpa using hc.symm
    subst this
    simp [total]
  unfold total diagonalRow
  have hw0 : w ≠ 0 := by omega
  simp only [hw0, if_false]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  congr 1
  set A := (Finset.Ioo 0 w).filter (fun j => ¬ w ∣ j * h) with hA
  have hA' : A = Finset.Ioo 0 w := by
    apply Finset.filter_true_of_mem
    intro j hj
    rw [Finset.mem_Ioo] at hj
    intro hd
    have : w ∣ j := (Nat.Coprime.dvd_of_dvd_mul_right hc.symm hd)
    have := Nat.le_of_dvd hj.1 this
    omega
  have hmap : ∀ j ∈ A, j * h / w ∈ Finset.range h := by
    intro j hj
    rw [hA'] at hj
    rw [Finset.mem_Ioo] at hj
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (by omega)]
    nlinarith [hj.2]
  have := Finset.card_eq_sum_card_fiberwise hmap
  rw [← this, hA']
  simp

theorem fib_coprime (n : ℕ) : Nat.Coprime (Nat.fib (n+1)) (Nat.fib n) :=
  (Nat.fib_coprime_fib_succ n).symm

theorem main' : ∀ n : ℕ,
    total (Nat.fib (n+1)) (Nat.fib n) = Nat.fib (n+2)-1 ∧
    total (Nat.fib n) (Nat.fib (n+1)) = Nat.fib (n+2)-1 ∧
    voids (n+1) = voids n + 2 * (Nat.fib (n+1)).choose 2 := by
  have key1 : ∀ n, total (Nat.fib (n+1)) (Nat.fib n) = Nat.fib (n+2) - 1 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [total, diagonalRow]
    · have := Nat.fib_pos.2 hn
      rw [total_eq _ _ (Nat.fib_pos.2 hn) (fib_coprime n), Nat.fib_add_two]
      omega
  have key2 : ∀ n, total (Nat.fib n) (Nat.fib (n+1)) = Nat.fib (n+2) - 1 := by
    intro n
    rw [total_eq _ _ (Nat.fib_pos.2 (by omega)) (Nat.fib_coprime_fib_succ n), Nat.fib_add_two]
    have := Nat.fib_pos.2 (show 0 < n + 1 by omega)
    omega
  intro n
  refine ⟨key1 n, key2 n, ?_⟩
  unfold voids
  rw [key1 (n+1), key1 n]
  have e1 : Nat.fib (n+1+2) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
  have e2 : Nat.fib (n+2) = Nat.fib (n+1) + Nat.fib n := by rw [Nat.fib_add_two, add_comm]
  have ch : 2 * (Nat.fib (n+1)).choose 2 = Nat.fib (n+1) * (Nat.fib (n+1) - 1) := by
    rw [Nat.choose_two_right]
    have := Nat.even_mul_pred_self (Nat.fib (n+1))
    rw [Nat.mul_div_cancel']
    exact (even_iff_two_dvd.1 this)
  rw [ch, e1, e2]
  have hx : Nat.fib n = 0 → Nat.fib (n+1) = 1 := by
    intro h0
    have : n = 0 := by simpa using h0
    subst this
    simp
  have p1 := Nat.fib_pos.2 (show 0 < n + 1 by omega)
  generalize Nat.fib n = x at *
  generalize Nat.fib (n+1) = y at *
  rcases Nat.eq_zero_or_pos x with rfl | hxp
  · have := hx rfl
    subst this
    simp
  · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
    have A : (b + 1 + (x' + 1)) * (b + 1) = (b + 1) * (x' + 1) + (b + 1) * (b + 1) := by ring
    have B : b + 1 + (b + 1 + (x' + 1)) - 1 = x' + 2 * b + 2 := by omega
    have C : b + 1 + (x' + 1) - 1 = x' + b + 1 := by omega
    have D : b + 1 - 1 = b := by omega
    have h3 : (b + 1) * (x' + 1) = b * x' + b + x' + 1 := by ring
    have h6 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by ring
    have h7 : (b + 1) * b = b * b + b := by ring
    rw [A, B, C, D, h3, h6, h7]
    generalize b * x' = P
    generalize b * b = Q
    omega

end OMA.A268318H

theorem OMA.solution : type_of% @OMA.S_oeis_a268318.main := OMA.A268318H.main'
