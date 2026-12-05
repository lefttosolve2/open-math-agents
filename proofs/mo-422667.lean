import OMAStatements.S_mo_422667
import Mathlib

/-!
Part 1: natural solutions cast to rational ones; conversely, multiply a positive rational
solution by the product N of all denominators, which turns each coordinate into a positive
natural number num * (N / den). Part 2: the equations force s = 4 r and 2 q = 11 r, so r is
even and k = r / 2 works; omega does the arithmetic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_422667.main := by
  refine ⟨fun {E L R} _ _ a b => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, y, hx, hy, h⟩
    obtain ⟨N, hN, hdx, hdy⟩ : ∃ N : ℕ, 0 < N ∧ (∀ i, (x i).den ∣ N) ∧ ∀ j, (y j).den ∣ N :=
      ⟨(∏ i, (x i).den) * (∏ j, (y j).den),
        Nat.mul_pos (Finset.prod_pos fun i _ => (x i).den_pos)
          (Finset.prod_pos fun j _ => (y j).den_pos),
        fun i => dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _,
        fun j => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _⟩
    have key : ∀ q : ℚ, 0 < q → q.den ∣ N → ∃ n : ℕ, 0 < n ∧ (n : ℚ) = q * N := by
      intro q hq hd
      obtain ⟨m, hm⟩ := hd
      have hnum : 0 < q.num := Rat.num_pos.mpr hq
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, mul_zero] at hm
          omega
        · exact h0
      have ht : 0 < q.num.toNat := by omega
      refine ⟨q.num.toNat * m, Nat.mul_pos ht hm0, ?_⟩
      have h1 : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
        have : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg hnum.le
        exact_mod_cast this
      rw [hm, Nat.cast_mul, Nat.cast_mul, h1, ← mul_assoc, Rat.mul_den_eq_num]
    have hxk : ∀ i, ∃ n : ℕ, 0 < n ∧ (n : ℚ) = x i * N := fun i => key _ (hx i) (hdx i)
    have hyk : ∀ j, ∃ n : ℕ, 0 < n ∧ (n : ℚ) = y j * N := fun j => key _ (hy j) (hdy j)
    choose X hXpos hX using hxk
    choose Y hYpos hY using hyk
    refine ⟨X, Y, hXpos, hYpos, fun e => ?_⟩
    have : (∑ i, (a e i : ℚ) * (X i : ℚ)) = ∑ j, (b e j : ℚ) * (Y j : ℚ) := by
      simp only [hX, hY, ← mul_assoc]
      rw [← Finset.sum_mul, ← Finset.sum_mul, h e]
    exact_mod_cast this
  · rintro ⟨x, y, hx, hy, h⟩
    refine ⟨fun i => (x i : ℚ), fun j => (y j : ℚ), fun i => ?_, fun j => ?_, fun e => ?_⟩
    · show (0 : ℚ) < x i
      exact_mod_cast hx i
    · show (0 : ℚ) < y j
      exact_mod_cast hy j
    · show ∑ i, (a e i : ℚ) * (x i : ℚ) = ∑ j, (b e j : ℚ) * (y j : ℚ)
      exact_mod_cast h e
  · intro p q r s
    constructor
    · rintro ⟨hp, hq, hr, hs, h1, h2, h3⟩
      exact ⟨r / 2, by omega, by omega, by omega, by omega, by omega⟩
    · rintro ⟨k, hk, rfl, rfl, rfl, rfl⟩
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
