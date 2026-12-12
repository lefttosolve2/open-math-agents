import OMAStatements.S_mo_368995
import Mathlib

/-!
The truncated index `a + b - 1` only matters when `a = b = 0`, where its coefficient vanishes,
so the Jacobi identity is the polynomial identity. Pairing with `e_{-1}` (index `0`) kills
1-cocycles. For a 2-cocycle, the cocycle identity with `i = 1` (the Euler field) gives
`(m + n - 2) ω m n = (n - m) ω 1 (m + n - 1)`, so `α s = ω 1 s / (s - 1)` works away from
`s = 1`, and `α 1 = ω 0 2 / 2` handles the three pairs with `m + n = 2`. The Godbillon-Vey
cochain vanishes as soon as an argument is at least `3`; every term of its coboundary contains
all four indices, so only indices at most `3` need a finite check. The non-exactness is the
antisymmetry of `β`, and the weight bound is a sum estimate.
-/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_368995.main := by
  have hne : ∀ n : ℕ, ((n + 1 : ℕ) : ℚ) - ((0 : ℕ) : ℚ) ≠ 0 := fun n => by
    rw [Nat.cast_zero, sub_zero]
    exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  have key : ∀ x y z : ℕ, ((y : ℚ) - x) * ((z : ℚ) - ((x + y - 1 : ℕ) : ℚ)) =
      ((y : ℚ) - x) * ((z : ℚ) - ((x : ℚ) + y - 1)) := by
    intro x y z
    rcases Nat.eq_zero_or_pos (x + y) with h | h
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx hy
      simp
    · rw [Nat.cast_sub (by omega : 1 ≤ x + y), Nat.cast_add, Nat.cast_one]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b c
    rw [key a b c, key b c a, key c a b]
    ring
  · intro ω h n
    have h1 := h 0 (n + 1)
    rw [show 0 + (n + 1) - 1 = n by omega] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hne n)
  · intro ωX ωY hX hY _ a b
    have h1 := hX 0 b (a + 1) 0
    rw [show 0 + (a + 1) - 1 = a by omega, add_zero] at h1
    have h2 := hY a 0 0 (b + 1)
    rw [add_zero, show 0 + (b + 1) - 1 = b by omega] at h2
    exact ⟨(mul_eq_zero.1 h1).resolve_left (hne a), (mul_eq_zero.1 h2).resolve_left (hne b)⟩
  · intro ω hanti hcoc
    refine ⟨fun s => if s = 1 then ω 0 2 / 2 else ω 1 s / ((s : ℚ) - 1), fun m n => ?_⟩
    have h00 : ω 0 0 = 0 := by
      have := hanti 0 0
      linarith
    have h11 : ω 1 1 = 0 := by
      have := hanti 1 1
      linarith
    beta_reduce
    by_cases hs : m + n - 1 = 1
    · rw [if_pos hs]
      have : (m = 0 ∧ n = 2) ∨ (m = 1 ∧ n = 1) ∨ (m = 2 ∧ n = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · push_cast
        ring
      · rw [h11]
        simp
      · rw [hanti 2 0]
        push_cast
        ring
    · rw [if_neg hs]
      rcases Nat.eq_zero_or_pos (m + n) with h0 | hpos
      · have hm : m = 0 := by omega
        have hn : n = 0 := by omega
        subst hm hn
        rw [h00]
        simp
      · have hc := hcoc 1 m n
        rw [show 1 + m - 1 = m by omega, show n + 1 - 1 = n by omega, hanti n m,
          hanti (m + n - 1) 1] at hc
        have hne2 : ((m + n - 1 : ℕ) : ℚ) - 1 ≠ 0 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m + n)]
          push_cast
          intro h
          have h3 : ((m + n : ℕ) : ℚ) = 2 := by push_cast; linarith
          have h4 : m + n = 2 := by exact_mod_cast h3
          omega
        rw [mul_div_assoc', eq_div_iff hne2, Nat.cast_sub (by omega : 1 ≤ m + n)]
        push_cast at hc ⊢
        linear_combination hc
  · intro gv
    have hz : ∀ a b c : ℕ, (3 ≤ a ∨ 3 ≤ b ∨ 3 ≤ c) → gv a b c = 0 := by
      intro a b c h
      rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;>
        rcases c with _ | _ | _ | c <;> first | omega | simp [gv]
    refine ⟨?_, ?_, ?_⟩
    · intro i j k
      by_cases hs : i ≤ 2 ∧ j ≤ 2 ∧ k ≤ 2
      · obtain ⟨hi, hj, hk⟩ := hs
        interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num [gv]
      · rw [hz j i k (by omega), hz i j k (by omega), hz i k j (by omega), neg_zero]
        exact ⟨rfl, rfl⟩
    · intro i j k l
      by_cases hs : i ≤ 3 ∧ j ≤ 3 ∧ k ≤ 3 ∧ l ≤ 3
      · obtain ⟨hi, hj, hk, hl⟩ := hs
        interval_cases i <;> interval_cases j <;> interval_cases k <;> interval_cases l <;>
          norm_num [gv]
      · rw [hz (i + j - 1) k l (by omega), hz (i + k - 1) j l (by omega),
          hz (i + l - 1) j k (by omega), hz (j + k - 1) i l (by omega),
          hz (j + l - 1) i k (by omega), hz (k + l - 1) i j (by omega)]
        ring
    · intro β hβ h
      have h11 : β 1 1 = 0 := by
        have := hβ 1 1
        linarith
      have h20 := hβ 2 0
      norm_num [gv] at h
      linarith
  · intro q w hw hsum i
    have hq : 1 ≤ q := Fin.pos i
    have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
    have h2 : ∑ x ∈ Finset.univ.erase i, (-1 : ℤ) ≤ ∑ x ∈ Finset.univ.erase i, w x :=
      Finset.sum_le_sum (fun x _ => hw x)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hq, Nat.cast_one] at h2
    linarith
