import OMAStatements.S_arxiv_2509_16868

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_16868.main := by
  intro a hnn hlc hnz
  -- shifting outward on a positive stretch
  have M : ∀ (d : ℕ) (m : ℤ), (∀ j, m - 1 ≤ j → j ≤ m + d + 1 → 0 < a j) →
      a (m - 1) * a (m + d + 1) ≤ a m * a (m + d) := by
    intro d
    induction d with
    | zero =>
      intro m hpos
      have := hlc m
      simp only [Nat.cast_zero, add_zero]
      simpa [sq] using this
    | succ d ih =>
      intro m hpos
      have h1 := hlc (m + 1)
      have h2 := ih (m + 1) (fun j hj1 hj2 => hpos j (by omega) (by push_cast at hj2 ⊢; omega))
      have p0 := hpos m (by omega) (by push_cast; omega)
      have p1 := hpos (m + 1) (by omega) (by push_cast; omega)
      have pm := hpos (m - 1) le_rfl (by push_cast; omega)
      push_cast at h2 ⊢
      rw [show m + 1 - 1 = m by ring, show m + 1 + 1 = m + 2 by ring] at h1
      rw [show m + 1 - 1 = m by ring, show m + 1 + d + 1 = m + (d + 1) + 1 by ring,
        show m + 1 + d = m + (d + 1) by ring] at h2
      -- want a(m-1) a(m+d+2) ≤ a m a(m+d+1)
      have e1 : a (m - 1) * a (m + 1) ≤ a m ^ 2 := hlc m
      have hprod := mul_le_mul e1 h2 (mul_nonneg (hnn m) (hnn (m + (d + 1) + 1))) (sq_nonneg _)
      have key : a m * a (m + 1) * (a (m - 1) * a (m + (d + 1) + 1)) ≤
          a m * a (m + 1) * (a m * a (m + (d + 1))) := by
        nlinarith [hprod]
      exact le_of_mul_le_mul_left key (mul_pos p0 p1)
  -- main claim for nonnegative shifts
  have main : ∀ (i : ℤ) (n : ℕ), a (i - n) * a (i + n) ≤ a i ^ 2 := by
    intro i n
    by_cases h0 : a (i - n) = 0 ∨ a (i + n) = 0
    · rcases h0 with h0 | h0 <;> rw [h0] <;> simp [sq_nonneg]
    push Not at h0
    have hpos : ∀ j, i - n ≤ j → j ≤ i + n → 0 < a j := by
      intro j hj1 hj2
      rcases (hnn j).lt_or_eq with h | h
      · exact h
      · exfalso
        rcases hj1.lt_or_eq with h1 | h1
        · rcases hj2.lt_or_eq with h2 | h2
          · exact hnz (i - n) j (i + n) h1 h2 h0.1 h0.2 h.symm
          · exact h0.2 (h2 ▸ h.symm)
        · exact h0.1 (h1 ▸ h.symm)
    have chain : ∀ t : ℕ, t ≤ n → a (i - t) * a (i + t) ≤ a i ^ 2 := by
      intro t
      induction t with
      | zero => intro _; simp [sq]
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 := M (2 * t) (i - t) (fun j hj1 hj2 => hpos j (by push_cast at hj1 ⊢; omega)
          (by push_cast at hj2 ⊢; omega))
        push_cast at h2 ⊢
        rw [show i - t + 2 * t + 1 = i + (t + 1) by ring, show i - t - 1 = i - (t + 1) by ring,
          show i - t + 2 * t = i + t by ring] at h2
        linarith
    exact chain n le_rfl
  intro i k
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact main i n
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ -k)
    have := main i n
    rw [show k = -(n : ℤ) by omega]
    rw [show i - -(n : ℤ) = i + n by ring, show i + -(n : ℤ) = i - n by ring, mul_comm]
    exact this
