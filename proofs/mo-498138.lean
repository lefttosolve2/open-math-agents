import OMAStatements.S_mo_498138

-- Both sides say: for every x there is n ≥ x with n * n + 1 prime. A number N ≥ 2 is a product
-- (u + 2) * (v + 2) exactly when it is not prime; on the left we start from x + 1 so that n ≥ 1.

theorem OMA.solution : type_of% @OMA.S_mo_498138.main := by
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := h (x + 1)
    refine ⟨x + 1 + y, by omega, ?_⟩
    by_contra hnp
    have h1 : 1 ≤ x + 1 + y := by omega
    have h2 : 2 ≤ (x + 1 + y) * (x + 1 + y) + 1 := by nlinarith
    obtain ⟨m, ⟨c, hc⟩, hm2, hmlt⟩ := Nat.exists_dvd_of_not_prime2 h2 hnp
    have hc2 : 2 ≤ c := by
      by_contra hlt
      have hc' : c = 0 ∨ c = 1 := by omega
      rcases hc' with rfl | rfl
      · simp at hc
      · rw [mul_one] at hc
        rw [hc] at hmlt
        exact lt_irrefl _ hmlt
    apply hy (m - 2) (c - 2)
    have e1 : m - 2 + 2 = m := by omega
    have e2 : c - 2 + 2 = c := by omega
    rw [e1, e2]
    exact hc
  · intro h x
    obtain ⟨n, hn, hp⟩ := h x
    refine ⟨n - x, fun u v heq => ?_⟩
    have e : x + (n - x) = n := by omega
    rw [e] at heq
    have hd : (u + 2) ∣ n * n + 1 := ⟨v + 2, heq⟩
    rcases (Nat.dvd_prime hp).mp hd with h1 | h1
    · omega
    · have h3 : (u + 2) * (v + 2) = u + 2 := by rw [← heq, h1]
      nlinarith [Nat.zero_le (u * v)]
