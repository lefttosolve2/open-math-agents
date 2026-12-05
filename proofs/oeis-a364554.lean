import OMAStatements.S_oeis_a364554
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

open OMA.S_oeis_a364554

private lemma cf {n p x y : ℕ} (hp : p.Prime) (hxy : n * p = x * y)
    (hn : y = 2 * x + 1 ∨ y + 1 = 2 * x) : p ∈ divisorPrimes n := by
  rcases hp.dvd_mul.mp (hxy ▸ dvd_mul_left p n) with ⟨d, hx⟩ | ⟨d, hy⟩
  · refine ⟨hp, d, y, Nat.eq_of_mul_eq_mul_right hp.pos (by rw [hxy, hx]; ring), .inr (.inr ?_)⟩
    rw [hx, mul_comm p d] at hn; omega
  · refine ⟨hp, d, x, Nat.eq_of_mul_eq_mul_right hp.pos (by rw [hxy, hy]; ring), ?_⟩
    rw [hy, mul_comm p d] at hn; tauto

private lemma h2 {k m : ℕ} (h : k * (k + 1) = 2 * m) : k * (k + 1) / 2 = m := by rw [h]; simp

theorem OMA.solution : type_of% @OMA.S_oeis_a364554.main := by
  intro n hn
  have eq : triangularPrimes n = divisorPrimes n := Set.ext fun p => ⟨fun ⟨hp, k, hk⟩ => by
    let x := k / 2
    by_cases he : k % 2 = 0
    · exact cf hp (hk.symm.trans (by rw [show k = 2 * x by omega]; exact h2 (by ring))) (.inl rfl)
    · exact cf hp (hk.symm.trans (h2 (m := (x + 1) * (2 * x + 1)) (by rw [show k = 2 * x + 1 by omega]; ring))) (.inr (by omega)),
    by
      rintro ⟨hp', d, r, rfl, he⟩
      rcases he with h | h | h | h
      · exact ⟨hp', 2 * r, h2 (by rw [← h]; ring)⟩
      · exact ⟨hp', d * p, h2 (by rw [h]; ring)⟩
      · exact ⟨hp', r, h2 (by rw [← h]; ring)⟩
      · exact ⟨hp', 2 * (d * p), h2 (by rw [h]; ring)⟩⟩
  refine ⟨eq, ?_, congrArg Set.ncard eq⟩
  rw [eq]
  refine (Set.finite_Iic (2 * n + 1)).subset fun p ⟨_, d, r, h, he⟩ => ?_
  have hd : 0 < d := by
    by_contra! ht
    have : d = 0 := by omega
    simp [this] at h; omega
  have : r ≤ n := h ▸ by simpa using Nat.mul_le_mul_right r hd
  have : p ≤ d * p := by simpa using Nat.mul_le_mul_right p hd
  change p ≤ 2 * n + 1; rcases he with h | h | h | h <;> omega
