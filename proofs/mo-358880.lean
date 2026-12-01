import OMAStatements.S_mo_358880

/-!
Disproof: the statement allows b = 0. For a = 1, k = 2, b = 0 the only prime dividing some
2^i is 2, so the hit count is at most 1, while the prime count tends to infinity; no positive
constant c gives c * π(x) ≤ 1 eventually.
-/

namespace OMA.P_mo_358880

open OMA.S_mo_358880 Filter

lemma hit_le (x : ℕ) : hitCount 1 2 0 x ≤ 1 := by
  classical
  unfold hitCount
  apply Finset.card_le_one.2
  have key : ∀ p, HitPrime 1 2 0 p → p = 2 := by
    intro p hp
    obtain ⟨hpr, i, _, hdiv⟩ := hp
    have h2 : p ∣ 2 ^ i := by
      have : ((p : ℕ) : ℤ) ∣ ((2 ^ i : ℕ) : ℤ) := by simpa using hdiv
      exact Int.natCast_dvd_natCast.1 this
    exact (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).1 (hpr.dvd_of_dvd_pow h2)
  intro p hp q hq
  rw [Finset.mem_filter] at hp hq
  rw [key p hp.2, key q hq.2]

lemma count_eq (x : ℕ) : primeCount x = Nat.primeCounting x := by
  rw [primeCount, ← Nat.count_eq_card_filter_range]
  rfl

end OMA.P_mo_358880

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358880.main) := by
  intro h
  obtain ⟨c, hc, hev⟩ := h 1 2 0 le_rfl le_rfl
  have htend : Filter.Tendsto (fun x : ℕ => (OMA.S_mo_358880.primeCount x : ℝ))
      Filter.atTop Filter.atTop := by
    simp only [OMA.P_mo_358880.count_eq]
    exact tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  have hgt := (htend.const_mul_atTop hc).eventually_gt_atTop 1
  obtain ⟨x, hx1, hx2⟩ := (hev.and hgt).exists
  have := OMA.P_mo_358880.hit_le x
  have h3 : (OMA.S_mo_358880.hitCount 1 2 0 x : ℝ) ≤ 1 := by exact_mod_cast this
  linarith
