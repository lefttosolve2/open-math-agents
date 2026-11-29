import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1.H1 := by
  intro n _ hno
  let Q : Finset ℕ := (Icc 1 n).filter fun q => IsPrimePow q ∧ ¬ q.Prime
  have hQcard : Q.card ≤ 2 * Nat.sqrt n := by
    let φ : ℕ → ℕ × Bool := fun q =>
      (q.minFac ^ (q.factorization q.minFac / 2), decide (q.factorization q.minFac % 2 = 1))
    have h2 : ∀ {q : ℕ}, IsPrimePow q → ¬ q.Prime → 2 ≤ q.factorization q.minFac := by
      intro q h hp
      have e := h.minFac_pow_factorization_eq
      by_contra hc
      interval_cases hk : q.factorization q.minFac <;> simp at e
      · exact h.ne_one e.symm
      · exact hp (e ▸ Nat.minFac_prime h.ne_one)
    have hmaps : ∀ q ∈ Q, φ q ∈ Icc 1 (Nat.sqrt n) ×ˢ (univ : Finset Bool) := by
      intro q hq
      simp only [Q, mem_filter, mem_Icc] at hq
      obtain ⟨⟨_, hqn⟩, hpp, _⟩ := hq
      have hm := Nat.minFac_prime hpp.ne_one
      simp only [mem_product, mem_Icc, mem_univ, and_true, φ]
      refine ⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hm.ne_zero), ?_⟩
      rw [Nat.le_sqrt, ← pow_add]
      calc q.minFac ^ (q.factorization q.minFac / 2 + q.factorization q.minFac / 2)
          ≤ q.minFac ^ q.factorization q.minFac := Nat.pow_le_pow_right hm.pos (by omega)
        _ = q := hpp.minFac_pow_factorization_eq
        _ ≤ n := hqn
    have hinj : Set.InjOn φ (Q : Set ℕ) := by
      intro q hq r hr hqr
      simp only [Q, coe_filter, Set.mem_ofPred_eq] at hq hr
      obtain ⟨_, hqpp, hqnp⟩ := hq
      obtain ⟨_, hrpp, hrnp⟩ := hr
      have hq2 := h2 hqpp hqnp
      have hr2 := h2 hrpp hrnp
      have hmq := Nat.minFac_prime hqpp.ne_one
      have hmr := Nat.minFac_prime hrpp.ne_one
      simp only [φ, Prod.mk.injEq, decide_eq_decide] at hqr
      obtain ⟨h1, h3⟩ := hqr
      have hpeq : q.minFac = r.minFac := by
        have hd : q.minFac ∣ r.minFac ^ (r.factorization r.minFac / 2) := by
          rw [← h1]; exact dvd_pow_self _ (by omega)
        exact (Nat.prime_dvd_prime_iff_eq hmq hmr).mp (hmq.dvd_of_dvd_pow hd)
      rw [hpeq] at h1 h3
      have ha := Nat.pow_right_injective hmr.two_le h1
      have hk : q.factorization q.minFac = r.factorization r.minFac := by
        rw [hpeq]
        by_cases h : q.factorization r.minFac % 2 = 1
        · have := h3.mp h; omega
        · have : r.factorization r.minFac % 2 ≠ 1 := fun h' => h (h3.mpr h')
          omega
      rw [← hqpp.minFac_pow_factorization_eq, ← hrpp.minFac_pow_factorization_eq, hk, hpeq]
    simpa [card_product, mul_comm] using card_le_card_of_injOn φ hmaps hinj
  set S := (Ioc 0 n ×ˢ Ioc 0 n).filter fun v : ℕ × ℕ => v.1 + v.2 < n
  have hL : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hΛ : ∀ m : ℕ, 1 ≤ m → m ≤ n → vonMangoldt m ≤ Real.log n := fun m h1 h2 =>
    vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2))
  have hpt : ∀ v ∈ S, vonMangoldt v.1 * vonMangoldt v.2 * vonMangoldt (n - (v.1 + v.2)) ≤
      Real.log n ^ 3 * ((if v.1 ∈ Q then (1 : ℝ) else 0) + (if v.2 ∈ Q then 1 else 0) +
        (if n - (v.1 + v.2) ∈ Q then 1 else 0)) := by
    intro v hv
    simp only [S, mem_filter, mem_product, mem_Ioc] at hv
    obtain ⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, hlt⟩ := hv
    by_cases h0 : vonMangoldt v.1 * vonMangoldt v.2 * vonMangoldt (n - (v.1 + v.2)) = 0
    · rw [h0]; exact mul_nonneg (pow_nonneg hL 3) (by split_ifs <;> norm_num)
    · have hprod : vonMangoldt v.1 * vonMangoldt v.2 * vonMangoldt (n - (v.1 + v.2)) ≤ Real.log n ^ 3 := by
        calc _ ≤ Real.log n * Real.log n * Real.log n :=
              mul_le_mul (mul_le_mul (hΛ v.1 h1a h1b) (hΛ v.2 h2a h2b) vonMangoldt_nonneg hL)
                (hΛ (n - (v.1 + v.2)) (by omega) (by omega)) vonMangoldt_nonneg (mul_nonneg hL hL)
          _ = Real.log n ^ 3 := by ring
      rw [mul_ne_zero_iff, mul_ne_zero_iff, vonMangoldt_ne_zero_iff, vonMangoldt_ne_zero_iff,
        vonMangoldt_ne_zero_iff] at h0
      obtain ⟨⟨hx, hy⟩, hz⟩ := h0
      have key : v.1 ∈ Q ∨ v.2 ∈ Q ∨ n - (v.1 + v.2) ∈ Q := by
        by_contra hc; push Not at hc
        obtain ⟨c1, c2, c3⟩ := hc
        simp only [Q, mem_filter, mem_Icc, not_and, not_not] at c1 c2 c3
        exact hno v.1 v.2 (n - (v.1 + v.2)) (c1 ⟨h1a, h1b⟩ hx) (c2 ⟨h2a, h2b⟩ hy)
          (c3 ⟨by omega, by omega⟩ hz) (by omega)
      have hs : (1 : ℝ) ≤ (if v.1 ∈ Q then (1 : ℝ) else 0) + (if v.2 ∈ Q then 1 else 0) +
          (if n - (v.1 + v.2) ∈ Q then 1 else 0) := by
        rcases key with k | k | k <;> simp only [k, if_true] <;> split_ifs <;> norm_num
      nlinarith [pow_nonneg hL 3]
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_boole, sum_boole, sum_boole]
  have hc1 : (S.filter fun v => v.1 ∈ Q).card ≤ Q.card * n := by
    calc _ ≤ (Q ×ˢ Ioc 0 n).card := card_le_card fun v hv => by
          simp only [S, mem_filter, mem_product] at hv ⊢; exact ⟨hv.2, hv.1.1.2⟩
      _ = _ := by simp [card_product]
  have hc2 : (S.filter fun v => v.2 ∈ Q).card ≤ Q.card * n := by
    calc _ ≤ (Ioc 0 n ×ˢ Q).card := card_le_card fun v hv => by
          simp only [S, mem_filter, mem_product] at hv ⊢; exact ⟨hv.1.1.1, hv.2⟩
      _ = _ := by simp [card_product, mul_comm]
  have hc3 : (S.filter fun v => n - (v.1 + v.2) ∈ Q).card ≤ Q.card * n := by
    calc _ ≤ (Q ×ˢ Ioc 0 n).card := by
          apply card_le_card_of_injOn (fun v : ℕ × ℕ => (n - (v.1 + v.2), v.1))
          · intro v hv; simp only [S, mem_coe, mem_filter, mem_product] at hv ⊢; exact ⟨hv.2, hv.1.1.1⟩
          · intro v hv w hw h
            simp only [S, mem_coe, mem_filter, mem_product, mem_Ioc] at hv hw
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.2 (by omega)
      _ = _ := by simp [card_product]
  have hQ : (Q.card : ℝ) ≤ 2 * Real.sqrt n := by
    have h1 : (Q.card : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by exact_mod_cast hQcard
    linarith [Real.nat_sqrt_le_real_sqrt (a := n)]
  have hsum : ((S.filter fun v => v.1 ∈ Q).card : ℝ) + (S.filter fun v => v.2 ∈ Q).card +
      (S.filter fun v => n - (v.1 + v.2) ∈ Q).card ≤ 3 * (Q.card * n) := by
    have : (S.filter fun v => v.1 ∈ Q).card + (S.filter fun v => v.2 ∈ Q).card +
        (S.filter fun v => n - (v.1 + v.2) ∈ Q).card ≤ 3 * (Q.card * n) := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc _ ≤ Real.log n ^ 3 * (3 * (Q.card * n)) := mul_le_mul_of_nonneg_left hsum (pow_nonneg hL 3)
    _ ≤ Real.log n ^ 3 * (3 * (2 * Real.sqrt n * n)) := by gcongr
    _ = 6 * n * Real.sqrt n * Real.log n ^ 3 := by ring
