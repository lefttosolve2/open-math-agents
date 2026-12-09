import FormalConjectures.ErdosProblems.«1000»

-- Problem: Erdős Problem 1000 — not tendsto zero
-- Credit: @ldy985 (original solver), @mnewlin (prior shortening), @Pierren393 (shorter proof via least non-divisor of lcm)

open Filter Topology Finset in
theorem OMA.solution : type_of% @Erdos1000.erdos_1000.variants.not_tendsto_zero := by
  classical
  intro n hn hn0 hT
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hT.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let L := (range K).lcm n
  have hL : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.2 fun j _ => (hn0.trans_le (hn.monotone j.zero_le)).ne')
  have hex : ∃ k, ¬ n k ∣ L := ⟨L + 1, fun h => absurd ((hn.id_le _).trans (Nat.le_of_dvd hL h)) (Nat.not_succ_le_self _)⟩
  let k := Nat.find hex
  have hk : ¬ n k ∣ L := Nat.find_spec hex
  have hkK : K ≤ k := not_lt.1 fun h => hk (dvd_lcm (mem_range.2 h))
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hk
  push Not at hk
  obtain ⟨p, a, hp, hpa, hnot⟩ := hk
  have hcard : ((Ioc 0 (n k)).filter (¬ p ∣ ·)).card ≤ Erdos1000.phiSeq n k :=
    card_le_card fun m hm => by
      rw [mem_filter] at hm ⊢
      exact ⟨hm.1, fun j hj hd => hnot (((((hp.coprime_iff_not_dvd.2
        fun h => hm.2 (h.trans (Nat.gcd_dvd_left m _))).pow_left a).dvd_of_dvd_mul_right
        (by rwa [Nat.div_mul_cancel (Nat.gcd_dvd_right m _)])).trans hd).trans (not_not.1 (Nat.find_min hex hj)))⟩
  have hsplit := card_filter_add_card_filter_not (s := Ioc 0 (n k)) (p ∣ ·)
  have hdiv := Nat.Ioc_filter_dvd_card_eq_div (n k) p
  have hp2 : n k / p ≤ n k / 2 := Nat.div_le_div_left hp.two_le (by decide)
  simp only [Nat.card_Ioc, Nat.sub_zero] at hsplit
  have hK' := (div_lt_iff₀ (by exact_mod_cast hn0.trans_le (hn.monotone k.zero_le) : (0 : ℝ) < n k)).1 (hK k hkK)
  have h3 : (n k : ℝ) ≤ 2 * (Erdos1000.phiSeq n k : ℝ) := by exact_mod_cast (by omega : n k ≤ 2 * Erdos1000.phiSeq n k)
  linarith
