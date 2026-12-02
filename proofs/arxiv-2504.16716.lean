import OMAStatements.S_arxiv_2504_16716
import Mathlib

/-!
Proof of arxiv-2504.16716. Put `L = lcm a` and `b_i = L / a_i`, so `a_i b_i = L` and
`∑ b_i = L` from `∑ 1/a_i = 1`. A number `0 < k < L` divisible by `a_i` and `a_j` (`i ≠ j`)
would satisfy `L ∣ k b_i` and `L ∣ k b_j`, hence `L ∣ k` as `gcd(b_i, b_j) = 1`; so the
multiples of the `a_i` in `(0, L)` are disjoint, `b_i - 1` of them for each `i`, and the
remaining count is `(L - 1) - (L - n) = n - 1`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16716.main := by
  intro n a hn ha hsum hcop
  set L := Finset.univ.lcm a with hLdef
  have hdvd : ∀ i, a i ∣ L := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  have hL : 0 < L := Nat.pos_of_ne_zero (fun h => by
    obtain ⟨i, -, hi⟩ := Finset.lcm_eq_zero_iff.1 h
    exact (ha i).ne' hi)
  set b : Fin n → ℕ := fun i => L / a i with hb
  have hab : ∀ i, a i * b i = L := fun i => Nat.mul_div_cancel' (hdvd i)
  have hb1 : ∀ i, 1 ≤ b i := by
    intro i
    have := hab i
    rcases Nat.eq_zero_or_pos (b i) with h | h
    · rw [h, mul_zero] at this; omega
    · exact h
  have hbsum : ∑ i, b i = L := by
    have h1 : ∑ i, ((b i : ℕ) : ℚ) = (L : ℚ) := by
      have e : ∀ i, ((b i : ℕ) : ℚ) = (L : ℚ) * (1 / (a i : ℚ)) := by
        intro i
        have hai : (a i : ℚ) ≠ 0 := by exact_mod_cast (ha i).ne'
        rw [hb]; simp only
        rw [Nat.cast_div (hdvd i) hai]
        field_simp
      simp_rw [e]
      rw [← Finset.mul_sum, hsum, mul_one]
    exact_mod_cast h1
  -- multiples of `a i` in `(0, L)`
  set M : Fin n → Finset ℕ := fun i => (Finset.Ioo 0 L).filter (fun k => a i ∣ k) with hM
  have hMcard : ∀ i, (M i).card = b i - 1 := by
    intro i
    have e : Finset.Ioo 0 L = (Finset.Ioc 0 L).erase L := by
      ext k; simp only [Finset.mem_Ioo, Finset.mem_erase, Finset.mem_Ioc]; omega
    have h1 := Nat.Ioc_filter_dvd_card_eq_div L (a i)
    simp only [hM]
    rw [e, Finset.filter_erase, Finset.card_erase_of_mem, h1]
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hL, le_rfl⟩, hdvd i⟩
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint M := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hki hkj
    simp only [hM, Finset.mem_filter, Finset.mem_Ioo] at hki hkj
    obtain ⟨⟨hk0, hkL⟩, ⟨m, rfl⟩⟩ := hki
    obtain ⟨-, ⟨m', hm'⟩⟩ := hkj
    have d1 : L ∣ a i * m * b i := ⟨m, by rw [← hab i]; ring⟩
    have d2 : L ∣ a i * m * b j := ⟨m', by rw [hm', ← hab j]; ring⟩
    have d3 : L ∣ Nat.gcd (a i * m * b i) (a i * m * b j) := Nat.dvd_gcd d1 d2
    rw [Nat.gcd_mul_left, hcop i j hij, mul_one] at d3
    exact absurd (Nat.le_of_dvd hk0 d3) (by omega)
  have hU : (Finset.Ioo 0 L).filter (fun k => ∃ i, a i ∣ k) = Finset.univ.biUnion M := by
    ext k; simp [hM, and_comm]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.Ioo 0 L) (p := fun k => ∃ i, a i ∣ k)
  have hneg : (Finset.Ioo 0 L).filter (fun k => ¬ ∃ i, a i ∣ k) =
      (Finset.Ioo 0 L).filter (fun k => ∀ i, ¬ a i ∣ k) := by
    ext k; simp
  rw [hneg, hU, Finset.card_biUnion hdisj, Nat.card_Ioo] at hsplit
  simp_rw [hMcard] at hsplit
  have hs1 : ∑ i, (b i - 1) + n = L := by
    have : ∑ i, (b i - 1) + ∑ _i : Fin n, 1 = ∑ i, b i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hb1 i)
    simpa [hbsum] using this
  omega
