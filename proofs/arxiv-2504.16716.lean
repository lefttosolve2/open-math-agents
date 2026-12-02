import OMAStatements.S_arxiv_2504_16716
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16716.main := by
  intro n a hn hpos hsum hcop
  set l := Finset.univ.lcm a with hl
  have hdvd : ∀ i, a i ∣ l := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  have hlpos : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · exfalso
      rw [hl, Finset.lcm_eq_zero_iff] at h
      obtain ⟨i, _, hi⟩ := h
      exact absurd (hpos i) (by simp [hi])
    · exact h
  set w : Fin n → ℕ := fun i => l / a i with hw
  have hwa : ∀ i, w i * a i = l := fun i => Nat.div_mul_cancel (hdvd i)
  have hwpos : ∀ i, 1 ≤ w i := fun i =>
    Nat.div_pos (Nat.le_of_dvd hlpos (hdvd i)) (hpos i)
  have hsumw : ∑ i, w i = l := by
    have hq : ∑ i, (w i : ℚ) = (l : ℚ) := by
      have : ∀ i, (w i : ℚ) = (l : ℚ) * (1 / (a i : ℚ)) := by
        intro i
        have ha : (a i : ℚ) ≠ 0 := by exact_mod_cast (hpos i).ne'
        rw [show w i = l / a i from rfl, Nat.cast_div (hdvd i) ha]
        ring
      simp_rw [this]
      rw [← Finset.mul_sum, hsum, mul_one]
    exact_mod_cast hq
  set M : Fin n → Finset ℕ := fun i => (Finset.Ioo 0 l).filter (fun k => a i ∣ k) with hM
  have hMcard : ∀ i, (M i).card = w i - 1 := by
    intro i
    have h1 := Nat.Ioc_filter_dvd_card_eq_div l (a i)
    have hIoo : Finset.Ioo 0 l = (Finset.Ioc 0 l).erase l := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_erase, Finset.mem_Ioc]; omega
    have hmem : l ∈ (Finset.Ioc 0 l).filter (fun k => a i ∣ k) := by
      simp [Finset.mem_Ioc, hlpos, hdvd i]
    have : M i = ((Finset.Ioc 0 l).filter (fun k => a i ∣ k)).erase l := by
      simp only [hM, hIoo, Finset.filter_erase]
    rw [this, Finset.card_erase_of_mem hmem, h1]
  have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint M := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hki hkj
    simp only [hM, Finset.mem_filter, Finset.mem_Ioo] at hki hkj
    obtain ⟨⟨hk0, hkl⟩, ⟨u, hu⟩⟩ := hki
    obtain ⟨_, ⟨v, hv⟩⟩ := hkj
    have h1 : l ∣ w i * k := ⟨u, by rw [hu, ← mul_assoc, hwa i]⟩
    have h2 : l ∣ w j * k := ⟨v, by rw [hv, ← mul_assoc, hwa j]⟩
    have h3 : l ∣ Nat.gcd (w i * k) (w j * k) := Nat.dvd_gcd h1 h2
    rw [Nat.gcd_mul_right, hcop i j hij, one_mul] at h3
    have := Nat.le_of_dvd hk0 h3
    omega
  have hset : (Finset.Ioo 0 l).filter (fun k => ∀ i, ¬ a i ∣ k)
      = Finset.Ioo 0 l \ Finset.univ.biUnion M := by
    ext k
    simp [hM, Finset.mem_sdiff, Finset.mem_biUnion]
    tauto
  have hsub : Finset.univ.biUnion M ⊆ Finset.Ioo 0 l := by
    intro k hk
    simp only [Finset.mem_biUnion, hM, Finset.mem_filter] at hk
    obtain ⟨_, _, h, _⟩ := hk
    exact h
  rw [hset, Finset.card_sdiff_of_subset hsub, Finset.card_biUnion hdisj, Nat.card_Ioo]
  simp_rw [hMcard]
  have hs : ∑ i, (w i - 1) + n = l := by
    have : ∑ i, (w i - 1) + ∑ _i : Fin n, 1 = ∑ i, w i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hwpos i))
    simpa [hsumw] using this
  omega
