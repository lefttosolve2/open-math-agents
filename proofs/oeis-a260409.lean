import OMAStatements.S_oeis_a260409

open OMA.S_oeis_a260409

private theorem prime_sums {n : ℕ} (hn : n.Prime) :
    primeSum n = n ∧ quotientSum n = 1 := by
  have h : n.primeFactors = {n} := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨fun ⟨hp, hd, _⟩ => (Nat.prime_dvd_prime_iff_eq hp hn).mp hd,
      by rintro rfl; exact ⟨hn, dvd_rfl, hn.ne_zero⟩⟩
  simp [primeSum, quotientSum, h, Nat.div_self hn.pos]

private theorem composite_sum {n : ℕ} (hn : 2 ≤ n) (hc : ¬n.Prime) :
    primeSum n ≤ quotientSum n := by
  have hn0 : n ≠ 0 := by omega
  have hne : n.primeFactors.Nonempty :=
    ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, hn0⟩⟩
  let m := n.primeFactors.max' hne
  have hm : m ∈ n.primeFactors := Finset.max'_mem _ _
  obtain ⟨hmp, hmd, _⟩ := Nat.mem_primeFactors.mp hm
  have hmul : n / m * m = n := Nat.div_mul_cancel hmd
  have hdiv : 2 ≤ n / m := by
    by_contra! h
    interval_cases hq : n / m
    · simp at hmul
      omega
    · simp at hmul
      exact hc (hmul ▸ hmp)
  let q := (n / m).minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ n / m := Nat.minFac_dvd _
  have hcqd : n / m ∣ n := ⟨m, hmul.symm⟩
  have hq : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp, hqd.trans hcqd, hn0⟩
  have hqm : q ≤ n / m := Nat.le_of_dvd (by omega) hqd
  have hother : ∀ p ∈ n.primeFactors, p ≠ m → m ≤ n / p := by
    intro p hp hpm
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    rw [← Nat.div_mul_cancel hpd] at hmd
    have hd : m ∣ n / p := (hmp.dvd_mul.mp hmd).resolve_right
      (fun hd => hpm ((Nat.prime_dvd_prime_iff_eq hmp hpp).mp hd).symm)
    exact Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hpp.pos) hd
  have hmax : ∀ p ∈ n.primeFactors, p ≤ m := fun p hp => Finset.le_max' _ _ hp
  unfold primeSum quotientSum
  by_cases he : q = m
  · apply Finset.sum_le_sum
    intro p hp
    by_cases ep : p = m
    · simpa [ep, he] using hqm
    · exact (hmax p hp).trans (hother p hp ep)
  · have hqe : q ∈ n.primeFactors.erase m := Finset.mem_erase.mpr ⟨he, hq⟩
    rw [← Finset.sum_erase_add n.primeFactors (fun p => p) hm,
      ← Finset.sum_erase_add n.primeFactors (fun p => n / p) hm,
      ← Finset.sum_erase_add _ (fun p => p) hqe, ← Finset.sum_erase_add _ (fun p => n / p) hqe]
    have hs : (∑ p ∈ (n.primeFactors.erase m).erase q, p) ≤
        ∑ p ∈ (n.primeFactors.erase m).erase q, n / p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpm, hp⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp hp).2
      exact (hmax p hp).trans (hother p hp hpm)
    have hmq := hother q hq he
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a260409.main := by
  intro x y ⟨hx, hxy, hb, hne⟩
  constructor
  · intro hy
    by_contra hxc
    have h₁ := composite_sum hx hxc
    have h₂ := composite_sum (show 2 ≤ y by omega) hy
    omega
  · intro hxp hyp
    obtain ⟨hp, hq⟩ := prime_sums hxp
    obtain ⟨hr, hs⟩ := prime_sums hyp
    omega
