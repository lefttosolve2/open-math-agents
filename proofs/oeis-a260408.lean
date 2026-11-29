import OMAStatements.S_oeis_a260408

open Finset OMA.S_oeis_a260408

private theorem dividesQuotient {n p q : ℕ} (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne : p ≠ q) : q ∣ n / p := by
  obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨qp, qd, _⟩ := Nat.mem_primeFactors.mp hq
  have hcop : p.Coprime q := (Nat.coprime_primes pp qp).mpr hne
  have hc := hcop.mul_dvd_of_dvd_of_dvd pd qd
  exact Nat.dvd_div_of_mul_dvd (by simpa [mul_comm] using hc)

private theorem compositeBound {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime) :
    primeSum n ≤ inverseSum n := by
  let s := n.primeFactors
  obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hp : p ∈ s := pp.mem_primeFactors pd (by omega)
  let a := s.max' ⟨p, hp⟩
  have ha : a ∈ s := Finset.max'_mem s _
  obtain ⟨ap, ad, _⟩ := Nat.mem_primeFactors.mp ha
  have quotPos (r : ℕ) (hr : r ∈ s) : 0 < n / r :=
    Nat.div_pos (Nat.le_of_mem_primeFactors hr) (Nat.pos_of_mem_primeFactors hr)
  have cross (r t : ℕ) (hr : r ∈ s) (ht : t ∈ s) (hne : r ≠ t) :
      t ≤ n / r := Nat.le_of_dvd (quotPos r hr) (dividesQuotient hr ht hne)
  unfold primeSum inverseSum
  change (∑ r ∈ s, r) ≤ ∑ r ∈ s, n / r
  by_cases h : ∃ b ∈ s, b ≠ a
  · obtain ⟨b, hb, hba⟩ := h
    have hb' : b ∈ s.erase a := mem_erase.mpr ⟨hba, hb⟩
    have hrest : (∑ r ∈ (s.erase a).erase b, r) ≤ ∑ r ∈ (s.erase a).erase b, n / r := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hra, hrs⟩ := mem_erase.mp (mem_erase.mp hr).2
      exact (Finset.le_max' s r hrs).trans (cross r a hrs ha hra)
    have h₁ := Finset.sum_erase_add s (fun r => r) ha
    have h₂ := Finset.sum_erase_add (s.erase a) (fun r => r) hb'
    have h₃ := Finset.sum_erase_add s (fun r => n / r) ha
    have h₄ := Finset.sum_erase_add (s.erase a) (fun r => n / r) hb'
    have h₅ := cross a b ha hb hba.symm
    have h₆ := cross b a hb ha hba
    omega
  · have hs : s = {a} := by
      ext r
      simp only [mem_singleton]
      exact ⟨fun hr => by_contra fun hne => h ⟨r, hr, hne⟩, fun hr => hr ▸ ha⟩
    have hm : n / a ≠ 1 := by
      intro he
      have he' := Nat.div_mul_cancel ad
      rw [he, one_mul] at he'
      exact hc (he' ▸ ap)
    obtain ⟨q, qp, qd⟩ := Nat.exists_prime_and_dvd hm
    have hq : q ∈ s := qp.mem_primeFactors (qd.trans (Nat.div_dvd_of_dvd ad)) (by omega)
    have hqa : q = a := by simpa [hs] using hq
    rw [hs, sum_singleton, sum_singleton]
    subst q
    exact Nat.le_of_dvd (quotPos a ha) qd

private theorem primeStrict {n : ℕ} (h : n.Prime) : inverseSum n < primeSum n := by
  simpa [primeSum, inverseSum, h.primeFactors, Nat.div_self h.pos] using h.one_lt

theorem OMA.solution : type_of% @OMA.S_oeis_a260408.main := by
  intro x y ⟨hx, hxy, hsum, hneq⟩
  have hy : 1 < y := hx.trans hxy
  constructor
  · intro hp hq
    have := primeStrict hp
    have := primeStrict hq
    omega
  · intro hq
    by_contra hp
    have := compositeBound hx hp
    have := compositeBound hy hq
    omega
