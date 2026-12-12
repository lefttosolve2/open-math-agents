import OMAReductions.R_arxiv_2101_09718_R1

/-!
# A divisor test for prime extensions in the spoof density problem

Source: https://arxiv.org/abs/2101.09718
Credit: @tyagishubham177

For n = mp with p prime to m, the deficiency 2n - sigma(n)
must divide 2mp. Removing p if necessary gives a divisor of 2m.
Each such divisor leads to at most two candidate primes.
-/

open OMA.S_arxiv_2101_09718 ArithmeticFunction

namespace SpoofExtension

lemma rational_eq (u s x : ℕ) (hs : 0 < s) (hx : 0 < x) :
    ((u : ℚ) / s - 1 = 1 / (x : ℚ)) ↔ u * x = s * x + s := by
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  constructor
  · intro h
    have hq : (u : ℚ) * x = (s : ℚ) * x + s := by
      field_simp at h
      linarith
    exact_mod_cast hq
  · intro h
    have hq : (u : ℚ) * x = (s : ℚ) * x + s := by exact_mod_cast h
    field_simp
    linarith

lemma reciprocal (u s : ℕ) (hs : 0 < s) :
    (∃ x : ℕ, 0 < x ∧ (u : ℚ) / s - 1 = 1 / (x : ℚ)) ↔
      ∃ d : ℕ, 0 < d ∧ s + d = u ∧ d ∣ u := by
  constructor
  · rintro ⟨x, hx, h⟩
    have he := (rational_eq u s x hs hx).mp h
    have hlt : s < u := by
      by_contra hle
      have := Nat.mul_le_mul_right x (show u ≤ s by omega)
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt.le
    rw [hd, add_mul] at he
    have heq : d * x = s := by omega
    refine ⟨d, by omega, hd.symm, x + 1, ?_⟩
    rw [hd, mul_add, mul_one, heq]
  · rintro ⟨d, hd, he, hdiv⟩
    have ds : d ∣ s := by
      rw [← he] at hdiv
      exact (Nat.dvd_add_left (dvd_refl d)).mp hdiv
    obtain ⟨x, hx⟩ := ds
    have hxpos : 0 < x := by
      by_contra hn
      rw [show x = 0 by omega, mul_zero] at hx
      omega
    refine ⟨x, hxpos, (rational_eq u s x hs hxpos).mpr ?_⟩
    rw [← he, add_mul, ← hx]

lemma remove_prime (a p s : ℕ) (ha : 0 < a) (hp : p.Prime) :
    (∃ d : ℕ, 0 < d ∧ s + d = a * p ∧ d ∣ a * p) ↔
      ∃ e ∈ a.divisors, s + e = a * p ∨ s + p * e = a * p := by
  constructor
  · rintro ⟨d, hd, he, hdiv⟩
    by_cases h : p ∣ d
    · obtain ⟨e, rfl⟩ := h
      obtain ⟨x, hx⟩ := hdiv
      refine ⟨e, Nat.mem_divisors.mpr ⟨⟨x, ?_⟩, ha.ne'⟩, Or.inr he⟩
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [mul_comm p a, hx, mul_assoc]
    · have cop : d.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm
      exact ⟨d, Nat.mem_divisors.mpr ⟨cop.dvd_of_dvd_mul_right hdiv, ha.ne'⟩, Or.inl he⟩
  · rintro ⟨e, hem, he | he⟩
    · exact ⟨e, Nat.pos_of_mem_divisors hem, he,
        dvd_mul_of_dvd_left (Nat.mem_divisors.mp hem).1 p⟩
    · refine ⟨p * e, Nat.mul_pos hp.pos (Nat.pos_of_mem_divisors hem), he, ?_⟩
      obtain ⟨x, hx⟩ := (Nat.mem_divisors.mp hem).1
      exact ⟨x, by rw [hx]; ring⟩

end SpoofExtension

theorem OMA.solution : OMA.R_arxiv_2101_09718_R1.H1 := by
  intro m p hm hp hc ho
  have hprime : sigma 1 p = p + 1 := by
    simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp
  have hs : 0 < sigma 1 (m * p) := sigma_pos_iff.mpr (Nat.mul_pos hm hp.pos)
  have h := SpoofExtension.reciprocal (2 * m * p) (sigma 1 (m * p)) hs
  rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc, hprime] at h
  unfold InS
  rw [and_iff_right ho, (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc, hprime]
  have hu : ((2 * m * p : ℕ) : ℚ) = 2 * ((m * p : ℕ) : ℚ) := by push_cast; ring
  rw [hu] at h
  exact h.trans (SpoofExtension.remove_prime (2*m) p _ (by omega) hp)
