import OMAReductions.R_Erdos888_erdos_888_variants_semiprimes_R1

/-!
Four squarefree semiprimes: an elementary square-product classification.
The construction is due to Cambie and Weisenberg. This file supplies a direct
proof using squarefree divisibility. It does not prove the asymptotic count.
Copyright 2026 WZMStudio. Released under Apache-2.0.
-/

namespace Erdos888.SquarefreeSemiprimes

def SP (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q

lemma SP.squarefree {n : ℕ} (h : SP n) : Squarefree n := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := h
  exact (Nat.squarefree_mul ((Nat.coprime_primes hp hq).2 hpq)).2
    ⟨hp.squarefree, hq.squarefree⟩

lemma SP.pos {n : ℕ} (h : SP n) : 0 < n := Nat.pos_of_ne_zero h.squarefree.ne_zero

/-- A squarefree factor of a square product divides the other factor. -/
lemma dvd_partner {x y : ℕ} (hx : Squarefree x) (h : IsSquare (x * y)) : x ∣ y := by
  obtain ⟨r, hr⟩ := h
  have hxr : x ∣ r := (hx.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (by simpa [pow_two, ← hr] using dvd_mul_right x y)
  exact hxr.trans (hx.dvd_of_squarefree_of_mul_dvd_mul_right (dvd_of_eq hr.symm))

lemma squarefree_eq {x y : ℕ} (hx : Squarefree x) (hy : Squarefree y)
    (h : IsSquare (x * y)) : x = y :=
  Nat.dvd_antisymm (dvd_partner hx h) (dvd_partner hy (by simpa [mul_comm] using h))

/-- Cancel an arbitrary nonzero square factor, rather than only a prime square. -/
lemma cancel_square {k n : ℕ} (hk : k ≠ 0) (h : IsSquare (k * k * n)) :
    IsSquare n := by
  obtain ⟨r, hr⟩ := h
  have hkr : k ∣ r := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
    (by decide : 2 ≠ 0)).mp (by simpa [pow_two, ← hr] using dvd_mul_right (k*k) n)
  obtain ⟨s, rfl⟩ := hkr
  refine ⟨s, mul_left_cancel₀ (mul_ne_zero hk hk) ?_⟩
  calc k * k * n = (k * s) * (k * s) := hr
       _ = k * k * (s * s) := by ring

lemma SP.factor {n p : ℕ} (hn : SP n) (hp : p.Prime) (hpn : p ∣ n) :
    ∃ q, q.Prime ∧ n = p * q := by
  obtain ⟨r, s, hr, hs, _, rfl⟩ := hn
  rcases hp.dvd_mul.mp hpn with h | h
  · exact ⟨s, hs, by rw [(Nat.prime_dvd_prime_iff_eq hp hr).mp h]⟩
  · exact ⟨r, hr, by rw [(Nat.prime_dvd_prime_iff_eq hp hs).mp h, mul_comm]⟩

/-- A semiprime divisor of a product of two primes is the entire product. -/
lemma SP.eq_of_dvd {n p q : ℕ} (hn : SP n) (hp : p.Prime) (hq : q.Prime)
    (h : n ∣ p * q) : n = p * q := by
  obtain ⟨r, s, hr, hs, _, rfl⟩ := hn
  rcases hr.dvd_mul.mp ((dvd_mul_right r s).trans h) with h' | h'
  · have e := (Nat.prime_dvd_prime_iff_eq hr hp).mp h'
    subst r
    have e := (Nat.prime_dvd_prime_iff_eq hs hq).mp
      ((mul_dvd_mul_iff_left hp.ne_zero).mp h)
    rw [e]
  · have e := (Nat.prime_dvd_prime_iff_eq hr hq).mp h'
    subst r
    have h' : q * s ∣ q * p := by simpa [mul_comm] using h
    have e := (Nat.prime_dvd_prime_iff_eq hs hp).mp
      ((mul_dvd_mul_iff_left hq.ne_zero).mp h')
    rw [e, mul_comm]

lemma pair_with_common_prime {a b c d p : ℕ}
    (ha : SP a) (hb : SP b) (hc : SP c) (hd : SP d)
    (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b)
    (h : IsSquare (a * b * c * d)) : a * c = b * d ∨ a * d = b * c := by
  obtain ⟨q, hq, rfl⟩ := ha.factor hp hpa
  obtain ⟨r, hr, rfl⟩ := hb.factor hp hpb
  have h' : IsSquare (q * r * c * d) := cancel_square hp.ne_zero
    (by convert h using 1 <;> ring)
  have hqdiv : q ∣ r * c * d := dvd_partner hq.squarefree
    (by simpa [mul_assoc] using h')
  rcases hq.dvd_mul.mp hqdiv with hqrc | hqd
  · rcases hq.dvd_mul.mp hqrc with hqr | hqc
    · have e := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
      subst q
      have e := squarefree_eq hc.squarefree hd.squarefree
        (cancel_square hr.ne_zero (by simpa [mul_assoc] using h'))
      exact Or.inl (by rw [e])
    · obtain ⟨s, hs, rfl⟩ := hc.factor hq hqc
      have hsquare : IsSquare (d * (r * s)) := cancel_square hq.ne_zero
        (by convert h' using 1 <;> ring)
      have e := hd.eq_of_dvd hr hs (dvd_partner hd.squarefree hsquare)
      exact Or.inr (by rw [e]; ring)
  · obtain ⟨s, hs, rfl⟩ := hd.factor hq hqd
    have hsquare : IsSquare (c * (r * s)) := cancel_square hq.ne_zero
      (by convert h' using 1 <;> ring)
    have e := hc.eq_of_dvd hr hs (dvd_partner hc.squarefree hsquare)
    exact Or.inl (by rw [e]; ring)

theorem square_product_iff_pairing {a b c d : ℕ}
    (ha : SP a) (hb : SP b) (hc : SP c) (hd : SP d) :
    IsSquare (a * b * c * d) ↔ a * b = c * d ∨ a * c = b * d ∨ a * d = b * c := by
  constructor
  · intro h
    have haCopy := ha
    obtain ⟨p, q, hp, _, _, haeq⟩ := haCopy
    have hpa : p ∣ a := haeq ▸ dvd_mul_right p q
    have hpdiv : p ∣ b * c * d := hpa.trans
      (dvd_partner ha.squarefree (by simpa [mul_assoc] using h))
    rcases hp.dvd_mul.mp hpdiv with hpbc | hpd
    · rcases hp.dvd_mul.mp hpbc with hpb | hpc
      · exact Or.inr (pair_with_common_prime ha hb hc hd hp hpa hpb h)
      · rcases pair_with_common_prime ha hc hb hd hp hpa hpc
          (by convert h using 1 <;> ring) with he | he
        · exact Or.inl he
        · exact Or.inr (Or.inr (by simpa [mul_comm] using he))
    · rcases pair_with_common_prime ha hd hb hc hp hpa hpd
        (by convert h using 1 <;> ring) with he | he
      · exact Or.inl (by simpa [mul_comm] using he)
      · exact Or.inr (Or.inl (by simpa [mul_comm] using he))
  · rintro (h | h | h)
    · exact ⟨a*b, by calc a*b*c*d = (a*b)*(c*d) := by ring
                         _ = (a*b)*(a*b) := by rw [h]⟩
    · exact ⟨a*c, by calc a*b*c*d = (a*c)*(b*d) := by ring
                         _ = (a*c)*(a*c) := by rw [h]⟩
    · exact ⟨a*d, by calc a*b*c*d = (a*d)*(b*c) := by ring
                         _ = (a*d)*(a*d) := by rw [h]⟩

theorem ordered_product {a b c d : ℕ} (ha : SP a) (hb : SP b) (hc : SP c) (hd : SP d)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hsq : IsSquare (a*b*c*d)) :
    a*d = b*c := by
  rcases (square_product_iff_pairing ha hb hc hd).mp hsq with h | h | h
  · have hbd : b ≤ d := hbc.trans hcd
    have hac : a ≤ c := hab.trans hbc
    have e : a = c := (mul_right_cancel₀ (Nat.ne_of_gt hb.pos))
      (le_antisymm (Nat.mul_le_mul_right b hac)
        (by calc c*b ≤ c*d := Nat.mul_le_mul_left c hbd
                 _ = a*b := h.symm))
    have e' : b = d := mul_left_cancel₀ (Nat.ne_of_gt hc.pos) (by simpa [e] using h)
    have : a = b := by omega
    simp_all
  · have e : a = b := (mul_right_cancel₀ (Nat.ne_of_gt hc.pos))
      (le_antisymm (Nat.mul_le_mul_right c hab)
        (by calc b*c ≤ b*d := Nat.mul_le_mul_left b hcd
                 _ = a*c := h.symm))
    have e' : c = d := mul_left_cancel₀ (Nat.ne_of_gt hb.pos) (by simpa [e] using h)
    simp_all
  · exact h

end Erdos888.SquarefreeSemiprimes

theorem OMA.solution : OMA.R_Erdos888_erdos_888_variants_semiprimes_R1.H2 := by
  intro p q r s t u v w hp hq hpq hr hs hrs ht hu htu hv hw hvw hab hbc hcd hsq
  exact Erdos888.SquarefreeSemiprimes.ordered_product
    ⟨p,q,hp,hq,hpq.ne,rfl⟩ ⟨r,s,hr,hs,hrs.ne,rfl⟩
    ⟨t,u,ht,hu,htu.ne,rfl⟩ ⟨v,w,hv,hw,hvw.ne,rfl⟩ hab hbc hcd hsq
