import OMAStatements.S_oeis_a308643

namespace OMA.S_oeis_a308643

lemma prime_odd_three {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) : 3 ≤ p := by
  obtain ⟨a, ha⟩ := ho
  have := hp.two_le
  omega

lemma third_affine {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (thirdFactor p q : ℤ) = affineValue p q := by
  have hm : 0 < (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
  unfold thirdFactor affineValue
  rw [Nat.cast_sub (by omega : 1 ≤ (p - 1) * (q - 1)), Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q)]
  push_cast
  ring

lemma third_sum {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    p + q + thirdFactor p q = p * q := by
  have hh : (p : ℤ) + (q : ℤ) + (thirdFactor p q : ℤ) = (p : ℤ) * (q : ℤ) := by
    rw [third_affine hp hq]
    unfold affineValue
    ring
  exact_mod_cast hh

lemma third_large_right {p q : ℕ} (hp : 3 ≤ p) (hq : 4 ≤ q) :
    q < thirdFactor p q := by
  have h : 2 * (q - 1) ≤ (p - 1) * (q - 1) :=
    Nat.mul_le_mul_right (q - 1) (by omega)
  unfold thirdFactor
  omega

lemma third_large {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hne : p ≠ q) :
    p < thirdFactor p q ∧ q < thirdFactor p q := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hl := third_large_right hp (show 4 ≤ q by omega)
    exact ⟨h.trans hl, hl⟩
  · have hl : p < thirdFactor p q := by
      simpa only [thirdFactor, mul_comm] using third_large_right hq (show 4 ≤ p by omega)
    exact ⟨hl, h.trans hl⟩

lemma prime_coprime_of_ne {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) : Nat.Coprime p q :=
  hp.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))

lemma term_of_eligible {p q : ℕ} (hp : Nat.Prime p) (hop : Odd p)
    (he : Eligible p q) : IsTerm (p * q * thirdFactor p q) := by
  classical
  obtain ⟨hq, hoq, hpq, hr⟩ := he
  have hp3 := prime_odd_three hp hop
  have hq3 := prime_odd_three hq hoq
  let r := thirdFactor p q
  change Nat.Prime r at hr
  obtain ⟨hpr, hqr⟩ : p < r ∧ q < r := third_large hp3 hq3 hpq
  have hc := prime_coprime_of_ne hp hq hpq
  have hcr := (prime_coprime_of_ne hp hr hpr.ne).mul_left
    (prime_coprime_of_ne hq hr hqr.ne)
  have hs := Nat.squarefree_mul_iff.mpr ⟨hcr,
    Nat.squarefree_mul_iff.mpr ⟨hc, hp.prime.squarefree, hq.prime.squarefree⟩,
    hr.prime.squarefree⟩
  have hor : Odd r := hr.eq_two_or_odd'.resolve_left (by omega)
  have hprod : 1 < p * q := by
    have h := Nat.mul_le_mul_left p (show 1 ≤ q by omega)
    simp only [mul_one] at h
    omega
  have hbig : 1 < p * q * r := by
    have h := Nat.mul_le_mul_left (p * q) (show 1 ≤ r by omega)
    simp only [mul_one] at h
    omega
  have hf : (p * q * r).primeFactors = {p, q, r} := by
    rw [hcr.primeFactors_mul, hc.primeFactors_mul, hp.primeFactors, hq.primeFactors,
      hr.primeFactors]
    ext x
    simp [or_assoc]
  have hsum : Finset.sum (p * q * r).primeFactors (fun d => d) = p * q := by
    calc
      _ = p + q + r := by
        rw [hf]
        simp [Finset.sum_insert, hpq, hpr.ne, hqr.ne, add_assoc]
      _ = p * q := third_sum hp3 hq3
  change IsTerm (p * q * r)
  refine ⟨(hop.mul hoq).mul hor, hs, hbig, Nat.not_prime_mul (by omega) hr.ne_one, ?_⟩
  rw [hsum]
  exact dvd_mul_right _ _

lemma forms_admissible (p : ℕ) (ℓ : ℕ) (hℓ : Nat.Prime ℓ) :
    ∃ q : ℕ, 0 < q ∧ ¬ ((ℓ : ℤ) ∣ (q : ℤ) * affineValue p q) := by
  refine ⟨1, Nat.one_pos, ?_⟩
  have ha : affineValue p 1 = -1 := by simp [affineValue]
  rw [ha, Nat.cast_one, one_mul]
  intro hd
  have h1 : (ℓ : ℤ) ∣ (1 : ℤ) := by simpa using hd
  have hn : ℓ ∣ 1 := by exact_mod_cast h1
  exact hℓ.ne_one (Nat.dvd_one.mp hn)

lemma infinitely_many_eligible (hd : DicksonForForms) {p : ℕ}
    (hp : Nat.Prime p) (hop : Odd p) : Set.Infinite {q : ℕ | Eligible p q} := by
  have hi := hd p hp hop (forms_admissible p)
  have hf : ({2, p} : Set ℕ).Finite := (Set.finite_singleton p).insert 2
  have hi' : ({q : ℕ | Nat.Prime q ∧ Nat.Prime (affineValue p q).toNat} \
      ({2, p} : Set ℕ)).Infinite := by first | exact hi.sdiff hf | exact hi.diff hf
  refine hi'.mono ?_
  intro q hq
  obtain ⟨⟨hq, hr⟩, hne⟩ := hq
  have hn : q ≠ 2 ∧ q ≠ p := by simpa using hne
  have hoq := hq.eq_two_or_odd'.resolve_left hn.1
  rw [← third_affine (prime_odd_three hp hop) (prime_odd_three hq hoq)] at hr
  exact ⟨hq, hoq, hn.2.symm, by simpa using hr⟩

lemma infinitely_many_products (hd : DicksonForForms) {p : ℕ}
    (hp : Nat.Prime p) (hop : Odd p) :
    Set.Infinite {k : ℕ |
        IsTerm k ∧ ∃ q : ℕ, Eligible p q ∧ k = p * q * thirdFactor p q} := by
  let f : ℕ → ℕ := fun q => p * q * thirdFactor p q
  have hm : StrictMonoOn f {q : ℕ | Eligible p q} := by
    intro a ha b hb hab
    have h₁ : p * a < p * b := Nat.mul_lt_mul_of_pos_left hab hp.pos
    have h₂ : thirdFactor p a ≤ thirdFactor p b :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hab.le 1)) 1
    have ha' : Eligible p a := ha
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h₁ ha'.2.2.2.pos)
      (Nat.mul_le_mul_left _ h₂)
  refine Set.infinite_of_injOn_mapsTo hm.injOn ?_ (infinitely_many_eligible hd hp hop)
  intro q hq
  exact ⟨term_of_eligible hp hop hq, q, hq, rfl⟩

end OMA.S_oeis_a308643

open OMA.S_oeis_a308643

theorem OMA.solution : type_of% @OMA.S_oeis_a308643.main := by
  exact ⟨fun _ _ hp ho he => term_of_eligible hp ho he,
    fun hd _ hp ho => infinitely_many_products hd hp ho⟩
