import OMAReductions.R_OeisA217785_conjecture_3_R1_H2_R1

/- A higher-degree integral factorization survives modulo every prime. Its
degrees stay unchanged away from the leading coefficient and can drop by at
most one otherwise. Different primes may rule out different candidate degrees,
even if none gives an irreducible reduction. Prime-power leading coefficients
are ruled out independently.
The split at `8*k*(k+1)` is the one in the companion conjecture in OEIS A217785. -/

open Polynomial OeisA217785

namespace OMA.R_OeisA217785_conjecture_3_R1_H2_R1_H2_R1

/-- Outside the exceptional sequence, find an obstructing prime for each
possible smaller factor degree. The obstructing prime may depend on the degree. -/
def H1 : Prop :=
  ∀ n d : ℕ, 4 ≤ n → ¬ (n + 2).Prime →
    (∀ p k : ℕ, p.Prime → n + 1 ≠ p ^ k) →
    (∀ k : ℕ, 0 < k → n ≠ 8 * k * (k + 1)) →
    2 ≤ d → 2 * d ≤ n →
    ∃ p : ℕ, p.Prime ∧
      ¬ ∃ g : (ZMod p)[X], d - (if p ∣ n + 1 then 1 else 0) ≤ g.natDegree ∧
        g.natDegree ≤ d ∧ g ∣ (polyS n).map (Int.castRingHom (ZMod p))

/-- On the exceptional sequence, only factorizations whose smaller degree
is compatible with reduction at every prime remain. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k →
    let n := 8 * k * (k + 1)
    ¬ (n + 2).Prime → (∀ p e : ℕ, p.Prime → n + 1 ≠ p ^ e) →
    ∀ a b : ℤ[X], 2 ≤ a.natDegree → a.natDegree ≤ b.natDegree →
    ¬ IsUnit a.leadingCoeff → ¬ IsUnit b.leadingCoeff →
    IsCoprime a.leadingCoeff b.leadingCoeff →
    (∀ p : ℕ, p.Prime →
      ∃ g : (ZMod p)[X], a.natDegree - (if p ∣ n + 1 then 1 else 0) ≤ g.natDegree ∧
        g.natDegree ≤ a.natDegree ∧ g ∣ (polyS n).map (Int.castRingHom (ZMod p))) →
    polyS n ≠ a * b

section

private lemma prime_dvd_of_dvd_prime_power {x : ℤ} {p e : ℕ}
    (hp : p.Prime) (hx : ¬ IsUnit x) (hd : x.natAbs ∣ p ^ e) : (p : ℤ) ∣ x := by
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hd
  cases j with
  | zero => exact (hx (Int.isUnit_iff_natAbs_eq.mpr (by simpa using hj))).elim
  | succ j =>
    rw [Int.natCast_dvd, hj, pow_succ]
    exact dvd_mul_left p (p ^ j)

private lemma no_prime_power_leading {n : ℕ} {a b : ℤ[X]} (hab : polyS n = a * b)
    (hA : ¬ IsUnit a.leadingCoeff) (hB : ¬ IsUnit b.leadingCoeff)
    (hc : IsCoprime a.leadingCoeff b.leadingCoeff) :
    ∀ p e : ℕ, p.Prime → n + 1 ≠ p ^ e := by
  intro p e hp hpe
  have ht : a.leadingCoeff * b.leadingCoeff = (n : ℤ) + 1 := by
    rw [← leadingCoeff_mul, ← hab, PolyDisk.leadS]
  have ht' : a.leadingCoeff.natAbs * b.leadingCoeff.natAbs = p ^ e := by
    rw [← Int.natAbs_mul, ht, ← Int.natCast_succ, Int.natAbs_natCast]
    exact hpe
  have ha : (p : ℤ) ∣ a.leadingCoeff :=
    prime_dvd_of_dvd_prime_power hp hA ⟨b.leadingCoeff.natAbs, ht'.symm⟩
  have hb : (p : ℤ) ∣ b.leadingCoeff :=
    prime_dvd_of_dvd_prime_power hp hB ⟨a.leadingCoeff.natAbs, by rw [mul_comm]; exact ht'.symm⟩
  have hu := Int.isUnit_iff_natAbs_eq.mp (hc.isUnit_of_dvd' ha hb)
  simp only [Int.natAbs_natCast] at hu
  exact hp.ne_one hu

private lemma degree_survives {n : ℕ} {a b : ℤ[X]} (hab : polyS n = a * b)
    (hs : n = a.natDegree + b.natDegree) (hn : 1 ≤ n) {p : ℕ} (hp : p.Prime) :
    ∃ g : (ZMod p)[X], a.natDegree - (if p ∣ n + 1 then 1 else 0) ≤ g.natDegree ∧
      g.natDegree ≤ a.natDegree ∧ g ∣ (polyS n).map (Int.castRingHom (ZMod p)) := by
  let f := Int.castRingHom (ZMod p)
  let loss := if p ∣ n + 1 then 1 else 0
  have lower : n - loss ≤ ((polyS n).map f).natDegree := by
    by_cases hdiv : p ∣ n + 1
    · have hpn : ¬ p ∣ n := fun h => hp.not_dvd_one (by simpa using Nat.dvd_sub hdiv h)
      have hi : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
      have hcoeff : ((polyS n).map f).coeff (n - 1) = (n : ZMod p) := by
        rw [coeff_map, PolyDisk.coeffs, if_pos (Nat.sub_le _ _), hi]
        simp [f]
      have hnonzero : ((polyS n).map f).coeff (n - 1) ≠ 0 := by
        rw [hcoeff]
        exact fun hz => hpn ((ZMod.natCast_eq_zero_iff _ _).mp hz)
      simpa [loss, hdiv] using le_natDegree_of_ne_zero hnonzero
    · have hlead : f (polyS n).leadingCoeff ≠ 0 := by
        rw [PolyDisk.leadS, ← Int.natCast_succ]
        exact fun hz => hdiv ((ZMod.natCast_eq_zero_iff _ _).mp (by simpa [f] using hz))
      have hdegree : ((polyS n).map f).natDegree = n :=
        (natDegree_map_eq_iff.mpr (Or.inl hlead)).trans (PolyDisk.degreeS n)
      simp [loss, hdiv, hdegree]
  have hsum : n - loss ≤ (a.map f).natDegree + (b.map f).natDegree := by
    apply lower.trans
    rw [hab, Polynomial.map_mul]
    exact natDegree_mul_le
  have ha : (a.map f).natDegree ≤ a.natDegree := natDegree_map_le
  have hb : (b.map f).natDegree ≤ b.natDegree := natDegree_map_le
  change ∃ g : (ZMod p)[X], a.natDegree - loss ≤ g.natDegree ∧
    g.natDegree ≤ a.natDegree ∧ g ∣ (polyS n).map f
  refine ⟨a.map f, by omega, ha, b.map f, ?_⟩
  rw [hab, Polynomial.map_mul]

private lemma ordered_cases (h1 : H1) (h2 : H2) {n : ℕ} (hn : ¬ (n + 2).Prime)
    {a b : ℤ[X]} (ha : 2 ≤ a.natDegree) (hd : a.natDegree ≤ b.natDegree)
    (hA : ¬ IsUnit a.leadingCoeff) (hB : ¬ IsUnit b.leadingCoeff)
    (hc : IsCoprime a.leadingCoeff b.leadingCoeff) : polyS n ≠ a * b := by
  intro hab
  have degree_sum : n = a.natDegree + b.natDegree := by
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    have hb0 : b ≠ 0 := by rintro rfl; simp at hd; omega
    rw [← PolyDisk.degreeS n, hab, natDegree_mul ha0 hb0]
  have hpow := no_prime_power_leading hab hA hB hc
  have survives (p : ℕ) (hp : p.Prime) := degree_survives hab degree_sum (by omega) hp
  by_cases hex : ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)
  · obtain ⟨k, hk, rfl⟩ := hex
    exact h2 k hk hn hpow a b ha hd hA hB hc survives hab
  · obtain ⟨p, hp, obstruction⟩ :=
      h1 n a.natDegree (by omega) hn hpow (fun k hk he => hex ⟨k, hk, he⟩) ha (by omega)
    exact obstruction (survives p hp)

end

theorem main : H1 → H2 → OMA.R_OeisA217785_conjecture_3_R1_H2_R1.H2 := by
  intro h1 h2 n _ hn a b ha hb hA hB hc
  rcases le_total a.natDegree b.natDegree with hd | hd
  · exact ordered_cases h1 h2 hn ha hd hA hB hc
  · rw [mul_comm]
    exact ordered_cases h1 h2 hn hb hd hB hA hc.symm

end OMA.R_OeisA217785_conjecture_3_R1_H2_R1_H2_R1
