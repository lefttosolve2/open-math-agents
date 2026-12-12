import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1
import Mathlib

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1

theorem exact_power_iff_dvd_content {N k : ℕ} (hN : 0 < N) :
    (∃ a : ℕ, a ^ k = N) ↔ k ∣ (N.primeFactors.gcd (fun p => N.factorization p)) := by
  constructor
  · rintro ⟨a, rfl⟩
    apply Finset.dvd_gcd
    intro p _
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · intro hk
    have hv : ∀ p ∈ N.primeFactors, k ∣ N.factorization p := Finset.dvd_gcd_iff.mp hk
    refine ⟨∏ p ∈ N.primeFactors, p ^ (N.factorization p / k), ?_⟩
    rw [← Finset.prod_pow]
    calc
      _ = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
        refine Finset.prod_congr rfl (fun p hp => ?_)
        rw [← pow_mul, Nat.div_mul_cancel (hv p hp)]
      _ = N := (Nat.prod_primeFactors_pow_factorization hN.ne').symm

theorem exponentContent_pos {N : ℕ} (hN : 1 < N) : 0 < (N.primeFactors.gcd (fun p => N.factorization p)) := by
  obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd hN.ne'
  apply Nat.pos_of_ne_zero
  apply Finset.gcd_ne_zero_iff.mpr
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdiv, by omega⟩,
    (hp.factorization_pos_of_dvd (by omega) hdiv).ne'⟩

/-- A reduced fraction u/v in (0,1) determines all signatures at once, by
three divisibilities. The complementary numerator is automatically coprime
to both original entries, so no further search over common divisors is needed. -/
theorem primitive_fraction_power_iff {u v i j r : ℕ}
    (hu : 0 < u) (huv : u < v) (hred : u.Coprime v)
    (hi : 0 < i) (hj : 0 < j) (hr : 0 < r) :
    (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
      a ^ i = u ∧ c ^ r = v ∧ a ^ i + b ^ j = c ^ r) ↔
      i ∣ (u.primeFactors.gcd (fun p => u.factorization p)) ∧ j ∣ ((v-u).primeFactors.gcd (fun p => (v-u).factorization p)) ∧ r ∣ (v.primeFactors.gcd (fun p => v.factorization p)) := by
  constructor
  · rintro ⟨a,b,c,_,_,_,_,_,_,ha,hc,he⟩
    have hb : b ^ j = v - u := by omega
    exact ⟨(exact_power_iff_dvd_content hu).mp ⟨a,ha⟩,
      (exact_power_iff_dvd_content (by omega)).mp ⟨b,hb⟩,
      (exact_power_iff_dvd_content (by omega)).mp ⟨c,hc⟩⟩
  · rintro ⟨h₁,h₂,h₃⟩
    obtain ⟨a,ha⟩ := (exact_power_iff_dvd_content hu).mpr h₁
    obtain ⟨b,hb⟩ := (exact_power_iff_dvd_content (by omega)).mpr h₂
    obtain ⟨c,hc⟩ := (exact_power_iff_dvd_content (by omega)).mpr h₃
    have ha0 : 0 < a := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz, hi.ne'] at ha; omega
    have hb0 : 0 < b := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz, hj.ne'] at hb; omega
    have hc0 : 0 < c := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz, hr.ne'] at hc; omega
    have hab := (Nat.coprime_sub_self_right huv.le).mpr hred
    have hbc := (Nat.coprime_self_sub_left huv.le).mpr hred
    rw [← hb, ← ha, Nat.coprime_pow_left_iff hi, Nat.coprime_pow_right_iff hj] at hab
    rw [← hb, ← hc, Nat.coprime_pow_left_iff hj, Nat.coprime_pow_right_iff hr] at hbc
    rw [← ha, ← hc, Nat.coprime_pow_left_iff hi, Nat.coprime_pow_right_iff hr] at hred
    exact ⟨a,b,c,ha0,hb0,hc0,hab,hred,hbc,ha,hc,by omega⟩

open Polynomial

/-- Over the rationals a primitive polynomial family in a fixed Beal
signature must be constant, even allowing three nonzero scalar factors.
This applies the polynomial Fermat-Catalan theorem from Mathlib. -/
theorem primitive_polynomial_layer_constant {A B C : ℚ[X]} {i j r : ℕ}
    (hi : 3 ≤ i) (hj : 3 ≤ j) (hr : 3 ≤ r)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hcop : IsCoprime A B)
    {d e f : ℚ} (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (h : Polynomial.C d * A ^ i + Polynomial.C e * B ^ j = Polynomial.C f * C ^ r) :
    A.natDegree = 0 ∧ B.natDegree = 0 ∧ C.natDegree = 0 := by
  have bound : j*r + r*i + i*j ≤ i*j*r := by
    have h₁ := Nat.mul_le_mul_right (j*r) hi
    have h₂ := Nat.mul_le_mul_right (r*i) hj
    have h₃ := Nat.mul_le_mul_right (i*j) hr
    nlinarith only [h₁, h₂, h₃]
  apply Polynomial.flt_catalan (p := i) (q := j) (r := r)
    (by omega) (by omega) (by omega) bound (by exact_mod_cast (by omega : i ≠ 0))
    (by exact_mod_cast (by omega : j ≠ 0)) (by exact_mod_cast (by omega : r ≠ 0))
    hA hB hC hcop hd he (neg_ne_zero.mpr hf)
  rw [map_neg, neg_mul, h, add_neg_cancel]

def H1 : Prop := ∀ (a b c i j r : ℕ), 0 < a → 0 < b → 0 < c →
    a.Coprime b → a.Coprime c → b.Coprime c → 3 ≤ r →
    a^i + b^j = c^r → ((∀ n, Odd n → 3 ≤ n → (∃ x : ℕ, a^i = x^n) → (∃ y : ℕ, b^j = y^n) →
      ¬ ∃ p k : ℕ, p.Prime ∧ c = p^k) ∧
    (∀ p : ℕ, p.Prime → Odd p → (∃ z : ℕ, c^r = z^p) →
      ((∃ x : ℕ, a^i = x^p) → ∃ q : ℕ, q.Prime ∧ q ∣ b ∧ 2*p ∣ q-1) ∧
      ((∃ y : ℕ, b^j = y^p) → ∃ q : ℕ, q.Prime ∧ q ∣ a ∧ 2*p ∣ q-1)) ∧
    (∀ n : ℕ, n = 3 ∨ n = 4 → (∃ x : ℕ, a^i = x^n) → (∃ y : ℕ, b^j = y^n) →
      ¬ ∃ z : ℕ, c^r = z^n))

def H2 : Prop := ∀ U V W : ℕ, 0 < U → 0 < V → (((∃ x : ℕ, U = x^4) ∧ (∃ y : ℕ, V = y^4) ∧ (∃ z : ℕ, W = z^2)) ∨
    ((∃ x : ℕ, U = x^4) ∧ (∃ y : ℕ, V = y^2) ∧ (∃ z : ℕ, W = z^4)) ∨
    ((∃ x : ℕ, U = x^2) ∧ (∃ y : ℕ, V = y^4) ∧ (∃ z : ℕ, W = z^4))) → U + V ≠ W

def H3 : Prop := ∀ b c j r : ℕ, 0 < b → 3 ≤ j → 3 ≤ r →
    ((∃ q d : ℕ, q.Prime ∧ 0 < d ∧ b = q^d) ∨
    (∃ x : ℕ, b^j = x^2) ∨
    (∃ p k : ℕ, p.Prime ∧ c = p^k)) → 1 + b^j ≠ c^r

/-- In a reduced fraction u/v, the three power divisibilities and the
prime obstructions can be expressed without a search over bases. -/
def H4 : Prop := ∀ u v i j r : ℕ,
    let a := Nat.nthRoot i u
    let b := Nat.nthRoot j (v-u)
    let c := Nat.nthRoot r v
    let content (s : ℕ) := s.primeFactors.gcd (fun p => s.factorization p)
    let norm (k : ℕ) := k = 4 ∨ (k.Prime ∧ Odd k)
    let mark (s k : ℕ) := ∃ x : ℕ, s = x^k
    let pp (s : ℕ) := ∃ p k : ℕ, p.Prime ∧ s = p^k
    let residue (s p : ℕ) := ∃ q : ℕ, q.Prime ∧ q ∣ s ∧ 2*p ∣ q-1
    let U := a^i
    let V := b^j
    let W := c^r
    let unitBad (s k : ℕ) := (∃ p d : ℕ, p.Prime ∧ 0 < d ∧ s = p^d) ∨ mark (s^k) 2 ∨ pp c
    0 < u → u < v → u.Coprime v → norm i → norm j → norm r → i < j →
    i ∣ content u → j ∣ content (v-u) → r ∣ content v →
    (∀ p k : ℕ, p.Prime → p^k ∣ r →
      (p ∣ a → k+1 ≤ i → j.Coprime p → b^(p-1) ≡ 1 [MOD p^(k+1)]) ∧
      (p ∣ b → k+1 ≤ j → i.Coprime p → a^(p-1) ≡ 1 [MOD p^(k+1)])) →
    (mark W 4 → (mark U 4 → ¬ pp b) ∧ (mark V 4 → ¬ pp a)) →
    ((∀ n, Odd n → 3 ≤ n → mark U n → mark V n → ¬ pp c) ∧
      (∀ p : ℕ, p.Prime → Odd p → mark W p →
        (mark U p → residue b p) ∧ (mark V p → residue a p)) ∧
      (∀ n, n = 3 ∨ n = 4 → mark U n → mark V n → ¬ mark W n)) →
    ¬ ((mark U 4 ∧ mark V 4 ∧ mark W 2) ∨ (mark U 4 ∧ mark V 2 ∧ mark W 4) ∨
      (mark U 2 ∧ mark V 4 ∧ mark W 4)) →
    ((a = 1 → ¬ unitBad b j) ∧ (b = 1 → ¬ unitBad a i)) → False

private theorem exponent_bound {s : ℕ} (h : s = 4 ∨ (s.Prime ∧ Odd s)) : 3 ≤ s := by
  rcases h with rfl | ⟨hp,ho⟩
  · decide
  · have := hp.two_le
    have := Nat.odd_iff.mp ho
    omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1.H3 := by
  intro odds quartics units remaining m n i j r
  dsimp only
  let a := Nat.nthRoot (i/2) m
  let b := Nat.nthRoot (j/2) n
  let c := Nat.nthRoot r (a^i + b^j)
  intro hm hn hmn hsi hsj hsr hij ha hb hcop hsize horder hpar hce hrf
    htwist hlocal hram hchord eqn
  change a^(i/2) = m at ha
  change b^(j/2) = n at hb
  change c^r = a^i + b^j at eqn
  change a.Coprime c ∧ b.Coprime c at hcop
  have hi := exponent_bound hsi
  have hj := exponent_bound hsj
  have hr := exponent_bound hsr
  have ha0 : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h, show i/2 ≠ 0 by omega] at ha; omega
  have hb0 : 0 < b := by by_contra! h; simp [Nat.eq_zero_of_le_zero h, show j/2 ≠ 0 by omega] at hb; omega
  have hc0 : 0 < c := by change 2 ≤ c ∧ _ at hsize; omega
  have hab : a.Coprime b := by
    simpa only [← ha, ← hb, Nat.coprime_pow_left_iff (show 0 < i/2 by omega),
      Nat.coprime_pow_right_iff (show 0 < j/2 by omega)] using hmn
  have hU := Nat.pow_pos (n := i) ha0
  have hV := Nat.pow_pos (n := j) hb0
  have hW := Nat.pow_pos (n := r) hc0
  have hlt : a^i < c^r := by omega
  have hdiff : c^r - a^i = b^j := by omega
  have lift := remaining (a^i) (c^r) i j r
  dsimp only at lift
  rw [hdiff, Nat.nthRoot_pow (by omega : i ≠ 0), Nat.nthRoot_pow (by omega : j ≠ 0),
    Nat.nthRoot_pow (by omega : r ≠ 0)] at lift
  apply lift hU hlt ((hcop.1.pow_left i).pow_right r) hsi hsj hsr hij
    ((exact_power_iff_dvd_content hU).mp ⟨a,rfl⟩)
    ((exact_power_iff_dvd_content hV).mp ⟨b,rfl⟩)
    ((exact_power_iff_dvd_content hW).mp ⟨c,rfl⟩)
    hram hchord
    (odds a b c i j r ha0 hb0 hc0 hab hcop.1 hcop.2 hr eqn.symm)
    (fun marks => quartics _ _ _ hU hV marks eqn.symm)
  constructor
  · intro h1 bad
    have forbidden := units b c j r hb0 hj hr bad
    exact forbidden (by simpa only [h1, one_pow] using eqn.symm)
  · intro h1 bad
    have forbidden := units a c i r ha0 hi hr bad
    exact forbidden (by simpa only [h1, one_pow, add_comm] using eqn.symm)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1
