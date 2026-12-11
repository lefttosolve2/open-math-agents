import OMAStatements.S_oeis_a242720

/-!
# Shifted semiprime witnesses for A242720

For a prime threshold `p`, use the even candidate `k = p*q + 3`, where `q` is
prime and `p ≤ q < p^3`. The first number `k-3` is composite with least prime
factor `p`. Opposite nonzero residues of `p` and `q` modulo 3 exclude 3 from
`k-1`, and parity and the shift exclude 2 and `p`. Thus only primes in `[5,p)`
need to be sifted from `p*q + 2`. The proof also certifies all thresholds up
to 31 explicitly.

Source for the shifted semiprime approach: V. Shevelev, Theorems on twin
primes - dual case, Section 10 (https://arxiv.org/abs/0912.4006).
Credit: @para1lel
-/

namespace OMA.R_oeis_a242720_R1

private theorem minFac_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) : (p*q).minFac = p := by
  have hd : p ∣ p*q := ⟨q, rfl⟩
  have hprod : 2*p ≤ p*q := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left p hq.two_le
  let r := (p*q).minFac
  change r = p
  have hr : r.Prime := Nat.minFac_prime (by have := hp.two_le; omega)
  have hrle : r ≤ p := Nat.minFac_le_of_dvd hp.two_le hd
  rcases hr.dvd_mul.mp (show r ∣ p*q from Nat.minFac_dvd (p*q)) with h | h
  · exact ((Nat.dvd_prime hp).mp h).resolve_left hr.ne_one
  · have heq : r = q := ((Nat.dvd_prime hq).mp h).resolve_left hr.ne_one
    exact le_antisymm hrle (hpq.trans_eq heq.symm)

private theorem shifted_witness {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hbound : q < p^3) (hres : (p*q) % 3 = 2)
    (hsift : ∀ r : ℕ, r.Prime → 5 ≤ r → r < p → ¬ r ∣ p*q+2) :
    ∃ k : ℕ, Even k ∧ k ≤ p^4 ∧ ¬ ((k-3).Prime ∧ (k-1).Prime) ∧
      (k-3).minFac < (k-1).minFac ∧ p ≤ (k-3).minFac := by
  have hprod : 2*p ≤ p*q := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left p hq.two_le
  have hodd : (p*q) % 2 = 1 := Nat.odd_iff.mp
    ((hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega)))
  have hcomposite : ¬ (p*q).Prime := by
    intro h
    rcases (Nat.dvd_prime h).mp (show p ∣ p*q from ⟨q, rfl⟩) with h | h <;> omega
  have hshift : p < (p*q+2).minFac := by
    let r := (p*q+2).minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hd : r ∣ p*q+2 := Nat.minFac_dvd _
    by_contra! hle
    have hrp : r ≠ p := by
      intro h
      have hshiftDvd : p ∣ p*q+2 := h ▸ hd
      have htwo := Nat.dvd_sub hshiftDvd (show p ∣ p*q from ⟨q, rfl⟩)
      have hp2 : p ≤ 2 := Nat.le_of_dvd (by omega) (show p ∣ 2 by simpa using htwo)
      omega
    have hr5 : 5 ≤ r := by
      by_contra! hsmall
      have hr2 := hr.two_le
      interval_cases r
      · have hm := Nat.mod_eq_zero_of_dvd hd
        omega
      · have hm := Nat.mod_eq_zero_of_dvd hd
        omega
      · norm_num at hr
    exact hsift r hr hr5 (by omega) hd
  have hk : p*q+3 ≤ p^4 := calc
    p*q+3 ≤ p*q+p := by omega
    _ = p*(q+1) := by ring
    _ ≤ p*p^3 := Nat.mul_le_mul_left p (by omega)
    _ = p^4 := by ring
  refine ⟨p*q+3, Nat.even_iff.mpr (by omega), hk, ?_⟩
  rw [show p*q+3-3 = p*q by omega, show p*q+3-1 = p*q+2 by omega,
    minFac_semiprime hp hq hpq]
  exact ⟨fun h => hcomposite h.1, hshift, le_rfl⟩

private theorem certified_prefix {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp31 : p ≤ 31) :
    ∃ k : ℕ, Even k ∧ k ≤ p^4 ∧ ¬ ((k-3).Prime ∧ (k-1).Prime) ∧
      (k-3).minFac < (k-1).minFac ∧ p ≤ (k-3).minFac := by
  have h : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨
      p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
    interval_cases p <;> norm_num at hp <;> norm_num
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨12, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨80, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨212, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨224, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨530, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨440, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨854, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1250, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1460, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

def H1 : Prop := ∀ p : ℕ, p.Prime → 31 < p → p % 3 = 1 →
  ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ q < p^3 ∧ q % 3 = 2 ∧
    ∀ r : ℕ, r.Prime → 5 ≤ r → r < p → ¬ r ∣ p*q+2

def H2 : Prop := ∀ p : ℕ, p.Prime → 31 < p → p % 3 = 2 →
  ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ q < p^3 ∧ q % 3 = 1 ∧
    ∀ r : ℕ, r.Prime → 5 ≤ r → r < p → ¬ r ∣ p*q+2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242720.main := by
  intro h1 h2 n hn
  let p := OMA.S_oeis_a242720.pr n
  have hinf := Nat.infinite_setOfPred_prime
  have hp : p.Prime := Nat.nth_mem_of_infinite hinf (n-1)
  have hp3 : 3 ≤ p := by
    rw [← Nat.nth_prime_one_eq_three]
    exact (Nat.nth_strictMono hinf).monotone (show 1 ≤ n-1 by omega)
  by_cases hp31 : p ≤ 31
  · exact certified_prefix hp hp3 hp31
  have hres : p % 3 = 1 ∨ p % 3 = 2 := by
    have hnd : ¬ 3 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
    have hm : p % 3 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    omega
  rcases hres with hres | hres
  · obtain ⟨q, hq, hpq, hb, hqres, hsift⟩ := h1 p hp (by omega) hres
    exact shifted_witness hp hq hp3 hpq hb (by rw [Nat.mul_mod, hres, hqres]) hsift
  · obtain ⟨q, hq, hpq, hb, hqres, hsift⟩ := h2 p hp (by omega) hres
    exact shifted_witness hp hq hp3 hpq hb (by rw [Nat.mul_mod, hres, hqres]) hsift

end OMA.R_oeis_a242720_R1
