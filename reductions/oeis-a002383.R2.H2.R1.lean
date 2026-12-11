import OMAReductions.R_oeis_a002383_R2

/-!
A common signed repunit prime is one modulo both prime lengths. If it is
instead two modulo three, both signed bases must be one modulo three and
both lengths must be two modulo three. The two residual problems use these
constraints separately, along with the ordering of the absolute bases.
-/

namespace OMA.R_oeis_a002383_R2_H2_R1

open Finset

private theorem anti_repunit {p c r : ℕ} (hr : Odd r)
    (heq : p * (c + 1) = c ^ r + 1) :
    (∑ i ∈ range r, (-(c : ℤ)) ^ i) = (p : ℤ) := by
  have heq' : (p : ℤ) * ((c : ℤ) + 1) = (c : ℤ) ^ r + 1 := by exact_mod_cast heq
  have hne : (1 : ℤ) - (-(c : ℤ)) ≠ 0 := by omega
  apply mul_right_cancel₀ hne
  rw [geom_sum_mul_neg, hr.neg_pow]
  linarith only [heq']

private theorem length_dvd {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hlp : l < p)
    (x : ZMod l) (hs : (∑ i ∈ range l, x ^ i) = (p : ZMod l)) : l ∣ p - 1 := by
  let _ : Fact l.Prime := ⟨hl⟩
  have hn : x ≠ 1 := by
    intro h
    have hz : (p : ZMod l) = 0 := by
      simpa [h, ZMod.natCast_self] using hs.symm
    have hdiv : l ∣ p := (ZMod.natCast_eq_zero_iff p l).mp hz
    exact (ne_of_lt hlp) ((Nat.prime_dvd_prime_iff_eq hl hp).mp hdiv)
  have hmul : (p : ZMod l) * (x - 1) = 1 * (x - 1) := by
    rw [← hs, geom_sum_mul, ZMod.pow_card, one_mul]
  have hp1 : (p : ZMod l) = 1 := mul_right_cancel₀ (sub_ne_zero.mpr hn) hmul
  have hmod := (ZMod.natCast_eq_natCast_iff p 1 l).mp (by simpa using hp1)
  exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp hmod.symm

private theorem mod_three_of_repunit {n : ℕ} (hn : Odd n) (x : ZMod 3)
    (hs : (∑ i ∈ range n, x ^ i) = (2 : ZMod 3)) : x = 1 ∧ (n : ZMod 3) = 2 := by
  have residues : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = -1 := by decide
  rcases residues x with rfl | rfl | rfl
  · have hsum : (∑ i ∈ range n, (0 : ZMod 3) ^ i) = 1 := by
      rw [Finset.sum_eq_single 0]
      · exact pow_zero _
      · intro i _ hi
        exact zero_pow hi
      · intro h
        have hpos := hn.pos
        simp [hpos] at h
    rw [hsum] at hs
    exact ((by decide : (1 : ZMod 3) ≠ 2) hs).elim
  · exact ⟨rfl, by simpa using hs⟩
  · have hm := geom_sum_mul (-1 : ZMod 3) n
    rw [hs, hn.neg_one_pow] at hm
    exact ((by decide : (2 : ZMod 3) * (-1 - 1) ≠ -1 - 1) hm).elim

private theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private theorem base_order {p b c q r : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) (hr : 5 ≤ r)
    (hrq : r < q) (hs : (∑ i ∈ range q, b ^ i) = p)
    (heq : p * (c + 1) = c ^ r + 1) : b < c := by
  have hlow : b ^ (q - 1) + 1 ≤ p := hs ▸ OMA.R_oeis_a002383_R2.sum_ge_ends b q (by omega)
  have hpow : c ^ r = c ^ (r - 1) * c := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hgt : 1 < c ^ (r - 1) := by
    have hbase : c ^ 1 ≤ c ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simp at hbase
    omega
  have hu : p < c ^ (r - 1) := by
    refine Nat.lt_of_mul_lt_mul_right
      (show p * (c + 1) < c ^ (r - 1) * (c + 1) from ?_)
    rw [heq, Nat.mul_add, ← hpow, Nat.mul_one]
    omega
  by_contra! h
  have hb' : c ^ (r - 1) ≤ b ^ (q - 1) :=
    (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  omega

/-- Find a quadratic representation in the residue class that can support one. -/
def H1 : Prop :=
  ∀ p b c q r : ℕ, p.Prime → 2 ≤ b → b < c → q.Prime → r.Prime →
    5 ≤ r → r < q → 11 ≤ q → q * r ∣ p - 1 → p % 3 = 1 →
    (∑ i ∈ range q, b ^ i) = p → p * (c + 1) = c ^ r + 1 →
    ∃ k : ℕ, p = k ^ 2 + k + 1

/-- Exclude residue two modulo three using its forced bases and lengths. -/
def H2 : Prop :=
  ∀ p b c q r : ℕ, p.Prime → 2 ≤ b → b < c → q.Prime → r.Prime →
    5 ≤ r → r < q → 11 ≤ q → q * r ∣ p - 1 → p % 3 = 2 →
    b % 3 = 1 → c % 3 = 2 → q % 3 = 2 → r % 3 = 2 →
    (∑ i ∈ range q, b ^ i) = p → p * (c + 1) = c ^ r + 1 → False

theorem main : H1 → H2 → OMA.R_oeis_a002383_R2.H2 := by
  intro hone htwo p b c q r hp hb hc hq hr _ hr5 hrq hq11 hsum hanti
  have hqodd := hq.odd_of_ne_two (by omega)
  have hrodd := hr.odd_of_ne_two (by omega)
  have hq_lt_p : q < p := by
    have hbound : b ^ (q - 1) + 1 ≤ p :=
      hsum ▸ OMA.R_oeis_a002383_R2.sum_ge_ends b q (by omega)
    have hpow := (succ_le_two_pow (q - 1)).trans (Nat.pow_le_pow_left hb (q - 1))
    omega
  have hsigned := anti_repunit hrodd hanti
  have hpositive (m : ℕ) : (∑ i ∈ range q, (b : ZMod m) ^ i) = (p : ZMod m) := by
    simpa using congrArg (fun n : ℕ => (n : ZMod m)) hsum
  have hnegative (m : ℕ) : (∑ i ∈ range r, (-(c : ZMod m)) ^ i) = (p : ZMod m) := by
    simpa using congrArg (fun n : ℤ => (n : ZMod m)) hsigned
  have hdivq := length_dvd hp hq hq_lt_p _ (hpositive q)
  have hdivr := length_dvd hp hr (hrq.trans hq_lt_p) _ (hnegative r)
  have hdiv := ((Nat.coprime_primes hq hr).mpr (by omega)).mul_dvd_of_dvd_of_dvd hdivq hdivr
  have hbc := base_order hb hc hr5 hrq hsum hanti
  have hnotzero : p % 3 ≠ 0 := by
    intro h
    have hdiv3 := Nat.dvd_of_mod_eq_zero h
    have h3 : Nat.Prime 3 := by decide
    have := (Nat.prime_dvd_prime_iff_eq h3 hp).mp hdiv3
    omega
  by_cases hmod : p % 3 = 1
  · exact hone p b c q r hp hb hbc hq hr hr5 hrq hq11 hdiv hmod hsum hanti
  · have hmod2 : p % 3 = 2 := by omega
    have hp2 : (p : ZMod 3) = 2 :=
      (ZMod.natCast_eq_natCast_iff p 2 3).mpr (by simpa [Nat.ModEq] using hmod2)
    have ⟨hb1, hq2⟩ := mod_three_of_repunit hqodd _ ((hpositive 3).trans hp2)
    have ⟨hc1, hr2⟩ := mod_three_of_repunit hrodd _ ((hnegative 3).trans hp2)
    have hc2 : (c : ZMod 3) = 2 := by
      calc
        (c : ZMod 3) = -(-(c : ZMod 3)) := (neg_neg _).symm
        _ = -1 := by rw [hc1]
        _ = 2 := by decide
    have hres (n k : ℕ) (hk : k < 3) (h : (n : ZMod 3) = (k : ZMod 3)) : n % 3 = k := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hk] using (ZMod.natCast_eq_natCast_iff n k 3).mp h
    exact (htwo p b c q r hp hb hbc hq hr hr5 hrq hq11 hdiv hmod2
      (hres b 1 (by decide) hb1) (hres c 2 (by decide) hc2)
      (hres q 2 (by decide) hq2) (hres r 2 (by decide) hr2) hsum hanti).elim

end OMA.R_oeis_a002383_R2_H2_R1
