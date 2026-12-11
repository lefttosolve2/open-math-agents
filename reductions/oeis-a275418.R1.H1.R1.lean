import OMAReductions.R_oeis_a275418_R1

-- Reduction oeis-a275418.R1.H1.R1 of step oeis-a275418.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a275418_R1_H1_R1

open OMA.S_oeis_a275418

private theorem c_two_pow_mul (e m : ℕ) (hm : 0 < m) : c (2 ^ e * m) = c m := by
  unfold c
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hodd⟩
    exact ⟨⟨(hodd.coprime_two_right.pow_right e).dvd_of_dvd_mul_left hd, hm.ne'⟩, hodd⟩
  · rintro ⟨⟨hd, _⟩, hodd⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd _, mul_ne_zero (pow_ne_zero _ (by decide)) hm.ne'⟩,
      hodd⟩

private theorem square_of_odd_count {m : ℕ} (hm : Odd m) (hc : Odd (c m)) :
    ∃ x : ℕ, Odd x ∧ m = x ^ 2 := by
  have hm0 : m ≠ 0 := by
    rw [Nat.odd_iff] at hm
    omega
  have hFilter : m.divisors.filter Odd = m.divisors := by
    apply Finset.filter_eq_self.mpr
    intro d hd
    rcases Nat.even_or_odd d with he | ho
    · exact (hm.not_two_dvd_nat (he.two_dvd.trans (Nat.dvd_of_mem_divisors hd))).elim
    · exact ho
  rw [c, hFilter, Nat.card_divisors hm0] at hc
  have hfactor (p : ℕ) (hp : p ∈ m.primeFactors) :
      (m.factorization p / 2) * 2 = m.factorization p := by
    have hodd : Odd (m.factorization p + 1) := by
      rcases Nat.even_or_odd (m.factorization p + 1) with he | ho
      · exact (hc.not_two_dvd_nat (he.two_dvd.trans (Finset.dvd_prod_of_mem _ hp))).elim
      · exact ho
    rw [Nat.odd_iff] at hodd
    omega
  let x := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  have hx : m = x ^ 2 := by
    calc
      m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        (Nat.prod_factorization_pow_eq_self hm0).symm
      _ = ∏ p ∈ m.primeFactors, (p ^ (m.factorization p / 2)) ^ 2 := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_mul, hfactor p hp]
      _ = x ^ 2 := Finset.prod_pow _ _ _
  refine ⟨x, ?_, hx⟩
  rcases Nat.even_or_odd x with he | ho
  · exact (hm.not_two_dvd_nat (he.two_dvd.trans (hx ▸ dvd_pow_self x (by decide)))).elim
  · exact ho

private theorem squares_not_consecutive {a b : ℕ} (hb : 0 < b) : a ^ 2 ≠ b ^ 2 + 1 := by
  intro h
  have hba : b < a := by
    by_contra! hab
    have hle := Nat.pow_le_pow_left hab 2
    omega
  have hle := Nat.pow_le_pow_left (Nat.succ_le_of_lt hba) 2
  nlinarith

private theorem double_square_of_adjacent {m x : ℕ} (hm : 0 < m) (hx : 0 < x)
    (hc : Odd (c m)) (hadj : m = x ^ 2 + 1 ∨ x ^ 2 = m + 1) :
    ∃ y : ℕ, 0 < y ∧ m = 2 * y ^ 2 ∧ c m = c (y ^ 2) := by
  obtain ⟨e, u, hu, hmu⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have hu0 : 0 < u := by
    rw [Nat.odd_iff] at hu
    omega
  have hcu : Odd (c u) := by simpa [hmu, c_two_pow_mul e u hu0] using hc
  obtain ⟨v, hv, huv⟩ := square_of_odd_count hu hcu
  have hv0 : 0 < v := by
    rw [Nat.odd_iff] at hv
    omega
  let z (k : ℕ) := 2 ^ k * v
  have hz (k : ℕ) : 0 < z k := mul_pos (pow_pos (by decide) _) hv0
  have heven : ∀ k : ℕ, 2 ^ (2 * k) * u = (z k) ^ 2 := by
    intro k
    rw [huv, Nat.mul_comm 2 k, pow_mul, mul_pow]
  rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hsq : m = (z k) ^ 2 := by
      rw [hmu, show e = 2 * k by omega, heven]
    rcases hadj with h | h
    · exact (squares_not_consecutive hx (hsq.symm.trans h)).elim
    · exact (squares_not_consecutive (hz k) (h.trans (by rw [hsq]))).elim
  · have hsq : m = 2 * (z k) ^ 2 := by
      rw [hmu, show e = 2 * k + 1 by omega, pow_succ, ← heven]
      ring
    exact ⟨z k, hz k, hsq, hsq ▸ by
      simpa only [pow_one] using c_two_pow_mul 1 ((z k) ^ 2) (pow_pos (hz k) _)⟩

private theorem odd_square_mod_four {x : ℕ} (hx : Odd x) : x ^ 2 % 4 = 1 := by
  rw [Nat.odd_iff] at hx
  have h : x % 4 = 1 ∨ x % 4 = 3 := by omega
  rw [pow_two, Nat.mul_mod x x 4]
  rcases h with h | h <;> norm_num [h]

def H1 : Prop :=
  {x : ℕ | ∃ y : ℕ, 0 < y ∧ x ^ 2 = 2 * y ^ 2 + 1 ∧ c (x ^ 2) = c (y ^ 2)}.Finite

def H2 : Prop :=
  {x : ℕ | ∃ y : ℕ, 0 < y ∧ x ^ 2 + 1 = 2 * y ^ 2 ∧ c (x ^ 2) = c (y ^ 2)}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a275418_R1.H1 := by
  intro hp hm
  unfold H1 at hp
  unfold H2 at hm
  apply ((hp.image (fun x => 2 * x ^ 2 - 1)).union
    (hm.image (fun x => 2 * x ^ 2 + 1))).subset
  intro n hn
  change 1 < n ∧ c (n - 1) = c (n + 1) ∧ Odd (c (n - 1)) at hn
  rcases hn with ⟨hn, hcount, hOdd⟩
  have hOdd' : Odd (c (n + 1)) := hcount ▸ hOdd
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' n
  · have hl : Odd (n - 1) := Nat.odd_iff.mpr (by omega)
    have hr : Odd (n + 1) := Nat.odd_iff.mpr (by omega)
    obtain ⟨x, hx, hxEq⟩ := square_of_odd_count hl hOdd
    obtain ⟨y, hy, hyEq⟩ := square_of_odd_count hr hOdd'
    have hm₁ := odd_square_mod_four hx
    have hm₂ := odd_square_mod_four hy
    omega
  · have ht0 : 0 < t := by omega
    have hleft : n - 1 = 2 * t := by omega
    have hright : n + 1 = 2 * (t + 1) := by omega
    have strip (r : ℕ) (hr : 0 < r) : c (2 * r) = c r := by
      simpa only [pow_one] using c_two_pow_mul 1 r hr
    rw [hleft, strip t ht0, hright, strip (t + 1) (by omega)] at hcount
    rw [hleft, strip t ht0] at hOdd
    rw [hright, strip (t + 1) (by omega)] at hOdd'
    rcases Nat.even_or_odd t with htEven | htOdd
    · have hto : Odd (t + 1) := by
        rcases htEven with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      obtain ⟨x, hx, hxe⟩ := square_of_odd_count hto hOdd'
      have hx0 : 0 < x := by
        rw [Nat.odd_iff] at hx
        omega
      obtain ⟨y, hy, hye, hyc⟩ := double_square_of_adjacent ht0 hx0 hOdd (Or.inr hxe.symm)
      exact Or.inl ⟨x, ⟨y, hy, by omega, by simpa [← hxe, ← hyc] using hcount.symm⟩,
        by change 2 * x ^ 2 - 1 = n; omega⟩
    · obtain ⟨x, hx, hxe⟩ := square_of_odd_count htOdd hOdd
      have hx0 : 0 < x := by
        rw [Nat.odd_iff] at hx
        omega
      obtain ⟨y, hy, hye, hyc⟩ := double_square_of_adjacent (by omega) hx0 hOdd'
        (Or.inl (by omega : t + 1 = x ^ 2 + 1))
      exact Or.inr ⟨x, ⟨y, hy, by omega, by simpa [← hxe, ← hyc] using hcount⟩,
        by change 2 * x ^ 2 + 1 = n; omega⟩

end OMA.R_oeis_a275418_R1_H1_R1
