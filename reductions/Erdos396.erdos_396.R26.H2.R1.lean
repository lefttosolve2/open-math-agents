import OMAReductions.R_Erdos396_erdos_396_R26

namespace OMA.R_Erdos396_erdos_396_R26_H2_R1

open Finset

/-- A terminal string of maximal digits kills all borrows and pays for m!. -/
def H1 : Prop :=
  ∀ m n p : ℕ, m ≤ n → p.Prime → p^m ∣ n+1 →
    (n.choose m).factorization p + m.factorial.factorization p ≤ ((Ico 1 (Nat.log p (n+n) + m + 1)).filter
    (fun i => p^i ≤ n % p^i + n % p^i)).card

/-- Seek a block ending immediately before a prescribed small-prime multiple.
For larger primes only powers actually hitting the block require witnesses.
There is at most one multiple of each such prime in the block. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ n : ℕ, m ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ m → p^m ∣ n+1) ∧
    ∀ p : ℕ, p.Prime → m < p → p ≤ n →
      ∀ e : ℕ, 0 < e → n % p^e < m → e ≤ ((Ico 1 (Nat.log p (n+n) + m + 1)).filter
    (fun i => p^i ≤ n % p^i + n % p^i)).card

lemma maximal (n q : ℕ) (hq : 1 < q) (hd : q ∣ n+1) :
    n % q + 1 = q := by
  have h := Nat.mod_eq_zero_of_dvd hd
  have t := Nat.mod_lt n (by omega : 0 < q)
  by_cases a : n % q + 1 % q < q
  · rw [Nat.add_mod_of_add_mod_lt a, Nat.mod_eq_of_lt hq] at h
    omega
  · rw [Nat.mod_eq_of_lt hq] at a
    omega

lemma borrow (m n q : ℕ) (hm : m ≤ n) (hq : 0 < q)
    (h : q ≤ m % q + (n-m) % q) : n % q < m % q := by
  have a := Nat.add_mod_add_of_le_add_mod h
  rw [Nat.add_sub_of_le hm] at a
  have := Nat.mod_lt (n-m) hq
  omega

theorem small : H1 := by
  intro m n p hm hp hd
  have hb : Nat.log p n < Nat.log p (n+n) + m + 1 := by
    have := Nat.log_mono_right (b := p) (Nat.le_add_right n n)
    omega
  rw [Nat.factorization_choose hp hm hb]
  have ht (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) : n % p^i + 1 = p^i :=
    maximal n _ (one_lt_pow₀ hp.one_lt (by omega)) ((pow_dvd_pow p him).trans hd)
  have hz : ((Ico 1 (Nat.log p (n+n) + m + 1)).filter
      (fun i => p^i ≤ m % p^i + (n-m) % p^i)).card = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro i hi h
    have hi' := (mem_Ico.mp hi).1
    have hq : 0 < p^i := pow_pos hp.pos _
    have a := borrow m n _ hm hq h
    have b := Nat.mod_lt m hq
    by_cases him : i ≤ m
    · have := ht i hi' him
      omega
    · have d := ht m (by
        by_cases z : m = 0
        · simp [z] at a
        · omega) le_rfl
      have u := Nat.mod_mod_of_dvd n (pow_dvd_pow p (show m ≤ i by omega))
      have v := Nat.mod_le (n % p^i) (p^m)
      have w := Nat.lt_two_pow_self (n := m)
      have x := Nat.pow_le_pow_left hp.two_le m
      have y := Nat.mod_le m (p^i)
      omega
  rw [hz, zero_add]
  calc
    _ ≤ m := by
      have a := Nat.sub_one_mul_factorization_factorial (n := m) hp
      have b := Nat.mul_le_mul_right (m.factorial.factorization p)
        (show 1 ≤ p-1 by have := hp.two_le; omega)
      omega
    _ = (Ico 1 (m+1)).card := by simp
    _ ≤ _ := by
      apply card_le_card
      intro i hi
      obtain ⟨a,b⟩ := mem_Ico.mp hi
      have c := ht i a (by omega)
      have d : 1 < p^i := one_lt_pow₀ hp.one_lt (by omega)
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨a, by omega⟩, by omega⟩

lemma balance (a b p : ℕ) (hp : p.Prime) :
    ((a+b).choose b).factorization p + b.factorial.factorization p +
      a.factorial.factorization p = (a+b).factorial.factorization p := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left b a)
  rw [Nat.add_sub_cancel] at h
  rw [← h, Nat.factorization_mul (mul_ne_zero (Nat.choose_pos (Nat.le_add_left b a)).ne' (Nat.factorial_ne_zero b)) (Nat.factorial_ne_zero a),
    Nat.factorization_mul (Nat.choose_pos (Nat.le_add_left b a)).ne' (Nat.factorial_ne_zero b)]
  rfl

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R26.H2 := by
  intro h1 h2 k
  obtain ⟨n, hn, hs, hl⟩ := h2 (k+1) (by omega)
  refine ⟨n, hn, ?_⟩
  intro p hp hpn
  let m := k+1
  have hm : m ≤ n := hn
  have bound : (n.choose m).factorization p + m.factorial.factorization p ≤ ((Ico 1 (Nat.log p (n+n) + m + 1)).filter
    (fun i => p^i ≤ n % p^i + n % p^i)).card := by
    by_cases h : p ≤ m
    · exact h1 m n p hm hp (hs p hp h)
    rw [Nat.factorization_factorial_eq_zero_of_lt (lt_of_not_ge h), add_zero,
      Nat.factorization_choose hp hm (Nat.lt_succ_self _)]
    apply le_trans (b := (Ico 1 (((Ico 1 (Nat.log p (n+n) + m + 1)).filter
    (fun i => p^i ≤ n % p^i + n % p^i)).card + 1)).card)
    · apply card_le_card
      intro i hi
      obtain ⟨hi, hc⟩ := mem_filter.mp hi
      have a := (mem_Ico.mp hi).1
      have b := borrow m n _ hm (pow_pos hp.pos i) hc
      exact mem_Ico.mpr ⟨a, Nat.lt_succ_of_le (hl p hp (by omega) hpn i a
        (b.trans_le (Nat.mod_le _ _)))⟩
    · simp
  rw [← Nat.factorization_choose' hp (show Nat.log p (n+n) < Nat.log p (n+n)+m+1 by omega)] at bound
  have x := balance (n-m) m p hp
  rw [Nat.sub_add_cancel hm] at x
  have y := balance n n p hp
  have t : n.factorial.factorization p + n.factorial.factorization p +
      n.factorial.factorization p ≤ (n+n).factorial.factorization p +
      (n-m).factorial.factorization p := by omega
  have u := Nat.mul_le_mul_left (p-1) t
  simp only [Nat.mul_add, Nat.sub_one_mul_factorization_factorial hp] at u
  have := Nat.digit_sum_le p n
  have ha := Nat.digit_sum_le p (n+n)
  have hb := Nat.digit_sum_le p (n-m)
  rw [two_mul]
  change m + (p.digits (n-m)).sum + _ ≤ _
  omega

end OMA.R_Erdos396_erdos_396_R26_H2_R1
