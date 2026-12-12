import OMAReductions.R_Erdos396_erdos_396_R24

namespace OMA.R_Erdos396_erdos_396_R24_H2_R1

open Finset

/-- A block ending just before a multiple of p^m costs at most m carries. -/
def H1 : Prop :=
  ∀ m n p : ℕ, m ≤ n → p.Prime → p ^ m ∣ n + 1 →
    (n.descFactorial m).factorization p ≤ n.centralBinom.factorization p

/-- Seek a simultaneous progression for small primes. For larger primes, whenever
the last a base-p digits represent a number below m, require a upper-half
residues at higher levels. Only powers meeting the block need testing. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ n : ℕ, m ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ max 2 m → p ^ m ∣ n + 1) ∧
    ∀ p : ℕ, p.Prime → max 2 m < p →
      ∀ a : ℕ, 0 < a → p ^ a ≤ n → n % p ^ a < m →
        a ≤ #{i ∈ Ico (a + 1) (Nat.log p (2*n) + 1) | p ^ i ≤ 2 * (n % p ^ i)}

lemma borrow {n m d : ℕ} (hm : m ≤ n) (hd : 0 < d)
    (h : d ≤ m % d + (n-m) % d) : n % d < m % d := by
  have e : n % d = (m % d + (n-m) % d) % d := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hm]
  have h₁ := Nat.mod_lt m hd
  have h₂ := Nat.mod_lt (n-m) hd
  rw [e, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  omega

lemma last {n d : ℕ} (hd : 0 < d) (h : d ∣ n+1) : n % d + 1 = d := by
  have e := Nat.mod_lt n hd
  by_contra hn
  have z := Nat.mod_eq_zero_of_dvd h
  have hd2 : 1 < d := by omega
  rw [Nat.add_mod, Nat.mod_eq_of_lt hd2, Nat.mod_eq_of_lt (by omega)] at z
  omega

lemma central (n p b : ℕ) (hp : p.Prime) (hb : Nat.log p (2*n) < b) :
    n.centralBinom.factorization p =
      #{i ∈ Ico 1 b | p ^ i ≤ 2 * (n % p ^ i)} := by
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (by rwa [← two_mul])]
  simp only [two_mul]

theorem small : H1 := by
  intro m n p hm hp h
  let b := Nat.log p (2*n) + m + 1
  have hb : Nat.log p (2*n) < b := by unfold b; omega
  have hn : Nat.log p n < b :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega : n ≤ 2*n)) hb
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hm).ne',
    Finsupp.add_apply, Nat.factorization_choose hp hm hn, central n p b hp hb]
  have empty : (Ico 1 b).filter (fun i => p ^ i ≤ m % p ^ i + (n-m) % p ^ i) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro i _ hi
    have hlt := borrow hm (pow_pos hp.pos i) hi
    by_cases him : i ≤ m
    · have e := last (pow_pos hp.pos i) ((pow_dvd_pow p him).trans h)
      have := Nat.mod_lt m (pow_pos hp.pos i)
      omega
    · have e := last (pow_pos hp.pos m) h
      have he := Nat.mod_mod_of_dvd n (pow_dvd_pow p (by omega : m ≤ i))
      have hle := Nat.mod_le (n % p ^ i) (p ^ m)
      rw [he] at hle
      have := Nat.lt_two_pow_self (n := m)
      have hpow : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
      have := Nat.mod_le m (p ^ i)
      omega
  rw [empty, card_empty, add_zero]
  calc
    _ ≤ m := (Nat.factorization_factorial_le_div_pred hp m).trans (Nat.div_le_self _ _)
    _ = #(Icc 1 m) := by simp
    _ ≤ _ := by
      apply card_le_card
      intro i hi
      obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
      have e := last (pow_pos hp.pos i) ((pow_dvd_pow p hi₂).trans h)
      have ht : 2 ≤ p ^ i := hp.two_le.trans (Nat.le_self_pow (by omega) _)
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hi₁, by unfold b; omega⟩, by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R24.H2 := by
  intro hs hl k
  obtain ⟨n, hn, hd, hc⟩ := hl (k+1) (by omega)
  refine ⟨n, hn, hd 2 Nat.prime_two (by omega), ?_⟩
  intro p hp _
  by_cases h : p ≤ max 2 (k+1)
  · exact hs _ _ _ hn hp (hd p hp h)
  have hpm : k+1 < p := by omega
  let b := Nat.log p (2*n) + 1
  have hb : Nat.log p (2*n) < b := by unfold b; omega
  have hn' : Nat.log p n < b :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega : n ≤ 2*n)) hb
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hn).ne',
    Finsupp.add_apply, Nat.factorization_factorial_eq_zero_of_lt hpm, zero_add,
    Nat.factorization_choose hp hn hn', central n p b hp hb]
  let S := (Ico 1 b).filter (fun i =>
    p ^ i ≤ (k+1) % p ^ i + (n-(k+1)) % p ^ i)
  by_cases he : S.Nonempty
  · let a := S.max' he
    obtain ⟨ha, hr⟩ := mem_filter.mp (S.max'_mem he)
    have ha₁ : 1 ≤ a := (mem_Ico.mp ha).1
    have hr' : n % p ^ a < k+1 :=
      (borrow hn (pow_pos hp.pos a) hr).trans_le (Nat.mod_le _ _)
    have hpow : p ^ a ≤ n := by
      by_contra! hh
      rw [Nat.mod_eq_of_lt hh] at hr'
      omega
    calc
      #S ≤ #(Icc 1 a) := by
        apply card_le_card
        intro i hi
        exact mem_Icc.mpr ⟨(mem_Ico.mp (mem_filter.mp hi).1).1, S.le_max' i hi⟩
      _ = a := by simp
      _ ≤ _ := (hc p hp (by omega) a ha₁ hpow hr').trans
        (card_le_card (filter_subset_filter _ (Ico_subset_Ico (by omega) le_rfl)))
  · have hz : #S = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
    exact hz.le.trans (Nat.zero_le _)

end OMA.R_Erdos396_erdos_396_R24_H2_R1
