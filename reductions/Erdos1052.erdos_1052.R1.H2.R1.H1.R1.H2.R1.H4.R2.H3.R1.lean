import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2

-- The repeated Mersenne prime is absent from the simple-prime forest.
-- This saves its entire leaf factor, for every exponent of the core.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts mersenne_bound one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen B_nonneg kernel_balance_one zleaf_form three_dvd_two_pow_add_one)

theorem missing_mersenne {m K K' z : ℕ} {N P : Finset ℕ} {b : ℚ}
    (hz : z = 7 ∨ z = 31) (hzP : z ∉ P)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hK0 : 0 < K) (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m+1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h3 : ∀ p ∈ P, ¬ 3 ∣ p+1)
    (hΛ : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ)+1) / ((q : ℚ)-1)) ≤ b)
    (hb : b ≤ if z = 7 then 4/3 else 11/10) : False := by
  classical
  let β : ℕ → ℚ := fun q => if q = 3 then 4/3 else if q = z then 1 else ((q : ℚ)+1)/((q : ℚ)-1)
  have bq {q : ℕ} (hq : q ∈ P) (h : q ≠ 3) : β q = ((q : ℚ)+1)/((q : ℚ)-1) := by
    have hn : q ≠ z := fun he => hzP (he ▸ hq)
    simp [β,h,hn]
  have hB (p : ℕ) (hp : p ∈ P) : 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
    by_cases h : p = 3
    · subst p; norm_num [β]
    · rw [bq hp h]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  obtain ⟨L,hLP,hleaf,hmain⟩ := master_gen hP hK hK0 E β hB (fun p hp c hc hcd _ hne => by
    by_cases h : c = 3
    · exact False.elim (h3 p hp (h ▸ hcd))
    · exact False.elim (hne (bq hc h)))
  let M := L.filter (fun q => ∃ k, q+1 = 2^k)
  let T := L.filter (fun q => ¬ ∃ k, q+1 = 2^k)
  have pos {q} (hq : q ∈ L) : 0 < β q := by
    have := (hB q (hLP hq)).1
    have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith
  have hmprod := mersenne_bound β M (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨pos (Finset.mem_filter.mp hq).1,(hB q (hLP (Finset.mem_filter.mp hq).1)).2⟩)
    (by rcases hz with rfl | rfl <;> norm_num [β])
  have htprod : (K' : ℚ)/K * ∏ q ∈ T, β q ≤ b := by
    refine le_trans (le_of_eq ?_) (hΛ T ((Finset.filter_subset _ _).trans hLP)
      (fun q hq => ⟨hleaf q (Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2⟩))
    congr 1
    refine Finset.prod_congr rfl fun q hq => bq (hLP (Finset.mem_filter.mp hq).1) ?_
    rintro rfl
    exact (Finset.mem_filter.mp hq).2 ⟨2,by norm_num⟩
  have hb0 : 0 ≤ (K' : ℚ) / K * ∏ q ∈ T, β q := mul_nonneg (by positivity)
    (Finset.prod_nonneg fun q hq => (pos (Finset.mem_filter.mp hq).1).le)
  have hcoeff : 1 + 1 / (2 : ℚ)^m ≤ 1025/1024 := by
    have hp : (2 : ℚ)^10 ≤ 2^m := pow_le_pow_right₀ (by norm_num) hm
    have := one_div_le_one_div_of_le (by norm_num : 0 < (2:ℚ)^10) hp
    norm_num at this ⊢
    linarith
  have hsplit : (∏ q ∈ M, β q) * (∏ q ∈ T, β q) = ∏ q ∈ L, β q :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  rw [← hsplit] at hmain
  have chain : (2:ℚ) ≤ (1025/1024) * ((β 3 * β 7 * β 31 * β 127) * (2048/2047)) * b := by
    calc
      _ ≤ (1+1/(2:ℚ)^m)* ((K':ℚ)/K) * ((∏ q ∈ M, β q)*(∏ q ∈ T, β q)) := hmain
      _ = ((1+1/(2:ℚ)^m) * ∏ q ∈ M, β q) * ((K':ℚ)/K * ∏ q ∈ T, β q) := by ring
      _ ≤ _ := by
        have hM0 : 0 ≤ ∏ q ∈ M, β q := Finset.prod_nonneg fun q hq => (pos (Finset.mem_filter.mp hq).1).le
        exact mul_le_mul (mul_le_mul hcoeff hmprod hM0 (by norm_num)) htprod hb0
          (mul_nonneg (by norm_num) (hM0.trans hmprod))
  rcases hz with rfl | rfl <;> norm_num [β] at hb chain <;> linarith

theorem small_mersenne_odd {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzM : z = 7 ∨ z = 31) {b : ℚ} (hb : b ≤ if z = 7 then 4/3 else 11/10)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hmass : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) →
      (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ b)
    (hres : 3 ∣ 2 ^ padicValNat 2 n + 1) :
    padicValNat 2 n ≤ 9 := by
  have hzlo : 7 ≤ z := by rcases hzM with rfl | rfl <;> decide
  by_contra hcon
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hfac] at hcon hres
  have hm : 10 ≤ n.factorization 2 := by omega
  have hz2 : z ≠ 2 := by omega
  obtain ⟨hzn, hsim⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩
  have hze : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization hn0).mp ((hS z).mpr rfl).2.2
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf hz2 hsim
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  have hzq : (7 : ℚ) ≤ z := by exact_mod_cast hzlo
  have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ (by linarith) hze
  have hratio : ((1 + z ^ n.factorization z : ℕ) : ℚ) / ((z ^ n.factorization z : ℕ) : ℚ) ≤
      1 + 1 / (z : ℚ) ^ 2 := by
    push_cast
    rw [add_div, div_self (by positivity : (z : ℚ)^n.factorization z ≠ 0), add_comm]
    gcongr
  have h3N : 3 ∉ ({z} : Finset ℕ) := fun h' => by
    have := Finset.mem_singleton.mp h'
    omega
  obtain ⟨-, -, -, S4, -, -, -, S8⟩ := facts hP hK E
  refine missing_mersenne (P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))) (b := b) (N := {z}) hzM (fun hmem => (Finset.mem_filter.mp hmem).2 (by simp)) hP hK (pow_pos hz.pos _) E hm (fun p hp => ?_)
    (fun L hLP hL => ?_) hb
  · exact S4 3 Nat.prime_three (by decide) h3N hres p hp
  · have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
    have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq =>
      zleaf_form hz hz2 (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => B_nonneg (hLp q hq).one_lt.le
    exact (mul_le_mul_of_nonneg_right hratio hprod0).trans
      (hmass L (fun q hq => ⟨hLp q hq, hform q hq⟩))

-- The finite leaf estimates are separated from the two remaining families.
def H1 : Prop := ∀ z : ℕ, (z = 7 ∨ z = 31) → ∀ L : Finset ℕ,
    (∀ q ∈ L, q.Prime ∧ ∃ k j : ℕ, 1 ≤ k ∧ 1 ≤ j ∧ q+1 = 2^k*z^j) →
    (1 + 1/(z : ℚ)^2) * ∏ q ∈ L, (((q : ℚ)+1)/((q : ℚ)-1)) ≤ if z = 7 then 4/3 else 11/10

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({7, 31} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    padicValNat 2 n % 2 = 0 → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({11, 17, 19} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.H3 := by
  intro h31 ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 9 (max A B), ?_⟩
  intro n h z hz hs he h7 a6 a10 a14 a65 a20 a28 a8 a16 a4096 ht
  by_cases hm : z = 7 ∨ z = 31
  · by_cases ha : padicValNat 2 n % 2 = 0
    · exact le_trans (hA n h z (by rcases hm with rfl | rfl <;> decide) hs ha)
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · have hdiv := three_dvd_two_pow_add_one (m := padicValNat 2 n) (by omega : padicValNat 2 n % 2 = 1)
      exact le_trans (small_mersenne_odd h (by rcases hm with rfl | rfl <;> decide) hm le_rfl hs (h31 z hm) hdiv) (le_max_left _ _)
  · have hz' : z ∈ ({11, 17, 19} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with h | h | h | h | h
      · exact (hm (Or.inl h)).elim
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact (hm (Or.inr h)).elim
    exact le_trans (hB n h z hz' hs)
      (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1
