import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R2.H2
-- Credit: @davidiach

/-!
For the unique repeated odd prime 11, 17 or 19, bound the binary exponent
using an independent signed-power equation and two statistics of the
immediate successors of binary seed divisors.

The odd-exponent estimate below is reproduced from the merged sibling
proof Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R4.H1, using the
same Graham weights. The order-height calculation also occurs in PR 99314.
The signed-power finiteness hypothesis is a special case of Evertse,
Schlickewei and Schmidt, Annals of Mathematics 155 (2002), 807–836,
Theorem 1.1. The two uniform estimates on the unitary-perfect numbers
are the remaining arithmetic questions.
-/

namespace S1E1052OddZ

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- Adapted from three_top_core in reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R4.lean
-- (there with the weight 8/6 at 7 and the budget 311/300).
theorem odd_core {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 10 ≤ m)
    (h3 : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (b7 M : ℚ) (hb7 : 1 ≤ b7) (h7P : 7 ∈ P → 64 / 51 ≤ b7 ∧ b7 ≤ 4 / 3)
    (hM : 1025 / 1024 * ((4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * M) < 2)
    (hΛ : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ M) : False := by
  classical
  let β : ℕ → ℚ := fun q => if q = 3 then 4 / 3 else if q = 7 then b7 else
    if q = 13 then 56 / 51 else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hβ3 : β 3 = 4 / 3 := by simp [β]
  have hβ7 : β 7 = b7 := by simp [β]
  have hβ13 : β 13 = 56 / 51 := by simp [β]
  have hβB : ∀ q : ℕ, q ≠ 3 → q ≠ 7 → q ≠ 13 → β q = ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
    fun q h3 h7 h13 => by simp [β, h3, h7, h13]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp3 : p = 3
    · subst hp3
      rw [hβ3]
      norm_num
    by_cases hp7 : p = 7
    · subst hp7
      rw [hβ7]
      obtain ⟨h1, h2⟩ := h7P hp
      constructor
      · have e : 1 + 1 / ((7 : ℕ) : ℚ) = 8 / 7 := by norm_num
        rw [e]
        linarith
      · have e : (((7 : ℕ) : ℚ) + 1) / (((7 : ℕ) : ℚ) - 1) = 4 / 3 := by norm_num
        rw [e]
        exact h2
    by_cases hp13 : p = 13
    · subst hp13
      rw [hβ13]
      norm_num
    · rw [hβB p hp3 hp7 hp13]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK hK0 E β hB
    (fun p hp c hc hcd _ hne => by
      have hpp := (hP p hp).1
      have hup := (hB p hp).2
      by_cases hc3 : c = 3
      · subst hc3
        exact absurd hcd (h3 p hp)
      by_cases hc7 : c = 7
      · subst hc7
        have hb := (h7P hc).1
        rw [hβ7]
        by_cases hp13 : p = 13
        · subst hp13
          rw [hβ13]
          have e : (1 + 1 / ((7 : ℕ) : ℚ)) * (56 / 51) = 64 / 51 := by norm_num
          rw [e]
          exact hb
        · have far : 41 ≤ p := by
            by_contra! small
            obtain ⟨j, hj⟩ := hcd
            have near : j < 6 := by omega
            have key := (by decide +kernel :
              ∀ i : Fin 6, (7 * i.val - 1).Prime → 7 * i.val - 1 = 13) ⟨j, near⟩
            have hpr : (7 * (⟨j, near⟩ : Fin 6).val - 1).Prime := by
              simpa only [← hj, Nat.add_sub_cancel] using hpp
            have e13 : 7 * j - 1 = 13 := key hpr
            exact hp13 (by omega)
          refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.step_ge (t := 41) (by norm_num) far hup ?_
          have e : (1 + 1 / ((7 : ℕ) : ℚ)) * ((((41 : ℕ) : ℚ) + 1) / (((41 : ℕ) : ℚ) - 1)) = 6 / 5 := by
            norm_num
          rw [e]
          linarith
      by_cases hc13 : c = 13
      · subst hc13
        rw [hβ13]
        have far : 103 ≤ p := by
          by_contra! small
          obtain ⟨j, hj⟩ := hcd
          have near : j < 8 := by omega
          have bad := (by decide +kernel : ∀ i : Fin 8, ¬ (13 * i.val - 1).Prime) ⟨j, near⟩
          exact bad (by simpa only [← hj, Nat.add_sub_cancel] using hpp)
        refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.step_ge (t := 103) (by norm_num) far hup ?_
        norm_num
      · exact absurd (hβB c hc3 hc7 hc13) hne)
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(hB q (hLP hq)).1]
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k) β
  have hrest := hΛ (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k))
    ((Finset.filter_subset _ _).trans hLP)
    (fun q hq => ⟨hLleaf q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩)
  have hrest' : (K' : ℚ) / K * ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q ≤ M := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hKr0) hrest
    exact Finset.prod_le_prod (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq => (hB q (hLP (Finset.mem_filter.mp hq).1)).2)
  have hmers : ∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => ⟨hβpos q (Finset.mem_filter.mp hq).1,
        (hB q (hLP (Finset.mem_filter.mp hq).1)).2⟩) ?_
    rw [hβ3, hβ7, hβB 31 (by norm_num) (by norm_num) (by norm_num),
      hβB 127 (by norm_num) (by norm_num) (by norm_num)]
    exact ⟨by norm_num, hb7, by norm_num, by norm_num⟩
  have hvals : (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) =
      (4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) := by
    rw [hβ3, hβ7, hβB 31 (by norm_num) (by norm_num) (by norm_num),
      hβB 127 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [hvals] at hmers
  have hb70 : (0 : ℚ) ≤ (4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) := by
    have hb : (0 : ℚ) ≤ b7 := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb) (by norm_num))
      (by norm_num)) (by norm_num)
  have hrest0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1025 / 1024 := by
    have h2 : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 10 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hL1 : (K' : ℚ) / K * ∏ q ∈ L, β q ≤
      (4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * M := by
    rw [← hsplit]
    calc (K' : ℚ) / K * ((∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k), β q) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q)
        ≤ (K' : ℚ) / K * (((4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047)) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmers hrest0) hKr0
      _ = (4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * ((K' : ℚ) / K *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) := by ring
      _ ≤ (4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * M :=
          mul_le_mul_of_nonneg_left hrest' hb70
  have hfin : (2 : ℚ) ≤ 1025 / 1024 *
      ((4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * M) := by
    refine hmain.trans ?_
    rw [mul_assoc]
    exact mul_le_mul hT hL1 (mul_nonneg hKr0
      (Finset.prod_nonneg fun q hq => (hβpos q hq).le)) (by norm_num)
  exact absurd hfin (not_le.mpr hM)

-- Adapted from le_nine_three_top in the same reduction file: from the unitary perfect number to odd_core.
theorem odd_top {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzlo : 7 ≤ z)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (b7 M : ℚ) (hb7 : 1 ≤ b7) (h7z : z ≠ 7 → 64 / 51 ≤ b7 ∧ b7 ≤ 4 / 3)
    (hM : 1025 / 1024 * ((4 / 3) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * M) < 2)
    (hmass : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) →
      (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ M)
    (hodd : padicValNat 2 n % 2 = 1) (hm10 : 10 ≤ padicValNat 2 n) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hfac] at hodd hm10
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hz2 : z ≠ 2 := by omega
  obtain ⟨hzn, hsim⟩ := simple_of_unique_repeated hn0 hS
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩
  have hze : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization hn0).mp ((hS z).mpr rfl).2.2
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({z} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hsim r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {z}) h h2 hs'
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
      p.Prime ∧ p ≠ 2 := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  rw [filter_mem_singleton hzpf hz2, Finset.prod_singleton, Finset.prod_singleton] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  have hzq : (7 : ℚ) ≤ z := by exact_mod_cast hzlo
  have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ (by linarith) hze
  have hpow0 : (0 : ℚ) < (z : ℚ) ^ 2 := by positivity
  have hratio : ((1 + z ^ n.factorization z : ℕ) : ℚ) / ((z ^ n.factorization z : ℕ) : ℚ) ≤
      1 + 1 / (z : ℚ) ^ 2 := by
    push_cast
    rw [div_le_iff₀ (by linarith)]
    have h1 : 1 / (z : ℚ) ^ 2 * (z : ℚ) ^ n.factorization z ≥ 1 := by
      rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hpow0]
      linarith
    nlinarith
  have h3N : 3 ∉ ({z} : Finset ℕ) := fun h' => by
    have := Finset.mem_singleton.mp h'
    omega
  obtain ⟨-, -, -, S4, -, -, -, -⟩ := facts hP hK E
  have h3d : 3 ∣ 2 ^ n.factorization 2 + 1 := three_dvd_two_pow_add_one hodd
  refine odd_core (N := {z}) hP hK (pow_pos hz.pos _) E hm10
    (fun p hp => S4 3 Nat.prime_three (by norm_num) h3N h3d p hp) b7 M hb7 ?_ hM
    (fun L hLP hL => ?_)
  · intro h7
    refine h7z ?_
    rintro rfl
    exact (Finset.mem_filter.mp h7).2 (Finset.mem_singleton_self 7)
  · have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
    have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq =>
      zleaf_form hz hz2 (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => B_nonneg (hLp q hq).one_lt.le
    exact (mul_le_mul_of_nonneg_right hratio hprod0).trans
      (hmass L (fun q hq => ⟨hLp q hq, hform q hq⟩))

-- The z-leaves: a finite set X of listed leaves, the leaves 2^k u - 1, and the leaves with z^2 | q + 1.
theorem zmass_split {z u : ℕ} (hz4 : 4 ≤ z) (hu : 3 ≤ u) (X L : Finset ℕ)
    (hX : ∀ x ∈ X, 2 ≤ x)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j)
    (hone : ∀ q ∈ L, ∀ k, 1 ≤ k → q + 1 = 2 ^ k * z →
      q ∈ X ∨ ∃ k', 1 ≤ k' ∧ q + 1 = 2 ^ k' * u) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1))) * ((u : ℚ) / ((u : ℚ) - 2)) *
        ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)) := by
  classical
  have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hL q hq).1
  have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq => (hL q hq).2
  choose! K J hKJ using hform
  have hB1 : ∀ x : ℕ, 2 ≤ x → (1 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hnn : ∀ S : Finset ℕ, S ⊆ L → (0 : ℚ) ≤ ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    fun S hS => Finset.prod_nonneg fun q hq => B_nonneg (hLp q (hS hq)).one_lt.le
  have sA := Finset.prod_filter_mul_prod_filter_not L (fun q => q ∈ X)
    (fun q : ℕ => (((q : ℚ) + 1) / ((q : ℚ) - 1)))
  have s1 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => ¬ q ∈ X))
    (fun q => J q = 1) (fun q : ℕ => (((q : ℚ) + 1) / ((q : ℚ) - 1)))
  have hRL : L.filter (fun q => ¬ q ∈ X) ⊆ L := Finset.filter_subset _ _
  have hA : ∏ q ∈ L.filter (fun q => q ∈ X), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod_of_subset_of_one_le
      (f := fun q : ℕ => (((q : ℚ) + 1) / ((q : ℚ) - 1)))
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => B_nonneg (hLp q (Finset.mem_filter.mp hq).1).one_lt.le)
      (fun x hx _ => hB1 x (hX x hx))
  have hb2 := zleaf_bound (z := z) hz4 2 (by norm_num)
    ((L.filter (fun q => ¬ q ∈ X)).filter (fun q => ¬ J q = 1))
    (fun q hq => by
      obtain ⟨hqR, hJ⟩ := Finset.mem_filter.mp hq
      obtain ⟨hk, hj, he⟩ := hKJ q (hRL hqR)
      exact ⟨K q, J q, hk, by omega, he⟩)
  have hb1 : ∏ q ∈ (L.filter (fun q => ¬ q ∈ X)).filter (fun q => J q = 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (u : ℚ) / ((u : ℚ) - 2) := by
    refine fiber_bound hu _ (fun q hq => ?_)
    obtain ⟨hqR, hJ⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqL, hqX⟩ := Finset.mem_filter.mp hqR
    obtain ⟨hk, hj, he⟩ := hKJ q hqL
    rw [hJ, pow_one] at he
    rcases hone q hqL (K q) hk he with h | h
    · exact absurd h hqX
    · exact h
  have hPX0 : (0 : ℚ) ≤ ∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (hX x hx))
  have hu0 : (0 : ℚ) ≤ (u : ℚ) / ((u : ℚ) - 2) := by
    have hu' : (3 : ℚ) ≤ u := by exact_mod_cast hu
    exact div_nonneg (by linarith) (by linarith)
  rw [← sA, ← s1]
  calc (∏ q ∈ L.filter (fun q => q ∈ X), (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
        ((∏ q ∈ (L.filter (fun q => ¬ q ∈ X)).filter (fun q => J q = 1),
            (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
          ∏ q ∈ (L.filter (fun q => ¬ q ∈ X)).filter (fun q => ¬ J q = 1),
            (((q : ℚ) + 1) / ((q : ℚ) - 1)))
      ≤ (∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1))) *
        (((u : ℚ) / ((u : ℚ) - 2)) * ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3))) :=
        mul_le_mul hA (mul_le_mul hb1 hb2
          (hnn _ ((Finset.filter_subset _ _).trans hRL)) hu0)
          (mul_nonneg (hnn _ ((Finset.filter_subset _ _).trans hRL))
            (hnn _ ((Finset.filter_subset _ _).trans hRL))) hPX0
    _ = _ := by ring

theorem fiber_shift {q k z K0 u : ℕ} (hu : u = 2 ^ K0 * z) (hge : K0 < k)
    (he : q + 1 = 2 ^ k * z) : ∃ k', 1 ≤ k' ∧ q + 1 = 2 ^ k' * u := by
  refine ⟨k - K0, by omega, ?_⟩
  have hk : k = (k - K0) + K0 := by omega
  rw [hu, he, ← mul_assoc, ← pow_add, ← hk]

-- The leaves 2^k z - 1 with k <= K0 are checked one by one (hdec); the others are leaves 2^k' u - 1.
theorem zmass_table {z K0 u : ℕ} (hz4 : 4 ≤ z) (hu3 : 3 ≤ u) (hu : u = 2 ^ K0 * z)
    (X L : Finset ℕ) (hX : ∀ x ∈ X, 2 ≤ x)
    (hdec : ∀ i : Fin (K0 + 1), 1 ≤ i.val → (2 ^ i.val * z - 1).Prime → 2 ^ i.val * z - 1 ∈ X)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1))) * ((u : ℚ) / ((u : ℚ) - 2)) *
        ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)) := by
  refine zmass_split hz4 hu3 X L hX hL (fun q hq k hk he => ?_)
  rcases Nat.lt_or_ge K0 k with hgt | hle
  · exact Or.inr (fiber_shift hu hgt he)
  · left
    have e : 2 ^ k * z - 1 = q := by omega
    have hpr : (2 ^ k * z - 1).Prime := by
      rw [e]
      exact (hL q hq).1
    have hmem : 2 ^ k * z - 1 ∈ X := hdec ⟨k, by omega⟩ hk hpr
    rw [e] at hmem
    exact hmem

theorem zmass_fin {z K0 u : ℕ} {M : ℚ} (hz4 : 4 ≤ z) (hu3 : 3 ≤ u) (hu : u = 2 ^ K0 * z)
    (X : Finset ℕ) (hX : ∀ x ∈ X, 2 ≤ x)
    (hdec : ∀ i : Fin (K0 + 1), 1 ≤ i.val → (2 ^ i.val * z - 1).Prime → 2 ^ i.val * z - 1 ∈ X)
    (hnum : (1 + 1 / (z : ℚ) ^ 2) * ((∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1))) *
      ((u : ℚ) / ((u : ℚ) - 2)) * ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3))) ≤ M)
    (L : Finset ℕ) (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    (1 + 1 / (z : ℚ) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ M :=
  (mul_le_mul_of_nonneg_left (zmass_table hz4 hu3 hu X L hX hdec hL) (by positivity)).trans hnum

-- For z >= 29 no table is needed.
theorem zmass_big {z : ℕ} (hz : 29 ≤ z) (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    (1 + 1 / (z : ℚ) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 11 / 10 := by
  have h := zmass_split (z := z) (u := z) (by omega) (by omega) ∅ L (by simp) hL
    (fun q hq k hk he => Or.inr ⟨k, hk, he⟩)
  rw [Finset.prod_empty, one_mul] at h
  have hzq : (29 : ℚ) ≤ z := by exact_mod_cast hz
  have hsq : (841 : ℚ) ≤ (z : ℚ) ^ 2 := by nlinarith [hzq]
  have h1 : (z : ℚ) / ((z : ℚ) - 2) ≤ 29 / 27 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h2 : (z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3) ≤ 841 / 838 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h3 : 1 + 1 / (z : ℚ) ^ 2 ≤ 842 / 841 := by
    have : 1 / (z : ℚ) ^ 2 ≤ 1 / 841 := one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => B_nonneg (hL q hq).1.one_lt.le
  have h20 : (0 : ℚ) ≤ (z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3) := div_nonneg (by positivity) (by linarith)
  calc (1 + 1 / (z : ℚ) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1))
      ≤ 842 / 841 * (29 / 27 * (841 / 838)) :=
        mul_le_mul h3 (h.trans (mul_le_mul h1 h2 h20 (by norm_num))) hprod0 (by norm_num)
    _ ≤ 11 / 10 := by norm_num

theorem small_cases {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z) (hlt : z < 29) :
    z = 7 ∨ z = 11 ∨ z = 13 ∨ z = 17 ∨ z = 19 ∨ z = 23 := by
  interval_cases z <;> first | omega | exact absurd hz (by norm_num)

theorem odd_all {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (h7 : 7 ≤ z)
    (hz89 : z < 89) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hodd : padicValNat 2 n % 2 = 1) (hm : 10 ≤ padicValNat 2 n) : False := by
  rcases Nat.lt_or_ge z 29 with hlt | hge
  · obtain rfl | rfl | rfl | rfl | rfl | rfl := small_cases hz h7 hlt
    · exact odd_top h hz (by norm_num) hS 1 (138 / 100) (by norm_num)
        (fun hne => absurd rfl hne) (by norm_num)
        (zmass_fin (z := 7) (K0 := 3) (u := 56) (by norm_num) (by norm_num) (by norm_num) {13}
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_singleton])) hodd hm
    · exact odd_top h hz (by norm_num) hS (64 / 51) (11 / 10) (by norm_num)
        (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num)
        (zmass_fin (z := 11) (K0 := 5) (u := 352) (by norm_num) (by norm_num) (by norm_num) {43}
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_singleton])) hodd hm
    · exact odd_top h hz (by norm_num) hS (64 / 51) (11 / 10) (by norm_num)
        (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num)
        (zmass_fin (z := 13) (K0 := 2) (u := 52) (by norm_num) (by norm_num) (by norm_num) ∅
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_empty])) hodd hm
    · exact odd_top h hz (by norm_num) hS (64 / 51) (11 / 10) (by norm_num)
        (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num)
        (zmass_fin (z := 17) (K0 := 1) (u := 34) (by norm_num) (by norm_num) (by norm_num) ∅
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_empty])) hodd hm
    · exact odd_top h hz (by norm_num) hS (64 / 51) (11 / 10) (by norm_num)
        (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num)
        (zmass_fin (z := 19) (K0 := 2) (u := 76) (by norm_num) (by norm_num) (by norm_num) {37}
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_singleton])) hodd hm
    · exact odd_top h hz (by norm_num) hS (64 / 51) (11 / 10) (by norm_num)
        (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num)
        (zmass_fin (z := 23) (K0 := 1) (u := 46) (by norm_num) (by norm_num) (by norm_num) ∅
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_empty])) hodd hm
  · exact odd_top h hz h7 hS (64 / 51) (11 / 10) (by norm_num)
      (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num) (zmass_big hge) hodd hm

end S1E1052OddZ

namespace SeedSeparation

/-- Exact two-adic height of an even period with the indicated negative power. -/
theorem order_height {p k : ℕ} [Fact p.Prime] (hp : 2<p) (x : ZMod p) (h : x^k = -1) :
    (orderOf x).factorization 2 = k.factorization 2 + 1 := by
  have n1 : (-1 : ZMod p) ≠ 1 := by
    intro eq
    have zero : (2:ZMod p)=0 := by linear_combination -eq
    have d : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast zero)
    exact hp.not_ge (Nat.le_of_dvd (by decide) d)
  have k0 : k ≠ 0 := by rintro rfl; simp only [pow_zero] at h; exact n1 h.symm
  have per : x^(2*k)=1 := by rw [mul_comm,pow_mul,h]; norm_num
  have dv := orderOf_dvd_of_pow_eq_one per
  obtain ⟨v,hv⟩ := dv
  have mult : Odd v := by
    by_contra ne
    obtain ⟨w,hw⟩ := Nat.not_odd_iff_even.mp ne
    have split : k=orderOf x*w := by rw [hw,Nat.mul_add] at hv; omega
    exact n1 (h.symm.trans (orderOf_dvd_iff_pow_eq_one.mp ⟨w,split⟩))
  have nz : orderOf x ≠ 0 := by intro o; rw [o,zero_mul] at hv; omega
  have v0 : v ≠ 0 := mult.pos.ne'
  have val:=congrArg (fun z : ℕ => z.factorization 2) hv
  change (2*k).factorization 2 = (orderOf x*v).factorization 2 at val
  rw [Nat.factorization_mul (by decide) k0, Nat.factorization_mul nz v0,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd mult.not_two_dvd_nat,
    add_zero] at val
  have two : (2:ℕ).factorization 2=1 := by decide +kernel
  omega

theorem cast_neg {p b k : ℕ} (d : p∣b^k+1) : (b:ZMod p)^k = -1 := by
  have z:=(ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at z
  exact eq_neg_of_add_eq_zero_left z

end SeedSeparation

namespace DyadicCore

/-- If the two-adic part of the order of z forces q = 2 z^j - 1,
then its size divides a fixed multiple of j. -/
theorem stride {z q t j : ℕ} (hz : z=11 ∨ z=17 ∨ z=19)
    (big : 2<q) (qt : 2^(t+1) ∣ q-1) (pure : q+1=2*z^j) :
    2^(t+1) ∣ j*32 := by
  have zbig : 1<z := by omega
  have zo : Odd z := by rcases hz with rfl|rfl|rfl <;> decide
  have jp : j≠0 := by rintro rfl; simp at pure; omega
  have wpos : 0<z^j := pow_pos (by omega) _
  have succ : q-1=2*(z^j-1) := by omega
  obtain ⟨u,hu⟩ := (zo.pow (n:=j)).add_one.two_dvd
  have zsq : z^(j*2)-1=(q-1)*u := by
    calc
      _ = (z^j+1)*(z^j-1) := by simpa [pow_mul] using Nat.pow_two_sub_pow_two (z^j) 1
      _ = (q-1)*u := by rw [hu,succ]; ring
  have bigger : 1<z^(j*2) := one_lt_pow₀ zbig (by positivity)
  have div : 2^(t+1) ∣ z^(j*2)-1 := zsq ▸ qt.trans (dvd_mul_right ..)
  have val := (padicValNat_dvd_iff_le (p:=2) (show z^(j*2)-1≠0 by omega)).mp div
  have lte := padicValNat.pow_two_sub_one zbig zo.not_two_dvd_nat
    (mul_ne_zero jp (by decide : (2:ℕ)≠0)) (even_two.mul_left j)
  have constants : padicValNat 2 (z+1)+padicValNat 2 (z-1)≤5 := by
    rcases hz with rfl|rfl|rfl <;> decide +kernel
  rw [padicValNat.mul jp (by decide),show padicValNat 2 2=1 by decide +kernel] at lte
  apply (padicValNat_dvd_iff_le (mul_ne_zero jp (by decide : (32:ℕ)≠0))).mpr
  rw [padicValNat.mul jp (by decide), show padicValNat 2 32=5 by decide +kernel]
  omega

/-- A pure successor of a divisor of z^(2^t u)+1 divides 2^(32u)-1. -/
theorem transport {z u q t j : ℕ} (hz : z=11 ∨ z=17 ∨ z=19) (pr : q.Prime)
    (odd : q≠2) (root : q∣z^(2^t*u)+1) (pure : q+1=2*z^j) :
    q∣2^(32*u)-1 := by
  letI : Fact q.Prime := ⟨pr⟩
  let x : ZMod q := (z:ZMod q)^u
  have cast := (ZMod.natCast_eq_zero_iff ..).mpr root
  push_cast at cast
  rw [mul_comm (2^t) u,pow_mul] at cast
  have neg : x^(2^t) = -1 := by dsimp [x]; linear_combination cast
  have ne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have zero : (2:ZMod q)=0 := by linear_combination -h
    have d := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast zero)
    have := Nat.le_of_dvd (by decide : 0<2) d
    have := pr.two_le
    omega
  have xp : x≠0 := by
    rintro h; rw [h,zero_pow (by positivity)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  have top : x^(2^(t+1))=1 := by rw [pow_succ 2 t,pow_mul,neg]; ring
  have ord := orderOf_eq_prime_pow (neg ▸ ne) top
  have qt : 2^(t+1) ∣ q-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one xp
  have big := pr.two_le
  obtain ⟨k,hk⟩ := stride hz (by omega) qt pure
  have xcancel : x^(j*32)=1 := by rw [hk,pow_mul,top,one_pow]
  have zcancel : ((z:ZMod q)^j)^(32*u)=1 := by
    rw [←pow_mul]; dsimp [x] at xcancel; rw [←pow_mul] at xcancel
    convert xcancel using 2 <;> ring
  have pair : 2*(z:ZMod q)^j=1 := by
    have h := congrArg (fun v : ℕ => (v:ZMod q)) pure
    push_cast at h
    simpa using h.symm
  have out := congrArg (fun x : ZMod q => x^(32*u)) pair
  simp only [mul_pow,zcancel,mul_one,one_pow] at out
  exact (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : 1≤(2:ℕ)))).mp
    ((ZMod.natCast_eq_natCast_iff ..).mp (by push_cast; exact out.symm))

/-- The dyadic seed supplies a prime with an ordinary successor at every root. -/
theorem no_pure {z q t : ℕ} (hz : z=11 ∨ z=17 ∨ z=19) (pr : q.Prime)
    (odd : q≠2) (root : q∣z^(2^t)+1) (res : q%3=1) : ¬∃j, q+1=2*z^j := by
  rintro ⟨j,hj⟩
  have d := transport (u:=1) hz pr odd (by simpa using root) hj
  change q∣2^32-1 at d
  have fac : (2:ℕ)^32-1=3*5*17*257*65537 := by decide
  rw [fac] at d
  simp only [Nat.Prime.dvd_mul pr] at d
  have eq {r : ℕ} (rp : r.Prime) (hh : q∣r) : q=r := (Nat.prime_dvd_prime_iff_eq pr rp).mp hh
  rcases d with (((h|h)|h)|h)|h
  · have := eq (by decide : Nat.Prime 3) h; omega
  · have := eq (by decide : Nat.Prime 5) h; omega
  · have := eq (by decide : Nat.Prime 17) h; omega
  · have := eq (by norm_num1 : Nat.Prime 257) h; omega
  · have := eq (by norm_num1 : Nat.Prime 65537) h; omega
end DyadicCore

namespace DyadicCore

/-- An endpoint of the form 2 z^j-1 cannot divide any 2^a+1 with 32 dividing a. -/
theorem no_binary_pure {z q a : ℕ} (hz : z=11 ∨ z=17 ∨ z=19) (pr : q.Prime)
    (odd : q≠2) (div : q∣2^a+1) (height : 32∣a) :
    ¬∃ j : ℕ, q+1=2*z^j := by
  rintro ⟨j,pure⟩
  let : Fact q.Prime := ⟨pr⟩
  have big : 2<q := lt_of_le_of_ne pr.two_le (Ne.symm odd)
  have jp : j≠0 := by rintro rfl; simp at pure; omega
  have pair : 2*(z:ZMod q)^j=1 := by
    have h := congrArg (fun v : ℕ => (v:ZMod q)) pure
    push_cast at h
    simpa using h.symm
  have nz : (z:ZMod q)≠0 := by
    rintro bad; rw [bad,zero_pow jp,mul_zero] at pair; exact zero_ne_one pair
  obtain ⟨v,w,wo,shape⟩ := Nat.exists_eq_two_pow_mul_odd (show q-1≠0 by omega)
  have vpos : v≠0 := by
    rintro rfl; simp at shape; have h := Nat.odd_iff.mp (pr.odd_of_ne_two odd)
    have := Nat.odd_iff.mp wo; omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero vpos
  obtain ⟨k,hk⟩ := stride hz big (show 2^(t+1)∣q-1 from ⟨w,shape⟩) pure
  have zpow : ((z:ZMod q)^j)^(32*w)=1 := by
    have eq : j*(32*w)=(q-1)*k := by rw [shape,←mul_assoc,hk]; change (2^(t+1)*k)*w=(2^(t+1)*w)*k; ac_rfl
    rw [←pow_mul,eq,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow]
  have small := congrArg (fun x : ZMod q => x^(32*w)) pair
  simp only [mul_pow,zpow,mul_one,one_pow] at small
  have hcast := (ZMod.natCast_eq_zero_iff ..).mpr div
  push_cast at hcast
  have neg : (2:ZMod q)^a=-1 := by linear_combination hcast
  obtain ⟨m,hm⟩ := height
  have both : (-1:ZMod q)=1 := calc
    _ = (-1:ZMod q)^w := (wo.neg_one_pow).symm
    _ = ((2:ZMod q)^a)^w := by rw [neg]
    _ = ((2:ZMod q)^(32*w))^m := by rw [←pow_mul,←pow_mul,hm]; ring_nf
    _ = 1 := by rw [small,one_pow]
  have zero : (2:ZMod q)=0 := by linear_combination -both
  have d := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast zero)
  exact (Nat.not_dvd_of_pos_of_lt (by decide) big) d

end DyadicCore

namespace DyadicCore

theorem half_nonresidue {z q j : ℕ} (bases : z=11 ∨ z=19) (pr : q.Prime)
    (big : 2<q) (pure : q+1=2*z^j) : (z:ZMod q)^(z^j-1)=-1 := by
  let : Fact q.Prime := ⟨pr⟩
  let : Fact z.Prime := ⟨by rcases bases with rfl|rfl <;> decide⟩
  have jp : j≠0 := by rintro rfl; simp at pure; omega
  have zo : Odd z := by rcases bases with rfl|rfl <;> decide
  have qfour : q%4=1 := by have := Nat.odd_iff.mp (zo.pow (n:=j)); omega
  have zfour : z%4=3 := by omega
  have dz : z∣q+1 := pure ▸ (dvd_pow_self z jp).trans (dvd_mul_left ..)
  have neg : (q:ZMod z)=-1 := by
    have d := (ZMod.natCast_eq_zero_iff ..).mpr dz
    push_cast at d; linear_combination d
  have sym : legendreSym z q = legendreSym z (-1) := by
    simp only [legendreSym,Int.cast_natCast,Int.cast_neg,Int.cast_one,neg]
  have h := legendreSym.eq_pow q (z:ℤ)
  rw [←legendreSym.quadratic_reciprocity_one_mod_four (q:=z) qfour (by omega),
    sym,legendreSym.at_neg_one (by omega),ZMod.χ₄_nat_three_mod_four zfour] at h
  push_cast at h
  have split : q/2=z^j-1 := by omega
  simpa [split] using h.symm

theorem pure_binary_phase {z q j a : ℕ} (bases : z=11 ∨ z=19) (pr : q.Prime)
    (big : 2<q) (pure : q+1=2*z^j) (binary : q∣2^a+1) :
    (Even j → padicValNat 2 a=2) ∧ (Odd j → padicValNat 2 a=1) := by
  let : Fact q.Prime := ⟨pr⟩
  have jp : j≠0 := by rintro rfl; simp at pure; omega
  have ap : a≠0 := by rintro rfl; simp at binary; exact (Nat.not_dvd_of_pos_of_lt (by decide) big) binary
  have zo : Odd z := by rcases bases with rfl|rfl <;> decide
  have pair : 2*(z:ZMod q)^j=1 := by
    have h := congrArg (fun v : ℕ => (v:ZMod q)) pure
    push_cast at h; simpa using h.symm
  have h := congrArg (fun v:ZMod q => v^a) pair
  have negTwo : (2:ZMod q)^a=-1 := SeedSeparation.cast_neg binary
  simp only [mul_pow,one_pow,negTwo,neg_one_mul] at h
  have neg : (z:ZMod q)^(j*a)=-1 := by rw [pow_mul]; linear_combination -h
  have x := SeedSeparation.order_height big _ neg
  have y := SeedSeparation.order_height big _ (half_nonresidue bases pr big pure)
  rw [Nat.factorization_mul jp ap,Finsupp.add_apply] at x
  simp only [Nat.factorization_def _ Nat.prime_two] at x y
  constructor
  · intro ev
    have lte := padicValNat.pow_two_sub_one (show 1<z by omega) zo.not_two_dvd_nat jp ev
    have c : padicValNat 2 (z+1)+padicValNat 2 (z-1)=3 := by
      rcases bases with rfl|rfl <;> decide +kernel
    omega
  · intro odd
    have residue : z^j % 4 = 3 := by
      have nz : (z:ZMod 4)=-1 := by rcases bases with rfl|rfl <;> decide
      have m : (z^j:ℕ) ≡ 3 [MOD 4] := by
        apply (ZMod.natCast_eq_natCast_iff ..).mp; push_cast; rw [nz,odd.neg_one_pow]; decide
      exact m
    have small : padicValNat 2 (z^j-1)=1 := by
      have nz : z^j-1≠0 := by omega
      have lo := (padicValNat_dvd_iff_le (p:=2) (n:=1) nz).mp (by norm_num; omega)
      have hi : ¬2≤padicValNat 2 (z^j-1) := by
        intro large
        have div := (padicValNat_dvd_iff_le nz).mpr large
        change 4∣z^j-1 at div
        omega
      omega
    rw [padicValNat.eq_zero_of_not_dvd odd.not_two_dvd_nat] at x
    omega

end DyadicCore

namespace DyadicCore

theorem terminal_classes {z q a j:ℕ} (bases:z=11 ∨ z=17 ∨ z=19)
    (pr:q.Prime) (big:3<q) (apo:a≠0) (block:z≠17 → a%8≠4)
    (pure:q+1=2*z^j) (seed:q∣2^a+1) :
    ¬32∣a ∧ ((z=17 ∧ Even j) ∨ (z=19 ∧ Odd j ∧ a%4=2)) := by
  have small : ¬32∣a := fun h => no_binary_pure bases pr (by omega) seed h ⟨j,pure⟩
  have parity (z2:z=11 ∨ z=17) : Even j := by
    by_contra no
    have odd := Nat.not_even_iff_odd.mp no
    have m : (z:ZMod 3)=-1 := by rcases z2 with rfl|rfl <;> decide
    have qzero : (q:ZMod 3)=0 := by
      have h:=congrArg (fun v:ℕ => (v:ZMod 3)) pure
      push_cast at h; rw [m,odd.neg_one_pow,show (2:ZMod 3)*(-1)=1 by decide] at h
      linear_combination h
    have d := (ZMod.natCast_eq_zero_iff ..).mp qzero
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d
    omega
  have exclude (z3:z=11 ∨ z=19) (ev:Even j) : False := by
    have h:=(pure_binary_phase z3 pr (by omega) pure seed).1 ev
    have d4 := (padicValNat_dvd_iff_le (p:=2) (n:=2) apo).mpr (by omega)
    have no8 : ¬8∣a := fun d => by
      have := (padicValNat_dvd_iff_le (p:=2) (n:=3) apo).mp d; omega
    exact block (by omega) (by change 4∣a at d4; omega)
  refine ⟨small,?_⟩
  rcases bases with rfl|rfl|rfl
  · exact (exclude (Or.inl rfl) (parity (Or.inl rfl))).elim
  · exact Or.inl ⟨rfl,parity (Or.inr rfl)⟩
  · have od:=Nat.not_even_iff_odd.mp (exclude (Or.inr rfl))
    have v:=(pure_binary_phase (Or.inr rfl) pr (by omega) pure seed).2 od
    have d2 := (padicValNat_dvd_iff_le (p:=2) (n:=1) apo).mpr (by omega)
    have no4 : ¬4∣a := fun d => by
      have := (padicValNat_dvd_iff_le (p:=2) (n:=2) apo).mp d; omega
    exact Or.inr ⟨rfl,od,by change 2∣a at d2; omega⟩

end DyadicCore

namespace BinarySparse
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem delete_core {N z:ℕ} (nz:N≠0) (zp:z.Prime)
    (sq : ∀q:ℕ,q.Prime → q≠z → ¬q*q∣N) :
    N=z^(N.factorization z)*(∏q∈N.primeFactors.erase z,q) := by
  classical
  have h := prod_primeFactors_pow_self nz
  have rewriteProd : ∏q∈N.primeFactors.erase z,q^(N.factorization q) = ∏q∈N.primeFactors.erase z,q := by
    apply prod_congr rfl
    intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    obtain ⟨qp,dv,_⟩ := Nat.mem_primeFactors.mp mem
    have lo:=qp.factorization_pos_of_dvd nz dv
    have hi : ¬2≤N.factorization q := fun he => sq q qp ne (by simpa [pow_two] using (qp.pow_dvd_iff_le_factorization nz).mpr he)
    rw [show N.factorization q=1 by omega,pow_one]
  by_cases hz:z∈N.primeFactors
  · rw [←mul_prod_erase _ _ hz,rewriteProd] at h; exact h.symm
  · have nv := Nat.factorization_eq_zero_of_not_dvd (fun d => hz (Nat.mem_primeFactors.mpr ⟨zp,d,nz⟩))
    rw [erase_eq_of_notMem hz] at rewriteProd ⊢
    rw [nv,pow_zero,one_mul,←rewriteProd]; exact h.symm

theorem root_data {n z:ℕ} (perf : Erdos1052.IsUnitaryPerfect n) (zp : z.Prime) (zt : z≠2)
    (core : ∀p:ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (apos : 0<padicValNat 2 n) (even : Even (padicValNat 2 n)) :
    let a:=padicValNat 2 n
    let R:=(2^a+1).primeFactors.erase z
    let children:=fun q:ℕ => ((q+1)/2).primeFactors.erase z
    2^a+1=z^((2^a+1).factorization z)*(∏q∈R,q) ∧
    (∀q∈R,q.Prime ∧ 2<q ∧ q≠z ∧ q∣2^a+1 ∧
      q+1=(2*(∏r∈children q,r))*z^(((q+1)/2).factorization z)) ∧
    (∀q∈R,∀r∈children q,r.Prime ∧ r≠2 ∧ r≠z ∧ r∣q+1) ∧
    (∀q∈R,∀p∈R,∀r∈children q,r∈children p → q=p) := by
  classical
  intro a R children
  obtain ⟨zn,single⟩:=simple_of_unique_repeated perf.2.ne' core
  obtain ⟨hp,eq⟩:=kernel_balance_one perf (Nat.mem_primeFactors.mpr ⟨zp,zn,perf.2.ne'⟩) zt single
  rw [Nat.factorization_def n Nat.prime_two] at eq
  obtain ⟨_,seed,uniq,_,ss,rs,_,_⟩:=facts hp (prime_dvd_prime_pow (e:=n.factorization z) zp) eq
  have nz2 : ¬2∣2^a+1 := by
    have d : 2∣2^a := dvd_pow_self 2 apos.ne'
    omega
  have oddroot {q:ℕ} (div:q∣2^a+1) : q≠2 := by rintro rfl; exact nz2 div
  have neZ {q:ℕ} (d:q≠z) : q∉({z}:Finset ℕ) := by simpa using d
  have sub {q:ℕ} (h:q∈R) := (mem_erase.mp h)
  have member {q:ℕ} (hq:q∈R) :=
    seed q (Nat.prime_of_mem_primeFactors (sub hq).2)
      (oddroot (Nat.dvd_of_mem_primeFactors (sub hq).2))
      (neZ (sub hq).1) (Nat.dvd_of_mem_primeFactors (sub hq).2)
  have mod4 {q:ℕ} (hq:q∈R) : q%4=1 :=
    mod_four_of_dvd_one_add_pow_even (Nat.prime_of_mem_primeFactors (sub hq).2)
      (oddroot (Nat.dvd_of_mem_primeFactors (sub hq).2)) even
      (by simpa [add_comm] using Nat.dvd_of_mem_primeFactors (sub hq).2)
  have child {q r:ℕ} (hq:q∈R) (hr:r∈children q) :
      r.Prime ∧ r≠2 ∧ r≠z ∧ r∣q+1 := by
    obtain ⟨ne,h⟩:=mem_erase.mp hr
    obtain ⟨pr,dv,_⟩:=Nat.mem_primeFactors.mp h
    have v:=mod4 hq
    have shift : q+1=2*((q+1)/2) := by omega
    exact ⟨pr,by rintro rfl; omega,ne,shift ▸ dv.mul_left 2⟩
  refine ⟨delete_core (by positivity) zp (fun q qp ne d => ss q qp
      (oddroot ((dvd_mul_right q q).trans d)) (neZ ne) d),?_,fun q hq r hr => child hq hr,?_⟩
  · intro q hq
    have qpr:=Nat.prime_of_mem_primeFactors (sub hq).2
    have bound:=qpr.two_le
    have v:=mod4 hq
    refine ⟨qpr,by omega,(sub hq).1,Nat.dvd_of_mem_primeFactors (sub hq).2,?_⟩
    let h := (q+1)/2
    have shift : q+1=2*h := by dsimp [h];omega
    have hn : h≠0 := by dsimp [h];omega
    have dec := delete_core hn zp (fun r rp rz sq => rs r rp
      (by rintro rfl; dsimp [h] at sq; omega) (neZ rz) q (member hq) (shift ▸ sq.mul_left 2))
    change q+1=2*(∏r∈h.primeFactors.erase z,r)*z^(h.factorization z)
    calc q+1=2*h := shift
         _ = _ := by conv_lhs => rw [dec]
                     ring
  · intro q hq p hp r hr hr'
    obtain ⟨rp,rt,rz,div⟩:=child hq hr
    exact uniq r rp rt (neZ rz) q (member hq) p (member hp) div (child hp hr').2.2.2

end BinarySparse

namespace BinarySparse
open Finset

/-- Distinct nonterminal seed primes can be assigned distinct successors. -/
theorem pack {R E : Finset ℕ} {M T:ℕ} (D : ℕ→Finset ℕ)
    (small : ∀q∈R,∀r∈D q,r≤M)
    (apart : ∀q∈R,∀p∈R,∀r∈D q,r∈D p → q=p)
    (pure : ∀q∈R,D q=∅ → q∈E) (count:E.card≤T) :
    R.card ≤ M+1+T ∧ ∀q∈R, 2*(∏r∈D q,r) ≤ 2*(M+1)^(M+1) := by
  classical
  let U:=R.filter (fun q=>(D q).Nonempty)
  have us : U⊆R := filter_subset ..
  have wit (q:ℕ) (h:q∈U) : ∃r,r∈D q := (mem_filter.mp h).2
  choose! child chosen using wit
  have cap : U.card≤(range (M+1)).card := by
    apply card_le_card_of_injOn child
    · intro q hq; apply mem_range.mpr; exact Nat.lt_succ_of_le (small q (us hq) _ (chosen q hq))
    · intro q hq p hp eq; exact apart q (us hq) p (us hp) _ (chosen q hq) (eq ▸ chosen p hp)
  have rem : R\U⊆E := by
    intro q hq
    obtain ⟨hr,no⟩:=mem_sdiff.mp hq
    apply pure q hr
    apply not_nonempty_iff_eq_empty.mp
    exact fun h=>no (mem_filter.mpr ⟨hr,h⟩)
  have eq := card_sdiff_add_card_eq_card us
  rw [card_range] at cap
  refine ⟨by have:=card_le_card rem; omega,?_⟩
  intro q hq
  have subset : D q ⊆ range (M+1) := fun r hr=>mem_range.mpr (Nat.lt_succ_of_le (small q hq r hr))
  have len := card_le_card subset
  rw [card_range] at len
  have b : (∏r∈D q,r) ≤ ∏_r∈D q,(M+1) :=
    prod_le_prod' (fun r hr=>(small q hq r hr).trans (Nat.le_succ _))
  rw [prod_const] at b
  exact Nat.mul_le_mul_left 2 (b.trans (Nat.pow_le_pow_right (by omega) len))

end BinarySparse

namespace BinarySparse

open Finset

/-- Expand the shifted prime factors. The number and size of the integer
coefficients are independent of the z-adic exponents of the shifts. -/
theorem expansion {a z v K C : ℕ} (R : Finset ℕ) (m j : ℕ→ℕ)
    (seed : 2^a+1=z^v*(∏q∈R,q)) (rows : ∀q∈R, q+1=m q*z^(j q))
    (length : R.card≤K) (width : ∀q∈R,m q≤C) (cp : 1≤C) :
    ∃ (c : Finset ℕ → ℤ) (d : Finset ℕ → ℕ),
      R.powerset.card ≤ 2^K ∧ (∀ T∈R.powerset,(c T).natAbs≤C^K) ∧
      (2:ℤ)^a+1=∑ T∈R.powerset,c T*(z:ℤ)^(d T) := by
  classical
  let coeff (T:Finset ℕ) : ℤ := (-1)^T.card*∏q∈R\T,(m q:ℤ)
  let exponent (T:Finset ℕ) := v+∑q∈R\T,j q
  refine ⟨coeff,exponent,?_,?_,?_⟩
  · rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) length
  · intro T _
    have b : (∏q∈R\T,m q) ≤ ∏_q∈R\T,C := by
      apply prod_le_prod'; intro q hq; exact width q (mem_sdiff.mp hq).1
    rw [prod_const] at b
    have cnt : (R\T).card≤K := (card_le_card sdiff_subset).trans length
    have cabs : (coeff T).natAbs=∏q∈R\T,m q := by
      simp [coeff,←Nat.cast_prod,Int.natAbs_mul,Int.natAbs_pow]
    rw [cabs]; exact b.trans (Nat.pow_le_pow_right cp cnt)
  · have rewriteRow {q : ℕ} (h : q∈R) : (q:ℤ)=(m q:ℤ)*(z:ℤ)^(j q)-1 := by
      exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (rows q h).symm) |>.symm
    have eq := congrArg (fun k : ℕ => (k:ℤ)) seed
    push_cast at eq
    calc
      _ = (z:ℤ)^v * ∏q∈R,(q:ℤ) := eq
      _ = (z:ℤ)^v * ∏q∈R,((m q:ℤ)*(z:ℤ)^(j q)-1) := by
        congr 1; exact prod_congr rfl fun q hq => rewriteRow hq
      _ = _ := by
        rw [Finset.prod_sub (fun q:ℕ => (m q:ℤ)*(z:ℤ)^(j q)) (fun _=>1),
          Finset.mul_sum]
        apply sum_congr rfl
        intro T _
        simp only [prod_const_one,mul_one,prod_mul_distrib,coeff,exponent,pow_add,
          ←Finset.prod_pow_eq_pow_sum]
        ring
end BinarySparse

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R2_H2_R1

open Finset
open scoped Classical

/-- Signed sparse powers in an odd prime base. This is a consequence of
Evertse, Schlickewei and Schmidt, Annals of Mathematics 155 (2002), 807–836,
Theorem 1.1. Add the term -1, keep a minimal subsum equal to 2^a, and
divide by 2^a. For fixed nonzero coefficients the resulting nondegenerate
unit equation has only finitely many solutions in the group generated by
2 and z in each coordinate. The 2-adic valuation of any coordinate then
determines a, since z is odd. B bounds both the arity and the coefficients. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ A : ℕ, ∀ z∈({11,17,19}:Finset ℕ), ∀ a : ℕ, ∀ (ι:Type) (S:Finset ι)
    (c:ι→ℤ) (d:ι→ℕ), S.card≤B → (∀i∈S,(c i).natAbs≤B) →
    (2:ℤ)^a+1=∑i∈S,c i*(z:ℤ)^(d i) → a≤A

/-- Bound the ordinary prime divisors of q+1 as q ranges over ordinary
prime divisors of the binary seed. The odd-core dyadic divisors each have
a successor outside the two distinguished primes. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({11, 17, 19} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + z ^ n.factorization z → q % 3 = 1) →
    (z = 11 → Even (n.factorization z) ∧ n.factorization z % 16 ≠ 8 ∧
      n.factorization z % 32 ≠ 16 ∧ n.factorization z % 64 ≠ 32 ∧ n.factorization z % 65536 ≠ 32768) →
    (z = 17 → 256 ∣ n.factorization z ∧ n.factorization z % 16384 ≠ 8192) →
    (z = 19 → 4096 ∣ n.factorization z ∧ n.factorization z % 32768 ≠ 16384) →
    let a:=padicValNat 2 n
    10≤a → Even a →
    (∀ t u:ℕ, Odd u → n.factorization z=2^t*u → ∀ p:ℕ, p.Prime → p≠2 →
      p∣z^(2^t)+1 → ¬∃j:ℕ,p+1=2*z^j) →
    ∀q:ℕ, q.Prime → q≠z → q∣2^a+1 →
    ∀r:ℕ, r.Prime → r≠2 → r≠z → r∣q+1 → r≤M

/-- Only the number of terminal binary factors in the indicated two
residue classes is needed. Their sizes and z-adic exponents may grow. -/
def H3 : Prop :=
  ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({11, 17, 19} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + z ^ n.factorization z → q % 3 = 1) →
    (z = 11 → Even (n.factorization z) ∧ n.factorization z % 16 ≠ 8 ∧
      n.factorization z % 32 ≠ 16 ∧ n.factorization z % 64 ≠ 32 ∧ n.factorization z % 65536 ≠ 32768) →
    (z = 17 → 256 ∣ n.factorization z ∧ n.factorization z % 16384 ≠ 8192) →
    (z = 19 → 4096 ∣ n.factorization z ∧ n.factorization z % 32768 ≠ 16384) →
    let a:=padicValNat 2 n
    10≤a → Even a →
    (((2^a+1).primeFactors.erase z).filter (fun q => ¬32∣a ∧ ∃j:ℕ, q+1=2*z^j ∧
        ((z=17 ∧ Even j) ∨ (z=19 ∧ Odd j ∧ a%4=2)))).card≤T

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R2.H2 := by
  classical
  rintro sparse ⟨M,widthBound⟩ ⟨T,countBound⟩
  let K := M+1+T
  let C := 2*(M+1)^(M+1)
  let B := max (2^K) (C^K)
  obtain ⟨A,limit⟩:=sparse B
  refine ⟨max 9 A,?_⟩
  intro n perf z zm core hco h7 h6 h10 h14 h35 h20 h28 h8 h16 h4096 hr good h11 h17 h19
  let a:=padicValNat 2 n
  change a ≤ max 9 A
  have bases : z=11 ∨ z=17 ∨ z=19 := by simpa only [mem_insert,mem_singleton] using zm
  have zp:z.Prime := by rcases bases with rfl|rfl|rfl <;> decide
  by_cases small:a≤9
  · exact small.trans (le_max_left ..)
  have ten:10≤a:=by omega
  have even:Even a:=by
    by_contra h
    have od:=Nat.not_even_iff_odd.mp h
    exact S1E1052OddZ.odd_all perf zp (by omega) (by omega) core (Nat.odd_iff.mp od) ten
  have anchor (t u:ℕ) (od:Odd u) (ex:n.factorization z=2^t*u)
      (p:ℕ) (pp:p.Prime) (p2:p≠2) (dv:p∣z^(2^t)+1) : ¬∃j:ℕ,p+1=2*z^j := by
    apply DyadicCore.no_pure bases pp p2 dv
    apply good p pp p2
    rw [ex,pow_mul,add_comm]
    exact dv.trans (by simpa using od.nat_add_dvd_pow_add_pow (z^(2^t)) 1)
  have wb:=widthBound n perf z zm core hco h7 h6 h10 h14 h35 h20 h28 h8 h16 h4096 hr good h11 h17 h19 ten even anchor
  have cb:=countBound n perf z zm core hco h7 h6 h10 h14 h35 h20 h28 h8 h16 h4096 hr good h11 h17 h19 ten even
  let R:=(2^a+1).primeFactors.erase z
  let D:=fun q:ℕ => ((q+1)/2).primeFactors.erase z
  let E:=R.filter (fun q => ¬32∣a ∧ ∃j:ℕ, q+1=2*z^j ∧
        ((z=17 ∧ Even j) ∨ (z=19 ∧ Odd j ∧ a%4=2)))
  change E.card≤T at cb
  obtain ⟨eq,rows,child,apart⟩:=BinarySparse.root_data perf zp (by omega) core (by omega : 0<a) even
  have widths (q:ℕ) (hq:q∈R) (r:ℕ) (hp:r∈D q) : r≤M:=by
    obtain ⟨qp,_,qz,dv,_⟩:=rows q hq
    obtain ⟨rp,rt,rz,rd⟩:=child q hq r hp
    exact wb q qp qz dv r rp rt rz rd
  have terminal (q:ℕ) (hq:q∈R) (empty:D q=∅) : q∈E:=by
    obtain ⟨qp,big,qz,dv,row⟩:=rows q hq
    change q+1=2*(∏r∈D q,r)*z^(((q+1)/2).factorization z) at row
    simp only [empty,prod_empty,mul_one] at row
    have mod4:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even
      qp (by omega) even (by simpa only [add_comm] using dv)
    have phase:=DyadicCore.terminal_classes bases qp (by omega) (by omega : a≠0) h8 row dv
    exact mem_filter.mpr ⟨hq,phase.1,_,row,phase.2⟩
  obtain ⟨len,width⟩:=BinarySparse.pack D widths apart terminal cb
  obtain ⟨c,d,arity,size,expand⟩:=BinarySparse.expansion R
    (fun q=>2*(∏r∈D q,r)) (fun q=>((q+1)/2).factorization z) eq
    (fun q hq=>(rows q hq).2.2.2.2) len width (by exact Nat.succ_le_of_lt (by positivity))
  exact (limit z zm a (Finset ℕ) R.powerset c d (arity.trans (le_max_left ..))
    (fun s hs=>(size s hs).trans (le_max_right ..)) expand).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R2_H2_R1
