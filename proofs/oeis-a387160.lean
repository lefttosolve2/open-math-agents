import OMAStatements.S_oeis_a387160

namespace Z

open OMA.S_oeis_a387160 Nat ArithmeticFunction

lemma np (p q : ℕ) (hq : q.Prime)
    (h : count Nat.Prime (p + 1) = count Nat.Prime q) : nextPrime p = q := by
  show nth Nat.Prime (count Nat.Prime (p + 1)) = q
  rw [h, nth_count hq]

lemma cs (n : ℕ) (h : ¬ Nat.Prime n) : count Nat.Prime (n + 1) = count Nat.Prime n := by
  rw [count_succ, if_neg h, add_zero]

lemma np5 : nextPrime 5 = 7 :=
  np 5 7 (by norm_num) (cs 6 (by norm_num)).symm

lemma np29 : nextPrime 29 = 31 :=
  np 29 31 (by norm_num) (cs 30 (by norm_num)).symm

lemma np61 : nextPrime 61 = 67 := by
  apply np 61 67 (by norm_num)
  show count Nat.Prime 62 = count Nat.Prime 67
  rw [cs 66 (by norm_num), cs 65 (by norm_num), cs 64 (by norm_num), cs 63 (by norm_num),
    cs 62 (by norm_num)]

lemma dA (n p q : ℕ) (hp : p.Prime) (hd : p ∣ n) (hn : n ≠ 0) (hq : nextPrime p = q) :
    q ∣ A003961 n := by
  have hmem : p ∈ n.factorization.support := by
    rw [support_factorization, mem_primeFactors]
    exact ⟨hp, hd, hn⟩
  rw [← hq]
  unfold A003961 Finsupp.prod
  exact dvd_trans (dvd_pow_self _ (Finsupp.mem_support_iff.mp hmem))
    (Finset.dvd_prod_of_mem (fun a => nextPrime a ^ n.factorization a) hmem)

lemma pv (p n v : ℕ) (hp : p.Prime) (hn : n ≠ 0) (h1 : p ^ v ∣ n) (h2 : ¬ p ^ (v + 1) ∣ n) :
    padicValNat p n = v := by
  have : Fact p.Prime := ⟨hp⟩
  have e1 := (padicValNat_dvd_iff_le hn).mp h1
  have e2 : ¬ (v + 1 ≤ padicValNat p n) := fun h => h2 ((padicValNat_dvd_iff_le hn).mpr h)
  omega

lemma pve (p a b v : ℕ) (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) (h1 : p ^ v ∣ a)
    (h2 : ¬ p ^ (v + 1) ∣ a) (h3 : p ^ v ∣ b) (h4 : ¬ p ^ (v + 1) ∣ b) :
    padicValNat p a = padicValNat p b := by
  rw [pv p a v hp ha h1 h2, pv p b v hp hb h3 h4]

lemma s2 (p : ℕ) (hp : p.Prime) : sigma 1 (p ^ 2) = 1 + p + p ^ 2 := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  ring

lemma sp (p : ℕ) (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.Prime.sum_divisors hp]

lemma hs : sigma 1 (3 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 61) =
    2 * 3 * 3 * 7 * 13 * 13 * 31 * 31 * 61 * 67 * 67 := by
  have hm := (isMultiplicative_sigma (k := 1))
  rw [hm.map_mul_of_coprime (by norm_num), hm.map_mul_of_coprime (by norm_num),
    hm.map_mul_of_coprime (by norm_num), hm.map_mul_of_coprime (by norm_num),
    hm.map_mul_of_coprime (by norm_num)]
  rw [s2 3 (by norm_num), s2 5 (by norm_num), s2 13 (by norm_num), s2 29 (by norm_num),
    s2 37 (by norm_num), sp 61 (by norm_num)]
  norm_num

lemma inA : InA387160 (3 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 61) := by
  unfold InA387160 InA351554
  refine ⟨⟨by norm_num, ?_⟩, 61, 209235, by norm_num, by norm_num⟩
  rintro ⟨p, hp, hp2, hd, hnd, hv⟩
  rw [hs] at hd hv
  simp only [hp.dvd_mul, or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h <;>
    obtain rfl := (prime_dvd_prime_iff_eq hp (by norm_num)).mp h
  · exact hp2 rfl
  · exact hv (pve _ _ _ 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
  · exact hv (pve _ _ _ 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
  · exact hnd (dA _ 5 _ (by norm_num) (by norm_num) (by norm_num) np5)
  · exact hv (pve _ _ _ 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
  · exact hv (pve _ _ _ 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
  · exact hnd (dA _ 29 _ (by norm_num) (by norm_num) (by norm_num) np29)
  · exact hnd (dA _ 29 _ (by norm_num) (by norm_num) (by norm_num) np29)
  · exact hv (pve _ _ _ 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
  · exact hnd (dA _ 61 _ (by norm_num) (by norm_num) (by norm_num) np61)
  · exact hnd (dA _ 61 _ (by norm_num) (by norm_num) (by norm_num) np61)

lemma inB : InA228058 (3 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 61) := by
  unfold InA228058
  refine ⟨odd_iff.mpr (by norm_num), 61, 0, 209235, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

end Z

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a387160.main) := by
  intro h
  exact h _ Z.inA Z.inB
