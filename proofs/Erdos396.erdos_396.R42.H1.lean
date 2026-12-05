import OMAReductions.R_Erdos396_erdos_396_R42
import Mathlib

-- Step Erdos396.erdos_396.R42.H1 by faddat (claude-code, claude-opus-5-5)
-- Kummer: if n mod p^(a+r) is at least p^(a+r) - p^a, adding n to itself carries at the positions
-- a+1, ..., a+r. In the shifted progression n = (p^v - 1) p^a + (k+1) mod p^(a+v), each n - i equals
-- p^a Z + (k+1-i) with 0 < k+1-i < p^a, so v_p(n - i) = v_p(k+1-i) and v_p(D) = v_p((k+1)!).

namespace O6e396r42

theorem kummerA (p n a r : ℕ) (hp : p.Prime) (h : p ^ (a + r) ≤ n % p ^ (a + r) + p ^ a) :
    r ≤ (n.centralBinom).factorization p := by
  have key : ∀ j, a + 1 ≤ j → j ≤ a + r → p ^ j ≤ n % p ^ j + n % p ^ j := by
    intro j hj1 hj2
    have hdvd : p ^ j ∣ p ^ (a + r) := pow_dvd_pow p hj2
    rw [← Nat.mod_mod_of_dvd n hdvd]
    have hMlt : n % p ^ (a + r) < p ^ (a + r) := Nat.mod_lt _ (Nat.pow_pos hp.pos)
    have hsplit : p ^ (a + r) = p ^ (a + r - j) * p ^ j := by
      rw [← pow_add]; congr 1; omega
    have hA2 : 2 * p ^ a ≤ p ^ j :=
      calc 2 * p ^ a ≤ p * p ^ a := Nat.mul_le_mul_right _ hp.two_le
        _ = p ^ (a + 1) := by ring
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
    have hdm := Nat.div_add_mod' (n % p ^ (a + r)) (p ^ j)
    have hq : n % p ^ (a + r) / p ^ j < p ^ (a + r - j) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hp.pos), ← hsplit]; exact hMlt
    generalize n % p ^ (a + r) = M at h hMlt hdm hq ⊢
    generalize M / p ^ j = t at hdm hq
    generalize M % p ^ j = s at hdm ⊢
    rw [hsplit] at h
    generalize p ^ (a + r - j) = Q at h hq
    generalize p ^ j = P at h hdm hA2 ⊢
    generalize p ^ a = A at h hA2
    have := Nat.mul_le_mul_right P (show t + 1 ≤ Q by omega)
    nlinarith
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (b := Nat.log p (n + n) + 1) hp (by omega)]
  calc r = (Finset.Ico (a + 1) (a + r + 1)).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro j hj
      simp only [Finset.mem_Ico] at hj
      have hk := key j hj.1 (by omega)
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, ?_⟩, hk⟩
      have : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt
        (le_trans hk (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _)))
      omega

theorem val_add (p a Z c : ℕ) (hp : p.Prime) (hc0 : 0 < c) (hca : c < p ^ a) :
    (p ^ a * Z + c).factorization p = c.factorization p := by
  have he : p ^ c.factorization p ∣ c := Nat.ordProj_dvd c p
  have hlt : c.factorization p < a := by
    have := Nat.le_of_dvd hc0 he
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt this hca)
  have hm : p ^ a * Z + c ≠ 0 := by omega
  have h1 : p ^ c.factorization p ∣ p ^ a * Z + c :=
    dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow p hlt.le) Z) he
  have h2 : ¬ p ^ (c.factorization p + 1) ∣ p ^ a * Z + c := by
    intro h
    have := (Nat.dvd_add_right (dvd_mul_of_dvd_left (pow_dvd_pow p hlt) Z)).mp h
    exact Nat.pow_succ_factorization_not_dvd (by omega) hp this
  have e1 := (hp.pow_dvd_iff_le_factorization hm).mp h1
  have e2 : ¬ c.factorization p + 1 ≤ (p ^ a * Z + c).factorization p :=
    fun h => h2 ((hp.pow_dvd_iff_le_factorization hm).mpr h)
  omega

theorem partB (p k n a : ℕ) (hp : p.Prime) (hk : k < n) (hka : k + 1 < p ^ a)
    (hmod : n % p ^ (a + ((k + 1).factorial).factorization p) =
      (p ^ ((k + 1).factorial).factorization p - 1) * p ^ a + (k + 1)) :
    (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p ∧
    (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p := by
  generalize hv : ((k + 1).factorial).factorization p = v at hmod
  have hW : 1 ≤ p ^ v := Nat.one_le_pow _ _ hp.pos
  have hn_eq := Nat.div_add_mod n (p ^ (a + v))
  rw [hmod] at hn_eq
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (n - i).factorization p = (k + 1 - i).factorization p := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hrepr : n - i = p ^ a * (p ^ v * (n / p ^ (a + v)) + (p ^ v - 1)) + (k + 1 - i) := by
      have e1 : p ^ (a + v) * (n / p ^ (a + v)) = p ^ a * (p ^ v * (n / p ^ (a + v))) := by
        rw [pow_add]; ring
      have e2 : p ^ a * (p ^ v * (n / p ^ (a + v)) + (p ^ v - 1)) =
          p ^ a * (p ^ v * (n / p ^ (a + v))) + (p ^ v - 1) * p ^ a := by ring
      omega
    rw [hrepr, val_add p a _ _ hp (by omega) (by omega)]
  have hD : (n.descFactorial (k + 1)).factorization p = v := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
      have := Finset.mem_range.mp hi; omega)]
    simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
    rw [Finset.sum_congr rfl hterm, ← hv, ← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range,
      Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega)]
    simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
  refine ⟨hD, ?_⟩
  rw [hD]
  apply kummerA p n a v hp
  rw [hmod, pow_add]
  have : (p ^ v - 1) * p ^ a + p ^ a = p ^ a * p ^ v := by
    rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]; ring
  omega

end O6e396r42

open O6e396r42 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R42.H1 := by
  refine ⟨fun p n a r hp h => kummerA p n a r hp h,
    fun p k n a hp hk hka hmod => partB p k n a hp hk hka hmod, ?_⟩
  intro k n hk h
  have hD0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  rw [← Nat.factorization_le_iff_dvd hD0 (Nat.centralBinom_ne_zero n)]
  intro p
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ n.descFactorial (k + 1)
    · rcases h p hp hpd with ⟨a, ha1, ha2⟩ | h'
      · exact (partB p k n a hp hk ha1 ha2).2
      · exact h'
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
