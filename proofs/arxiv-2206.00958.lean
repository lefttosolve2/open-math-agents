import OMAStatements.S_arxiv_2206_00958

-- Proof (Doğa Özden and Claude) of Lemma 2.5 of arXiv:2206.00958 (Göloğlu).
-- (i) is Mathlib's `Nat.pow_sub_one_gcd_pow_sub_one`. For (ii), G = gcd(p^k+1, p^l-1) divides
-- gcd(p^{2k}-1, p^l-1) = p^{gcd(2k,l)}-1, and gcd(2k,l) is d = gcd(k,l) or 2d according to the
-- parity of l/d. Odd case: G | p^d-1 | p^k-1, so G | 2. Even case: k/d is odd, so p^d+1 divides
-- both numbers, and G | p^{2d}-1 | p^{k-d}-1 with p^k+1 = p^d(p^{k-d}-1) + (p^d+1).

namespace OMA.P2206_00958

open Nat

theorem sq_id (p n : ℕ) (hp : 0 < p) : p ^ (2 * n) - 1 = (p ^ n + 1) * (p ^ n - 1) := by
  obtain ⟨a, ha⟩ : ∃ a, p ^ n = a + 1 := ⟨p ^ n - 1, by have := Nat.one_le_pow n p hp; omega⟩
  rw [show p ^ (2 * n) = p ^ n * p ^ n by rw [two_mul, pow_add], ha, Nat.add_sub_cancel]
  apply Nat.sub_eq_of_eq_add
  ring

theorem pdvd (p b c : ℕ) (h : b ∣ c) : p ^ b - 1 ∣ p ^ c - 1 := by
  obtain ⟨m, rfl⟩ := h
  have h1 : p ^ b - 1 ∣ (p ^ b) ^ m - 1 ^ m := by
    exact Nat.sub_dvd_pow_sub_pow _ _ _
  rwa [one_pow, ← pow_mul] at h1

theorem gcd2 (k l : ℕ) (hd : 0 < Nat.gcd k l) :
    (Odd (l / Nat.gcd k l) → Nat.gcd (2 * k) l = Nat.gcd k l) ∧
    (Even (l / Nat.gcd k l) → Nat.gcd (2 * k) l = 2 * Nat.gcd k l) := by
  set d := Nat.gcd k l with hd_def
  have hk : k = d * (k / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k l)).symm
  have hl : l = d * (l / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k l)).symm
  have hcop : Nat.Coprime (k / d) (l / d) := Nat.coprime_div_gcd_div_gcd hd
  have e1 : 2 * k = d * (2 * (k / d)) := by
    calc 2 * k = 2 * (d * (k / d)) := by rw [← hk]
      _ = d * (2 * (k / d)) := by ring
  constructor
  · intro ho
    have h2 : Nat.Coprime (2 * (k / d)) (l / d) := Nat.Coprime.mul (Nat.coprime_two_left.2 ho) hcop
    calc Nat.gcd (2 * k) l = Nat.gcd (d * (2 * (k / d))) (d * (l / d)) := by rw [← e1, ← hl]
      _ = d * Nat.gcd (2 * (k / d)) (l / d) := Nat.gcd_mul_left d _ _
      _ = d := by rw [h2.gcd_eq_one, mul_one]
  · intro he
    obtain ⟨m, hm⟩ := he
    have hm2 : l / d = 2 * m := by omega
    have hcm : Nat.Coprime (k / d) m := Nat.Coprime.coprime_dvd_right ⟨2, by omega⟩ hcop
    calc Nat.gcd (2 * k) l = Nat.gcd (d * (2 * (k / d))) (d * (2 * m)) := by rw [← e1, ← hm2, ← hl]
      _ = d * (2 * Nat.gcd (k / d) m) := by rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
      _ = 2 * d := by rw [hcm.gcd_eq_one]; ring

end OMA.P2206_00958

open OMA.P2206_00958 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00958.main := by
  intro p k l hp hk hl
  have hp1 : 1 < p := hp.one_lt
  have hd0 : 0 < Nat.gcd k l := Nat.gcd_pos_of_pos_left l hk
  have hdk : Nat.gcd k l ∣ k := Nat.gcd_dvd_left k l
  have hdl : Nat.gcd k l ∣ l := Nat.gcd_dvd_right k l
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hG1 : Nat.gcd (p ^ k + 1) (p ^ l - 1) ∣ p ^ k + 1 := Nat.gcd_dvd_left _ _
  have hG2 : Nat.gcd (p ^ k + 1) (p ^ l - 1) ∣ p ^ l - 1 := Nat.gcd_dvd_right _ _
  have hG3 : Nat.gcd (p ^ k + 1) (p ^ l - 1) ∣ p ^ (2 * k) - 1 := by
    rw [sq_id p k hp.pos]; exact hG1.trans (dvd_mul_right _ _)
  have hGd : Nat.gcd (p ^ k + 1) (p ^ l - 1) ∣ p ^ Nat.gcd (2 * k) l - 1 := by
    rw [← Nat.pow_sub_one_gcd_pow_sub_one]; exact Nat.dvd_gcd hG3 hG2
  have hodd2 : Odd (l / Nat.gcd k l) → Nat.gcd (p ^ k + 1) (p ^ l - 1) ∣ 2 := by
    intro ho
    rw [(gcd2 k l hd0).1 ho] at hGd
    have hGk : Nat.gcd (p ^ k + 1) (p ^ l - 1) ∣ p ^ k - 1 :=
      hGd.trans (pdvd p _ _ hdk)
    have e : p ^ k + 1 = (p ^ k - 1) + 2 := by omega
    exact (Nat.dvd_add_right hGk).mp (by rw [← e]; exact hG1)
  refine ⟨Nat.pow_sub_one_gcd_pow_sub_one p k l, ?_, ?_, ?_⟩
  · intro ho h2
    rcases (Nat.dvd_prime Nat.prime_two).1 (hodd2 ho) with h | h
    · exact h
    · exfalso
      have h2k : 2 ∣ p ^ k + 1 := h ▸ hG1
      subst h2
      have : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
      have := (Nat.dvd_add_right this).mp h2k
      omega
  · intro ho hpo
    apply Nat.dvd_antisymm (hodd2 ho)
    apply Nat.dvd_gcd
    · exact even_iff_two_dvd.1 (hpo.pow.add_one)
    · exact even_iff_two_dvd.1 (Nat.Odd.sub_odd hpo.pow odd_one)
  · intro he
    set d := Nat.gcd k l with hd_def
    have hk' : Odd (k / d) := by
      rcases Nat.even_or_odd (k / d) with h | h
      · exfalso
        have hc : Nat.Coprime (k / d) (l / d) := Nat.coprime_div_gcd_div_gcd hd0
        have := Nat.dvd_gcd (even_iff_two_dvd.1 h) (even_iff_two_dvd.1 he)
        rw [hc.gcd_eq_one] at this
        omega
      · exact h
    rw [(gcd2 k l hd0).2 he] at hGd
    have hkd : k = d * (k / d) := (Nat.mul_div_cancel' hdk).symm
    obtain ⟨j, hj⟩ := hk'
    have hk2 : k = 2 * d * j + d := by
      calc k = d * (k / d) := hkd
        _ = d * (2 * j + 1) := by rw [hj]
        _ = 2 * d * j + d := by ring
    have hsub : k - d = 2 * d * j := by rw [hk2, Nat.add_sub_cancel]
    have hGs : Nat.gcd (p ^ k + 1) (p ^ l - 1) ∣ p ^ (k - d) - 1 :=
      hGd.trans (pdvd p _ _ (by rw [hsub]; exact Dvd.intro j rfl))
    have hdle : d ≤ k := Nat.le_of_dvd hk hdk
    obtain ⟨a, ha⟩ : ∃ a, p ^ (k - d) = a + 1 :=
      ⟨p ^ (k - d) - 1, by have := Nat.one_le_pow (k - d) p hp.pos; omega⟩
    have hpk_eq : p ^ k = p ^ d * p ^ (k - d) := by
      rw [← pow_add, Nat.add_sub_cancel' hdle]
    have e : p ^ k + 1 = p ^ d * (p ^ (k - d) - 1) + (p ^ d + 1) := by
      rw [hpk_eq, ha, Nat.add_sub_cancel]; ring
    have hup : Nat.gcd (p ^ k + 1) (p ^ l - 1) ∣ p ^ d + 1 := by
      exact (Nat.dvd_add_right (Dvd.dvd.mul_left hGs _)).mp (by rw [← e]; exact hG1)
    apply Nat.dvd_antisymm hup
    apply Nat.dvd_gcd
    · have h := Odd.nat_add_dvd_pow_add_pow (p ^ d) 1 ⟨j, hj⟩
      rwa [one_pow, ← pow_mul, ← hkd] at h
    · obtain ⟨m, hm⟩ := he
      have hl2 : 2 * d ∣ l := ⟨m, by
        have hl' : l = d * (l / d) := (Nat.mul_div_cancel' hdl).symm
        rw [hl', hm]; ring⟩
      have h1 : p ^ d + 1 ∣ p ^ (2 * d) - 1 := by rw [sq_id p d hp.pos]; exact dvd_mul_right _ _
      exact h1.trans (pdvd p _ _ hl2)
