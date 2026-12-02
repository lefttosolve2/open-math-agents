import OMAStatements.S_arxiv_2206_00958
import Mathlib

namespace OMA.S_arxiv_2206_00958

private lemma gcd_pow_sub_one (p : ℕ) (hp : 2 ≤ p) :
    ∀ k l : ℕ, Nat.gcd (p ^ k - 1) (p ^ l - 1) = p ^ Nat.gcd k l - 1 := by
  intro k l
  induction h : k + l using Nat.strong_induction_on generalizing k l with
  | h s ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    rcases eq_or_ne l 0 with rfl | hl0
    · simp
    rcases le_total k l with hkl | hlk
    · have h1 : p ^ l - 1 = (p ^ k - 1) * p ^ (l - k) + (p ^ (l - k) - 1) := by
        have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
        have hp2 : 1 ≤ p ^ (l - k) := Nat.one_le_pow (l - k) p (by omega)
        have hadd : l - k + k = l := Nat.sub_add_cancel hkl
        have hmul : p ^ (l - k) * p ^ k = p ^ l := by rw [← pow_add, hadd]
        zify [hp1, hp2, Nat.one_le_pow l p (by omega)]
        linear_combination -(by exact_mod_cast hmul : ((p ^ (l - k) : ℤ) * (p ^ k : ℤ) = (p ^ l : ℤ)))
      rw [h1, Nat.gcd_comm, Nat.gcd_mul_left_add_left, Nat.gcd_comm]
      rw [ih (k + (l - k)) (by omega) k (l - k) rfl]
      congr 1
      have hsub : l = l - k + k := (Nat.sub_add_cancel hkl).symm
      conv_rhs => rw [hsub, Nat.gcd_comm, Nat.gcd_add_self_left, Nat.gcd_comm]
    · have h1 : p ^ k - 1 = (p ^ l - 1) * p ^ (k - l) + (p ^ (k - l) - 1) := by
        have hp1 : 1 ≤ p ^ l := Nat.one_le_pow l p (by omega)
        have hp2 : 1 ≤ p ^ (k - l) := Nat.one_le_pow (k - l) p (by omega)
        have hadd : k - l + l = k := Nat.sub_add_cancel hlk
        have hmul : p ^ (k - l) * p ^ l = p ^ k := by rw [← pow_add, hadd]
        zify [hp1, hp2, Nat.one_le_pow k p (by omega)]
        linear_combination -(by exact_mod_cast hmul : ((p ^ (k - l) : ℤ) * (p ^ l : ℤ) = (p ^ k : ℤ)))
      rw [h1, Nat.gcd_mul_left_add_left]
      rw [ih ((k - l) + l) (by omega) (k - l) l rfl]
      congr 1
      have hsub : k = k - l + l := (Nat.sub_add_cancel hlk).symm
      conv_rhs => rw [hsub, Nat.gcd_add_self_left]

private lemma gcd_mul_dvd_mul_gcd (a b c : ℕ) :
    Nat.gcd a c * Nat.gcd b c ∣ Nat.gcd (a * b) c * Nat.gcd a b := by
  have hdvd1 : Nat.gcd a c * Nat.gcd b c ∣ a * b * Nat.gcd a b := by
    have h1 : Nat.gcd a c ∣ a := Nat.gcd_dvd_left a c
    have h2 : Nat.gcd b c ∣ b := Nat.gcd_dvd_left b c
    exact dvd_mul_of_dvd_left (mul_dvd_mul h1 h2) _
  have hdvd2 : Nat.gcd a c * Nat.gcd b c ∣ c * Nat.gcd a b := by
    have h1 : Nat.gcd a c ∣ a := Nat.gcd_dvd_left a c
    have h2 : Nat.gcd a c ∣ c := Nat.gcd_dvd_right a c
    have h3 : Nat.gcd b c ∣ b := Nat.gcd_dvd_left b c
    have h4 : Nat.gcd b c ∣ c := Nat.gcd_dvd_right b c
    have h5 : Nat.gcd a c * Nat.gcd b c ∣ a * c := mul_dvd_mul h1 h4
    have h6 : Nat.gcd a c * Nat.gcd b c ∣ b * c := by
      rw [mul_comm (Nat.gcd a c)]
      exact mul_dvd_mul h3 h2
    have h7 := Nat.dvd_gcd h5 h6
    rwa [Nat.gcd_mul_right, mul_comm (Nat.gcd a b) c] at h7
  have h8 := Nat.dvd_gcd hdvd1 hdvd2
  rwa [Nat.gcd_mul_right] at h8

private lemma add_one_dvd_pow_odd_add_one (q : ℕ) :
    ∀ t : ℕ, ∃ m : ℕ, Odd m ∧ q ^ (2 * t + 1) + 1 = (q + 1) * m ∧ (Even q → True) := by
  intro t
  induction t with
  | zero => exact ⟨1, odd_one, by simp, fun _ => trivial⟩
  | succ t ih =>
    obtain ⟨m, hm_odd, hm_eq, _⟩ := ih
    rcases eq_or_ne q 0 with rfl | hq0
    · refine ⟨1, odd_one, by simp, fun _ => trivial⟩
    · have hle : q ^ (2 * t + 1) ≤ q ^ (2 * t + 2) :=
        Nat.pow_le_pow_right (Nat.pos_of_ne_zero hq0) (by omega)
      set m' : ℕ := q ^ (2 * t + 2) - q ^ (2 * t + 1) + m
      have hm'_odd : Odd m' := by
        have hdiff_even : Even (q ^ (2 * t + 2) - q ^ (2 * t + 1)) := by
          have hfact : q ^ (2 * t + 2) - q ^ (2 * t + 1) = q ^ (2 * t + 1) * (q - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
          rw [hfact]
          rcases Nat.even_or_odd q with hq | hq
          · exact Even.mul_right (hq.pow_of_ne_zero (by omega)) _
          · rcases hq with ⟨r, rfl⟩
            exact Even.mul_left ⟨r, by omega⟩ _
        exact hdiff_even.add_odd hm_odd
      have heq : q ^ (2 * (t + 1) + 1) + 1 = (q + 1) * m' := by
        have hz : (q : ℤ) ^ (2 * t + 1) + 1 = ((q : ℤ) + 1) * (m : ℤ) := by exact_mod_cast hm_eq
        have hm'z : (m' : ℤ) = (q : ℤ) ^ (2 * t + 2) - (q : ℤ) ^ (2 * t + 1) + (m : ℤ) := by
          simp only [m', Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow]
        have hgoal : (q : ℤ) ^ (2 * (t + 1) + 1) + 1 = ((q : ℤ) + 1) * (m' : ℤ) := by
          rw [hm'z]
          have hpow1 : (q : ℤ) ^ (2 * (t + 1) + 1) = (q : ℤ) * (q : ℤ) ^ (2 * t + 2) := by
            rw [show 2 * (t + 1) + 1 = (2 * t + 2) + 1 by omega, pow_succ']
          have hpow2 : (q : ℤ) ^ (2 * t + 2) = (q : ℤ) * (q : ℤ) ^ (2 * t + 1) := by
            rw [show 2 * t + 2 = (2 * t + 1) + 1 by omega, pow_succ']
          linear_combination hz + hpow1 - (q : ℤ) * hpow2
        exact_mod_cast hgoal
      exact ⟨m', hm'_odd, heq, fun _ => trivial⟩

private lemma gcd_two_mul_left_of_odd_div {k l : ℕ} (hk : 0 < k) (hodd : Odd (l / Nat.gcd k l)) :
    Nat.gcd (2 * k) l = Nat.gcd k l := by
  set d := Nat.gcd k l
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left l hk
  set k' := k / d
  set l' := l / d
  have hk_eq : k = d * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k l)).symm
  have hl_eq : l = d * l' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k l)).symm
  have hcop : Nat.Coprime k' l' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hcop2 : Nat.Coprime 2 l' := by
    rcases hodd with ⟨m, hm⟩
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  have hcop2k : Nat.Coprime (2 * k') l' := hcop2.mul_left hcop
  calc Nat.gcd (2 * k) l = Nat.gcd (d * (2 * k')) (d * l') := by
        rw [hk_eq, hl_eq]; ring_nf
    _ = d * Nat.gcd (2 * k') l' := Nat.gcd_mul_left d (2 * k') l'
    _ = d * 1 := by rw [hcop2k.gcd_eq_one]
    _ = d := mul_one d

private lemma gcd_two_mul_left_of_even_div {k l : ℕ} (hk : 0 < k) (heven : Even (l / Nat.gcd k l)) :
    Nat.gcd (2 * k) l = 2 * Nat.gcd k l ∧ Odd (k / Nat.gcd k l) := by
  set d := Nat.gcd k l
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left l hk
  set k' := k / d
  set l' := l / d
  have hk_eq : k = d * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k l)).symm
  have hl_eq : l = d * l' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k l)).symm
  have hcop : Nat.Coprime k' l' := Nat.coprime_div_gcd_div_gcd hd_pos
  obtain ⟨m, hm⟩ := heven
  have hl'_eq : l' = 2 * m := by omega
  have hk'_odd : Odd k' := by
    rcases Nat.even_or_odd k' with ⟨t, ht⟩ | hodd
    · exfalso
      have h2 : 2 ∣ Nat.gcd k' l' := Nat.dvd_gcd ⟨t, by omega⟩ ⟨m, by omega⟩
      rw [hcop.gcd_eq_one] at h2
      omega
    · exact hodd
  have hcop_km : Nat.Coprime k' m := by
    apply Nat.Coprime.of_dvd_right (⟨2, by omega⟩ : m ∣ l') hcop
  refine ⟨?_, hk'_odd⟩
  calc Nat.gcd (2 * k) l = Nat.gcd ((2 * d) * k') ((2 * d) * m) := by
        rw [hk_eq, hl_eq, hl'_eq]; ring_nf
    _ = (2 * d) * Nat.gcd k' m := Nat.gcd_mul_left (2 * d) k' m
    _ = (2 * d) * 1 := by rw [hcop_km.gcd_eq_one]
    _ = 2 * d := mul_one _

lemma solution_aux : ∀ p k l : ℕ, p.Prime → 0 < k → 0 < l →
    Nat.gcd (p ^ k - 1) (p ^ l - 1) = p ^ Nat.gcd k l - 1 ∧
    (Odd (l / Nat.gcd k l) → p = 2 → Nat.gcd (p ^ k + 1) (p ^ l - 1) = 1) ∧
    (Odd (l / Nat.gcd k l) → Odd p → Nat.gcd (p ^ k + 1) (p ^ l - 1) = 2) ∧
    (Even (l / Nat.gcd k l) → Nat.gcd (p ^ k + 1) (p ^ l - 1) = p ^ Nat.gcd k l + 1) := by
  intro p k l hp hk hl
  have hp2 : 2 ≤ p := hp.two_le
  set d := Nat.gcd k l
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left l hk
  have hpart1 : Nat.gcd (p ^ k - 1) (p ^ l - 1) = p ^ d - 1 := gcd_pow_sub_one p hp2 k l
  have hprod_eq : (p ^ k - 1) * (p ^ k + 1) = p ^ (2 * k) - 1 := by
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    have h2 : 1 ≤ p ^ (2 * k) := Nat.one_le_pow (2 * k) p (by omega)
    zify [h1, h2]
    rw [two_mul, pow_add]
    ring
  have hpd_pos : 0 < p ^ d - 1 := by
    have : 2 ≤ p ^ d := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ d := Nat.pow_le_pow_right (by omega) hd_pos
    omega
  have hgcd_pm : Nat.gcd (p ^ k - 1) (p ^ k + 1) = if p = 2 then 1 else 2 := by
    have h1 : p ^ k + 1 = (p ^ k - 1) + 2 := by
      have : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
      omega
    rw [h1, Nat.gcd_self_add_right]
    split_ifs with hp_eq
    · subst hp_eq
      have hodd : Odd (2 ^ k - 1) := by
        have hev : Even (2 ^ k) := even_two.pow_of_ne_zero (by omega)
        rcases hev with ⟨m, hm⟩
        have hm0 : 0 < m := by
          have : 0 < 2 ^ k := by positivity
          omega
        exact ⟨m - 1, by omega⟩
      rcases hodd with ⟨m, hm⟩
      rw [Nat.gcd_comm]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    · have hodd_p : Odd p := hp.odd_of_ne_two hp_eq
      have hodd_pk : Odd (p ^ k) := hodd_p.pow
      have hev : 2 ∣ p ^ k - 1 := by
        rcases hodd_pk with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      exact Nat.gcd_eq_right hev
  have hbound : (p ^ d - 1) * Nat.gcd (p ^ k + 1) (p ^ l - 1) ∣
      (p ^ Nat.gcd (2 * k) l - 1) * (if p = 2 then 1 else 2) := by
    have h := gcd_mul_dvd_mul_gcd (p ^ k - 1) (p ^ k + 1) (p ^ l - 1)
    rwa [hpart1, hprod_eq, gcd_pow_sub_one p hp2 (2 * k) l, hgcd_pm] at h
  refine ⟨hpart1, ?_, ?_, ?_⟩
  · intro hodd hp_eq
    have hgcd2 : Nat.gcd (2 * k) l = d := gcd_two_mul_left_of_odd_div hk hodd
    rw [hgcd2, if_pos hp_eq] at hbound
    have h1 : Nat.gcd (p ^ k + 1) (p ^ l - 1) ∣ 1 :=
      (Nat.mul_dvd_mul_iff_left hpd_pos).mp hbound
    exact Nat.eq_one_of_dvd_one h1
  · intro hodd hp_odd
    have hp_ne2 : p ≠ 2 := by rcases hp_odd with ⟨m, hm⟩; omega
    have hgcd2 : Nat.gcd (2 * k) l = d := gcd_two_mul_left_of_odd_div hk hodd
    rw [hgcd2, if_neg hp_ne2] at hbound
    have h1 : Nat.gcd (p ^ k + 1) (p ^ l - 1) ∣ 2 :=
      (Nat.mul_dvd_mul_iff_left hpd_pos).mp hbound
    have h2_left : 2 ∣ p ^ k + 1 := by
      rcases hp_odd.pow (n := k) with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩
    have h2_right : 2 ∣ p ^ l - 1 := by
      rcases hp_odd.pow (n := l) with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    exact Nat.dvd_antisymm h1 (Nat.dvd_gcd h2_left h2_right)
  · intro heven
    obtain ⟨hgcd2, hk'_odd⟩ := gcd_two_mul_left_of_even_div hk heven
    have h2d_eq : p ^ (2 * d) - 1 = (p ^ d - 1) * (p ^ d + 1) := by
      have h1 : 1 ≤ p ^ d := Nat.one_le_pow d p (by omega)
      have h2 : 1 ≤ p ^ (2 * d) := Nat.one_le_pow (2 * d) p (by omega)
      zify [h1, h2]
      rw [two_mul, pow_add]
      ring
    rw [hgcd2, h2d_eq, mul_assoc] at hbound
    have hupper : Nat.gcd (p ^ k + 1) (p ^ l - 1) ∣ (p ^ d + 1) * (if p = 2 then 1 else 2) :=
      (Nat.mul_dvd_mul_iff_left hpd_pos).mp hbound
    rcases hk'_odd with ⟨t, ht⟩
    have hk_eq : k = d * (2 * t + 1) := by
      have h1 : d * (k / d) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k l)
      rw [ht] at h1
      exact h1.symm
    obtain ⟨m, hm_odd, hm_eq, _⟩ := add_one_dvd_pow_odd_add_one (p ^ d) t
    have hpk_eq : p ^ k + 1 = (p ^ d + 1) * m := by
      rw [hk_eq, pow_mul]
      exact hm_eq
    have hdvd_left : p ^ d + 1 ∣ p ^ k + 1 := ⟨m, hpk_eq⟩
    have h2d_dvd_l : 2 * d ∣ l := by
      obtain ⟨s, hs⟩ := heven
      have h1 : d * (l / d) = l := Nat.mul_div_cancel' (Nat.gcd_dvd_right k l)
      refine ⟨s, ?_⟩
      rw [← h1, hs]
      ring
    have hdvd_right : p ^ d + 1 ∣ p ^ l - 1 := by
      have h1 : p ^ d + 1 ∣ p ^ (2 * d) - 1 := ⟨p ^ d - 1, by rw [h2d_eq, mul_comm]⟩
      have h2 : p ^ (2 * d) - 1 ∣ p ^ l - 1 := by
        have hgcd_2dl : Nat.gcd (2 * d) l = 2 * d := Nat.gcd_eq_left h2d_dvd_l
        have := gcd_pow_sub_one p hp2 (2 * d) l
        rw [hgcd_2dl] at this
        rw [← this]
        exact Nat.gcd_dvd_right _ _
      exact dvd_trans h1 h2
    have hlower : p ^ d + 1 ∣ Nat.gcd (p ^ k + 1) (p ^ l - 1) := Nat.dvd_gcd hdvd_left hdvd_right
    by_cases hp_eq : p = 2
    · rw [if_pos hp_eq, mul_one] at hupper
      exact Nat.dvd_antisymm hupper hlower
    · rw [if_neg hp_eq] at hupper
      obtain ⟨c, hc⟩ := hlower
      rw [hc] at hupper
      have hc_dvd2 : c ∣ 2 :=
        (Nat.mul_dvd_mul_iff_left (by positivity : 0 < p ^ d + 1)).mp hupper
      have hc_dvd_m : c ∣ m := by
        have h1 : (p ^ d + 1) * c ∣ p ^ k + 1 := by rw [← hc]; exact Nat.gcd_dvd_left _ _
        rw [hpk_eq] at h1
        exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < p ^ d + 1)).mp h1
      have hc_eq1 : c = 1 := by
        have hc_le : c ≤ 2 := Nat.le_of_dvd (by norm_num) hc_dvd2
        have hc_pos : 0 < c := Nat.pos_of_dvd_of_pos hc_dvd2 (by norm_num)
        rcases (show c = 1 ∨ c = 2 by omega) with h1 | h2
        · exact h1
        · exfalso
          rw [h2] at hc_dvd_m
          rcases hm_odd with ⟨u, hu⟩
          rcases hc_dvd_m with ⟨v, hv⟩
          omega
      rw [hc, hc_eq1, mul_one]

end OMA.S_arxiv_2206_00958

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00958.main := OMA.S_arxiv_2206_00958.solution_aux
