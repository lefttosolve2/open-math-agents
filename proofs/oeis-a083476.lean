import OMAStatements.S_oeis_a083476
import Mathlib

namespace OMA.P083476

private lemma mirror {x : ℕ} (h : (Nat.digits 10 x).reverse = Nat.digits 10 x) {i : ℕ}
    (hi : i < (Nat.digits 10 x).length) :
    x / 10 ^ i % 10 = x / 10 ^ ((Nat.digits 10 x).length - 1 - i) % 10 := by
  rw [← Nat.getD_digits x i (b := 10) (by norm_num),
    ← Nat.getD_digits x ((Nat.digits 10 x).length - 1 - i) (b := 10) (by norm_num),
    show (Nat.digits 10 x).getD i 0 = (Nat.digits 10 x).reverse.getD i 0 by rw [h],
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hi]

private lemma ds_mod3 (y : ℕ) : ∀ j : ℕ, (y % 10 ^ j) % 3 = (∑ i ∈ Finset.range j, y / 10 ^ i % 10) % 3
  | 0 => by simp [Nat.mod_one]
  | j + 1 => by
      have h10 : 10 ^ j % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      rw [Finset.sum_range_succ, pow_succ, Nat.mod_mul, Nat.add_mod, Nat.mul_mod, h10, ds_mod3 y j]
      simp [Nat.add_mod]

private lemma top_bot {x : ℕ} (h : (Nat.digits 10 x).reverse = Nat.digits 10 x) {j : ℕ}
    (hj : j ≤ (Nat.digits 10 x).length) :
    (x / 10 ^ ((Nat.digits 10 x).length - j)) % 3 = (x % 10 ^ j) % 3 := by
  have hsm : x / 10 ^ ((Nat.digits 10 x).length - j) < 10 ^ j :=
    (Nat.div_lt_iff_lt_mul (by positivity)).2 <| (Nat.lt_base_pow_length_digits (b := 10) (by norm_num)).trans_eq <| by
      rw [← pow_add]; congr 1; omega
  rw [← Nat.mod_eq_of_lt hsm, ds_mod3, ds_mod3]; congr 1
  rw [← Finset.sum_range_reflect (fun i => x / 10 ^ i % 10) j]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Nat.div_div_eq_div_mul, ← pow_add, mirror h (by omega)]; congr 3; omega

private lemma A1 {k U X : ℕ} (hU : 0 < U) (h1 : U ≤ 7 * k) (h2 : 7 * k < 10 * U)
    (hmm : (7 * k) % 10 = (k / U + 70 * X) % 10) (hbk : 7 * k / U = k % 10) : False := by
  rcases Nat.lt_or_ge k U with hlt | hge
  · rw [Nat.div_eq_of_lt hlt] at hmm; have : 1 ≤ 7 * k / U := (Nat.le_div_iff_mul_le hU).2 (by omega); omega
  · rw [show k / U = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)] at hmm
    have h5 := Nat.lt_mul_div_succ (7 * k) hU; rw [show 7 * k / U = 3 by omega] at h5; omega

private lemma A2 {k T : ℕ} (hT : 0 < T) (hkT : k < T) (hTle : T ≤ 7 * k)
    (htb : (7 * k / 10) % 3 = k % 3) (hbk : 7 * k / T = k % 10) : False := by
  have hb7 : 7 * k / T < 7 := (Nat.div_lt_iff_lt_mul hT).2 (by omega)
  have hb1 : 1 ≤ 7 * k / T := (Nat.le_div_iff_mul_le hT).2 (by omega)
  obtain ⟨d, b, rfl, hb⟩ : ∃ d b, k = 10 * d + b ∧ b = k % 10 := ⟨k / 10, k % 10, by omega, rfl⟩
  have h1 : 1 ≤ b := by omega
  have h6 : b ≤ 6 := by omega
  clear hbk hb7 hb1 hTle hkT hb; interval_cases b <;> omega

private lemma A3 {T r k : ℕ} (hT3 : T % 3 = 1) (hT10 : T % 10 = 0) (hTpos : 0 < T)
    (hk : T + r = k) (hr : r < T) (hlt : 1 + 7 * k < 10 * T)
    (htb : ((1 + 7 * k) / 10) % 3 = r % 3) (hbk : (1 + 7 * k) / T = k % 10) : False := by
  have hb7 : 7 ≤ (1 + 7 * k) / T := (Nat.le_div_iff_mul_le hTpos).2 (by omega)
  have hb10 : (1 + 7 * k) / T < 10 := (Nat.div_lt_iff_lt_mul hTpos).2 (by omega)
  obtain ⟨s, rfl⟩ : ∃ s, T = 30 * s + 10 := ⟨T / 30, by omega⟩
  obtain ⟨d, b, rfl, hb⟩ : ∃ d b, r = 10 * d + b ∧ b = r % 10 := ⟨r / 10, r % 10, by omega, rfl⟩
  have h7 : 7 ≤ b := by omega
  have h9 : b ≤ 9 := by omega
  subst hk; clear hbk hb7 hb10 hb hT3 hT10 hTpos hr hlt; interval_cases b <;> omega

set_option maxHeartbeats 4000000 in
private lemma A4 {T q r k : ℕ} (hT3 : T % 3 = 1) (hT10 : T % 10 = 0)
    (hq1 : 1 ≤ q) (hq7 : q ≤ 7) (hk : T * q + r = k) (hr : r < T) (hlo : 10 * T ≤ q + 7 * k)
    (htb : ((q + 7 * k) / 100) % 3 = r % 3) (hmm : (q + 7 * k) % 10 = ((q + 7 * k) / 10) % 10)
    (hbk : (q + 7 * k) / (10 * T) = k % 10) : False := by
  have h1 := Nat.div_mul_le_self (q + 7 * k) (10 * T)
  have h2 := Nat.lt_mul_div_succ (q + 7 * k) (show 0 < 10 * T by omega)
  have hTq : (T * q) % 10 = 0 := by rw [Nat.mul_mod, hT10, Nat.zero_mul]
  obtain ⟨s, rfl⟩ : ∃ s, T = 30 * s + 10 := ⟨T / 30, by omega⟩
  obtain ⟨d, b, rfl, hb⟩ : ∃ d b, r = 10 * d + b ∧ b = r % 10 := ⟨r / 10, r % 10, by omega, rfl⟩
  have hb9 : b ≤ 9 := by omega
  have hkb : k % 10 = b := by omega
  rw [hbk, hkb] at h1 h2; clear hbk hT3 hT10 hb hTq hkb
  interval_cases q <;> subst hk <;> interval_cases b <;> omega

set_option maxHeartbeats 1000000 in
private lemma no_pal (m k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 7 * 10 ^ (m + 1) + 1)
    (h : (Nat.digits 10 ((7 * 10 ^ (m + 1) + 1) * k)).reverse = Nat.digits 10 ((7 * 10 ^ (m + 1) + 1) * k)) : False := by
  obtain ⟨T, hT⟩ : ∃ T, T = 10 ^ (m + 1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (7 * 10 ^ (m + 1) + 1) * k := ⟨_, rfl⟩
  rw [← hP] at h; rw [← hT] at hk2
  obtain ⟨L, hL⟩ : ∃ L, L = (Nat.digits 10 P).length := ⟨_, rfl⟩
  have hTV : T = 10 * 10 ^ m := by rw [hT, pow_succ]; ring
  have hT3 : T % 3 = 1 := by rw [hT, Nat.pow_mod]; norm_num
  have hTpos : 0 < T := by rw [hT]; positivity
  have hT10 : T % 10 = 0 := by omega
  have hTge : 10 ≤ T := by have : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num); omega
  have hPe : P = k + 7 * k * T := by rw [hP, hT]; ring
  have hkT1 : T ≤ k * T := Nat.le_mul_of_pos_left T hk1
  have hPe' : P = k + 7 * (k * T) := by rw [hPe]; ring
  have hlt : P < 10 ^ L := hL ▸ Nat.lt_base_pow_length_digits (by norm_num)
  have hge : 10 ^ L ≤ 10 * P := hL ▸ Nat.base_pow_length_digits_le 10 P (by norm_num) (by omega)
  have hLm : m + 2 ≤ L := by_contra fun hc => by
    have : 10 ^ L ≤ T := hT ▸ Nat.pow_le_pow_right (by norm_num) (by omega); omega
  obtain ⟨e, he⟩ : ∃ e, L = m + 2 + e := ⟨L - (m + 2), by omega⟩
  obtain ⟨U, hU⟩ : ∃ U, U = 10 ^ e := ⟨_, rfl⟩
  have hUpos : 0 < U := by rw [hU]; positivity
  have hLpow : 10 ^ L = 10 * (T * U) := by rw [he, hT, hU]; ring
  have hL1 : 10 ^ (L - 1) = T * U := by rw [show L - 1 = (m + 1) + e by omega, pow_add, hT, hU]
  have hH : P / T = k / T + 7 * k := hPe ▸ Nat.add_mul_div_right k (7 * k) hTpos
  have hHlo : U ≤ P / T := (Nat.le_div_iff_mul_le hTpos).2 (by rw [Nat.mul_comm]; omega)
  have hHhi : P / T < 10 * U := (Nat.div_lt_iff_lt_mul hTpos).2 <| by
    have : 10 * U * T = 10 * (T * U) := by ring
    omega
  have hm0 := mirror h (i := 0) (by rw [← hL]; omega)
  have hmm := mirror h (i := m + 1) (by rw [← hL]; omega)
  rw [← hL] at hm0 hmm
  simp only [pow_zero, Nat.div_one, Nat.sub_zero] at hm0
  rw [hL1, ← Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hUpos).2 hHhi)] at hm0
  rw [show L - 1 - (m + 1) = e by omega, ← hU, ← hT] at hmm
  have hbk : P / T / U = k % 10 := by
    have : P = k + 70 * (k * 10 ^ m) := by rw [hPe, hTV]; ring
    omega
  have htb := top_bot h (j := m + 1) (by rw [← hL]; omega)
  have hPmodT : P % T = k % T := hPe ▸ Nat.add_mul_mod_self_right k (7 * k) T
  rw [← hL, ← hT, hPmodT, show L - (m + 1) = e + 1 by omega] at htb
  clear hm0 hLpow hL1 hlt hge hLm hPe' hkT1 hL he h hP
  by_cases hkT : k < T
  · rw [Nat.div_eq_of_lt hkT, Nat.zero_add] at hH; rw [hH] at hHlo hHhi hmm hbk
    by_cases hem' : e ≤ m
    · obtain ⟨V, hV⟩ : ∃ V, V = 10 ^ (m - e) := ⟨_, rfl⟩
      have hTU : T = 10 * V * U := by rw [hT, hU, hV, show m + 1 = 1 + (m - e) + e by omega, pow_add, pow_add]; ring
      have hPU : P = k + 70 * (k * V) * U := by rw [hPe, hTU]; ring
      have hPdivU : P / U = k / U + 70 * (k * V) := hPU ▸ Nat.add_mul_div_right k (70 * (k * V)) hUpos
      rw [hPdivU] at hmm
      exact A1 hUpos hHlo hHhi hmm hbk
    · have heq : e = m + 1 := by_contra fun hne => by
        have h3 : 10 ^ (m + 2) ≤ U := hU ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 10 ^ (m + 2) = 10 * T := by rw [hT]; ring
        omega
      rw [show 10 ^ (e + 1) = T * 10 by rw [heq, hT]; ring, ← Nat.div_div_eq_div_mul, hH, Nat.mod_eq_of_lt hkT] at htb
      rw [show U = T by rw [hU, hT, heq]] at hbk hHlo
      exact A2 hTpos hkT hHlo htb hbk
  · obtain ⟨q, hq⟩ : ∃ q, q = k / T := ⟨_, rfl⟩; obtain ⟨r, hr⟩ : ∃ r, r = k % T := ⟨_, rfl⟩
    have hdm : T * q + r = k := by rw [hq, hr]; exact Nat.div_add_mod k T
    have hrT : r < T := hr ▸ Nat.mod_lt k hTpos
    have hq1 : 1 ≤ q := hq ▸ (Nat.le_div_iff_mul_le hTpos).2 (by omega)
    have hq7 : q ≤ 7 := by have : k / T < 8 := (Nat.div_lt_iff_lt_mul hTpos).2 (by omega); omega
    rw [← hq] at hH; rw [← hr] at htb; rw [hH] at hHlo hHhi hmm hbk
    have hqT1 : T ≤ T * q := Nat.le_mul_of_pos_right T hq1
    have hqT7 : T * q ≤ T * 7 := Nat.mul_le_mul_left T hq7
    have he1 : m + 1 ≤ e := by_contra fun hc => by
      have h2 : 10 ^ (e + 1) ≤ T := hT ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 10 ^ (e + 1) = 10 * U := by rw [hU]; ring
      omega
    have he2 : e ≤ m + 2 := by_contra fun hc => by
      have h2 : 10 ^ (m + 3) ≤ U := hU ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 10 ^ (m + 3) = 100 * T := by rw [hT]; ring
      omega
    rcases (show e = m + 1 ∨ e = m + 2 by omega) with heq | heq
    · rw [show 10 ^ (e + 1) = T * 10 by rw [heq, hT]; ring, ← Nat.div_div_eq_div_mul, hH] at htb
      rw [show U = T by rw [hU, hT, heq]] at hHhi hbk
      obtain rfl : q = 1 := by_contra fun hne => by have := Nat.mul_le_mul_left T (show 2 ≤ q by omega); omega
      rw [Nat.mul_one] at hdm; exact A3 hT3 hT10 hTpos hdm hrT hHhi htb hbk
    · have hUT : U = 10 * T := by rw [hU, hT, heq]; ring
      rw [show 10 ^ (e + 1) = T * 100 by rw [heq, hT]; ring, ← Nat.div_div_eq_div_mul, hH] at htb
      rw [show P / U = P / T / 10 by rw [hUT, Nat.mul_comm, Nat.div_div_eq_div_mul], hH] at hmm
      rw [hUT] at hbk hHlo; exact A4 hT3 hT10 hq1 hq7 hdm hrT hHlo htb hmm hbk

end OMA.P083476

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a083476.main) :=
  Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 7 * 10 ^ (m + 1) + 1)
    (fun a b hab => by
      have h1 : 10 ^ (a + 1) = 10 ^ (b + 1) := by have : 7 * 10 ^ (a + 1) + 1 = 7 * 10 ^ (b + 1) + 1 := hab; omega
      have := Nat.pow_right_injective (by norm_num : 2 ≤ 10) h1; omega)
    fun m => ⟨⟨Nat.le_add_left 1 _, by
        rw [OMA.S_oeis_a083476.a083475, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun k hk => OMA.P083476.no_pal m k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2⟩,
      fun hdvd => by
        have : 7 * 10 ^ (m + 1) + 1 = 10 * (7 * 10 ^ m) + 1 := by rw [pow_succ]; ring
        omega⟩
