import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

namespace C

lemma key (m s a : ℤ) (hm : 21 ≤ m) (h1 : m*a = 2*s^2 - 1)
    (hdiv : (2*m*s^2 - 4*m*s + m + 1) ∣ (a-1)^2) : s ≤ 4*m := by
  by_contra hlt0
  have hlt : 4*m < s := not_le.mp hlt0
  obtain ⟨w, hw⟩ := hdiv
  obtain ⟨j, hR⟩ : ∃ j : ℤ, 8*m*s*(m-1)^2 - (m+1)^4 + 8*m*(m+1) = (2*m*s^2 - 4*m*s + m + 1) * j :=
    ⟨8*m - m^4*w + (2*m*s^2 - 4*m*s + m + 1) + 2*(4*m*s - (m+1)^2), by
      linear_combination (-m^4)*hw + m*(m^2*(a-1) + (2*m*s^2 - 4*m*s + m + 1) + (4*m*s - (m+1)^2))*h1⟩
  have hm0 : (0:ℤ) ≤ m := by linarith
  have hm1 : (0:ℤ) ≤ m - 1 := by linarith
  have hms : (0:ℤ) ≤ m*s := mul_nonneg hm0 (by linarith)
  have p2 : (0:ℤ) ≤ m*s*(s-2) := mul_nonneg hms (by linarith)
  have hD : (0:ℤ) < 2*m*s^2 - 4*m*s + m + 1 := by linarith [p2]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, j + 1 = m * k :=
    ⟨(8*s*(m-1)^2 + 8*(m+1) - (m^3+4*m^2+6*m+4)) - j*(2*s^2 - 4*s + 1), by linear_combination (-1 : ℤ) * hR⟩
  rcases le_or_gt k 0 with hk0 | hk0
  · have hB := mul_le_mul_of_nonneg_left (by linarith [mul_nonpos_of_nonneg_of_nonpos hm0 hk0] : j ≤ -1) hD.le
    have h3 : (m+1)^2 ≤ 2*(m*(m-1)) := by linarith [mul_nonneg (show (0:ℤ) ≤ m - 21 by linarith) hm0]
    linarith [hR, hB, mul_nonneg (mul_nonneg hm0 (sq_nonneg (m-1))) (by linarith : (0:ℤ) ≤ s - m),
      p2, mul_le_mul h3 h3 (sq_nonneg (m+1)) (mul_nonneg (by norm_num) (mul_nonneg hm0 hm1)),
      sq_nonneg (m*(m-1)), sq_nonneg m, hm]
  · have hmk := mul_le_mul_of_nonneg_left (by omega : (1:ℤ) ≤ k) hm0
    have hA := mul_le_mul_of_nonneg_left (by linarith : m - 1 ≤ j) hD.le
    have ha : (484:ℤ) ≤ (m+1)^2 := by
      linarith [mul_nonneg (show (0:ℤ) ≤ m - 21 by linarith) (show (0:ℤ) ≤ m + 23 by linarith)]
    linarith [hR, hA, mul_nonneg (mul_nonneg hms hm1) (by linarith : (0:ℤ) ≤ s - (4*m-2)),
      mul_le_mul_of_nonneg_right ha (sq_nonneg (m+1)), sq_nonneg m, hm]

lemma big (m s a : ℤ) (hm : 129 ≤ m) (hs0 : 0 ≤ s) (hs : s ≤ 4*m) (ha : 3 ≤ a)
    (h1 : m*a = 2*s^2 - 1) (hdiv : (2*m*s^2 - 4*m*s + m + 1) ∣ (a-1)^2) : False := by
  have hma3 := mul_le_mul_of_nonneg_left ha (by linarith : (0:ℤ) ≤ m)
  have hs3 : 3 ≤ s := by
    by_contra hlt; have : s ≤ 2 := by omega
    linarith [mul_nonneg (show (0:ℤ) ≤ 2 - s by linarith) (show (0:ℤ) ≤ 2 + s by linarith)]
  have hDle : 2*m*s^2 - 4*m*s + m + 1 ≤ (a-1)^2 := Int.le_of_dvd (pow_pos (by linarith) 2) hdiv
  have hDbig : 64*s^2 ≤ 2*m*s^2 - 4*m*s + m + 1 := by
    linarith [mul_nonneg (mul_nonneg (by linarith : (0:ℤ) ≤ m - 32) (by linarith : (0:ℤ) ≤ s)) (by linarith : (0:ℤ) ≤ s - 3),
      mul_nonneg (by linarith : (0:ℤ) ≤ m - 96) (by linarith : (0:ℤ) ≤ s)]
  have hs2 : s^2 ≤ 16*m^2 := by
    linarith [mul_nonneg (show (0:ℤ) ≤ 4*m - s by linarith) (show (0:ℤ) ≤ 4*m + s by linarith)]
  linarith [mul_le_mul_of_nonneg_left hDbig (sq_nonneg m), mul_le_mul_of_nonneg_left hDle (sq_nonneg m),
    (by linear_combination (m*a - m + (2*s^2 - 1 - m)) * h1 : m^2*(a-1)^2 = (2*s^2-1-m)^2),
    mul_pos (by linarith : (0:ℤ) < 1+m) (by linarith : (0:ℤ) < 4*s^2-1-m),
    mul_le_mul_of_nonneg_left hs2 (sq_nonneg s)]

def chk (m t : ℕ) : Bool :=
  decide (¬ ((2*((t+1)*(t+1)) - 1) % m = 0 ∧ 3 ≤ (2*((t+1)*(t+1)) - 1)/m ∧
    (((2*((t+1)*(t+1)) - 1)/m - 1)*((2*((t+1)*(t+1)) - 1)/m - 1)) % (m*(2*(t*t) - 1) + 1) = 0))

def allT (m : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => chk m n && allT m n

def allM : ℕ → Bool
  | 0 => true
  | n+1 => (decide (n < 21) || allT n (4*n)) && allM n

lemma allT_sound (m : ℕ) : ∀ n, allT m n = true → ∀ t < n, chk m t = true
  | 0, _, _, ht => by omega
  | n+1, h, t, ht => by
    rw [allT, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h' | rfl
    · exact allT_sound m n h.2 t h'
    · exact h.1

lemma allM_sound : ∀ n, allM n = true → ∀ m < n, 21 ≤ m → allT m (4*m) = true
  | 0, _, _, hm, _ => by omega
  | n+1, h, m, hm, h21 => by
    rw [allM, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h' | rfl
    · exact allM_sound n h.2 m h' h21
    · rcases h.1 with h3 | h3
      · omega
      · exact h3

lemma allM_ok : allM 129 = true := by decide +kernel

end C

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro m t hm hmo hto _ c b a hmb ha _ _ _ _ _ hdiv _ _ _ _ _ _
  have hc : c = 2*t^2 - 1 := rfl
  have hb : b = 2*(t+1)^2 - 1 := rfl
  have hmaeq := Nat.mul_div_cancel' hmb
  have ht1 : 1 ≤ t := by obtain ⟨k, hk⟩ := hto; omega
  have hp0 : 0 < t^2 := pow_pos (by omega) 2
  have hp1 : 0 < (t+1)^2 := pow_pos (by omega) 2
  have hma' : (m:ℤ)*(a:ℤ) = 2*((t:ℤ)+1)^2 - 1 := by
    have : (m:ℤ)*a + 1 = 2*((t:ℤ)+1)^2 := by exact_mod_cast (by omega : m*a + 1 = 2*(t+1)^2)
    linarith
  have hdiv' : (2*(m:ℤ)*((t:ℤ)+1)^2 - 4*(m:ℤ)*((t:ℤ)+1) + (m:ℤ) + 1) ∣ ((a:ℤ)-1)^2 := by
    have e : 2*(m:ℤ)*((t:ℤ)+1)^2 - 4*(m:ℤ)*((t:ℤ)+1) + (m:ℤ) + 1 = (m:ℤ)*(c:ℤ) + 1 := by
      have hc2 : (c:ℤ) = 2*(t:ℤ)^2 - 1 := by
        have : (c:ℤ) + 1 = 2*(t:ℤ)^2 := by exact_mod_cast (by omega : c + 1 = 2*t^2)
        linarith
      rw [hc2]; ring
    rw [e]; exact_mod_cast hdiv
  have hs := C.key (m:ℤ) ((t:ℤ)+1) (a:ℤ) (by exact_mod_cast hm) hma' hdiv'
  by_cases hm' : m ≤ 128
  · have h2 := of_decide_eq_true (C.allT_sound m (4*m) (C.allM_sound 129 C.allM_ok m (by omega) hm) t (by omega))
    have e1 : 2*((t+1)*(t+1)) - 1 = m*a := by rw [← pow_two]; omega
    have e2 : 2*(t*t) - 1 = c := by rw [← pow_two]; omega
    have hmpos : 0 < m := by omega
    have hdn : m*c+1 ∣ (a-1)*(a-1) := Int.natCast_dvd_natCast.mp (by
      rw [show (((a-1)*(a-1) : ℕ) : ℤ) = ((a:ℤ)-1)^2 by
        rw [Nat.cast_mul, (by omega : ((a - 1 : ℕ) : ℤ) = (a:ℤ) - 1), pow_two],
        show ((m*c+1 : ℕ) : ℤ) = (m:ℤ)*(c:ℤ)+1 by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]]
      exact_mod_cast hdiv)
    refine h2 ⟨?_, ?_, ?_⟩
    · rw [e1]; exact Nat.mul_mod_right m a
    · rw [e1, Nat.mul_div_cancel_left a hmpos]; exact ha
    · rw [e1, e2, Nat.mul_div_cancel_left a hmpos]; exact Nat.mod_eq_zero_of_dvd hdn
  · exact C.big (m:ℤ) ((t:ℤ)+1) (a:ℤ) (by omega) (by omega) hs (by omega) hma' hdiv'
