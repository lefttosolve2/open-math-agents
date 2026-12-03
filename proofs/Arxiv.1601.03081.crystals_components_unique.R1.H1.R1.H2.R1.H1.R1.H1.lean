import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace C

def chk (m t : ℕ) : Bool :=
  !(decide (21 ≤ m) && decide ((2*t^2+4*t+1) % m = 0) && decide (3*m ≤ 2*t^2+4*t+1) &&
    decide (((2*t^2+4*t+1)/m - 1)^2 % (2*m*t^2 - m + 1) = 0))

lemma fin_all : (List.range 38).all (fun m => (List.range 148).all (fun t => chk m t)) = true := by
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem core_int (M T A C : ℤ) (hM21 : 21 ≤ M) (hT2 : 2 ≤ T) (hA3 : 3 ≤ A) (hAC : A + 1 ≤ C)
    (hC : C = 2*T^2 - 1) (hMA : M*A = 2*T^2 + 4*T + 1)
    (hdiv : (M*C + 1) ∣ (A-1)^2) : T < 4*(M-1) ∧ M ≤ 37 := by
  have hM0 : (0:ℤ) ≤ M := by linarith
  have hT0 : (0:ℤ) ≤ T := by linarith
  rw [show M*C + 1 = 2*M*T^2 - M + 1 by rw [hC]; ring] at hdiv
  have hXpos : 0 < 2*M*T^2 - M + 1 := by nlinarith [mul_nonneg hM0 (sq_nonneg T)]
  have hY : M^2*(A-1) = (2*M*T^2 - M + 1) + (4*M*T - (M-1)^2) := by linear_combination M * hMA
  have hdY : (2*M*T^2 - M + 1) ∣ (4*M*T - (M-1)^2)^2 := by
    rw [show (4*M*T - (M-1)^2)^2 = M^4*(A-1)^2 - (2*M*T^2 - M + 1)*(2*M^2*(A-1) - (2*M*T^2 - M + 1)) by
      have : 4*M*T - (M-1)^2 = M^2*(A-1) - (2*M*T^2 - M + 1) := by linarith
      rw [this]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hdiv _) (dvd_mul_right _ _)
  obtain ⟨w, hw⟩ : (2*M*T^2 - M + 1) ∣ (M-1)*(8*M*(M-1)*T - 8*M - (M-1)^3) := by
    rw [show (M-1)*(8*M*(M-1)*T - 8*M - (M-1)^3) = 8*M*(2*M*T^2 - M + 1) - (4*M*T - (M-1)^2)^2 by ring]
    exact dvd_sub (dvd_mul_left _ _) hdY
  have hw1 : w + 1 = M * ((M-1)*(8*(M-1)*T - 8) - (M-2)*((M-1)^2+1) - (2*T^2-1)*w) := by
    linear_combination (-1 : ℤ) * hw
  have hTlt : T < 4*(M-1) := by
    by_contra hcon
    have hM1pos : (0:ℤ) < M - 1 := by linarith
    rcases le_or_gt 1 ((M-1)*(8*(M-1)*T - 8) - (M-2)*((M-1)^2+1) - (2*T^2-1)*w) with h1 | h0
    · have hwge : M - 1 ≤ w := by linarith [mul_le_mul_of_nonneg_left h1 hM0]
      have h3 : (M-1)*(2*M*T^2 - M + 1) ≤ (M-1)*(8*M*(M-1)*T - 8*M - (M-1)^3) := by
        rw [hw]; linarith [mul_le_mul_of_nonneg_left hwge hXpos.le]
      have hZX := le_of_mul_le_mul_left h3 hM1pos
      nlinarith [mul_nonneg (mul_nonneg hM0 hT0) (sub_nonneg.2 (not_lt.mp hcon)), (by positivity : (0:ℤ) < (M-1)^3)]
    · have hwle : w ≤ -1 := by
        linarith [mul_le_mul_of_nonneg_left (by linarith : (M-1)*(8*(M-1)*T - 8) - (M-2)*((M-1)^2+1) - (2*T^2-1)*w ≤ 0) hM0]
      have h2 := mul_le_mul_of_nonneg_left hwle hXpos.le
      have hZneg : 8*M*(M-1)*T - 8*M - (M-1)^3 < 0 := by
        by_contra hz; linarith [mul_nonneg hM1pos.le (not_lt.mp hz)]
      nlinarith [mul_nonneg (mul_nonneg hM0 hM1pos.le) (sub_nonneg.2 (not_lt.mp hcon)),
        mul_le_mul_of_nonneg_right (by nlinarith : (400:ℤ) ≤ (M-1)^2) (by linarith : (0:ℤ) ≤ 31*M+1)]
  refine ⟨hTlt, ?_⟩
  by_contra hcon
  have hM38 : 38 ≤ M := by omega
  have hN : M*(A-1) = 2*T^2+4*T+1-M := by linear_combination hMA
  have hNpos : 0 < 2*T^2+4*T+1-M := by rw [← hN]; exact mul_pos (by linarith) (by linarith)
  have h1 : M^2 * (2*M*T^2 - M + 1) ≤ (2*T^2+4*T+1-M)^2 := by
    rw [← hN, mul_pow]; exact mul_le_mul_of_nonneg_left (Int.le_of_dvd (by positivity) hdiv) (sq_nonneg M)
  have h2 : (2*T^2+4*T+1-M)^2 ≤ (2*T*(T+2))^2 := by apply pow_le_pow_left₀ hNpos.le; nlinarith
  have h3' : (2*T*(T+2))^2 ≤ 4*T^2*(4*M-3)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ T+2) (by linarith : T+2 ≤ 4*M-3) 2)
      (by positivity : (0:ℤ) ≤ 4*T^2)]
  have h4 : M^3*(2*T^2-1) ≤ M^2 * (2*M*T^2 - M + 1) := by
    have : M^2 * (2*M*T^2 - M + 1) - M^3*(2*T^2-1) = M^2 := by ring
    linarith [sq_nonneg M]
  have h7 : 7*M^3*T^2 ≤ 4*(M^3*(2*T^2-1)) := by
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 7*T^2 ≤ 4*(2*T^2-1)) (by positivity : (0:ℤ) ≤ M^3)]
  have key : 7*M^3*T^2 ≤ 16*T^2*(4*M-3)^2 := by linarith
  have h6 : 16*(4*M-3)^2 < 7*M^3 := by nlinarith [mul_le_mul_of_nonneg_right hM38 (sq_nonneg M)]
  nlinarith [mul_pos (sub_pos.2 h6) (by positivity : 0 < T^2)]

end C

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro a c m p t hac hm _ _ _ ha hc _ _ hct hmat _ _ hdiv _ _ _
  have ht2 : 2 ≤ t := by by_contra h; have : t ≤ 1 := by omega; interval_cases t <;> omega
  have hC : (c : ℤ) = 2*(t:ℤ)^2 - 1 := by
    have : ((c+1 : ℕ) : ℤ) = ((2*t^2 : ℕ) : ℤ) := by rw [hct]
    push_cast at this; linarith
  have hMA : (m : ℤ)*(a : ℤ) = 2*(t:ℤ)^2 + 4*(t:ℤ) + 1 := by
    have : ((m*a+1 : ℕ) : ℤ) = ((2*(t+1)^2 : ℕ) : ℤ) := by rw [hmat]
    push_cast at this; linarith
  obtain ⟨hT, hM⟩ := C.core_int (m:ℤ) (t:ℤ) (a:ℤ) (c:ℤ) (by exact_mod_cast hm)
    (by exact_mod_cast ht2) (by exact_mod_cast ha) (by exact_mod_cast hac) hC hMA hdiv
  have hnat : m * a = 2*t^2+4*t+1 := by nlinarith
  have h2 := (List.all_eq_true.mp ((List.all_eq_true.mp C.fin_all) m (List.mem_range.mpr (by omega)))) t (List.mem_range.mpr (by omega))
  simp only [C.chk, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h2
  rcases h2 with ((h2 | h2) | h2) | h2
  · exact h2 hm
  · exact h2 (Nat.mod_eq_zero_of_dvd ⟨a, hnat.symm⟩)
  · exact h2 (by rw [← hnat]; nlinarith)
  · apply h2
    rw [show (2*t^2+4*t+1)/m = a by rw [← hnat]; exact Nat.mul_div_cancel_left a (by omega)]
    have hle : m ≤ 2*m*t^2 := by nlinarith [Nat.pos_of_ne_zero (by omega : t ≠ 0)]
    exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp (by
      rw [show ((2*m*t^2 - m + 1 : ℕ) : ℤ) = (m:ℤ)*(c:ℤ) + 1 by rw [hC]; push_cast [Nat.cast_sub hle]; ring,
        show (((a-1)^2 : ℕ) : ℤ) = ((a:ℤ)-1)^2 by push_cast [Nat.cast_sub (by omega : 1 ≤ a)]; ring]
      exact hdiv))
