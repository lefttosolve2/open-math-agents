import OMAReductions.R_OeisA38107_conjecture_R1_H1_R1
import Mathlib

namespace OMA.P_OeisA38107_R1_H1_R1_H1

open OeisA38107

/-- Trial division by odd `d, d+2, ...`; `false` when fuel runs out (sound direction only). -/
def tdiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, d => if n < d*d then true else if n % d = 0 then false else tdiv n f (d+2)

def isPB (n : ℕ) : Bool := n == 2 || (decide (2 < n) && n % 2 == 1 && tdiv n n 3)

theorem tdiv_sound (n : ℕ) (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    ∀ f d, 3 ≤ d → d % 2 = 1 → (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) → tdiv n f d = true → n.Prime
  | 0, d, _, _, _, h => by simp [tdiv] at h
  | f+1, d, hd, hdo, hm, h => by
    unfold tdiv at h
    by_cases h1 : n < d*d
    · rw [Nat.prime_def_le_sqrt]
      refine ⟨hn, fun m h2 hle hdvd => hm m h2 ?_ hdvd⟩
      by_contra hc
      have hc' : d ≤ m := not_lt.mp hc
      have e1 : d*d ≤ m*m := Nat.mul_le_mul hc' hc'
      have e2 : m*m ≤ n := le_trans (Nat.mul_le_mul hle hle) (Nat.sqrt_le n)
      omega
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · rw [if_pos h2] at h; exact absurd h (by simp)
      · rw [if_neg h2] at h
        refine tdiv_sound n hn hodd f (d+2) (by omega) (by omega) (fun m hm2 hmd => ?_) h
        by_cases hlt : m < d
        · exact hm m hm2 hlt
        · intro hdv
          by_cases hmd' : m = d
          · subst hmd'; exact h2 (Nat.mod_eq_zero_of_dvd hdv)
          · have hm1 : m = d + 1 := by omega
            have : 2 ∣ n := (Nat.dvd_of_mod_eq_zero (by omega : m % 2 = 0)).trans hdv
            omega

theorem isPB_sound {n : ℕ} (h : isPB n = true) : n.Prime := by
  unfold isPB at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨h2, ho⟩, ht⟩
  · exact Nat.prime_two
  · refine tdiv_sound n (by omega) ho n 3 le_rfl rfl (fun m hm2 hm3 hdv => ?_) ht
    have : m = 2 := by omega
    subst this
    have := Nat.mod_eq_zero_of_dvd hdv
    omega

def cntR (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => cntR a k + if isPB (a+k) then 1 else 0

theorem cntR_le (b : ℕ) : ∀ k, Nat.count Nat.Prime b + cntR b k ≤ Nat.count Nat.Prime (b+k)
  | 0 => by simp [cntR]
  | k+1 => by
    have ih := cntR_le b k
    rw [← Nat.add_assoc, Nat.count_succ]
    simp only [cntR]
    by_cases hp : isPB (b+k) = true
    · rw [if_pos hp, if_pos (isPB_sound hp)]; omega
    · rw [if_neg hp]; split <;> omega

theorem a_eq (n : ℕ) : a n = Nat.count Nat.Prime (n^2) := by
  rw [a, Nat.primesBelow_card_eq_primeCounting']
  rfl

def Ls : List ℕ := [9, 11, 15, 18, 22, 25, 30, 34, 39, 44, 48, 54, 61, 66, 72, 78, 85, 92, 99, 105, 114, 122, 129, 137, 146, 154, 162, 172, 181, 191, 200, 210, 219, 228, 240, 251, 263, 274, 283, 295, 306, 319, 329, 342, 357, 367, 378, 393, 409, 421, 434, 445, 457, 474, 487, 503, 519, 532, 549, 564, 578, 594, 609, 624, 641, 654, 675, 690, 705, 722, 739, 757, 779, 793, 811, 834, 847, 867, 886, 906, 923, 939, 960, 982, 1000, 1018, 1038, 1058, 1077, 1100, 1121, 1142, 1163, 1185, 1208, 1229, 1252, 1274, 1294, 1315, 1336, 1357, 1381, 1400, 1423, 1447, 1471, 1498, 1523, 1547, 1572, 1594, 1617, 1646, 1667, 1686, 1715, 1743, 1766, 1796, 1821, 1848, 1877, 1900, 1924, 1948, 1976, 2004, 2032, 2057, 2088, 2118, 2141, 2163, 2190, 2223, 2248, 2281, 2310, 2334, 2366, 2392, 2426, 2456, 2489, 2515, 2547, 2580, 2607, 2637, 2672, 2702, 2729, 2757, 2788, 2818, 2851, 2883, 2915, 2951, 2980, 3010, 3043, 3076, 3107, 3145, 3178, 3211, 3241, 3274, 3302, 3338, 3377, 3407, 3436, 3476, 3512, 3551, 3585, 3625, 3656, 3695, 3731, 3765, 3795, 3834, 3868, 3908, 3945, 3986, 4018, 4052, 4089, 4127, 4164, 4203, 4236, 4271, 4313, 4352, 4396, 4436, 4480, 4515, 4551, 4589, 4627, 4669, 4707, 4743, 4781, 4821, 4857, 4899, 4942, 4978, 5022, 5065, 5106, 5152, 5191, 5229, 5274, 5318, 5356, 5397, 5442, 5483, 5522, 5570, 5611, 5652, 5698, 5743, 5792, 5835, 5882, 5926, 5968, 6018, 6059, 6101, 6147, 6186, 6232, 6275, 6320, 6365, 6414, 6454, 6495, 6542]
def Us : List ℕ := [111112, 90910, 66667, 55556, 45455, 40000, 33334, 29412, 25642, 22728, 20834, 18519, 16394, 15152, 13889, 12821, 11765, 10870, 10102, 9524, 8772, 8197, 7752, 7300, 6850, 6494, 6173, 5814, 5525, 5236, 5000, 4762, 4567, 4386, 4167, 3985, 3803, 3650, 3534, 3390, 3268, 3135, 3040, 2924, 2802, 2725, 2646, 2545, 2445, 2376, 2305, 2248, 2189, 2110, 2054, 1989, 1927, 1880, 1822, 1774, 1731, 1684, 1643, 1603, 1561, 1530, 1482, 1450, 1419, 1386, 1354, 1322, 1284, 1262, 1234, 1200, 1181, 1154, 1129, 1104, 1084, 1065, 1042, 1019, 1000, 983, 964, 946, 929, 910, 893, 876, 860, 844, 828, 814, 799, 785, 773, 761, 749, 737, 725, 715, 703, 692, 680, 668, 657, 647, 637, 628, 619, 608, 600, 594, 584, 574, 567, 557, 550, 542, 533, 527, 520, 514, 507, 500, 493, 487, 479, 473, 468, 463, 457, 450, 445, 439, 433, 429, 423, 419, 413, 408, 402, 398, 393, 388, 384, 380, 375, 371, 367, 363, 359, 355, 351, 347, 344, 339, 336, 333, 329, 326, 322, 318, 315, 312, 309, 306, 303, 300, 297, 294, 292, 288, 285, 282, 279, 276, 274, 271, 269, 266, 264, 261, 259, 256, 254, 251, 249, 247, 245, 243, 241, 238, 237, 235, 232, 230, 228, 226, 224, 222, 220, 218, 217, 215, 213, 211, 210, 208, 206, 205, 203, 201, 200, 198, 196, 195, 193, 192, 190, 189, 187, 186, 184, 183, 182, 180, 179, 177, 176, 175, 173, 172, 171, 169, 168, 167, 166, 164, 163, 162, 161, 160, 159, 158, 156, 155, 154]

def chk : Bool :=
  (List.range 251).all fun i =>
    decide (Ls.getD (i+1) 0 ≤ Ls.getD i 0 + cntR ((i+5)^2) (2*(i+5)+1))

set_option maxRecDepth 100000 in
theorem chk_true : chk = true := by decide +kernel


theorem Ls_le_a : ∀ i, i ≤ 251 → Ls.getD i 0 ≤ a (i+5)
  | 0, _ => by
    have h := cntR_le 0 25
    have : cntR 0 25 = 9 := by decide
    rw [a_eq]; simp only [Nat.count_zero, zero_add] at h
    show 9 ≤ Nat.count Nat.Prime ((0+5)^2)
    have e : (0+5)^2 = 25 := by norm_num
    rw [e]
    omega
  | i+1, hi => by
    have ih := Ls_le_a i (by omega)
    have hc := chk_true
    unfold chk at hc
    rw [List.all_eq_true] at hc
    have := hc i (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at this
    have h2 := cntR_le ((i+5)^2) (2*(i+5)+1)
    rw [a_eq] at ih ⊢
    have e : (i+5)^2 + (2*(i+5)+1) = (i+1+5)^2 := by ring
    rw [e] at h2
    omega

def chkU : Bool :=
  (List.range 251).all fun i => decide (10^6 ≤ Us.getD i 0 * Ls.getD i 0)

set_option maxRecDepth 100000 in
theorem chkU_true : chkU = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sumU : (∑ i ∈ Finset.range 251, Us.getD i 0) ≤ 915055 := by decide +kernel

theorem a_pos {n : ℕ} (hn : 2 ≤ n) : 0 < a n := by
  rw [a_eq]
  have h4 : 2 < n^2 := by nlinarith
  have := Nat.count_strict_mono (p := Nat.Prime) Nat.prime_two h4
  omega

theorem fin_part : (∑ n ∈ Finset.Ico 5 256, (1 : ℝ) / (a n : ℝ)) ≤ 915055 / 10^6 := by
  have hU := chkU_true
  unfold chkU at hU
  rw [List.all_eq_true] at hU
  rw [Finset.sum_Ico_eq_sum_range]
  calc (∑ i ∈ Finset.range (256 - 5), (1 : ℝ) / (a (5 + i) : ℝ))
      ≤ ∑ i ∈ Finset.range 251, ((Us.getD i 0 : ℕ) : ℝ) / 10^6 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        have h1 := hU i (List.mem_range.mpr hi)
        simp only [decide_eq_true_eq] at h1
        have h2 := Ls_le_a i (by omega)
        have hp : (0 : ℝ) < a (5 + i) := by exact_mod_cast a_pos (by omega)
        rw [div_le_div_iff₀ hp (by norm_num), one_mul, add_comm]
        have : (10^6 : ℕ) ≤ Us.getD i 0 * a (i+5) :=
          le_trans h1 (Nat.mul_le_mul_left _ h2)
        exact_mod_cast this
    _ = ((∑ i ∈ Finset.range 251, Us.getD i 0 : ℕ) : ℝ) / 10^6 := by
        rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ 915055 / 10^6 := by
        gcongr
        exact_mod_cast sumU


open Real in
theorem two_log_le {x : ℝ} (hx : 256 ≤ x) : 2 * log x ≤ (x - 1) * log 2 := by
  have h16 : log 16 = 4 * log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
  have hx0 : 0 < x := by linarith
  have hsplit : log x = log 16 + log (x / 16) := by
    rw [Real.log_div hx0.ne' (by norm_num)]; ring
  have hle := Real.log_le_sub_one_of_pos (show 0 < x / 16 by positivity)
  have hl2 := Real.log_two_gt_d9
  nlinarith

open Real in
theorem a_tail {n : ℕ} (hn : 256 ≤ n) :
    (1 : ℝ) / (a n : ℝ) ≤ (2 / log 2) * log n / ((n : ℝ) * ((n : ℝ) - 1)) := by
  set m := n^2 - 1 with hm
  have hm1 : m + 1 = n^2 := by
    have : 1 ≤ n^2 := by nlinarith
    omega
  have ha : a n = Nat.primeCounting m := by
    rw [a_eq, ← hm1]; rfl
  have hpi := Chebyshev.pi_ge m
  have hnr : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hmr : (m : ℝ) = (n : ℝ)^2 - 1 := by
    have : ((m + 1 : ℕ) : ℝ) = ((n^2 : ℕ) : ℝ) := by rw [hm1]
    push_cast at this; linarith
  have hlogn : 0 < log (n : ℝ) := Real.log_pos (by linarith)
  have hm1r : (m : ℝ) + 1 = (n : ℝ)^2 := by rw [hmr]; ring
  have hlog2n : log ((m : ℝ) + 1) = 2 * log n := by rw [hm1r, Real.log_pow]; norm_num
  have hmgt : (1 : ℝ) < m := by rw [hmr]; nlinarith
  have hlogm : 0 < log (m : ℝ) := Real.log_pos hmgt
  have hlogm_le : log (m : ℝ) ≤ 2 * log n := by
    rw [← hlog2n]; exact Real.log_le_log (by linarith) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hl2p : 0 < log (2:ℝ) := by linarith
  have hkey := two_log_le hnr
  -- numerator lower bound
  have hnum : log 2 * ((n : ℝ) * ((n : ℝ) - 1)) ≤ (m : ℝ) * log 2 - log ((m : ℝ) + 1) := by
    rw [hlog2n, hmr]; nlinarith
  have hnn : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hnum_pos : 0 < (m : ℝ) * log 2 - log ((m : ℝ) + 1) := lt_of_lt_of_le (by positivity) hnum
  have hpi2 : log 2 * ((n : ℝ) * ((n : ℝ) - 1)) / (2 * log n) ≤ (a n : ℝ) := by
    rw [ha]
    calc log 2 * ((n : ℝ) * ((n : ℝ) - 1)) / (2 * log n)
        ≤ ((m : ℝ) * log 2 - log ((m : ℝ) + 1)) / (2 * log n) := by gcongr
      _ ≤ ((m : ℝ) * log 2 - log ((m : ℝ) + 1)) / log m := by
          apply div_le_div_of_nonneg_left hnum_pos.le hlogm hlogm_le
      _ ≤ _ := hpi
  have hlow : 0 < log 2 * ((n : ℝ) * ((n : ℝ) - 1)) / (2 * log n) := by positivity
  calc (1 : ℝ) / (a n : ℝ) ≤ 1 / (log 2 * ((n : ℝ) * ((n : ℝ) - 1)) / (2 * log n)) :=
        one_div_le_one_div_of_le hlow hpi2
    _ = (2 / log 2) * log n / ((n : ℝ) * ((n : ℝ) - 1)) := by
        field_simp

open Real in
noncomputable def G (n : ℕ) : ℝ := (2 / log 2) * (log n + 1) / ((n : ℝ) - 1)

open Real in
theorem G_step {n : ℕ} (hn : 256 ≤ n) :
    (2 / log 2) * log n / ((n : ℝ) * ((n : ℝ) - 1)) ≤ G n - G (n+1) := by
  have hnr : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set L := log (n : ℝ)
  set L' := log ((n : ℝ) + 1)
  have hD : L' - L ≤ 1 / n := by
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ) + 1) / n by positivity)
    rw [Real.log_div (by positivity) hn0.ne'] at h
    have : ((n:ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith
  have hD0 : 0 ≤ L' - L := by
    have := Real.log_le_log hn0 (show (n:ℝ) ≤ n + 1 by linarith); linarith
  have hnD : (n : ℝ) * (L' - L) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hD hn0.le
    rwa [mul_one_div_cancel hn0.ne'] at this
  have hc : 0 < 2 / log 2 := by have := Real.log_two_gt_d9; positivity
  have hinner : L ≤ (L + 1) * n - ((n : ℝ) - 1) * (L' + 1) := by nlinarith
  unfold G
  have e : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
  rw [e]
  have e2 : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
  rw [e2]
  rw [show (2 / log 2) * (L + 1) / ((n:ℝ) - 1) - (2 / log 2) * (L' + 1) / n
      = (2 / log 2) * (((L + 1) * n - ((n:ℝ) - 1) * (L' + 1)) / ((n : ℝ) * ((n : ℝ) - 1))) by
        field_simp]
  rw [mul_div_assoc]
  gcongr

theorem G_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ G n := by
  unfold G
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have := Real.log_two_gt_d9
  have : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have : (0:ℝ) < (n:ℝ) - 1 := by linarith
  positivity

theorem tail_sum : ∀ r, 256 ≤ r →
    (∑ n ∈ Finset.Ico 256 r, (1 : ℝ) / (a n : ℝ)) ≤ G 256 - G r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    rw [Finset.sum_Ico_succ_top hr]
    have := le_trans (a_tail hr) (G_step hr)
    linarith

theorem G256 : G 256 ≤ 7407 / 100000 := by
  unfold G
  have h8 : Real.log ((256 : ℕ) : ℝ) = 8 * Real.log 2 := by
    rw [show ((256 : ℕ) : ℝ) = 2^8 by norm_num, Real.log_pow]; norm_num
  rw [h8]
  have hl := Real.log_two_gt_d9
  have hp : 0 < Real.log 2 := by linarith
  rw [div_le_iff₀ (by norm_num), div_mul_eq_mul_div, div_le_iff₀ hp]
  norm_num
  all_goals nlinarith

theorem H1' : ∀ r : ℕ, (∑ i ∈ Finset.range r, (1 : ℝ) / (a i : ℝ))
    - (∑ i ∈ Finset.range 5, (1 : ℝ) / (a i : ℝ)) < 1 := by
  intro r
  have hnn : ∀ i, (0 : ℝ) ≤ 1 / (a i : ℝ) := fun i => by positivity
  rcases le_or_gt r 5 with hr | hr
  · have : (∑ i ∈ Finset.range r, (1 : ℝ) / (a i : ℝ)) ≤ ∑ i ∈ Finset.range 5, (1 : ℝ) / (a i : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) (fun i _ _ => hnn i)
    linarith
  · rw [← Finset.sum_Ico_eq_sub _ hr.le]
    set R := max r 256
    have h1 : (∑ i ∈ Finset.Ico 5 r, (1 : ℝ) / (a i : ℝ)) ≤ ∑ i ∈ Finset.Ico 5 R, (1 : ℝ) / (a i : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (le_max_left _ _))
        (fun i _ _ => hnn i)
    have h2 := Finset.sum_Ico_consecutive (fun i => (1 : ℝ) / (a i : ℝ))
      (show 5 ≤ 256 by norm_num) (le_max_right r 256)
    have h3 := tail_sum R (le_max_right _ _)
    have h4 := G_nonneg (show 2 ≤ R by omega)
    have h5 := fin_part
    have h6 := G256
    linarith

end OMA.P_OeisA38107_R1_H1_R1_H1

theorem OMA.solution : OMA.R_OeisA38107_conjecture_R1_H1_R1.H1 :=
  OMA.P_OeisA38107_R1_H1_R1_H1.H1'
