import OMAReductions.R_OeisA7918_conjecture2_R1_H2_R1
import Mathlib

/-! For each prime `p ≤ 3000` the next prime `q` satisfies `q - p < (0.6931471803·k)^2 < (log p)^2`
where `2^k ≤ p`. -/

theorem OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg (k p : ℕ) (hk : 1 ≤ k) (h : 2 ^ k ≤ p) :
    (k : ℝ) * 0.6931471803 < Real.log p := by
  have h2 := Real.log_two_gt_d9
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have h3 : Real.log ((2 : ℝ) ^ k) ≤ Real.log p := Real.log_le_log hp (by exact_mod_cast h)
  rw [Real.log_pow] at h3
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA7918_conjecture2_R1_H2_R1.H1 := by
  intro p h0 h1 h2 hN
  interval_cases p
  · refine ⟨13, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 3 11 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨17, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 3 13 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨19, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 4 17 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨23, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 4 19 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨29, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 4 23 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨31, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 4 29 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨37, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 4 31 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨41, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 5 37 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨43, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 5 41 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨47, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 5 43 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨53, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 5 47 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨59, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 5 53 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨61, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 5 59 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨67, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 5 61 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨71, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 6 67 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨73, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 6 71 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨79, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 6 73 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨83, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 6 79 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨89, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 6 83 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨97, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 6 89 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨101, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 6 97 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨103, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 6 101 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨107, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 6 103 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨109, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 6 107 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨113, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 6 109 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨127, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 6 113 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨131, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 6 127 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨137, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 131 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨139, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 137 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨149, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 139 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨151, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 149 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨157, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 151 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨163, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 157 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨167, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 163 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨173, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 167 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨179, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 173 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨181, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 179 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨191, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 181 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨193, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 191 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨197, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 193 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨199, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 197 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨211, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 199 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨223, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 211 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨227, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 223 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨229, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 227 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨233, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 229 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨239, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 233 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨241, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 239 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨251, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 241 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨257, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 7 251 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨263, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 257 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨269, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 263 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨271, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 269 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨277, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 271 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨281, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 277 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨283, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 281 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨293, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 283 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨307, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 293 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨311, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 307 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨313, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 311 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨317, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 313 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 317 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨337, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 331 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨347, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 337 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨349, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 347 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨353, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 349 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨359, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 353 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨367, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 359 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨373, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 367 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨379, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 373 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨383, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 379 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨389, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 383 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨397, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 389 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨401, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 397 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨409, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 401 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨419, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 409 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨421, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 419 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨431, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 421 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨433, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 431 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨439, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 433 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨443, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 439 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨449, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 443 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨457, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 449 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨461, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 457 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨463, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 461 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨467, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 463 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨479, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 467 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨487, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 479 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨491, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 487 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨499, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 491 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨503, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 499 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨509, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 503 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨521, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 8 509 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨523, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 521 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨541, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 523 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨547, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 541 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨557, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 547 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨563, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 557 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨569, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 563 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨571, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 569 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨577, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 571 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨587, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 577 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨593, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 587 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨599, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 593 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨601, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 599 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨607, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 601 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨613, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 607 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨617, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 613 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨619, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 617 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨631, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 619 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨641, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 631 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨643, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 641 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨647, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 643 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨653, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 647 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨659, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 653 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨661, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 659 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨673, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 661 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨677, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 673 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨683, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 677 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨691, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 683 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨701, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 691 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨709, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 701 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨719, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 709 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨727, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 719 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨733, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 727 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨739, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 733 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨743, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 739 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨751, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 743 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨757, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 751 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨761, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 757 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨769, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 761 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨773, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 769 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨787, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 773 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨797, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 787 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨809, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 797 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨811, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 809 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨821, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 811 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨823, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 821 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨827, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 823 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨829, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 827 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨839, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 829 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨853, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 839 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨857, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 853 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨859, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 857 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨863, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 859 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨877, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 863 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨881, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 877 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨883, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 881 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨887, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 883 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨907, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 887 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨911, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 907 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨919, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 911 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨929, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 919 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨937, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 929 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨941, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 937 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨947, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 941 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨953, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 947 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨967, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 953 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨971, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 967 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨977, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 971 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨983, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 977 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨991, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 983 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨997, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 991 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1009, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 997 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1013, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 1009 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1019, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 1013 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1021, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 1019 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1031, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 9 1021 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1033, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1031 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1039, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1033 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1049, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1039 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1051, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1049 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1061, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1051 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1063, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1061 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1069, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1063 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1087, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1069 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1091, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1087 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1093, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1091 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1097, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1093 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1103, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1097 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1109, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1103 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1117, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1109 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1123, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1117 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1129, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1123 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1151, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1129 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1153, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1151 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1163, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1153 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1171, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1163 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1181, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1171 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1187, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1181 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1193, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1187 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1201, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1193 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1213, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1201 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1217, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1213 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1223, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1217 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1229, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1223 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1231, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1229 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1237, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1231 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1249, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1237 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1259, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1249 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1277, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1259 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1279, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1277 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1283, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1279 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1289, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1283 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1291, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1289 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1297, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1291 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1301, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1297 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1303, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1301 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1307, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1303 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1319, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1307 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1321, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1319 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1327, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1321 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1361, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1327 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1367, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1361 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1373, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1367 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1381, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1373 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1399, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1381 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1409, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1399 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1423, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1409 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1427, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1423 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1429, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1427 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1433, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1429 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1439, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1433 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1447, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1439 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1451, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1447 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1453, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1451 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1459, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1453 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1471, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1459 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1481, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1471 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1483, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1481 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1487, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1483 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1489, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1487 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1493, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1489 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1499, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1493 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1511, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1499 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1523, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1511 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1531, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1523 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1543, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1531 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1549, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1543 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1553, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1549 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1559, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1553 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1567, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1559 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1571, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1567 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1579, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1571 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1583, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1579 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1597, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1583 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1601, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1597 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1607, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1601 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1609, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1607 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1613, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1609 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1619, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1613 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1621, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1619 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1627, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1621 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1637, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1627 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1657, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1637 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1663, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1657 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1667, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1663 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1669, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1667 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1693, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1669 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1697, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1693 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1699, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1697 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1709, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1699 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1721, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1709 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1723, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1721 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1733, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1723 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1741, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1733 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1747, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1741 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1753, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1747 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1759, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1753 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1777, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1759 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1783, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1777 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1787, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1783 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1789, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1787 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1801, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1789 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1811, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1801 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1823, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1811 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1831, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1823 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1847, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1831 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1861, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1847 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1867, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1861 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1871, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1867 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1873, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1871 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1877, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1873 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1879, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1877 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1889, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1879 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1901, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1889 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1907, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1901 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1913, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1907 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1931, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1913 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1933, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1931 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1949, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1933 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1951, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1949 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨1973, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1951 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1979, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1973 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1987, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1979 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1993, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1987 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1997, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1993 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1999, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1997 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2003, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 1999 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2011, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 2003 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2017, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 2011 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2027, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 2017 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2029, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 2027 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2039, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 2029 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2053, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 10 2039 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2063, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2053 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2069, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2063 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2081, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2069 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2083, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2081 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2087, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2083 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2089, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2087 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2099, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2089 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2111, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2099 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2113, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2111 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2129, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2113 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2131, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2129 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2137, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2131 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2141, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2137 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2143, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2141 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2153, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2143 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2161, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2153 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2179, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2161 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2203, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2179 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2207, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2203 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2213, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2207 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2221, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2213 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2237, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2221 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2239, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2237 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2243, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2239 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2251, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2243 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2267, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2251 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2269, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2267 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2273, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2269 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2281, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2273 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2287, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2281 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2293, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2287 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2297, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2293 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2309, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2297 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2311, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2309 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2333, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2311 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2339, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2333 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2341, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2339 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2347, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2341 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2351, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2347 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2357, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2351 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2371, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2357 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2377, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2371 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2381, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2377 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2383, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2381 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2389, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2383 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2393, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2389 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2399, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2393 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2411, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2399 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2417, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2411 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2423, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2417 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2437, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2423 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2441, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2437 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2447, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2441 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2459, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2447 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2467, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2459 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2473, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2467 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2477, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2473 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2503, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2477 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2521, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2503 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2531, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2521 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2539, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2531 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2543, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2539 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2549, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2543 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2551, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2549 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2557, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2551 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2579, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2557 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2591, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2579 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2593, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2591 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2609, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2593 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2617, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2609 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2621, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2617 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2633, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2621 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2647, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2633 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2657, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2647 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2659, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2657 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2663, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2659 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2671, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2663 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2677, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2671 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2683, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2677 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2687, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2683 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2689, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2687 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2693, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2689 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2699, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2693 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2707, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2699 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2711, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2707 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2713, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2711 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2719, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2713 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2729, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2719 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2731, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2729 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2741, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2731 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2749, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2741 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2753, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2749 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2767, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2753 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2777, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2767 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2789, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2777 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2791, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2789 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2797, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2791 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2801, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2797 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2803, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2801 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2819, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2803 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2833, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2819 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2837, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2833 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2843, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2837 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2851, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2843 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2857, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2851 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2861, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2857 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2879, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2861 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2887, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2879 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2897, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2887 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2903, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2897 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2909, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2903 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2917, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2909 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2927, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2917 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2939, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2927 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2953, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2939 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2957, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2953 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2963, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2957 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2969, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2963 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2971, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2969 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · refine ⟨2999, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2971 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨3001, by norm_num, by norm_num, ?_⟩
    have h := OMA.R_OeisA7918_conjecture2_R1_H2_R1.lg 11 2999 (by norm_num) (by norm_num)
    push_cast at h ⊢
    nlinarith [mul_self_lt_mul_self (by norm_num) h]
  · exfalso; norm_num at h0
