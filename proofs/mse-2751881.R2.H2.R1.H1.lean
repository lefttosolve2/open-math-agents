import OMAReductions.R_mse_2751881_R2_H2_R1
import Mathlib


/-! Each `n ≤ 10002700` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mse_2751881_R2_H2_R1.H1 := by
  intro n h0 h1 h2 hN
  interval_cases n
  · omega
  · omega
  · omega
  · exact ⟨-28, 8, -230, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-340, -43, -8, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-19, 29, -281, -25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-328, -61, -22, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-16, -34, -304, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-52, -19, -168, -21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-322, 32, -28, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-73, 122, -145, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-286, -28, -46, -18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-22, -223, -220, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-256, 26, -58, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -4, -131, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-331, 5, -21, -39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-334, -13, -16, -35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 2, -230, -16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-313, -40, -33, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-340, -34, -2, -26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-250, -37, -60, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -7, -131, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -10, -131, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-304, -10, -38, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-148, 11, -96, -15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -1, -131, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-316, 65, -32, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-16, -4, -304, -26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-289, -4, -45, -24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-337, 95, -31, -49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-253, -10, -59, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-7, -7, -459, -31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-73, 74, -143, -12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-94, -52, -124, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-304, -115, -34, -17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -13, -131, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-64, 53, -152, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-337, -73, -11, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-58, 59, -160, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-13, -43, -337, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-19, 86, -283, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-103, -49, -115, -39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-319, -16, -29, -26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-37, -67, -199, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-256, 23, -58, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-7, -49, -459, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 23, -230, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-136, -16, -100, -42, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-337, -52, -13, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-46, -76, -176, -22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-58, -13, -158, -45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-256, 20, -58, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-256, 17, -58, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-16, 98, -308, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-19, 80, -281, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -1, -131, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-292, 41, -44, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-337, -43, -5, -35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-118, 23, -110, -17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-337, 41, -15, -15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-145, -46, -97, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-289, -31, -43, -41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-289, 74, -47, -22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-55, -19, -163, -27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-298, 41, -42, -23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-256, 14, -58, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-100, -19, -120, -15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-7, 29, -463, -25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-58, 95, -162, -13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-115, -49, -111, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-148, 35, -96, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-286, -64, -46, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-337, 38, -15, -16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-322, 56, -28, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -4, -131, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-25, -13, -243, -19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-289, -40, -45, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-319, -13, -29, -29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -16, -131, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-154, 50, -94, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-262, 47, -56, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-265, 29, -55, -17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-76, -73, -138, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-64, 20, -152, -18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-37, -10, -199, -38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-370, 212, 0, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-340, 53, -10, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-256, 2, -58, -22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-142, -7, -98, -41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-37, 29, -203, -39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-298, 125, -44, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -1, -131, -13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-46, -79, -176, -21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-25, -49, -243, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 5, -230, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-292, 32, -44, -12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-22, 65, -262, -17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-25, -25, -243, -13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-16, -37, -304, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-337, 65, -19, -27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-49, -64, -173, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-247, -49, -61, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-322, -139, -20, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-253, -13, -59, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-325, -52, -25, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -7, -131, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-46, 59, -180, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 2, -230, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-256, 11, -58, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-145, -49, -97, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-103, 50, -119, -16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-34, -22, -208, -20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -10, -131, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -13, -131, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-256, 29, -58, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-337, 35, -15, -17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-7, 80, -463, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-271, 71, -53, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-340, 11, -10, -27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 20, -230, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-43, 68, -187, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-58, 8, -160, -36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-259, 44, -57, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-103, -25, -117, -35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-103, 44, -119, -18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-22, 104, -264, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -16, -131, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-22, 62, -262, -18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-25, -28, -243, -12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-325, -19, -25, -19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-328, 35, -24, -19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-25, 53, -247, -27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-106, -67, -116, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -1, -131, -15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-253, -16, -59, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-25, -31, -243, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-25, -34, -243, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-139, -13, -99, -39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-52, -31, -166, -37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-100, -4, -120, -34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-289, -16, -45, -12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-253, -19, -59, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-253, -22, -59, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-148, 32, -96, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-286, -31, -46, -17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-352, 158, -8, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-22, -139, -250, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-268, 68, -54, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-316, 23, -32, -21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-253, -7, -59, -13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 17, -230, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-292, 26, -44, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-25, -10, -243, -22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-37, 71, -201, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-325, 86, -27, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-253, -25, -59, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-13, -52, -337, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 14, -230, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 11, -230, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-55, 71, -165, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-250, -43, -60, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-307, 65, -37, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-55, 80, -165, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-265, 17, -55, -23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-334, -25, -16, -25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-70, -76, -144, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-43, -52, -185, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-334, 56, -18, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-160, 41, -92, -23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -19, -131, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-40, -13, -192, -19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 8, -230, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-331, 56, -21, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-13, 95, -343, -13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-148, 29, -96, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-115, -61, -111, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-256, 5, -58, -13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-250, -40, -60, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-295, 56, -43, -12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 20, -230, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-346, 11, 0, -69, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-148, 26, -96, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-148, 23, -96, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-22, 92, -262, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-340, -79, -2, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 2, -230, -12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-22, 11, -260, -23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-73, -13, -141, -35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-40, -49, -192, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-49, 83, -175, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-337, 62, -19, -28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-43, -19, -185, -19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-25, -40, -243, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-202, -64, -76, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-334, -43, -10, -39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-148, 20, -96, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-289, -40, -45, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-118, -106, -108, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-253, -28, -59, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-256, 8, -58, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-31, 50, -221, -24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-145, -19, -97, -15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-340, -25, -6, -23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-289, -7, -45, -19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-31, -16, -217, -36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-334, -76, -16, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-259, 8, -57, -20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-82, 62, -134, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-40, -19, -190, -43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-322, 8, -28, -30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-313, -4, -33, -36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-25, 191, -267, -15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-307, -88, -35, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-289, -19, -45, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 5, -230, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-31, 5, -219, -35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -106, -129, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-340, -70, -6, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-64, -115, -142, -33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-289, 107, -47, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-22, 35, -260, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-19, -7, -279, -19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-40, -115, -188, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-40, -28, -192, -12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-121, 68, -109, -12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-67, -115, -145, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-313, -52, -33, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-328, 68, -24, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-283, -70, -47, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-97, -25, -121, -33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-40, -31, -192, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -7, -131, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-79, 38, -139, -40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-265, 59, -55, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-304, -13, -38, -13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -1, -131, -19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-55, 128, -175, -32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-334, -118, -10, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-16, -43, -304, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-337, -85, -11, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-334, 71, -24, -33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-34, -16, -208, -24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-292, 23, -44, -15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-328, 92, -26, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-289, -22, -45, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-340, -46, -8, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-289, -10, -45, -16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-256, 26, -58, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-52, 89, -170, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-109, 17, -115, -21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-52, -61, -168, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 2, -230, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 17, -230, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-43, 65, -187, -15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-259, 44, -57, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-16, -40, -304, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-286, -43, -46, -13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-307, -79, -33, -27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-55, -28, -163, -22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-10, -58, -384, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -22, -131, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-331, 95, -23, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -10, -131, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-142, -28, -98, -20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-19, -10, -279, -16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-289, -31, -45, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -4, -131, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-19, -1, -279, -51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-100, -49, -120, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -13, -131, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -16, -131, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-76, -64, -136, -28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-100, -25, -120, -13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-259, 5, -57, -25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-106, -61, -116, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-25, -1, -243, -71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-43, -58, -185, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-22, 26, -260, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-34, 71, -210, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-148, 38, -96, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-94, -19, -124, -17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-31, 257, -261, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-295, 50, -43, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 14, -230, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-328, -121, -18, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-334, -136, 0, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-292, 53, -44, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-64, 56, -152, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-22, 137, -268, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-253, -31, -59, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 11, -230, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-28, 8, -230, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-307, -94, -35, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-16, -118, -298, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-340, -49, -8, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-85, -1, -131, -21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-343, 74, -7, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-340, 50, -10, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-40, -73, -190, -17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-118, 20, -110, -18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-322, 23, -28, -17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-55, -67, -163, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨-16, 17, -314, -75, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
