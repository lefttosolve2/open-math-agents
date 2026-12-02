import OMAReductions.R_oeis_a247034_R1
import Mathlib

open OMA.S_oeis_a247034


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a247034_R1.H1 := by
  intro n  hN
  interval_cases n
  · exact ⟨1, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨3, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨10, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨5, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨9, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨7, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨15, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨32, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨132, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨11, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨21, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨13, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨44, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨70, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨52, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨17, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨25, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨19, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨38, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨33, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨198, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨23, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨35, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨46, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨39, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨76, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨234, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨29, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨220, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨31, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨224, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨62, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨51, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨136, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨260, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨37, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨57, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨55, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨74, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
  · exact ⟨41, by norm_num, by simp only [count, abundancy, ArithmeticFunction.sigma_one_apply]; decide +kernel⟩
