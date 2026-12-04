import OMAStatements.S_mo_346706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_346706.main := by
  intro v e f c d p q r hv h1 h2 h3 h4
  have key : e * (2*p*r - d*(p*r-q*r+2*q)) = 0 := by
    linear_combination (d*p*r) * h1 - (p*r) * h2 + (2*d - d*r) * h3 + (d*p) * h4
  by_cases hd : d = 0
  · have he : e = 0 := by
      have h2e : 2 * e = 0 := by rw [← h2, hd, zero_mul]
      linarith
    have hpf : p * f = 0 := by rw [h3, he, mul_zero]
    rw [hd, zero_mul]
    rcases mul_eq_zero.mp hpf with hp | hf
    · rw [hp]; ring
    · have hc : c = v := by linarith
      have hrc : r * c = 0 := by rw [h4, hf, mul_zero]
      have hr : r = 0 := by
        rcases mul_eq_zero.mp hrc with hr | hc0
        · exact hr
        · exfalso; linarith
      rw [hr]; ring
  · have he : e ≠ 0 := by
      intro he
      have hdv : d * v = 0 := by rw [h2, he, mul_zero]
      rcases mul_eq_zero.mp hdv with h | h
      · exact hd h
      · linarith
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h he
    · linear_combination h
