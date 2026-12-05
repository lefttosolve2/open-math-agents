import OMAStatements.S_mo_281057
import Mathlib
open OMA.S_mo_281057
theorem OMA.solution : type_of% @OMA.S_mo_281057.main := by
  intro Z _ H ⟨x, ⟨i, hi⟩⟩ ⟨y, ⟨j, hj⟩⟩ a b ha hb hab
  simp only [K]
  let s := a*j+b*i
  have hs : 0 < s := by
    dsimp [s]
    rcases lt_or_ge 0 a with ha' | ha'
    · positivity
    · have hb' : 0 < b := by linarith
      positivity
  let c := (dist x y ^ 2 + i^2+j^2)/(2*i*j)
  have hc : 1 ≤ c := by
    dsimp [c]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (i-j), sq_nonneg (dist x y)]
  let n := Real.sqrt (a^2+2*a*b*c+b^2)
  have hn0 : 0 < a^2+2*a*b*c+b^2 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hc),
      mul_self_pos.mpr (ne_of_gt hab)]
  have hn : 0 < n := Real.sqrt_pos.2 hn0
  have hn2 : n^2 = a^2+2*a*b*c+b^2 := Real.sq_sqrt hn0.le
  have he : n^2*(i*j) = (a^2+b^2)*(i*j)+a*b*(dist x y ^ 2+i^2+j^2) := by
    rw [hn2]
    dsimp [c]
    field_simp
    ring
  let t := b*i/s
  have ht : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ hs).2
    dsimp [s]
    nlinarith [mul_nonneg ha hj.le]
  obtain ⟨m,hx,hy,hm⟩ := H x y t ht ht1
  refine ⟨⟨m,⟨n*i*j/s,by positivity⟩⟩, ?_, ?_, ?_⟩
  · change (dist x m ^2 + i^2+(n*i*j/s)^2)/(2*i*(n*i*j/s)) = (a+b*c)/n
    rw [hx]
    dsimp [t,c]
    field_simp
    dsimp [s]
    first | linear_combination i*j*he | linear_combination j*he | linear_combination i*he | grind only [he]
  · change (dist y m ^2 + j^2+(n*i*j/s)^2)/(2*j*(n*i*j/s)) = (a*c+b)/n
    rw [hy]
    dsimp [t,c]
    field_simp
    dsimp [s]
    linear_combination i*j*he
  · rintro ⟨z,⟨k,hk⟩⟩
    specialize hm z
    change (dist z m ^2+k^2+(n*i*j/s)^2)/(2*k*(n*i*j/s)) ≤
      (a*((dist z x^2+k^2+i^2)/(2*k*i))+b*((dist z y^2+k^2+j^2)/(2*k*j)))/n
    dsimp [t] at hm
    field_simp at hm ⊢
    dsimp [s] at *
    linear_combination (norm := ring_nf) hm + i*j*he <;> norm_num
