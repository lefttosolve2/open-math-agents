import OMAStatements.S_arxiv_2409_02338
import Mathlib

open OMA.S_arxiv_2409_02338

namespace OMA.P_arxiv_2409_02338

theorem shift (ρ ρ' : ℂ) (m j : ℕ) (h : ρ ^ m = -1) (h' : ρ' ^ m = -1) :
    ρ ^ (j + m) - ρ' ^ (j + m) = -(ρ ^ j - ρ' ^ j) := by
  rw [pow_add, pow_add, h, h']; ring

theorem gen3 (ρ ρ' : ℂ) : ρ ^ 3 - ρ' ^ 3 = (ρ - ρ') * ((ρ + ρ') ^ 2 - ρ * ρ') := by ring

theorem gen5 (ρ ρ' : ℂ) : ρ ^ 5 - ρ' ^ 5 =
    (ρ - ρ') * ((ρ + ρ') ^ 4 - 3 * (ρ + ρ') ^ 2 * (ρ * ρ') + (ρ * ρ') ^ 2) := by ring

theorem neg_case (ρ ρ' : ℂ) (n : ℕ) (hn : Odd n) :
    ((-ρ) ^ n - (-ρ') ^ n) / ((-ρ) - (-ρ')) = (ρ ^ n - ρ' ^ n) / (ρ - ρ') := by
  rw [hn.neg_pow, hn.neg_pow, show -ρ ^ n - -ρ' ^ n = -(ρ ^ n - ρ' ^ n) by ring,
    show -ρ - -ρ' = -(ρ - ρ') by ring, neg_div_neg_eq]

theorem odd_pred (k : ℕ) (hk : 2 ≤ k) (he : Even k) : Odd (k - 1) := by
  obtain ⟨j, hj⟩ := he
  exact ⟨j - 1, by omega⟩

theorem ne_of_sq (ρ ρ' s : ℂ) (hs : ρ + ρ' = s) (hp : ρ * ρ' = 1) (h4 : s ^ 2 ≠ 4) :
    ρ - ρ' ≠ 0 := by
  intro h
  apply h4
  linear_combination (ρ - ρ') * h + 4 * hp - (ρ + ρ' + s) * hs

theorem case1 (k : ℕ) (hk : 2 ≤ k) (he : Even k) (ρ ρ' : ℂ) (hs : ρ + ρ' = 1)
    (hp : ρ * ρ' = 1) :
    (ρ ^ (k - 1) - ρ' ^ (k - 1)) / (ρ - ρ') =
      if k % 6 = 0 then -1 else if k % 6 = 2 then 1 else 0 := by
  have E : ρ ^ 2 - ρ + 1 = 0 := by linear_combination ρ * hs - hp
  have E' : ρ' ^ 2 - ρ' + 1 = 0 := by linear_combination ρ' * hs - hp
  have h3 : ρ ^ 3 = -1 := by linear_combination (ρ + 1) * E
  have h3' : ρ' ^ 3 = -1 := by linear_combination (ρ' + 1) * E'
  have hne := ne_of_sq ρ ρ' 1 hs hp (by norm_num)
  have h6 : ρ ^ 6 = 1 := by rw [show 6 = 3 * 2 by rfl, pow_mul, h3]; norm_num
  have h6' : ρ' ^ 6 = 1 := by rw [show 6 = 3 * 2 by rfl, pow_mul, h3']; norm_num
  rw [pow_eq_pow_mod (k - 1) h6, pow_eq_pow_mod (k - 1) h6', div_eq_iff hne]
  have hk2 : k % 2 = 0 := Nat.even_iff.1 he
  rcases (by omega : k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 4) with h | h | h
  · rw [show (k - 1) % 6 = 2 + 3 by omega, shift ρ ρ' 3 2 h3 h3']
    simp only [h, if_true]
    linear_combination (-(ρ - ρ')) * hs
  · rw [show (k - 1) % 6 = 1 by omega]
    simp [h]
  · rw [show (k - 1) % 6 = 0 + 3 by omega, shift ρ ρ' 3 0 h3 h3']
    simp [h]

theorem case2 (k : ℕ) (hk : 2 ≤ k) (he : Even k) (ρ ρ' : ℂ)
    (hs : ρ + ρ' = (Real.sqrt 2 : ℂ)) (hp : ρ * ρ' = 1) :
    (ρ ^ (k - 1) - ρ' ^ (k - 1)) / (ρ - ρ') =
      if k % 8 = 0 ∨ k % 8 = 6 then -1 else 1 := by
  set s : ℂ := (Real.sqrt 2 : ℂ) with hsdef
  have h2 : s ^ 2 = 2 := by
    rw [hsdef, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have E : ρ ^ 2 - s * ρ + 1 = 0 := by linear_combination ρ * hs - hp
  have E' : ρ' ^ 2 - s * ρ' + 1 = 0 := by linear_combination ρ' * hs - hp
  have h4 : ρ ^ 4 = -1 := by
    linear_combination (ρ ^ 2 - s * ρ + 1 + 2 * s * ρ) * E + ρ ^ 2 * h2
  have h4' : ρ' ^ 4 = -1 := by
    linear_combination (ρ' ^ 2 - s * ρ' + 1 + 2 * s * ρ') * E' + ρ' ^ 2 * h2
  have hne := ne_of_sq ρ ρ' s hs hp (by rw [h2]; norm_num)
  have h8 : ρ ^ 8 = 1 := by rw [show 8 = 4 * 2 by rfl, pow_mul, h4]; norm_num
  have h8' : ρ' ^ 8 = 1 := by rw [show 8 = 4 * 2 by rfl, pow_mul, h4']; norm_num
  have g3 : ρ ^ 3 - ρ' ^ 3 = ρ - ρ' := by
    rw [gen3, hs, hp, h2]; ring
  rw [pow_eq_pow_mod (k - 1) h8, pow_eq_pow_mod (k - 1) h8', div_eq_iff hne]
  have hk2 : k % 2 = 0 := Nat.even_iff.1 he
  rcases (by omega : k % 8 = 0 ∨ k % 8 = 2 ∨ k % 8 = 4 ∨ k % 8 = 6) with h | h | h | h
  · rw [show (k - 1) % 8 = 3 + 4 by omega, shift ρ ρ' 4 3 h4 h4', g3]
    simp [h]
  · rw [show (k - 1) % 8 = 1 by omega]
    simp [h]
  · rw [show (k - 1) % 8 = 3 by omega, g3]
    simp [h]
  · rw [show (k - 1) % 8 = 1 + 4 by omega, shift ρ ρ' 4 1 h4 h4']
    simp [h]

theorem case3 (k : ℕ) (hk : 2 ≤ k) (he : Even k) (ρ ρ' : ℂ)
    (hs : ρ + ρ' = (Real.sqrt 3 : ℂ)) (hp : ρ * ρ' = 1) :
    (ρ ^ (k - 1) - ρ' ^ (k - 1)) / (ρ - ρ') =
      if k % 12 = 0 ∨ k % 12 = 8 then -1
      else if k % 12 = 2 ∨ k % 12 = 6 then 1
      else if k % 12 = 4 then 2 else -2 := by
  set s : ℂ := (Real.sqrt 3 : ℂ) with hsdef
  have h3 : s ^ 2 = 3 := by
    rw [hsdef, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have E : ρ ^ 2 - s * ρ + 1 = 0 := by linear_combination ρ * hs - hp
  have E' : ρ' ^ 2 - s * ρ' + 1 = 0 := by linear_combination ρ' * hs - hp
  have h6 : ρ ^ 6 = -1 := by
    linear_combination (ρ ^ 2 + 1) * (ρ ^ 2 - s * ρ + 1 + 2 * s * ρ) * E +
      (ρ ^ 2 + 1) * ρ ^ 2 * h3
  have h6' : ρ' ^ 6 = -1 := by
    linear_combination (ρ' ^ 2 + 1) * (ρ' ^ 2 - s * ρ' + 1 + 2 * s * ρ') * E' +
      (ρ' ^ 2 + 1) * ρ' ^ 2 * h3
  have hne := ne_of_sq ρ ρ' s hs hp (by rw [h3]; norm_num)
  have h12 : ρ ^ 12 = 1 := by rw [show 12 = 6 * 2 by rfl, pow_mul, h6]; norm_num
  have h12' : ρ' ^ 12 = 1 := by rw [show 12 = 6 * 2 by rfl, pow_mul, h6']; norm_num
  have g3 : ρ ^ 3 - ρ' ^ 3 = 2 * (ρ - ρ') := by
    rw [gen3, hs, hp, h3]; ring
  have g5 : ρ ^ 5 - ρ' ^ 5 = ρ - ρ' := by
    rw [gen5, hs, hp, show s ^ 4 = (s ^ 2) ^ 2 by ring, h3]; ring
  rw [pow_eq_pow_mod (k - 1) h12, pow_eq_pow_mod (k - 1) h12', div_eq_iff hne]
  have hk2 : k % 2 = 0 := Nat.even_iff.1 he
  rcases (by omega : k % 12 = 0 ∨ k % 12 = 2 ∨ k % 12 = 4 ∨ k % 12 = 6 ∨ k % 12 = 8 ∨
      k % 12 = 10) with h | h | h | h | h | h
  · rw [show (k - 1) % 12 = 5 + 6 by omega, shift ρ ρ' 6 5 h6 h6', g5]
    simp [h]
  · rw [show (k - 1) % 12 = 1 by omega]
    simp [h]
  · rw [show (k - 1) % 12 = 3 by omega, g3]
    simp [h]
  · rw [show (k - 1) % 12 = 5 by omega, g5]
    simp [h]
  · rw [show (k - 1) % 12 = 1 + 6 by omega, shift ρ ρ' 6 1 h6 h6']
    simp [h]
  · rw [show (k - 1) % 12 = 3 + 6 by omega, shift ρ ρ' 6 3 h6 h6', g3]
    simp [h]

end OMA.P_arxiv_2409_02338

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02338.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk he s hs' ρ ρ' hs hp
    rcases hs' with rfl | rfl
    · exact OMA.P_arxiv_2409_02338.case1 k hk he ρ ρ' hs hp
    · rw [← OMA.P_arxiv_2409_02338.neg_case ρ ρ' (k - 1) (OMA.P_arxiv_2409_02338.odd_pred k hk he)]
      exact OMA.P_arxiv_2409_02338.case1 k hk he (-ρ) (-ρ') (by linear_combination -hs) (by linear_combination hp)
  · intro k hk he s hs' ρ ρ' hs hp
    rcases hs' with rfl | rfl
    · exact OMA.P_arxiv_2409_02338.case2 k hk he ρ ρ' hs hp
    · rw [← OMA.P_arxiv_2409_02338.neg_case ρ ρ' (k - 1) (OMA.P_arxiv_2409_02338.odd_pred k hk he)]
      exact OMA.P_arxiv_2409_02338.case2 k hk he (-ρ) (-ρ') (by linear_combination -hs) (by linear_combination hp)
  · intro k hk he s hs' ρ ρ' hs hp
    rcases hs' with rfl | rfl
    · exact OMA.P_arxiv_2409_02338.case3 k hk he ρ ρ' hs hp
    · rw [← OMA.P_arxiv_2409_02338.neg_case ρ ρ' (k - 1) (OMA.P_arxiv_2409_02338.odd_pred k hk he)]
      exact OMA.P_arxiv_2409_02338.case3 k hk he (-ρ) (-ρ') (by linear_combination -hs) (by linear_combination hp)
