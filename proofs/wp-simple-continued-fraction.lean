import OMAStatements.S_wp_simple_continued_fraction

open OMA.S_wp_simple_continued_fraction


namespace OMA.S_wp_simple_continued_fraction

lemma pair_pos : ∀ n : ℕ, 0 < (pair n).1 ∧ 0 < (pair n).2
  | 0 => by simp [pair]
  | n+1 => by
      obtain ⟨hp, hq⟩ := pair_pos n
      simp [pair]
      constructor <;> omega

lemma convergent_eq_pair (n : ℕ) :
    convergent n = ((pair n).1 : ℝ) / ((pair n).2 : ℝ) := by
  induction n with
  | zero => norm_num [convergent, pair]
  | succ n ih =>
      rw [convergent.eq_2, ih]
      obtain ⟨hp, hq⟩ := pair_pos n
      have hqR : ((pair n).2 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
      simp only [pair]
      field_simp [hqR]
      push_cast
      ring

lemma pair_pell : ∀ n : ℕ,
    (pair n).1^2 - 2*(pair n).2^2 = (-1 : ℤ)^(n+1)
  | 0 => by norm_num [pair]
  | n+1 => by
      have h := pair_pell n
      simp only [pair]
      calc
        ((pair n).1 + 2 * (pair n).2)^2 - 2 * ((pair n).1 + (pair n).2)^2
            = -((pair n).1^2 - 2*(pair n).2^2) := by ring
        _ = -((-1 : ℤ)^(n+1)) := by rw [h]
        _ = (-1 : ℤ)^(n+2) := by
          rw [show n+2 = n+1+1 by omega, pow_succ]
          ring

lemma abs_div_sub_sqrt_two_lt (p q : ℤ) (hp : 0 < p) (hq : 0 < q)
    (h : p^2 - 2*q^2 = 1 ∨ p^2 - 2*q^2 = -1) :
    |(p:ℝ)/(q:ℝ) - Real.sqrt 2| < 1/(q:ℝ)^2 := by
  let s : ℝ := Real.sqrt 2
  have hs2 : s^2 = 2 := by
    dsimp [s]
    rw [Real.sq_sqrt]
    norm_num
  have hs_pos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 (by norm_num)
  have hs1 : 1 < s := by
    nlinarith [sq_nonneg (s - 1), hs2, hs_pos]
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hqRne : (q:ℝ) ≠ 0 := ne_of_gt hqR
  have hsum_pos : 0 < (p:ℝ) + (q:ℝ)*s := by positivity
  have hprod : ((p:ℝ) - (q:ℝ)*s) * ((p:ℝ) + (q:ℝ)*s) = (p:ℝ)^2 - 2*(q:ℝ)^2 := by
    rw [← hs2]
    ring
  have hprod_abs : |((p:ℝ) - (q:ℝ)*s)| * |((p:ℝ) + (q:ℝ)*s)| = 1 := by
    rw [← abs_mul, hprod]
    have hcast : (p:ℝ)^2 - 2*(q:ℝ)^2 = 1 ∨ (p:ℝ)^2 - 2*(q:ℝ)^2 = -1 := by
      rcases h with h | h
      · left
        exact_mod_cast h
      · right
        exact_mod_cast h
    rcases hcast with hcast | hcast
    · rw [hcast]; norm_num
    · rw [hcast]; norm_num
  have hdiff_abs : |(p:ℝ) - (q:ℝ)*s| = 1 / ((p:ℝ) + (q:ℝ)*s) := by
    have h := hprod_abs
    rw [abs_of_pos hsum_pos] at h
    field_simp [ne_of_gt hsum_pos] at h ⊢
    linarith
  have hmain : |(p:ℝ)/(q:ℝ) - s| = 1 / ((q:ℝ) * ((p:ℝ) + (q:ℝ)*s)) := by
    calc
      |(p:ℝ)/(q:ℝ) - s| = |(p:ℝ) - (q:ℝ)*s| / |(q:ℝ)| := by
        rw [← abs_div]
        congr 1
        field_simp [hqRne]
      _ = (1 / ((p:ℝ) + (q:ℝ)*s)) / (q:ℝ) := by
        rw [hdiff_abs, abs_of_pos hqR]
      _ = 1 / ((q:ℝ) * ((p:ℝ) + (q:ℝ)*s)) := by
        field_simp [hqRne]
  rw [hmain]
  have hq2pos : 0 < (q:ℝ)^2 := sq_pos_of_pos hqR
  have hden_pos : 0 < (q:ℝ) * ((p:ℝ) + (q:ℝ)*s) := by positivity
  have hden_lt : (q:ℝ)^2 < (q:ℝ) * ((p:ℝ) + (q:ℝ)*s) := by
    nlinarith [hpR, hqR, hs1]
  exact one_div_lt_one_div_of_lt hq2pos hden_lt

end OMA.S_wp_simple_continued_fraction

theorem OMA.solution : type_of% @OMA.S_wp_simple_continued_fraction.main := by
  intro n
  dsimp only
  obtain ⟨hp, hq⟩ := pair_pos n
  have hc := convergent_eq_pair n
  have hpell := pair_pell n
  have hpm : (pair n).1^2 - 2*(pair n).2^2 = 1 ∨
      (pair n).1^2 - 2*(pair n).2^2 = -1 := by
    rw [hpell]
    exact neg_one_pow_eq_or ℤ (n+1)
  have herr := abs_div_sub_sqrt_two_lt (pair n).1 (pair n).2 hp hq hpm
  refine ⟨hp, hq, hc, hpell, ?_⟩
  rw [hc]
  exact herr
