import OMAStatements.S_arxiv_1809_06451

namespace OMA.X_arxiv_1809_06451

open OMA.S_arxiv_1809_06451

private theorem rewrite_target (q k : ℝ) (hq : 0 < q) (hk : 0 < k) :
    target q k = (1 - 1/q) * (k^2 / (k^2 - 2*k + q - 1)) := by
  have he : k - (k - q + 1)/k - 1 = (k^2 - 2*k + q - 1)/k := by
    field_simp
    ring
  rw [target, he, div_div_eq_mul_div, ← mul_div_assoc]
  congr 1
  field_simp

theorem result : type_of% @OMA.S_arxiv_1809_06451.main := by
  intro q hq
  let p : ℝ := q
  have hp : 3 ≤ p := by
    change (3 : ℝ) ≤ (q : ℝ)
    exact_mod_cast hq
  have hp0 : 0 < p := by linarith
  have hparam : 0 < 1 - 1 / p := by
    have := (div_lt_one hp0).2 (by linarith : (1 : ℝ) < p)
    linarith
  have hd (x : ℝ) (hx : p ≤ x) : 0 < x^2 - 2*x + p - 1 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ x - 2)]
  change StrictAntiOn (target p) (Set.Ici p) ∧ target p p = 1 + 1/(p^2-p-1)
  constructor
  · intro x hx y hy hxy
    change p ≤ x at hx
    change p ≤ y at hy
    rw [rewrite_target p y hp0 (by linarith), rewrite_target p x hp0 (by linarith)]
    apply mul_lt_mul_of_pos_left _ hparam
    rw [div_lt_div_iff₀ (hd y hy) (hd x hx)]
    have hpositive : 0 < x * (y - p + 1) + y * (x - p + 1) :=
      add_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    have hprod := mul_pos (sub_pos.2 hxy) hpositive
    nlinarith only [hprod]
  · rw [rewrite_target p p hp0 hp0]
    have hden : 0 < p^2 - p - 1 := by nlinarith [hd p le_rfl]
    have he : p^2 - 2*p + p - 1 = p^2-p-1 := by ring
    rw [he]
    have hl : (1 - 1/p) * p^2 = p^2-p := by
      field_simp [hp0.ne']
    rw [← mul_div_assoc, hl]
    generalize hD : p^2-p-1 = d at hden ⊢
    have he' : p^2 - p = d + 1 := by
      subst d
      ring
    rw [he', add_div, div_self hden.ne']

end OMA.X_arxiv_1809_06451

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06451.main := OMA.X_arxiv_1809_06451.result
