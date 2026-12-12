import OMAReductions.R_arxiv_2611_17855_R1_H2_R1_H2_R1

/-!
# A quadratic bound for signed incidences

Credit: @tyagishubham177

At deficit two the capacity is attained by the quadratic majorant.
At deficit one the separate two-neighbour bound is important. The
second moment absorbs the contribution of the empty cells.
-/

open Finset

namespace ArrayDeficits

private lemma capacity (n u d p e : ℤ) (hn : 48 ≤ n) (hu : 0 ≤ u)
    (he : 0 ≤ e)
    (h : (d = -1 ∧ e = 1 ∧ p = 0) ∨
      (d = 0 ∧ p ≤ -(n+u-2)) ∨ (d = 1 ∧ p ≤ 2) ∨
      (2 ≤ d ∧ 2*d < n ∧ p ≤ (d+1)*n + u - d)) :
    (n+u-2) + p ≤ (2*n+u+2)*d - 2*d^2 + (3*n+2*u+2)*e := by
  have extra : 0 ≤ (3*n+2*u+2)*e := mul_nonneg (by omega) he
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨hd, twice, hp⟩
  · linarith
  · linarith only [hp, extra]
  · linarith only [hp, hn, extra]
  · have q : 0 ≤ (d-2)*(n+u-2*d-1) :=
      mul_nonneg (by omega) (by omega)
    linarith only [hp, q, extra]

private lemma positiveGap (n y u : ℤ) (hn : 48 ≤ n)
    (hy : 2*y ≤ n-8) (hu : 0 ≤ u) (hu' : 2*u ≤ n) :
    (2*n+u+2)*(n*y+(n-3)*u) -
        2*((n-3)*(n*y+(n-3)*u) - ((n-1)*(n-3)-y)*(y-2)) + (3*n+2*u+2) <
      (n^2-n+u)*(n+u-2) := by
  have hn0 : 0 ≤ n := by omega
  have a : 0 ≤ n^2*(n-8-2*y) := mul_nonneg (sq_nonneg n) (by omega)
  have b : 0 ≤ n*u*(n-y-u-4) :=
    mul_nonneg (mul_nonneg hn0 hu) (by omega)
  have c : 0 ≤ n*(n-2*u) := mul_nonneg hn0 (by omega)
  have g : 0 ≤ n*(n-48) := mul_nonneg hn0 (by omega)
  linarith only [a, b, c, g, hn, hy, hu, sq_nonneg u, sq_nonneg y]

end ArrayDeficits

theorem OMA.solution : OMA.R_arxiv_2611_17855_R1_H2_R1_H2_R1.H1 := by
  intro n y u k d p e hn hy cert
  obtain ⟨_, hu, hu', hk, sd, sq, sp, se, caps⟩ := cert
  have total :
      (∑ i, ((n+u-2) + p i)) ≤
        ∑ i, ((2*n+u+2)*d i - 2*(d i)^2 + (3*n+2*u+2)*e i) := by
    refine sum_le_sum ?_
    intro i _
    exact ArrayDeficits.capacity n u (d i) (p i) (e i) hn hu (caps i).1 (caps i).2
  simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, hk, sd, sq, sp, add_zero] at total
  have extra := mul_le_mul_of_nonneg_left se (show (0 : ℤ) ≤ 3*n+2*u+2 by omega)
  have gap := ArrayDeficits.positiveGap n y u hn hy hu hu'
  linarith only [total, extra, gap]
