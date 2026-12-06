import OMAStatements.S_mo_100254
import Mathlib

/-!
Mix a geometric law with a point mass `1/2` at a far point `N`: a fixed word keeps likelihood
`≥ ∏ 2^-(wᵢ+2)` while `exp μ → 0`, so every nonnegative contribution vanishes; then the sum is
`0 ≠ exp μ`. Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_mo_100254

open OMA.S_mo_100254

noncomputable def q (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 2)

noncomputable def law (N : ℕ) (n : ℕ) : ℝ := q n + if n = N then 1 / 2 else 0

lemma q_pos (n : ℕ) : 0 < q n := by unfold q; positivity

lemma q_le_law (N n : ℕ) : q n ≤ law N n := by
  unfold law; split_ifs <;> norm_num

lemma law_nonneg (N n : ℕ) : 0 ≤ law N n := (q_pos n).le.trans (q_le_law N n)

lemma hasSum_q : HasSum q (1 / 2) := by
  have h := hasSum_geometric_two.mul_left (1 / 4)
  have e1 : (fun i : ℕ => (1 / 4 : ℝ) * (1 / 2) ^ i) = q := by
    funext n; unfold q; rw [pow_add]; ring
  have e2 : (1 / 4 : ℝ) * 2 = 1 / 2 := by norm_num
  rw [e1, e2] at h
  exact h

lemma hasSum_nq : HasSum (fun n : ℕ => (n : ℝ) * q n) (1 / 2) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).mul_left
    (1 / 4)
  have e1 : (fun i : ℕ => (1 / 4 : ℝ) * ((i : ℝ) * (1 / 2) ^ i)) = fun n : ℕ => (n : ℝ) * q n := by
    funext n; unfold q; rw [pow_add]; ring
  have e2 : (1 / 4 : ℝ) * ((1 / 2) / (1 - 1 / 2) ^ 2) = 1 / 2 := by norm_num
  rw [e1, e2] at h
  exact h

lemma law_unbounded (N : ℕ) : UnboundedLaw (law N) (-(1 / 2) - (N : ℝ) / 2) := by
  refine ⟨law_nonneg N, ?_, ?_, ?_⟩
  · have h2 : HasSum (fun n : ℕ => if n = N then (1 / 2 : ℝ) else 0) (1 / 2) :=
      hasSum_ite_eq N (1 / 2 : ℝ)
    have h3 := hasSum_q.add h2
    have e : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [e] at h3
    exact h3
  · have h2 : HasSum (fun n : ℕ => if n = N then -((N : ℝ) / 2) else 0) (-((N : ℝ) / 2)) :=
      hasSum_ite_eq N _
    have h3 := hasSum_nq.neg.add h2
    have hfun : (fun n : ℕ => -((n : ℝ) * q n) + (if n = N then -((N : ℝ) / 2) else 0)) =
        fun n : ℕ => -(n : ℝ) * law N n := by
      funext n
      unfold law
      split_ifs with h
      · subst h; ring
      · ring
    have hval : -(1 / 2 : ℝ) + -((N : ℝ) / 2) = -(1 / 2) - (N : ℝ) / 2 := by ring
    rw [hfun, hval] at h3
    exact h3
  · intro M
    exact ⟨M, le_refl _, lt_of_lt_of_le (q_pos M) (q_le_law N M)⟩

lemma lik_nonneg (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (w : List ℕ) : 0 ≤ likelihood p w := by
  unfold likelihood
  apply List.prod_nonneg
  intro a ha
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
  exact hp x

lemma lik_pos (w : List ℕ) : 0 < likelihood q w := by
  unfold likelihood
  apply List.prod_pos
  intro a ha
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
  exact q_pos x

lemma lik_ge (N : ℕ) (w : List ℕ) : likelihood q w ≤ likelihood (law N) w := by
  induction w with
  | nil => simp [likelihood]
  | cons a w ih =>
    have e1 : likelihood q (a :: w) = q a * likelihood q w := by
      simp [likelihood]
    have e2 : likelihood (law N) (a :: w) = law N a * likelihood (law N) w := by
      simp [likelihood]
    rw [e1, e2]
    exact mul_le_mul (q_le_law N a) ih (lik_nonneg q (fun n => (q_pos n).le) w)
      (law_nonneg N a)

end OMA.P_mo_100254

open OMA.P_mo_100254 OMA.S_mo_100254 in
theorem OMA.solution : type_of% @OMA.S_mo_100254.main := by
  rintro ⟨c, hc0, hc⟩
  have hzero : ∀ w, c w = 0 := by
    intro w
    by_contra hne
    have hpos : 0 < c w := lt_of_le_of_ne (hc0 w) (Ne.symm hne)
    have hδpos : 0 < likelihood q w := lik_pos w
    have hcδ : 0 < c w * likelihood q w := mul_pos hpos hδpos
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 / (c w * likelihood q w) < N := exists_nat_gt _
    have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
    rw [div_lt_iff₀ hcδ] at hN
    have hsum := hc (law N) _ (law_unbounded N)
    have hle := le_hasSum hsum w
      (fun j _ => mul_nonneg (hc0 j) (lik_nonneg _ (law_nonneg N) j))
    have h1 : c w * likelihood q w ≤ c w * likelihood (law N) w :=
      mul_le_mul_of_nonneg_left (lik_ge N w) (hc0 w)
    have hx : (N : ℝ) / 2 < Real.exp (1 / 2 + (N : ℝ) / 2) := by
      have := Real.add_one_le_exp (1 / 2 + (N : ℝ) / 2)
      linarith
    have key : Real.exp (-(1 / 2) - (N : ℝ) / 2) * Real.exp (1 / 2 + (N : ℝ) / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    have he1 : 0 < Real.exp (-(1 / 2) - (N : ℝ) / 2) := Real.exp_pos _
    have h3 : Real.exp (-(1 / 2) - (N : ℝ) / 2) * N < 2 := by
      nlinarith [mul_pos he1 (sub_pos.2 hx)]
    have h4 : Real.exp (-(1 / 2) - (N : ℝ) / 2) < c w * likelihood q w := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_le_mul_of_nonneg_right hcon hN0.le]
    linarith
  have hsum := hc (law 0) _ (law_unbounded 0)
  simp only [hzero, zero_mul] at hsum
  have h := hsum.unique hasSum_zero
  exact (Real.exp_pos _).ne' h
