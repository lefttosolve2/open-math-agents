import OMAStatements.S_oeis_a102753
import Mathlib.Tactic

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a102753

private lemma term_zero : term 0 = -2 := by
  unfold term
  norm_num [Real.cos_pi]

private lemma term_neg (n : ℤ) : term (-n) = term n := by
  unfold term
  simp [Real.cos_neg]

private lemma one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := x)
  linarith

private lemma term_pos_le (k : ℕ) (hk : 1 ≤ k) :
    term (k : ℤ) ≤ Real.pi ^ 2 / (8 * (k : ℝ) ^ 2) := by
  unfold term
  set x : ℝ := (k : ℝ)
  have hx : 0 < x := by positivity
  set δ : ℝ := Real.pi * (Real.sqrt (x ^ 2 + 1) - x)
  have hsqrt_ge : x ≤ Real.sqrt (x ^ 2 + 1) := by
    calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx.le).symm
      _ ≤ Real.sqrt (x ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
  have hdiff : Real.sqrt (x ^ 2 + 1) - x = 1 / (Real.sqrt (x ^ 2 + 1) + x) := by
    have hpos : 0 < Real.sqrt (x ^ 2 + 1) + x := by linarith
    field_simp [hpos.ne']
    have hsq : Real.sqrt (x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
    nlinarith
  have hδ_nonneg : 0 ≤ δ := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hsqrt_ge)
  have hδ_le : δ ≤ Real.pi / (2 * x) := by
    dsimp only [δ]
    rw [hdiff]
    have hden : 2 * x ≤ Real.sqrt (x ^ 2 + 1) + x := by linarith
    have h1 : 1 / (Real.sqrt (x ^ 2 + 1) + x) ≤ 1 / (2 * x) :=
      one_div_le_one_div_of_le (by positivity) hden
    calc Real.pi * (1 / (Real.sqrt (x ^ 2 + 1) + x))
      ≤ Real.pi * (1 / (2 * x)) := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      _ = Real.pi / (2 * x) := by ring
  have harg : Real.pi * Real.sqrt (((k : ℤ) : ℝ) ^ 2 + 1) = δ + Real.pi * (k : ℝ) := by
    dsimp only [δ, x]
    push_cast
    ring
  have hcos_eq : Real.cos (Real.pi * Real.sqrt (((k : ℤ) : ℝ) ^ 2 + 1)) -
      Real.cos (Real.pi * ((k : ℤ) : ℝ)) =
      ((-1 : ℝ) ^ k) * (Real.cos δ - 1) := by
    rw [harg, Real.cos_add]
    have hcast : Real.pi * ((k : ℤ) : ℝ) = (k : ℝ) * Real.pi := by push_cast; ring
    have hcast2 : Real.pi * (k : ℝ) = (k : ℝ) * Real.pi := by ring
    rw [hcast, hcast2, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    ring
  rw [hcos_eq]
  have habs_le : ((-1 : ℝ) ^ k) * (Real.cos δ - 1) ≤ 1 - Real.cos δ := by
    have h1 : |((-1 : ℝ) ^ k) * (Real.cos δ - 1)| = 1 - Real.cos δ := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonpos]
      · ring
      · linarith [Real.cos_le_one δ]
    linarith [le_abs_self (((-1 : ℝ) ^ k) * (Real.cos δ - 1))]
  have hsq : δ ^ 2 / 2 ≤ Real.pi ^ 2 / (8 * x ^ 2) := by
    have hδsq : δ ^ 2 ≤ (Real.pi / (2 * x)) ^ 2 := by nlinarith
    calc δ ^ 2 / 2 ≤ (Real.pi / (2 * x)) ^ 2 / 2 := by linarith
      _ = Real.pi ^ 2 / (8 * x ^ 2) := by field_simp; ring
  linarith [one_sub_cos_le_sq_div_two δ]

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  induction N with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · norm_num
    · have h1 : ∑ k ∈ Finset.Icc 1 (m + 2), (1 : ℝ) / (k : ℝ) ^ 2 ≤
          2 - 1 / ((m + 2 : ℕ) : ℝ) := by
        clear ih
        induction m with
        | zero =>
          have : Finset.Icc 1 2 = {1, 2} := by decide
          rw [this]
          norm_num
        | succ r ihr =>
          have hsplit : Finset.Icc 1 (r + 3) = insert (r + 3) (Finset.Icc 1 (r + 2)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have hstep : (1 : ℝ) / ((r + 3 : ℕ) : ℝ) ^ 2 ≤
              1 / ((r + 2 : ℕ) : ℝ) - 1 / ((r + 3 : ℕ) : ℝ) := by
            have hpos1 : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
            have hpos2 : (0 : ℝ) < ((r + 3 : ℕ) : ℝ) := by positivity
            rw [div_sub_div _ _ hpos1.ne' hpos2.ne']
            have hnum : 1 * ((r + 3 : ℕ) : ℝ) - ((r + 2 : ℕ) : ℝ) * 1 = 1 := by push_cast; ring
            rw [hnum]
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            push_cast; nlinarith
          linarith
      have hpos : (0 : ℝ) ≤ 1 / ((m + 2 : ℕ) : ℝ) := by positivity
      linarith

private lemma partial_sum_le (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), term n ≤ Real.pi ^ 2 / 2 - 2 := by
  have hsplit : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), term n =
      term 0 + 2 * ∑ k ∈ Finset.Icc 1 N, term (k : ℤ) := by
    induction N with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert (-((m + 1 : ℕ) : ℤ))
            (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
        ih, term_neg]
      have hpos : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hpos, Finset.sum_insert (by simp)]
      ring
  rw [hsplit, term_zero]
  have hsum : ∑ k ∈ Finset.Icc 1 N, term (k : ℤ) ≤
      ∑ k ∈ Finset.Icc 1 N, Real.pi ^ 2 / (8 * (k : ℝ) ^ 2) := by
    apply Finset.sum_le_sum
    intro k hk
    exact term_pos_le k (Finset.mem_Icc.mp hk).1
  have hfac : ∑ k ∈ Finset.Icc 1 N, Real.pi ^ 2 / (8 * (k : ℝ) ^ 2) =
      (Real.pi ^ 2 / 8) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hbound := sum_inv_sq_le_two N
  have hpi : 0 ≤ Real.pi ^ 2 / 8 := by positivity
  nlinarith

end OMA.S_oeis_a102753

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a102753.main) := by
  intro h
  have hle : Real.pi ^ 2 / 2 ≤ Real.pi ^ 2 / 2 - 2 :=
    le_of_tendsto h (Filter.Eventually.of_forall OMA.S_oeis_a102753.partial_sum_le)
  linarith
