import OMAStatements.S_mo_207082
import Mathlib

namespace OMA.Aux207082
open OMA.S_mo_207082

/-- Squared Euclidean norm of a lattice point, as a real number. -/
noncomputable def sqn {d : ℕ} (x : Fin d → ℤ) : ℝ := ∑ j, (x j : ℝ) ^ 2

lemma sqn_nonneg {d : ℕ} (x : Fin d → ℤ) : 0 ≤ sqn x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqn_zero {d : ℕ} : sqn (0 : Fin d → ℤ) = 0 := by
  simp [sqn]

lemma sqn_single {d : ℕ} (x : Fin d → ℤ) (i : Fin d) (c : ℤ) :
    sqn (x + Pi.single i c) = sqn x + (2 * c * x i + c ^ 2) := by
  unfold sqn
  have h : ∀ j, (((x + Pi.single i c : Fin d → ℤ) j : ℤ) : ℝ) ^ 2
      = (x j : ℝ) ^ 2 + (if j = i then (2 * c * x i + c ^ 2 : ℝ) else 0) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp
      ring
    · simp [hj]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma sqn_step {d : ℕ} (x : Fin d → ℤ) :
    ∑ s : Fin d × Bool, sqn (x + step s) = 2 * d * (sqn x + 1) := by
  rw [Fintype.sum_prod_type]
  have h : ∀ i : Fin d, ∑ b : Bool, sqn (x + step (i, b)) = 2 * sqn x + 2 := by
    intro i
    rw [Fintype.sum_bool]
    simp only [step, sqn_single]
    simp
    ring
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma sqn_le {d N : ℕ} {x : Fin d → ℤ} (hx : ∀ i, |x i| ≤ (N : ℤ) + 1) :
    sqn x ≤ d * ((N : ℝ) + 1) ^ 2 := by
  unfold sqn
  have h : ∀ j ∈ (Finset.univ : Finset (Fin d)), (x j : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by
    intro j _
    have h1 : |(x j : ℝ)| ≤ (N : ℝ) + 1 := by exact_mod_cast hx j
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc ∑ j, (x j : ℝ) ^ 2 ≤ ∑ _j : Fin d, ((N : ℝ) + 1) ^ 2 := Finset.sum_le_sum h
    _ = d * ((N : ℝ) + 1) ^ 2 := by simp

lemma sqn_ge_out {d N : ℕ} {x : Fin d → ℤ} (hx : ¬ inBox d N x) :
    ((N : ℝ) + 1) ^ 2 ≤ sqn x := by
  unfold inBox at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  have hi' : (N : ℤ) + 1 ≤ |x i| := by omega
  have h1 : (N : ℝ) + 1 ≤ |(x i : ℝ)| := by exact_mod_cast hi'
  calc ((N : ℝ) + 1) ^ 2 ≤ |(x i : ℝ)| ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = (x i : ℝ) ^ 2 := sq_abs _
    _ ≤ sqn x := Finset.single_le_sum (f := fun j => (x j : ℝ) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma abs_step_le {d : ℕ} (s : Fin d × Bool) (i : Fin d) : |step s i| ≤ 1 := by
  unfold step
  rw [Pi.single_apply]
  split_ifs <;> simp

lemma step_box {d N : ℕ} {x : Fin d → ℤ} (hx : inBox d N x) (s : Fin d × Bool) (i : Fin d) :
    |(x + step s) i| ≤ (N : ℤ) + 1 := by
  rw [Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hx i) (abs_step_le s i))

/-- Partial sums of the survival probabilities. -/
noncomputable def u (d N : ℕ) (n : ℕ) (x : Fin d → ℤ) : ℝ :=
  ∑ k ∈ Finset.range n, surv d N k x

lemma surv_out {d N : ℕ} {x : Fin d → ℤ} (hx : ¬ inBox d N x) (n : ℕ) :
    surv d N n x = 0 := by
  cases n <;> rw [surv, if_neg hx]

lemma surv_zero_in {d N : ℕ} {x : Fin d → ℤ} (hx : inBox d N x) : surv d N 0 x = 1 := by
  rw [surv, if_pos hx]

lemma surv_succ_in {d N : ℕ} {x : Fin d → ℤ} (hx : inBox d N x) (n : ℕ) :
    surv d N (n + 1) x
      = (1 / (2 * d : ℝ)) * ∑ s : Fin d × Bool, surv d N n (x + step s) := by
  rw [surv, if_pos hx]

lemma surv_nonneg {d N : ℕ} (n : ℕ) : ∀ x : Fin d → ℤ, 0 ≤ surv d N n x := by
  induction n with
  | zero =>
    intro x
    rw [surv]
    split_ifs <;> norm_num
  | succ n ih =>
    intro x
    rw [surv]
    split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => ih _)
    · exact le_rfl

lemma u_out {d N : ℕ} {x : Fin d → ℤ} (hx : ¬ inBox d N x) (n : ℕ) : u d N n x = 0 := by
  unfold u
  exact Finset.sum_eq_zero fun k _ => surv_out hx k

lemma u_succ_in {d N : ℕ} {x : Fin d → ℤ} (hx : inBox d N x) (n : ℕ) :
    u d N (n + 1) x
      = 1 + (1 / (2 * d : ℝ)) * ∑ s : Fin d × Bool, u d N n (x + step s) := by
  unfold u
  rw [Finset.sum_range_succ', surv_zero_in hx]
  simp only [surv_succ_in hx]
  rw [← Finset.mul_sum, Finset.sum_comm, add_comm]

lemma avg_le {d : ℕ} (hd : 1 ≤ d) (S c : ℝ) (h : S ≤ 2 * d * c) :
    (1 / (2 * d : ℝ)) * S ≤ c := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0 : ℝ) < 2 * d := by linarith
  rw [one_div, inv_mul_le_iff₀ hd']
  exact h

lemma avg_ge {d : ℕ} (hd : 1 ≤ d) (S c : ℝ) (h : 2 * d * c ≤ S) :
    c ≤ (1 / (2 * d : ℝ)) * S := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0 : ℝ) < 2 * d := by linarith
  rw [one_div, le_inv_mul_iff₀ hd']
  exact h

lemma upper {d N : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∀ x : Fin d → ℤ, (∀ i, |x i| ≤ (N : ℤ) + 1) →
      u d N n x ≤ d * ((N : ℝ) + 1) ^ 2 - sqn x := by
  induction n with
  | zero =>
    intro x hx
    simp only [u, Finset.range_zero, Finset.sum_empty]
    have := sqn_le hx
    linarith
  | succ n ih =>
    intro x hx
    by_cases hb : inBox d N x
    · rw [u_succ_in hb]
      have h1 : ∑ s : Fin d × Bool, u d N n (x + step s)
          ≤ ∑ s : Fin d × Bool, (d * ((N : ℝ) + 1) ^ 2 - sqn (x + step s)) :=
        Finset.sum_le_sum fun s _ => ih _ (step_box hb s)
      rw [Finset.sum_sub_distrib, sqn_step] at h1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul] at h1
      push_cast at h1
      have h1' : ∑ s : Fin d × Bool, u d N n (x + step s)
          ≤ 2 * d * (d * ((N : ℝ) + 1) ^ 2 - sqn x - 1) := by linarith
      have h2 := avg_le hd _ _ h1'
      linarith
    · rw [u_out hb]
      have := sqn_le hx
      linarith

lemma lower {d N : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∀ x : Fin d → ℤ,
      ((N : ℝ) + 1) ^ 2 - sqn x ≤ u d N n x + ((N : ℝ) + 1) ^ 2 * surv d N n x := by
  induction n with
  | zero =>
    intro x
    by_cases hb : inBox d N x
    · rw [surv_zero_in hb]
      simp only [u, Finset.range_zero, Finset.sum_empty]
      have := sqn_nonneg x
      linarith
    · rw [u_out hb, surv_out hb]
      have := sqn_ge_out hb
      linarith
  | succ n ih =>
    intro x
    by_cases hb : inBox d N x
    · rw [u_succ_in hb, surv_succ_in hb]
      have h1 : ∑ s : Fin d × Bool, (((N : ℝ) + 1) ^ 2 - sqn (x + step s))
          ≤ ∑ s : Fin d × Bool,
              (u d N n (x + step s) + ((N : ℝ) + 1) ^ 2 * surv d N n (x + step s)) :=
        Finset.sum_le_sum fun s _ => ih _
      rw [Finset.sum_sub_distrib, sqn_step, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul] at h1
      push_cast at h1
      have h1' : 2 * d * (((N : ℝ) + 1) ^ 2 - sqn x - 1)
          ≤ ∑ s : Fin d × Bool, u d N n (x + step s)
            + ((N : ℝ) + 1) ^ 2 * ∑ s : Fin d × Bool, surv d N n (x + step s) := by linarith
      have h2 := avg_ge hd _ _ h1'
      rw [mul_add] at h2
      generalize (1 / (2 * d : ℝ)) = A at h2 ⊢
      linarith [mul_left_comm A (((N : ℝ) + 1) ^ 2)
        (∑ s : Fin d × Bool, surv d N n (x + step s))]
    · rw [u_out hb, surv_out hb]
      have := sqn_ge_out hb
      linarith

lemma u_zero_le {d N : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∑ k ∈ Finset.range n, surv d N k 0 ≤ d * ((N : ℝ) + 1) ^ 2 := by
  have h := upper (N := N) hd n (0 : Fin d → ℤ) (by
    intro i
    simp only [Pi.zero_apply, abs_zero]
    positivity)
  rw [sqn_zero, sub_zero] at h
  exact h

lemma summable_surv {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    Summable (fun n : ℕ => surv d N n 0) :=
  summable_of_sum_range_le (fun n => surv_nonneg n 0) (fun n => u_zero_le hd n)

lemma exit_le {d N : ℕ} (hd : 1 ≤ d) : expectedExitTime d N ≤ d * ((N : ℝ) + 1) ^ 2 := by
  unfold expectedExitTime
  exact Real.tsum_le_of_sum_range_le (fun n => surv_nonneg n 0) (fun n => u_zero_le hd n)

lemma exit_ge {d N : ℕ} (hd : 1 ≤ d) : ((N : ℝ) + 1) ^ 2 ≤ expectedExitTime d N := by
  have hs := summable_surv hd N
  have h1 : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, surv d N k 0) Filter.atTop
      (nhds (expectedExitTime d N)) := hs.hasSum.tendsto_sum_nat
  have h2 : Filter.Tendsto (fun n => surv d N n 0) Filter.atTop (nhds 0) :=
    hs.tendsto_atTop_zero
  have h3 : Filter.Tendsto
      (fun n => ∑ k ∈ Finset.range n, surv d N k 0 + ((N : ℝ) + 1) ^ 2 * surv d N n 0)
      Filter.atTop (nhds (expectedExitTime d N + ((N : ℝ) + 1) ^ 2 * 0)) :=
    h1.add (h2.const_mul _)
  rw [mul_zero, add_zero] at h3
  refine ge_of_tendsto' h3 (fun n => ?_)
  have h := lower (N := N) hd n (0 : Fin d → ℤ)
  rw [sqn_zero, sub_zero] at h
  exact h

end OMA.Aux207082

theorem OMA.solution : type_of% @OMA.S_mo_207082.main := by
  intro d hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨OMA.Aux207082.summable_surv hd, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (4 * d) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hle := OMA.Aux207082.exit_le (N := N) hd
    have hge := OMA.Aux207082.exit_ge (N := N) hd
    have hpos : (0 : ℝ) ≤ OMA.S_mo_207082.expectedExitTime d N :=
      le_trans (by positivity) hge
    rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (by positivity)]
    have h4 : ((N : ℝ) + 1) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by nlinarith
    calc OMA.S_mo_207082.expectedExitTime d N ≤ d * ((N : ℝ) + 1) ^ 2 := hle
      _ ≤ d * (4 * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 4 * d * (N : ℝ) ^ 2 := by ring
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with N
    have hge := OMA.Aux207082.exit_ge (N := N) hd
    have hpos : (0 : ℝ) ≤ OMA.S_mo_207082.expectedExitTime d N :=
      le_trans (by positivity) hge
    rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (by positivity), one_mul]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
