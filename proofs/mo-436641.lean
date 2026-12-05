import OMAStatements.S_mo_436641
open OMA.S_mo_436641
namespace OMAAux_S_mo_436641
lemma one_sub_sum (F : Finset ℕ) (x : ℕ → ℝ) (h0 : ∀ k, 0 ≤ x k) (h1 : ∀ k, x k ≤ 1) :
    1 - ∑ k ∈ F, x k ≤ ∏ k ∈ F, (1 - x k) := by
  induction F using Finset.induction with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have s0 : 0 ≤ ∑ k ∈ F, x k := Finset.sum_nonneg fun k _ => h0 k
    have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h1 a))
    nlinarith [h0 a]
theorem main_aux : ∀ σ : ℝ, 1 < σ → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ,
      |(∏' k : ℕ, ‖1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^
        (-((σ : ℂ) + t * Complex.I))‖) - 1| < ε  := by
  intro σ hσ ε hε
  set x : ℕ → ℝ := fun k => ((Nat.nth Nat.Prime k : ℝ)) ^ (-σ) with hx
  have pr : ∀ k, (Nat.nth Nat.Prime k).Prime := fun k => Nat.prime_nth_prime k
  have x0 : ∀ k, 0 ≤ x k := fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have x1 : ∀ k, x k ≤ 1 := by
    intro k
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (pr k).one_le) (by linarith)
  have summ : Summable x := by
    have h : Summable fun n : ℕ => (n : ℝ) ^ (-σ) := Real.summable_nat_rpow.mpr (by linarith)
    exact h.comp_injective (Nat.nth_injective Nat.infinite_setOf_prime)
  have tail : Filter.Tendsto (fun n => ∑' k, x (k + n)) Filter.atTop (nhds 0) := tendsto_sum_nat_add x
  set δ : ℝ := min (ε / 4) (1 / 2) with hδ
  have δpos : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tail.eventually (gt_mem_nhds δpos))
  refine ⟨N, fun n hn t => ?_⟩
  set a : ℕ → ℝ := fun k => ‖1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖ with ha
  have near : ∀ k, |a k - 1| ≤ x (k + n) := by
    intro k
    have w : ‖(Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖ = x (k + n) := by
      rw [Complex.norm_natCast_cpow_of_pos (pr _).pos]
      simp [hx]
    have := abs_norm_sub_norm_le (1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))) 1
    rw [norm_one, sub_sub_cancel_left, norm_neg, w] at this
    exact this
  have sn : Summable fun k => x (k + n) := (summable_nat_add_iff n).mpr summ
  have mult : Multipliable a := by
    have s2 : Summable fun k => ‖a k - 1‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact near k) sn
    have := multipliable_one_add_of_summable s2
    simpa using this
  have lim := mult.hasProd
  set T : ℝ := ∑' k, x (k + n) with hT
  have Tlt : T < δ := hN n hn
  have T0 : 0 ≤ T := tsum_nonneg fun k => x0 _
  have le_T : ∀ F : Finset ℕ, ∑ k ∈ F, x (k + n) ≤ T := fun F => sn.sum_le_tsum F fun k _ => x0 _
  have upper : ∏' k, a k ≤ Real.exp T := by
    refine le_of_tendsto' lim fun F => ?_
    refine le_trans (Finset.prod_le_prod (g := fun k => Real.exp (x (k + n))) (fun k _ => norm_nonneg _) fun k _ => ?_) ?_
    · have h1 := (abs_le.mp (near k)).2
      have h2 := Real.add_one_le_exp (x (k + n))
      linarith
    · rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (le_T F)
  have lower : 1 - T ≤ ∏' k, a k := by
    refine ge_of_tendsto' lim fun F => ?_
    have h1 : ∏ k ∈ F, (1 - x (k + n)) ≤ ∏ k ∈ F, a k := by
      refine Finset.prod_le_prod (fun k _ => sub_nonneg.mpr (x1 _)) fun k _ => ?_
      have := (abs_le.mp (near k)).1
      linarith
    have h2 := one_sub_sum F (fun k => x (k + n)) (fun k => x0 _) (fun k => x1 _)
    have h3 := le_T F
    linarith
  have Thalf : T ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le Tlt (min_le_right _ _))
  have Teps : T < ε / 4 := lt_of_lt_of_le Tlt (min_le_left _ _)
  have expb : Real.exp T ≤ 1 + 2 * T := by
    have h := Real.abs_exp_sub_one_le (x := T) (by rw [abs_of_nonneg T0]; linarith)
    rw [abs_of_nonneg T0] at h
    have := (abs_le.mp h).2
    linarith
  rw [abs_lt]
  constructor <;> linarith
end OMAAux_S_mo_436641

theorem OMA.solution : type_of% @OMA.S_mo_436641.main := by exact @OMAAux_S_mo_436641.main_aux
