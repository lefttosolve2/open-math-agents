import OMAStatements.S_mo_316816

open Filter Asymptotics OMA.S_mo_316816

private lemma node_injOn (T : ℕ) :
    Set.InjOn (node (T := T)) (Finset.univ : Finset (Fin (T + 1))) := by
  intro i _ j _ heq
  unfold node at heq
  have h1 : ((i.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) := inv_injective heq
  have h2 : i.val + 1 = j.val + 1 := by exact_mod_cast h1
  exact Fin.ext (by omega)

private lemma sum_weight_node_pow (T : ℕ) (t : Fin (T + 1)) :
    (∑ i : Fin (T + 1), weight i * (node i) ^ t.val) = if t.val = 0 then 1 else 0 := by
  let P : Polynomial ℝ := Polynomial.X ^ t.val
  have hdeg : P.degree < (Finset.univ : Finset (Fin (T + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    dsimp [P]
    rw [Polynomial.degree_X_pow]
    exact_mod_cast t.isLt
  have hint := (Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin (T + 1))))
    (v := node) (f := P) (node_injOn T) hdeg).symm
  have heval := congr_arg (Polynomial.eval 0) hint
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at heval
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, P] at heval
  have hrew : (∑ i : Fin (T + 1), weight i * (node i) ^ t.val) =
      ∑ i : Fin (T + 1), (node i) ^ t.val * (Lagrange.basis Finset.univ node i).eval 0 := by
    apply Finset.sum_congr rfl
    intro i _
    unfold weight; ring
  rw [hrew, heval]
  cases ht : t.val with
  | zero => simp
  | succ k => simp [zero_pow (Nat.succ_ne_zero k)]

theorem OMA.solution : type_of% @OMA.S_mo_316816.main := by
  intro T b c hO
  let r : ℕ → ℝ := fun g => b g - ∑ t : Fin (T + 1), c t * (Real.log (g : ℝ))⁻¹ ^ t.val
  have hEq : (fun g : ℕ => (∑ i : Fin (T + 1), weight i * b (g ^ (i.val + 1))) - c 0) =ᶠ[atTop]
      (fun g : ℕ => ∑ i : Fin (T + 1), weight i * r (g ^ (i.val + 1))) := by
    filter_upwards [eventually_ge_atTop 2] with g hg
    have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
    have hdecomp : ∀ i : Fin (T + 1),
        b (g ^ (i.val + 1)) =
        r (g ^ (i.val + 1)) +
          ∑ t : Fin (T + 1), c t * (node i) ^ t.val * (Real.log (g : ℝ))⁻¹ ^ t.val := by
      intro i
      dsimp [r]
      have hlog : Real.log ((g ^ (i.val + 1) : ℕ) : ℝ) = ((i.val + 1 : ℕ) : ℝ) * Real.log (g : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      have hinv : (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ = node i * (Real.log (g : ℝ))⁻¹ := by
        rw [hlog, mul_inv]; rfl
      have hsum :
          (∑ t : Fin (T + 1), c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val) =
          ∑ t : Fin (T + 1), c t * (node i) ^ t.val * (Real.log (g : ℝ))⁻¹ ^ t.val := by
        apply Finset.sum_congr rfl; intro t _
        rw [hinv, mul_pow]; ring
      linarith
    simp_rw [hdecomp, mul_add, Finset.sum_add_distrib]
    have hpoly :
        (∑ i : Fin (T + 1), weight i *
          ∑ t : Fin (T + 1), c t * (node i) ^ t.val * (Real.log (g : ℝ))⁻¹ ^ t.val) = c 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ t : Fin (T + 1),
          (∑ i : Fin (T + 1), weight i * (c t * (node i) ^ t.val * (Real.log (g : ℝ))⁻¹ ^ t.val)) =
          if t = 0 then c 0 else 0 := by
        intro t
        have hfac :
            (∑ i : Fin (T + 1), weight i * (c t * (node i) ^ t.val * (Real.log (g : ℝ))⁻¹ ^ t.val)) =
            c t * (Real.log (g : ℝ))⁻¹ ^ t.val * ∑ i : Fin (T + 1), weight i * (node i) ^ t.val := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hfac, sum_weight_node_pow T t]
        by_cases ht : t = 0
        · subst ht; simp
        · have ht0 : t.val ≠ 0 := fun h => ht (Fin.ext h)
          simp [ht, ht0]
      simp_rw [hterm]
      simp
    linarith
  have htermO : ∀ i : Fin (T + 1),
      (fun g : ℕ => weight i * r (g ^ (i.val + 1))) =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
    intro i
    have hcomp : (fun g : ℕ => r (g ^ (i.val + 1))) =O[atTop] (fun g : ℕ => ((g ^ (i.val + 1) : ℕ) : ℝ)⁻¹) := by
      have htend : Tendsto (fun g : ℕ => g ^ (i.val + 1)) atTop atTop := by
        refine tendsto_atTop_mono (fun g => ?_) tendsto_id
        exact Nat.le_self_pow (Nat.succ_ne_zero i.val) g
      exact hO.comp_tendsto htend
    have hmono : (fun g : ℕ => ((g ^ (i.val + 1) : ℕ) : ℝ)⁻¹) =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with g hg
      have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
      have hle : (g : ℝ) ≤ ((g ^ (i.val + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero i.val) g
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ hg_pos hle
    exact (hcomp.trans hmono).const_mul_left (weight i)
  have hsumO' : (∑ i : Fin (T + 1), fun g : ℕ => weight i * r (g ^ (i.val + 1))) =O[atTop]
      (fun g : ℕ => (g : ℝ)⁻¹) :=
    IsBigO.sum fun i _ => htermO i
  have hsumO : (fun g : ℕ => ∑ i : Fin (T + 1), weight i * r (g ^ (i.val + 1))) =O[atTop]
      (fun g : ℕ => (g : ℝ)⁻¹) := by
    convert hsumO' using 1
    funext g; simp [Finset.sum_apply]
  exact hsumO.congr' hEq.symm EventuallyEq.rfl
