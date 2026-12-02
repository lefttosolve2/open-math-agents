import OMAStatements.S_mo_255880

open OMA.S_mo_255880 Finset

namespace OMA.Mo255880Proof

theorem exp_neg_le (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - min x 1 / 2 := by
  rcases le_total x 1 with h | h
  · rw [min_eq_left h]
    have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    have hpos : 0 < Real.exp x := Real.exp_pos x
    rw [Real.exp_neg]
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  · rw [min_eq_right h]
    have h1 : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.exp_one_gt_d9
      norm_num at this ⊢
      linarith
    linarith

/-- Splitting `m + M` samples into the first `m` and the last `M`. -/
theorem split {α : Type} [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : ∀ i, 0 ≤ p i)
    (m M : ℕ) :
    (∑ f : Fin (m + M) → α, if Function.Injective f then ∏ j, p (f j) else 0) ≤
      ∑ g : Fin m → α, ∑ h : Fin M → α,
        (if Function.Injective g ∧ ∀ j, h j ∉ Set.range g then (∏ j, p (g j)) * ∏ j, p (h j)
          else 0) := by
  let e : (Fin m ⊕ Fin M → α) ≃ (Fin (m + M) → α) :=
    Equiv.arrowCongr finSumFinEquiv (Equiv.refl α)
  rw [← e.sum_comp]
  rw [← (Equiv.sumArrowEquivProdArrow (Fin m) (Fin M) α).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_le_sum fun g _ => sum_le_sum fun h _ => ?_
  show (if Function.Injective (Sum.elim g h ∘ finSumFinEquiv.symm) then
      ∏ x, p ((Sum.elim g h ∘ finSumFinEquiv.symm) x) else 0) ≤ _
  have hprod : ∏ j, p ((Sum.elim g h ∘ finSumFinEquiv.symm) j) =
      (∏ j, p (g j)) * ∏ j, p (h j) := by
    simp only [Function.comp_apply]
    rw [finSumFinEquiv.symm.prod_comp (fun x => p (Sum.elim g h x)), Fintype.prod_sum_type]
    rfl
  have hnn : 0 ≤ (∏ j, p (g j)) * ∏ j, p (h j) :=
    mul_nonneg (prod_nonneg fun j _ => hp _) (prod_nonneg fun j _ => hp _)
  by_cases hinj : Function.Injective (Sum.elim g h ∘ finSumFinEquiv.symm)
  · rw [if_pos hinj, hprod]
    have hinj' : Function.Injective (Sum.elim g h) := by
      have := hinj.comp finSumFinEquiv.injective
      simpa [Function.comp_def] using this
    rw [if_pos]
    refine ⟨fun a b hab => ?_, fun j ⟨i, hi⟩ => ?_⟩
    · have := @hinj' (Sum.inl a) (Sum.inl b) hab
      exact Sum.inl_injective this
    · have := @hinj' (Sum.inl i) (Sum.inr j) hi
      exact Sum.inl_ne_inr this
  · rw [if_neg hinj]
    split_ifs
    · exact hnn
    · exact le_rfl

end OMA.Mo255880Proof

open OMA.Mo255880Proof

theorem OMA.solution : type_of% @OMA.S_mo_255880.main := by
  classical
  intro α _ _ p hp h1 k hk m M hM
  set c : ℝ := (2 : ℝ) ^ (-k / 2) with hc
  have hc0 : 0 < c := by positivity
  have hcc : c * c = (2 : ℝ) ^ (-k) := by
    rw [hc, ← Real.rpow_add (by norm_num)]; congr 1; ring
  have hcinv : (2 : ℝ) ^ (k / 2) * c = 1 := by
    rw [hc, ← Real.rpow_add (by norm_num), show k / 2 + -k / 2 = 0 by ring, Real.rpow_zero]
  have hpc : ∀ i, p i ≤ c := by
    intro i
    by_contra hcon
    push Not at hcon
    have hsq : p i ^ 2 ≤ ∑ j, p j ^ 2 :=
      single_le_sum (f := fun j => p j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    nlinarith
  -- inner sum
  set S : ℝ := ∑ i, p i * Real.exp (-(M * p i)) with hS
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le
  have hSle : S ≤ 1 - c / 2 := by
    have : ∀ i, p i * Real.exp (-(M * p i)) ≤ p i - (2 : ℝ) ^ (k / 2) * p i ^ 2 / 2 := by
      intro i
      have hx : 0 ≤ (M : ℝ) * p i := mul_nonneg (Nat.cast_nonneg _) (hp i)
      have h2 := exp_neg_le _ hx
      have hmin : (2 : ℝ) ^ (k / 2) * p i ≤ min ((M : ℝ) * p i) 1 := by
        apply le_min
        · exact mul_le_mul_of_nonneg_right hM (hp i)
        · have := mul_le_mul_of_nonneg_left (hpc i) (by positivity : (0 : ℝ) ≤ 2 ^ (k / 2))
          linarith
      have : p i * Real.exp (-(M * p i)) ≤ p i * (1 - min ((M : ℝ) * p i) 1 / 2) :=
        mul_le_mul_of_nonneg_left h2 (hp i)
      nlinarith [hp i]
    calc S ≤ ∑ i, (p i - (2 : ℝ) ^ (k / 2) * p i ^ 2 / 2) := sum_le_sum fun i _ => this i
      _ = 1 - (2 : ℝ) ^ (k / 2) * (∑ i, p i ^ 2) / 2 := by
        rw [sum_sub_distrib, h1, ← sum_div, ← mul_sum]
      _ = 1 - c / 2 := by
        rw [hk, ← hcc, ← mul_assoc, hcinv, one_mul]
  -- main chain
  refine (split p hp m M).trans ?_
  have step : ∀ g : Fin m → α,
      (∑ h : Fin M → α, if Function.Injective g ∧ ∀ j, h j ∉ Set.range g then
          (∏ j, p (g j)) * ∏ j, p (h j) else 0) ≤
        ∏ j, (p (g j) * Real.exp (-(M * p (g j)))) := by
    intro g
    by_cases hg : Function.Injective g
    · let t : Finset α := univ \ univ.image g
      have hsum : (∑ h : Fin M → α, if Function.Injective g ∧ ∀ j, h j ∉ Set.range g then
            (∏ j, p (g j)) * ∏ j, p (h j) else 0) =
          (∏ j, p (g j)) * (∑ i ∈ t, p i) ^ M := by
        rw [← Fin.prod_const M (∑ i ∈ t, p i), prod_univ_sum (fun _ : Fin M => t) (fun _ i => p i), mul_sum,
          ← sum_filter]
        apply sum_congr
        · ext h
          simp [t, Fintype.mem_piFinset, hg]
        · intro h _; rfl
      rw [hsum]
      have ht : ∑ i ∈ t, p i = 1 - ∑ j, p (g j) := by
        have := sum_sdiff (f := p) (subset_univ (univ.image g))
        rw [h1, sum_image (fun a _ b _ hab => hg hab)] at this
        simp only [t]; linarith
      rw [ht, prod_mul_distrib]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun j _ => hp _)
      have hs1 : 0 ≤ 1 - ∑ j, p (g j) := by
        have := sum_sdiff (f := p) (subset_univ (univ.image g))
        rw [h1, sum_image (fun a _ b _ hab => hg hab)] at this
        have : 0 ≤ ∑ i ∈ t, p i := sum_nonneg fun i _ => hp i
        simp only [t] at this; linarith
      calc (1 - ∑ j, p (g j)) ^ M ≤ (Real.exp (-∑ j, p (g j))) ^ M := by
            apply pow_le_pow_left₀ hs1
            have := Real.add_one_le_exp (-∑ j, p (g j)); linarith
        _ = ∏ j, Real.exp (-(M * p (g j))) := by
            rw [← Real.exp_nat_mul, ← Real.exp_sum]; congr 1
            rw [mul_neg, mul_sum, ← sum_neg_distrib]
    · rw [sum_eq_zero (fun h _ => by rw [if_neg (fun hh => hg hh.1)])]
      exact prod_nonneg fun j _ => mul_nonneg (hp _) (Real.exp_pos _).le
  calc _ ≤ ∑ g : Fin m → α, ∏ j, (p (g j) * Real.exp (-(M * p (g j)))) :=
        sum_le_sum fun g _ => step g
    _ = S ^ m := by
        rw [← Fin.prod_const m S, hS, Fintype.prod_sum]
    _ ≤ (1 - c / 2) ^ m := pow_le_pow_left₀ hS0 hSle m
    _ ≤ (Real.exp (-(c / 2))) ^ m := by
        apply pow_le_pow_left₀ (by nlinarith [hpc]) _ m
        have := Real.add_one_le_exp (-(c / 2)); linarith
    _ = Real.exp (-((m : ℝ) * c) / 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
