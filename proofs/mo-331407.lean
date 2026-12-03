import OMAStatements.S_mo_331407

namespace OMA.P_mo_331407

open OMA.S_mo_331407

/-- Leibniz rule for `iteratedDeriv` on an open set `U`. -/
private lemma iteratedDeriv_mul_on {U : Set ℝ} (hU : IsOpen U) {g h : ℝ → ℝ}
    (n : ℕ)
    (hg : ∀ k < n, ∀ x ∈ U, DifferentiableAt ℝ (iteratedDeriv k g) x)
    (hh : ∀ k < n, ∀ x ∈ U, DifferentiableAt ℝ (iteratedDeriv k h) x) :
    ∀ x ∈ U, iteratedDeriv n (fun y => g y * h y) x =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i g x * iteratedDeriv (n - i) h x := by
  induction n with
  | zero =>
    intro x _
    simp [iteratedDeriv_zero]
  | succ n ih =>
    intro x hx
    have ih' : ∀ y ∈ U, iteratedDeriv n (fun z => g z * h z) y =
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * iteratedDeriv i g y * iteratedDeriv (n - i) h y :=
      ih (fun k hk => hg k (Nat.lt_succ_of_lt hk)) (fun k hk => hh k (Nat.lt_succ_of_lt hk))
    have hev : iteratedDeriv n (fun z => g z * h z) =ᶠ[nhds x]
        fun y => ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * iteratedDeriv i g y * iteratedDeriv (n - i) h y :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, ih'⟩
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        HasDerivAt
          (fun y => (n.choose i : ℝ) * iteratedDeriv i g y * iteratedDeriv (n - i) h y)
          ((n.choose i : ℝ) * (iteratedDeriv (i + 1) g x * iteratedDeriv (n - i) h x +
            iteratedDeriv i g x * iteratedDeriv (n - i + 1) h x)) x := by
      intro i hi
      have hin : i < n + 1 := Finset.mem_range.mp hi
      have hni : n - i < n + 1 := by omega
      have hdg : HasDerivAt (iteratedDeriv i g) (iteratedDeriv (i + 1) g x) x := by
        rw [iteratedDeriv_succ]
        exact (hg i hin x hx).hasDerivAt
      have hdh : HasDerivAt (iteratedDeriv (n - i) h) (iteratedDeriv (n - i + 1) h x) x := by
        rw [iteratedDeriv_succ]
        exact (hh (n - i) hni x hx).hasDerivAt
      have hmul := (hdg.fun_mul hdh).const_mul (n.choose i : ℝ)
      simpa only [mul_assoc] using hmul
    rw [(HasDerivAt.fun_sum hterm).deriv]
    -- Split into two sums and reindex via Pascal's identity.
    have hsplit :
        (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (iteratedDeriv (i + 1) g x * iteratedDeriv (n - i) h x +
            iteratedDeriv i g x * iteratedDeriv (n - i + 1) h x)) =
        (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * iteratedDeriv (i + 1) g x * iteratedDeriv (n - i) h x) +
        (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * iteratedDeriv i g x * iteratedDeriv (n - i + 1) h x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    -- Now match indices with `range (n + 2)` via `sum_range_succ` and `sum_range_succ'`.
    have hrhs :
        (∑ i ∈ Finset.range (n + 2),
          ((n + 1).choose i : ℝ) * iteratedDeriv i g x * iteratedDeriv (n + 1 - i) h x) =
        ((n + 1).choose 0 : ℝ) * iteratedDeriv 0 g x * iteratedDeriv (n + 1) h x +
        (∑ i ∈ Finset.range n,
          ((n + 1).choose (i + 1) : ℝ) * iteratedDeriv (i + 1) g x * iteratedDeriv (n - i) h x) +
        ((n + 1).choose (n + 1) : ℝ) * iteratedDeriv (n + 1) g x * iteratedDeriv 0 h x := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
      ring
    rw [hrhs]
    have hmid :
        (∑ i ∈ Finset.range n,
          ((n + 1).choose (i + 1) : ℝ) * iteratedDeriv (i + 1) g x * iteratedDeriv (n - i) h x) =
        (∑ i ∈ Finset.range n,
          (n.choose i : ℝ) * iteratedDeriv (i + 1) g x * iteratedDeriv (n - i) h x) +
        (∑ i ∈ Finset.range n,
          (n.choose (i + 1) : ℝ) * iteratedDeriv (i + 1) g x * iteratedDeriv (n - (i + 1) + 1) h x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i < n := Finset.mem_range.mp hi
      have hsub : n - (i + 1) + 1 = n - i := by omega
      rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [hmid]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero, Nat.cast_one]
    ring

private lemma iteratedDeriv_pTerm (n : ℕ) :
    ∀ k ≤ n, ∀ u : ℝ, iteratedDeriv k (fun y : ℝ => (1 - y) ^ n) u = pTerm n k u := by
  intro k
  induction k with
  | zero =>
    intro _ u
    simp [iteratedDeriv_zero, pTerm]
  | succ k ih =>
    intro hk u
    have heq : iteratedDeriv k (fun y : ℝ => (1 - y) ^ n) = fun y => pTerm n k y :=
      funext (ih (Nat.le_of_succ_le hk))
    rw [iteratedDeriv_succ, heq]
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => (1 - y) ^ (n - k))
        ((n - k : ℕ) * (1 - u) ^ (n - k - 1) * (-1)) u :=
      h1.pow (n - k)
    have h3 : HasDerivAt (fun y : ℝ => pTerm n k y)
        ((-1) ^ k * ((n.descFactorial k : ℕ) : ℝ) * ((n - k : ℕ) * (1 - u) ^ (n - k - 1) * (-1))) u := by
      unfold pTerm
      exact h2.const_mul _
    rw [h3.deriv]
    unfold pTerm
    have hdesc : (n.descFactorial (k + 1) : ℝ) = (n - k : ℕ) * (n.descFactorial k : ℝ) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul]
    rw [hdesc]
    have hsub : n - (k + 1) = n - k - 1 := rfl
    rw [hsub, pow_succ]
    ring

private lemma iteratedDeriv_logTerm :
    ∀ k : ℕ, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      iteratedDeriv k (fun y : ℝ => Real.log (1 - y)) u = logTerm k u := by
  intro k
  induction k with
  | zero =>
    intro u _
    simp [iteratedDeriv_zero, logTerm]
  | succ k ih =>
    intro u hu
    have hev : iteratedDeriv k (fun y : ℝ => Real.log (1 - y)) =ᶠ[nhds u] fun y => logTerm k y :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo 0 1, isOpen_Ioo.mem_nhds hu, ih⟩
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    cases k with
    | zero =>
      have hd : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - u)) u :=
        h1.log h1u
      rw [show (fun y => logTerm 0 y) = fun y => Real.log (1 - y) from rfl, hd.deriv]
      simp [logTerm, div_eq_mul_inv]
    | succ k =>
      have hpow : HasDerivAt (fun y : ℝ => (1 - y) ^ (-1 - (k : ℤ)))
          ((-1 - (k : ℤ) : ℝ) * (1 - u) ^ ((-1 - (k : ℤ)) - 1) * (-1)) u := by
        simpa [Function.comp_def, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_natCast] using
          (hasDerivAt_zpow (-1 - (k : ℤ)) (1 - u) (Or.inl h1u)).comp u h1
      have hd : HasDerivAt (fun y : ℝ => logTerm (k + 1) y)
          ((-1 : ℝ) ^ (k + 1) * ((-1 : ℝ) ^ k * k.factorial *
            ((-1 - (k : ℤ) : ℝ) * (1 - u) ^ ((-1 - (k : ℤ)) - 1) * (-1)))) u := by
        unfold logTerm
        simpa only [mul_assoc] using (hpow.const_mul ((-1 : ℝ) ^ (k + 1) * ((-1 : ℝ) ^ k * (k.factorial : ℝ))))
      rw [hd.deriv]
      change (-1 : ℝ) ^ (k + 1) * ((-1 : ℝ) ^ k * ↑k.factorial *
          ((-1 - (k : ℤ) : ℝ) * (1 - u) ^ ((-1 - (k : ℤ)) - 1) * (-1))) =
        (-1 : ℝ) ^ (k + 2) * ((-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) *
          (1 - u) ^ (-1 - ((k + 1 : ℕ) : ℤ)))
      have hexp : (-1 - (k : ℤ)) - 1 = -1 - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hexp, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, pow_succ]
      push_cast
      ring

private lemma iteratedDeriv_denTerm (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ k : ℕ, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      iteratedDeriv k (fun y : ℝ => (1 - y * t) ^ (-(n + 1 : ℤ))) u = denTerm n k t u := by
  intro k
  induction k with
  | zero =>
    intro u _
    simp [iteratedDeriv_zero, denTerm]
  | succ k ih =>
    intro u hu
    have hev : iteratedDeriv k (fun y : ℝ => (1 - y * t) ^ (-(n + 1 : ℤ))) =ᶠ[nhds u]
        fun y => denTerm n k t y :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo 0 1, isOpen_Ioo.mem_nhds hu, ih⟩
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have h1ut : 1 - u * t ≠ 0 := by nlinarith [hu.1, hu.2]
    have h1 : HasDerivAt (fun y : ℝ => 1 - y * t) (-t) u := by
      simpa using ((hasDerivAt_id u).mul_const t).const_sub (1 : ℝ)
    have hpow : HasDerivAt (fun y : ℝ => (1 - y * t) ^ (-(n + 1 : ℤ) - (k : ℤ)))
        (((-(n + 1 : ℤ) - (k : ℤ) : ℤ) : ℝ) * (1 - u * t) ^ ((-(n + 1 : ℤ) - (k : ℤ)) - 1) * (-t)) u := by
      simpa [Function.comp_def] using
        (hasDerivAt_zpow (-(n + 1 : ℤ) - (k : ℤ)) (1 - u * t) (Or.inl h1ut)).comp u h1
    have hd : HasDerivAt (fun y : ℝ => denTerm n k t y)
        (t ^ k * ((-1 : ℝ) ^ k * ((∏ j ∈ Finset.range k, ((-(n + 1 : ℤ) : ℝ) - j)) *
          (((-(n + 1 : ℤ) - (k : ℤ) : ℤ) : ℝ) * (1 - u * t) ^ ((-(n + 1 : ℤ) - (k : ℤ)) - 1) * (-t))))) u := by
      unfold denTerm
      simpa only [mul_assoc] using
        (hpow.const_mul (t ^ k * ((-1 : ℝ) ^ k * (∏ j ∈ Finset.range k, ((-(n + 1 : ℤ) : ℝ) - j)))))
    rw [hd.deriv]
    unfold denTerm
    rw [Finset.prod_range_succ, pow_succ, pow_succ]
    have hexp : (-(n + 1 : ℤ) - (k : ℤ)) - 1 = -(n + 1 : ℤ) - ((k + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hexp]
    push_cast
    ring

private lemma differentiable_pTerm (n k : ℕ) (u : ℝ) :
    DifferentiableAt ℝ (fun y => pTerm n k y) u := by
  unfold pTerm
  fun_prop

private lemma differentiable_logTerm (k : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun y => logTerm k y) u := by
  have h1u : 1 - u ≠ 0 := by linarith [hu.2]
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  cases k with
  | zero => exact (h1.log h1u).differentiableAt
  | succ k =>
    unfold logTerm
    have hpow := (hasDerivAt_zpow (-1 - (k : ℤ)) (1 - u) (Or.inl h1u)).comp u h1
    exact ((hpow.const_mul _).const_mul _).differentiableAt

private lemma differentiable_denTerm (n k : ℕ) {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun y => denTerm n k t y) u := by
  have h1ut : 1 - u * t ≠ 0 := by nlinarith [hu.1, hu.2]
  have h1 : HasDerivAt (fun y : ℝ => 1 - y * t) (-t) u := by
    simpa using ((hasDerivAt_id u).mul_const t).const_sub (1 : ℝ)
  unfold denTerm
  have hpow := (hasDerivAt_zpow (-(n + 1 : ℤ) - (k : ℤ)) (1 - u * t) (Or.inl h1ut)).comp u h1
  exact (((hpow.const_mul _).const_mul _).const_mul _).differentiableAt

theorem solution : type_of% @OMA.S_mo_331407.main := by
  intro n t u _ ht0 ht1 hu0 hu1
  let U : Set ℝ := Set.Ioo 0 1
  have huU : u ∈ U := ⟨hu0, hu1⟩
  let p : ℝ → ℝ := fun y => (1 - y) ^ n
  let l : ℝ → ℝ := fun y => Real.log (1 - y)
  let d : ℝ → ℝ := fun y => (1 - y * t) ^ (-(n + 1 : ℤ))
  have hf_eq : f n t = fun y => (p y * l y) * d y := by
    ext y
    unfold f
    have hd_eq : (1 - y * t) ^ (-(n + 1 : ℤ)) = ((1 - y * t) ^ (n + 1))⁻¹ := by
      rw [show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
    simp only [p, l, d, hd_eq, div_eq_mul_inv]
  have hp_diff : ∀ k < n, ∀ y ∈ U, DifferentiableAt ℝ (iteratedDeriv k p) y := by
    intro k hk y _
    have heq : iteratedDeriv k p = fun z => pTerm n k z :=
      funext (iteratedDeriv_pTerm n k (Nat.le_of_lt hk))
    rw [heq]
    exact differentiable_pTerm n k y
  have hl_diff : ∀ k < n, ∀ y ∈ U, DifferentiableAt ℝ (iteratedDeriv k l) y := by
    intro k _ y hy
    have hev : iteratedDeriv k l =ᶠ[nhds y] fun z => logTerm k z :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, isOpen_Ioo.mem_nhds hy, iteratedDeriv_logTerm k⟩
    exact (differentiable_logTerm k hy).congr_of_eventuallyEq hev
  have hd_diff : ∀ k < n, ∀ y ∈ U, DifferentiableAt ℝ (iteratedDeriv k d) y := by
    intro k _ y hy
    have hev : iteratedDeriv k d =ᶠ[nhds y] fun z => denTerm n k t z :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨U, isOpen_Ioo.mem_nhds hy, iteratedDeriv_denTerm n ht0 ht1 k⟩
    exact (differentiable_denTerm n k ht0 ht1 hy).congr_of_eventuallyEq hev
  have hpl_eq : ∀ i ≤ n, ∀ y ∈ U,
      iteratedDeriv i (fun z => p z * l z) y =
        ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * pTerm n j y * logTerm (i - j) y := by
    intro i hi y hy
    rw [iteratedDeriv_mul_on isOpen_Ioo i
      (fun k hk => hp_diff k (lt_of_lt_of_le hk hi))
      (fun k hk => hl_diff k (lt_of_lt_of_le hk hi)) y hy]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ n := by have := Finset.mem_range.mp hj; omega
    rw [iteratedDeriv_pTerm n j hjle y, iteratedDeriv_logTerm (i - j) y hy]
  have hpl_diff : ∀ i < n, ∀ y ∈ U, DifferentiableAt ℝ (iteratedDeriv i (fun z => p z * l z)) y := by
    intro i hi y hy
    have hev : iteratedDeriv i (fun z => p z * l z) =ᶠ[nhds y]
        fun z => ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * pTerm n j z * logTerm (i - j) z :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, isOpen_Ioo.mem_nhds hy, hpl_eq i (Nat.le_of_lt hi)⟩
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact DifferentiableAt.fun_sum fun j _ =>
      ((differentiable_pTerm n j y).const_mul _).mul (differentiable_logTerm (i - j) hy)
  rw [hf_eq]
  rw [iteratedDeriv_mul_on isOpen_Ioo n hpl_diff hd_diff u huU]
  have houter :
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i (fun z => p z * l z) u * iteratedDeriv (n - i) d u) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
        (n.choose i : ℝ) * ((i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u) *
          denTerm n (n - i) t u := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hpl_eq i hile u huU, iteratedDeriv_denTerm n ht0 ht1 (n - i) u huU,
      Finset.mul_sum, Finset.sum_mul]
  rw [houter]
  unfold bound
  calc |∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
          (n.choose i : ℝ) * ((i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u) *
            denTerm n (n - i) t u|
      ≤ ∑ i ∈ Finset.range (n + 1), |∑ j ∈ Finset.range (i + 1),
          (n.choose i : ℝ) * ((i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u) *
            denTerm n (n - i) t u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
          |(n.choose i : ℝ) * ((i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u) *
            denTerm n (n - i) t u| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _

end OMA.P_mo_331407

theorem OMA.solution : type_of% @OMA.S_mo_331407.main :=
  OMA.P_mo_331407.solution
