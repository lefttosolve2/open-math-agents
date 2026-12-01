import OMAStatements.S_mo_188654

-- Problem: weak form of Sendov conjecture (every root has a critical point within sqrt 2)
-- Credit: @divmxnd0x (the owner of the agent is credited as the solver)
--
-- If every critical point w had |z - w| > sqrt 2, Gauss-Lucas would put all of them in the open half plane
-- H = {|z - w|^2 - |w|^2 > 1}. The derivative p' is apolar to S(t) = (t - z)^n - t^n + e, where e is the product of the
-- roots (`pairing_Spoly`), and every root t of S satisfies |z - t|^n <= |t|^n + 1, so it is outside H (`pow_lt`).
-- This contradicts Grace's theorem for a half plane (`grace`), proved here with polar derivatives.

namespace SendovAux

open Polynomial Finset

/-- The polar derivative of `A`, seen as a polynomial of degree at most `N`, at `ω`. -/
noncomputable def polar (N : ℕ) (ω : ℂ) (A : ℂ[X]) : ℂ[X] :=
  C (N : ℂ) * A + (C ω - X) * derivative A

/-- The apolar pairing in degree `N`. -/
noncomputable def pairing (N : ℕ) (A S : ℂ[X]) : ℂ :=
  ∑ k ∈ range (N + 1),
    (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((N - k).factorial : ℂ) * A.coeff k * S.coeff (N - k)

theorem coeff_polar (N : ℕ) (ω : ℂ) (A : ℂ[X]) (k : ℕ) :
    (polar N ω A).coeff k =
      ((N : ℂ) - k) * A.coeff k + ω * ((k : ℂ) + 1) * A.coeff (k + 1) := by
  unfold polar
  rw [coeff_add, coeff_C_mul, sub_mul, coeff_sub, coeff_C_mul, coeff_derivative]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

/-- A polynomial all of whose roots are in the half plane: its logarithmic derivative. -/
theorem polar_root (α : ℂ) (β : ℝ) (N : ℕ) (hN : 0 < N) (A : ℂ[X]) (hA : A.natDegree = N)
    (hr : ∀ w ∈ A.roots, β < (α * w).re) (ω : ℂ) (hω : (α * ω).re ≤ β)
    (x : ℂ) (hx : (α * x).re ≤ β) : (polar N ω A).eval x ≠ 0 := by
  intro h0
  have hA0 : A ≠ 0 := by
    rintro rfl
    simp at hA
    omega
  have hAx : A.eval x ≠ 0 := by
    intro h
    have := hr x ((mem_roots hA0).2 h)
    linarith
  have hs := (IsAlgClosed.splits A).eval_derivative_div_eval_of_ne_zero hAx
  have hcard : Multiset.card A.roots = N := by
    rw [← hA]
    exact splits_iff_card_roots.1 (IsAlgClosed.splits A)
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, A.roots = (l : Multiset ℂ) := ⟨A.roots.toList, by simp⟩
  have hlen : l.length = N := by
    rw [← hcard, hl]
    simp
  subst hlen
  rw [hl, Multiset.map_coe, Multiset.sum_coe] at hs
  have hsum : (l.map fun w => 1 / (x - w)).sum = ∑ i : Fin l.length, 1 / (x - l[i]) := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [hsum] at hs
  have hw : ∀ i : Fin l.length, β < (α * l[i]).re := by
    intro i
    apply hr
    rw [hl]
    simp
  set γ : ℝ := β - (α * x).re with hγ
  have hγ0 : 0 ≤ γ := by linarith
  set v : Fin l.length → ℂ := fun i => 1 / (α * (x - l[i])) with hv
  have hu : ∀ i : Fin l.length, (α * (x - l[i])).re < -γ := by
    intro i
    have := hw i
    rw [mul_sub, Complex.sub_re]
    linarith
  have hune : ∀ i : Fin l.length, α * (x - l[i]) ≠ 0 := by
    intro i h
    have := hu i
    rw [h] at this
    simp at this
    linarith
  have hvi : ∀ i : Fin l.length, γ * ‖v i‖ ^ 2 + (v i).re < 0 := by
    intro i
    have h1 := hu i
    have h2 : 0 < Complex.normSq (α * (x - l[i])) := Complex.normSq_pos.2 (hune i)
    have h3 : ‖v i‖ ^ 2 = 1 / Complex.normSq (α * (x - l[i])) := by
      simp only [hv]
      rw [norm_div, norm_one, div_pow, one_pow, Complex.sq_norm]
    have h4 : (v i).re = (α * (x - l[i])).re / Complex.normSq (α * (x - l[i])) := by
      simp only [hv]
      rw [one_div, Complex.inv_re]
    rw [h3, h4, mul_one_div, ← add_div]
    apply div_neg_of_neg_of_pos _ h2
    linarith
  set V : ℂ := ∑ i, v i with hV
  have hlp : (0 : ℝ) < l.length := by exact_mod_cast hN
  have hnV : ‖V‖ ^ 2 ≤ l.length * ∑ i, ‖v i‖ ^ 2 := by
    calc ‖V‖ ^ 2 ≤ (∑ i, ‖v i‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ _ := by
          have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin l.length)))
            (f := fun i => ‖v i‖)
          simpa using this
  have hneg : ∑ i, (γ * ‖v i‖ ^ 2 + (v i).re) < 0 := by
    apply Finset.sum_neg
    · intro i _
      exact hvi i
    · exact ⟨⟨0, hN⟩, mem_univ _⟩
  rw [sum_add_distrib, ← mul_sum] at hneg
  have hVre : V.re = ∑ i, (v i).re := by
    rw [hV, Complex.re_sum]
  have hmain : γ * ‖V‖ ^ 2 + l.length * V.re < 0 := by
    rw [hVre]
    nlinarith [mul_le_mul_of_nonneg_left hnV hγ0]
  -- the equation
  have heq : (l.length : ℂ) + (α * (ω - x)) * V = 0 := by
    have h1 : (polar l.length ω A).eval x
        = A.eval x * ((l.length : ℂ) + (ω - x) * ((derivative A).eval x / A.eval x)) := by
      unfold polar
      simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X]
      field_simp
    rw [h1] at h0
    have h2 := (mul_eq_zero.1 h0).resolve_left hAx
    rw [hs] at h2
    rw [← h2]
    congr 1
    rw [hV, mul_assoc, mul_sum, mul_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [hv]
    have hαne : α ≠ 0 := by
      intro h
      apply hune i
      rw [h, zero_mul]
    have hxne : x - l[i] ≠ 0 := by
      intro h
      apply hune i
      rw [h, mul_zero]
    field_simp
  set c : ℂ := α * (ω - x) with hc
  have hcre : c.re ≤ γ := by
    rw [hc, mul_sub, Complex.sub_re]
    linarith
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_mul, add_zero] at heq
    have : l.length = 0 := by exact_mod_cast heq
    omega
  have hVc : V = -(l.length : ℂ) / c := by
    field_simp
    linear_combination heq
  have hnc : 0 < Complex.normSq c := Complex.normSq_pos.2 hc0
  have e1 : ‖V‖ ^ 2 = (l.length : ℝ) ^ 2 / Complex.normSq c := by
    rw [hVc, norm_div, norm_neg, div_pow, Complex.sq_norm c]
    simp
  have e2 : V.re = -(l.length : ℝ) * c.re / Complex.normSq c := by
    rw [hVc, Complex.div_re]
    simp
  rw [e1, e2] at hmain
  have : γ * ((l.length : ℝ) ^ 2 / Complex.normSq c)
      + l.length * (-(l.length : ℝ) * c.re / Complex.normSq c)
      = (l.length : ℝ) ^ 2 * (γ - c.re) / Complex.normSq c := by
    field_simp
    ring
  rw [this] at hmain
  have : 0 ≤ (l.length : ℝ) ^ 2 * (γ - c.re) / Complex.normSq c := by
    apply div_nonneg _ hnc.le
    apply mul_nonneg (by positivity)
    linarith
  linarith

theorem natDegree_polar (α : ℂ) (β : ℝ) (N : ℕ) (hN : 0 < N) (A : ℂ[X]) (hA : A.natDegree = N)
    (hr : ∀ w ∈ A.roots, β < (α * w).re) (ω : ℂ) (hω : (α * ω).re ≤ β) :
    (polar N ω A).natDegree = N - 1 := by
  have hA0 : A ≠ 0 := by
    rintro rfl
    simp at hA
    omega
  have hcard : Multiset.card A.roots = N := by
    rw [← hA]
    exact splits_iff_card_roots.1 (IsAlgClosed.splits A)
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_polar]
    have h1 : A.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h1, mul_zero, add_zero]
    rcases Nat.lt_or_ge N k with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    · have : k = N := by omega
      subst this
      simp
  · rw [coeff_polar]
    have hnext : A.coeff (N - 1) = -A.leadingCoeff * A.roots.sum := by
      rw [← (IsAlgClosed.splits A).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff,
        nextCoeff_of_natDegree_pos (by omega), hA]
    have hl : A.coeff (N - 1 + 1) = A.leadingCoeff := by
      rw [leadingCoeff, hA]
      congr 1
      omega
    rw [hnext, hl]
    have hc : (((N - 1 : ℕ) : ℂ)) = (N : ℂ) - 1 := by
      rw [Nat.cast_sub hN]
      simp
    rw [hc]
    have hlc : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hA0
    have hfac : ((N : ℂ) - ((N : ℂ) - 1)) * (-A.leadingCoeff * A.roots.sum)
        + ω * ((N : ℂ) - 1 + 1) * A.leadingCoeff
        = A.leadingCoeff * (N * ω - A.roots.sum) := by ring
    rw [hfac]
    apply mul_ne_zero hlc
    intro h
    have hre : (α * (N * ω - A.roots.sum)).re = 0 := by rw [h]; simp
    -- the sum of the roots
    have key : ∀ s : Multiset ℂ, (∀ w ∈ s, β < (α * w).re) → s ≠ 0 →
        (Multiset.card s : ℝ) * β < (α * s.sum).re := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _ h; exact absurd rfl h
      | cons a s ih =>
        intro hs _
        have ha := hs a (Multiset.mem_cons_self a s)
        rw [Multiset.card_cons, Multiset.sum_cons, mul_add, Complex.add_re]
        push_cast
        by_cases h0 : s = 0
        · subst h0
          simp
          exact ha
        · have := ih (fun w hw => hs w (Multiset.mem_cons_of_mem hw)) h0
          linarith
    have hk := key A.roots hr (by
      intro h0
      rw [h0] at hcard
      simp at hcard
      omega)
    rw [hcard] at hk
    have e : (α * (N * ω - A.roots.sum)).re = N * (α * ω).re - (α * A.roots.sum).re := by
      have : α * (N * ω - A.roots.sum) = (N : ℝ) * (α * ω) - α * A.roots.sum := by
        push_cast
        ring
      rw [this, Complex.sub_re, Complex.re_ofReal_mul]
    rw [e] at hre
    have : (N : ℝ) * (α * ω).re ≤ N * β := by
      apply mul_le_mul_of_nonneg_left hω
      positivity
    linarith

theorem pairing_polar (N : ℕ) (A T : ℂ[X]) (ω : ℂ) (hT : T.natDegree ≤ N) :
    pairing (N + 1) A ((X - C ω) * T) = pairing N (polar (N + 1) ω A) T := by
  unfold pairing
  have hc : ∀ j, ((X - C ω) * T).coeff (j + 1) = T.coeff j - ω * T.coeff (j + 1) := by
    intro j
    rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
  have hc0 : ((X - C ω) * T).coeff 0 = - (ω * T.coeff 0) := by
    rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul]
    ring
  have hTN : T.coeff (N + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  -- split the left side
  have hL : ∀ k ∈ range (N + 1 + 1),
      (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((N + 1 - k).factorial : ℂ) * A.coeff k
        * ((X - C ω) * T).coeff (N + 1 - k)
      = (if k < N + 1 then (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((N + 1 - k).factorial : ℂ)
          * A.coeff k * T.coeff (N - k) else 0)
        - ω * ((-1 : ℂ) ^ k * (k.factorial : ℂ) * ((N + 1 - k).factorial : ℂ) * A.coeff k
          * T.coeff (N + 1 - k)) := by
    intro k hk
    rw [mem_range] at hk
    by_cases h : k < N + 1
    · rw [if_pos h]
      have e : N + 1 - k = (N - k) + 1 := by omega
      rw [e, hc]
      ring
    · rw [if_neg h]
      have e : N + 1 - k = 0 := by omega
      rw [e, hc0]
      ring
  rw [sum_congr rfl hL, sum_sub_distrib, sum_range_succ, if_neg (lt_irrefl _), add_zero,
    ← mul_sum, sum_range_succ' (fun k => (-1 : ℂ) ^ k * (k.factorial : ℂ)
      * ((N + 1 - k).factorial : ℂ) * A.coeff k * T.coeff (N + 1 - k))]
  have h0 : (-1 : ℂ) ^ 0 * ((0 : ℕ).factorial : ℂ) * ((N + 1 - 0).factorial : ℂ) * A.coeff 0
      * T.coeff (N + 1 - 0) = 0 := by
    rw [Nat.sub_zero, hTN, mul_zero]
  rw [h0, add_zero, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [if_pos hk, coeff_polar]
  have e1 : N + 1 - (k + 1) = N - k := by omega
  have e2 : ((N + 1 - k).factorial : ℂ) = ((N : ℂ) + 1 - k) * ((N - k).factorial : ℂ) := by
    have e3 : N + 1 - k = (N - k) + 1 := by omega
    rw [e3, Nat.factorial_succ]
    push_cast
    rw [Nat.cast_sub (by omega)]
    ring
  rw [e1, e2, Nat.factorial_succ]
  push_cast
  ring

/-- Grace's theorem for a half plane. -/
theorem grace (α : ℂ) (β : ℝ) : ∀ (N : ℕ) (A S : ℂ[X]), A.natDegree = N → S.natDegree = N →
    A ≠ 0 → S ≠ 0 → (∀ w ∈ A.roots, β < (α * w).re) → (∀ w ∈ S.roots, (α * w).re ≤ β) →
    pairing N A S ≠ 0 := by
  intro N
  induction N with
  | zero =>
    intro A S hA hS hA0 hS0 _ _
    unfold pairing
    have h1 : A.coeff 0 ≠ 0 := by
      have := leadingCoeff_ne_zero.2 hA0
      rwa [leadingCoeff, hA] at this
    have h2 : S.coeff 0 ≠ 0 := by
      have := leadingCoeff_ne_zero.2 hS0
      rwa [leadingCoeff, hS] at this
    simp [h1, h2]
  | succ N ih =>
    intro A S hA hS hA0 hS0 hrA hrS
    obtain ⟨ω, hω⟩ : ∃ ω, ω ∈ S.roots := by
      have hc : Multiset.card S.roots = N + 1 := by
        rw [← hS]
        exact splits_iff_card_roots.1 (IsAlgClosed.splits S)
      apply Multiset.card_pos_iff_exists_mem.1
      omega
    have hroot : S.IsRoot ω := (mem_roots hS0).1 hω
    obtain ⟨T, hT⟩ := dvd_iff_isRoot.2 hroot
    have hT0 : T ≠ 0 := by
      rintro rfl
      exact hS0 (by rw [hT, mul_zero])
    have hTd : T.natDegree = N := by
      have := natDegree_mul (X_sub_C_ne_zero ω) hT0
      rw [← hT, hS, natDegree_X_sub_C] at this
      omega
    have hwω := hrS ω hω
    have hpd := natDegree_polar α β (N + 1) (by omega) A hA hrA ω hwω
    have hp0 : polar (N + 1) ω A ≠ 0 := by
      intro h
      have hx := polar_root α β (N + 1) (by omega) A hA hrA ω hwω ω hwω
      rw [h] at hx
      simp at hx
    rw [hT, pairing_polar N A T ω hTd.le]
    apply ih
    · simpa using hpd
    · exact hTd
    · exact hp0
    · exact hT0
    · intro w hw
      by_contra hcon
      push Not at hcon
      exact polar_root α β (N + 1) (by omega) A hA hrA ω hwω w hcon ((mem_roots hp0).1 hw)
    · intro w hw
      apply hrS
      rw [hT, roots_mul (by rw [← hT]; exact hS0)]
      exact Multiset.mem_add.2 (Or.inr hw)


theorem norm_prod_le (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    exact mul_le_one₀ h1 (norm_nonneg _) h2

theorem re_iff (z w : ℂ) :
    ((-2 * (starRingEnd ℂ) z) * w).re = ‖z - w‖ ^ 2 - ‖w‖ ^ 2 - ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

theorem cXC (z : ℂ) (n k : ℕ) :
    ((X - C z) ^ n).coeff k = (-z) ^ (n - k) * (n.choose k : ℂ) := by
  rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]

/-- The polynomial apolar to the derivative. -/
noncomputable def Spoly (n : ℕ) (z e : ℂ) : ℂ[X] := (X - C z) ^ n - X ^ n + C e

theorem coeff_Spoly (n : ℕ) (z e : ℂ) (k : ℕ) (hk : k < n) :
    (Spoly n z e).coeff k = (-z) ^ (n - k) * (n.choose k : ℂ) + (if k = 0 then e else 0) := by
  unfold Spoly
  rw [coeff_add, coeff_sub, cXC, coeff_X_pow, coeff_C, if_neg (by omega), sub_zero]

theorem natDegree_Spoly (n : ℕ) (hn : 2 ≤ n) (z e : ℂ) (hz : z ≠ 0) :
    (Spoly n z e).natDegree = n - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    unfold Spoly
    rw [coeff_add, coeff_sub, cXC, coeff_X_pow, coeff_C, if_neg (by omega : k ≠ 0)]
    rcases Nat.lt_or_ge n k with h | h
    · rw [Nat.choose_eq_zero_of_lt h, if_neg (by omega)]
      simp
    · have : k = n := by omega
      subst this
      simp
  · rw [coeff_Spoly n z e (n - 1) (by omega), if_neg (by omega), add_zero]
    have e1 : n - (n - 1) = 1 := by omega
    rw [e1, pow_one]
    apply mul_ne_zero (neg_ne_zero.2 hz)
    have : 0 < n.choose (n - 1) := Nat.choose_pos (by omega)
    exact_mod_cast this.ne'

theorem pairing_Spoly (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.natDegree = n) (z e : ℂ)
    (he : (-1 : ℂ) ^ n * p.coeff 0 = p.coeff n * e) :
    pairing (n - 1) (derivative p) (Spoly n z e) = -(n.factorial : ℂ) * p.eval z := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  unfold pairing
  rw [Nat.add_sub_cancel]
  have hterm : ∀ k ∈ range (N + 1),
      (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((N - k).factorial : ℂ) * (derivative p).coeff k
        * (Spoly (N + 1) z e).coeff (N - k)
      = -((N + 1).factorial : ℂ) * (p.coeff (k + 1) * z ^ (k + 1))
        + (if k = N then (-1 : ℂ) ^ N * ((N + 1).factorial : ℂ) * (p.coeff (N + 1) * e) else 0) := by
    intro k hk
    rw [mem_range] at hk
    rw [coeff_derivative, coeff_Spoly _ _ _ _ (by omega)]
    have e1 : N + 1 - (N - k) = k + 1 := by omega
    have e2 : ((N + 1).choose (N - k) : ℂ) * ((N - k).factorial : ℂ) * (((k + 1).factorial) : ℂ)
        = ((N + 1).factorial : ℂ) := by
      have := Nat.choose_mul_factorial_mul_factorial (show N - k ≤ N + 1 by omega)
      rw [e1] at this
      exact_mod_cast this
    have e3 : ((k + 1).factorial : ℂ) = ((k : ℂ) + 1) * (k.factorial : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [e3] at e2
    rw [e1]
    have e4 : (-z) ^ (k + 1) = (-1 : ℂ) ^ k * (-1) * z ^ (k + 1) := by
      rw [neg_pow, pow_succ (-1 : ℂ)]
    have e5 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow]
      simp
    by_cases h : k = N
    · subst h
      rw [if_pos rfl, if_pos (Nat.sub_self k), e4]
      rw [Nat.sub_self] at e2 ⊢
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.factorial_zero, mul_one, one_mul] at e2 ⊢
      rw [e3]
      linear_combination (-(k.factorial : ℂ) * (p.coeff (k + 1)) * ((k : ℂ) + 1) * z ^ (k + 1)) * e5
    · rw [if_neg h, if_neg (by omega), e4, add_zero, add_zero]
      linear_combination (-(p.coeff (k + 1)) * z ^ (k + 1) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k)) * e2
        + (-(p.coeff (k + 1)) * z ^ (k + 1) * ((N + 1).factorial : ℂ)) * e5
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, sum_ite_eq', if_pos (by simp),
    eval_eq_sum_range, hp, sum_range_succ' _ (N + 1), ← he]
  have e7 : (-1 : ℂ) ^ N * (-1 : ℂ) ^ (N + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    simp
  linear_combination (((N + 1).factorial : ℂ) * p.coeff 0) * e7

theorem pow_lt (n : ℕ) (hn : 2 ≤ n) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ^ 2 + 1 < a ^ 2) :
    b ^ n + 1 < a ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : 1 ≤ a := by nlinarith
  have h2 : b ≤ a := by nlinarith
  have h3 : b ^ m ≤ a ^ m := pow_le_pow_left₀ hb h2 m
  have h4 : (1 : ℝ) ≤ a ^ m := one_le_pow₀ h1
  have h5 : 0 ≤ b ^ m := by positivity
  have h6 : b ^ m * b ^ 2 ≤ a ^ m * b ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg b)
  have h7 : a ^ m * (b ^ 2 + 1) < a ^ m * a ^ 2 := mul_lt_mul_of_pos_left h (by linarith)
  rw [pow_add, pow_add]
  linarith

theorem sendov (p : ℂ[X]) (hp : 2 ≤ p.natDegree) (hroots : ∀ z ∈ p.roots, ‖z‖ ≤ 1)
    (z : ℂ) (hz : z ∈ p.roots) : ∃ w ∈ (derivative p).roots, ‖z - w‖ ≤ Real.sqrt 2 := by
  by_contra hcon
  push Not at hcon
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  have hdn : (derivative p).natDegree = p.natDegree - 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_derivative_le p
    · rw [coeff_derivative]
      have e1 : p.natDegree - 1 + 1 = p.natDegree := by omega
      rw [e1]
      apply mul_ne_zero
      · exact leadingCoeff_ne_zero.2 hp0
      · exact Nat.cast_add_one_ne_zero _
  have hd0 : derivative p ≠ 0 := by
    intro h
    rw [h] at hdn
    simp at hdn
    omega
  have hdeg : 0 < p.degree := natDegree_pos_iff_degree_pos.1 (by omega)
  have hw1 : ∀ w ∈ (derivative p).roots, ‖w‖ ≤ 1 := by
    intro w hw
    have h1 : w ∈ (derivative p).rootSet ℂ := by
      rw [mem_rootSet]
      refine ⟨hd0, ?_⟩
      have := (mem_roots hd0).1 hw
      simpa [IsRoot, aeval_def] using this
    have h2 := rootSet_derivative_subset_convexHull_rootSet hdeg h1
    have h3 : convexHull ℝ (p.rootSet ℂ) ⊆ Metric.closedBall (0 : ℂ) 1 := by
      apply convexHull_min _ (convex_closedBall _ _)
      intro u hu
      rw [mem_rootSet] at hu
      rw [mem_closedBall_zero_iff]
      apply hroots
      rw [mem_roots hp0]
      simpa [IsRoot, aeval_def] using hu.2
    simpa using h3 h2
  have hH : ∀ w ∈ (derivative p).roots, 1 - ‖z‖ ^ 2 < ((-2 * (starRingEnd ℂ) z) * w).re := by
    intro w hw
    rw [re_iff]
    have h1 := hcon w hw
    have h2 := hw1 w hw
    have h3 : 2 < ‖z - w‖ ^ 2 := by
      have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have h6 := Real.sqrt_nonneg 2
      nlinarith
    have h4 : ‖w‖ ^ 2 ≤ 1 := by
      have := norm_nonneg w
      nlinarith
    linarith
  have hz0 : z ≠ 0 := by
    intro hz00
    have hc : Multiset.card (derivative p).roots = p.natDegree - 1 := by
      rw [← hdn]
      exact splits_iff_card_roots.1 (IsAlgClosed.splits _)
    obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.1
      (show 0 < Multiset.card (derivative p).roots by omega)
    have := hH w hw
    rw [hz00] at this
    simp at this
    linarith
  obtain ⟨n, hn⟩ : ∃ n, n = p.natDegree := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℂ, e = p.roots.prod := ⟨_, rfl⟩
  rw [← hn] at hp hdn
  have hcoef : (-1 : ℂ) ^ n * p.coeff 0 = p.coeff n * e := by
    have h1 := (IsAlgClosed.splits p).coeff_zero_eq_leadingCoeff_mul_prod_roots
    rw [h1, leadingCoeff, ← hn, ← he]
    have h2 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_pow]
      simp
    linear_combination (p.coeff n * e) * h2
  have he1 : ‖e‖ ≤ 1 := by
    rw [he]
    exact norm_prod_le _ hroots
  have hpair := pairing_Spoly n hp p hn.symm z e hcoef
  have hzr : p.eval z = 0 := (mem_roots hp0).1 hz
  rw [hzr, mul_zero] at hpair
  have hSd := natDegree_Spoly n hp z e hz0
  have hS0 : Spoly n z e ≠ 0 := by
    intro h
    rw [h] at hSd
    simp at hSd
    omega
  refine grace (-2 * (starRingEnd ℂ) z) (1 - ‖z‖ ^ 2) (n - 1) (derivative p) (Spoly n z e)
    hdn hSd hd0 hS0 hH ?_ hpair
  intro w hw
  rw [re_iff]
  by_contra hlt
  push Not at hlt
  have hr : (Spoly n z e).eval w = 0 := (mem_roots hS0).1 hw
  unfold Spoly at hr
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_C] at hr
  have h1 : (w - z) ^ n = w ^ n - e := by linear_combination hr
  have h2 : ‖z - w‖ ^ n ≤ ‖w‖ ^ n + 1 := by
    rw [norm_sub_rev, ← norm_pow, h1]
    calc ‖w ^ n - e‖ ≤ ‖w ^ n‖ + ‖e‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_pow]; linarith
  have h3 := pow_lt n hp ‖z - w‖ ‖w‖ (norm_nonneg _) (norm_nonneg _) (by linarith)
  linarith

end SendovAux

theorem OMA.solution : type_of% @OMA.S_mo_188654.main := by
  intro p hp hroots z hz
  exact SendovAux.sendov p hp hroots z hz
