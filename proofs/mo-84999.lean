import OMAStatements.S_mo_84999

open OMA.S_mo_84999

section Aux

variable {X : Type} [Fintype X]

lemma sum_prod_pow (P : X → ℝ) (n : ℕ) :
    ∑ x : Fin n → X, ∏ i, P (x i) = (∑ x, P x) ^ n := by
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset X)) (fun _ j => P j)
  rw [Fintype.piFinset_univ] at this
  simpa using this.symm

lemma bhatt_lt (p q : X → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hsp : ∑ x, p x = 1) (hsq : ∑ x, q x = 1) (hne : p ≠ q) :
    -2 * Real.log (∑ x, Real.sqrt (p x * q x)) < ∑ x, p x * Real.log (p x / q x) := by
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hsp
  set B := ∑ x, Real.sqrt (p x * q x) with hB
  have hBpos : 0 < B :=
    Finset.sum_pos (fun x _ => Real.sqrt_pos.2 (mul_pos (hp x) (hq x))) Finset.univ_nonempty
  set y : X → ℝ := fun x => Real.sqrt (q x / p x) / B with hy
  have hypos : ∀ x, 0 < y x := fun x =>
    div_pos (Real.sqrt_pos.2 (div_pos (hq x) (hp x))) hBpos
  have hpy : ∀ x, p x * y x = Real.sqrt (p x * q x) / B := by
    intro x
    have h1 : Real.sqrt (p x * q x) = p x * Real.sqrt (q x / p x) := by
      rw [show p x * q x = (p x) ^ 2 * (q x / p x) by field_simp,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hp x).le]
    rw [h1, hy]
    ring
  have hsumpy : ∑ x, p x * y x = 1 := by
    simp_rw [hpy, ← Finset.sum_div]
    exact div_self hBpos.ne'
  have hlogy : ∀ x, Real.log (y x) = Real.log (q x / p x) / 2 - Real.log B := by
    intro x
    rw [hy]
    simp only
    rw [Real.log_div (Real.sqrt_pos.2 (div_pos (hq x) (hp x))).ne' hBpos.ne',
      Real.log_sqrt (div_pos (hq x) (hp x)).le]
  have hex : ∃ x, y x ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have hq' : ∀ x, q x = B ^ 2 * p x := by
      intro x
      have h := hcon x
      rw [hy] at h
      simp only at h
      have h2 : Real.sqrt (q x / p x) = B := by
        field_simp at h
        linarith
      have h3 : q x / p x = B ^ 2 := by
        rw [← h2, Real.sq_sqrt (div_pos (hq x) (hp x)).le]
      have h4 := (div_eq_iff (hp x).ne').1 h3
      linarith
    have hB2 : B ^ 2 = 1 := by
      have : ∑ x, q x = B ^ 2 * ∑ x, p x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun x _ => hq' x)
      rw [hsq, hsp] at this
      linarith
    apply hne
    funext x
    rw [hq' x, hB2]
    ring
  obtain ⟨x0, hx0⟩ := hex
  have hlt : ∑ x, p x * Real.log (y x) < ∑ x, p x * (y x - 1) := by
    apply Finset.sum_lt_sum
    · intro x _
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hypos x)) (hp x).le
    · exact ⟨x0, Finset.mem_univ _,
        mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (hypos x0) hx0) (hp x0)⟩
  have hrhs : ∑ x, p x * (y x - 1) = 0 := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hsumpy, hsp]
    ring
  have hlhs : ∑ x, p x * Real.log (y x)
      = -(∑ x, p x * Real.log (p x / q x)) / 2 - Real.log B := by
    simp_rw [hlogy, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsp]
    have : ∀ x, p x * (Real.log (q x / p x) / 2)
        = -(p x * Real.log (p x / q x)) / 2 := by
      intro x
      rw [Real.log_div (hq x).ne' (hp x).ne', Real.log_div (hp x).ne' (hq x).ne']
      ring
    simp_rw [this]
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    ring
  rw [hlhs, hrhs] at hlt
  linarith

end Aux

theorem OMA.solution : type_of% @OMA.S_mo_84999.main := by
  intro X _ _ P₁ P₂ h1 h2 hs1 hs2 hne π₁ π₂ hπ₁ hπ₂
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hs1
  set B := ∑ x, Real.sqrt (P₁ x * P₂ x) with hB
  have hBpos : 0 < B :=
    Finset.sum_pos (fun x _ => Real.sqrt_pos.2 (mul_pos (h1 x) (h2 x))) Finset.univ_nonempty
  refine ⟨-2 * Real.log B, ?_, ?_⟩
  · apply lt_min
    · exact bhatt_lt P₁ P₂ h1 h2 hs1 hs2 hne
    · have := bhatt_lt P₂ P₁ h2 h1 hs2 hs1 (Ne.symm hne)
      have hsw : ∑ x, Real.sqrt (P₂ x * P₁ x) = B :=
        Finset.sum_congr rfl (fun x _ => by rw [mul_comm])
      rw [hsw] at this
      exact this
  · intro n A
    set α := ∑ x ∈ Aᶜ, ∏ i, P₁ (x i) with hα
    set β := ∑ x ∈ A, ∏ i, P₂ (x i) with hβ
    have hf0 : ∀ x : Fin n → X, 0 ≤ ∏ i, P₁ (x i) :=
      fun x => Finset.prod_nonneg (fun i _ => (h1 _).le)
    have hg0 : ∀ x : Fin n → X, 0 ≤ ∏ i, P₂ (x i) :=
      fun x => Finset.prod_nonneg (fun i _ => (h2 _).le)
    have hsf : ∑ x : Fin n → X, ∏ i, P₁ (x i) = 1 := by
      rw [sum_prod_pow, hs1, one_pow]
    have hsg : ∑ x : Fin n → X, ∏ i, P₂ (x i) = 1 := by
      rw [sum_prod_pow, hs2, one_pow]
    have hBn : B ^ n = ∑ x : Fin n → X,
        Real.sqrt (∏ i, P₁ (x i)) * Real.sqrt (∏ i, P₂ (x i)) := by
      rw [hB, ← sum_prod_pow]
      apply Finset.sum_congr rfl
      intro x _
      rw [Real.sqrt_prod _ (fun i _ => (h1 _).le), Real.sqrt_prod _ (fun i _ => (h2 _).le),
        ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [Real.sqrt_mul (h1 _).le]
    have hα0 : 0 ≤ α := Finset.sum_nonneg (fun x _ => hf0 x)
    have hβ0 : 0 ≤ β := Finset.sum_nonneg (fun x _ => hg0 x)
    have hAc : ∑ x ∈ Aᶜ, Real.sqrt (∏ i, P₁ (x i)) * Real.sqrt (∏ i, P₂ (x i))
        ≤ Real.sqrt α := by
      refine (Real.sum_sqrt_mul_sqrt_le _ hf0 hg0).trans ?_
      have : ∑ x ∈ Aᶜ, ∏ i, P₂ (x i) ≤ 1 := by
        rw [← hsg]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => hg0 x)
      have h3 : Real.sqrt (∑ x ∈ Aᶜ, ∏ i, P₂ (x i)) ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt this
      calc _ ≤ Real.sqrt α * 1 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = Real.sqrt α := mul_one _
    have hAA : ∑ x ∈ A, Real.sqrt (∏ i, P₁ (x i)) * Real.sqrt (∏ i, P₂ (x i))
        ≤ Real.sqrt β := by
      refine (Real.sum_sqrt_mul_sqrt_le _ hf0 hg0).trans ?_
      have : ∑ x ∈ A, ∏ i, P₁ (x i) ≤ 1 := by
        rw [← hsf]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => hf0 x)
      have h3 : Real.sqrt (∑ x ∈ A, ∏ i, P₁ (x i)) ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt this
      calc _ ≤ 1 * Real.sqrt β := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
        _ = Real.sqrt β := one_mul _
    have hsplit : B ^ n ≤ Real.sqrt α + Real.sqrt β := by
      rw [hBn, ← Finset.sum_add_sum_compl A]
      linarith
    have hBn0 : 0 ≤ B ^ n := pow_nonneg hBpos.le n
    have hsq : (B ^ n) ^ 2 ≤ 2 * (α + β) := by
      have h4 : (B ^ n) ^ 2 ≤ (Real.sqrt α + Real.sqrt β) ^ 2 :=
        pow_le_pow_left₀ hBn0 hsplit 2
      have h5 := Real.sq_sqrt hα0
      have h6 := Real.sq_sqrt hβ0
      nlinarith [sq_nonneg (Real.sqrt α - Real.sqrt β)]
    have hexp : Real.exp (-((n : ℝ) * (-2 * Real.log B))) = (B ^ n) ^ 2 := by
      have : -((n : ℝ) * (-2 * Real.log B)) = (n : ℝ) * (Real.log B + Real.log B) := by ring
      rw [this, Real.exp_nat_mul, Real.exp_add, Real.exp_log hBpos, ← pow_two, ← pow_mul,
        ← pow_mul, mul_comm]
    rw [hexp]
    have hm1 : min π₁ π₂ ≤ π₁ := min_le_left _ _
    have hm2 : min π₁ π₂ ≤ π₂ := min_le_right _ _
    have hmpos : 0 < min π₁ π₂ := lt_min hπ₁ hπ₂
    calc min π₁ π₂ / 2 * (B ^ n) ^ 2 ≤ min π₁ π₂ / 2 * (2 * (α + β)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = min π₁ π₂ * α + min π₁ π₂ * β := by ring
      _ ≤ π₁ * α + π₂ * β :=
          add_le_add (mul_le_mul_of_nonneg_right hm1 hα0) (mul_le_mul_of_nonneg_right hm2 hβ0)
