import OMAStatements.S_mo_298732

open OMA.S_mo_298732

namespace OMA.P_mo_298732

private lemma convex_probSimplex (N : ℕ) : Convex ℝ (probSimplex N) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

private lemma part1 (N : ℕ) (f : (Fin N → ℝ) → ℝ) (hf : InClassF f) (t : ℝ) :
    Convex ℝ {x ∈ probSimplex N | t ≤ f x} ∧ Convex ℝ {x ∈ probSimplex N | f x ≤ t} := by
  rcases hf with ⟨_, hEq, hLt, _⟩
  constructor
  · intro x hx y hy a b ha hb hab
    refine ⟨convex_probSimplex N hx.1 hy.1 ha hb hab, ?_⟩
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1, zero_smul, one_smul, zero_add]
      exact hy.2
    · by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        rw [ha1, hb0, one_smul, zero_smul, add_zero]
        exact hx.2
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have ha_lt1 : a < 1 := by linarith [lt_of_le_of_ne hb (Ne.symm hb0)]
        have hb_eq : b = 1 - a := by linarith
        rw [hb_eq]
        rcases lt_trichotomy (f x) (f y) with hxy | hxy | hxy
        · have h := (hLt y hy.1 x hx.1 hxy (1 - a) (by linarith) (by linarith)).1
          have hcomm : (1 - a) • y + (1 - (1 - a)) • x = a • x + (1 - a) • y := by
            ext i; simp; ring
          rw [hcomm] at h
          linarith [hx.2]
        · rw [hEq x hx.1 y hy.1 hxy a ha_pos ha_lt1]
          exact hx.2
        · have h := (hLt x hx.1 y hy.1 hxy a ha_pos ha_lt1).1
          linarith [hy.2]
  · intro x hx y hy a b ha hb hab
    refine ⟨convex_probSimplex N hx.1 hy.1 ha hb hab, ?_⟩
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1, zero_smul, one_smul, zero_add]
      exact hy.2
    · by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        rw [ha1, hb0, one_smul, zero_smul, add_zero]
        exact hx.2
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have ha_lt1 : a < 1 := by linarith [lt_of_le_of_ne hb (Ne.symm hb0)]
        have hb_eq : b = 1 - a := by linarith
        rw [hb_eq]
        rcases lt_trichotomy (f x) (f y) with hxy | hxy | hxy
        · have h := (hLt y hy.1 x hx.1 hxy (1 - a) (by linarith) (by linarith)).2
          have hcomm : (1 - a) • y + (1 - (1 - a)) • x = a • x + (1 - a) • y := by
            ext i; simp; ring
          rw [hcomm] at h
          linarith [hy.2]
        · rw [hEq x hx.1 y hy.1 hxy a ha_pos ha_lt1]
          exact hx.2
        · have h := (hLt x hx.1 y hy.1 hxy a ha_pos ha_lt1).2
          linarith [hx.2]

private lemma part2 (N : ℕ) (c : Fin N → ℝ) (d : ℝ) (hc : ∃ i, c i ≠ 0) :
    InClassF (fun x : Fin N → ℝ => (∑ i : Fin N, c i * x i) + d) := by
  have hcomb : ∀ (x y : Fin N → ℝ) (lam : ℝ),
      (∑ i : Fin N, c i * (lam • x + (1 - lam) • y) i) + d =
        lam * ((∑ i : Fin N, c i * x i) + d) + (1 - lam) * ((∑ i : Fin N, c i * y i) + d) := by
    intro x y lam
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ i : Fin N, c i * (lam * x i + (1 - lam) * y i)) =
        lam * (∑ i : Fin N, c i * x i) + (1 - lam) * (∑ i : Fin N, c i * y i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Continuous.add _ continuous_const
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  · intro x _ y _ hxy lam _ _
    dsimp only at hxy ⊢
    rw [hcomb, ← hxy]
    ring
  · intro x _ y _ hlt lam h0 h1
    dsimp only at hlt ⊢
    rw [hcomb]
    constructor <;> nlinarith
  · rcases hc with ⟨i₀, hi₀⟩
    refine ⟨Pi.single (M := fun _ => ℝ) i₀ 1, ?_, 0, ?_, ?_⟩
    · refine ⟨fun j => ?_, ?_⟩
      · by_cases h : j = i₀ <;> simp [h]
      · simp
    · exact ⟨fun _ => le_refl 0, by simp⟩
    · dsimp only
      have hsum : (∑ i : Fin N, c i * Pi.single (M := fun _ => ℝ) i₀ (1 : ℝ) i) = c i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsum]
      simp [hi₀]

private lemma part3 (N : ℕ) (f : (Fin N → ℝ) → ℝ) (hf : InClassF f)
    (A : Set (Fin N → ℝ)) (hA : A ⊆ probSimplex N)
    (x u v : Fin N → ℝ) (hu : u ∈ A) (hv : v ∈ A)
    (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (hx : x = lam • u + (1 - lam) • v)
    (hmax : ∀ y ∈ A, f y ≤ f x) : f u = f x ∧ f v = f x := by
  rcases hf with ⟨_, hEq, hLt, _⟩
  have hu_le : f u ≤ f x := hmax u hu
  have hv_le : f v ≤ f x := hmax v hv
  rcases lt_trichotomy (f u) (f v) with huv | huv | huv
  · have h := (hLt v (hA hv) u (hA hu) huv (1 - lam) (by linarith) (by linarith)).2
    have hcomm : (1 - lam) • v + (1 - (1 - lam)) • u = x := by
      rw [hx]; ext i; simp; ring
    rw [hcomm] at h
    linarith
  · have h := hEq u (hA hu) v (hA hv) huv lam h0 h1
    rw [← hx] at h
    exact ⟨h.symm, by linarith⟩
  · have h := (hLt u (hA hu) v (hA hv) huv lam h0 h1).2
    rw [← hx] at h
    linarith

private lemma part4 (N : ℕ) (x₁ x₂ : Fin N → ℝ)
    (_hx₁ : x₁ ∈ probSimplex N) (_hx₂ : x₂ ∈ probSimplex N) (hne : x₁ ≠ x₂) :
    (¬ ∃ f : (Fin N → ℝ) → ℝ, InClassF f ∧
      IsStrictMaxOn f (segment ℝ x₁ x₂) x₁ ∧ IsStrictMaxOn f (segment ℝ x₁ x₂) x₂) ∧
    (∃ f : (Fin N → ℝ) → ℝ, InClassF f ∧ IsStrictMaxOn f (segment ℝ x₁ x₂) x₁) := by
  constructor
  · rintro ⟨f, _, hm₁, hm₂⟩
    have h12 : f x₂ < f x₁ := hm₁.2 x₂ (right_mem_segment ℝ x₁ x₂) hne.symm
    have h21 : f x₁ < f x₂ := hm₂.2 x₁ (left_mem_segment ℝ x₁ x₂) hne
    linarith
  · let c : Fin N → ℝ := fun i => x₁ i - x₂ i
    have hc : ∃ i, c i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      exact sub_eq_zero.mp (hall i)
    refine ⟨fun x => (∑ i : Fin N, c i * x i) + 0, part2 N c 0 hc, ?_⟩
    refine ⟨left_mem_segment ℝ x₁ x₂, ?_⟩
    intro y hy hyne
    rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
    have hb_pos : 0 < b := by
      by_contra hbn
      have hb0 : b = 0 := by linarith
      have ha1 : a = 1 := by linarith
      apply hyne
      rw [ha1, hb0, one_smul, zero_smul, add_zero]
    have hsum_pos : 0 < ∑ i : Fin N, (x₁ i - x₂ i) ^ 2 := by
      rcases hc with ⟨i₀, hi₀⟩
      have hi₀_pos : 0 < (x₁ i₀ - x₂ i₀) ^ 2 := sq_pos_of_ne_zero hi₀
      have hge : (x₁ i₀ - x₂ i₀) ^ 2 ≤ ∑ i : Fin N, (x₁ i - x₂ i) ^ 2 :=
        Finset.single_le_sum (f := fun i => (x₁ i - x₂ i) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
      linarith
    have hdiff : ((∑ i : Fin N, c i * x₁ i) + 0) -
        ((∑ i : Fin N, c i * (a • x₁ + b • x₂) i) + 0) =
        b * ∑ i : Fin N, (x₁ i - x₂ i) ^ 2 := by
      simp only [add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      dsimp [c]
      ring
    have hpos : 0 < b * ∑ i : Fin N, (x₁ i - x₂ i) ^ 2 := mul_pos hb_pos hsum_pos
    linarith

end OMA.P_mo_298732

theorem OMA.solution : type_of% @OMA.S_mo_298732.main :=
  ⟨OMA.P_mo_298732.part1, OMA.P_mo_298732.part2, OMA.P_mo_298732.part3, OMA.P_mo_298732.part4⟩
