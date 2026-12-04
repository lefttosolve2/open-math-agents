import OMAStatements.S_arxiv_2104_11713

namespace OMA.P_arxiv_2104_11713

open OMA.S_arxiv_2104_11713
open scoped BigOperators

private lemma charWeight_of_cong {n : ℕ} (a : Fin (n + 1) → ℕ)
    (b₀ : ℤ) (b : Fin (n + 1) → ℤ) (m : Fin (n + 1) → ℤ)
    (hm : ∀ i, b₀ = b i + m i * (a i : ℤ)) :
    CharacterWeight a b₀ b (b₀ - ∑ i, m i) := by
  intro t₀ t hrel
  set c : ℂˣ := t₀ * ∏ j, t j
  have hbi : ∀ i, b i = b₀ - m i * (a i : ℤ) := fun i => by linarith [hm i]
  have hprod : ∏ i : Fin (n + 1), t i ^ b i =
      (∏ i : Fin (n + 1), t i ^ b₀) * (∏ i : Fin (n + 1), c ^ (-m i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hbi i, sub_eq_add_neg, zpow_add]
    congr 1
    rw [← neg_mul, mul_comm (-m i) (a i : ℤ), zpow_mul, zpow_natCast, hrel i]
  rw [hprod, ← mul_assoc, Finset.prod_zpow, ← mul_zpow]
  have h2 : ∏ i : Fin (n + 1), c ^ (-m i) = c ^ (-(∑ i : Fin (n + 1), m i)) := by
    have hprod_sum : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℤ),
        ∏ i ∈ s, c ^ f i = c ^ (∑ i ∈ s, f i) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]
    rw [hprod_sum Finset.univ (fun i => -m i), Finset.sum_neg_distrib]
  rw [h2, ← zpow_add, ← sub_eq_add_neg]

private lemma dvd_of_charWeight {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : ∀ i, 2 ≤ a i)
    (b₀ : ℤ) (b : Fin (n + 1) → ℤ) (u : ℤ) (hcw : CharacterWeight a b₀ b u) :
    ∀ i, (a i : ℤ) ∣ b₀ - b i := by
  intro i₀
  have hai_pos : (0 : ℝ) < (a i₀ : ℝ) := by
    have : 0 < a i₀ := by have := ha i₀; omega
    exact_mod_cast this
  have hai_ne : (a i₀ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hai_pos
  set ζc : ℂ := Complex.exp ((2 * Real.pi * Complex.I) / (a i₀ : ℂ))
  have hζ_ne : ζc ≠ 0 := Complex.exp_ne_zero _
  let ζ : ℂˣ := Units.mk0 ζc hζ_ne
  have hζ_pow : ζ ^ a i₀ = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, ζ, Units.val_mk0, ζc]
    rw [← Complex.exp_nat_mul]
    have hmul : (a i₀ : ℂ) * ((2 * Real.pi * Complex.I) / (a i₀ : ℂ)) = 2 * Real.pi * Complex.I :=
      mul_div_cancel₀ _ hai_ne
    rw [hmul, Complex.exp_two_pi_mul_I]
  let t : Fin (n + 1) → ℂˣ := fun j => if j = i₀ then ζ else 1
  let t₀ : ℂˣ := ζ⁻¹
  have hprod_t : ∏ j : Fin (n + 1), t j = ζ := by
    rw [Finset.prod_eq_single i₀]
    · simp [t]
    · intro j _ hj; simp [t, hj]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  have hprod_all : t₀ * ∏ j : Fin (n + 1), t j = 1 := by
    rw [hprod_t]
    exact inv_mul_cancel ζ
  have hrel : ∀ i, t i ^ a i = t₀ * ∏ j, t j := by
    intro i
    rw [hprod_all]
    by_cases hi : i = i₀
    · subst hi; simp [t, hζ_pow]
    · simp [t, hi]
  have hEq := hcw t₀ t hrel
  rw [hprod_all, one_zpow] at hEq
  have hprod_b : ∏ i : Fin (n + 1), t i ^ b i = ζ ^ b i₀ := by
    rw [Finset.prod_eq_single i₀]
    · simp [t]
    · intro j _ hj; simp [t, hj]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  rw [hprod_b] at hEq
  have hζ_diff : ζ ^ (b₀ - b i₀) = 1 := by
    have h1 : t₀ ^ b₀ * ζ ^ b i₀ = ζ ^ (b i₀ - b₀) := by
      simp only [t₀, inv_zpow, ← zpow_neg, ← zpow_add]
      congr 1; ring
    rw [h1] at hEq
    have h2 : (ζ ^ (b i₀ - b₀))⁻¹ = 1 := by rw [hEq, inv_one]
    rw [← zpow_neg, neg_sub] at h2
    exact h2
  have hexp1 : Complex.exp (((b₀ - b i₀ : ℤ) : ℂ) * ((2 * Real.pi * Complex.I) / (a i₀ : ℂ))) = 1 := by
    have hval := congrArg Units.val hζ_diff
    simp only [Units.val_zpow_eq_zpow_val, Units.val_one, ζ, Units.val_mk0, ζc] at hval
    rwa [← Complex.exp_int_mul] at hval
  rw [Complex.exp_eq_one_iff] at hexp1
  rcases hexp1 with ⟨k, hk⟩
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : ((b₀ - b i₀ : ℤ) : ℂ) / (a i₀ : ℂ) * (2 * Real.pi * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    calc ((b₀ - b i₀ : ℤ) : ℂ) / (a i₀ : ℂ) * (2 * Real.pi * Complex.I)
        = ((b₀ - b i₀ : ℤ) : ℂ) * ((2 * Real.pi * Complex.I) / (a i₀ : ℂ)) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
  have hdiv : ((b₀ - b i₀ : ℤ) : ℂ) / (a i₀ : ℂ) = (k : ℂ) :=
    mul_right_cancel₀ h2pi_ne hmul
  have heqC : ((b₀ - b i₀ : ℤ) : ℂ) = (k : ℂ) * (a i₀ : ℂ) := by
    have := congrArg (· * (a i₀ : ℂ)) hdiv
    simpa [div_mul_cancel₀ _ hai_ne] using this
  have heqZ : b₀ - b i₀ = k * (a i₀ : ℤ) := by
    exact_mod_cast heqC
  exact ⟨k, by linarith⟩

theorem solution : type_of% @OMA.S_arxiv_2104_11713.main := by
  intro n a ha b₀ b
  refine ⟨?_, fun m hm => charWeight_of_cong a b₀ b m hm⟩
  constructor
  · rintro ⟨u, hu⟩
    exact dvd_of_charWeight a ha b₀ b u hu
  · intro hdvd
    choose m hm using hdvd
    refine ⟨b₀ - ∑ i, m i, charWeight_of_cong a b₀ b m fun i => ?_⟩
    linarith [hm i]

end OMA.P_arxiv_2104_11713

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11713.main :=
  OMA.P_arxiv_2104_11713.solution
