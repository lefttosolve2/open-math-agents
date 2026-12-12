import OMAStatements.S_mo_162697
import Mathlib

/-!
Every part is elementary algebra on bilinear forms.
Part 1: the three increments at `t = 0` are linear in `h`, and the constraint on the slopes
gives the conservation law.  Part 2: componentwise verification on the product; the vector
`(u, 0)` shows that the product is not of Einstein-product type.  Part 3: sums of squares.
Part 4: explicit evaluation on `((0,0),1)` and `((1,0),0)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_162697.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam R₀ f₀ gNormSq R_val f_val gradSq h hR hf hg t
    obtain ⟨dR, df, dg, h1, h2, h3, h4⟩ := h 0
    have e1 := h1 t
    have e2 := h2 t
    have e3 := h3 t
    rw [zero_add] at e1 e2 e3
    subst hR hf hg
    linear_combination e1 + e3 - 2 * lam * e2 + t * h4
  · intro V₁ V₂ _ _ _ _ lam g₁ Ric₁ H₁ g₂ Ric₂ H₂ hg₁ _ _ hg₂ hR₂ _ pd₁ pd₂ nn₁ nn₂ s₁ s₂
    have zg₁ : ∀ y : V₁, g₁ 0 y = 0 := fun y => by
      have h := hg₁.2.1 0 0 y
      rwa [zero_smul, zero_mul] at h
    have zg₂ : ∀ y : V₂, g₂ 0 y = 0 := fun y => by
      have h := hg₂.2.1 0 0 y
      rwa [zero_smul, zero_mul] at h
    have zR₂ : ∀ y : V₂, Ric₂ 0 y = 0 := fun y => by
      have h := hR₂.2.1 0 0 y
      rwa [zero_smul, zero_mul] at h
    refine ⟨⟨fun x₁ x₂ y => ?_, fun c x y => ?_, fun x y => ?_⟩, ?_, ?_, ⟨s₁.1, fun x y => ?_⟩, ?_⟩
    · show g₁ (x₁ + x₂).1 y.1 + g₂ (x₁ + x₂).2 y.2 =
        (g₁ x₁.1 y.1 + g₂ x₁.2 y.2) + (g₁ x₂.1 y.1 + g₂ x₂.2 y.2)
      rw [Prod.fst_add, Prod.snd_add, hg₁.1, hg₂.1]
      ring
    · show g₁ (c • x).1 y.1 + g₂ (c • x).2 y.2 = c * (g₁ x.1 y.1 + g₂ x.2 y.2)
      rw [Prod.smul_fst, Prod.smul_snd, hg₁.2.1, hg₂.2.1]
      ring
    · show g₁ x.1 y.1 + g₂ x.2 y.2 = g₁ y.1 x.1 + g₂ y.2 x.2
      rw [hg₁.2.2 x.1 y.1, hg₂.2.2 x.2 y.2]
    · intro x hx
      show 0 < g₁ x.1 x.1 + g₂ x.2 x.2
      have n1 : 0 ≤ g₁ x.1 x.1 := by
        by_cases h : x.1 = 0
        · exact le_of_eq (by rw [h, zg₁])
        · exact (pd₁ _ h).le
      have n2 : 0 ≤ g₂ x.2 x.2 := by
        by_cases h : x.2 = 0
        · exact le_of_eq (by rw [h, zg₂])
        · exact (pd₂ _ h).le
      have hx' : ¬ (x.1 = 0) ∨ ¬ (x.2 = 0) := by
        by_contra hc
        simp only [not_or, not_not] at hc
        exact hx (Prod.ext hc.1 hc.2)
      rcases hx' with h | h
      · have := pd₁ _ h
        linarith
      · have := pd₂ _ h
        linarith
    · intro x
      show 0 ≤ Ric₁ x.1 x.1 + Ric₂ x.2 x.2
      exact add_nonneg (nn₁ _) (nn₂ _)
    · show Ric₁ x.1 y.1 + Ric₂ x.2 y.2 + (H₁ x.1 y.1 + H₂ x.2 y.2) =
        lam * (g₁ x.1 y.1 + g₂ x.2 y.2)
      linear_combination s₁.2 x.1 y.1 + s₂.2 x.2 y.2
    · rintro ⟨u, hu0, hu1⟩ hE
      have h := hE (u, 0)
      have e1 : OMA.S_mo_162697.prodBilinear Ric₁ Ric₂ (u, 0) (u, 0) = Ric₁ u u := by
        show Ric₁ u u + Ric₂ 0 0 = Ric₁ u u
        rw [zR₂, add_zero]
      have e2 : OMA.S_mo_162697.prodBilinear g₁ g₂ (u, 0) (u, 0) = g₁ u u := by
        show g₁ u u + g₂ 0 0 = g₁ u u
        rw [zg₂, add_zero]
      rw [e1, e2] at h
      exact h.elim hu0 hu1
  · intro k lam hlam
    refine ⟨⟨fun x₁ x₂ y => ?_, fun c x y => ?_, fun x y => ?_⟩, ?_, fun x => le_refl _,
      ⟨hlam, fun x y => ?_⟩, fun x => ?_⟩
    · show ∑ i, (x₁ + x₂) i * y i = ∑ i, x₁ i * y i + ∑ i, x₂ i * y i
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by rw [Pi.add_apply, add_mul])
    · show ∑ i, (c • x) i * y i = c * ∑ i, x i * y i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc])
    · exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    · intro x hx
      show 0 < ∑ i, x i * x i
      have hne : ∃ i, x i ≠ 0 := by
        by_contra hc
        exact hx (funext fun i => not_not.mp (fun h => hc ⟨i, h⟩))
      obtain ⟨i, hi⟩ := hne
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    · exact zero_add _
    · have e : OMA.S_mo_162697.euclDot k (lam • x) (lam • x) =
          lam * lam * OMA.S_mo_162697.euclDot k x x := by
        show ∑ i, (lam • x) i * (lam • x) i = lam * lam * ∑ i, x i * x i
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring)
      rw [e]
      unfold OMA.S_mo_162697.gaussianPotential
      ring
  · intro lam hlam gP ricP hessP
    refine ⟨?_, ?_, ⟨hlam, fun x y => ?_⟩, ⟨(((0 : ℝ), (0 : ℝ)), fun _ => (1 : ℝ)), ?_, ?_⟩,
      ⟨(((1 : ℝ), (0 : ℝ)), fun _ => (0 : ℝ)), ?_, ?_⟩, ?_⟩
    · intro x hx
      show 0 < (x.1.1 * x.1.1 + x.1.2 * x.1.2) + ∑ i : Fin 1, x.2 i * x.2 i
      rw [Fin.sum_univ_one]
      have hne : ¬ (x.1.1 = 0) ∨ ¬ (x.1.2 = 0) ∨ ¬ (x.2 0 = 0) := by
        by_contra hc
        simp only [not_or, not_not] at hc
        apply hx
        refine Prod.ext (Prod.ext hc.1 hc.2.1) (funext fun i => ?_)
        rw [Subsingleton.elim i 0]
        exact hc.2.2
      have a1 := mul_self_nonneg x.1.1
      have a2 := mul_self_nonneg x.1.2
      have a3 := mul_self_nonneg (x.2 0)
      rcases hne with h | h | h
      · have := mul_self_pos.mpr h
        linarith
      · have := mul_self_pos.mpr h
        linarith
      · have := mul_self_pos.mpr h
        linarith
    · intro x
      show 0 ≤ (lam / 2 * (x.1.1 * x.1.1) + 3 * lam / 2 * (x.1.2 * x.1.2)) + 0
      have a1 := mul_self_nonneg x.1.1
      have a2 := mul_self_nonneg x.1.2
      nlinarith [mul_nonneg hlam.le a1, mul_nonneg hlam.le a2]
    · show (lam / 2 * (x.1.1 * y.1.1) + 3 * lam / 2 * (x.1.2 * y.1.2) + 0) +
          (lam / 2 * (x.1.1 * y.1.1) - lam / 2 * (x.1.2 * y.1.2) +
            lam * ∑ i : Fin 1, x.2 i * y.2 i) =
        lam * ((x.1.1 * y.1.1 + x.1.2 * y.1.2) + ∑ i : Fin 1, x.2 i * y.2 i)
      ring
    · intro h
      have h2 : (1 : ℝ) = 0 := congrFun (congrArg Prod.snd h) 0
      exact one_ne_zero h2
    · show (lam / 2 * ((0 : ℝ) * 0) + 3 * lam / 2 * ((0 : ℝ) * 0)) + 0 = 0
      ring
    · show 0 < (lam / 2 * ((1 : ℝ) * 1) + 3 * lam / 2 * ((0 : ℝ) * 0)) + 0
      linarith
    · show (lam / 2 * ((1 : ℝ) * 1) + 3 * lam / 2 * ((0 : ℝ) * 0)) + 0 <
        lam * (((1 : ℝ) * 1 + (0 : ℝ) * 0) + ∑ i : Fin 1, (0 : ℝ) * 0)
      rw [Fin.sum_univ_one]
      linarith
    · intro hE
      have h := hE (((1 : ℝ), (0 : ℝ)), fun _ => (0 : ℝ))
      have h' : (lam / 2 * ((1 : ℝ) * 1) + 3 * lam / 2 * ((0 : ℝ) * 0)) + 0 = 0 ∨
          (lam / 2 * ((1 : ℝ) * 1) + 3 * lam / 2 * ((0 : ℝ) * 0)) + 0 =
            lam * (((1 : ℝ) * 1 + (0 : ℝ) * 0) + ∑ i : Fin 1, (0 : ℝ) * 0) := h
      rw [Fin.sum_univ_one] at h'
      rcases h' with h1 | h1 <;> linarith
