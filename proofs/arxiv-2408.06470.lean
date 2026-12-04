import OMAStatements.S_arxiv_2408_06470

namespace OMA.X_arxiv_2408_06470

open NormedSpace

theorem young' (q α L x y : ℝ) (hq : 1 < q) (hα : 0 < α) (hL : 0 ≤ L) (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    L * x * y ≤ α / 2 * x ^ q +
      (1 / (q / (q - 1))) * (2 / (q * α)) ^ (1 / (q - 1)) * L ^ (q / (q - 1)) *
        y ^ (q / (q - 1)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  set c := q * α / 2 with hcdef
  have hc : 0 < c := by positivity
  set a := c ^ (1 / q) * x with ha
  set b := c ^ (-(1 / q)) * (L * y) with hb
  have ha0 : 0 ≤ a := mul_nonneg (Real.rpow_nonneg hc.le _) hx
  have hb0 : 0 ≤ b := mul_nonneg (Real.rpow_nonneg hc.le _) (mul_nonneg hL hy)
  have hab : a * b = L * x * y := by
    have : c ^ (1 / q) * c ^ (-(1 / q)) = 1 := by
      rw [← Real.rpow_add hc]; simp
    calc a * b = (c ^ (1 / q) * c ^ (-(1 / q))) * (L * x * y) := by rw [ha, hb]; ring
      _ = L * x * y := by rw [this, one_mul]
  have Y := Real.young_inequality_of_nonneg ha0 hb0 (Real.HolderConjugate.conjExponent hq)
  rw [hab] at Y
  have e1 : a ^ q / q = α / 2 * x ^ q := by
    rw [ha, Real.mul_rpow (Real.rpow_nonneg hc.le _) hx, ← Real.rpow_mul hc.le,
      show 1 / q * q = 1 by field_simp, Real.rpow_one, hcdef]
    field_simp
  have e2 : b ^ Real.conjExponent q / Real.conjExponent q =
      (1 / (q / (q - 1))) * (2 / (q * α)) ^ (1 / (q - 1)) * L ^ (q / (q - 1)) *
        y ^ (q / (q - 1)) := by
    have hce : Real.conjExponent q = q / (q - 1) := rfl
    rw [hce, hb, Real.mul_rpow (Real.rpow_nonneg hc.le _) (mul_nonneg hL hy),
      Real.mul_rpow hL hy, ← Real.rpow_mul hc.le]
    have : (2 / (q * α)) ^ (1 / (q - 1)) = c ^ (-(1 / q) * (q / (q - 1))) := by
      rw [show 2 / (q * α) = c⁻¹ by rw [hcdef]; field_simp, Real.inv_rpow hc.le,
        ← Real.rpow_neg hc.le]
      congr 1
      field_simp
    rw [this]
    ring
  rw [e1, e2] at Y
  exact Y

theorem X_main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    Function.Surjective (inclusionInDoubleDual ℝ X) →
    ∀ (Xh : Submodule ℝ X) [FiniteDimensional ℝ Xh] (K Kh S : Set X),
    IsClosed K → Convex ℝ K → IsClosed Kh → Convex ℝ Kh →
    Kh ⊆ (Xh : Set X) → K ⊆ S →
    ∀ (f fh : X → StrongDual ℝ X) (ell : StrongDual ℝ X)
      (u uh : X) (q alpha : ℝ) (L : ℝ → ℝ),
    u ∈ K → uh ∈ Kh → uh ∈ S → 1 < q → 0 < alpha →
    (∀ v ∈ K, ell (v - u) ≤ f u (v - u)) →
    (∀ vh ∈ Kh, ell (vh - uh) ≤ fh uh (vh - uh)) →
    (∀ x ∈ S, ∀ y ∈ S, alpha * ‖x - y‖ ^ q ≤ (f x - f y) (x - y)) →
    (∀ R : ℝ, 0 ≤ R → 0 < L R) →
    (∀ R : ℝ, ∀ x ∈ S, ∀ y ∈ S, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖f x - f y‖ ≤ L R * ‖x - y‖) →
    let q' := q / (q - 1)
    let Rh := max ‖u‖ ‖uh‖
    let C := (1 / q') * (2 / (q * alpha)) ^ (1 / (q - 1)) * L Rh ^ q'
    alpha / 2 * ‖u - uh‖ ^ q ≤ (f u - ell) (u - uh) +
      sInf ((fun vh : X => (f u - ell) (vh - u) +
        (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q') '' Kh) := by
  intro X _ _ _ _ Xh _ K Kh S _ _ _ _ _ hKS f fh ell u uh q alpha L hu huh huhS hq hα _ hVIh
    hmono hLpos hLip q' Rh C
  have key : ∀ vh ∈ Kh, alpha / 2 * ‖u - uh‖ ^ q - (f u - ell) (u - uh) ≤
      (f u - ell) (vh - u) + (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q' := by
    intro vh hvh
    have m := hmono u (hKS hu) uh huhS
    have d := hVIh vh hvh
    have hR : 0 ≤ Rh := le_trans (norm_nonneg u) (le_max_left _ _)
    have lip := hLip Rh u (hKS hu) uh huhS (le_max_left _ _) (le_max_right _ _)
    have cs : (f u - f uh) (u - vh) ≤ L Rh * ‖u - uh‖ * ‖vh - u‖ := by
      calc (f u - f uh) (u - vh) ≤ ‖(f u - f uh) (u - vh)‖ := le_abs_self _
        _ ≤ ‖f u - f uh‖ * ‖u - vh‖ := (f u - f uh).le_opNorm _
        _ ≤ L Rh * ‖u - uh‖ * ‖vh - u‖ := by
          rw [norm_sub_rev u vh]
          exact mul_le_mul_of_nonneg_right lip (norm_nonneg _)
    have yg := young' q alpha (L Rh) ‖u - uh‖ ‖vh - u‖ hq hα (hLpos Rh hR).le
      (norm_nonneg _) (norm_nonneg _)
    have hC : C * ‖vh - u‖ ^ q' = (1 / (q / (q - 1))) * (2 / (q * alpha)) ^ (1 / (q - 1)) *
        L Rh ^ (q / (q - 1)) * ‖vh - u‖ ^ (q / (q - 1)) := rfl
    rw [← hC] at yg
    simp only [sub_apply, map_sub] at m d cs ⊢
    linarith
  have hne : ((fun vh : X => (f u - ell) (vh - u) + (f uh - fh uh) (uh - vh) +
      C * ‖vh - u‖ ^ q') '' Kh).Nonempty := ⟨_, uh, huh, rfl⟩
  have := le_csInf hne (by rintro _ ⟨vh, hvh, rfl⟩; exact key vh hvh)
  linarith

end OMA.X_arxiv_2408_06470

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06470.main := OMA.X_arxiv_2408_06470.X_main
