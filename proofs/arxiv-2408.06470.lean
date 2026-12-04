import OMAStatements.S_arxiv_2408_06470

namespace OMA.P_arxiv_2408_06470

open OMA.S_arxiv_2408_06470 NormedSpace

theorem solution :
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
  intro X _ _ _ _ Xh _ K Kh S _ _ _ _ _ hKS f fh ell u uh q alpha L
    huK huhKh huhS hq halpha _ hvi_h hmon hLpos hLlip
  dsimp only
  let q' : ℝ := q / (q - 1)
  let Rh : ℝ := max ‖u‖ ‖uh‖
  let C : ℝ := (1 / q') * (2 / (q * alpha)) ^ (1 / (q - 1)) * L Rh ^ q'
  have hq_pos : 0 < q := by linarith
  have hqm1_pos : 0 < q - 1 := by linarith
  have hq'_pos : 0 < q' := div_pos hq_pos hqm1_pos
  have hconj : q.HolderConjugate q' := by
    refine Real.holderConjugate_iff.mpr ⟨hq, ?_⟩
    dsimp only [q']
    field_simp [hq_pos.ne', hqm1_pos.ne']
    ring
  have hRh_nn : 0 ≤ Rh := le_max_of_le_left (norm_nonneg u)
  have hLRh_pos : 0 < L Rh := hLpos Rh hRh_nn
  have hpt : ∀ vh ∈ Kh,
      alpha / 2 * ‖u - uh‖ ^ q - (f u - ell) (u - uh) ≤
        (f u - ell) (vh - u) + (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q' := by
    intro vh hvh
    have h1 : alpha * ‖u - uh‖ ^ q ≤ (f u - f uh) (u - uh) := hmon u (hKS huK) uh huhS
    have h2 : ell (vh - uh) ≤ fh uh (vh - uh) := hvi_h vh hvh
    have hsplit : (f u - f uh) (u - uh) =
        (f u - ell) (u - uh) + (f u - ell) (vh - u) + (f uh - fh uh) (uh - vh) +
        (ell (vh - uh) - fh uh (vh - uh)) + (f uh - f u) (vh - u) := by
      simp only [sub_apply, map_sub]
      ring
    have hlip : (f uh - f u) (vh - u) ≤ L Rh * ‖u - uh‖ * ‖vh - u‖ := by
      have hbd1 : (f uh - f u) (vh - u) ≤ ‖f uh - f u‖ * ‖vh - u‖ :=
        (le_abs_self _).trans ((f uh - f u).le_opNorm (vh - u))
      have hbd2 : ‖f uh - f u‖ ≤ L Rh * ‖uh - u‖ :=
        hLlip Rh uh huhS u (hKS huK) (le_max_right _ _) (le_max_left _ _)
      rw [norm_sub_rev uh u] at hbd2
      calc (f uh - f u) (vh - u) ≤ ‖f uh - f u‖ * ‖vh - u‖ := hbd1
        _ ≤ (L Rh * ‖u - uh‖) * ‖vh - u‖ := mul_le_mul_of_nonneg_right hbd2 (norm_nonneg _)
    have hyoung : L Rh * ‖u - uh‖ * ‖vh - u‖ ≤ alpha / 2 * ‖u - uh‖ ^ q + C * ‖vh - u‖ ^ q' := by
      let k : ℝ := (q * alpha / 2) ^ (1 / q)
      have hk_pos : 0 < k := Real.rpow_pos_of_pos (by positivity) _
      let a : ℝ := k * ‖u - uh‖
      let b : ℝ := k⁻¹ * (L Rh * ‖vh - u‖)
      have ha_nn : 0 ≤ a := mul_nonneg hk_pos.le (norm_nonneg _)
      have hb_nn : 0 ≤ b := mul_nonneg (inv_nonneg.mpr hk_pos.le)
        (mul_nonneg hLRh_pos.le (norm_nonneg _))
      have hy := Real.young_inequality_of_nonneg ha_nn hb_nn hconj
      have hab : a * b = L Rh * ‖u - uh‖ * ‖vh - u‖ := by
        dsimp only [a, b]
        field_simp [hk_pos.ne']
      have haq : a ^ q / q = alpha / 2 * ‖u - uh‖ ^ q := by
        dsimp only [a, k]
        rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (norm_nonneg _),
          ← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
        field_simp [hq_pos.ne']
      have hbq' : b ^ q' / q' = C * ‖vh - u‖ ^ q' := by
        dsimp only [b, k, C]
        have hk_inv : ((q * alpha / 2) ^ (1 / q))⁻¹ = (2 / (q * alpha)) ^ (1 / q) := by
          rw [← Real.inv_rpow (by positivity), inv_div]
        rw [hk_inv, Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
          (mul_nonneg hLRh_pos.le (norm_nonneg _)),
          Real.mul_rpow hLRh_pos.le (norm_nonneg _),
          ← Real.rpow_mul (by positivity)]
        have hexp : 1 / q * q' = 1 / (q - 1) := by
          dsimp only [q']
          field_simp [hq_pos.ne', hqm1_pos.ne']
        rw [hexp]
        ring
      rw [hab, haq, hbq'] at hy
      exact hy
    linarith
  have hne : ((fun vh : X => (f u - ell) (vh - u) +
      (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q') '' Kh).Nonempty :=
    ⟨_, uh, huhKh, rfl⟩
  have hle_inf : alpha / 2 * ‖u - uh‖ ^ q - (f u - ell) (u - uh) ≤
      sInf ((fun vh : X => (f u - ell) (vh - u) +
        (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q') '' Kh) := by
    refine le_csInf hne ?_
    rintro _ ⟨vh, hvh, rfl⟩
    exact hpt vh hvh
  dsimp only [q', Rh, C] at hle_inf
  linarith

end OMA.P_arxiv_2408_06470

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06470.main := OMA.P_arxiv_2408_06470.solution
