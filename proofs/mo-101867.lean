import OMAStatements.S_mo_101867

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_101867.main := by
  intro X A _ μ _ L hI hI2 hN hex hC a
  let m : A → ℝ := fun a => ∫ x, L a x ∂μ
  let s : A → ℝ := fun a => ∫ x, L a x ^ 2 ∂μ
  have hn (b) : 0 ≤ m b := integral_nonneg_of_ae (hN b)
  have hj (b) : m b ^ 2 ≤ s b := by
    have hLp : MemLp (L b) 2 μ := (memLp_two_iff_integrable_sq (hI b).aestronglyMeasurable).mpr (hI2 b)
    have h := variance_nonneg (X := L b) (μ := μ)
    rw [variance_eq_sub hLp] at h
    exact sub_nonneg.mp h
  have he (b) (hb : ∀ d, m b ≤ m d) : s b = m b ^ 2 := by
    obtain ⟨c,hc⟩ := hC b hb
    have hm : m b = c := by
      dsimp [m]
      rw [integral_congr_ae hc, integral_const]
      simp
    have hs : s b = c^2 := by
      dsimp [s]
      have hc' : (fun x => L b x ^ 2) =ᵐ[μ] (fun _ => c^2) := hc.mono fun _ hx => congrArg (fun x : ℝ => x^2) hx
      rw [integral_congr_ae hc', integral_const]
      simp
    rw [hm, hs]
  constructor
  · intro h b
    change s a ≤ s b
    rw [he a h]
    exact (pow_le_pow_left₀ (hn a) (h b) 2).trans (hj b)
  · intro h b
    obtain ⟨a₀,h₀⟩ := hex
    have e : m a ^ 2 ≤ m a₀ ^ 2 := (hj a).trans ((h a₀).trans_eq (he a₀ h₀))
    exact (le_of_pow_le_pow_left₀ two_ne_zero (hn a₀) e).trans (h₀ b)
