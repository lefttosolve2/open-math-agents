import OMAStatements.S_mo_157293

open MeasureTheory OMA.S_mo_157293 in
theorem OMA.solution : type_of% @OMA.S_mo_157293.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ _ _ _ μ _ q hq h0 hmul
    have hinv : ∀ x, q x * q (-x) = 1 := by
      intro x
      rw [← hmul, add_neg_cancel, h0]
    have hint : ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
        Integrable (fun x => f x * q (-x)) μ := by
      intro f hf hfc
      exact (hf.mul (hq.comp continuous_neg)).integrable_of_hasCompactSupport hfc.mul_right
    refine ⟨?_, hint, ?_, ?_⟩
    · intro x hx
      have := hinv x
      rw [hx, zero_mul] at this
      exact zero_ne_one this
    · intro f g hf hfc hg hgc a b
      unfold laplace
      have e : (fun x => (a * f x + b * g x) * q (-x)) =
          fun x => a * (f x * q (-x)) + b * (g x * q (-x)) := by
        funext x; ring
      rw [e, integral_add ((hint f hf hfc).const_mul a) ((hint g hg hgc).const_mul b),
        integral_const_mul, integral_const_mul]
    · intro hn f
      unfold laplace
      congr 1
      funext x
      congr 1
      have h1 : star (q x) * q x = 1 := by
        have := Complex.conj_mul' (q x)
        rw [hn x] at this
        simpa using this
      have h2 := hinv x
      calc q (-x) = (star (q x) * q x) * q (-x) := by rw [h1, one_mul]
        _ = star (q x) * (q x * q (-x)) := by ring
        _ = star (q x) := by rw [h2, mul_one]
  · intro n z
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold weight
      fun_prop
    · simp [weight]
    · intro x y
      simp only [weight, Pi.add_apply, Complex.ofReal_add]
      rw [← Complex.exp_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    · intro f
      unfold laplace weight
      congr 1
      funext x
      congr 2
      simp [Finset.sum_neg_distrib]
  · intro s f
    unfold laplace
    congr 1
    funext x
    congr 2
    simp
