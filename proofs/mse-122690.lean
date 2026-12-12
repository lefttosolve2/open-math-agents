import OMAStatements.S_mse_122690

/-!
# mse-122690: certificates for the symmetric difference and its complement

A certificate `(u, v, a, b)` accepted by `combine` forces `a = [L x]` and `b = [M x]` (the verifier
`A a` only accepts witnesses for the true answer, and likewise for `B b`), and `combine` then checks
`answer = a xor b`, which is exactly the displayed condition. Conversely, the witnesses for the true
values of `L x` and `M x` form such a certificate, and its length bound is the sum of the two bounds.
-/

-- Problem: Math.SE 122690 (NP ∩ co-NP is closed under symmetric difference)
-- Credit: @SulkBash

open OMA.S_mse_122690

theorem OMA.solution : type_of% @OMA.S_mse_122690.main := by
  intro L M P Q A B a₁ a₀ b₁ b₀ x answer
  classical
  have evalPQ : (P + Q + Polynomial.C 2).eval x.length = P.eval x.length + Q.eval x.length + 2 := by
    simp
  constructor
  · intro h
    have wA : ∃ u : Bits, u.length ≤ P.eval x.length ∧ A (decide (L x)) x u = true := by
      by_cases hL : L x
      · simpa [hL] using (a₁ x).mp hL
      · simpa [hL] using (a₀ x).mp hL
    have wB : ∃ v : Bits, v.length ≤ Q.eval x.length ∧ B (decide (M x)) x v = true := by
      by_cases hM : M x
      · simpa [hM] using (b₁ x).mp hM
      · simpa [hM] using (b₀ x).mp hM
    obtain ⟨u, hu, hAu⟩ := wA
    obtain ⟨v, hv, hBv⟩ := wB
    refine ⟨u, v, decide (L x), decide (M x), hu, hv, by rw [evalPQ]; omega, ?_⟩
    simp only [combine, hAu, hBv, Bool.and_true]
    by_cases hL : L x <;> by_cases hM : M x <;> cases answer <;> simp_all
  · rintro ⟨u, v, a, b, hu, hv, -, hc⟩
    simp only [combine, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hab, hA⟩, hB⟩ := hc
    have La : (a = true → L x) ∧ (a = false → ¬ L x) := by
      constructor
      · rintro rfl; exact (a₁ x).mpr ⟨u, hu, hA⟩
      · rintro rfl; exact (a₀ x).mpr ⟨u, hu, hA⟩
    have Mb : (b = true → M x) ∧ (b = false → ¬ M x) := by
      constructor
      · rintro rfl; exact (b₁ x).mpr ⟨v, hv, hB⟩
      · rintro rfl; exact (b₀ x).mpr ⟨v, hv, hB⟩
    subst hab
    cases a <;> cases b <;> simp_all
