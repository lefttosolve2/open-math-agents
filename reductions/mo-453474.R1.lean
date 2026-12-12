import OMAStatements.S_mo_453474

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

open OMA.S_mo_453474

namespace OMA.R_mo_453474_R1

theorem proj_norm_eq_one {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : StarSubalgebra ℂ (H →L[ℂ] H)} (p : M)
    (hp : IsProjection p) (h0 : p ≠ 0) : ‖p‖ = 1 := by
  have h1 : ‖star p * p‖ = ‖p‖ * ‖p‖ := CStarRing.norm_star_mul_self
  rw [hp.2, hp.1] at h1
  have h2 : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  field_simp at h1
  linarith

theorem exists_delta {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : StarSubalgebra ℂ (H →L[ℂ] H)} [FiniteDimensional ℂ M]
    (τ : M →ₗ[ℂ] ℂ) (hτ : IsFaithfulNormalTrace M τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : M, IsProjection p → p ≠ 0 → δ ≤ (τ p).re := by
  set S : Set M := {p : M | p * p = p ∧ star p = p ∧ ‖p‖ = 1} with hS
  have hcl : IsClosed S := by
    apply IsClosed.inter (isClosed_eq (continuous_id.mul continuous_id) continuous_id)
    exact IsClosed.inter (isClosed_eq continuous_star continuous_id)
      (isClosed_eq continuous_norm continuous_const)
  have hbd : Bornology.IsBounded S := by
    apply (Metric.isBounded_closedBall (x := (0 : M)) (r := 1)).subset
    intro p hp
    simp [Metric.mem_closedBall, hp.2.2]
  have hcpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hcont : Continuous fun p : M => (τ p).re :=
    Complex.continuous_re.comp (LinearMap.continuous_of_finiteDimensional τ)
  rcases S.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun p hp h0 => ?_⟩
    exfalso
    have : p ∈ S := ⟨hp.1, hp.2, proj_norm_eq_one p hp h0⟩
    rw [hE] at this
    exact this
  · obtain ⟨p0, hp0, hmin⟩ := hcpt.exists_isMinOn hne hcont.continuousOn
    refine ⟨(τ p0).re, ?_, fun p hp h0 => ?_⟩
    · have hpos := hτ.1 p0
      have hss : star p0 * p0 = p0 := by rw [hp0.2.1, hp0.1]
      rw [hss] at hpos
      rcases hpos.1.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have hz : τ p0 = 0 := Complex.ext heq.symm hpos.2
        have hz2 : τ (star p0 * p0) = 0 := by rw [hss]; exact hz
        have := hτ.2.1 p0 hz2
        have hn := hp0.2.2
        rw [this, norm_zero] at hn
        exact zero_ne_one hn
    · exact hmin ⟨hp.1, hp.2, proj_norm_eq_one p hp h0⟩

/-- The finite-dimensional case of the problem, proved: the constant is
`(abs (tau 1) + 1) / delta` with `delta` the least trace of a nonzero projection of M. -/
theorem fd_case {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M N : StarSubalgebra ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ M]
    (τ : M →ₗ[ℂ] ℂ) (hτ : IsFaithfulNormalTrace M τ) :
    ∃ C : ℝ, 0 < C ∧
        ∀ x : ℕ → M, (∀ n, (x n : H →L[ℂ] H) ∈ N) →
          weakMaximalNorm τ {e | (e : H →L[ℂ] H) ∈ N} x ≤
            ENNReal.ofReal C * weakMaximalNorm τ Set.univ x := by
  obtain ⟨δ, hδ, hmin⟩ := exists_delta τ hτ
  set t1 : ℝ := (τ 1).re
  refine ⟨(|t1| + 1) / δ, by positivity, fun x _ => ?_⟩
  unfold weakMaximalNorm
  apply iSup₂_le
  intro l hl
  by_cases hA : ∃ r < l, ∀ n, ‖x n‖ ≤ r
  · have h0 : sInf {c | ∃ e ∈ {e : M | (e : H →L[ℂ] H) ∈ N}, IsProjection e ∧
        (∃ r < l, ∀ n : ℕ, ‖e * x n * e‖ ≤ r) ∧ c = ENNReal.ofReal (τ (1 - e)).re} = 0 := by
      apply le_antisymm _ zero_le
      apply sInf_le
      refine ⟨1, N.one_mem, ⟨by simp, by simp⟩, ?_, by simp⟩
      simpa using hA
    rw [h0, mul_zero]
    exact zero_le
  · have hN : sInf {c | ∃ e ∈ {e : M | (e : H →L[ℂ] H) ∈ N}, IsProjection e ∧
        (∃ r < l, ∀ n : ℕ, ‖e * x n * e‖ ≤ r) ∧ c = ENNReal.ofReal (τ (1 - e)).re}
        ≤ ENNReal.ofReal t1 := by
      apply sInf_le
      refine ⟨0, N.zero_mem, ⟨by simp, by simp⟩, ⟨0, hl, fun n => by simp⟩, by simp [t1]⟩
    have hM : ENNReal.ofReal δ ≤ sInf {c | ∃ e ∈ (Set.univ : Set M), IsProjection e ∧
        (∃ r < l, ∀ n : ℕ, ‖e * x n * e‖ ≤ r) ∧ c = ENNReal.ofReal (τ (1 - e)).re} := by
      apply le_sInf
      rintro c ⟨e, -, he, ⟨r, hr, hb⟩, rfl⟩
      have hne : e ≠ 1 := by
        rintro rfl
        exact hA ⟨r, hr, fun n => by simpa using hb n⟩
      have hp : IsProjection (1 - e) := by
        refine ⟨?_, ?_⟩
        · rw [sub_mul, mul_sub, mul_sub, he.1]; simp
        · rw [star_sub, star_one, he.2]
      have h0 : (1 - e) ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
      exact ENNReal.ofReal_le_ofReal (hmin _ hp h0)
    have hMn : ENNReal.ofReal l * ENNReal.ofReal δ ≤ ⨆ cutoff : ℝ, ⨆ _ : 0 < cutoff,
        ENNReal.ofReal cutoff * sInf {c | ∃ e ∈ (Set.univ : Set M), IsProjection e ∧
        (∃ r < cutoff, ∀ n : ℕ, ‖e * x n * e‖ ≤ r) ∧ c = ENNReal.ofReal (τ (1 - e)).re} :=
      le_iSup₂_of_le l hl (mul_le_mul_right hM _)
    calc ENNReal.ofReal l * sInf {c | ∃ e ∈ {e : M | (e : H →L[ℂ] H) ∈ N}, IsProjection e ∧
        (∃ r < l, ∀ n : ℕ, ‖e * x n * e‖ ≤ r) ∧ c = ENNReal.ofReal (τ (1 - e)).re}
        ≤ ENNReal.ofReal l * ENNReal.ofReal t1 := mul_le_mul_right hN _
      _ ≤ ENNReal.ofReal ((|t1| + 1) / δ) * (ENNReal.ofReal l * ENNReal.ofReal δ) := by
        rw [← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_mul hl.le,
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [show (|t1| + 1) / δ * (l * δ) = l * (|t1| + 1) by field_simp]
        have := le_abs_self t1
        nlinarith
      _ ≤ _ := mul_le_mul_right hMn _

theorem eq_case {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M N : StarSubalgebra ℂ (H →L[ℂ] H)) (hMN : M ≤ N)
    (τ : M →ₗ[ℂ] ℂ) :
    ∃ C : ℝ, 0 < C ∧
        ∀ x : ℕ → M, (∀ n, (x n : H →L[ℂ] H) ∈ N) →
          weakMaximalNorm τ {e | (e : H →L[ℂ] H) ∈ N} x ≤
            ENNReal.ofReal C * weakMaximalNorm τ Set.univ x := by
  refine ⟨1, one_pos, fun x _ => ?_⟩
  have : {e : M | (e : H →L[ℂ] H) ∈ N} = Set.univ :=
    Set.eq_univ_of_forall (fun e => hMN e.2)
  rw [this, ENNReal.ofReal_one, one_mul]

theorem bot_case {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M N : StarSubalgebra ℂ (H →L[ℂ] H)) (hN : N = ⊥)
    (τ : M →ₗ[ℂ] ℂ) :
    ∃ C : ℝ, 0 < C ∧
        ∀ x : ℕ → M, (∀ n, (x n : H →L[ℂ] H) ∈ N) →
          weakMaximalNorm τ {e | (e : H →L[ℂ] H) ∈ N} x ≤
            ENNReal.ofReal C * weakMaximalNorm τ Set.univ x := by
  refine ⟨1, one_pos, fun x hx => ?_⟩
  rw [ENNReal.ofReal_one, one_mul]
  unfold weakMaximalNorm
  apply iSup₂_mono
  intro l hl
  apply mul_le_mul_right
  apply le_sInf
  rintro c ⟨e, -, he, ⟨r, hr, hb⟩, rfl⟩
  by_cases h0 : e = 0
  · apply sInf_le
    refine ⟨e, ?_, he, ⟨r, hr, hb⟩, rfl⟩
    rw [h0]
    exact N.zero_mem
  · have hsc : ∀ n, ‖x n‖ ≤ r := by
      intro n
      have hxn := hx n
      rw [hN, StarSubalgebra.mem_bot] at hxn
      obtain ⟨c0, hc0⟩ := hxn
      have hxe : (x n : H →L[ℂ] H) = c0 • (1 : H →L[ℂ] H) := by
        rw [← hc0, Algebra.algebraMap_eq_smul_one]
      have hx' : x n = c0 • (1 : M) := Subtype.ext (by simpa using hxe)
      have hen : e * x n * e = c0 • e := by
        rw [hx', mul_smul_comm, mul_one, smul_mul_assoc, he.1]
      have h1 := hb n
      rw [hen, norm_smul, proj_norm_eq_one e he h0, mul_one] at h1
      rw [hx', norm_smul]
      calc ‖c0‖ * ‖(1 : M)‖ ≤ ‖c0‖ * 1 := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            show ‖((1 : M) : H →L[ℂ] H)‖ ≤ 1
            exact ContinuousLinearMap.norm_id_le
        _ ≤ r := by linarith
    refine le_trans (sInf_le ⟨1, N.one_mem, ⟨by simp, by simp⟩,
      ⟨r, hr, fun n => by simpa using hsc n⟩, rfl⟩) ?_
    simp

/-- Case of an infinite-dimensional M and a commutative subalgebra N
(for example a diffuse masa, or diagonal matrices inside an infinite direct sum),
excluding the proved trivial case N = scalars. -/
def H1 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M N : StarSubalgebra ℂ (H →L[ℂ] H)), IsVonNeumann M → IsVonNeumann N →
    N ≤ M → ¬ FiniteDimensional ℂ M →
    (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) → N ≠ ⊥ →
    ∀ (τ : M →ₗ[ℂ] ℂ), IsFaithfulNormalTrace M τ →
      ∃ C : ℝ, 0 < C ∧
        ∀ x : ℕ → M, (∀ n, (x n : H →L[ℂ] H) ∈ N) →
          weakMaximalNorm τ {e | (e : H →L[ℂ] H) ∈ N} x ≤
            ENNReal.ofReal C * weakMaximalNorm τ Set.univ x

/-- Case of an infinite-dimensional M and a noncommutative proper subalgebra N
(the case N = M is proved). -/
def H2 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M N : StarSubalgebra ℂ (H →L[ℂ] H)), IsVonNeumann M → IsVonNeumann N →
    N ≤ M → ¬ FiniteDimensional ℂ M →
    ¬ (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) → ¬ M ≤ N →
    ∀ (τ : M →ₗ[ℂ] ℂ), IsFaithfulNormalTrace M τ →
      ∃ C : ℝ, 0 < C ∧
        ∀ x : ℕ → M, (∀ n, (x n : H →L[ℂ] H) ∈ N) →
          weakMaximalNorm τ {e | (e : H →L[ℂ] H) ∈ N} x ≤
            ENNReal.ofReal C * weakMaximalNorm τ Set.univ x


theorem main : H1 → H2 → type_of% @OMA.S_mo_453474.main := by
  intro h1 h2 H _ _ _ M N hM hN hNM τ hτ
  by_cases hfd : FiniteDimensional ℂ M
  · exact fd_case M N τ hτ
  · by_cases hc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a
    · by_cases hb : N = ⊥
      · exact bot_case M N hb τ
      · exact h1 H M N hM hN hNM hfd hc hb τ hτ
    · by_cases hmn : M ≤ N
      · exact eq_case M N hmn τ
      · exact h2 H M N hM hN hNM hfd hc hmn τ hτ

end OMA.R_mo_453474_R1

example : OMA.R_mo_453474_R1.H1 → OMA.R_mo_453474_R1.H2 →
    type_of% @_root_.OMA.S_mo_453474.main := OMA.R_mo_453474_R1.main
