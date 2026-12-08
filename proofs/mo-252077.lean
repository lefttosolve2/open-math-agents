import OMAStatements.S_mo_252077
import Mathlib

theorem Yrep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) (c : ℝ) (i : ℕ) :
    e.repr (c • e 0) i = c * (if i = 0 then 1 else 0) := by
  rw [map_smul, HilbertBasis.repr_self]
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
  by_cases h : i = 0
  · subst h; simp
  · simp [h, Pi.single_apply]

theorem OMA.solution : type_of% @OMA.S_mo_252077.main := by
  intro H _ _ _ e
  refine ⟨fun z => z ^ 2 • e 0, fun z => z • e 0,
    (contDiff_id.pow 2).smul contDiff_const, contDiff_id.smul contDiff_const, ?_, ?_⟩
  · intro z
    by_cases hz : z = 0
    · refine ⟨0, fun i => ?_⟩
      simp only [Yrep, hz]; ring
    · refine ⟨1 / z, fun i => ?_⟩
      simp only [Yrep]
      field_simp
  · rintro ⟨a, ha, hprop⟩
    have h1 : ∀ z : ℝ, z ≠ 0 → a z * z = 1 := by
      intro z hz
      have := hprop z 0
      simp only [Yrep, if_true, mul_one] at this
      have : z * (a z * z - 1) = 0 := by linear_combination this
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hz
      · linarith
    have hcl : IsClosed {z : ℝ | a z * z = 1} := isClosed_eq (ha.mul continuous_id) continuous_const
    have hsub : ({0}ᶜ : Set ℝ) ⊆ {z : ℝ | a z * z = 1} := fun z hz => h1 z hz
    have h0 : (0 : ℝ) ∈ {z : ℝ | a z * z = 1} := by
      apply closure_minimal hsub hcl
      rw [(dense_compl_singleton (0 : ℝ)).closure_eq]
      trivial
    simp at h0
