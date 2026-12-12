import OMAStatements.S_mo_155220
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Real OMA.S_mo_155220

private lemma ws (d k : ℕ) : (ω d k)^2 = (k:ℝ)*(k+d) :=
  sq_sqrt (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_155220.main := by
  constructor
  · intro d c
    constructor
    · intro h
      by_cases hc : c = 0
      · exact Or.inl hc
      by_cases hd : d = 0
      · obtain ⟨z,hz⟩ := h 1
        exact Or.inr ⟨hd,z,by simpa [ω,hd] using hz⟩
      obtain ⟨a,ha⟩ := h d
      obtain ⟨b,hb⟩ := h (2*d)
      have hd' : 0 < (d:ℝ) := by positivity
      have hw : 0 < ω d d := by unfold ω; positivity
      have ha' : (a:ℝ) ≠ 0 := ha ▸ mul_ne_zero hc hw.ne'
      have sq2 := ws d (2*d)
      push_cast at sq2
      have eq : ω d (2*d) = √3 * ω d d := by
        have hsq : (ω d (2*d))^2 = (√3 * ω d d)^2 := by
          rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sq2,ws]
          ring
        nlinarith [show 0 ≤ ω d (2*d) from sqrt_nonneg _,
          show 0 ≤ √3 * ω d d by positivity]
      have irr : Irrational (√3) := by simpa using (show Nat.Prime 3 by decide).irrational_sqrt
      exfalso
      apply irr.ne_rational b a
      rw [eq_div_iff ha',← ha,← hb,eq]
      ring
    · rintro (rfl | ⟨rfl,z,rfl⟩) k
      · exact ⟨0, by simp⟩
      · exact ⟨z*k, by simp [ω,← sq,Real.sqrt_sq (Nat.cast_nonneg k)]⟩
  · intro d k hk
    have hz : 0 < (k:ℝ) := by positivity
    have hs := ws d k
    have hw : 0 ≤ ω d k := sqrt_nonneg _
    have hl : (k:ℝ) ≤ ω d k := by nlinarith [show 0 ≤ (k:ℝ)*d by positivity]
    have hu : 0 ≤ k+(d:ℝ)/2-ω d k := by nlinarith [sq_nonneg (d:ℝ)]
    refine ⟨?_,hu,?_⟩
    · rw [show (k:ℝ)*(k+d)+(d:ℝ)^2/4 = (k+(d:ℝ)/2)^2 by ring]
      exact sqrt_sq (by positivity)
    · apply (le_div_iff₀ (by positivity : 0 < (8:ℝ)*k)).mpr
      nlinarith [mul_nonneg hu (show 0 ≤ ω d k + (d:ℝ)/2 - k by linarith)]
