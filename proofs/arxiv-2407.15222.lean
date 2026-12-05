import OMAStatements.S_arxiv_2407_15222
import Mathlib

open OMA.S_arxiv_2407_15222 Matrix
open scoped Matrix.Norms.Elementwise

-- Counterexample: the constant function 1 is a modular form of weight 0 whose only nonzero
-- Fourier coefficient sits at T = 0. All Fourier-Jacobi coefficients of nonzero index vanish,
-- so the hypothesis holds with the exceptional set {0}, but T = 0 is not positive definite.
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2407_15222.main) := by
  intro h
  refine absurd (h 1 1 1 0 Nat.one_pos Nat.one_pos Nat.one_pos ⊤ (fun g _ => Subgroup.mem_top g)
    (fun _ _ => 0) (fun _ => 1) (fun _ T => if T = 0 then 1 else 0) ?_ ?_) ?_
  · -- the constant function is a modular form of weight 0
    refine ⟨?_, analyticOnNhd_const, ?_, ?_⟩
    · intro hk
      exact absurd hk (by decide)
    · intro g Z hZ
      simp [factor]
    · intro g hg
      refine ⟨1, Nat.one_pos, fun _ => rfl, ?_, ?_⟩
      · intro T hT
        have hT0 : T = 0 := by
          by_contra hne
          simp [hne] at hT
        subst hT0
        refine ⟨?_, ?_, ?_⟩
        · simpa using (Matrix.PosSemidef.zero : (0 : Square (Genus 1 1) ℚ).PosSemidef)
        · intro a
          exact ⟨0, by simp⟩
        · intro a b
          exact ⟨0, by simp⟩
      · intro Z hZ
        have hfun : (fun T : Square (Genus 1 1) ℚ =>
            (if T = 0 then (1 : ℂ) else 0) * exponential T Z)
            = fun T => if T = 0 then (1 : ℂ) else 0 := by
          funext T
          by_cases hT : T = 0
          · subst hT
            simp [exponential]
          · simp [hT]
        have hval : (factor 0 (fun _ _ => (0 : ℂ)) g Z)⁻¹ * (1 : ℂ) = 1 := by
          simp [factor]
        show HasSum (fun T : Square (Genus 1 1) ℚ =>
            (if T = 0 then (1 : ℂ) else 0) * exponential T Z)
            ((factor 0 (fun _ _ => (0 : ℂ)) g Z)⁻¹ * (1 : ℂ))
        rw [hfun, hval]
        exact hasSum_ite_eq 0 1
  · -- every Fourier-Jacobi coefficient of index outside the class of 0 vanishes
    refine ⟨{0}, ?_⟩
    intro M hM hE g hg T hT ha
    exfalso
    have hT0 : T = 0 := by
      by_contra hne
      simp [hne] at ha
    subst hT0
    refine hE 0 (by simp) ⟨1, by simp, ?_⟩
    rw [← hT]
    ext i j
    simp [Matrix.toBlocks₂₂]
  · -- but the coefficient at T = 0 is nonzero and 0 is not positive definite
    intro hc
    have h1 := hc 1 (one_mem _) 0 (by simp)
    have h2 := h1.diag_pos (i := Sum.inl 0)
    simp at h2
