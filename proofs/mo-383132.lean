import OMAStatements.S_mo_383132
import Mathlib

open Matrix Unitary OMA.S_mo_383132
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_383132.main := by
  intro n A hA s hs
  let h := hA.isHermitian
  let U := h.eigenvectorUnitary
  let d := pooled s h.eigenvalues
  let f := conjStarAlgAut ℝ _ U
  have hpos (i : Fin n) : 0 < d i := by
    by_cases hi : i ∈ s
    · have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
      simpa [d, pooled, hi] using div_pos
        (Finset.sum_pos (fun j _ => hA.eigenvalues_pos j) hs) hc
    · simpa [d, pooled, hi] using hA.eigenvalues_pos i
  have hdiag : (diagonal d).PosDef := posDef_diagonal_iff.mpr hpos
  have hA' : A = f (diagonal h.eigenvalues) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using h.spectral_theorem
  change (f (diagonal d)).PosDef ∧
    (∀ i ∈ s, ∀ j ∈ s, d i = d j) ∧
    ((f (diagonal d) - A) * (f (diagonal d) - A)).trace = _
  refine ⟨?_, ?_, ?_⟩
  · simpa [f, conjStarAlgAut_apply, coe_star] using (isUnit_coe.posDef_star_right_conjugate_iff.mpr hdiag)
  · intro i hi j hj
    simp [d, pooled, hi, hj]
  · have hd : f (diagonal d) - A = f (diagonal (d - h.eigenvalues)) := by
      calc
        f (diagonal d) - A = f (diagonal d) - f (diagonal h.eigenvalues) :=
          congrArg (f (diagonal d) - ·) hA'
        _ = f (diagonal (d - h.eigenvalues)) := by rw [← map_sub, diagonal_sub]; rfl
    rw [hd, ← map_mul, diagonal_mul_diagonal]
    rw [conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
      trace_diagonal]
    simp [Pi.sub_apply, pow_two, d, h]
