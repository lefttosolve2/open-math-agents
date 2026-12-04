import OMAStatements.S_mo_422031
import Mathlib

/-!
# Proof of MO 422031: `Z_G(S)(𝔽₂) ≠ Z_{G(𝔽₂)}(S(𝔽₂))` for `G = SL₂`

Over `𝔽₂`, the only unit is `1`, so `S(𝔽₂) = {I}` and its centralizer in `SL₂(𝔽₂)` is all of
`SL₂(𝔽₂)`. On the other hand, the algebraic closure `K` of `𝔽₂` is infinite, so it contains a
nonzero element `α ∉ {0, 1, -1}` with `α ≠ α⁻¹`. The unipotent matrix `g = !![1, 1; 0, 1] ∈ SL₂(𝔽₂)`
does not commute with `diag(α, α⁻¹)` over `K` (their `(0, 1)` entries are `α⁻¹` and `α`), so
`g ∉ Z_G(S)(𝔽₂)` while `g ∈ Z_{SL₂(𝔽₂)}(S(𝔽₂))`.
-/

-- Credit: @Oceanswave

open OMA.S_mo_422031

theorem OMA.solution : type_of% @OMA.S_mo_422031.main := by
  classical
  intro heq
  let g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
    ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  have hmemR : g ∈ {x | ∀ s ∈ Sk, x * s = s * x} := by
    intro s hs
    obtain ⟨t, ht⟩ := hs
    have ht1 : t = 1 := by
      apply Units.ext
      obtain ⟨x, hx⟩ : ∃ x : ZMod 2, x = (t : ZMod 2) := ⟨_, rfl⟩
      have hne : x ≠ 0 := by rw [hx]; exact t.ne_zero
      rw [← hx]
      fin_cases x
      · exact False.elim (hne rfl)
      · rfl
    have hs1 : s = 1 := by
      apply Subtype.ext
      rw [ht, ht1, diag]
      simp [Matrix.one_fin_two]
    rw [hs1, mul_one, one_mul]
  have hmemL : g ∈ ZGSk := by
    rw [heq]
    exact hmemR
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
  rcases hα with ⟨hα0, hα1, hαneg1⟩
  let t : Kˣ := Units.mk0 α hα0
  have hcomm : α⁻¹ = α := by
    have h01 := congrFun (congrFun (hmemL t) 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, diag, g, t] using h01
  have hsq : α ^ 2 = 1 := by
    calc α ^ 2 = α * α := sq α
      _ = α * α⁻¹ := (congrArg (α * ·) hcomm).symm
      _ = 1 := mul_inv_cancel₀ hα0
  rcases sq_eq_one_iff.mp hsq with h1 | hneg1
  · exact hα1 h1
  · exact hαneg1 hneg1
