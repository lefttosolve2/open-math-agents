import OMAStatements.S_mo_249489
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_249489.main := by
  intro X E f l hl hf hs
  let a : X → ℕ → ℂ := fun x k => (f (E^[k + 1] x) / f (E^[k] x)) / l - 1
  have ha1 : ∀ x k, 1 + a x k = (f (E^[k + 1] x) / f (E^[k] x)) / l := by
    intro x k; simp only [a]; ring
  have hane : ∀ x k, 1 + a x k ≠ 0 := by
    intro x k; rw [ha1]; exact div_ne_zero (div_ne_zero (hf _) (hf _)) hl
  have hasum : ∀ x, Summable fun k => ‖a x k‖ := by
    intro x
    have : (fun k => ‖a x k‖) = fun k => ‖f (E^[k + 1] x) / f (E^[k] x) - l‖ / ‖l‖ := by
      funext k
      simp only [a]
      rw [div_sub_one hl, norm_div]
    rw [this]
    exact (hs x).div_const _
  have hpart : ∀ x n, f (E^[n] x) / l ^ n = f x * ∏ k ∈ Finset.range n, (1 + a x k) := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ← ih, ha1, pow_succ]
      have h1 := hf (E^[n] x)
      field_simp
  let ψ : X → ℂ := fun x => f x * ∏' k, (1 + a x k)
  have hlim : ∀ x, Tendsto (fun n : ℕ => f (E^[n] x) / l ^ n) atTop (𝓝 (ψ x)) := by
    intro x
    have hm := multipliable_one_add_of_summable (hasum x)
    simp_rw [hpart x]
    exact hm.hasProd.tendsto_prod_nat.const_mul (f x)
  refine ⟨ψ, fun x => ⟨mul_ne_zero (hf x) (tprod_one_add_ne_zero_of_summable (hane x) (hasum x)),
    hlim x⟩, fun x => ?_⟩
  have h1 := hlim (E x)
  have h2 : Tendsto (fun n : ℕ => f (E^[n] (E x)) / l ^ n) atTop (𝓝 (l * ψ x)) := by
    have h3 := ((tendsto_add_atTop_iff_nat 1).mpr (hlim x)).const_mul l
    refine h3.congr (fun n => ?_)
    rw [← Function.iterate_succ_apply, pow_succ]
    field_simp
  exact tendsto_nhds_unique h1 h2
