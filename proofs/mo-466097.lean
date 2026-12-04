import OMAStatements.S_mo_466097
import Mathlib

open OMA.S_mo_466097

theorem OMA.solution : type_of% @OMA.S_mo_466097.main := by
  intro p q m a b
  constructor
  · rintro ⟨c, d, h0, h1⟩
    refine ⟨c, fun hmem => ?_⟩
    -- the functional `v ↦ ∑ j, v j * d j` vanishes on the span
    have hzero : ∀ v ∈ Submodule.span (ZMod 2) (Set.range (fun k => row (a k) c)),
        ∑ j, v j * d j = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact h0 k
      | zero => simp
      | add x y _ _ hx hy =>
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
      | smul r x _ hx =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
    rw [hzero _ hmem] at h1
    exact zero_ne_one h1
  · rintro ⟨c, hc⟩
    obtain ⟨f, hfv, hfle⟩ := Submodule.exists_le_ker_of_notMem hc
    refine ⟨c, fun i => f (fun j => if i = j then 1 else 0), ?_, ?_⟩
    · intro k
      have hk : f (row (a k) c) = 0 :=
        LinearMap.mem_ker.1 (hfle (Submodule.subset_span ⟨k, rfl⟩))
      rw [LinearMap.pi_apply_eq_sum_univ] at hk
      simpa [smul_eq_mul] using hk
    · have hb : f (row b c) ≠ 0 := hfv
      rw [LinearMap.pi_apply_eq_sum_univ] at hb
      have h01 : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
      have := h01 _ hb
      simpa [smul_eq_mul] using this
