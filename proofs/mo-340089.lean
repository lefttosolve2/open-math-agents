import OMAStatements.S_mo_340089
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_340089.main := by
  intro K V _ _ _ b p hp
  set c := fun i => b.coord i p with hc
  have hc0 := hp 0
  have hc1 := hp 1
  have hc2 := hp 2
  let f : V →ₗ[K] K := ∑ i, (b.coord i p)⁻¹ • b.coord i
  have hfb : ∀ k, f (b k) = (b.coord k p)⁻¹ := by
    intro k
    simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, smul_eq_mul]
    fin_cases k <;> simp [Fin.sum_univ_three, Finsupp.single_apply]
  have hf1 : ∀ i, f ((b.coord i p) • b i) = 1 := by
    intro i; rw [map_smul, hfb, smul_eq_mul, mul_inv_cancel₀ (hp i)]
  have hconic : ∀ q : V, OMA.S_mo_340089.conic b q =
      (b.coord 1 q * b.coord 2 q) • b.coord 0 + (b.coord 2 q * b.coord 0 q) • b.coord 1 +
        (b.coord 0 q * b.coord 1 q) • b.coord 2 := fun q => rfl
  have hconic_f : OMA.S_mo_340089.conic b p = (b.coord 0 p * b.coord 1 p * b.coord 2 p) • f := by
    apply b.ext
    intro k
    rw [hconic, LinearMap.smul_apply, hfb]
    have hr : ∀ i, b.repr p i ≠ 0 := fun i => by simpa using hp i
    fin_cases k <;> simp [Finsupp.single_apply] <;> rw [eq_mul_inv_iff_mul_eq₀ (hr _)] <;> ring
  refine ⟨f, hf1, fun g hg => ?_, fun i j => ?_, hconic_f, fun a ha => ?_⟩
  · apply b.ext
    intro k
    rw [hfb]
    have := hg k
    rw [map_smul, smul_eq_mul] at this
    rw [mul_comm] at this
    exact eq_inv_of_mul_eq_one_left this
  · rw [LinearMap.mem_ker, map_sub, hf1, hf1, sub_self]
  · have : OMA.S_mo_340089.conic b (a • p) = (a ^ 2) • OMA.S_mo_340089.conic b p := by
      rw [hconic, hconic]
      simp only [map_smul, smul_eq_mul, smul_add, smul_smul]
      congr 2 <;> ring_nf
    rw [this, LinearMap.ker_smul _ _ (pow_ne_zero 2 ha), hconic_f,
      LinearMap.ker_smul _ _ (mul_ne_zero (mul_ne_zero hc0 hc1) hc2)]
