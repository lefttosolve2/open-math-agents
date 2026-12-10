import OMAStatements.S_mo_340089

open OMA.S_mo_340089

namespace OMA.P_mo_340089

theorem coord_self {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin 3) K V) (i j : Fin 3) :
    b.coord i (b j) = if j = i then 1 else 0 := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

end OMA.P_mo_340089

theorem OMA.solution : type_of% @OMA.S_mo_340089.main := by
  intro K V _ _ _ b p hp
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  set f : V →ₗ[K] K := (b.coord 0 p)⁻¹ • b.coord 0 + (b.coord 1 p)⁻¹ • b.coord 1
    + (b.coord 2 p)⁻¹ • b.coord 2 with hf
  have hfb : ∀ i, f (b i) = (b.coord i p)⁻¹ := by
    intro i
    fin_cases i <;> simp [hf]
  have hf1 : ∀ i, f ((b.coord i p) • b i) = 1 := by
    intro i
    rw [map_smul, hfb, smul_eq_mul, mul_inv_cancel₀ (hp i)]
  have hconic : ∀ a : K, conic b (a • p)
      = (a ^ 2 * (b.coord 0 p * b.coord 1 p * b.coord 2 p)) • f := by
    intro a
    have r0 : b.repr p 0 ≠ 0 := h0
    have r1 : b.repr p 1 ≠ 0 := h1
    have r2 : b.repr p 2 ≠ 0 := h2
    apply b.ext
    intro i
    fin_cases i <;>
      simp [conic, hf, map_smul] <;> field_simp <;> ring
  refine ⟨f, hf1, ?_, ?_, ?_, ?_⟩
  · intro g hg
    apply b.ext
    intro i
    rw [hfb]
    have := hg i
    rw [map_smul, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_right this
  · intro i j
    rw [LinearMap.mem_ker, map_sub, hf1, hf1, sub_self]
  · have := hconic 1
    simpa using this
  · intro a ha
    rw [hconic a]
    apply LinearMap.ker_smul
    exact mul_ne_zero (pow_ne_zero _ ha) (mul_ne_zero (mul_ne_zero h0 h1) h2)
