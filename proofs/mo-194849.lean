import OMAStatements.S_mo_194849
import Mathlib

open OMA.S_mo_194849

theorem OMA.mem_inv (v : V) : v ∈ invariants rho → v 1 = 0 ∧ v 2 = 0 := by
  intro hv
  simp only [invariants, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply] at hv
  have h1 := congrFun (hv (Multiplicative.ofAdd ((1:ℝ), (0:ℝ)))) 0
  have h2 := congrFun (hv (Multiplicative.ofAdd ((0:ℝ), (1:ℝ)))) 0
  simp [rho, rhoFun] at h1 h2
  exact ⟨h1, h2⟩

theorem OMA.inv_le : Module.finrank ℝ ↥(invariants rho) ≤ 1 := by
  have := LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp (invariants rho).subtype) ?_
  · simpa using this
  · intro x y hxy
    obtain ⟨hx1, hx2⟩ := OMA.mem_inv x.1 x.2
    obtain ⟨hy1, hy2⟩ := OMA.mem_inv y.1 y.2
    simp at hxy
    apply Subtype.ext
    funext i
    fin_cases i
    · exact hxy
    · simp [hx1, hy1]
    · simp [hx2, hy2]

noncomputable def OMA.emb : (Fin 2 → ℝ) →ₗ[ℝ] Module.Dual ℝ V where
  toFun c := c 0 • LinearMap.proj 1 + c 1 • LinearMap.proj 2
  map_add' a b := by ext v; simp; ring
  map_smul' r a := by ext v; simp; ring

theorem OMA.emb_mem (c : Fin 2 → ℝ) : OMA.emb c ∈ dualInvariants rho := by
  simp only [dualInvariants, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply]
  intro g
  ext v
  simp [dualMap, OMA.emb, rho, rhoFun]

theorem OMA.dual_ge : 2 ≤ Module.finrank ℝ ↥(dualInvariants rho) := by
  have := LinearMap.finrank_le_finrank_of_injective
    (f := (OMA.emb).codRestrict (dualInvariants rho) OMA.emb_mem) ?_
  · simpa using this
  · intro a b hab
    have h := congrArg Subtype.val hab
    simp only [LinearMap.codRestrict_apply] at h
    have h1 := LinearMap.congr_fun h (Pi.single 1 1)
    have h2 := LinearMap.congr_fun h (Pi.single 2 1)
    simp [OMA.emb] at h1 h2
    funext i
    fin_cases i
    · simpa using h1
    · simpa using h2

theorem OMA.solution : type_of% @OMA.S_mo_194849.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro g h
    ext v i
    fin_cases i <;> simp [rho, rhoFun, toAdd_mul] <;> ring
  · ext v i
    fin_cases i <;> simp [rho, rhoFun]
  · have := OMA.inv_le
    have := OMA.dual_ge
    omega
