import OMAStatements.S_mo_191450
import Mathlib

open Polynomial in
noncomputable def OMA.S191.L (n : ℕ) (ω η : Fin n → ℂ) : Polynomial ℂ →ₗ[ℂ] (Fin n → ℂ) where
  toFun p := fun i => (derivative p).eval (ω i) - η i * p.eval (ω i)
  map_add' p q := by ext i; simp; ring
  map_smul' c p := by ext i; simp; ring

open Polynomial in
noncomputable def OMA.S191.Q (n : ℕ) (ω : Fin n → ℂ) (i : Fin n) : Polynomial ℂ :=
  ∏ j ∈ Finset.univ.erase i, (X - C (ω j)) ^ 2

open Polynomial in
noncomputable def OMA.S191.P (n : ℕ) (ω : Fin n → ℂ) (i : Fin n) : Polynomial ℂ :=
  C ((OMA.S191.Q n ω i).eval (ω i))⁻¹ * ((X - C (ω i)) * OMA.S191.Q n ω i)

open Polynomial in
theorem OMA.S191.Q_eval_ne (n : ℕ) (ω : Fin n → ℂ) (hω : Function.Injective ω) (i : Fin n) :
    (OMA.S191.Q n ω i).eval (ω i) ≠ 0 := by
  unfold OMA.S191.Q
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro j hj
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  apply pow_ne_zero
  rw [sub_ne_zero]
  intro h
  exact (Finset.mem_erase.1 hj).1 (hω h).symm

open Polynomial in
theorem OMA.S191.P_deg (n : ℕ) (ω : Fin n → ℂ) (i : Fin n) :
    (OMA.S191.P n ω i).natDegree ≤ 2 * n - 1 := by
  unfold OMA.S191.P OMA.S191.Q
  have h1 := natDegree_C_mul_le ((∏ j ∈ Finset.univ.erase i, (X - C (ω j)) ^ 2).eval (ω i))⁻¹
    ((X - C (ω i)) * ∏ j ∈ Finset.univ.erase i, (X - C (ω j)) ^ 2)
  have h2 := natDegree_mul_le (p := X - C (ω i)) (q := ∏ j ∈ Finset.univ.erase i, (X - C (ω j)) ^ 2)
  have h3 := natDegree_prod_le (Finset.univ.erase i) (fun j => (X - C (ω j)) ^ 2)
  have h4 : ∀ j ∈ Finset.univ.erase i, ((X - C (ω j)) ^ 2).natDegree ≤ 2 := by
    intro j _
    refine (natDegree_pow_le).trans ?_
    rw [natDegree_X_sub_C]
  have h5 := Finset.sum_le_sum h4
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at h5
  rw [natDegree_X_sub_C] at h2
  have : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact i.elim0)
  have : (n - 1) * 2 + 1 = 2 * n - 1 := by omega
  omega

open Polynomial in
theorem OMA.S191.L_P (n : ℕ) (ω η : Fin n → ℂ) (hω : Function.Injective ω) (i j : Fin n) :
    OMA.S191.L n ω η (OMA.S191.P n ω i) j = (Pi.single i (1 : ℂ) : Fin n → ℂ) j := by
  have hne := OMA.S191.Q_eval_ne n ω hω i
  simp only [OMA.S191.L, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hij : j = i
  · subst hij
    simp only [Pi.single_eq_same]
    unfold OMA.S191.P
    simp only [derivative_mul, derivative_C, derivative_sub, derivative_X, eval_mul, eval_add,
      eval_C, eval_sub, eval_X, eval_one, sub_self, zero_mul, mul_zero, zero_add, add_zero, derivative_C, eval_zero]
    field_simp
    simp
  · rw [Pi.single_eq_of_ne hij]
    have hdvd : (X - C (ω j)) ^ 2 ∣ OMA.S191.Q n ω i := by
      unfold OMA.S191.Q
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩)
    obtain ⟨s, hs⟩ := hdvd
    unfold OMA.S191.P
    rw [hs]
    simp only [derivative_mul, derivative_C, derivative_sub, derivative_X, derivative_pow,
      eval_mul, eval_add, eval_C, eval_sub, eval_X, eval_one, sub_self, eval_pow, eval_zero]
    ring

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_191450.main := by
  intro n d ω η hω hd
  set L' := (OMA.S191.L n ω η).comp (Polynomial.degreeLT ℂ (d + 1)).subtype
  have hZW : OMA.S_mo_191450.Z n d ω η ≤ Polynomial.degreeLT ℂ (d + 1) := by
    intro p hp
    rw [Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE]
    exact (Polynomial.natDegree_le_iff_degree_le).1 hp.1
  have hcomap : Submodule.comap (Polynomial.degreeLT ℂ (d + 1)).subtype (OMA.S_mo_191450.Z n d ω η) = LinearMap.ker L' := by
    ext ⟨p, hp⟩
    simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker, L',
      LinearMap.coe_comp, Function.comp_apply]
    constructor
    · intro h
      ext i
      simp only [OMA.S191.L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      rw [h.2 i, sub_self]
    · intro h
      refine ⟨?_, fun i => ?_⟩
      · have := hp
        rw [Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE] at this
        exact (Polynomial.natDegree_le_iff_degree_le).2 this
      · have := congrFun h i
        simp only [OMA.S191.L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
        exact sub_eq_zero.1 this
  have e1 := (Submodule.comapSubtypeEquivOfLe hZW).finrank_eq
  rw [hcomap] at e1
  have hPW : ∀ i, OMA.S191.P n ω i ∈ Polynomial.degreeLT ℂ (d + 1) := by
    intro i
    rw [Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE]
    refine (Polynomial.natDegree_le_iff_degree_le).1 ?_
    exact (OMA.S191.P_deg n ω i).trans hd
  have hsurj : Function.Surjective L' := by
    intro v
    refine ⟨∑ i, v i • ⟨OMA.S191.P n ω i, hPW i⟩, ?_⟩
    rw [map_sum]
    simp only [map_smul]
    conv_rhs => rw [← Finset.univ_sum_single v]
    apply Finset.sum_congr rfl
    intro i _
    ext j
    simp only [L', LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      Pi.smul_apply, OMA.S191.L_P n ω η hω]
    by_cases hij : j = i
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]
  have hrange : LinearMap.range L' = ⊤ := LinearMap.range_eq_top.2 hsurj
  have h2 := LinearMap.finrank_range_add_finrank_ker L'
  rw [hrange, finrank_top, Module.finrank_fin_fun, (Polynomial.degreeLTEquiv ℂ (d + 1)).finrank_eq,
    Module.finrank_fin_fun] at h2
  omega
