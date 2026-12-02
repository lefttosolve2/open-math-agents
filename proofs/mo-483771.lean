import OMAStatements.S_mo_483771
import Mathlib

namespace OMA.P483771

open TensorProduct OMA.S_mo_483771

theorem vand {ι : Type*} [Fintype ι] [DecidableEq ι] (a c : ι → ℂ) (ha : Function.Injective a)
    (h : ∀ n : ℕ, ∑ i, c i * a i ^ n = 0) (i0 : ι) : c i0 = 0 := by
  classical
  set P : Polynomial ℂ := ∏ j ∈ Finset.univ.erase i0, (Polynomial.X - Polynomial.C (a j)) with hP
  have hsum : ∑ i, c i * P.eval (a i) = 0 := by
    simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    have := h k
    calc ∑ i, c i * (P.coeff k * a i ^ k) = P.coeff k * ∑ i, c i * a i ^ k := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_eq_single i0] at hsum
  · rcases mul_eq_zero.mp hsum with h1 | h1
    · exact h1
    · exfalso
      rw [hP, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨j, hj, hj0⟩ := h1
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj0
      exact (Finset.ne_of_mem_erase hj) (ha hj0).symm
  · intro i _ hi
    rw [hP, Polynomial.eval_prod, Finset.prod_eq_zero (i := i) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)]
    · simp
    · simp
  · simp

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

noncomputable def evalPow (φ : Module.Dual ℂ V) (n : ℕ) : SymmetricPower ℂ (Fin n) V →ₗ[ℂ] ℂ :=
  liftSymmetric ((MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap (fun _ => φ))
    (fun e v => by
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        Function.comp_apply]
      exact Equiv.prod_comp e (fun i => φ (v i)))

theorem evalPow_tprod (φ : Module.Dual ℂ V) (n : ℕ) (v : Fin n → V) :
    evalPow φ n (SymmetricPower.tprod ℂ v) = ∏ i, φ (v i) := by
  refine (PiTensorProduct.lift.tprod
    (φ := (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap (fun _ : Fin n => φ)) v).trans ?_
  simp

theorem sym_tprod {G : Type*} [Group G] (ρ : Representation ℂ G V) (n : ℕ) (g : G)
    (v : Fin n → V) : symmetricPower ρ n g (SymmetricPower.tprod ℂ v) =
      SymmetricPower.tprod ℂ (fun i => ρ g (v i)) :=
  PiTensorProduct.lift.tprod (φ := (SymmetricPower.tprod ℂ).compLinearMap (fun _ : Fin n => ρ g)) v

end OMA.P483771

open OMA.P483771 in
theorem OMA.solution : type_of% @OMA.S_mo_483771.main := by
  intro G V W _ _ _ _ _ _ ρ hρ σ hirr
  classical
  let _ : Fintype G := Fintype.ofFinite G
  -- nonzero vector of W
  have hsimple := (Representation.irreducible_iff_isSimpleModule_asModule σ).mp hirr
  have hnt : Nontrivial σ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) _
  have hntW : Nontrivial W := (σ.asModuleEquiv).injective.nontrivial
  obtain ⟨w0, hw0⟩ := exists_ne (0 : W)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ W, ψ w0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hw0 ((Module.forall_dual_apply_eq_zero_iff ℂ w0).mp hc)
  -- generic vector
  obtain ⟨v, hv⟩ : ∃ v : V, ∀ i : {p : G × G // p.1 ≠ p.2},
      v ∉ LinearMap.ker (ρ i.1.1 - ρ i.1.2) := by
    apply Submodule.exists_forall_notMem_of_forall_ne_top
    intro i hi
    apply i.2
    apply hρ
    ext x
    have : x ∈ LinearMap.ker (ρ i.1.1 - ρ i.1.2) := by rw [hi]; trivial
    simpa [sub_eq_zero] using this
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, ∀ i : {p : G × G // p.1 ≠ p.2},
      Module.Dual.eval ℂ V (ρ i.1.1 v - ρ i.1.2 v) φ ≠ 0 := by
    apply Module.Dual.exists_forall_ne_zero_of_forall_exists
    intro i
    have h1 := hv i
    have h2 : ρ i.1.1 v - ρ i.1.2 v ≠ 0 := by simpa using h1
    by_contra hc
    push Not at hc
    exact h2 ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp (fun f => by simpa using hc f))
  have ainj : Function.Injective (fun g : G => φ (ρ g v)) := by
    intro g h hgh
    by_contra hne
    have := hφ ⟨(g, h), hne⟩
    simp only [Module.Dual.eval_apply, map_sub] at this
    exact this (sub_eq_zero.mpr hgh)
  -- the averaged maps
  let T : ∀ n : ℕ, W →ₗ[ℂ] SymmetricPower ℂ (Fin n) V := fun n =>
    ∑ g : G, (OMA.S_mo_483771.symmetricPower ρ n g) ∘ₗ (LinearMap.smulRight ψ
      (SymmetricPower.tprod ℂ (fun _ : Fin n => v))) ∘ₗ σ g⁻¹
  have Tapp : ∀ n w, T n w = ∑ g : G, ψ (σ g⁻¹ w) •
      SymmetricPower.tprod ℂ (fun _ : Fin n => ρ g v) := by
    intro n w
    simp only [T, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.smulRight_apply, map_smul, sym_tprod]
  have Tint : ∀ n (h : G) (w : W), T n (σ h w) = OMA.S_mo_483771.symmetricPower ρ n h (T n w) := by
    intro n h w
    rw [Tapp, Tapp, map_sum]
    simp only [map_smul, sym_tprod]
    rw [← Equiv.sum_comp (Equiv.mulLeft h)]
    apply Finset.sum_congr rfl
    intro g _
    simp [mul_inv_rev, map_mul, Module.End.mul_apply]
  obtain ⟨n, hn⟩ : ∃ n, T n w0 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hψ
    have key := vand (fun g : G => φ (ρ g v)) (fun g => ψ (σ g⁻¹ w0)) ainj
      (fun n => by
        have := congrArg (evalPow φ n) (hc n)
        rw [Tapp, map_sum, map_zero] at this
        simpa [evalPow_tprod] using this) 1
    simpa using key
  let f : Representation.IntertwiningMap σ (OMA.S_mo_483771.symmetricPower ρ n) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (T n) (fun g w => Tint n g w)
  refine ⟨n, f, ?_⟩
  rcases Representation.IsIrreducible.injective_or_eq_zero f with h | h
  · exact h
  · exfalso
    apply hn
    have : f w0 = 0 := by rw [h]; rfl
    exact this
