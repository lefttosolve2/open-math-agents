import OMAStatements.S_mo_236521
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions

/-
Crux:
∀ {Θ : Type} {m : ℕ} (γ : Θ → Fin m → ℝ),
  ∃ (k : ℕ) (_ : k ≤ m) (c : Θ → Fin k → ℝ) (v : Fin k → Fin m → ℝ),
    (∀ i, v i ∈ Submodule.span ℝ (Set.range γ)) ∧
    Submodule.span ℝ (Set.range c) = ⊤ ∧
    ∀ θ, (∑ i, c θ i • v i) = γ θ.
-/

private theorem spanCoordinates {Θ : Type} {m : ℕ} (γ : Θ → Fin m → ℝ) :
    ∃ (k : ℕ) (_ : k ≤ m) (c : Θ → Fin k → ℝ) (v : Fin k → Fin m → ℝ),
      (∀ i, v i ∈ Submodule.span ℝ (Set.range γ)) ∧
      Submodule.span ℝ (Set.range c) = ⊤ ∧
      ∀ θ, (∑ i, c θ i • v i) = γ θ := by
  let V := Submodule.span ℝ (Set.range γ)
  let k := Module.finrank ℝ V
  let b := Module.finBasis ℝ V
  let e : V ≃ₗ[ℝ] (Fin k → ℝ) := b.equivFun
  let lift (θ : Θ) : V := ⟨γ θ, Submodule.subset_span (Set.mem_range_self θ)⟩
  have hlift : Submodule.span ℝ (Set.range lift) = ⊤ := by
    apply Submodule.map_injective_of_injective (f := V.subtype) Subtype.val_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp']
    rfl
  have hfull : Submodule.span ℝ (Set.range (fun θ => e (lift θ))) = ⊤ := by
    change Submodule.span ℝ (Set.range (fun θ => e.toLinearMap (lift θ))) = ⊤
    rw [Set.range_comp', ← Submodule.map_span, hlift, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  refine ⟨k, ?_, fun θ => e (lift θ), fun i => ↑(b i), fun i => (b i).property, hfull, ?_⟩
  · simpa only [k, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using V.finrank_le
  · intro θ
    have h : (∑ i, e (lift θ) i • b i) = lift θ := by
      rw [← b.equivFun_symm_apply]
      exact e.symm_apply_apply (lift θ)
    simpa only [map_sum, map_smul, Submodule.subtype_apply, lift] using congrArg V.subtype h

private noncomputable def sumCoefficients {ι M : Type*} [Fintype ι]
    [AddCommMonoid M] [Module ℝ M] (v : ι → M) : (ι → ℝ) →ₗ[ℝ] M where
  toFun c := ∑ i, c i • v i
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private theorem sumCoefficients_fun {ι T Ω : Type*} [Fintype ι]
    (v : ι → T → Ω → ℝ) (c : ι → ℝ) :
    sumCoefficients v c = fun t ω => ∑ i, c i * v i t ω := by
  funext t ω
  change (∑ i, c i • v i) t ω = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem sumCoefficients_single {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] [Module ℝ M] (v : ι → M) (j : ι) :
    sumCoefficients v (Pi.single j (1 : ℝ)) = v j := by
  change (∑ i, (Pi.single j (1 : ℝ) : ι → ℝ) i • v i) = v j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

private theorem map_mem_of_mem_span {Θ V M : Type*}
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid M] [Module ℝ M]
    (S : Submodule ℝ M) (F : V →ₗ[ℝ] M) (γ : Θ → V)
    (hγ : ∀ θ, F (γ θ) ∈ S) {v : V} (hv : v ∈ Submodule.span ℝ (Set.range γ)) :
    F v ∈ S := by
  have hle : Submodule.span ℝ (Set.range γ) ≤ S.comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨θ, rfl⟩
    exact hγ θ
  exact hle hv

private theorem centered_mem {T Ω Θ : Type} {m : ℕ}
    (S : Submodule ℝ (T → Ω → ℝ)) (γ : T → Θ → Fin m → ℝ)
    (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ) (L : T → Θ → Ω → ℝ)
    (hL : ∀ t θ ω, L t θ ω = Real.exp ((∑ j, γ t θ j * B t ω j) + φ t θ))
    (hlog : ∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S)
    (hφ : ∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S) :
    ∀ θ, (fun t ω => ∑ j, γ t θ j * B t ω j) ∈ S := by
  intro θ
  have heq : (fun t ω => Real.log (L t θ ω) - φ t θ) =
      (fun t ω => ∑ j, γ t θ j * B t ω j) := by
    funext t ω
    rw [hL t θ ω, Real.log_exp, add_sub_cancel_right]
  rw [← heq]
  exact S.sub_mem (hlog θ) (hφ θ)

theorem OMA.solution : type_of% @OMA.S_mo_236521.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro T Ω Θ m S γ B φ L hL hlog hφ
    let F := sumCoefficients (fun j t ω => B t ω j)
    have hγ : ∀ θ, F (γ θ) ∈ S := by
      intro θ
      simpa only [F, sumCoefficients_fun] using
        centered_mem S (fun _ => γ) B φ L hL hlog hφ θ
    obtain ⟨k, hk, c, v, hv, hfull, hrepr⟩ := spanCoordinates γ
    refine ⟨k, hk, c, fun t ω i => F (v i) t ω, ?_, ?_, hfull⟩
    · intro t θ ω
      have h := congrArg F (hrepr θ)
      simp only [map_sum, map_smul] at h
      have heval := congrFun (congrFun h t) ω
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
      rw [hL t θ ω, heval]
      simp only [F, sumCoefficients_fun]
    · intro i
      exact map_mem_of_mem_span S F γ hγ (hv i)
  · intro T Ω Θ m S γ B φ L hL hlog hφ hspan j
    let F := sumCoefficients (fun i t ω => B t ω i)
    have hγ : ∀ θ, F (γ θ) ∈ S := by
      intro θ
      simpa only [F, sumCoefficients_fun] using
        centered_mem S (fun _ => γ) B φ L hL hlog hφ θ
    have hj : Pi.single j (1 : ℝ) ∈ Submodule.span ℝ (Set.range γ) := by
      rw [hspan]
      exact Submodule.mem_top
    simpa only [F, sumCoefficients_single] using map_mem_of_mem_span S F γ hγ hj
  · intro T Ω Θ m k S γ B φ L θ₀ hL hlog hφ hspan
    have hcoords : ∀ t θ, ∃ c : Fin k → ℝ, (∑ i, c i • γ t (θ₀ i)) = γ t θ := by
      intro t θ
      exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan t θ)
    choose c hc using hcoords
    refine ⟨c, fun t ω i => ∑ j, γ t (θ₀ i) j * B t ω j, ?_, ?_⟩
    · intro t θ ω
      let F := sumCoefficients (B t ω)
      have h := congrArg F (hc t θ)
      simp only [map_sum, map_smul, smul_eq_mul] at h
      change (∑ i, c t θ i * (∑ j, γ t (θ₀ i) j * B t ω j)) =
        (∑ j, γ t θ j * B t ω j) at h
      rw [hL t θ ω, h]
    · intro i
      exact centered_mem S γ B φ L hL hlog hφ (θ₀ i)
