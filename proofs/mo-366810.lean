import OMAStatements.S_mo_366810
import Mathlib
-- Credit: @pankajarm

open Representation Module
open scoped DirectSum TensorProduct

namespace OMA.X366810

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem avg_trace_zero {W V' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V']
    [Module ℂ V'] [FiniteDimensional ℂ V']
    (ρ : Representation ℂ G W) (σ : Representation ℂ G V') (x : W)
    (hx : ∀ f : IntertwiningMap ρ σ, f x = 0) (φ : W →ₗ[ℂ] ℂ) :
    ∑ g : G, φ (ρ g x) * σ.character g⁻¹ = 0 := by
  have hv : ∀ v : V', ∑ g : G, φ (ρ g x) • σ g⁻¹ v = 0 := by
    intro v
    let T : W →ₗ[ℂ] V' := ∑ g : G, (φ ∘ₗ ρ g).smulRight (σ g⁻¹ v)
    have hT : ∀ y, T y = ∑ g : G, φ (ρ g y) • σ g⁻¹ v := by
      intro y
      simp [T, LinearMap.sum_apply]
    have hint : ∀ (h : G) (y : W), T (ρ h y) = σ h (T y) := by
      intro h y
      rw [hT, hT, map_sum]
      rw [← Equiv.sum_comp (Equiv.mulRight h⁻¹)]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [Equiv.coe_mulRight, map_smul]
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
      congr 2
      · group
      · group
    have := hx (T.intertwiningMap_of_isIntertwiningMap ρ σ hint)
    rw [LinearMap.toIntertwiningMap, hT] at this
    exact this
  have hE : (∑ g : G, φ (ρ g x) • σ g⁻¹) = 0 := by
    ext v
    rw [LinearMap.sum_apply]
    simpa using hv v
  have := congrArg (LinearMap.trace ℂ V') hE
  rw [map_sum, map_zero] at this
  simpa [character] using this


theorem reg_coeff {I : Type} [Fintype I] {V : I → Type} [∀ k, AddCommGroup (V k)]
    [∀ k, Module ℂ (V k)] [∀ k, FiniteDimensional ℂ (V k)]
    (U : ∀ k, Representation ℂ G (V k))
    (table : ∀ g : G, ∑ k, (finrank ℂ (V k) : ℂ) * (U k).character g =
      if g = 1 then (Nat.card G : ℂ) else 0)
    (c : G → ℂ) (h : ∀ k, ∑ g : G, c g * (U k).character g⁻¹ = 0) : c 1 = 0 := by
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have key : ∑ k, (finrank ℂ (V k) : ℂ) * ∑ g : G, c g * (U k).character g⁻¹
      = c 1 * (Nat.card G : ℂ) := by
    calc ∑ k, (finrank ℂ (V k) : ℂ) * ∑ g : G, c g * (U k).character g⁻¹
        = ∑ g : G, c g * ∑ k, (finrank ℂ (V k) : ℂ) * (U k).character g⁻¹ := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = ∑ g : G, c g * (if g⁻¹ = 1 then (Nat.card G : ℂ) else 0) := by
          simp_rw [table]
      _ = c 1 * (Nat.card G : ℂ) := by
          simp [inv_eq_one]
  have h0 : ∑ k, (finrank ℂ (V k) : ℂ) * ∑ g : G, c g * (U k).character g⁻¹ = 0 := by
    simp [h]
  rw [h0] at key
  rcases mul_eq_zero.1 key.symm with h1 | h1
  · exact h1
  · exact absurd h1 hcard

end OMA.X366810

theorem OMA.solution : type_of% @OMA.S_mo_366810.main := by
  intro G I _ _ _ _ V _ _ _ U _ table i j X n C
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard
  have hn : ∀ k, (n k : ℂ) = (Nat.card G : ℂ)⁻¹ *
      ∑ g : G, (U k).character g * ((U i).character g⁻¹ * (U j).character g⁻¹) := by
    intro k
    rw [show (n k : ℂ) = (finrank ℂ (IntertwiningMap X (U k)) : ℂ) from rfl,
      ← card_inv_mul_sum_char_mul_char_eq_finrank X (U k)]
    simp [X, char_tensor]
  refine ⟨hn, ⟨fun k => Module.finBasisOfFinrankEq ℂ _ rfl⟩, ?_⟩
  intro b
  let ψ : TensorProduct ℂ (V i) (V j) →ₗ[ℂ] (∀ k, Fin (n k) → V k) :=
    LinearMap.pi fun k => LinearMap.pi fun a => (b k a).toLinearMap
  have hψ : ∀ x k a, ψ x k a = b k a x := fun _ _ _ => rfl
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hb : ∀ k a, b k a x = 0 := fun k a => by
      rw [← hψ, hx]
      rfl
    have hf : ∀ k (f : IntertwiningMap X (U k)), f x = 0 := by
      intro k f
      rw [← (b k).sum_repr f, IntertwiningMap.sum_apply]
      simp [IntertwiningMap.smul_apply, hb]
    have hφ : ∀ φ : TensorProduct ℂ (V i) (V j) →ₗ[ℂ] ℂ, φ x = 0 := by
      intro φ
      have := OMA.X366810.reg_coeff U table (fun g => φ (X g x))
        (fun k => OMA.X366810.avg_trace_zero X (U k) x (hf k) φ)
      simpa using this
    exact (Module.forall_dual_apply_eq_zero_iff ℂ x).1 hφ
  have hdim : finrank ℂ (TensorProduct ℂ (V i) (V j)) = finrank ℂ (∀ k, Fin (n k) → V k) := by
    rw [Module.finrank_tensorProduct, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    apply Nat.cast_injective (R := ℂ)
    push_cast
    calc (finrank ℂ (V i) : ℂ) * finrank ℂ (V j)
        = ∑ g : G, (Nat.card G : ℂ)⁻¹ * ((U i).character g⁻¹ * (U j).character g⁻¹) *
            (if g = 1 then (Nat.card G : ℂ) else 0) := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_zero, inv_one,
            char_one]
          field_simp
      _ = ∑ g : G, (Nat.card G : ℂ)⁻¹ * ((U i).character g⁻¹ * (U j).character g⁻¹) *
            ∑ k, (finrank ℂ (V k) : ℂ) * (U k).character g := by
          simp_rw [table]
      _ = ∑ k, (n k : ℂ) * finrank ℂ (V k) := by
          simp_rw [hn, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g _ => ?_
          ring
  have hbij : Function.Bijective ψ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩
  let e := LinearEquiv.ofBijective ψ hbij
  refine ⟨e.trans C.symm, ?_, ?_⟩
  · intro x k a
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  · intro g x k a
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact IntertwiningMap.isIntertwining _ _ (b k a) g x
