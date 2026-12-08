import OMAStatements.S_mo_322251
import Mathlib

/-! Part 2 (any characteristic): for a maximal totally isotropic `U` and a totally isotropic `W`,
the map `W → U*`, `w ↦ B w ·` has kernel inside `W ∩ U` (maximality) and image inside the
annihilator of `W ∩ U` (isotropy of `W`), so `dim W ≤ dim (W ∩ U) + (dim U - dim (W ∩ U))`.
Part 3: the kernel has `q ^ (n - rank)` elements. -/

open Matrix Module OMA.S_mo_322251

namespace OMA.P322251

lemma symm_B {K : Type*} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    (x y : Fin n → K) : A.toBilin' x y = A.toBilin' y x := by
  rw [Matrix.toBilin'_apply, Matrix.toBilin'_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hA.apply i j]
  ring

end OMA.P322251

open OMA.P322251 in
theorem OMA.solution : type_of% @OMA.S_mo_322251.main := by
  intro K _ _ _ n A hA
  refine ⟨?_, ?_, ?_⟩
  · intro U hU v hv
    obtain ⟨hvU, hvv, hvx⟩ := hv
    constructor
    · intro x hx y hy
      obtain ⟨u1, hu1, w1, hw1, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨u2, hu2, w2, hw2, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨c1, rfl⟩ := Submodule.mem_span_singleton.mp hw1
      obtain ⟨c2, rfl⟩ := Submodule.mem_span_singleton.mp hw2
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hU u1 hu1 u2 hu2, hvx u1 hu1, symm_B hA v u2, hvx u2 hu2, hvv]
      ring
    · refine lt_of_le_of_ne le_sup_left (fun h => hvU ?_)
      rw [h]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  · intro U hU hmax W hW
    let ρ : W →ₗ[K] (U →ₗ[K] K) :=
      (LinearMap.lcomp K K U.subtype) ∘ₗ A.toBilin' ∘ₗ W.subtype
    have hρ : ∀ (w : W) (u : U), ρ w u = A.toBilin' (w : Fin n → K) (u : Fin n → K) :=
      fun _ _ => rfl
    let S : Submodule K U := W.comap U.subtype
    have hrange : LinearMap.range ρ ≤ S.dualAnnihilator := by
      rintro _ ⟨w, rfl⟩
      rw [Submodule.mem_dualAnnihilator]
      intro s hs
      rw [hρ]
      exact hW w w.2 s hs
    have hker : ∀ w ∈ LinearMap.ker ρ, (w : Fin n → K) ∈ U := by
      intro w hw
      by_contra hwU
      apply hmax
      refine ⟨w, hwU, hW w w.2 w w.2, fun x hx => ?_⟩
      rw [symm_B hA]
      have := LinearMap.congr_fun (LinearMap.mem_ker.mp hw) ⟨x, hx⟩
      rw [hρ] at this
      simpa using this
    let f : LinearMap.ker ρ →ₗ[K] S :=
      { toFun := fun w => ⟨⟨((w : W) : Fin n → K), hker w w.2⟩, (w : W).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hf : Function.Injective f := by
      intro a b hab
      have := congrArg (fun s : S => ((s : U) : Fin n → K)) hab
      exact Subtype.ext (Subtype.ext this)
    have h1 := LinearMap.finrank_range_add_finrank_ker ρ
    have h2 : finrank K (LinearMap.ker ρ) ≤ finrank K S := LinearMap.finrank_le_finrank_of_injective hf
    have h3 : finrank K (LinearMap.range ρ) ≤ finrank K S.dualAnnihilator :=
      Submodule.finrank_mono hrange
    have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq S
    omega
  · have hq : 1 < Fintype.card K := Fintype.one_lt_card
    have hcard : (Finset.univ.filter (fun v : Fin n → K => A *ᵥ v = 0)).card =
        Fintype.card K ^ finrank K (LinearMap.ker A.mulVecLin) := by
      classical
      rw [← Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker A.mulVecLin),
        ← Fintype.card_subtype]
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by simp [LinearMap.mem_ker])
    rw [hcard, Nat.log_pow hq]
    have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fin_fun] at this
    have hr : A.rank = finrank K (LinearMap.range A.mulVecLin) := rfl
    omega
