import OMAStatements.S_arxiv_2302_06824
import Mathlib

-- Proof of arxiv-2302.06824
-- Credit: @shingokmg
-- Method: P is injective and its range is ker U (dimension count), so
-- ker [U; S] = ker U ∩ ker S = P(ker (S P)); and since S is positive semidefinite,
-- ker (Pᵀ S P) = ker (S P). Rank–nullity then gives rank [U; S] = j + rank (Pᵀ S P).

namespace OMA.P_arxiv_2302_06824

open Matrix Module

theorem main_aux (N j n : ℕ) (U : Matrix (Fin j) (Fin N) ℝ) (P : Matrix (Fin N) (Fin (N - j)) ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) (hjn : j ≤ n) (hU : U.rank = j) (hP : Pᵀ * P = 1)
    (hUP : U * P = 0) (hS : S.PosSemidef) :
    ((Pᵀ * S * P).rank = n - j ↔ (fromRows U S).rank = n) := by
  set p := P.mulVecLin with hpdef
  have hp_inj : Function.Injective p := by
    intro x y h
    have := congrArg (fun v => Pᵀ *ᵥ v) h
    simpa [p, Matrix.mulVec_mulVec, hP] using this
  have hjN : j ≤ N := by
    have := Matrix.rank_le_width U
    omega
  have hkerU : finrank ℝ (LinearMap.ker U.mulVecLin) = N - j := by
    have h := LinearMap.finrank_range_add_finrank_ker U.mulVecLin
    rw [Module.finrank_fin_fun] at h
    have : finrank ℝ (LinearMap.range U.mulVecLin) = j := hU
    omega
  have hrange : LinearMap.range p = LinearMap.ker U.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, rfl⟩
      simp [p, Matrix.mulVec_mulVec, hUP]
    · rw [LinearMap.finrank_range_of_inj hp_inj, Module.finrank_fin_fun, hkerU]
  have hkerSP : LinearMap.ker (Pᵀ * S * P).mulVecLin = LinearMap.ker (S * P).mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h
      have h1 : x ⬝ᵥ ((Pᵀ * S * P) *ᵥ x) = 0 := by rw [h, dotProduct_zero]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose] at h1
      have h2 := (hS.dotProduct_mulVec_zero_iff (P *ᵥ x)).1 (by simpa using h1)
      rw [← Matrix.mulVec_mulVec]
      exact h2
    · intro h
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h, mulVec_zero]
  have hkerRows : LinearMap.ker (fromRows U S).mulVecLin =
      (LinearMap.ker (S * P).mulVecLin).map p := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec,
      Submodule.mem_map]
    constructor
    · intro h
      have hxU : U *ᵥ x = 0 := funext fun i => by simpa using congrFun h (Sum.inl i)
      have hxS : S *ᵥ x = 0 := funext fun i => by simpa using congrFun h (Sum.inr i)
      have : x ∈ LinearMap.range p := by
        rw [hrange]; simpa using hxU
      obtain ⟨y, rfl⟩ := this
      refine ⟨y, ?_, rfl⟩
      simpa [p, Matrix.mulVec_mulVec] using hxS
    · rintro ⟨y, hy, rfl⟩
      have hU0 : U *ᵥ (p y) = 0 := by
        have : p y ∈ LinearMap.ker U.mulVecLin := hrange ▸ ⟨y, rfl⟩
        simpa using this
      have hS0 : S *ᵥ (p y) = 0 := by
        simpa [p, Matrix.mulVec_mulVec] using hy
      rw [hU0, hS0]
      ext (i | i) <;> rfl
  set K := finrank ℝ (LinearMap.ker (S * P).mulVecLin)
  have hK : K ≤ N - j := by
    have := Submodule.finrank_le (LinearMap.ker (S * P).mulVecLin)
    rwa [Module.finrank_fin_fun] at this
  have hr1 : (Pᵀ * S * P).rank = N - j - K := by
    have h := LinearMap.finrank_range_add_finrank_ker (Pᵀ * S * P).mulVecLin
    rw [Module.finrank_fin_fun, hkerSP] at h
    have : (Pᵀ * S * P).rank = finrank ℝ (LinearMap.range (Pᵀ * S * P).mulVecLin) := rfl
    omega
  have hr2 : (fromRows U S).rank = N - K := by
    have h := LinearMap.finrank_range_add_finrank_ker (fromRows U S).mulVecLin
    rw [Module.finrank_fin_fun, hkerRows,
      (Submodule.equivMapOfInjective p hp_inj _).finrank_eq.symm] at h
    have : (fromRows U S).rank = finrank ℝ (LinearMap.range (fromRows U S).mulVecLin) := rfl
    omega
  rw [hr1, hr2]
  omega

end OMA.P_arxiv_2302_06824

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_06824.main :=
  fun N j n U P S hjn hU hP hUP hS => OMA.P_arxiv_2302_06824.main_aux N j n U P S hjn hU hP hUP hS
