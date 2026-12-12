import OMAStatements.S_mo_209737
import Mathlib

open Matrix Module OMA.S_mo_209737 in
/-- Fredholm alternative: abstractly via the adjoint pairing; for matrices via rank-nullity and rank(Aᵀ) = rank(A), so ker Aᵀ = span ρ and range A = ρ^⊥; the 3x3 example is checked by direct computation. -/
theorem OMA.solution : type_of% @OMA.S_mo_209737.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F V _ _ _ E ρ hρ h1
    have pz : ∀ u, E.pair u 0 = 0 := by
      intro u; have := E.pair_smul_right 0 u ρ; simpa using this
    have Lone : E.L E.one = 0 := (E.ker_L E.one).2 ⟨1, by simp⟩
    have hb : ∀ u₁ u₂, E.L u₁ = E.L u₂ ↔ ∃ c : F, u₁ = u₂ + c • E.one := by
      intro u₁ u₂
      constructor
      · intro h
        obtain ⟨c, hc⟩ := (E.ker_L (u₁ - u₂)).1 (by rw [map_sub, h, sub_self])
        exact ⟨c, by rw [← hc]; abel⟩
      · rintro ⟨c, rfl⟩; rw [map_add, map_smul, Lone, smul_zero, add_zero]
    refine ⟨?_, hb, ?_, ?_⟩
    · rintro f ⟨u, rfl⟩; rw [E.adjoint, hρ, pz]
    · rintro f ⟨u, rfl⟩
      refine ⟨u + (-(E.pair u ρ)) • E.one, ⟨?_, ?_⟩, ?_⟩
      · rw [map_add, map_smul, Lone, smul_zero, add_zero]
      · rw [E.pair_add_left, E.pair_smul_left, h1]; ring
      · rintro v ⟨hv, hv0⟩
        have hL : E.L v = E.L (u + (-(E.pair u ρ)) • E.one) := by
          rw [hv, map_add, map_smul, Lone, smul_zero, add_zero]
        obtain ⟨c, hc⟩ := (hb _ _).1 hL
        have : E.pair v ρ = c := by
          rw [hc, E.pair_add_left, E.pair_add_left, E.pair_smul_left, E.pair_smul_left, h1]; ring
        rw [hv0] at this
        rw [hc, ← this, zero_smul, add_zero]
    · intro hone; rintro f ⟨u, rfl⟩; rw [E.adjoint, hone, pz]
  · intro F _ n A ρ hker hρ hsum
    let one : Fin n → F := fun _ => 1
    have hK : LinearMap.ker A.mulVecLin = F ∙ one := by
      ext u
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hker, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨c, rfl⟩; exact ⟨c, by funext i; simp [one]⟩
      · rintro ⟨c, rfl⟩; exact ⟨c, by funext i; simp [one]⟩
    have hn : one ≠ 0 := by
      intro h
      have e : ∑ i, ρ i = ∑ i, ρ i * one i := by simp [one]
      rw [e, h] at hsum; simp at hsum
    have hρ0 : ρ ≠ 0 := by intro h; rw [h] at hsum; simp at hsum
    have dimK : finrank F (LinearMap.ker A.mulVecLin) = 1 := by
      rw [hK, finrank_span_singleton hn]
    have rn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have rnT := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
    have hr : Aᵀ.rank = A.rank := Matrix.rank_transpose A
    unfold Matrix.rank at hr
    simp only [Module.finrank_fin_fun] at rn rnT
    have dimKT : finrank F (LinearMap.ker Aᵀ.mulVecLin) = 1 := by omega
    have hKT : F ∙ ρ = LinearMap.ker Aᵀ.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).2
          (by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hρ))
        (by rw [dimKT, finrank_span_singleton hρ0])
    let φ : (Fin n → F) →ₗ[F] F :=
      { toFun := fun f => ∑ i, f i * ρ i
        map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intro c x; simp [Finset.mul_sum, mul_assoc] }
    have hφ : Function.Surjective φ := by
      intro c; refine ⟨c • one, ?_⟩
      show ∑ i, (c • one) i * ρ i = c
      simp [one, ← Finset.mul_sum, hsum]
    have rφ : finrank F (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.2 hφ, finrank_top, Module.finrank_self]
    have rnφ := LinearMap.finrank_range_add_finrank_ker φ
    simp only [Module.finrank_fin_fun] at rnφ
    have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker φ := by
      rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker]
      show ∑ i, (A *ᵥ u) i * ρ i = 0
      have e : ∑ i, (A *ᵥ u) i * ρ i = (A *ᵥ u) ⬝ᵥ ρ := rfl
      rw [e, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hρ, zero_dotProduct]
    have hreq : LinearMap.range A.mulVecLin = LinearMap.ker φ :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hb : ∀ f, (∃ u, A.mulVec u = f) ↔ ∑ i : Fin n, f i * ρ i = 0 := by
      intro f
      have := SetLike.ext_iff.mp hreq f
      simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
      exact this
    have Aone : A *ᵥ one = 0 := (hker one).2 ⟨1, rfl⟩
    refine ⟨?_, hb, ?_⟩
    · intro ψ
      have h1 : ψ ∈ LinearMap.ker Aᵀ.mulVecLin ↔ ψ ∈ F ∙ ρ := by rw [hKT]
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton] at h1
      rw [h1]
      constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, hc.symm⟩
    · intro f hf
      obtain ⟨u, hu⟩ := (hb f).2 hf
      set c := ∑ i, u i * ρ i with hc
      have e0 : (fun i => u i - c) = u - c • one := by funext i; simp [one]
      have hA0 : A *ᵥ (fun i => u i - c) = f := by
        rw [e0, Matrix.mulVec_sub, Matrix.mulVec_smul, Aone, smul_zero, sub_zero, hu]
      have hs0 : ∑ i, (u i - c) * ρ i = 0 := by
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
        rw [← hc]; ring
      refine ⟨fun i => u i - c, ⟨hA0, hs0⟩, ?_⟩
      rintro v ⟨hv, hv0⟩
      have hz : A *ᵥ (v - fun i => u i - c) = 0 := by
        rw [Matrix.mulVec_sub, hv, hA0, sub_self]
      obtain ⟨d, hd⟩ := (hker _).1 hz
      have e : ∀ i, v i = (u i - c) + d := by
        intro i; have := congrFun hd i; simp only [Pi.sub_apply] at this
        linear_combination this
      have : ∑ i, v i * ρ i = ∑ i, (u i - c) * ρ i + d := by
        simp only [e, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one]
      rw [hv0, hs0] at this
      have hd0 : d = 0 := by rw [zero_add] at this; exact this.symm
      funext i; rw [e i, hd0, add_zero]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      constructor
      · intro h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        have h2 := congrFun h 2
        simp [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
        refine ⟨u 0, funext fun i => ?_⟩
        fin_cases i <;> simp <;> linarith
      · rintro ⟨c, rfl⟩
        funext i
        fin_cases i <;> simp [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    · funext i
      fin_cases i <;> simp [nonDivMatrix, nonDivDensity, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.transpose_apply] <;> norm_num
    · intro i; fin_cases i <;> simp [nonDivDensity] <;> norm_num
    · simp [nonDivDensity, Fin.sum_univ_three]; norm_num
    · refine ⟨![1, 0, -1], by simp [Fin.sum_univ_three], ?_⟩
      rintro ⟨u, hu⟩
      have h0 := congrFun hu 0
      have h1 := congrFun hu 1
      have h2 := congrFun hu 2
      simp [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
      linarith
    · refine ⟨![-2, 1, 1 / 2], by simp [Fin.sum_univ_three]; norm_num, ![1, 0, 0], ?_⟩
      funext i
      fin_cases i <;> simp [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
