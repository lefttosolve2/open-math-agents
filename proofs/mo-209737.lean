import OMAStatements.S_mo_209737
import Mathlib

-- Problem: mo-209737
-- Upstream: https://mathoverflow.net/questions/209737
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_209737

open OMA.S_mo_209737

private theorem pair_zero_right {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (E : EllipticPairing F V) (u : V) : E.pair u 0 = 0 := by
  simpa only [zero_smul, zero_mul] using E.pair_smul_right 0 u u

private theorem difference_constant {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (E : EllipticPairing F V) (u v : V) :
    E.L u = E.L v ↔ ∃ c : F, u = v + c • E.one := by
  have hOne : E.L E.one = 0 := (E.ker_L _).2 ⟨1, (one_smul F E.one).symm⟩
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (E.ker_L (u - v)).1 (by rw [map_sub, h, sub_self])
    exact ⟨c, by simpa only [add_comm v] using sub_eq_iff_eq_add.mp hc⟩
  · rintro ⟨c, rfl⟩
    rw [map_add, map_smul, hOne, smul_zero, add_zero]

private theorem centered {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (E : EllipticPairing F V) (ρ : V) (hnorm : E.pair E.one ρ = 1)
    (f : V) (hf : ∃ u, E.L u = f) :
    ∃! u, E.L u = f ∧ E.pair u ρ = 0 := by
  obtain ⟨u, hu⟩ := hf
  let v := u + (-E.pair u ρ) • E.one
  have hv : E.L v = f := (difference_constant E v u).2 ⟨_, rfl⟩ |>.trans hu
  have hcenter : E.pair v ρ = 0 := by
    dsimp [v]
    rw [E.pair_add_left, E.pair_smul_left, hnorm, mul_one, add_neg_cancel]
  refine ⟨v, ⟨hv, hcenter⟩, ?_⟩
  rintro w ⟨hw, hwcenter⟩
  obtain ⟨c, hc⟩ := (difference_constant E w v).1 (hw.trans hv.symm)
  rw [hc, E.pair_add_left, E.pair_smul_left, hcenter, hnorm, mul_one, zero_add] at hwcenter
  simpa only [hwcenter, zero_smul, add_zero] using hc

private theorem necessary {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (E : EllipticPairing F V) (ρ : V) (hρ : E.LStar ρ = 0)
    (f : V) (hf : ∃ u, E.L u = f) :
    E.pair f ρ = 0 := by
  obtain ⟨u, rfl⟩ := hf
  rw [E.adjoint, hρ, pair_zero_right]

private def matrixPairing {F : Type} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (hker : ∀ u, A.mulVec u = 0 ↔ ∃ c : F, u = fun _ => c) :
    EllipticPairing F (Fin n → F) where
  pair := dotProduct
  pair_add_left := add_dotProduct
  pair_smul_left := smul_dotProduct
  pair_add_right := dotProduct_add
  pair_smul_right := fun c u v => dotProduct_smul c u v
  L := A.mulVecLin
  LStar := A.transpose.mulVecLin
  adjoint u v := by
    change dotProduct (A.mulVec u) v = dotProduct u (A.transpose.mulVec v)
    rw [dotProduct_comm (A.mulVec u), Matrix.dotProduct_transpose_mulVec]
  one := fun _ => 1
  ker_L u := by
    change A.mulVec u = 0 ↔ ∃ c : F, u = c • (fun _ : Fin n => (1 : F))
    simpa only [Pi.smul_def, smul_eq_mul, mul_one] using hker u

private theorem finite_solvability {F : Type} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (ρ : Fin n → F)
    (hker : ∀ u, A.mulVec u = 0 ↔ ∃ c : F, u = fun _ => c)
    (hρ : A.transpose.mulVec ρ = 0)
    (hnorm : (∑ i : Fin n, ρ i) = 1) :
    (∀ ψ, A.transpose.mulVec ψ = 0 ↔ ∃ c : F, ψ = c • ρ) ∧
    (∀ f, (∃ u, A.mulVec u = f) ↔ ∑ i : Fin n, f i * ρ i = 0) ∧
    (∀ f, ∑ i : Fin n, f i * ρ i = 0 →
      ∃! u, A.mulVec u = f ∧ ∑ i : Fin n, u i * ρ i = 0) := by
  let E := matrixPairing A hker
  have hPair : E.pair E.one ρ = 1 := by
    change (∑ i : Fin n, 1 * ρ i) = 1
    simpa only [one_mul] using hnorm
  have hOne : E.one ≠ 0 := by
    intro he
    have hh := congrArg (fun u => E.pair u ρ) he
    change dotProduct E.one ρ = dotProduct 0 ρ at hh
    simp only [zero_dotProduct] at hh
    exact one_ne_zero (hPair.symm.trans hh)
  have hρne : ρ ≠ 0 := by
    intro he
    rw [he, pair_zero_right] at hPair
    exact zero_ne_one hPair
  have hKer : LinearMap.ker A.mulVecLin = Submodule.span F {E.one} := by
    ext u
    rw [Submodule.mem_span_singleton, LinearMap.mem_ker]
    change E.L u = 0 ↔ _
    simpa only [eq_comm] using E.ker_L u
  have hDimKer : Module.finrank F (LinearMap.ker A.mulVecLin) = 1 := by
    rw [hKer, finrank_span_singleton hOne]
  have hRank := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank F (LinearMap.ker A.mulVecLin) = _ at hRank
  rw [hDimKer] at hRank
  have hRankT := A.transpose.mulVecLin.finrank_range_add_finrank_ker
  change A.transpose.rank + Module.finrank F (LinearMap.ker A.transpose.mulVecLin) = _ at hRankT
  rw [Matrix.rank_transpose] at hRankT
  have hDimKerT : Module.finrank F (LinearMap.ker A.transpose.mulVecLin) = 1 := by
    omega
  have hKerT : Submodule.span F {ρ} = LinearMap.ker A.transpose.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem ρ _).mpr hρ
    · rw [finrank_span_singleton hρne, hDimKerT]
  let pairing : (Fin n → F) →ₗ[F] F := (dotProductBilin F F).flip ρ
  have hPairOne : pairing E.one = 1 := hPair
  have hPairRange : LinearMap.range pairing = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro c
    exact ⟨c • E.one, by rw [map_smul, hPairOne, smul_eq_mul, mul_one]⟩
  have hPairRank := pairing.finrank_range_add_finrank_ker
  rw [hPairRange, finrank_top, Module.finrank_self] at hPairRank
  have hRange : LinearMap.range A.mulVecLin = LinearMap.ker pairing := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro f ⟨u, rfl⟩
      exact necessary E ρ hρ _ ⟨u, rfl⟩
    · change A.rank = _
      omega
  have hSolve (f : Fin n → F) : (∃ u, A.mulVec u = f) ↔ ∑ i : Fin n, f i * ρ i = 0 :=
    SetLike.ext_iff.mp hRange f
  refine ⟨?_, hSolve, fun f hf => centered E ρ hPair f ((hSolve f).2 hf)⟩
  intro ψ
  change ψ ∈ LinearMap.ker A.transpose.mulVecLin ↔ _
  rw [← hKerT, Submodule.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

private theorem nonDiv_ker (u : Fin 3 → ℚ) :
    nonDivMatrix.mulVec u = 0 ↔ ∃ c : ℚ, u = fun _ => c := by
  constructor
  · intro h
    have h0 := congrFun h (0 : Fin 3)
    have h1 := congrFun h (1 : Fin 3)
    norm_num [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1
    refine ⟨u 0, funext fun i => ?_⟩
    fin_cases i
    · rfl
    · change u 1 = u 0
      linarith
    · change u 2 = u 0
      linarith
  · rintro ⟨c, rfl⟩
    funext i
    fin_cases i <;>
      norm_num [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two] <;> ring

private theorem nonDiv_invariant : nonDivMatrix.transpose.mulVec nonDivDensity = 0 := by
  funext i
  fin_cases i <;>
    norm_num [nonDivMatrix, nonDivDensity, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

private theorem nonDiv_normalized : (∑ i : Fin 3, nonDivDensity i) = 1 := by
  norm_num [nonDivDensity, Fin.sum_univ_three, Matrix.cons_val_two]

private theorem nonDiv_positive (i : Fin 3) : 0 < nonDivDensity i := by
  fin_cases i <;> norm_num [nonDivDensity]

private theorem nonDiv_unsolvable :
    ∃ f : Fin 3 → ℚ, (∑ i : Fin 3, f i) = 0 ∧ ¬ ∃ u, nonDivMatrix.mulVec u = f := by
  refine ⟨![1, 0, -1], by norm_num [Fin.sum_univ_three, Matrix.cons_val_two], ?_⟩
  intro hf
  have h := (finite_solvability nonDivMatrix nonDivDensity nonDiv_ker
    nonDiv_invariant nonDiv_normalized).2.1 _ |>.mp hf
  norm_num [nonDivDensity, Fin.sum_univ_three, Matrix.cons_val_two] at h

private theorem nonDiv_solvable :
    ∃ f : Fin 3 → ℚ, (∑ i : Fin 3, f i) ≠ 0 ∧ ∃ u, nonDivMatrix.mulVec u = f := by
  refine ⟨nonDivMatrix.mulVec ![1, 0, 0], ?_, ⟨![1, 0, 0], rfl⟩⟩
  norm_num [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

end OMA.Aux_mo_209737

theorem OMA.solution : type_of% @OMA.S_mo_209737.main := by
  open OMA.Aux_mo_209737 in
  refine ⟨?_, @finite_solvability, nonDiv_ker, nonDiv_invariant, nonDiv_positive,
    nonDiv_normalized, nonDiv_unsolvable, nonDiv_solvable⟩
  intro F V _ _ _ E ρ hρ hnorm
  exact ⟨necessary E ρ hρ, difference_constant E, centered E ρ hnorm,
    fun h => necessary E E.one h⟩
