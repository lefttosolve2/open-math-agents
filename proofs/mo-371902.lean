import OMAStatements.S_mo_371902
import Mathlib

namespace Mo371902

open OMA.S_mo_371902 Matrix

private lemma abel_rearrangement {n : ℕ} (α β : Fin n → ℝ) (hα : Antitone α) (hβ : Antitone β)
    (D : Fin n → Fin n → ℝ) (hD_nonneg : ∀ i j, 0 ≤ D i j)
    (hD_row : ∀ i, ∑ j, D i j = 1) (hD_col : ∀ j, ∑ i, D i j = 1) :
    ∑ i, ∑ j, α i * β j * D i j ≤ ∑ i, α i * β i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let last : Fin n := ⟨n - 1, by omega⟩
    let δ : Fin n → ℝ := fun k => if h : k.val + 1 < n then α k - α ⟨k.val + 1, h⟩ else 0
    have hδ_nonneg : ∀ k : Fin n, 0 ≤ δ k := by
      intro k
      dsimp only [δ]
      split_ifs with h
      · exact sub_nonneg.mpr (hα (show k ≤ ⟨k.val + 1, h⟩ by simp [Fin.le_def]))
      · exact le_rfl
    have hα_decomp : ∀ i : Fin n,
        α i = α last + ∑ k ∈ Finset.univ.filter (fun k : Fin n => i ≤ k), δ k := by
      intro i
      -- Prove by downward induction on m = n - 1 - i.val
      suffices ∀ m : ℕ, ∀ (i : Fin n), n - 1 - i.val = m →
          α i = α last + ∑ k ∈ Finset.univ.filter (fun k : Fin n => i ≤ k), δ k from
        this (n - 1 - i.val) i rfl
      intro m
      induction m with
      | zero =>
        intro i hm
        have hi : i = last := by ext; dsimp [last]; omega
        subst hi
        have hflt : Finset.univ.filter (fun k : Fin n => last ≤ k) = {last} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by ext; dsimp [last] at h ⊢; omega, fun h => h ▸ le_rfl⟩
        rw [hflt, Finset.sum_singleton]
        have hnot : ¬ (last.val + 1 < n) := by dsimp [last]; omega
        simp [δ, hnot]
      | succ m ih =>
        intro i hm
        have hlt : i.val + 1 < n := by omega
        let i' : Fin n := ⟨i.val + 1, hlt⟩
        have hi' : n - 1 - i'.val = m := by dsimp [i']; omega
        have hsplit : Finset.univ.filter (fun k : Fin n => i ≤ k) =
            insert i (Finset.univ.filter (fun k : Fin n => i' ≤ k)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_def, Fin.ext_iff, i']
          omega
        have hnotmem : i ∉ Finset.univ.filter (fun k : Fin n => i' ≤ k) := by
          simp [Fin.le_def, i']
        rw [hsplit, Finset.sum_insert hnotmem]
        have hih := ih i' hi'
        have hδi : δ i = α i - α i' := by simp [δ, hlt, i']
        linarith
    -- Key partial-sum inequality for each k
    have hstep : ∀ k : Fin n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), ∑ j, β j * D i j ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ k), β j := by
      intro k
      let w : Fin n → ℝ := fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), D i j
      have hw_nonneg : ∀ j, 0 ≤ w j := fun j => Finset.sum_nonneg (fun i _ => hD_nonneg i j)
      have hw_le_one : ∀ j, w j ≤ 1 := fun j => by
        calc w j ≤ ∑ i : Fin n, D i j :=
              Finset.sum_le_univ_sum_of_nonneg (fun i => hD_nonneg i j)
          _ = 1 := hD_col j
      have hw_sum : ∑ j : Fin n, w j = (Finset.univ.filter (fun j : Fin n => j ≤ k)).card := by
        simp only [w]
        rw [Finset.sum_comm]
        simp_rw [hD_row]
        simp
      have hlhs : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), ∑ j, β j * D i j =
          ∑ j : Fin n, β j * w j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.mul_sum]
      rw [hlhs]
      let S := Finset.univ.filter (fun j : Fin n => j ≤ k)
      let T := Finset.univ.filter (fun j : Fin n => ¬ j ≤ k)
      have hST : (Finset.univ : Finset (Fin n)) = S ∪ T := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, S, T]; exact em _
      have hdisj : Disjoint S T := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2 h1
      have hsum_bal : ∑ j ∈ S, (1 - w j) = ∑ j ∈ T, w j := by
        have h1 : ∑ j ∈ S, w j + ∑ j ∈ T, w j = (S.card : ℝ) := by
          rw [← Finset.sum_union hdisj, ← hST, hw_sum]
        have h2 : ∑ j ∈ S, (1 - w j) = (S.card : ℝ) - ∑ j ∈ S, w j := by
          rw [Finset.sum_sub_distrib]; simp
        linarith
      have hdiff : (∑ j ∈ S, β j) - (∑ j : Fin n, β j * w j) =
          (∑ j ∈ S, (β j - β k) * (1 - w j)) + (∑ j ∈ T, (β k - β j) * w j) := by
        rw [hST, Finset.sum_union hdisj]
        have hA : ∑ j ∈ S, (β j - β k) * (1 - w j) =
            (∑ j ∈ S, β j) - (∑ j ∈ S, β j * w j) - β k * ∑ j ∈ S, (1 - w j) := by
          rw [Finset.mul_sum]
          calc ∑ j ∈ S, (β j - β k) * (1 - w j)
              = ∑ j ∈ S, (β j - β j * w j - β k * (1 - w j)) := by
                refine Finset.sum_congr rfl (fun j _ => by ring)
            _ = (∑ j ∈ S, β j) - (∑ j ∈ S, β j * w j) - ∑ j ∈ S, β k * (1 - w j) := by
                simp only [Finset.sum_sub_distrib]
        have hB : ∑ j ∈ T, (β k - β j) * w j =
            β k * (∑ j ∈ T, w j) - ∑ j ∈ T, β j * w j := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hA, hB, hsum_bal]
        ring
      have hS_nn : 0 ≤ ∑ j ∈ S, (β j - β k) * (1 - w j) :=
        Finset.sum_nonneg (fun j hj => mul_nonneg
          (sub_nonneg.mpr (hβ (Finset.mem_filter.mp hj).2))
          (sub_nonneg.mpr (hw_le_one j)))
      have hT_nn : 0 ≤ ∑ j ∈ T, (β k - β j) * w j :=
        Finset.sum_nonneg (fun j hj => mul_nonneg
          (sub_nonneg.mpr (hβ (le_of_not_ge (Finset.mem_filter.mp hj).2)))
          (hw_nonneg j))
      linarith
    -- Assemble LHS and RHS using hα_decomp
    have hLHS : ∑ i, ∑ j, α i * β j * D i j =
        α last * (∑ j, β j) +
        ∑ k : Fin n, δ k * (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), ∑ j, β j * D i j) := by
      have h1 : ∀ i : Fin n, ∑ j, α i * β j * D i j =
          α last * (∑ j, β j * D i j) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => i ≤ k), δ k * (∑ j, β j * D i j) := by
        intro i
        have := hα_decomp i
        calc ∑ j, α i * β j * D i j
            = α i * ∑ j, β j * D i j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
          _ = (α last + ∑ k ∈ Finset.univ.filter (fun k : Fin n => i ≤ k), δ k) *
                ∑ j, β j * D i j := by rw [this]
          _ = α last * (∑ j, β j * D i j) +
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => i ≤ k), δ k * (∑ j, β j * D i j) := by
              rw [add_mul, Finset.sum_mul]
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.mul_sum, hD_col j, mul_one]
      · calc ∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => i ≤ k), δ k * (∑ j, β j * D i j)
            = ∑ i : Fin n, ∑ k : Fin n, if i ≤ k then δ k * (∑ j, β j * D i j) else 0 := by
              refine Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_filter])
          _ = ∑ k : Fin n, ∑ i : Fin n, if i ≤ k then δ k * (∑ j, β j * D i j) else 0 :=
              Finset.sum_comm
          _ = ∑ k : Fin n, δ k * (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), ∑ j, β j * D i j) := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [← Finset.sum_filter, Finset.mul_sum]
    have hRHS : ∑ i, α i * β i =
        α last * (∑ j, β j) +
        ∑ k : Fin n, δ k * (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ k), β j) := by
      have h1 : ∀ i : Fin n, α i * β i =
          α last * β i + ∑ k ∈ Finset.univ.filter (fun k : Fin n => i ≤ k), δ k * β i := by
        intro i
        rw [hα_decomp i, add_mul, Finset.sum_mul]
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.mul_sum]
      · calc ∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => i ≤ k), δ k * β i
            = ∑ i : Fin n, ∑ k : Fin n, if i ≤ k then δ k * β i else 0 := by
              refine Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_filter])
          _ = ∑ k : Fin n, ∑ i : Fin n, if i ≤ k then δ k * β i else 0 :=
              Finset.sum_comm
          _ = ∑ k : Fin n, δ k * (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ k), β j) := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [← Finset.sum_filter, Finset.mul_sum]
    rw [hLHS, hRHS]
    exact add_le_add le_rfl (Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hstep k) (hδ_nonneg k)))

private lemma trace_sq_eq_sum_eig_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (M * M).trace = ∑ i, hM.eigenvalues i ^ 2 := by
  let U : Matrix (Fin n) (Fin n) ℝ := hM.eigenvectorUnitary
  have hU_mul : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU_mul' : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hspec : M = U * diagonal hM.eigenvalues * Uᵀ := by
    have := hM.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using this
  have hMM : M * M = U * (diagonal hM.eigenvalues * diagonal hM.eigenvalues) * Uᵀ := by
    conv_lhs => rw [hspec]
    calc (U * diagonal hM.eigenvalues * Uᵀ) * (U * diagonal hM.eigenvalues * Uᵀ)
        = U * diagonal hM.eigenvalues * (Uᵀ * U) * diagonal hM.eigenvalues * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal hM.eigenvalues * diagonal hM.eigenvalues) * Uᵀ := by
          rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hMM, Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.diagonal_mul_diagonal]
  simp [Matrix.trace, sq]

private theorem proof_main :
    ∀ (n : ℕ) (block : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
      let B := blockApprox block A
      ∃ (hB : B.IsHermitian) (σ : Equiv.Perm (Fin n)),
        ∑ i, (hA.eigenvalues i - hB.eigenvalues (σ i)) ^ 2 ≤
          ∑ i, ∑ j, if block i = block j then 0 else A i j ^ 2 := by
  intro n block A hA B
  have hB : B.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, B, blockApprox, Matrix.of_apply]
    have hAij : A j i = A i j := by
      have := congrFun (congrFun hA i) j
      simpa [Matrix.conjTranspose_apply] using this
    by_cases h : block i = block j
    · rw [if_pos h.symm, if_pos h, hAij]
    · rw [if_neg (Ne.symm h), if_neg h]
  refine ⟨hB, 1, ?_⟩
  simp only [Equiv.Perm.coe_one, id_eq]
  -- Express RHS as trace ((A - B) * (A - B))
  have hRHS : (∑ i, ∑ j, if block i = block j then 0 else A i j ^ 2) =
      ((A - B) * (A - B)).trace := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hAji : A j i = A i j := by
      have := congrFun (congrFun hA i) j
      simpa [Matrix.conjTranspose_apply] using this
    have hBji : B j i = B i j := by
      have := congrFun (congrFun hB i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [Matrix.sub_apply, Matrix.sub_apply, hAji, hBji]
    simp only [B, blockApprox, Matrix.of_apply]
    split_ifs <;> ring
  have htr_expand : ((A - B) * (A - B)).trace =
      (A * A).trace + (B * B).trace - 2 * (A * B).trace := by
    have hsub : (A - B) * (A - B) = A * A - A * B - B * A + B * B := by noncomm_ring
    rw [hsub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm B A]
    ring
  rw [hRHS, htr_expand, trace_sq_eq_sum_eig_sq hA, trace_sq_eq_sum_eig_sq hB]
  -- Bound (A * B).trace ≤ ∑ i, hA.eigenvalues i * hB.eigenvalues i
  have hAB_le : (A * B).trace ≤ ∑ i, hA.eigenvalues i * hB.eigenvalues i := by
    let UA : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
    let UB : Matrix (Fin n) (Fin n) ℝ := hB.eigenvectorUnitary
    let U : Matrix (Fin n) (Fin n) ℝ := UAᵀ * UB
    have hUA1 : UA * UAᵀ = 1 := by
      simpa [UA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hUA2 : UAᵀ * UA = 1 := by
      simpa [UA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hUB1 : UB * UBᵀ = 1 := by
      simpa [UB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hB.eigenvectorUnitary
    have hUB2 : UBᵀ * UB = 1 := by
      simpa [UB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hB.eigenvectorUnitary
    have hU1 : U * Uᵀ = 1 := by
      dsimp [U]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc UAᵀ * UB * (UBᵀ * UA) = UAᵀ * (UB * UBᵀ) * UA := by simp only [Matrix.mul_assoc]
        _ = UAᵀ * UA := by rw [hUB1, Matrix.mul_one]
        _ = 1 := hUA2
    have hU2 : Uᵀ * U = 1 := by
      dsimp [U]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc UBᵀ * UA * (UAᵀ * UB) = UBᵀ * (UA * UAᵀ) * UB := by simp only [Matrix.mul_assoc]
        _ = UBᵀ * UB := by rw [hUA1, Matrix.mul_one]
        _ = 1 := hUB2
    have hspecA : A = UA * diagonal hA.eigenvalues * UAᵀ := by
      simpa [UA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
    have hspecB : B = UB * diagonal hB.eigenvalues * UBᵀ := by
      simpa [UB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
    have htrAB : (A * B).trace =
        ∑ i, ∑ j, hA.eigenvalues i * hB.eigenvalues j * (U i j) ^ 2 := by
      calc (A * B).trace
          = ((UA * diagonal hA.eigenvalues * UAᵀ) * (UB * diagonal hB.eigenvalues * UBᵀ)).trace := by
            rw [← hspecA, ← hspecB]
        _ = (diagonal hA.eigenvalues * (UAᵀ * UB) * diagonal hB.eigenvalues * (UBᵀ * UA)).trace := by
            have h1 : (UA * diagonal hA.eigenvalues * UAᵀ) * (UB * diagonal hB.eigenvalues * UBᵀ) =
                UA * (diagonal hA.eigenvalues * (UAᵀ * UB) * diagonal hB.eigenvalues * UBᵀ) := by
              simp only [Matrix.mul_assoc]
            rw [h1, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
        _ = (diagonal hA.eigenvalues * U * diagonal hB.eigenvalues * Uᵀ).trace := by
            dsimp [U]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = ∑ i, ∑ j, hA.eigenvalues i * hB.eigenvalues j * (U i j) ^ 2 := by
            rw [Matrix.trace]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Matrix.diag_apply, Matrix.mul_apply]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
            ring
    rw [htrAB]
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
    let g : Fin n ≃ Fin n := (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv.trans e
    have hα_anti : Antitone (fun i : Fin n => hA.eigenvalues (g i)) := by
      intro a b hab
      change hA.eigenvalues₀ (e.symm (g b)) ≤ hA.eigenvalues₀ (e.symm (g a))
      have hga : e.symm (g a) = Fin.cast (Fintype.card_fin n).symm a := by simp [g]
      have hgb : e.symm (g b) = Fin.cast (Fintype.card_fin n).symm b := by simp [g]
      rw [hga, hgb]
      exact hA.eigenvalues₀_antitone (show Fin.cast (Fintype.card_fin n).symm a ≤
        Fin.cast (Fintype.card_fin n).symm b by simpa using hab)
    have hβ_anti : Antitone (fun i : Fin n => hB.eigenvalues (g i)) := by
      intro a b hab
      change hB.eigenvalues₀ (e.symm (g b)) ≤ hB.eigenvalues₀ (e.symm (g a))
      have hga : e.symm (g a) = Fin.cast (Fintype.card_fin n).symm a := by simp [g]
      have hgb : e.symm (g b) = Fin.cast (Fintype.card_fin n).symm b := by simp [g]
      rw [hga, hgb]
      exact hB.eigenvalues₀_antitone (show Fin.cast (Fintype.card_fin n).symm a ≤
        Fin.cast (Fintype.card_fin n).symm b by simpa using hab)
    have hD_row : ∀ i : Fin n, ∑ j : Fin n, (U (g i) (g j)) ^ 2 = 1 := by
      intro i
      rw [Equiv.sum_comp g (fun x => (U (g i) x) ^ 2)]
      have h := congrFun (congrFun hU1 (g i)) (g i)
      simpa [Matrix.mul_apply, sq] using h
    have hD_col : ∀ j : Fin n, ∑ i : Fin n, (U (g i) (g j)) ^ 2 = 1 := by
      intro j
      rw [Equiv.sum_comp g (fun x => (U x (g j)) ^ 2)]
      have h := congrFun (congrFun hU2 (g j)) (g j)
      simpa [Matrix.mul_apply, sq] using h
    have hrearr := abel_rearrangement
      (fun i => hA.eigenvalues (g i)) (fun i => hB.eigenvalues (g i))
      hα_anti hβ_anti (fun i j => (U (g i) (g j)) ^ 2)
      (fun i j => sq_nonneg _) hD_row hD_col
    have hlhs_eq : ∑ i, ∑ j, hA.eigenvalues i * hB.eigenvalues j * U i j ^ 2 =
        ∑ i, ∑ j, hA.eigenvalues (g i) * hB.eigenvalues (g j) * U (g i) (g j) ^ 2 := by
      rw [← Equiv.sum_comp g (fun i => ∑ j, hA.eigenvalues i * hB.eigenvalues j * U i j ^ 2)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Equiv.sum_comp g (fun j => hA.eigenvalues (g i) * hB.eigenvalues j * U (g i) j ^ 2)]
    have hrhs_eq : ∑ i, hA.eigenvalues i * hB.eigenvalues i =
        ∑ i, hA.eigenvalues (g i) * hB.eigenvalues (g i) :=
      (Equiv.sum_comp g (fun i => hA.eigenvalues i * hB.eigenvalues i)).symm
    rw [hlhs_eq, hrhs_eq]
    exact hrearr
  have hexp : ∑ i, (hA.eigenvalues i - hB.eigenvalues i) ^ 2 =
      (∑ i, hA.eigenvalues i ^ 2) + (∑ i, hB.eigenvalues i ^ 2) -
        2 * ∑ i, hA.eigenvalues i * hB.eigenvalues i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  linarith

end Mo371902

theorem OMA.solution : type_of% @OMA.S_mo_371902.main := Mo371902.proof_main
