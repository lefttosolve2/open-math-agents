import OMAStatements.S_mo_292971
import Mathlib

/-!
(A) A split decomposition is a merged one with M a i j = x a i * y a j; a merged term
M a ⊗ v a splits into min m n pure terms (rows or columns of the matrix M a).
Closures follow by monotonicity.
(B) The all-ones tensor has split rank 1, while merged rank 0 tensors are zero.
(C) The diagonal tensor has merged rank 1, but an (r+1)-minor of the first flattening
is a continuous function vanishing on split rank r tensors and equal to 1 on it.
-/

open OMA.S_mo_292971 in
theorem OMA.solution : type_of% @OMA.S_mo_292971.main := by
  intro m n s hm hn d hd
  have ones : (fun _ => (1 : ℂ)) ∈ atoms d :=
    ⟨fun _ _ => 1, fun _ => by simp⟩
  have A1 : ∀ r, Split m n r (atoms d) ⊆ Merged m n r (atoms d) := by
    rintro r T ⟨x, y, v, hv, hT⟩
    exact ⟨fun a i j => x a i * y a j, v, hv, hT⟩
  have A2 : ∀ r, Merged m n r (atoms d) ⊆ Split m n (r * min m n) (atoms d) := by
    rintro r T ⟨M, v, hv, hT⟩
    rcases le_total m n with h | h
    · rw [min_eq_left h]
      refine ⟨fun c i => if i = (finProdFinEquiv.symm c).2 then 1 else 0,
        fun c j => M (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2 j,
        fun c => v (finProdFinEquiv.symm c).1, fun c => hv _, fun i j k => ?_⟩
      rw [hT, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp
    · rw [min_eq_right h]
      refine ⟨fun c i => M (finProdFinEquiv.symm c).1 i (finProdFinEquiv.symm c).2,
        fun c j => if j = (finProdFinEquiv.symm c).2 then 1 else 0,
        fun c => v (finProdFinEquiv.symm c).1, fun c => hv _, fun i j k => ?_⟩
      rw [hT, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp
  refine ⟨fun r => ⟨A1 r, A2 r, closure_mono (A1 r), closure_mono (A2 r)⟩, ?_, ?_⟩
  · refine ⟨fun _ _ _ => 1,
      ⟨fun _ _ => 1, fun _ _ => 1, fun _ => fun _ => 1, fun _ => ones, fun i j k => by simp⟩, ?_⟩
    have h0 : Merged m n 0 (atoms d) ⊆ {0} := by
      rintro T ⟨M, v, -, hT⟩
      funext i j k
      simp [hT]
    intro hT
    have h1 := closure_mono h0 hT
    rw [closure_singleton, Set.mem_singleton_iff] at h1
    have h2 := congrFun (congrFun (congrFun h1 ⟨0, hm⟩) ⟨0, hn⟩) (fun t => ⟨0, hd t⟩)
    simp at h2
  · refine ⟨fun i j _ => if (i : ℕ) = (j : ℕ) then 1 else 0,
      ⟨fun _ i j => if (i : ℕ) = (j : ℕ) then 1 else 0, fun _ => fun _ => 1, fun _ => ones,
        fun i j k => by simp⟩, ?_⟩
    intro r hr hT
    rw [lt_min_iff] at hr
    obtain ⟨h1, h2⟩ := hr
    let k₀ : (t : Fin s) → Fin (d t) := fun t => ⟨0, hd t⟩
    let Φ : (Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ) → ℂ := fun S =>
      Matrix.det (Matrix.of fun (a b : Fin (r + 1)) => S (Fin.castLE h1 a) (Fin.castLE h2 b) k₀)
    have hΦ : Continuous Φ := Continuous.matrix_det (continuous_matrix fun a b =>
      (continuous_apply k₀).comp ((continuous_apply _).comp (continuous_apply _)))
    have hdet : ∀ (X : Matrix (Fin (r + 1)) (Fin r) ℂ) (Y : Matrix (Fin r) (Fin (r + 1)) ℂ),
        (X * Y).det = 0 := by
      intro X Y
      by_contra h
      have hu : IsUnit (X * Y) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
      have e1 := Matrix.rank_of_isUnit _ hu
      have e2 := (Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_width X)
      rw [e1, Fintype.card_fin] at e2
      omega
    have hsub : Split m n r (atoms d) ⊆ Φ ⁻¹' {0} := by
      rintro S ⟨x, y, v, -, hS⟩
      have hXY : (Matrix.of fun (a b : Fin (r + 1)) => S (Fin.castLE h1 a) (Fin.castLE h2 b) k₀) =
          (Matrix.of fun a c => x c (Fin.castLE h1 a) * v c k₀ : Matrix (Fin (r + 1)) (Fin r) ℂ) *
          (Matrix.of fun c b => y c (Fin.castLE h2 b) : Matrix (Fin r) (Fin (r + 1)) ℂ) := by
        ext a b
        simp only [Matrix.of_apply, Matrix.mul_apply, hS]
        exact Finset.sum_congr rfl fun c _ => by ring
      show Matrix.det
        (Matrix.of fun (a b : Fin (r + 1)) => S (Fin.castLE h1 a) (Fin.castLE h2 b) k₀) = 0
      rw [hXY]
      exact hdet _ _
    have h0 := closure_minimal hsub (isClosed_singleton.preimage hΦ) hT
    have hone : (Matrix.of fun (a b : Fin (r + 1)) =>
        (if ((Fin.castLE h1 a : Fin m) : ℕ) = ((Fin.castLE h2 b : Fin n) : ℕ) then (1 : ℂ) else 0)) =
        1 := by
      ext a b
      simp [Matrix.one_apply]
      exact if_congr Fin.val_inj rfl rfl
    have h3 : Matrix.det (Matrix.of fun (a b : Fin (r + 1)) =>
        (if ((Fin.castLE h1 a : Fin m) : ℕ) = ((Fin.castLE h2 b : Fin n) : ℕ) then (1 : ℂ) else 0)) =
        0 := h0
    rw [hone, Matrix.det_one] at h3
    exact one_ne_zero h3
