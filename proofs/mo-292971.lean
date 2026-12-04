import OMAStatements.S_mo_292971
import Mathlib
namespace OMA.X_mo_292971
open OMA.S_mo_292971 Finset Set

theorem split_sub {m n r : ℕ} {ι : Type*} (P : Set (ι → ℂ)) : Split m n r P ⊆ Merged m n r P := by
  rintro T ⟨x, y, v, hv, hT⟩
  exact ⟨fun a i j => x a i * y a j, v, hv, hT⟩

theorem merged_sub_m {m n r : ℕ} {ι : Type*} (P : Set (ι → ℂ)) :
    Merged m n r P ⊆ Split m n (r * m) P := by
  classical
  rintro T ⟨M, v, hv, hT⟩
  refine ⟨fun b i => if i = (finProdFinEquiv.symm b).2 then 1 else 0,
    fun b j => M (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2 j,
    fun b => v (finProdFinEquiv.symm b).1, fun b => hv _, fun i j k => ?_⟩
  rw [hT, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem merged_sub_n {m n r : ℕ} {ι : Type*} (P : Set (ι → ℂ)) :
    Merged m n r P ⊆ Split m n (r * n) P := by
  classical
  rintro T ⟨M, v, hv, hT⟩
  refine ⟨fun b i => M (finProdFinEquiv.symm b).1 i (finProdFinEquiv.symm b).2,
    fun b j => if j = (finProdFinEquiv.symm b).2 then 1 else 0,
    fun b => v (finProdFinEquiv.symm b).1, fun b => hv _, fun i j k => ?_⟩
  rw [hT, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem merged_sub {m n r : ℕ} {ι : Type*} (P : Set (ι → ℂ)) :
    Merged m n r P ⊆ Split m n (r * min m n) P := by
  rcases min_choice m n with h | h <;> rw [h]
  · exact merged_sub_m P
  · exact merged_sub_n P

theorem one_atom {s : ℕ} (d : Fin s → ℕ) : (fun _ => (1 : ℂ)) ∈ atoms d :=
  ⟨fun _ _ => 1, fun k => by simp⟩

theorem det_zero {N r : ℕ} (h : r < N) (X : Matrix (Fin N) (Fin r) ℂ)
    (Y : Matrix (Fin r) (Fin N) ℂ) : (X * Y).det = 0 := by
  by_contra hne
  have hu : IsUnit (X * Y) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne)
  have h1 := Matrix.rank_of_isUnit _ hu
  have h2 := (Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_width X)
  rw [h1, Fintype.card_fin] at h2
  omega

end OMA.X_mo_292971

open OMA.X_mo_292971 OMA.S_mo_292971 in
theorem OMA.solution : type_of% @OMA.S_mo_292971.main := by
  classical
  intro m n s hm hn d hd
  set k0 : (t : Fin s) → Fin (d t) := fun t => ⟨0, hd t⟩
  refine ⟨fun r => ⟨split_sub _, merged_sub _, closure_mono (split_sub _),
    closure_mono (merged_sub _)⟩, ?_, ?_⟩
  · refine ⟨fun _ _ _ => 1, ⟨fun _ _ => 1, fun _ _ => 1, fun _ => fun _ => 1,
      fun _ => one_atom d, fun i j k => by simp⟩, ?_⟩
    intro hT
    have hcl : IsClosed {T : Fin m → Fin n → _ → ℂ | T ⟨0, hm⟩ ⟨0, hn⟩ k0 = 0} :=
      isClosed_eq ((continuous_apply k0).comp ((continuous_apply _).comp (continuous_apply _)))
        continuous_const
    have hsub : Merged m n 0 (atoms d) ⊆
        {T : Fin m → Fin n → _ → ℂ | T ⟨0, hm⟩ ⟨0, hn⟩ k0 = 0} := by
      rintro T ⟨M, v, hv, hT⟩
      simp [hT]
    have := (closure_minimal hsub hcl) hT
    simp at this
  · refine ⟨fun i j _ => if i.val = j.val then 1 else 0,
      ⟨fun _ i j => if i.val = j.val then 1 else 0, fun _ => fun _ => 1,
        fun _ => one_atom d, fun i j k => by simp⟩, ?_⟩
    intro r hr hT
    let N := r + 1
    have hNm : N ≤ m := by have := min_le_left m n; omega
    have hNn : N ≤ n := by have := min_le_right m n; omega
    let f : (Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ) → ℂ := fun T =>
      (Matrix.of fun p q : Fin N => T (Fin.castLE hNm p) (Fin.castLE hNn q) k0).det
    have hf : Continuous f := by
      refine Continuous.matrix_det (continuous_matrix fun p q => ?_)
      exact (continuous_apply k0).comp ((continuous_apply _).comp (continuous_apply _))
    have hcl : IsClosed {T | f T = 0} := isClosed_eq hf continuous_const
    have hsub : Split m n r (atoms d) ⊆ {T | f T = 0} := by
      rintro T ⟨x, y, v, hv, hT⟩
      have : (Matrix.of fun p q : Fin N => T (Fin.castLE hNm p) (Fin.castLE hNn q) k0) =
          (Matrix.of fun p a => x a (Fin.castLE hNm p) * v a k0) *
            (Matrix.of fun a q => y a (Fin.castLE hNn q)) := by
        ext p q
        rw [Matrix.of_apply, hT, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Matrix.of_apply]; ring
      show f T = 0
      simp only [f]
      rw [this]
      exact det_zero (by omega) _ _
    have h0 := (closure_minimal hsub hcl) hT
    have h1 : (Matrix.of fun p q : Fin N =>
        (if (Fin.castLE hNm p).val = (Fin.castLE hNn q).val then (1 : ℂ) else 0)) = 1 := by
      ext p q
      simp [Matrix.one_apply, Fin.ext_iff]
    simp only [Set.mem_ofPred_eq, f] at h0
    rw [h1, Matrix.det_one] at h0
    exact one_ne_zero h0
