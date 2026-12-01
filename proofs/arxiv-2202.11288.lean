import OMAStatements.S_arxiv_2202_11288
import Mathlib
open OMA.S_arxiv_2202_11288
private def idx {n : ℕ} (i : Fin n) (k : ℕ) (hk : k ≤ 2) : Fin (2*n+1) := ⟨2*i.val+k, by have := i.isLt; omega⟩
private theorem stencil {n : ℕ} (i : Fin n) (f : Fin (2*n+1) → ℝ) :
    (∑ p, restriction n i p * f p) = 1/4 * f (idx i 0 (by decide)) + 1/2 * f (idx i 1 (by decide)) + 1/4 * f (idx i 2 (by decide)) := by
  let x := idx i 0 (by decide)
  let y := idx i 1 (by decide)
  let z := idx i 2 (by decide)
  have xy : x ≠ y := by intro e; have := congrArg Fin.val e; simp [x,y,idx] at this
  have xz : x ≠ z := by intro e; have := congrArg Fin.val e; simp [x,z,idx] at this
  have yz : y ≠ z := by intro e; have := congrArg Fin.val e; simp [y,z,idx] at this
  rw [← Finset.sum_subset (Finset.subset_univ ({x,y,z} : Finset _))]
  · simp [xy,xz,yz,x,y,z,idx,restriction] <;> ring
  · intro p _ hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have hx : p.val ≠ 2*i.val := by intro e; apply hp; left; apply Fin.ext; simpa [x,idx] using e
    have hy : p.val ≠ 2*i.val+1 := by intro e; apply hp; right; left; exact Fin.ext e
    have hz : p.val ≠ 2*i.val+2 := by intro e; apply hp; right; right; exact Fin.ext e
    simp [restriction,hx,hy,hz]

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_11288.main := by
  intro n N a M h i j hi hj
  have outer : galerkin n M i j = ∑ q, restriction n j q * (2 * ((restriction n * M) i q)) := by
    simp only [galerkin, Matrix.mul_apply, prolongation, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intros; ring
  rw [outer,stencil]
  simp only [Matrix.mul_apply,stencil]
  have he (k l : ℕ) (hk : k ≤ 2) (hl : l ≤ 2) : M (idx i k hk) (idx j l hl) = a (((2*j.val+l : ℕ) : ℤ) - ((2*i.val+k : ℕ) : ℤ)) := h _ _ (by change 2*i.val+k < N; omega) (by change 2*j.val+l < N; omega)
  simp only [he,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
  ring_nf
