import OMAStatements.S_arxiv_2611_08796
import Mathlib

-- Credit: @Oceanswave
-- Solve the chain relation for its long entry. Induction on the distance
-- above the diagonal puts every entry in the adjacent-generated subalgebra;
-- free-algebra induction then covers every element of the quotient.
open OMA.S_arxiv_2611_08796
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_08796.main := by
  intro n q s hs hq hp hm
  let A := Algebra.adjoin ℂ {a : Triangular n q s |
    ∃ (i j : Fin n) (h : i < j), i.val + 1 = j.val ∧ a = entry q s i j h}
  let t := s⁻¹*(q-q⁻¹)
  have hn : s ≠ 0 := by
    intro z;apply hq;rw [←hs,z];norm_num
  have tq : q-q⁻¹ ≠ 0 := by
    intro e
    have e' := sub_eq_zero.mp e
    have sq : q*q=1 := by calc
      _ = q*q⁻¹ := congrArg (fun w => q*w) e'
      _ = 1 := mul_inv_cancel₀ hq
    have zero : (q-1)*(q+1)=0 := by linear_combination sq
    rcases mul_eq_zero.mp zero with z|z
    · exact hp (sub_eq_zero.mp z)
    · exact hm (eq_neg_of_add_eq_zero_left z)
  have ht : t≠0 := mul_ne_zero (inv_ne_zero hn) tq
  have contains (d : ℕ) (i k : Fin n) (hik : i < k) (dist : k.val-i.val=d) :
      entry q s i k hik ∈ A := by
    induction d using Nat.strong_induction_on generalizing i k with
    | h d ih =>
      by_cases adj : i.val+1=k.val
      · exact Algebra.subset_adjoin ⟨i,k,hik,adj,rfl⟩
      have lt : i.val < k.val := hik
      let j : Fin n := ⟨i.val+1,by omega⟩
      have ij : i<j := by exact Nat.lt_succ_self _
      have jk : j<k := by change i.val+1<k.val;omega
      have left : entry q s i j ij ∈ A := Algebra.subset_adjoin ⟨i,j,ij,rfl,rfl⟩
      have right : entry q s j k jk ∈ A :=
        ih (k.val-j.val) (by dsimp [j];omega) j k jk rfl
      have rel := RingQuot.mkAlgHom_rel ℂ (Relations.chain (n:=n) (q:=q) (s:=s) i j k ij jk)
      simp only [map_mul,map_add,map_smul] at rel
      change entry q s i j ij * entry q s j k jk =
        q⁻¹ • (entry q s j k jk * entry q s i j ij) + t • entry q s i k hik at rel
      have e : t • entry q s i k hik = entry q s i j ij * entry q s j k jk -
          q⁻¹ • (entry q s j k jk * entry q s i j ij) := by rw [rel,add_sub_cancel_left]
      have mem : t • entry q s i k hik ∈ A := e ▸ A.sub_mem (A.mul_mem left right) (A.smul_mem (A.mul_mem right left) _)
      simpa [smul_smul,ht] using A.smul_mem mem t⁻¹
  change A=⊤
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Relations n q s) x
  apply FreeAlgebra.induction (motive:=fun a => RingQuot.mkAlgHom ℂ (Relations n q s) a ∈ A)
  · intro z;rw [AlgHom.commutes];exact A.algebraMap_mem z
  · rintro ⟨⟨i,j⟩,h⟩;exact contains _ i j h rfl
  · intro a b ha hb;rw [map_mul];exact A.mul_mem ha hb
  · intro a b ha hb;rw [map_add];exact A.add_mem ha hb
