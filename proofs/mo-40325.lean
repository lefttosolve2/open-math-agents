import OMAStatements.S_mo_40325
import Mathlib
open OMA.S_mo_40325 Matrix Set
private lemma closedG : IsClosed G := isClosed_eq continuous_id.matrix_det continuous_const
private lemma closedH : IsClosed H := closedG.inter (isClosed_eq ((continuous_id.matrix_transpose).mul continuous_id) continuous_const)
private lemma closedZ {a b : Set M} (hb : IsClosed b) : IsClosed (Z a b) := by
  change IsClosed (b ∩ {x | ∀ y ∈ a, x * y = y * x})
  apply hb.inter
  simp only [Set.ofPred_forall]
  exact isClosed_biInter fun y _ => isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
private lemma compactH : IsCompact H := by
  apply (isCompact_Icc (a := fun _ _ => (-1:ℝ)) (b := fun (_ : Fin 4) (_ : Fin 4) => (1:ℝ))).of_isClosed_subset closedH
  intro x hx
  have b (i j : Fin 4) : x i j ^ 2 ≤ 1 := by
    have h := congrArg (fun m : M => m j j) hx.2
    change (∑ k, x k j * x k j) = (1 : M) j j at h
    simp [← sq] at h
    rw [← h]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (x k j)) (Finset.mem_univ i)
  constructor <;> intro i j <;> specialize b i j <;> nlinarith
private def rot (i j : Fin 4) : M := fun a b => if a=i ∧ b=j then 1 else if a=j ∧ b=i then -1 else if a=b ∧ a≠i ∧ a≠j then 1 else 0
set_option maxHeartbeats 4000000 in
private lemma rotH (i j : Fin 4) (h : i ≠ j) : rot i j ∈ H := by
  fin_cases i <;> fin_cases j <;> first | contradiction | constructor
  all_goals first | (change Matrix.det _ = 1; rw [Matrix.det_succ_row_zero]; norm_num [Matrix.det_fin_three, Matrix.submatrix_apply, rot, Fin.sum_univ_succ, Fin.succAbove, Fin.predAbove] <;> simp (disch := decide)) | (ext a b; fin_cases a <;> fin_cases b <;> norm_num [rot, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> simp (disch := decide))
private lemma cent (x : M) (hx : x ∈ Z H G) : x ∈ H := by
  have h (i j : Fin 4) (hn : i ≠ j) (a b : Fin 4) : (x * rot i j) a b = (rot i j * x) a b := congrArg (fun m : M => m a b) (hx.2 _ (rotH i j hn))
  have d (i j : Fin 4) (hn : i ≠ j) : x i j = 0 := by
    have aux (k : Fin 4) (hk : j ≠ k) (hi : i ≠ k) : x i j = 0 := by
      have e := h j k hk i k
      have f := h j k hk i j
      have c1 (a : Fin 4) : rot j k a k = if a=j then 1 else 0 := by simp [rot,Ne.symm hk]; grind
      have c2 (a : Fin 4) : rot j k a j = if a=k then -1 else 0 := by simp [rot,hk]; grind
      have rr (a : Fin 4) : rot j k i a = if a=i then 1 else 0 := by simp [rot,hn,hi,eq_comm]
      simp [Matrix.mul_apply,c1,c2,rr,mul_ite,ite_mul] at e f
      linarith
    fin_cases i <;> fin_cases j <;> first | contradiction | exact aux 0 (by decide) (by decide) | exact aux 1 (by decide) (by decide) | exact aux 2 (by decide) (by decide)
  have eqd (i : Fin 4) : x i i = x 0 0 := by
    by_cases hi : i = 0
    · subst i; rfl
    have e := h i 0 hi i 0
    fin_cases i <;> simpa [Matrix.mul_apply, Fin.sum_univ_succ, rot] using e
  have ex : x = Matrix.diagonal (fun _ => x 0 0) := by ext i j; by_cases e : i=j <;> simp_all
  have hd : x.det = 1 := hx.1
  rw [ex, det_diagonal] at hd
  simp at hd
  have q : x 0 0 ^ 2 = 1 :=
    (sq_eq_sq₀ (sq_nonneg _) zero_le_one).mp (by simpa [← pow_mul] using hd)
  refine ⟨hx.1, ?_⟩
  rw [ex, diagonal_transpose, diagonal_mul_diagonal]
  simp [← sq, q]

private noncomputable def t (r : ℝ) : M := diagonal (fun i => if i=0 then r^3 else r⁻¹)
private lemma memt (r : ℝ) (hr : r ≠ 0) : t r ∈ Z L G := by
  constructor
  · simp [G,t,Fin.prod_univ_succ,hr]
  · intro y hy
    have col := hy.2
    have row (j : Fin 4) : y 0 j = if j=0 then 1 else 0 := by
      simpa [Matrix.mul_apply,col,Matrix.one_apply,eq_comm] using
        congrArg (fun m : M => m 0 j) hy.1.2
    ext i j
    by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp_all [t,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_40325.main) := by
  intro h
  have hc := h (compactH.of_isClosed_subset (closedZ closedH) fun _ hx => hx.1) (compactH.of_isClosed_subset (closedZ closedG) cent)
  obtain ⟨b,hb⟩ := (hc.image (show Continuous (fun x : M => x 0 0) by fun_prop)).bddAbove
  let r := |b|+2
  have hr : 1 < r := by dsimp [r]; linarith [abs_nonneg b]
  have hbr : b < r := by dsimp [r]; linarith [le_abs_self b]
  have e := hb (show t r 0 0 ∈ _ from ⟨t r,memt r (by linarith),rfl⟩)
  simp [t] at e
  exact (hbr.trans_le (le_self_pow₀ hr.le (by decide))).not_ge e
