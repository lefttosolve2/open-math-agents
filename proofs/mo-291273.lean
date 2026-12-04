import OMAStatements.S_mo_291273

open OMA.S_mo_291273 Matrix in
open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_291273.main := by
  classical
  intro ι _ _ P π hp rows pos mass stat K
  have contract (f : ι → ℝ) : energy π (P *ᵥ f) ≤ energy π f := by
    have row (i : ι) : (P *ᵥ f) i ^ 2 ≤ ∑ j, P i j * (f j)^2 := by
      have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (f:=P i)
        (g:=fun j => P i j * (f j)^2) (r:=fun j => P i j * f j)
        (fun j _ => hp i j) (fun j _ => mul_nonneg (hp i j) (sq_nonneg _))
        (fun j _ => by ring_nf; exact le_rfl)
      simpa only [rows,one_mul,Matrix.mulVec,dotProduct] using h
    calc
      energy π (P *ᵥ f) ≤ ∑ i, π i * ∑ j, P i j * (f j)^2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (pos i).le
      _ = ∑ i, ∑ j, (π i * P i j) * (f j)^2 := by simp [Finset.mul_sum,mul_assoc]
      _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.sum_mul,stat,energy]
  have iter (k : ℕ) (f : ι → ℝ) : energy π ((P^k) *ᵥ f) ≤ energy π f := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',← Matrix.mulVec_mulVec]; exact (contract _).trans ih
  have ray (k : ℕ) : 0 ≤ sSup (rayleighValues P π k) ∧ sSup (rayleighValues P π k) ≤ 1 := by
    have hz : 0 ∈ rayleighValues P π k := Or.inl rfl
    have hb : ∀ z ∈ rayleighValues P π k, z ≤ 1 := by
      rintro z (rfl|⟨f,_,h,rfl⟩)
      · norm_num
      · exact (iter k f).trans_eq h
    exact ⟨le_csSup ⟨1,hb⟩ hz,csSup_le ⟨0,hz⟩ hb⟩
  have ratio (k : ℕ) : 0 ≤ gapRatio P π k ∧ gapRatio P π k ≤ 1 / ((k:ℝ)+1) := by
    unfold gapRatio
    exact ⟨div_nonneg (sub_nonneg.mpr (ray _).2) (by positivity),
      div_le_div_of_nonneg_right (by linarith [(ray (k+1)).1]) (by positivity)⟩
  have one (k : ℕ) : gapRatio P π k ≤ 1 := (ratio k).2.trans ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k]))
  have allb : BddAbove (Set.range (gapRatio P π)) := ⟨1,by rintro _ ⟨k,rfl⟩; exact one k⟩
  have lo (k : ℕ) : gapRatio P π k ≤ pseudoGap P π := le_csSup allb ⟨k,rfl⟩
  let U : Set ℝ := {a | a=0 ∨ ∃ k<K, a=gapRatio P π k}
  have u0 : 0 ∈ U := Or.inl rfl
  have ub : BddAbove U := ⟨1,by rintro _ (rfl|⟨k,hk,rfl⟩); norm_num; exact one k⟩
  have nonneg : 0 ≤ truncatedGap P π K := le_csSup ub u0
  constructor
  · apply csSup_le ⟨0,u0⟩
    rintro _ (rfl|⟨k,_,rfl⟩)
    · exact (ratio 0).1.trans (lo 0)
    · exact lo k
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k,rfl⟩
    by_cases small : k < K
    · have h : gapRatio P π k ≤ truncatedGap P π K := le_csSup ub (show _ ∈ U from Or.inr ⟨k,small,rfl⟩)
      linarith [show 0 ≤ 1/((K:ℝ)+1) by positivity]
    · have hk : (K:ℝ)+1 ≤ (k:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right (Nat.le_of_not_gt small) 1
      linarith [(ratio k).2, one_div_le_one_div_of_le (by positivity : (0:ℝ)<K+1) hk]
