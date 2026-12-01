import OMAStatements.S_mo_435791
open scoped Matrix
open OMA.S_mo_435791
private theorem selectRows {n : ℕ} (A B D : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hd : D.det ≠ 0) (h : ∀ i, D i = A i + c • B i) (s : Finset (Fin n)) : ∃ M : Matrix (Fin n) (Fin n) ℂ, M.det ≠ 0 ∧ ∀ i, if i ∈ s then M i = A i ∨ M i = B i else M i = D i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨D, hd, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨M, hm, hp⟩ := ih
    have hr : M i = D i := by simpa [hi] using hp i
    have eqn : M.det = (M.updateRow i (A i)).det + c * (M.updateRow i (B i)).det := by
      calc
        M.det = (M.updateRow i (M i)).det := by rw [Matrix.updateRow_eq_self]
        _ = _ := by rw [hr, h, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    have choose : ∃ v, (v = A i ∨ v = B i) ∧ (M.updateRow i v).det ≠ 0 := by
      by_cases ha : (M.updateRow i (A i)).det = 0
      · exact ⟨B i, Or.inr rfl, fun hb => hm (by simpa [ha, hb] using eqn)⟩
      · exact ⟨A i, Or.inl rfl, ha⟩
    obtain ⟨v, hv, hn⟩ := choose
    refine ⟨M.updateRow i v, hn, fun j => ?_⟩
    by_cases hj : j = i
    · subst j; simpa using hv
    · simpa [hj, Matrix.updateRow_ne hj] using hp j

theorem OMA.solution : type_of% @OMA.S_mo_435791.main := by
  classical
  constructor
  · intro n z hz
    let w := entryConj n z
    let A := 1 + w
    let B := Complex.I • (1 - w)
    have hw : w * z = 1 := mul_eq_one_comm.mp hz
    obtain ⟨M, hm, hp⟩ := selectRows A B ((2 : ℂ) • 1) (-Complex.I) (by simp) (by
      intro i; funext j
      simp [A,B,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply, ← mul_assoc, Complex.I_mul_I]
      <;> ring) Finset.univ
    simp only [Finset.mem_univ, if_true] at hp
    let s := Finset.univ.filter (fun i => M i = A i)
    have he : rowCandidate z s = M := by
      ext i j
      by_cases hi : M i = A i
      · simp [rowCandidate,s,hi,A,w]
      · have hb := (hp i).resolve_left hi
        simp [rowCandidate,s,hi]; exact (congrFun hb j).symm
    refine ⟨s, he ▸ hm, ?_⟩
    have hww : entryConj n w = z := by ext i j; simp [w,entryConj,RingHom.mapMatrix_apply]
    have ha : entryConj n A = A * z := by simp [A, add_mul, hw, hww, add_comm]
    have hb : entryConj n B = B * z := by
      rw [Matrix.smul_mul, sub_mul, one_mul, hw]
      ext i j
      have e := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) (show entryConj n (1 - w) = 1 - z by simp [hww])
      change (starRingEnd ℂ) (Complex.I * (1-w) i j) = Complex.I * (z-1) i j
      change (starRingEnd ℂ) ((1-w) i j) = (1-z) i j at e
      rw [map_mul, Complex.conj_I,e]; simp [Matrix.sub_apply]; ring
    ext i j
    by_cases hi : i ∈ s
    · simpa [entryConj, RingHom.mapMatrix_apply, rowCandidate, Matrix.mul_apply,hi,A,w] using congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) ha
    · simpa [entryConj, RingHom.mapMatrix_apply, rowCandidate, Matrix.mul_apply,hi,B,w,Matrix.smul_apply,smul_eq_mul] using congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) hb
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [rowCandidate,entryConj,RingHom.mapMatrix_apply,Matrix.one_apply]
