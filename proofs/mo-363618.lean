import OMAStatements.S_mo_363618

open OMA.S_mo_363618

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363618.main) := by
  intro h
  let A : Matrix (Fin 5) (Fin 5) ℤ :=
    !![0,1,1,1,-3; -1,0,1,1,-1; -1,-1,0,3,-1; -1,-1,-3,0,5; 3,1,1,-5,0]
  let B : Matrix (Fin 5) (Fin 5) ℤ :=
    !![0,1,1,1,-3; -1,0,1,1,-3; -1,-1,0,3,-3; -1,-1,-3,0,3; 3,3,3,-3,0]
  let F := (Int.castRingHom ℝ).mapMatrix (m := Fin 5)
  have hskew (M : Matrix (Fin 5) (Fin 5) ℤ) (hM : M.transpose = -M) : (F M).transpose = -F M := by
    ext i j
    simp only [F, Matrix.transpose_apply, Matrix.neg_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, ← map_neg]
    exact congrArg _ (congrFun (congrFun hM i) j)
  have ha : (F A).transpose = -F A := hskew A (by decide)
  have hb : (F B).transpose = -F B := hskew B (by decide)
  have hconn : ∀ i j : Fin 5, Relation.ReflTransGen (fun s t => 0 < F A s t) i j := by
    intro i j
    have e (s t : Fin 5) (hst : 0 < A s t := by decide) :
        Relation.ReflTransGen (fun s t => 0 < F A s t) s t :=
      .single (by simpa [F] using hst)
    have h30 := (e 3 4).trans (e 4 0)
    have hi : Relation.ReflTransGen (fun s t => 0 < F A s t) i 0 := by
      fin_cases i
      · exact .refl
      · exact (e 1 3).trans h30
      · exact (e 2 3).trans h30
      · exact h30
      · exact e 4 0
    apply hi.trans
    fin_cases j
    · exact .refl
    · exact e 0 1
    · exact e 0 2
    · exact e 0 3
    · exact (e 0 3).trans (e 3 4)
  have hs (i j : Fin 5) : 0 < F A i j ↔ 0 < F B i j := by
    simp only [F, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Int.cast_pos]
    fin_cases i <;> fin_cases j <;> decide
  have hrank : (F A).rank = (F B).rank := by
    let P := Matrix.transvection (0 : Fin 5) 4 (2 : ℤ)
    let Q := Matrix.transvection (4 : Fin 5) 0 (2 : ℤ)
    have hP : (F P).det ≠ 0 := by
      rw [← RingHom.map_det, Matrix.det_transvection_of_ne _ _ (by decide : (0 : Fin 5) ≠ 4)]; simp
    have hQ : (F Q).det ≠ 0 := by
      rw [← RingHom.map_det, Matrix.det_transvection_of_ne _ _ (by decide : (4 : Fin 5) ≠ 0)]; simp
    have he : F Q * (F A * F P) = F B := by
      rw [← map_mul, ← map_mul]; congr 1; decide +kernel
    rw [← he, Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hQ,
      Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hP]
  have hp : positiveKernel (F A) := ⟨fun _ => 1, fun _ => one_pos, by
    ext i; fin_cases i <;> norm_num [F, A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]⟩
  obtain ⟨x, hx, hz⟩ := (h 5 (by decide) (F A) (F B) ha hb hconn hs hrank).mp hp
  have hsub : ∑ j : Fin 5, ((B 0 j - B 1 j : ℤ) : ℝ) * x j = 0 := by
    simpa [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul, F] using
      congrArg₂ (· - ·) (congrFun hz 0) (congrFun hz 1)
  have hdiff : ∀ j : Fin 5, B 0 j - B 1 j = if j = 0 ∨ j = 1 then 1 else 0 := by decide
  simp [hdiff, Fin.sum_univ_five] at hsub
  linarith [hx 0, hx 1]
