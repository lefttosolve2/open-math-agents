import OMAStatements.S_mo_284479

open scoped MatrixGroups
open OMA.S_mo_284479

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284479.main) := by
  intro h
  let d : Fin 2 → ℕ := fun _ => 2
  obtain ⟨S, _, hbij⟩ := h 2 d (by decide) (fun _ => by decide) ⟨0, by decide⟩
  let x := chainRepresentative d
  have hx : x ∈ Domain d := by
    refine ⟨0, by simp, ?_, 1, ?_, ?_⟩
    · intro i j hij
      rfl
    · intro i j hij
      have hne : i ≠ j := fun e => hij (congrArg Sigma.fst e)
      simpa using (Matrix.one_apply_ne hne : (1 : BlockMatrix d) i j = 0)
    · simp [x, matrixConjugation]
  obtain ⟨⟨g, s⟩, ⟨hg, hs⟩, hgs⟩ := hbij.surjOn hx
  obtain ⟨a, rfl, ha⟩ := hg
  change matrixConjugation a s = x at hgs
  let v : BlockIndex d → ℂ := fun i => if i.2.val = 0 then -1 else 1
  let D : BlockMatrix d := Matrix.diagonal v
  have hD : D * D = 1 := by
    change Matrix.diagonal v * Matrix.diagonal v = 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : i.2.val = 0 <;> simp only [v, hi, if_true, if_false, neg_mul_neg, one_mul]
  let b : GL (BlockIndex d) ℂ := ⟨D, D, hD, hD⟩
  have hcomm : D * x = x * D := by
    ext i j
    change (Matrix.diagonal v * x) i j = (x * Matrix.diagonal v) i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : j.1.val + 1 = i.1.val ∧ i.2.val = j.2.val
    · have hv : v i = v j := by
        dsimp only [v]
        rw [hij.2]
      rw [hv, mul_comm]
    · simp [x, chainRepresentative, hij]
  have hfix : matrixConjugation b x = x := by
    change (D * x) * D = x
    rw [hcomm, mul_assoc, hD, mul_one]
  have hba : Matrix.ProjGenLinGroup.mk (b * a) ∈ ParabolicPoints d := by
    refine ⟨b * a, rfl, ?_⟩
    intro i j hij
    change (Matrix.diagonal v * a.val) i j = 0
    rw [Matrix.diagonal_mul, ha i j hij, mul_zero]
  have he : (Matrix.ProjGenLinGroup.mk (b * a), s) =
      (Matrix.ProjGenLinGroup.mk a, s) := by
    apply hbij.injOn (show (_, s) ∈ ParabolicPoints d ×ˢ (S : Set _) from ⟨hba, hs⟩)
      (show (_, s) ∈ ParabolicPoints d ×ˢ (S : Set _) from ⟨⟨a, rfl, ha⟩, hs⟩)
    change matrixConjugation (b * a) s = matrixConjugation a s
    calc
      _ = matrixConjugation b (matrixConjugation a s) := by
        simp only [matrixConjugation, mul_inv_rev, Units.val_mul, mul_assoc]
      _ = _ := by rw [hgs, hfix]
  have hb : Matrix.ProjGenLinGroup.mk b = 1 := by
    have hh := congrArg Prod.fst he
    rw [map_mul] at hh
    exact mul_right_cancel (hh.trans (one_mul _).symm)
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp
    (show Matrix.ProjGenLinGroup.mk (1 : GL (BlockIndex d) ℂ) =
      Matrix.ProjGenLinGroup.mk b by rw [map_one, hb])
  rw [one_mul] at hu
  let i : BlockIndex d := ⟨0, 0⟩
  let j : BlockIndex d := ⟨0, 1⟩
  have hi := congrArg (fun c : GL (BlockIndex d) ℂ => c.val i i) hu
  have hj := congrArg (fun c : GL (BlockIndex d) ℂ => c.val j j) hu
  change Matrix.scalar (BlockIndex d) (u : ℂ) i i = D i i at hi
  change Matrix.scalar (BlockIndex d) (u : ℂ) j j = D j j at hj
  simp [D, v, i, j] at hi hj
  have hbad : (1 : ℂ) = -1 := by
    simpa using congrArg (fun z : ℂˣ => (z : ℂ)) (hj.symm.trans hi)
  norm_num at hbad
