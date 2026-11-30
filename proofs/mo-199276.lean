import OMAStatements.S_mo_199276

open OMA.S_mo_199276

theorem OMA.solution : type_of% @OMA.S_mo_199276.main := by
  classical
  intro R _ n a
  let A := hankel n a
  change IsUnit A ↔ _
  constructor
  · intro h
    have hs := Matrix.mulVec_surjective_iff_isUnit.mpr h
    exact ⟨hs _, hs _⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    change A.mulVec x = _ at hx
    change A.mulVec y = _ at hy
    -- Shift a preimage one column left and use y to supply its missing term.
    have hshift (w : Fin (n + 1) → R) (i : Fin n) :
        (A.mulVec (Fin.snoc (fun j => w j.succ) 0 + w 0 • y)) i.succ =
          (A.mulVec w) i.castSucc := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hy]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change (∑ j, a (i.succ.val + j.val + 1) * (Fin.snoc (fun j : Fin n => w j.succ) (0 : R) : Fin (n + 1) → R) j) +
        w 0 * a i.succ.val = ∑ j, a (i.castSucc.val + j.val + 1) * w j
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_succ, Fin.val_castSucc, Fin.val_zero,
        mul_zero, add_zero]
      rw [add_comm, mul_comm (w 0)]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by congr 2; omega)
    have hb (j : Fin (n + 1)) : ∃ w, A.mulVec w = Pi.single j 1 := by
      induction j using Fin.induction with
      | zero => exact ⟨x, hx⟩
      | succ j ih =>
        obtain ⟨w, hw⟩ := ih
        let v : Fin (n + 1) → R := Fin.snoc (fun i => w i.succ) 0 + w 0 • y
        refine ⟨v - (A.mulVec v 0) • x, ?_⟩
        rw [sub_eq_add_neg, ← neg_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hx]
        ext i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp
        · have hv := hshift w k
          change (A.mulVec v) k.succ = _ at hv
          rw [hw] at hv
          rw [Pi.add_apply, hv]
          by_cases h : k = j
          · subst k
            simp
          · simp [Pi.single_eq_of_ne,
              show k.castSucc ≠ j.castSucc from fun h' => h (Fin.castSucc_injective _ h'),
              show k.succ ≠ j.succ from fun h' => h (Fin.succ_injective _ h')]
    choose col hcol using hb
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun i j => col j i
    apply isUnit_iff_exists_inv.mpr
    refine ⟨B, Matrix.ext_of_mulVec_single (fun j => ?_)⟩
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.mulVec_single_one]
    exact hcol j
