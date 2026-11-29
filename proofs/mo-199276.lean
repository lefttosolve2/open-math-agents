import OMAStatements.S_mo_199276

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Matrix Finset

namespace OMA.S_mo_199276.Proof

private lemma hankel_isUnit_iff (R : Type) [CommRing R] (n : ℕ) (a : ℕ → R) :
    IsUnit (hankel n a) ↔
      (∃ x, (hankel n a).mulVec x = Pi.single 0 1) ∧
      (∃ y, (hankel n a).mulVec y = fun i => a i.val) := by
  set H : Matrix (Fin (n + 1)) (Fin (n + 1)) R := hankel n a
  constructor
  · rintro ⟨U, hU⟩
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := ↑U⁻¹
    have hHB : H * B = 1 := by
      rw [← hU]; exact U.mul_inv
    refine ⟨⟨B.mulVec (Pi.single 0 1), ?_⟩,
            ⟨B.mulVec (fun i : Fin (n + 1) => a i.val), ?_⟩⟩
    · rw [Matrix.mulVec_mulVec, hHB, Matrix.one_mulVec]
    · rw [Matrix.mulVec_mulVec, hHB, Matrix.one_mulVec]
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    let v : Fin (n + 1) → R := fun i => a i.val
    let shiftUp : (Fin (n + 1) → R) → (Fin (n + 1) → R) :=
      fun u j => if h : j.val + 1 < n + 1 then u ⟨j.val + 1, h⟩ else 0
    let step : (Fin (n + 1) → R) → (Fin (n + 1) → R) :=
      fun u => shiftUp u + u 0 • y - (v ⬝ᵥ u) • x
    have hshift : ∀ (u : Fin (n + 1) → R) (i : Fin (n + 1)),
        H.mulVec (shiftUp u) i = ∑ j : Fin n, a (i.val + j.val + 1) * u j.succ := by
      intro u i
      simp only [Matrix.mulVec, dotProduct, H, hankel]
      rw [Fin.sum_univ_castSucc]
      have hlast : shiftUp u (Fin.last n) = 0 := by
        simp [shiftUp]
      rw [hlast, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [shiftUp, Fin.val_castSucc, dif_pos (Nat.add_lt_add_right j.isLt 1)]
      rfl
    have hstep0 : ∀ u : Fin (n + 1) → R, H.mulVec (step u) 0 = 0 := by
      intro u
      simp only [step, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hy,
        Pi.single_eq_same, mul_one, hshift]
      have hvu : v ⬝ᵥ u = a 0 * u 0 + ∑ j : Fin n, a (j.val + 1) * u j.succ := by
        simp only [dotProduct, v]
        rw [Fin.sum_univ_succ]
        simp [Fin.val_succ]
      rw [hvu]
      simp only [Fin.val_zero, zero_add]
      ring
    have hstepSucc : ∀ (u : Fin (n + 1) → R) (i : Fin n),
        H.mulVec (step u) i.succ = H.mulVec u i.castSucc := by
      intro u i
      simp only [step, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hy, hshift]
      have hne : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
      rw [Pi.single_eq_of_ne hne, mul_zero, sub_zero]
      have hmul : H.mulVec u i.castSucc =
          a (i.val + 1) * u 0 + ∑ j : Fin n, a (i.val + 1 + j.val + 1) * u j.succ := by
        simp only [Matrix.mulVec, dotProduct, H, hankel]
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_castSucc, Fin.val_zero, add_zero, Fin.val_succ]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring_nf
      rw [hmul, Fin.val_succ]
      ring
    have hiter : ∀ (m : ℕ) (hm : m < n + 1),
        H.mulVec (step^[m] x) = Pi.single ⟨m, hm⟩ 1 := by
      intro m
      induction m with
      | zero =>
        intro hm
        simpa using hx
      | succ m ih =>
        intro hm
        have hm' : m < n + 1 := Nat.lt_of_succ_lt hm
        rw [Function.iterate_succ_apply']
        ext i
        refine Fin.cases ?_ ?_ i
        · rw [hstep0]
          have hne : (0 : Fin (n + 1)) ≠ ⟨m + 1, hm⟩ := by
            intro h
            have := congrArg Fin.val h
            simp at this
          rw [Pi.single_eq_of_ne hne]
        · intro i'
          rw [hstepSucc, ih hm']
          have hiff : (i'.castSucc = ⟨m, hm'⟩) ↔ (i'.succ = ⟨m + 1, hm⟩) := by
            simp [Fin.ext_iff]
          simp only [Pi.single_apply, hiff]
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
      Matrix.of fun i k => (step^[k.val] x) i
    have hHB : H * B = 1 := by
      ext i k
      have hcol : (H * B) i k = H.mulVec (step^[k.val] x) i := rfl
      rw [hcol, hiter k.val k.isLt, Pi.single_apply, Matrix.one_apply]
    have hdet : H.det * B.det = 1 := by
      rw [← Matrix.det_mul, hHB, Matrix.det_one]
    exact (Matrix.isUnit_iff_isUnit_det H).mpr
      ⟨⟨H.det, B.det, hdet, by rw [mul_comm, hdet]⟩, rfl⟩

end OMA.S_mo_199276.Proof

theorem OMA.solution : type_of% @OMA.S_mo_199276.main :=
  OMA.S_mo_199276.Proof.hankel_isUnit_iff
