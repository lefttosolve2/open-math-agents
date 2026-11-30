import OMAStatements.S_mo_507979

open Matrix Matrix.SpecialLinearGroup

private theorem f2_nonzero (a : ZMod 2) (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact (ha rfl).elim
  · rfl

private def matrixPair {ι R S : Type} (A : Matrix ι ι R) (B : Matrix ι ι S) :
    Matrix ι ι (R × S) := Matrix.of fun i j => (A i j, B i j)

private theorem matrixPair_ext {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    {A B : Matrix ι ι (R × S)}
    (h₁ : (RingHom.fst R S).mapMatrix A = (RingHom.fst R S).mapMatrix B)
    (h₂ : (RingHom.snd R S).mapMatrix A = (RingHom.snd R S).mapMatrix B) : A = B :=
  Matrix.ext fun i j => Prod.ext (congr_fun (congr_fun h₁ i) j)
    (congr_fun (congr_fun h₂ i) j)

private def embedF2 (ι R : Type) [Fintype ι] [DecidableEq ι] [CommRing R] :
    SpecialLinearGroup ι (ZMod 2) →* SpecialLinearGroup ι (R × ZMod 2) where
  toFun A := ⟨matrixPair (1 : Matrix ι ι R) A.val, by
    apply Prod.ext
    · change (RingHom.fst R (ZMod 2)) (det (matrixPair 1 A.val)) = 1
      rw [(RingHom.fst R (ZMod 2)).map_det]
      exact det_one
    · change (RingHom.snd R (ZMod 2)) (det (matrixPair (1 : Matrix ι ι R) A.val)) = 1
      rw [(RingHom.snd R (ZMod 2)).map_det]
      exact A.prop⟩
  map_one' := by
    apply Subtype.ext
    apply matrixPair_ext
    · change (1 : Matrix ι ι R) = (RingHom.fst R (ZMod 2)).mapMatrix 1
      rw [map_one]
    · change (1 : Matrix ι ι (ZMod 2)) = (RingHom.snd R (ZMod 2)).mapMatrix 1
      rw [map_one]
  map_mul' A B := by
    apply Subtype.ext
    apply matrixPair_ext
    · change (1 : Matrix ι ι R) = (RingHom.fst R (ZMod 2)).mapMatrix
        (matrixPair 1 A.val * matrixPair 1 B.val)
      rw [map_mul]
      exact (mul_one (1 : Matrix ι ι R)).symm
    · change A.val * B.val = (RingHom.snd R (ZMod 2)).mapMatrix
        (matrixPair (1 : Matrix ι ι R) A.val * matrixPair (1 : Matrix ι ι R) B.val)
      rw [map_mul]
      rfl

private theorem transvection_conjugate_f2 {ι : Type} [Fintype ι] [DecidableEq ι]
    {a b i j : ι} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ g : SpecialLinearGroup ι (ZMod 2),
      g * transvection hab 1 * g⁻¹ = transvection hij 1 := by
  let σ₀ := Equiv.swap i a
  have h₀ : σ₀ i = a := Equiv.swap_apply_left _ _
  have h₁ : σ₀ j ≠ a := fun he => hij (σ₀.injective (h₀.trans he.symm))
  let σ : Equiv.Perm ι := σ₀.trans (Equiv.swap (σ₀ j) b)
  have hi : σ i = a := by
    change Equiv.swap (σ₀ j) b (σ₀ i) = a
    rw [h₀, Equiv.swap_apply_of_ne_of_ne h₁.symm hab]
  have hj : σ j = b := Equiv.swap_apply_left _ _
  have hp : (σ.permMatrix (ZMod 2)).det = 1 := by
    rw [det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide
  let g : SpecialLinearGroup ι (ZMod 2) := ⟨σ.permMatrix _, hp⟩
  refine ⟨g, ?_⟩
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Subtype.ext
  change σ.permMatrix _ * (transvection hab (1 : ZMod 2)).val =
    (transvection hij (1 : ZMod 2)).val * σ.permMatrix _
  simp only [transvection_coe, mul_add, add_mul, mul_one, one_mul]
  congr 1
  ext u v
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  have hu : σ u = a ↔ u = i := by rw [← hi, σ.injective.eq_iff]
  have hv : σ.symm v = j ↔ v = b := by rw [← hj, Equiv.symm_apply_eq]
  change (if a = σ u ∧ b = v then (1 : ZMod 2) else 0) =
    (if i = u ∧ j = σ.symm v then 1 else 0)
  have h : (a = σ u ∧ b = v) ↔ (i = u ∧ j = σ.symm v) := by
    simp only [eq_comm (a := a), eq_comm (a := j), hu, hv]
    exact and_congr eq_comm eq_comm
  by_cases hx : a = σ u ∧ b = v
  · rw [if_pos hx, if_pos (h.mp hx)]
  · rw [if_neg hx, if_neg (mt h.mpr hx)]

theorem OMA.solution : type_of% @OMA.S_mo_507979.main := by
  classical
  intro R _ n hn
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have he := congrArg Fin.val h
    simp [i, j] at he
  let e := embedF2 (Fin n) R
  let u : SpecialLinearGroup (Fin n) (ZMod 2) := transvection hij 1
  have ht : e u = transvection hij ((0 : R), (1 : ZMod 2)) := by
    apply Subtype.ext
    refine Matrix.ext fun a b => ?_
    change (((1 : Matrix (Fin n) (Fin n) R) a b), u.val a b) =
      (transvection hij ((0 : R), (1 : ZMod 2))).val a b
    apply Prod.ext <;> simp [u, transvection_coe, Matrix.one_apply, Matrix.single]
    all_goals repeat split <;> simp_all
  let f := SpecialLinearGroup.map (n := Fin n) (RingHom.fst R (ZMod 2))
  let N := Subgroup.normalClosure {e u}
  change f.ker = Subgroup.normalClosure {transvection hij ((0 : R), (1 : ZMod 2))}
  rw [← ht]
  change f.ker = N
  have he (A : SpecialLinearGroup (Fin n) (ZMod 2)) : f (e A) = 1 := rfl
  apply le_antisymm
  · intro A hA
    let B := SpecialLinearGroup.map (RingHom.snd R (ZMod 2)) A
    have hAB : e B = A := by
      apply Subtype.ext
      refine Matrix.ext fun a b => ?_
      apply Prod.ext
      · exact (congrArg (fun S : SpecialLinearGroup (Fin n) R => S.val a b)
          (MonoidHom.mem_ker.mp hA)).symm
      · rfl
    rw [← hAB]
    haveI : Nontrivial (Fin n) := ⟨⟨i, j, hij⟩⟩
    apply diagonal_transvection_induction' (fun B => e B ∈ N) B
    · intro k l hkl c hc
      have hdiag : diag2n hkl c hc = 1 := by
        apply Subtype.ext
        rw [diag2n_coe]
        simp [f2_nonzero c hc]
      simp [hdiag, N]
    · intro k l hkl c
      by_cases hc : c = 0
      · simp [hc, N]
      rw [f2_nonzero c hc]
      obtain ⟨g, hg⟩ := transvection_conjugate_f2 hij hkl
      have hmem : e u ∈ N := Subgroup.subset_normalClosure (by simp)
      have hc' := (inferInstance : N.Normal).conj_mem (e u) hmem (e g)
      rw [← map_inv, ← map_mul, ← map_mul] at hc'
      exact hg ▸ hc'
    · intro B₁ B₂ h₁ h₂
      rw [map_mul]
      exact N.mul_mem h₁ h₂
  · apply Subgroup.normalClosure_le_normal
    intro A hA
    rw [Set.mem_singleton_iff.mp hA]
    exact MonoidHom.mem_ker.mpr (he u)
