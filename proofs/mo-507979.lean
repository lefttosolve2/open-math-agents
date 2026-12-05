import OMAStatements.S_mo_507979
open Matrix Matrix.SpecialLinearGroup
open OMA.S_mo_507979
namespace OMAAux_S_mo_507979

theorem main_aux :
    ∀ (R : Type) [CommRing R] (n : ℕ) (hn : 3 ≤ n),
      let i : Fin n := ⟨0, by omega⟩
      let j : Fin n := ⟨1, by omega⟩
      let t : SpecialLinearGroup (Fin n) (R × ZMod 2) :=
        transvection (show i ≠ j by intro h; have := congrArg Fin.val h; simp [i, j] at this) (0, 1)
      (SpecialLinearGroup.map (n := Fin n) (RingHom.fst R (ZMod 2))).ker =
        Subgroup.normalClosure {t}  := by
  intro R _ n hn
  intro i j t
  apply le_antisymm
  · intro g hg
    rw [MonoidHom.mem_ker] at hg
    have pdet : ∀ M : Matrix (Fin n) (Fin n) (R × ZMod 2),
        M.det = ((M.map (RingHom.fst R (ZMod 2))).det, (M.map (RingHom.snd R (ZMod 2))).det) := by
      intro M
      refine Prod.ext ?_ ?_
      · exact RingHom.map_det (RingHom.fst R (ZMod 2)) M
      · exact RingHom.map_det (RingHom.snd R (ZMod 2)) M
    let lift : Matrix (Fin n) (Fin n) (ZMod 2) → Matrix (Fin n) (Fin n) (R × ZMod 2) :=
      fun h => Matrix.of fun a b => ((1 : Matrix (Fin n) (Fin n) R) a b, h a b)
    have lf : ∀ h, (lift h).map (RingHom.fst R (ZMod 2)) = 1 := fun h => by ext a b; rfl
    have ls : ∀ h, (lift h).map (RingHom.snd R (ZMod 2)) = h := fun h => by ext a b; rfl
    have ext2 : ∀ M N : Matrix (Fin n) (Fin n) (R × ZMod 2),
        M.map (RingHom.fst R (ZMod 2)) = N.map (RingHom.fst R (ZMod 2)) →
        M.map (RingHom.snd R (ZMod 2)) = N.map (RingHom.snd R (ZMod 2)) → M = N := by
      intro M N h1 h2
      ext a b
      · exact congrFun (congrFun h1 a) b
      · exact congrFun (congrFun h2 a) b
    have lmul : ∀ h k, lift (h * k) = lift h * lift k := by
      intro h k
      apply ext2
      · rw [Matrix.map_mul, lf, lf, lf, Matrix.one_mul]
      · rw [Matrix.map_mul, ls, ls, ls]
    let φ : SpecialLinearGroup (Fin n) (ZMod 2) →* SpecialLinearGroup (Fin n) (R × ZMod 2) :=
      MonoidHom.mk' (fun h => ⟨lift h.1, by
        rw [pdet, lf, ls, Matrix.det_one, h.2]
        rfl⟩) (fun h k => Subtype.ext (lmul h.1 k.1))
    set N := Subgroup.normalClosure ({t} : Set (SpecialLinearGroup (Fin n) (R × ZMod 2))) with hN
    set H := N.comap φ with hH
    have Hn : H.Normal := Subgroup.Normal.comap Subgroup.normalClosure_normal φ
    have hij : i ≠ j := by
      intro h
      have := congrArg Fin.val h
      simp [i, j] at this
    have base : SpecialLinearGroup.transvection hij (1 : ZMod 2) ∈ H := by
      show φ (SpecialLinearGroup.transvection hij 1) ∈ N
      have e : φ (SpecialLinearGroup.transvection hij 1) = t := by
        apply Subtype.ext
        show lift (Matrix.transvection i j 1) = Matrix.transvection i j ((0, 1) : R × ZMod 2)
        apply ext2
        · rw [lf]
          ext a b
          simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply, apply_ite Prod.fst]
        · rw [ls]
          ext a b
          simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply, apply_ite Prod.snd]
      rw [e]
      exact Subgroup.subset_normalClosure rfl
    have all : ∀ (k l : Fin n) (hkl : k ≠ l), SpecialLinearGroup.transvection hkl (1 : ZMod 2) ∈ H := by
      intro k l hkl
      have : ∃ σ : Equiv.Perm (Fin n), σ i = k ∧ σ j = l := by
        let σ1 := Equiv.swap i k
        have h1 : σ1 i = k := Equiv.swap_apply_left _ _
        have h2 : σ1 j ≠ k := fun h => hij (σ1.injective (h1.trans h.symm))
        refine ⟨σ1.trans (Equiv.swap (σ1 j) l), ?_, ?_⟩
        · simp only [Equiv.trans_apply, h1]
          exact Equiv.swap_apply_of_ne_of_ne h2.symm hkl
        · simp only [Equiv.trans_apply]
          exact Equiv.swap_apply_left _ _
      obtain ⟨σ, s1, s2⟩ := this
      let P : Matrix (Fin n) (Fin n) (ZMod 2) := Equiv.Perm.permMatrix (ZMod 2) (σ.symm : Equiv.Perm (Fin n))
      have Pdet : P.det = 1 := by
        have two : ∀ u : ℤˣ, ((u : ℤ) : ZMod 2) = 1 := by
          intro u
          rcases Int.units_eq_one_or u with h | h
          · simp [h]
          · rw [h]
            decide
        simp only [P, Matrix.det_permutation]
        exact two _
      let p : SpecialLinearGroup (Fin n) (ZMod 2) := ⟨P, Pdet⟩
      have conj : p * SpecialLinearGroup.transvection hij 1 = SpecialLinearGroup.transvection hkl 1 * p := by
        apply Subtype.ext
        show P * Matrix.transvection i j 1 = Matrix.transvection k l 1 * P
        ext a b
        have e1 : (P * Matrix.transvection i j (1 : ZMod 2)) a b = Matrix.transvection i j (1 : ZMod 2) (σ.symm a) b := by
          simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]
        have e2 : (Matrix.transvection k l (1 : ZMod 2) * P) a b = Matrix.transvection k l (1 : ZMod 2) a (σ b) := by
          simp [P, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
        rw [e1, e2]
        have c1 : (σ.symm a = b) ↔ (a = σ b) := σ.symm_apply_eq
        have c2 : (i = σ.symm a ∧ j = b) ↔ (k = a ∧ l = σ b) := by
          rw [← s1, ← s2, σ.eq_symm_apply, σ.injective.eq_iff]
        simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, c1, c2]
      have := Hn.conj_mem _ base p
      rwa [conj, mul_inv_cancel_right] at this
    have gen : ∀ h : SpecialLinearGroup (Fin n) (ZMod 2), h ∈ H := by
      intro h
      obtain ⟨L, L', D, e⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec h.1
      have z2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      have lst : ∀ L : List (Matrix.TransvectionStruct (Fin n) (ZMod 2)),
          ∃ g ∈ H, (g : Matrix (Fin n) (Fin n) (ZMod 2)) = (L.map Matrix.TransvectionStruct.toMatrix).prod := by
        intro L
        induction L with
        | nil => exact ⟨1, one_mem _, by simp⟩
        | cons a L ih =>
          obtain ⟨g, hg, eg⟩ := ih
          have one : ∃ g ∈ H, (g : Matrix (Fin n) (Fin n) (ZMod 2)) = a.toMatrix := by
            obtain ⟨k, l, hkl, c⟩ := a
            rcases z2 c with rfl | rfl
            · exact ⟨1, one_mem _, by simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection]⟩
            · exact ⟨_, all k l hkl, rfl⟩
          obtain ⟨f, hf, ef⟩ := one
          refine ⟨f * g, mul_mem hf hg, ?_⟩
          rw [Matrix.SpecialLinearGroup.coe_mul, ef, eg, List.map_cons, List.prod_cons]
      have D1 : Matrix.diagonal D = 1 := by
        have hd : (Matrix.diagonal D).det = 1 := by
          have := congrArg Matrix.det e
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.TransvectionStruct.det_toMatrix_prod,
            Matrix.TransvectionStruct.det_toMatrix_prod, h.2, one_mul, mul_one] at this
          exact this.symm
        rw [Matrix.det_diagonal] at hd
        have : ∀ a, D a = 1 := by
          intro a
          rcases z2 (D a) with h0 | h1
          · rw [Finset.prod_eq_zero (Finset.mem_univ a) h0] at hd
            exact absurd hd zero_ne_one
          · exact h1
        rw [show D = fun _ => 1 from funext this, Matrix.diagonal_one]
      rw [D1, mul_one] at e
      obtain ⟨g, hg, eg⟩ := lst L
      obtain ⟨g', hg', eg'⟩ := lst L'
      have : h = g * g' := by
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul, eg, eg']
        exact e
      rw [this]
      exact mul_mem hg hg'
    have fin : φ (SpecialLinearGroup.map (RingHom.snd R (ZMod 2)) g) = g := by
      apply Subtype.ext
      show lift (g.1.map (RingHom.snd R (ZMod 2))) = g.1
      apply ext2
      · rw [lf]
        exact (congrArg Subtype.val hg).symm
      · rw [ls]
    rw [← fin]
    exact gen _
  · apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker]
    apply Subtype.ext
    show (Matrix.transvection i j ((0, 1) : R × ZMod 2)).map (RingHom.fst R (ZMod 2)) = 1
    ext a b
    simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply, apply_ite Prod.fst]
end OMAAux_S_mo_507979

theorem OMA.solution : type_of% @OMA.S_mo_507979.main := by exact @OMAAux_S_mo_507979.main_aux
