import OMAStatements.S_mo_507979
open Matrix

namespace OMA.X_mo_507979

variable {n : ℕ} {S : Type} [CommRing S]

lemma ssz {i j k l : Fin n} (h : j ≠ k) (c d : S) :
    Matrix.single i j c * Matrix.single k l d = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro x _
  split_ifs with h1 h2 <;> simp_all

lemma T_inv {k l : Fin n} (h : k ≠ l) (a : S) :
    (SpecialLinearGroup.transvection h a)⁻¹ = SpecialLinearGroup.transvection h (-a) := by
  apply inv_eq_of_mul_eq_one_left
  apply Subtype.ext
  show Matrix.transvection k l (-a) * Matrix.transvection k l a = 1
  simp only [Matrix.transvection, mul_add, add_mul, mul_one, one_mul,
    ssz h.symm, add_zero]
  ext x y
  simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
  split_ifs <;> ring

lemma comm {i k j : Fin n} (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (a b : S) :
    SpecialLinearGroup.transvection hik a * SpecialLinearGroup.transvection hkj b *
      (SpecialLinearGroup.transvection hik a)⁻¹ * (SpecialLinearGroup.transvection hkj b)⁻¹ =
      SpecialLinearGroup.transvection hij (a * b) := by
  rw [T_inv, T_inv]
  apply Subtype.ext
  show Matrix.transvection i k a * Matrix.transvection k j b * Matrix.transvection i k (-a) *
    Matrix.transvection k j (-b) = Matrix.transvection i j (a * b)
  simp only [Matrix.transvection, mul_add, add_mul, mul_one, one_mul,
    Matrix.single_mul_single_same, ssz (hik.symm),
    ssz (hkj.symm), ssz (hij.symm), add_zero]
  ext x y
  simp only [Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> ring

lemma map_tr {S' : Type} [CommRing S'] (f : S →+* S') (k l : Fin n) (a : S) :
    (Matrix.transvection k l a).map f = Matrix.transvection k l (f a) := by
  ext x y
  simp only [Matrix.map_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  split_ifs <;> simp

lemma zmod2 (z : ZMod 2) (h : z ≠ 0) : z = 1 := by
  revert z; decide

end OMA.X_mo_507979

namespace OMA.X_mo_507979

lemma comm_mem_left {G : Type*} [Group G] {N : Subgroup G} (hN : N.Normal) {x : G} (y : G)
    (hx : x ∈ N) : x * y * x⁻¹ * y⁻¹ ∈ N := by
  have : x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) := by group
  rw [this]
  exact N.mul_mem hx (hN.conj_mem _ (N.inv_mem hx) y)

lemma comm_mem_right {G : Type*} [Group G] {N : Subgroup G} (hN : N.Normal) {x : G} (y : G)
    (hx : x ∈ N) : y * x * y⁻¹ * x⁻¹ ∈ N :=
  N.mul_mem (hN.conj_mem _ hx y) (N.inv_mem hx)

lemma third (n : ℕ) (hn : 3 ≤ n) (i k : Fin n) : ∃ m : Fin n, m ≠ i ∧ m ≠ k := by
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  have h0 := hc ⟨0, by omega⟩
  have h1 := hc ⟨1, by omega⟩
  have h2 := hc ⟨2, by omega⟩
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
  omega

end OMA.X_mo_507979

open OMA.X_mo_507979 in
theorem OMA.solution : type_of% @OMA.S_mo_507979.main := by
  intro R _ n hn i j t
  set e : R × ZMod 2 := (0, 1) with he
  set N := Subgroup.normalClosure ({t} : Set (Matrix.SpecialLinearGroup (Fin n) (R × ZMod 2)))
  have hN : N.Normal := Subgroup.normalClosure_normal
  have htN : t ∈ N := Subgroup.subset_normalClosure rfl
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
  -- step A: transvections from i
  have stepA : ∀ (l : Fin n) (h : i ≠ l), Matrix.SpecialLinearGroup.transvection h e ∈ N := by
    intro l h
    by_cases hl : l = j
    · subst hl; exact htN
    · have hjl : j ≠ l := fun h' => hl h'.symm
      have := comm_mem_left hN (Matrix.SpecialLinearGroup.transvection hjl (1 : R × ZMod 2)) htN
      rw [comm hij hjl h, mul_one] at this
      exact this
  have stepB : ∀ (k l : Fin n) (h : k ≠ l), Matrix.SpecialLinearGroup.transvection h e ∈ N := by
    have caseNe : ∀ (k l : Fin n) (h : k ≠ l), l ≠ i → Matrix.SpecialLinearGroup.transvection h e ∈ N := by
      intro k l h hli
      by_cases hki : k = i
      · subst hki; exact stepA l h
      · have := comm_mem_right hN (Matrix.SpecialLinearGroup.transvection hki (1 : R × ZMod 2))
          (stepA l (fun h' => hli h'.symm))
        rw [comm hki (fun h' => hli h'.symm) h, one_mul] at this
        exact this
    intro k l h
    by_cases hli : l = i
    · obtain ⟨m, hm1, hm2⟩ := third n hn i k
      have hkm : k ≠ m := fun h' => hm2 h'.symm
      have hml : m ≠ l := fun h' => hm1 (h'.trans hli)
      have := comm_mem_left hN (Matrix.SpecialLinearGroup.transvection hml (1 : R × ZMod 2))
        (caseNe k m hkm hm1)
      rw [comm hkm hml h, mul_one] at this
      exact this
    · exact caseNe k l h hli
  apply le_antisymm
  · intro M hM
    rw [MonoidHom.mem_ker] at hM
    have hM1 : (M : Matrix (Fin n) (Fin n) (R × ZMod 2)).map (RingHom.fst R (ZMod 2)) = 1 := by
      have := congrArg Subtype.val hM
      simpa using this
    have hdet : ((M : Matrix (Fin n) (Fin n) (R × ZMod 2)).map (RingHom.snd R (ZMod 2))).det = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, M.2, map_one]
    let P : Matrix (Fin n) (Fin n) (ZMod 2) → Prop := fun B =>
      ∃ g ∈ N, (g : Matrix (Fin n) (Fin n) (R × ZMod 2)).map (RingHom.fst R (ZMod 2)) = 1 ∧
        (g : Matrix (Fin n) (Fin n) (R × ZMod 2)).map (RingHom.snd R (ZMod 2)) = B
    have hP1 : P 1 := ⟨1, N.one_mem, by simp, by simp⟩
    have key : P ((M : Matrix (Fin n) (Fin n) (R × ZMod 2)).map (RingHom.snd R (ZMod 2))) := by
      apply Matrix.diagonal_transvection_induction_of_det_ne_zero P _ (by rw [hdet]; exact one_ne_zero)
      · intro D hD
        rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hD
        have : Matrix.diagonal D = 1 := by
          rw [← Matrix.diagonal_one]
          congr 1
          funext x
          exact zmod2 _ (hD x (Finset.mem_univ x))
        rw [this]; exact hP1
      · intro tt
        obtain ⟨k, l, hkl, c⟩ := tt
        rw [Matrix.TransvectionStruct.toMatrix_mk]
        by_cases hc : c = 0
        · rw [hc, Matrix.transvection_zero]; exact hP1
        · have hc1 := zmod2 c hc
          refine ⟨Matrix.SpecialLinearGroup.transvection hkl e, stepB k l hkl, ?_, ?_⟩
          · show (Matrix.transvection k l e).map (RingHom.fst R (ZMod 2)) = 1
            rw [map_tr]; simp [he]
          · show (Matrix.transvection k l e).map (RingHom.snd R (ZMod 2)) = _
            rw [map_tr, hc1]; simp [he]
      · intro A B _ _ hA hB
        obtain ⟨gA, hgA, hA1, hA2⟩ := hA
        obtain ⟨gB, hgB, hB1, hB2⟩ := hB
        refine ⟨gA * gB, N.mul_mem hgA hgB, ?_, ?_⟩
        · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul, hA1, hB1, one_mul]
        · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul, hA2, hB2]
    obtain ⟨g, hgN, hg1, hg2⟩ := key
    have : g = M := by
      apply Subtype.ext
      ext x y
      · have a1 := congrFun (congrFun hg1 x) y
        have a2 := congrFun (congrFun hM1 x) y
        simp only [Matrix.map_apply, RingHom.coe_fst] at a1 a2
        rw [a1, a2]
      · have := congrFun (congrFun hg2 x) y
        simpa only [Matrix.map_apply, RingHom.coe_snd] using this
    rw [← this]; exact hgN
  · apply Subgroup.normalClosure_le_normal
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, SetLike.mem_coe, MonoidHom.mem_ker]
    apply Subtype.ext
    show (Matrix.transvection i j e).map (RingHom.fst R (ZMod 2)) = 1
    rw [map_tr]; simp [he]
