import OMAStatements.S_mo_507979
import Mathlib

namespace OMA507979

open Matrix Matrix.SpecialLinearGroup

lemma comm_rel {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι] {i j k : ι}
    (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (a b : S) :
    transvection hik a * transvection hkj b * (transvection hik a)⁻¹ * (transvection hkj b)⁻¹
      = transvection hij (a * b) := by
  rw [transvection_inv, transvection_inv]
  apply Subtype.ext
  simp [transvection_coe, mul_add, add_mul, single_mul_single_of_ne _ _ _ _ hik.symm,
    single_mul_single_of_ne _ _ _ _ hkj.symm, single_mul_single_of_ne _ _ _ _ hij.symm,
    ← single_neg, add_assoc]
  abel

lemma map_transvection {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) (a : S) :
    SpecialLinearGroup.map f (transvection hij a) = transvection hij (f a) := by
  apply Subtype.ext
  ext x y
  simp [SpecialLinearGroup.map_apply_coe, transvection_coe, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

lemma joint_inj {R : Type} [CommRing R] {n : ℕ} (g g' : SpecialLinearGroup (Fin n) (R × ZMod 2))
    (h1 : SpecialLinearGroup.map (RingHom.fst R (ZMod 2)) g
      = SpecialLinearGroup.map (RingHom.fst R (ZMod 2)) g')
    (h2 : SpecialLinearGroup.map (RingHom.snd R (ZMod 2)) g
      = SpecialLinearGroup.map (RingHom.snd R (ZMod 2)) g') : g = g' := by
  apply Subtype.ext
  funext a b
  have e1 := congrArg (fun m : SpecialLinearGroup (Fin n) R => m.1 a b) h1
  have e2 := congrArg (fun m : SpecialLinearGroup (Fin n) (ZMod 2) => m.1 a b) h2
  simp [SpecialLinearGroup.map_apply_coe] at e1 e2
  exact Prod.ext e1 e2

/-- left factor in the normal subgroup -/
lemma mem_left {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Subgroup (SpecialLinearGroup ι S)) [N.Normal] {i j k : ι}
    (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (a b : S)
    (h : transvection hik a ∈ N) : transvection hij (a * b) ∈ N := by
  rw [← comm_rel hik hkj hij a b, mul_assoc, mul_assoc]
  refine N.mul_mem h ?_
  rw [← mul_assoc]
  exact Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem h) _

/-- right factor in the normal subgroup -/
lemma mem_right {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Subgroup (SpecialLinearGroup ι S)) [N.Normal] {i j k : ι}
    (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (a b : S)
    (h : transvection hkj b ∈ N) : transvection hij (a * b) ∈ N := by
  rw [← comm_rel hik hkj hij a b]
  refine N.mul_mem ?_ (N.inv_mem h)
  exact Subgroup.Normal.conj_mem inferInstance _ h _

lemma all_mem {S : Type*} [CommRing S] {n : ℕ} (hn : 3 ≤ n)
    (N : Subgroup (SpecialLinearGroup (Fin n) S)) [N.Normal] (e : S)
    (h01 : ∀ h : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩, transvection h e ∈ N) :
    ∀ (a b : Fin n) (hab : a ≠ b), transvection hab e ∈ N := by
  have i0 : Fin n := ⟨0, by omega⟩
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; simpa using congrArg Fin.val h
  -- step 1
  have s1 : ∀ (b : Fin n) (hb : (⟨0, by omega⟩ : Fin n) ≠ b), transvection hb e ∈ N := by
    intro b hb
    by_cases hb1 : b = ⟨1, by omega⟩
    · subst hb1; exact h01 hb
    · have := mem_left N hne (Ne.symm hb1) hb e 1 (h01 hne)
      simpa using this
  have s2 : ∀ (a b : Fin n) (hab : a ≠ b), a ≠ ⟨0, by omega⟩ → b ≠ ⟨0, by omega⟩ →
      transvection hab e ∈ N := by
    intro a b hab ha hb
    have := mem_right N ha (Ne.symm hb) hab 1 e (s1 b (Ne.symm hb))
    simpa using this
  intro a b hab
  by_cases ha : a = ⟨0, by omega⟩
  · subst ha; exact s1 b hab
  · by_cases hb : b = ⟨0, by omega⟩
    · subst hb
      obtain ⟨k, hk0, hka⟩ : ∃ k : Fin n, k ≠ ⟨0, by omega⟩ ∧ k ≠ a := by
        by_cases ha1 : a = ⟨1, by omega⟩
        · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
          · intro h; simpa using congrArg Fin.val h
          · subst ha1; intro h; simpa using congrArg Fin.val h
        · exact ⟨⟨1, by omega⟩, Ne.symm hne, Ne.symm ha1⟩
      have := mem_left N (Ne.symm hka) hk0 hab e 1 (s2 a k (Ne.symm hka) ha hk0)
      simpa using this
    · exact s2 a b hab ha hb

lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

lemma list_lift {R : Type} [CommRing R] {n : ℕ}
    (N : Subgroup (SpecialLinearGroup (Fin n) (R × ZMod 2)))
    (hN : ∀ (a b : Fin n) (hab : a ≠ b), transvection hab ((0, 1) : R × ZMod 2) ∈ N)
    (L : List (TransvectionStruct (Fin n) (ZMod 2))) :
    ∃ g ∈ N, SpecialLinearGroup.map (RingHom.snd R (ZMod 2)) g
      = (L.map TransvectionStruct.toSpecialLinearGroup).prod := by
  induction L with
  | nil => exact ⟨1, N.one_mem, by simp⟩
  | cons s L ih =>
    obtain ⟨g, hg, hg2⟩ := ih
    refine ⟨transvection s.hij ((0, s.c) : R × ZMod 2) * g, N.mul_mem ?_ hg, ?_⟩
    · rcases zmod2_cases s.c with h | h
      · rw [h]
        have : ((0, 0) : R × ZMod 2) = 0 := rfl
        rw [this, transvection_coeff_zero]
        exact N.one_mem
      · rw [h]; exact hN _ _ _
    · rw [map_mul, hg2, map_transvection, List.map_cons, List.prod_cons,
        TransvectionStruct.toSpecialLinearGroup_def]
      rfl

end OMA507979

theorem OMA.solution : type_of% @OMA.S_mo_507979.main := by
  intro R _ n hn i j t
  have hle : Subgroup.normalClosure {t} ≤
      (Matrix.SpecialLinearGroup.map (n := Fin n) (RingHom.fst R (ZMod 2))).ker := by
    apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker]
    show Matrix.SpecialLinearGroup.map (RingHom.fst R (ZMod 2))
      (Matrix.SpecialLinearGroup.transvection _ ((0, 1) : R × ZMod 2)) = 1
    rw [OMA507979.map_transvection]
    exact Matrix.SpecialLinearGroup.transvection_coeff_zero _
  apply le_antisymm _ hle
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  have hN : ∀ (a b : Fin n) (hab : a ≠ b),
      Matrix.SpecialLinearGroup.transvection hab ((0, 1) : R × ZMod 2)
        ∈ Subgroup.normalClosure {t} := by
    apply OMA507979.all_mem hn
    intro h
    exact Subgroup.subset_normalClosure (Set.mem_singleton t)
  obtain ⟨L, L', D, hD, hM⟩ :=
    Matrix.SpecialLinearGroup.exists_list_transvec_mul_diagonal_mul_list_transvec
      (Matrix.SpecialLinearGroup.map (RingHom.snd R (ZMod 2)) g)
  have hD1 : (⟨Matrix.diagonal D, hD⟩ : Matrix.SpecialLinearGroup (Fin n) (ZMod 2))
      = (1 : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) := by
    apply Subtype.ext
    have : D = fun _ => 1 := by
      funext x
      rcases OMA507979.zmod2_cases (D x) with h | h
      · exact absurd h (Matrix.SpecialLinearGroup.diagonal_neZero D hD x)
      · exact h
    show Matrix.diagonal D = ((1 : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) : Matrix _ _ _)
    rw [Matrix.SpecialLinearGroup.coe_one, this]
    exact Matrix.diagonal_one
  rw [hD1, mul_one] at hM
  obtain ⟨g1, hg1, hg1'⟩ := OMA507979.list_lift _ hN L
  obtain ⟨g2, hg2, hg2'⟩ := OMA507979.list_lift _ hN L'
  have hmem : g1 * g2 ∈ Subgroup.normalClosure {t} := Subgroup.mul_mem _ hg1 hg2
  have : g = g1 * g2 := by
    apply OMA507979.joint_inj
    · rw [hg]
      exact (MonoidHom.mem_ker.mp (hle hmem)).symm
    · rw [hM, map_mul, hg1', hg2']
  rw [this]
  exact hmem
