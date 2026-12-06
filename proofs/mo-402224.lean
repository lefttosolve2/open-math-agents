import OMAStatements.S_mo_402224

/-! In simple-root coordinates the six roots of A₂ are ±(1,0), ±(0,1), and ±(1,1).
A Weyl reflection and the identity have the same corrected diagram action. The proposed
isomorphisms would therefore give the reflection's centralizer the order of the whole
Weyl group. The other simple reflection witnesses that this centralizer is proper. -/

open OMA.S_mo_402224

namespace A2Counterexample

private abbrev Plane := Fin 2 → ℚ

private def root : Fin 6 ↪ Plane where
  toFun := ![![1, 0], ![0, 1], ![1, 1], ![-1, 0], ![0, -1], ![-1, -1]]
  inj' := by decide

private def reflectIndex : Fin 6 → Fin 6 → Fin 6 :=
  let a := ![3, 2, 1, 0, 5, 4]
  let b := ![2, 4, 0, 5, 1, 3]
  let c := ![4, 3, 5, 1, 0, 2]
  ![a, b, c, a, b, c]

private def reflection (i : Fin 6) : Equiv.Perm (Fin 6) where
  toFun := reflectIndex i
  invFun := reflectIndex i
  left_inv := (by decide : ∀ i j, reflectIndex i (reflectIndex i j) = j) i
  right_inv := (by decide : ∀ i j, reflectIndex i (reflectIndex i j) = j) i

private def gram : Matrix (Fin 2) (Fin 2) ℚ := !![2, -1; -1, 2]

private noncomputable instance : gram.toBilin'.IsPerfPair := by
  have h : gram.toBilin'.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
      (by norm_num [gram, Matrix.det_fin_two])
  exact LinearMap.IsPerfPair.of_injective
    (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp h.1))
    (LinearMap.ker_eq_bot.mp (LinearMap.separatingRight_iff_flip_ker_eq_bot.mp h.2))

private def pairing (x y : Plane) : ℚ :=
  x 0 * 2 * y 0 - x 0 * y 1 - x 1 * y 0 + x 1 * 2 * y 1

private lemma gram_apply (x y : Plane) : gram.toBilin' x y = pairing x y := by
  simp [Matrix.toBilin'_apply, Fin.sum_univ_two, gram, pairing]
  ring

private noncomputable def system : RootPairing (Fin 6) ℚ Plane Plane where
  toLinearMap := gram.toBilin'
  root := root
  coroot := root
  root_coroot_two := by simp only [gram_apply]; decide +kernel
  reflectionPerm := reflection
  reflectionPerm_root := by simp only [gram_apply]; decide +kernel
  reflectionPerm_coroot := by simp only [gram_apply]; decide +kernel

private lemma span_roots : Submodule.span ℚ (Set.range root) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℚ (Fin 2)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨0, by ext j; fin_cases j <;> simp [root, Pi.basisFun_apply]⟩
  · exact ⟨1, by ext j; fin_cases j <;> simp [root, Pi.basisFun_apply]⟩

private instance : system.IsRootSystem := ⟨span_roots, span_roots⟩

private instance : system.IsCrystallographic := by
  constructor
  change ∀ i j, ∃ z : ℤ, algebraMap ℤ ℚ z = gram.toBilin' (root i) (root j)
  simp only [gram_apply]
  intro i j
  use (pairing (root i) (root j)).num
  revert i j
  decide +kernel

private instance : system.IsReduced := by
  constructor
  intro i j h
  rw [← system.coxeterWeight_eq_four_iff_not_linearIndependent] at h
  change gram.toBilin' (root i) (root j) * gram.toBilin' (root j) (root i) = 4 at h
  change root i = root j ∨ root i = -root j
  simp only [gram_apply] at h
  revert i j
  decide +kernel

end A2Counterexample

open A2Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402224.main) := by
  classical
  intro claim
  obtain ⟨b⟩ := system.nonempty_base
  let s := RootPairing.weylGroup.ofIdx system 0
  let t := RootPairing.weylGroup.ofIdx system 1
  have hs : s.val ^ 2 = 1 := by
    rw [sq, mul_eq_one_iff_inv_eq]
    exact RootPairing.Equiv.reflection_inv system 0
  have sameDiagram (τ : system.Aut) (w : system.weylGroup)
      (hτ : τ ^ 2 = 1) (hw : w.val * τ = 1) :
      Nonempty (fixedWeylGroup system τ ≃* (foldedMatrix system b (1 : system.Aut).indexEquiv).Group) := by
    have hbase : b.support.map (w.val * τ).indexEquiv.toEmbedding = b.support := by
      rw [hw]
      exact Finset.map_refl
    rw [← hw]
    exact claim _ _ _ system b τ hτ w hbase
  obtain ⟨e⟩ := sameDiagram s.val s hs (by simpa only [sq] using hs)
  obtain ⟨f⟩ := sameDiagram 1 1 (by simp) (by simp)
  let W := system.weylGroupToPerm.range
  have hW : fixedWeylGroup system 1 = W := by
    apply le_antisymm inf_le_left
    refine le_inf le_rfl ?_
    intro x _
    change x ∈ Subgroup.centralizer {(1 : Equiv.Perm (Fin 6))}
    simp [Subgroup.mem_centralizer_iff]
  have iso := e.trans f.symm
  rw [hW] at iso
  have hfixed : fixedWeylGroup system s.val = W :=
    Subgroup.eq_of_le_of_card_ge inf_le_left (Nat.card_congr iso.toEquiv).ge
  have hmem : system.weylGroupToPerm t ∈ fixedWeylGroup system s.val :=
    hfixed ▸ (show system.weylGroupToPerm t ∈ W from ⟨t, rfl⟩)
  have comm := (Subgroup.mem_centralizer_iff.mp hmem.2) s.val.indexEquiv (Set.mem_singleton _)
  have heq := congrArg (fun p : Equiv.Perm (Fin 6) ↦ p 0) comm
  change reflectIndex 0 (reflectIndex 1 0) = reflectIndex 1 (reflectIndex 0 0) at heq
  exact (by decide : reflectIndex 0 (reflectIndex 1 0) ≠ reflectIndex 1 (reflectIndex 0 0)) heq
