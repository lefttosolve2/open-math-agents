import OMAStatements.S_mo_372127

namespace OMA.S_mo_372127

private theorem image_letter (i : Fin 3) :
    wordImage (letter i) = MonoidAlgebra.single (FreeMonoid.of i) 1 :=
  FreeLieAlgebra.lift_of_apply _ i

private theorem letter_coeff (i : Fin 3) (u : List (Fin 3)) :
    (wordImage (letter i)).coeff (FreeMonoid.ofList u) = if [i] = u then 1 else 0 := by
  rw [image_letter]
  change (Finsupp.single [i] (1 : ℚ)) u = _
  exact Finsupp.single_apply

private theorem bracket_coeff (i j : Fin 3) (u : List (Fin 3)) :
    (wordImage ⁅letter i, letter j⁆).coeff (FreeMonoid.ofList u) =
      (if [i, j] = u then 1 else 0) - (if [j, i] = u then 1 else 0) := by
  simp only [LieHom.map_lie, image_letter, LieRing.of_associative_ring_bracket,
    MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  change (Finsupp.single [i, j] (1 : ℚ)) u - (Finsupp.single [j, i] (1 : ℚ)) u = _
  simp only [Finsupp.single_apply]

private theorem bracket_leading (i j : Fin 3) (h : j < i) :
    hasLeadingWord ⁅letter i, letter j⁆ [i, j] 1 := by
  have hne : j ≠ i := ne_of_lt h
  refine ⟨one_ne_zero, ?_, ?_⟩
  · rw [bracket_coeff]
    simp [hne]
  · intro u hu
    by_cases hw : [i, j] = u
    · exact Or.inl hw.symm
    by_cases hv : [j, i] = u
    · subst u
      exact Or.inr (Or.inr ⟨rfl, List.Lex.rel h⟩)
    · rw [bracket_coeff] at hu
      simp [hw, hv] at hu

private theorem bracket_sub_leading (i j k : Fin 3) (h : j < i) :
    hasLeadingWord (⁅letter i, letter j⁆ - letter k) [i, j] 1 := by
  have hne : j ≠ i := ne_of_lt h
  refine ⟨one_ne_zero, ?_, ?_⟩
  · rw [map_sub, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, bracket_coeff, letter_coeff]
    simp [hne]
  · intro u hu
    by_cases hw : [i, j] = u
    · exact Or.inl hw.symm
    by_cases hv : [j, i] = u
    · subst u
      exact Or.inr (Or.inr ⟨rfl, List.Lex.rel h⟩)
    by_cases hk : [k] = u
    · subst u
      exact Or.inr (Or.inl (by change 1 < 2; decide))
    · rw [map_sub, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, bracket_coeff, letter_coeff] at hu
      simp [hw, hv, hk] at hu

private theorem neg_letter_leading (i : Fin 3) : hasLeadingWord (-letter i) [i] (-1) := by
  refine ⟨neg_ne_zero.mpr one_ne_zero, ?_, ?_⟩
  · rw [map_neg, MonoidAlgebra.coeff_neg, Finsupp.neg_apply, letter_coeff, if_pos rfl]
  · intro u hu
    by_cases hw : [i] = u
    · exact Or.inl hw.symm
    · simp [MonoidAlgebra.coeff_neg, letter_coeff, hw] at hu

private noncomputable def emptyWordTest : FreeMonoid (Fin 3) →* ℚ := by
  classical
  exact {
    toFun := fun m => if m = 1 then 1 else 0
    map_one' := if_pos rfl
    map_mul' := fun s t => by
      have h : s * t = 1 ↔ s = 1 ∧ t = 1 := by
        change s.toList ++ t.toList = [] ↔ s.toList = [] ∧ t.toList = []
        exact List.append_eq_nil_iff
      simp only [h]
      split_ifs <;> simp_all }

private noncomputable def constantTerm : A →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ _ emptyWordTest

private theorem constantTerm_apply (p : A) : constantTerm p = p.coeff 1 := by
  classical
  rw [constantTerm, MonoidAlgebra.lift_apply']
  simp only [Finsupp.sum, emptyWordTest, MonoidHom.coe_mk, OneHom.coe_mk, Algebra.algebraMap_self,
    RingHom.id_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

noncomputable local instance : LieRing ℚ := LieRing.ofAssociativeRing

noncomputable local instance : LieAlgebra ℚ ℚ := LieAlgebra.ofAssociativeAlgebra

private theorem empty_coeff (p : L) : (wordImage p).coeff (FreeMonoid.ofList []) = 0 := by
  have h : constantTerm.toLieHom.comp wordImage = 0 := by
    apply FreeLieAlgebra.hom_ext
    intro i
    change constantTerm (wordImage (letter i)) = 0
    rw [constantTerm_apply]
    exact letter_coeff i []
  change (wordImage p).coeff 1 = 0
  rw [← constantTerm_apply]
  exact DFunLike.congr_fun h p

end OMA.S_mo_372127

open OMA.S_mo_372127

theorem OMA.solution : type_of% @OMA.S_mo_372127.main := by
  dsimp only
  let x := letter 2
  let y := letter 1
  let z := letter 0
  let f := ⁅x, y⁆ - x
  let g := ⁅y, z⁆
  let h := ⁅x, z⁆ - y
  let I : LieIdeal ℚ L := LieSubmodule.lieSpan ℚ L ({f, g, h} : Set L)
  have hf : f ∈ I := LieSubmodule.subset_lieSpan (by simp)
  have hg : g ∈ I := LieSubmodule.subset_lieSpan (by simp)
  have hh : h ∈ I := LieSubmodule.subset_lieSpan (by simp)
  have hcomposition : ⁅f, z⁆ - ⁅x, g⁆ - ⁅h, y⁆ + h = -y := by
    simp only [f, g, h, sub_lie, lie_self, sub_zero]
    rw [leibniz_lie x y z, ← lie_skew ⁅x, z⁆ y]
    abel
  have hfz : ⁅f, z⁆ ∈ I := by
    rw [← lie_skew f z]
    exact I.neg_mem (I.lie_mem hf)
  have hxg : ⁅x, g⁆ ∈ I := I.lie_mem hg
  have hhy : ⁅h, y⁆ ∈ I := by
    rw [← lie_skew h y]
    exact I.neg_mem (I.lie_mem hh)
  have hy : -y ∈ I := hcomposition ▸ I.add_mem (I.sub_mem (I.sub_mem hfz hxg) hhy) hh
  have hleading := neg_letter_leading 1
  have hyne : -y ≠ 0 := by
    intro he
    have hc := hleading.2.1
    change (wordImage (-y)).coeff (FreeMonoid.ofList [1]) = -1 at hc
    simp [he] at hc
  refine ⟨bracket_sub_leading 2 1 2 (by decide), bracket_leading 1 0 (by decide),
    bracket_sub_leading 2 0 1 (by decide), hy, hyne, hleading, ?_⟩
  intro G hG
  obtain ⟨p, hp, w, hw, hinfix⟩ := hG.2.2 (-y) hy [1] (-1) hleading
  have hwne : w ≠ [] := by
    rintro rfl
    have hc := hw.2.1
    rw [empty_coeff] at hc
    exact zero_ne_one hc
  have hlen := hinfix.length_le
  have hpos := List.length_pos_of_ne_nil hwne
  exact ⟨p, hp, w, by simpa using Nat.le_antisymm hlen hpos, hw⟩
