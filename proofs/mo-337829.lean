import OMAStatements.S_mo_337829

open OMA.S_mo_337829 Module

namespace OMA_mo_337829_Proof

private abbrev L (R : Type) [CommRing R] := FreeLieAlgebra R (Fin 3)

private noncomputable def w1 (R : Type) [CommRing R] : L R := word R [0, 0, 1] 2
private noncomputable def w2 (R : Type) [CommRing R] : L R := word R [1, 0, 0] 2
private noncomputable def w3 (R : Type) [CommRing R] : L R := word R [2, 0, 0] 1

private noncomputable def uZ : L ℤ :=
  ⁅⁅FreeLieAlgebra.of ℤ (0 : Fin 3), FreeLieAlgebra.of ℤ (1 : Fin 3)⁆,
   ⁅FreeLieAlgebra.of ℤ (0 : Fin 3), FreeLieAlgebra.of ℤ (2 : Fin 3)⁆⁆

private lemma lie_identity_Z : w1 ℤ - w2 ℤ + w3 ℤ = (2 : ℤ) • uZ := by
  set x : L ℤ := FreeLieAlgebra.of ℤ (0 : Fin 3)
  set y : L ℤ := FreeLieAlgebra.of ℤ (1 : Fin 3)
  set z : L ℤ := FreeLieAlgebra.of ℤ (2 : Fin 3)
  have h1 : w1 ℤ = ⁅x, ⁅y, ⁅x, z⁆⁆⁆ - ⁅x, ⁅z, ⁅x, y⁆⁆⁆ := by
    change ⁅x, ⁅x, ⁅y, z⁆⁆⁆ = _
    have hxyz : ⁅x, ⁅y, z⁆⁆ = ⁅y, ⁅x, z⁆⁆ - ⁅z, ⁅x, y⁆⁆ := by
      have h := lie_lie x y z
      have h2 : ⁅⁅x, y⁆, z⁆ = -⁅z, ⁅x, y⁆⁆ := by rw [← lie_skew]
      rw [h2] at h
      have h' := eq_add_of_sub_eq h.symm
      rw [h']
      abel
    rw [hxyz, lie_sub]
  have h2 : w2 ℤ = -uZ + ⁅x, ⁅y, ⁅x, z⁆⁆⁆ := by
    change ⁅y, ⁅x, ⁅x, z⁆⁆⁆ = -⁅⁅x, y⁆, ⁅x, z⁆⁆ + ⁅x, ⁅y, ⁅x, z⁆⁆⁆
    have h := lie_lie y x ⁅x, z⁆
    have hyx : ⁅y, x⁆ = -⁅x, y⁆ := by rw [← lie_skew]
    rw [hyx, neg_lie] at h
    exact eq_add_of_sub_eq h.symm
  have h3 : w3 ℤ = uZ + ⁅x, ⁅z, ⁅x, y⁆⁆⁆ := by
    change ⁅z, ⁅x, ⁅x, y⁆⁆⁆ = ⁅⁅x, y⁆, ⁅x, z⁆⁆ + ⁅x, ⁅z, ⁅x, y⁆⁆⁆
    have h := lie_lie z x ⁅x, y⁆
    have hzx : ⁅z, x⁆ = -⁅x, z⁆ := by rw [← lie_skew]
    rw [hzx, neg_lie, lie_skew ⁅x, y⁆ ⁅x, z⁆] at h
    exact eq_add_of_sub_eq h.symm
  rw [h1, h2, h3, two_zsmul]
  abel

private lemma rationalize_word (l : List (Fin 3)) (j : Fin 3) :
    rationalize 3 (word ℤ l j) = word ℚ l j := by
  induction l with
  | nil =>
    change FreeLieAlgebra.lift ℤ (FreeLieAlgebra.of ℚ) (FreeLieAlgebra.of ℤ j) = FreeLieAlgebra.of ℚ j
    simp
  | cons a rest ih =>
    change rationalize 3 ⁅FreeLieAlgebra.of ℤ a, word ℤ rest j⁆ =
      ⁅FreeLieAlgebra.of ℚ a, word ℚ rest j⁆
    rw [LieHom.map_lie, ih]
    congr 1
    change FreeLieAlgebra.lift ℤ (FreeLieAlgebra.of ℚ) (FreeLieAlgebra.of ℤ a) = FreeLieAlgebra.of ℚ a
    simp

private lemma span_words_eq_top : Submodule.span ℚ (words ℚ 3) = ⊤ := by
  set S : Submodule ℚ (L ℚ) := Submodule.span ℚ (words ℚ 3)
  have hof : ∀ (j : Fin 3) (x : L ℚ), x ∈ S → ⁅FreeLieAlgebra.of ℚ j, x⁆ ∈ S := by
    intro j x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨⟨l, k⟩, rfl⟩
      exact Submodule.subset_span ⟨(j :: l, k), rfl⟩
    | zero => rw [lie_zero]; exact S.zero_mem
    | add y z _ _ ihy ihz => rw [lie_add]; exact S.add_mem ihy ihz
    | smul c y _ ihy => rw [lie_smul]; exact S.smul_mem c ihy
  have hword : ∀ (l : List (Fin 3)) (k : Fin 3) (x : L ℚ), x ∈ S → ⁅word ℚ l k, x⁆ ∈ S := by
    intro l
    induction l with
    | nil => intro k x hx; exact hof k x hx
    | cons a rest ih =>
      intro k x hx
      change ⁅⁅FreeLieAlgebra.of ℚ a, word ℚ rest k⁆, x⁆ ∈ S
      rw [lie_lie]
      exact S.sub_mem (hof a _ (ih k x hx)) (ih k _ (hof a x hx))
  have hlie : ∀ {x y : L ℚ}, x ∈ S → y ∈ S → ⁅x, y⁆ ∈ S := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨⟨l, k⟩, rfl⟩
      exact hword l k y hy
    | zero => rw [zero_lie]; exact S.zero_mem
    | add a b _ _ iha ihb => rw [add_lie]; exact S.add_mem iha ihb
    | smul c a _ iha => rw [smul_lie]; exact S.smul_mem c iha
  let LS : LieSubalgebra ℚ (L ℚ) := { S with lie_mem' := hlie }
  have hmem_of : ∀ j : Fin 3, FreeLieAlgebra.of ℚ j ∈ LS := fun j =>
    Submodule.subset_span ⟨([], j), rfl⟩
  let f : L ℚ →ₗ⁅ℚ⁆ LS := FreeLieAlgebra.lift ℚ (fun j => ⟨FreeLieAlgebra.of ℚ j, hmem_of j⟩)
  have hcomp : LS.incl.comp f = LieHom.id := by
    apply FreeLieAlgebra.hom_ext
    intro j
    simp [f, LS]
  rw [eq_top_iff]
  intro x _
  have hx : (LS.incl.comp f) x = x := by rw [hcomp]; rfl
  rw [← hx]
  exact (f x).2

private abbrev A := MonoidAlgebra ℚ (FreeMonoid (Fin 3))

noncomputable local instance : LieRing A := LieRing.ofAssociativeRing
noncomputable local instance : LieAlgebra ℚ A := LieAlgebra.ofAssociativeAlgebra

private noncomputable def toA : L ℚ →ₗ⁅ℚ⁆ A :=
  FreeLieAlgebra.lift ℚ (fun j : Fin 3 => MonoidAlgebra.single (FreeMonoid.of j) (1 : ℚ))

private lemma toA_of (j : Fin 3) :
    toA (FreeLieAlgebra.of ℚ j) = MonoidAlgebra.single (FreeMonoid.of j) (1 : ℚ) := by
  simp [toA]

private lemma toA_lie (a b : L ℚ) : toA ⁅a, b⁆ = toA a * toA b - toA b * toA a :=
  LieHom.map_lie toA a b

private def m1 : FreeMonoid (Fin 3) :=
  FreeMonoid.of 0 * FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2
private def m2 : FreeMonoid (Fin 3) :=
  FreeMonoid.of 1 * FreeMonoid.of 0 * FreeMonoid.of 2 * FreeMonoid.of 0
private def m3 : FreeMonoid (Fin 3) :=
  FreeMonoid.of 2 * FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 0

private noncomputable def coeff (x : A) (m : FreeMonoid (Fin 3)) : ℚ :=
  x.coeff m

private lemma coeff_sub (x y : A) (m : FreeMonoid (Fin 3)) :
    coeff (x - y) m = coeff x m - coeff y m := by
  simp [coeff]

private lemma coeff_add (x y : A) (m : FreeMonoid (Fin 3)) :
    coeff (x + y) m = coeff x m + coeff y m := by
  simp [coeff]

private lemma coeff_smul (c : ℚ) (x : A) (m : FreeMonoid (Fin 3)) :
    coeff (c • x) m = c * coeff x m := by
  simp [coeff]

private lemma coeff_zero (m : FreeMonoid (Fin 3)) :
    coeff 0 m = 0 := by
  simp [coeff]

private lemma coeff_single (m m' : FreeMonoid (Fin 3)) (c : ℚ) :
    coeff (MonoidAlgebra.single m c) m' = if FreeMonoid.toList m = FreeMonoid.toList m' then c else 0 := by
  classical
  have h : m = m' ↔ FreeMonoid.toList m = FreeMonoid.toList m' :=
    ⟨fun h => congr_arg FreeMonoid.toList h, fun h => FreeMonoid.toList.injective h⟩
  simp only [coeff, h, MonoidAlgebra.single, Finsupp.single_apply]

private lemma toA_w1_eval :
    coeff (toA (w1 ℚ)) m1 = 1 ∧ coeff (toA (w1 ℚ)) m2 = 0 ∧ coeff (toA (w1 ℚ)) m3 = 0 := by
  simp only [w1, word, toA_lie, toA_of, mul_sub, sub_mul, MonoidAlgebra.single_mul_single,
    mul_one, coeff_sub, coeff_single, m1, m2, m3, FreeMonoid.toList_mul, FreeMonoid.toList_of,
    List.cons_append, List.nil_append]
  refine ⟨by simp, by simp, by simp⟩

private lemma toA_w2_eval :
    coeff (toA (w2 ℚ)) m1 = 0 ∧ coeff (toA (w2 ℚ)) m2 = -2 ∧ coeff (toA (w2 ℚ)) m3 = 0 := by
  simp only [w2, word, toA_lie, toA_of, mul_sub, sub_mul, MonoidAlgebra.single_mul_single,
    mul_one, coeff_sub, coeff_single, m1, m2, m3, FreeMonoid.toList_mul, FreeMonoid.toList_of,
    List.cons_append, List.nil_append]
  refine ⟨by simp, by simp; norm_num, by simp⟩

private lemma toA_w3_eval :
    coeff (toA (w3 ℚ)) m1 = -1 ∧ coeff (toA (w3 ℚ)) m2 = 0 ∧ coeff (toA (w3 ℚ)) m3 = -2 := by
  simp only [w3, word, toA_lie, toA_of, mul_sub, sub_mul, MonoidAlgebra.single_mul_single,
    mul_one, coeff_sub, coeff_single, m1, m2, m3, FreeMonoid.toList_mul, FreeMonoid.toList_of,
    List.cons_append, List.nil_append]
  refine ⟨by simp, by simp, by simp; norm_num⟩

private lemma w_linIndep :
    LinearIndependent ℚ ![w1 ℚ, w2 ℚ, w3 ℚ] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : toA (∑ i : Fin 3, g i • ![w1 ℚ, w2 ℚ, w3 ℚ] i) = 0 := by
    rw [hg, map_zero]
  rw [map_sum] at h0
  simp only [Fin.sum_univ_three, map_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0
  have hm1 := congr_arg (fun x : A => coeff x m1) h0
  have hm2 := congr_arg (fun x : A => coeff x m2) h0
  have hm3 := congr_arg (fun x : A => coeff x m3) h0
  simp only [coeff_add, coeff_smul, coeff_zero,
    toA_w1_eval.1, toA_w1_eval.2.1, toA_w1_eval.2.2,
    toA_w2_eval.1, toA_w2_eval.2.1, toA_w2_eval.2.2,
    toA_w3_eval.1, toA_w3_eval.2.1, toA_w3_eval.2.2] at hm1 hm2 hm3
  intro i
  fin_cases i
  · change g 0 = 0; linarith
  · change g 1 = 0; linarith
  · change g 2 = 0; linarith

end OMA_mo_337829_Proof

open OMA_mo_337829_Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337829.main) := by
  intro hmain
  let s : Set (FreeLieAlgebra ℚ (Fin 3)) := {w1 ℚ, w2 ℚ, w3 ℚ}
  have hs_sub : s ⊆ words ℚ 3 := by
    intro v hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨([0, 0, 1], 2), rfl⟩
    · exact ⟨([1, 0, 0], 2), rfl⟩
    · exact ⟨([2, 0, 0], 1), rfl⟩
  have h12 : w1 ℚ ≠ w2 ℚ := by
    intro h; have := congr_arg (fun x => coeff (toA x) m1) h; rw [toA_w1_eval.1, toA_w2_eval.1] at this; norm_num at this
  have h13 : w1 ℚ ≠ w3 ℚ := by
    intro h; have := congr_arg (fun x => coeff (toA x) m3) h; rw [toA_w1_eval.2.2, toA_w3_eval.2.2] at this; norm_num at this
  have hs_indep : LinearIndependent ℚ ((↑) : s → FreeLieAlgebra ℚ (Fin 3)) := by
    have hinj : Function.Injective ![w1 ℚ, w2 ℚ, w3 ℚ] := w_linIndep.injective
    have hrange : Set.range ![w1 ℚ, w2 ℚ, w3 ℚ] = s := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [s]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    let e : Fin 3 ≃ s := Equiv.ofBijective
      (fun i => ⟨![w1 ℚ, w2 ℚ, w3 ℚ] i, by rw [← hrange]; exact ⟨i, rfl⟩⟩)
      ⟨fun i j h => hinj (congr_arg Subtype.val h), fun ⟨v, hv⟩ => by
        rw [← hrange] at hv; rcases hv with ⟨i, rfl⟩; exact ⟨i, rfl⟩⟩
    have hcomp : ((↑) : s → FreeLieAlgebra ℚ (Fin 3)) ∘ e = ![w1 ℚ, w2 ℚ, w3 ℚ] := by
      funext i; rfl
    exact (linearIndependent_equiv e).mp (by rw [hcomp]; exact w_linIndep)
  obtain ⟨t, htw, hst, ht_span, ht_indep⟩ := exists_linearIndepOn_id_extension hs_indep hs_sub
  have ht_top : Submodule.span ℚ t = ⊤ := by
    rw [eq_top_iff, ← span_words_eq_top]
    exact Submodule.span_le.mpr ht_span
  let B : Basis t ℚ (FreeLieAlgebra ℚ (Fin 3)) :=
    Basis.mk ht_indep (by simp only [id_eq, Subtype.range_coe, ht_top, le_refl])
  have hB_words : ∀ i : t, B i ∈ words ℚ 3 := by
    intro i
    simp only [B, Basis.mk_apply, id_eq]
    exact htw i.2
  obtain ⟨C, hC⟩ := hmain 3 t B hB_words
  let i1 : t := ⟨w1 ℚ, hst (by simp [s])⟩
  let i2 : t := ⟨w2 ℚ, hst (by simp [s])⟩
  let i3 : t := ⟨w3 ℚ, hst (by simp [s])⟩
  have hi12 : i1 ≠ i2 := fun h => h12 (congr_arg Subtype.val h)
  have hi13 : i1 ≠ i3 := fun h => h13 (congr_arg Subtype.val h)
  have hrat_u : (2 : ℚ) • rationalize 3 uZ = B i1 - B i2 + B i3 := by
    have h2 : rationalize 3 ((2 : ℤ) • uZ) = (2 : ℚ) • rationalize 3 uZ := by
      rw [map_zsmul]
      change (2 : ℤ) • rationalize 3 uZ = (2 : ℚ) • rationalize 3 uZ
      rw [← Int.cast_smul_eq_zsmul ℚ (2 : ℤ)]
      norm_num
    rw [← h2, ← lie_identity_Z, map_add, map_sub]
    simp only [w1, w2, w3, rationalize_word, B, Basis.mk_apply, id_eq, i1, i2, i3]
  have hrat_C : rationalize 3 uZ =
      (C.repr uZ).sum (fun i (c : ℤ) => (c : ℚ) • B i) := by
    have hlin : (C.repr uZ).sum (fun i (c : ℤ) => c • C i) = uZ := C.linearCombination_repr uZ
    conv_lhs => rw [← hlin]
    rw [Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hC i, ← Int.cast_smul_eq_zsmul ℚ]
  have hcoeff_lhs : B.repr ((2 : ℚ) • rationalize 3 uZ) i1 = 2 * ((C.repr uZ i1 : ℤ) : ℚ) := by
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hrat_C, Finsupp.sum, map_sum]
    simp only [map_smul, Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i1]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi1_not
      simp only [Finsupp.notMem_support_iff] at hi1_not
      simp [hi1_not]
  have hcoeff_rhs : B.repr (B i1 - B i2 + B i3) i1 = 1 := by
    simp [Basis.repr_self, hi12.symm, hi13.symm]
  have heq : 2 * ((C.repr uZ i1 : ℤ) : ℚ) = 1 := by
    rw [← hcoeff_lhs, hrat_u, hcoeff_rhs]
  have hint : (2 : ℤ) * C.repr uZ i1 = 1 := by
    exact_mod_cast heq
  omega
