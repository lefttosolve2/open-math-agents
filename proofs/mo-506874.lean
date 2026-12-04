import OMAStatements.S_mo_506874

open OMA.S_mo_506874 Finset
open scoped BigOperators TensorProduct

namespace OMA
section
variable {R : Type*} [CommRing R] {n : ℕ}

abbrev mo_P (R : Type*) [CommRing R] (n k : ℕ) := ExteriorAlgebra.exteriorPower R k (Fin n → R)
abbrev mo_G (R : Type*) [CommRing R] (n : ℕ) := GradedTensorProduct R (mo_P R n) (mo_P R n)
noncomputable abbrev mo_t (u v : Ext R n) : mo_G R n := GradedTensorProduct.tmul R u v
noncomputable abbrev mo_e (A : Finset (Fin n)) : Ext R n := wedgeBasis R n A
noncomputable abbrev mo_c (A : Finset (Fin n)) : Ext R n →ₗ[R] R := (wedgeBasis R n).coord A
noncomputable abbrev mo_tb : Module.Basis (Finset (Fin n) × Finset (Fin n)) R (Ext R n ⊗[R] Ext R n) :=
  (wedgeBasis R n).tensorProduct (wedgeBasis R n)
noncomputable abbrev mo_gb : Module.Basis (Finset (Fin n) × Finset (Fin n)) R (mo_G R n) :=
  mo_tb.map (GradedTensorProduct.of R (mo_P R n) (mo_P R n))
noncomputable abbrev mo_gc (A B : Finset (Fin n)) : mo_G R n →ₗ[R] R := mo_gb.coord (A,B)

lemma mo_sign_sq (d : ℕ) : (-1 : R)^d * (-1 : R)^d = 1 := by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

lemma mo_inv_left {A B : Finset (Fin n)} (C : Finset (Fin n)) (h : Disjoint A B) :
    inversions (A ∪ B) C = inversions A C + inversions B C := sum_union h

lemma mo_inv_right (A : Finset (Fin n)) {B C : Finset (Fin n)} (h : Disjoint B C) :
    inversions A (B ∪ C) = inversions A B + inversions A C := by
  unfold inversions
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

lemma mo_inv_swap {A B : Finset (Fin n)} (h : Disjoint A B) :
    inversions A B + inversions B A = A.card * B.card := by
  classical
  have hh (a : Fin n) (ha : a ∈ A) : (B.filter fun b => b < a).card + (B.filter fun b => a < b).card = B.card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext b
      have hn : b ∈ B → b ≠ a := fun hb e => Finset.disjoint_left.mp h ha (e ▸ hb)
      simp only [mem_union, mem_filter]
      grind
    · simp only [Finset.disjoint_left, mem_filter]
      grind
  unfold inversions
  simp only [card_filter]
  rw [sum_comm (s := B) (t := A), ← sum_add_distrib]
  calc
    _ = ∑ a ∈ A, B.card := by
      apply sum_congr rfl
      intro a ha
      simpa only [card_filter, gt_iff_lt] using hh a ha
    _ = _ := by simp

set_option maxHeartbeats 2000000 in
lemma mo_support {k : ℕ} {w : Ext R n} :
    w ∈ mo_P R n k ↔ ∀ A : Finset (Fin n), A.card ≠ k → mo_c A w = 0 := by
  classical
  let B := Module.Basis.exteriorPower k (Pi.basisFun R (Fin n))
  have hb (s : Set.powersetCard (Fin n) k) : (B s : Ext R n) = mo_e s.val :=
    (ExteriorAlgebra.basis_eq_coe_basis _ s).symm
  constructor
  · intro hw A hA
    let v : mo_P R n k := ⟨w, hw⟩
    have e := congrArg (mo_P R n k).subtype (B.sum_repr v)
    change _ = w at e
    rw [map_sum] at e
    rw [← e, map_sum]
    apply Finset.sum_eq_zero
    intro s hs
    change mo_c A (B.repr v s • (B s : Ext R n)) = 0
    rw [hb, map_smul]
    have hn : A ≠ s.val := fun h => hA (h ▸ s.property)
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, hn]
  · intro hw
    rw [← (wedgeBasis R n).sum_repr w]
    apply Submodule.sum_mem
    intro A hA
    by_cases h : A.card = k
    · apply Submodule.smul_mem
      have he := hb (Set.powersetCard.ofCard h)
      change (B (Set.powersetCard.ofCard h) : Ext R n) = wedgeBasis R n A at he
      rw [← he]
      exact (B (Set.powersetCard.ofCard h)).property
    · simp [show (wedgeBasis R n).repr w A = 0 from hw A h]

lemma mo_e_hom (A : Finset (Fin n)) : mo_e (R := R) A ∈ mo_P R n A.card := by
  let s : Set.powersetCard (Fin n) A.card := Set.powersetCard.ofCard rfl
  have h := ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun R (Fin n)) s
  change mo_e A = _ at h
  rw [h]
  exact ((Module.Basis.exteriorPower _ _) s).property

set_option maxHeartbeats 1500000 in
lemma mo_basis_wp (A : Finset (Fin n)) : mo_e (R := R) A =
    (A.sort.map (fun a => ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) a))).prod := by
  change (Pi.basisFun R (Fin n)).ExteriorAlgebra A = _
  rw [ExteriorAlgebra.basis_apply_ofCard _ rfl]
  simp only [ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply,
    ExteriorAlgebra.ιMulti_apply]
  rw [← Finset.listMap_orderEmbOfFin_finRange A rfl, List.map_map]
  congr 1
  rw [← List.ofFn_id, List.map_ofFn]
  rfl

lemma mo_e_min {a : Fin n} {A : Finset (Fin n)} (ha : ∀ b ∈ A, a < b) :
    mo_e (R := R) (insert a A) = ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) a) * mo_e A := by
  have h : a ∉ A := fun x => (lt_irrefl a) (ha a x)
  simp [mo_basis_wp, Finset.sort_insert _ (fun b hb => (ha b hb).le) h]

lemma mo_anti {x y : Fin n → R} : ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y =
      -(ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := R) x y)

set_option maxHeartbeats 2000000 in
lemma mo_e_single (a : Fin n) (A : Finset (Fin n)) :
    ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) a) * mo_e A =
      if a ∈ A then 0 else (-1 : R) ^ (A.filter fun b => b < a).card • mo_e (insert a A) := by
  induction A using Finset.induction_on_min with
  | empty => simp [mo_basis_wp]
  | insert b B hb ih =>
    have hn : b ∉ B := fun x => (lt_irrefl b) (hb b x)
    rw [mo_e_min hb]
    rcases lt_trichotomy a b with h | rfl | h
    · have hh : ∀ x ∈ insert b B, a < x := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact h
        · exact h.trans (hb _ hx)
      have ha : a ∉ insert b B := fun x => (lt_irrefl a) (hh a x)
      have hf : ((insert b B).filter fun x => x < a) = ∅ :=
        filter_eq_empty_iff.mpr (fun x hx => not_lt_of_gt (hh x hx))
      simp only [ha, if_false, hf, card_empty, pow_zero, one_smul]
      rw [mo_e_min hh, mo_e_min hb]
    · simp [← mul_assoc]
    · have hh : ∀ x ∈ insert a B, b < x := by simpa [h] using hb
      have hf : ((insert b B).filter fun x => x < a).card = (B.filter fun x => x < a).card + 1 := by
        rw [filter_insert, if_pos h, card_insert_of_notMem]
        exact fun x => hn (mem_filter.mp x).1
      rw [← mul_assoc, mo_anti, neg_mul, mul_assoc, ih]
      by_cases ha : a ∈ B
      · simp [ha]
      · simp only [ha, h.ne', mem_insert, or_self, if_false, hf, pow_succ, mul_neg_one, mul_smul_comm, neg_smul]
        rw [insert_comm, mo_e_min hh]

set_option maxHeartbeats 2000000 in
lemma mo_e_mul (A B : Finset (Fin n)) :
    mo_e (R := R) A * mo_e B = if Disjoint A B then
      (-1 : R) ^ inversions A B • mo_e (A ∪ B) else 0 := by
  classical
  induction A using Finset.induction_on_min with
  | empty => simp [mo_basis_wp, inversions]
  | insert a A ha ih =>
    have han : a ∉ A := fun x => (lt_irrefl a) (ha a x)
    rw [mo_e_min ha, mul_assoc, ih]
    by_cases h : Disjoint A B
    · rw [if_pos h, mul_smul_comm, mo_e_single]
      have hf : ((A ∪ B).filter fun b => b < a) = B.filter fun b => b < a := by
        ext b
        simp only [mem_filter, mem_union]
        have hh : b ∈ A → ¬b < a := fun x => not_lt_of_gt (ha b x)
        tauto
      have he : Disjoint (insert a A) B ↔ a ∉ B := by simp [h]
      simp only [hf, he, mem_union, or_iff_right han]
      by_cases hb : a ∈ B
      · simp [hb]
      · simp [hb, smul_smul, inversions, sum_insert han, pow_add, insert_union, mul_comm]
    · have hh : ¬Disjoint (insert a A) B := fun e => h (e.mono_left (subset_insert _ _))
      simp [h, hh]

lemma mo_t_as_of (a b : Ext R n) : mo_t a b =
    GradedTensorProduct.of R (mo_P R n) (mo_P R n) (a ⊗ₜ[R] b) := rfl
@[simp] lemma mo_t_zeroL (v : Ext R n) : mo_t 0 v = 0 := by rw [mo_t_as_of, TensorProduct.zero_tmul, map_zero]
@[simp] lemma mo_t_zeroR (v : Ext R n) : mo_t v 0 = 0 := by rw [mo_t_as_of, TensorProduct.tmul_zero, map_zero]
lemma mo_t_smulL (s : R) (a b : Ext R n) : mo_t (s • a) b = s • mo_t a b := by
  rw [mo_t_as_of, ← TensorProduct.smul_tmul', map_smul]
lemma mo_t_smulR (s : R) (a b : Ext R n) : mo_t a (s • b) = s • mo_t a b := by
  simp only [mo_t_as_of, TensorProduct.tmul_smul, map_smul]

@[simp] lemma mo_gb_ap (A B : Finset (Fin n)) : (mo_gb (R := R)) (A,B) = mo_t (mo_e A) (mo_e B) := by
  change _ = GradedTensorProduct.of R (mo_P R n) (mo_P R n) (mo_e A ⊗ₜ[R] mo_e B)
  simp

@[simp] lemma mo_c_t (a b : Ext R n) (A B : Finset (Fin n)) :
    mo_gc A B (mo_t a b) = mo_c A a * mo_c B b := by
  change (mo_gb (R := R)).repr (mo_t a b) (A,B) = _
  rw [mo_t_as_of, Module.Basis.map_repr]
  simp [Module.Basis.coord_apply, mul_comm]

lemma mo_sum_ext (w : Ext R n) : (∑ A, mo_c A w • mo_e A) = w := (wedgeBasis R n).sum_repr w

lemma mo_sum_tensor (w : mo_G R n) :
    (∑ A, ∑ B, mo_gc A B w • mo_t (mo_e A) (mo_e B)) = w := by
  simpa only [Fintype.sum_prod_type, mo_gb_ap, Module.Basis.coord_apply] using (mo_gb (R := R)).sum_repr w

lemma mo_c_e (A B : Finset (Fin n)) : mo_c (R := R) A (mo_e B) = if A = B then 1 else 0 := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : A = B <;> simp [h, eq_comm]

set_option maxHeartbeats 2000000 in
lemma mo_t_mul {i j : ℕ} (a b c d : Ext R n) (hb : b ∈ mo_P R n i) (hc : c ∈ mo_P R n j) :
    mo_t a b * mo_t c d = (-1 : R)^(i*j) • mo_t (a*c) (b*d) := by
  have e := GradedTensorProduct.tmul_coe_mul_coe_tmul (mo_P R n) (mo_P R n) a
    (⟨b,hb⟩ : mo_P R n i) (⟨c,hc⟩ : mo_P R n j) d
  change mo_t a b * mo_t c d = (-1 : ℤˣ)^(i*j) • mo_t (a*c) (b*d) at e
  rw [e, Units.smul_def, ← Int.cast_smul_eq_zsmul R]
  simp

lemma mo_one_hom : (1 : Ext R n) ∈ mo_P R n 0 := SetLike.one_mem_graded _

noncomputable def mo_diagAux : (Fin n → R) →ₗ[R] mo_G R n :=
  (GradedTensorProduct.includeLeft (mo_P R n) (mo_P R n)).toLinearMap.comp (ExteriorAlgebra.ι R) +
  (GradedTensorProduct.includeRight (mo_P R n) (mo_P R n)).toLinearMap.comp (ExteriorAlgebra.ι R)

lemma mo_diagAux_apply (x : Fin n → R) : mo_diagAux x =
    mo_t (ExteriorAlgebra.ι R x) 1 + mo_t 1 (ExteriorAlgebra.ι R x) := rfl

set_option maxHeartbeats 2500000 in
noncomputable def mo_diag : Ext R n →ₐ[R] mo_G R n :=
  ExteriorAlgebra.lift R ⟨mo_diagAux, fun x => by
    rw [mo_diagAux_apply, add_mul, mul_add, mul_add]
    have h1 : (1 : Ext R n) ∈ mo_P R n 0 := mo_one_hom
    have hx : ExteriorAlgebra.ι R x ∈ mo_P R n 1 := by simp [mo_P]
    rw [mo_t_mul _ _ _ _ h1 hx, mo_t_mul _ _ _ _ h1 h1,
      mo_t_mul _ _ _ _ hx hx, mo_t_mul _ _ _ _ hx h1]
    simp⟩

lemma mo_diag_ι (x : Fin n → R) : mo_diag (ExteriorAlgebra.ι R x) =
    mo_t (ExteriorAlgebra.ι R x) 1 + mo_t 1 (ExteriorAlgebra.ι R x) := by
  rw [mo_diag, ExteriorAlgebra.lift_ι_apply]
  exact mo_diagAux_apply x

set_option maxHeartbeats 3000000 in
lemma mo_diag_basis (J : Finset (Fin n)) : mo_diag (mo_e (R := R) J) =
    ∑ M ∈ J.powerset, (-1 : R)^inversions M (J \ M) • mo_t (mo_e M) (mo_e (J \ M)) := by
  classical
  induction J using Finset.induction_on_min with
  | empty =>
    simp only [mo_basis_wp, sort_empty, List.map_nil, List.prod_nil, map_one, powerset_empty,
      sum_singleton, empty_sdiff, inversions, sum_empty, pow_zero, one_smul]
    rfl
  | insert a J hlt ih =>
    have ha : a ∉ J := fun e => (lt_irrefl a) (hlt a e)
    rw [mo_e_min hlt, map_mul, mo_diag_ι, ih, add_mul, mul_sum, mul_sum, sum_powerset_insert ha]
    rw [add_comm]
    congr 1
    · apply sum_congr rfl
      intro M hM
      have hMJ := mem_powerset.mp hM
      have hMa : a ∉ M := fun e => ha (hMJ e)
      have hlt' : ∀ x ∈ J \ M, a < x := fun x hx => hlt x (mem_sdiff.mp hx).1
      have hs : insert a J \ M = insert a (J \ M) := by ext x; simp; grind
      rw [hs, mo_e_min hlt', mul_smul_comm,
        mo_t_mul _ _ _ _ (show ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) a) ∈ mo_P R n 1 by simp [mo_P]) (mo_e_hom M)]
      have hi : inversions M (insert a (J \ M)) = inversions M (J \ M) + M.card := by
        unfold inversions
        have e : (∑ _ ∈ M, (1 : ℕ)) = M.card := by simp
        rw [← e, ← sum_add_distrib]
        apply sum_congr rfl
        intro x hx
        rw [filter_insert, if_pos (hlt x (hMJ hx)), card_insert_of_notMem]
        exact fun e => ha (mem_sdiff.mp (mem_filter.mp e).1).1
      simp [hi, smul_smul, pow_add]
    · apply sum_congr rfl
      intro M hM
      have hMJ := mem_powerset.mp hM
      have hMa : a ∉ M := fun e => ha (hMJ e)
      have hs : insert a J \ insert a M = J \ M := by ext x; simp; grind
      have hi : inversions (insert a M) (J \ M) = inversions M (J \ M) := by
        unfold inversions
        rw [sum_insert hMa]
        have hf : (J \ M).filter (fun x => x < a) = ∅ :=
          filter_eq_empty_iff.mpr (fun x hx => not_lt_of_gt (hlt x (mem_sdiff.mp hx).1))
        simp [hf]
      rw [hs, hi, mo_e_min (fun x hx => hlt x (hMJ hx)), mul_smul_comm,
        mo_t_mul _ _ _ _ mo_one_hom (mo_e_hom M)]
      simp

set_option maxHeartbeats 3000000 in
lemma mo_dc (w : Ext R n) (A B : Finset (Fin n)) :
    mo_gc A B (mo_diag w) = if Disjoint A B then (-1 : R)^inversions A B * mo_c (A ∪ B) w else 0 := by
  classical
  conv_lhs => rw [← mo_sum_ext w, map_sum, map_sum]
  simp only [map_smul, mo_diag_basis, map_sum, smul_eq_mul, mo_c_t, mo_c_e]
  rw [sum_eq_single (A ∪ B)]
  · by_cases h : Disjoint A B
    · rw [if_pos h, sum_eq_single A]
      · have e : (A ∪ B) \ A = B := by rw [union_comm, union_sdiff_cancel_right h.symm]
        simp [e, mul_comm]
      · intro M hM hne
        simp [Ne.symm hne]
      · exact fun hA => (hA (mem_powerset.mpr subset_union_left)).elim
    · rw [if_neg h]
      apply mul_eq_zero_of_right
      apply sum_eq_zero
      intro M _
      by_cases hM : A = M
      · subst M
        have hn : B ≠ (A ∪ B) \ A := fun e => h (e ▸ disjoint_sdiff_self_right)
        simp [hn]
      · simp [hM]
  · intro J hJ hn
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro M hM
    by_cases hM₁ : A = M
    · subst M
      have hBn : B ≠ J \ A := fun e => hn (by rw [e, union_comm, sdiff_union_of_subset (mem_powerset.mp hM)])
      simp [hBn]
    · simp [hM₁]
  · simp

set_option maxHeartbeats 2000000 in
lemma mo_ec_mul (M J : Finset (Fin n)) (w : Ext R n) :
    mo_c J (mo_e M * w) = if M ⊆ J then (-1 : R)^inversions M (J \ M) * mo_c (J \ M) w else 0 := by
  classical
  conv_lhs => rw [← mo_sum_ext w, mul_sum, map_sum]
  simp only [mul_smul_comm, map_smul, smul_eq_mul]
  rw [sum_eq_single (J \ M)]
  · by_cases h : M ⊆ J
    · have e : M ∪ (J \ M) = J := by rw [union_comm, sdiff_union_of_subset h]
      rw [if_pos h, mo_e_mul, if_pos disjoint_sdiff_self_right, e]
      simp [mul_comm]
    · rw [if_neg h, mo_e_mul, if_pos disjoint_sdiff_self_right]
      have e : J ≠ M ∪ (J \ M) := fun e => h (e ▸ subset_union_left)
      rw [map_smul, mo_c_e, if_neg e]
      simp
  · intro B _ hB
    rw [mo_e_mul]
    split_ifs with h
    · have e : J ≠ M ∪ B := by
        intro e
        apply hB
        rw [e, union_comm, union_sdiff_cancel_right h.symm]
      rw [map_smul, mo_c_e, if_neg e]
      simp
    · simp
  · simp

noncomputable def mo_S (w : Ext R n) : mo_G R n := mo_diag w * mo_t 1 w

set_option maxHeartbeats 3000000 in
lemma mo_sc (w : Ext R n) (I J : Finset (Fin n)) :
    mo_gc I J (mo_S w) = ∑ M ∈ (J \ I).powerset,
      (-1 : R)^(inversions I M + inversions M (J \ M)) * mo_c (I ∪ M) w * mo_c (J \ M) w := by
  classical
  unfold mo_S
  rw [← mo_sum_tensor (mo_diag w), sum_mul, map_sum]
  simp only [sum_mul, map_sum, smul_mul_assoc, mo_t_mul _ _ _ _ (mo_e_hom _) mo_one_hom,
    mul_zero, pow_zero, one_smul, mul_one, map_smul, smul_eq_mul, mo_c_t, mo_c_e]
  rw [sum_eq_single I]
  · simp only [if_true, one_mul]
    rw [← sum_subset (subset_univ ((J \ I).powerset))]
    · apply sum_congr rfl
      intro M hM
      have h := mem_powerset.mp hM
      have hd : Disjoint I M := by rw [Finset.disjoint_left]; exact fun a ha hm => (mem_sdiff.mp (h hm)).2 ha
      rw [mo_dc, if_pos hd, mo_ec_mul, if_pos (h.trans sdiff_subset), pow_add]
      ring
    · intro M _ hM
      rw [mo_dc, mo_ec_mul]
      by_cases h : M ⊆ J
      · have hd : ¬Disjoint I M := by
          intro hd
          apply hM
          apply mem_powerset.mpr
          intro a ha
          exact mem_sdiff.mpr ⟨h ha, fun hi => Finset.disjoint_left.mp hd hi ha⟩
        simp [hd]
      · simp [h]
  · intro A _ hA
    simp [Ne.symm hA]
  · simp

set_option maxHeartbeats 2500000 in
lemma mo_basis_comm {k : ℕ} {w : Ext R n} (hw : w ∈ mo_P R n k) (B : Finset (Fin n)) :
    w * mo_e B = (-1 : R)^(k*B.card) • (mo_e B * w) := by
  classical
  rw [← mo_sum_ext w, sum_mul, mul_sum, Finset.smul_sum]
  apply sum_congr rfl
  intro A _
  by_cases h : A.card = k
  · simp only [smul_mul_assoc, mul_smul_comm, mo_e_mul]
    by_cases hd : Disjoint A B
    · rw [if_pos hd, if_pos hd.symm, union_comm B A, ← h, ← mo_inv_swap hd, pow_add]
      simp only [smul_smul]
      congr 1
      calc
        _ = (-1 : R)^inversions A B * mo_c A w * ((-1 : R)^inversions B A * (-1 : R)^inversions B A) := by
          rw [mo_sign_sq, mul_one, mul_comm]
        _ = _ := by ac_rfl
    · have hd' : ¬ Disjoint B A := fun x => hd x.symm
      simp [hd, hd']
  · simp [mo_support.mp hw A h]

set_option maxHeartbeats 2500000 in
lemma mo_diag_comm {i j : ℕ} {u v : Ext R n} (hu : u ∈ mo_P R n i) (hv : v ∈ mo_P R n j) :
    mo_t 1 u * mo_diag v = (-1 : R)^(i*j) • (mo_diag v * mo_t 1 u) := by
  classical
  rw [← mo_sum_tensor (mo_diag v), mul_sum, sum_mul, Finset.smul_sum]
  apply sum_congr rfl
  intro A _
  rw [mul_sum, sum_mul, Finset.smul_sum]
  apply sum_congr rfl
  intro B _
  rw [mo_dc]
  by_cases hd : Disjoint A B
  · rw [if_pos hd]
    by_cases h : (A ∪ B).card = j
    · rw [card_union_of_disjoint hd] at h
      simp only [mul_smul_comm, smul_mul_assoc, mo_t_mul _ _ _ _ hu (mo_e_hom A),
        mo_t_mul _ _ _ _ (mo_e_hom B) mo_one_hom, mul_zero, pow_zero, one_smul, mul_one, one_mul,
        mo_basis_comm hu B, mo_t_smulR, smul_smul]
      rw [← h, mul_add, pow_add]
      congr 1
      ring
    · simp [mo_support.mp hv _ h]
  · simp [hd]

set_option maxHeartbeats 1500000 in
lemma mo_s_mul {i j : ℕ} {u v : Ext R n} (hu : u ∈ mo_P R n i) (hv : v ∈ mo_P R n j) :
    mo_S (u*v) = (-1 : R)^(i*j) • (mo_S u * mo_S v) := by
  unfold mo_S
  rw [map_mul, mul_assoc (mo_diag u) (mo_t 1 u), ← mul_assoc (mo_t 1 u) (mo_diag v), mo_diag_comm hu hv]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mo_sign_sq, one_smul]
  rw [mul_assoc, mul_assoc (mo_diag v), mo_t_mul _ _ _ _ hu mo_one_hom]
  simp

def mo_allowed (a : Bool) (k : ℕ) (I J : Finset (Fin n)) : Prop :=
  I.card + J.card = k+k ∧ k ≤ J.card ∧ (if a then J.card = k else J.card ≠ k+1)

def mo_good (a : Bool) (k : ℕ) (x : mo_G R n) : Prop :=
  ∀ I J : Finset (Fin n), ¬mo_allowed a k I J → mo_gc I J x = 0

lemma mo_blade_iff (a : Bool) (k : ℕ) (w : Ext R n) :
    Blade a k w ↔ w ∈ mo_P R n k ∧ mo_good a k (mo_S w) := by
  classical
  have hc (I J M : Finset (Fin n)) (hM : M ∈ (J \ I).powerset) :
      (I ∪ M).card = I.card + M.card ∧ (J \ M).card + M.card = J.card := by
    have h := mem_powerset.mp hM
    have hd : Disjoint I M := by rw [Finset.disjoint_left]; exact fun x hx hy => (mem_sdiff.mp (h hy)).2 hx
    exact ⟨card_union_of_disjoint hd, card_sdiff_add_card_eq_card (h.trans sdiff_subset)⟩
  have eqn (hw : w ∈ mo_P R n k) (I J : Finset (Fin n)) {r : ℕ}
      (hI : I.card+r=k) (hJ : J.card=k+r) :
      mo_gc I J (mo_S w) = ∑ M ∈ powersetCard r (J \ I),
        (-1 : R)^(inversions I M + inversions M (J \ M)) * mo_c (I ∪ M) w * mo_c (J \ M) w := by
    rw [mo_sc]
    symm
    apply sum_subset
    · intro M hM
      exact mem_powerset.mpr (mem_powersetCard.mp hM).1
    · intro M hM hn
      have e := (hc I J M hM).1
      have hne : M.card ≠ r := fun h => hn (mem_powersetCard.mpr ⟨mem_powerset.mp hM, h⟩)
      rw [mo_support.mp hw _ (by omega), mul_zero, zero_mul]
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun I J hn => ?_⟩
    by_cases hg : I.card + J.card = k+k ∧ k ≤ J.card
    · let r := J.card-k
      have hI : I.card+r=k := by dsimp [r]; omega
      have hJ : J.card=k+r := by dsimp [r]; omega
      rw [eqn hw I J hI hJ]
      cases a
      · have hr : r = 1 := by
          have hbad : ¬ J.card ≠ k+1 := fun e => hn ⟨hg.1, hg.2, e⟩
          dsimp [r]; omega
        rw [hr] at hI hJ ⊢
        exact h I J hI hJ
      · have hr : 0 < r := by
          have hbad : J.card ≠ k := fun e => hn ⟨hg.1, hg.2, e⟩
          dsimp [r]; omega
        exact h r hr I J hI hJ
    · rw [mo_sc]
      apply sum_eq_zero
      intro M hM
      obtain ⟨e,f⟩ := hc I J M hM
      by_cases h : (I ∪ M).card = k
      · rw [mo_support.mp hw _ (show (J \ M).card ≠ k by intro hh; apply hg; omega), mul_zero]
      · rw [mo_support.mp hw _ h, mul_zero, zero_mul]
  · rintro ⟨hw, h⟩
    refine ⟨hw, ?_⟩
    have ht (r : ℕ) (hr : if a then 0 < r else r = 1) : transferRelations k r w := by
      intro I J hI hJ
      change ∑ M ∈ powersetCard r (J \ I),
        (-1 : R)^(inversions I M + inversions M (J \ M)) * mo_c (I ∪ M) w * mo_c (J \ M) w = 0
      rw [← eqn hw I J hI hJ]
      apply h I J
      rintro ⟨_, _, hh⟩
      cases a <;> simp at hr hh <;> omega
    cases a
    · exact ht 1 rfl
    · exact ht

lemma mo_allowed_union (a : Bool) (k l : ℕ) {A B C D : Finset (Fin n)}
    (h1 : mo_allowed a k A B) (h2 : mo_allowed a l C D) (hAC : Disjoint A C) (hBD : Disjoint B D) :
    mo_allowed a (k+l) (A ∪ C) (B ∪ D) := by
  unfold mo_allowed at *
  rw [card_union_of_disjoint hAC, card_union_of_disjoint hBD]
  cases a <;> simp only [if_true, Bool.false_eq_true, if_false] at * <;> omega

lemma mo_good_smul {a : Bool} {k : ℕ} {x : mo_G R n} (s : R) (h : mo_good a k x) :
    mo_good a k (s • x) := by
  intro I J hn
  rw [map_smul, h I J hn, smul_zero]

set_option maxHeartbeats 2500000 in
lemma mo_gg_basis (A B C D : Finset (Fin n)) :
    mo_t (mo_e (R := R) A) (mo_e B) * mo_t (mo_e C) (mo_e D) =
       if Disjoint A C ∧ Disjoint B D then (-1 : R)^(B.card*C.card + inversions A C + inversions B D) •
         mo_t (mo_e (A ∪ C)) (mo_e (B ∪ D)) else 0 := by
  classical
  rw [mo_t_mul _ _ _ _ (mo_e_hom B) (mo_e_hom C), mo_e_mul, mo_e_mul]
  by_cases h1 : Disjoint A C <;> by_cases h2 : Disjoint B D <;>
    simp [h1, h2, mo_t_smulL, mo_t_smulR, pow_add, smul_smul, mul_assoc] <;> ac_rfl

set_option maxHeartbeats 3000000 in
lemma mo_good_mul {a : Bool} {k l : ℕ} {x y : mo_G R n} (hx : mo_good a k x) (hy : mo_good a l y) :
    mo_good a (k+l) (x*y) := by
  classical
  intro I J hn
  rw [← mo_sum_tensor x, ← mo_sum_tensor y, sum_mul, map_sum]
  apply sum_eq_zero
  intro A _
  rw [sum_mul, map_sum]
  apply sum_eq_zero
  intro B _
  rw [mul_sum, map_sum]
  apply sum_eq_zero
  intro C _
  rw [mul_sum, map_sum]
  apply sum_eq_zero
  intro D _
  by_cases h1 : mo_allowed a k A B
  · by_cases h2 : mo_allowed a l C D
    · simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mo_gg_basis]
      split_ifs with h
      · rw [map_smul, mo_c_t, mo_c_e, mo_c_e]
        by_cases hI : I = A ∪ C
        · have hJ : J ≠ B ∪ D := by
            intro hJ
            exact hn (hI ▸ hJ ▸ mo_allowed_union a k l h1 h2 h.1 h.2)
          simp [hJ]
        · simp [hI]
      · simp
    · simp [hy C D h2]
  · simp [hx A B h1]

lemma mo_join {a : Bool} {i j : ℕ} {u v : Ext R n} (hu : Blade a i u) (hv : Blade a j v) :
    Blade a (i+j) (u*v) := by
  obtain ⟨h1,g1⟩ := (mo_blade_iff a i u).mp hu
  obtain ⟨h2,g2⟩ := (mo_blade_iff a j v).mp hv
  refine (mo_blade_iff a (i+j) (u*v)).mpr ⟨SetLike.mul_mem_graded h1 h2, ?_⟩
  rw [mo_s_mul h1 h2]
  exact mo_good_smul _ (mo_good_mul g1 g2)

set_option maxHeartbeats 1000000 in
lemma mo_compl_coeff (b : Bool) (w : Ext R n) (A : Finset (Fin n)) :
    mo_c A (signedComplement b w) =
      (-1 : R) ^ (if b then inversions A Aᶜ else inversions Aᶜ A) * mo_c Aᶜ w := by
  classical
  change (wedgeBasis R n).repr (signedComplement b w) A = _
  unfold signedComplement
  simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, Module.Basis.repr_self]
  rw [Finset.sum_eq_single Aᶜ]
  · simp
  · intro J _ hj
    rw [← Finset.compl_eq_univ_sdiff, Finsupp.single_eq_of_ne]
    · simp
    · exact fun h => hj (by simpa using (congrArg compl h).symm)
  · simp

lemma mo_compl_hom {k : ℕ} {w : Ext R n} (b : Bool)
    (hw : w ∈ mo_P R n k) : signedComplement b w ∈ mo_P R n (n-k) := by
  apply mo_support.mpr
  intro A hA
  rw [mo_compl_coeff, mo_support.mp hw]
  · simp
  · have e : Aᶜ.card + A.card = n := by simp
    omega

lemma mo_compl_true {k : ℕ} {w : Ext R n} (hw : w ∈ mo_P R n k) :
    signedComplement true w = (-1 : R)^(k*(n-k)) • signedComplement false w := by
  apply (wedgeBasis R n).repr.injective
  ext A
  change mo_c A (signedComplement true w) = mo_c A ((-1 : R)^(k*(n-k)) • signedComplement false w)
  rw [map_smul, mo_compl_coeff, mo_compl_coeff]
  simp only [if_true, Bool.false_eq_true, if_false, smul_eq_mul]
  by_cases h : Aᶜ.card = k
  · have e : Aᶜ.card + A.card = n := by simp
    have hc : A.card = n-k := by omega
    have he := mo_inv_swap (show Disjoint Aᶜ A from disjoint_compl_left)
    rw [h, hc] at he
    rw [← he, pow_add]
    generalize inversions Aᶜ A = x
    generalize inversions A Aᶜ = y
    calc
      _ = ((-1 : R)^x * (-1 : R)^x) * ((-1 : R)^y * mo_c Aᶜ w) := by rw [mo_sign_sq, one_mul]
      _ = _ := by ac_rfl
  · rw [mo_support.mp hw _ h]; ring

lemma mo_transfer_smul {k r : ℕ} {w : Ext R n} (x : R) (hw : transferRelations k r w) :
    transferRelations k r (x • w) := by
  intro I J hI hJ
  specialize hw I J hI hJ
  change ∑ M ∈ powersetCard r (J \ I), (-1 : R)^(inversions I M + inversions M (J \ M)) *
    mo_c (I ∪ M) (x • w) * mo_c (J \ M) (x • w) = 0
  simp only [map_smul, smul_eq_mul]
  rw [← mul_zero (x*x), ← hw, mul_sum]
  apply sum_congr rfl
  intro M _
  change _ = x*x*((-1 : R)^_ * mo_c (I ∪ M) w * mo_c (J \ M) w)
  ring

set_option maxHeartbeats 2500000 in
lemma mo_compl_transfer {k r : ℕ} {w : Ext R n} (hr : 0 < r) (hw : transferRelations k r w) :
    transferRelations (n-k) r (signedComplement false w) := by
  intro I J hI hJ
  change I.card + r = n-k at hI
  change J.card = n-k+r at hJ
  have eI : Iᶜ.card + I.card = n := by simp
  have eJ : Jᶜ.card + J.card = n := by simp
  have hk : k ≤ n := by omega
  have hI' : Jᶜ.card + r = k := by omega
  have hJ' : Iᶜ.card = k+r := by omega
  specialize hw Jᶜ Iᶜ hI' hJ'
  have hs : Iᶜ \ Jᶜ = J \ I := by ext a; simp [and_comm]
  rw [hs] at hw
  change ∑ M ∈ powersetCard r (J \ I), (-1 : R)^(inversions I M + inversions M (J \ M)) *
    mo_c (I ∪ M) (signedComplement false w) * mo_c (J \ M) (signedComplement false w) = 0
  let p := inversions Iᶜ I + inversions Jᶜ J + (n-r)*r
  rw [← mul_zero ((-1 : R)^p), ← hw, mul_sum]
  apply sum_congr rfl
  intro M hMem
  have ⟨hM, hc⟩ := mem_powersetCard.mp hMem
  let B := J \ M
  let C := (I ∪ M)ᶜ
  let D := Jᶜ
  have hMJ : M ⊆ J := hM.trans sdiff_subset
  have hIM : Disjoint I M := by rw [Finset.disjoint_left]; exact fun a ha hm => (mem_sdiff.mp (hM hm)).2 ha
  have hBM : Disjoint B M := disjoint_sdiff_self_left
  have hCM : Disjoint C M := disjoint_compl_left.mono_right (subset_union_right : M ⊆ I ∪ M)
  have hDM : Disjoint D M := disjoint_compl_left.mono_right hMJ
  have hC : C = Iᶜ \ M := by ext a; simp [C]
  have hB : B ∪ M = J := sdiff_union_of_subset hMJ
  have hD : D ∪ M = Bᶜ := by
    ext a
    have h (ha : a ∈ M) : a ∈ J := hMJ ha
    simp [B, D]; tauto
  have hU : C ∪ M = Iᶜ := by
    rw [hC]
    apply sdiff_union_of_subset
    intro a ha
    exact mem_compl.mpr (fun h => Finset.disjoint_left.mp hIM h ha)
  have hcard : C.card + I.card = n - r := by
    have e : C.card + (I ∪ M).card = n := by
      simpa only [Fintype.card_fin] using card_compl_add_card (I ∪ M)
    rw [card_union_of_disjoint hIM] at e
    omega
  have e1 := mo_inv_right C hIM
  have e2 := mo_inv_left B hDM
  have e3 := mo_inv_left I hCM
  have e4 := mo_inv_right D hBM
  rw [hU] at e3
  rw [hB] at e4
  have e5 := mo_inv_swap hCM
  have e6 := mo_inv_swap hIM
  have e7 := congrArg (· * r) hcard
  change (C.card + I.card) * r = (n-r)*r at e7
  rw [add_mul] at e7
  rw [hc] at e5 e6
  let x := inversions I M + inversions M B + inversions C (I ∪ M) + inversions (D ∪ M) B
  let y := inversions D M + inversions M C
  have he : x + y + 2 * inversions M I = p + 2 * inversions M B := by
    change x + y + 2 * inversions M I = (inversions Iᶜ I + inversions D J + (n-r)*r) + 2 * inversions M B
    dsimp only [x, y]
    omega
  have hp : (-1 : R)^x * (-1 : R)^y = (-1 : R)^p := by
    have e := congrArg (fun d : ℕ => (-1 : R)^d) he
    change (-1 : R)^(x+y+2*inversions M I) = (-1 : R)^(p+2*inversions M B) at e
    simpa only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one] using e
  have hp' : (-1 : R)^x = (-1 : R)^p * (-1 : R)^y := by
    rw [← hp, mul_assoc, mo_sign_sq, mul_one]
  rw [mo_compl_coeff, mo_compl_coeff]
  simp only [Bool.false_eq_true, if_false]
  change (-1 : R) ^ (inversions I M + inversions M B) *
    ((-1 : R)^inversions C (I ∪ M) * mo_c C w) *
    ((-1 : R)^inversions Bᶜ B * mo_c Bᶜ w) =
    (-1 : R)^p * ((-1 : R)^(inversions D M + inversions M (Iᶜ \ M)) *
      mo_c (D ∪ M) w * mo_c (Iᶜ \ M) w)
  rw [← hC, ← hD]
  calc
    _ = (-1 : R)^x * (mo_c (D ∪ M) w * mo_c C w) := by dsimp only [x]; simp only [pow_add]; ring
    _ = _ := by rw [hp']; change _ = (-1 : R)^p * ((-1 : R)^y * _ * _); ring

lemma mo_compl_blade {k : ℕ} {w : Ext R n} (a b : Bool) (h : Blade a k w) :
    Blade a (n-k) (signedComplement b w) := by
  refine ⟨mo_compl_hom b h.1, ?_⟩
  have f {r : ℕ} (hr : 0 < r) (ht : transferRelations k r w) :
      transferRelations (n-k) r (signedComplement b w) := by
    have h0 := mo_compl_transfer hr ht
    cases b
    · exact h0
    · rw [mo_compl_true h.1]; exact mo_transfer_smul _ h0
  cases a
  · exact f (by decide : 0 < 1) h.2
  · exact fun r hr => f hr (h.2 r hr)

lemma mo_over {k : ℕ} {w : Ext R n} (hk : n < k) (hw : w ∈ mo_P R n k) : w = 0 := by
  apply (wedgeBasis R n).repr.injective
  ext A
  have h : A.card ≤ n := by simpa using card_le_univ A
  change mo_c A w = mo_c A (0 : Ext R n)
  rw [map_zero]
  exact mo_support.mp hw A (by omega)

lemma mo_zero_blade (a : Bool) (k : ℕ) : Blade a k (0 : Ext R n) := by
  refine ⟨Submodule.zero_mem _, ?_⟩
  have hz (r : ℕ) : transferRelations k r (0 : Ext R n) := by
    intro I J hI hJ
    simp
  cases a
  · exact hz _
  · exact fun r _ => hz r

@[simp] lemma mo_compl_zero (b : Bool) : signedComplement b (0 : Ext R n) = 0 := by
  apply (wedgeBasis R n).repr.injective
  ext A
  change mo_c A (signedComplement b 0) = mo_c A 0
  rw [mo_compl_coeff]
  simp

end
end OMA

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_506874.main := by
  intro R _ n i j a u v hu hv
  refine ⟨OMA.mo_join hu hv, ?_⟩
  by_cases hi : n < i
  · have e := OMA.mo_over hi hu.1
    have hn : n ≤ i+j := by omega
    rw [if_pos hn, e]
    simpa [meet] using (OMA.mo_zero_blade (R := R) (n := n) a (i+j-n))
  by_cases hj : n < j
  · have e := OMA.mo_over hj hv.1
    have hn : n ≤ i+j := by omega
    rw [if_pos hn, e]
    simpa [meet] using (OMA.mo_zero_blade (R := R) (n := n) a (i+j-n))
  have h := OMA.mo_join (OMA.mo_compl_blade a false hu) (OMA.mo_compl_blade a false hv)
  by_cases hn : n ≤ i+j
  · rw [if_pos hn]
    have e : n - (n-i+(n-j)) = i+j-n := by omega
    rw [← e]
    exact OMA.mo_compl_blade a true h
  · rw [if_neg hn, meet, OMA.mo_over (by omega) h.1, OMA.mo_compl_zero]
