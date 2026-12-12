import OMAStatements.S_mo_118931
import Mathlib

-- Credit: @treybeathard-jpg

namespace MatrixStabilization118931

open scoped BigOperators ENNReal

abbrev L1 (I A : Type) [NormedAddCommGroup A] := lp (fun _ : I => A) 1
abbrev Matrix1 (I A : Type) [NormedAddCommGroup A] := L1 (I × I) A

variable {I J A B : Type}

private theorem norm_summable [NormedAddCommGroup A] (x : L1 I A) :
    Summable (fun i => ‖x i‖) := by
  simpa using x.2.summable

private theorem norm_formula [NormedAddCommGroup A] (x : L1 I A) : ‖x‖ = ∑' i, ‖x i‖ := by
  simpa using lp.norm_eq_tsum_rpow (p := 1) (by norm_num) x

private noncomputable def pack [NormedAddCommGroup A] (x : I → A)
    (h : Summable fun i => ‖x i‖) : L1 I A :=
  ⟨x, memℓp_gen (by simpa using h)⟩

@[simp] private theorem pack_apply [NormedAddCommGroup A] (x : I → A)
    (h : Summable fun i => ‖x i‖) (i : I) : pack x h i = x i := rfl

section Majorant

variable [NormedAddCommGroup A]

private noncomputable def pairMajor (x y : Matrix1 I A) (p : (I × I) × (I × I)) : ℝ :=
  ‖x p.1‖ * ‖y p.2‖

private theorem pairMajor_summable (x y : Matrix1 I A) : Summable (pairMajor x y) :=
  (norm_summable x).mul_of_nonneg (norm_summable y) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private def joinIndices (p : (I × I) × I) : (I × I) × (I × I) :=
  ((p.1.1, p.2), (p.2, p.1.2))

private theorem joinIndices_injective : Function.Injective (joinIndices (I := I)) := by
  rintro ⟨⟨i,j⟩,k⟩ ⟨⟨i',j'⟩,k'⟩ h
  simp only [joinIndices, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, _, rfl⟩ := h
  rfl

private noncomputable def tripleMajor (x y : Matrix1 I A) (p : (I × I) × I) : ℝ :=
  pairMajor x y (joinIndices p)

private theorem tripleMajor_summable (x y : Matrix1 I A) : Summable (tripleMajor x y) :=
  (pairMajor_summable x y).comp_injective joinIndices_injective

private theorem entry_major_summable (x y : Matrix1 I A) (p : I × I) :
    Summable fun k => ‖x (p.1,k)‖ * ‖y (k,p.2)‖ :=
  (summable_prod_of_nonneg (f := tripleMajor x y) (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    (tripleMajor_summable x y) |>.1 p

private theorem row_sum_summable (x y : Matrix1 I A) :
    Summable fun p : I × I => ∑' k, ‖x (p.1,k)‖ * ‖y (k,p.2)‖ :=
  ((summable_prod_of_nonneg (f := tripleMajor x y)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp (tripleMajor_summable x y)).2

end Majorant

section Multiplication

variable [NonUnitalNormedRing A]

private theorem norm_entry_summable (x y : Matrix1 I A) (p : I × I) :
    Summable fun k => ‖x (p.1,k) * y (k,p.2)‖ :=
  (entry_major_summable x y p).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_mul_le _ _)

private theorem norm_entry_le (x y : Matrix1 I A) (p : I × I) :
    ‖∑' k, x (p.1,k) * y (k,p.2)‖ ≤ ∑' k, ‖x (p.1,k)‖ * ‖y (k,p.2)‖ :=
  (norm_tsum_le_tsum_norm (norm_entry_summable x y p)).trans <|
    (norm_entry_summable x y p).tsum_le_tsum (fun _ => norm_mul_le _ _) (entry_major_summable x y p)

noncomputable def product (x y : Matrix1 I A) : Matrix1 I A :=
  pack (fun p => ∑' k, x (p.1,k) * y (k,p.2))
    ((row_sum_summable x y).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_entry_le x y))

@[simp] theorem product_apply (x y : Matrix1 I A) (p : I × I) :
    product x y p = ∑' k, x (p.1,k) * y (k,p.2) := rfl

theorem product_norm (x y : Matrix1 I A) : ‖product x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [norm_formula (product x y)]
  calc
    (∑' p : I × I, ‖product x y p‖) ≤ ∑' p : I × I, ∑' k, ‖x (p.1,k)‖ * ‖y (k,p.2)‖ :=
      (norm_summable (product x y)).tsum_le_tsum (norm_entry_le x y) (row_sum_summable x y)
    _ = ∑' p : (I × I) × I, tripleMajor x y p := (tripleMajor_summable x y).tsum_prod.symm
    _ ≤ ∑' p : (I × I) × (I × I), pairMajor x y p :=
      tsum_comp_le_tsum_of_inj (pairMajor_summable x y)
        (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) joinIndices_injective
    _ = ‖x‖ * ‖y‖ := by
      rw [norm_formula x, norm_formula y]
      exact ((norm_summable x).tsum_mul_tsum (norm_summable y) (pairMajor_summable x y)).symm

variable [CompleteSpace A]

private theorem entry_summable (x y : Matrix1 I A) (p : I × I) :
    Summable fun k => x (p.1,k) * y (k,p.2) :=
  (norm_entry_summable x y p).of_norm

private theorem assoc_summable (x y z : Matrix1 I A) (i j : I) :
    Summable fun p : I × I => (x (i,p.2) * y (p.2,p.1)) * z (p.1,j) := by
  let embed (p : I × I) : (I × I) × ((I × I) × (I × I)) :=
    ((i,p.2), (p.2,p.1), (p.1,j))
  have hinj : Function.Injective embed := by
    rintro ⟨k,l⟩ ⟨k',l'⟩ h
    simpa [embed, and_left_comm, and_comm] using h
  have hmajor := (norm_summable x).mul_of_nonneg (pairMajor_summable y z)
    (fun _ => norm_nonneg _) (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  apply Summable.of_norm
  apply (hmajor.comp_injective hinj).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro p
  calc
    ‖(x (i,p.2) * y (p.2,p.1)) * z (p.1,j)‖ ≤
        (‖x (i,p.2)‖ * ‖y (p.2,p.1)‖) * ‖z (p.1,j)‖ :=
      (norm_mul_le _ _).trans <| mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _)

theorem product_assoc (x y z : Matrix1 I A) : product (product x y) z = product x (product y z) := by
  ext p
  simp only [product_apply]
  have hl : (∑' l, (∑' k, x (p.1,k) * y (k,l)) * z (l,p.2)) =
      ∑' l, ∑' k, (x (p.1,k) * y (k,l)) * z (l,p.2) :=
    tsum_congr fun l => ((entry_summable x y (p.1,l)).tsum_mul_right _).symm
  have hr : (∑' k, x (p.1,k) * ∑' l, y (k,l) * z (l,p.2)) =
      ∑' k, ∑' l, (x (p.1,k) * y (k,l)) * z (l,p.2) :=
    tsum_congr fun k => by
      rw [← (entry_summable y z (k,p.2)).tsum_mul_left _]
      simp only [mul_assoc]
  rw [hl, hr]
  exact (assoc_summable x y z p.1 p.2).tsum_comm.symm

theorem product_add (x y z : Matrix1 I A) : product x (y+z) = product x y + product x z := by
  ext p
  simp only [product_apply, lp.coeFn_add, Pi.add_apply, mul_add]
  exact (entry_summable x y p).tsum_add (entry_summable x z p)

theorem add_product (x y z : Matrix1 I A) : product (x+y) z = product x z + product y z := by
  ext p
  simp only [product_apply, lp.coeFn_add, Pi.add_apply, add_mul]
  exact (entry_summable x z p).tsum_add (entry_summable y z p)

omit [CompleteSpace A] in
theorem product_zero (x : Matrix1 I A) : product x 0 = 0 := by
  ext p
  simp

omit [CompleteSpace A] in
theorem zero_product (x : Matrix1 I A) : product 0 x = 0 := by
  ext p
  simp

private noncomputable abbrev matrixNormedRing : NonUnitalNormedRing (Matrix1 I A) where
  toNorm := inferInstance
  toMetricSpace := inferInstance
  toNonUnitalRing :=
    { (inferInstance : AddCommGroup (Matrix1 I A)) with
      mul := product
      mul_assoc := product_assoc
      left_distrib := product_add
      right_distrib := add_product
      zero_mul := zero_product
      mul_zero := product_zero }
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le := product_norm

variable [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

omit [SMulCommClass ℂ A A] in
private theorem smul_product (c : ℂ) (x y : Matrix1 I A) :
    product (c • x) y = c • product x y := by
  ext p
  simp only [product_apply, lp.coeFn_smul, Pi.smul_apply, smul_mul_assoc]
  exact Summable.tsum_const_smul c (entry_summable x y p)

omit [IsScalarTower ℂ A A] in
private theorem product_smul (c : ℂ) (x y : Matrix1 I A) :
    product x (c • y) = c • product x y := by
  ext p
  simp only [product_apply, lp.coeFn_smul, Pi.smul_apply, mul_smul_comm]
  exact Summable.tsum_const_smul c (entry_summable x y p)

end Multiplication

section Maps

variable [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedSpace ℂ A] [NormedSpace ℂ B]

private theorem map_bound_summable (f : A →L[ℂ] B) (x : L1 I A) :
    Summable fun i => ‖f (x i)‖ :=
  ((norm_summable x).mul_left ‖f‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => f.le_opNorm _)

noncomputable def mapEntries (f : A →L[ℂ] B) : L1 I A →L[ℂ] L1 I B :=
  LinearMap.mkContinuous
    { toFun := fun x => pack (fun i => f (x i)) (map_bound_summable f x)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp [lp.coeFn_smul] }
    ‖f‖ (fun x => by
      rw [norm_formula, norm_formula x, ← (norm_summable x).tsum_mul_left]
      exact (map_bound_summable f x).tsum_le_tsum (fun _ => f.le_opNorm _)
        ((norm_summable x).mul_left ‖f‖))

@[simp] theorem mapEntries_apply (f : A →L[ℂ] B) (x : L1 I A) (i : I) :
    mapEntries f x i = f (x i) := rfl

end Maps

section MatrixMaps

variable [NonUnitalNormedRing A] [NonUnitalNormedRing B] [NormedSpace ℂ A] [NormedSpace ℂ B]
  [CompleteSpace A]

theorem mapEntries_product (f : A →L[ℂ] B) (hf : ∀ a b, f (a*b) = f a * f b)
    (x y : Matrix1 I A) : mapEntries f (product x y) = product (mapEntries f x) (mapEntries f y) := by
  ext p
  simp only [mapEntries_apply, product_apply]
  rw [f.map_tsum (entry_summable x y p)]
  exact tsum_congr fun k => hf _ _

omit [NonUnitalNormedRing B] [NormedSpace ℂ A] [NormedSpace ℂ B] [CompleteSpace A] in
private theorem single_product_same (a b : A) (i : I) [DecidableEq I] :
    product (lp.single 1 (i,i) a : Matrix1 I A) (lp.single 1 (i,i) b) =
      lp.single 1 (i,i) (a*b) := by
  ext ⟨j,l⟩
  rw [product_apply]
  by_cases hm : j = i ∧ l = i
  · obtain ⟨hj,hl⟩ := hm
    subst j
    subst l
    rw [tsum_eq_single i, lp.single_apply_self, lp.single_apply_self, lp.single_apply_self]
    intro k hk
    rw [lp.single_apply_ne _ _ _ (by simpa using hk), zero_mul]
  · have hp : (j,l) ≠ (i,i) := fun e => hm ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    rw [lp.single_apply_ne _ _ _ hp]
    trans ∑' _ : I, (0 : A)
    · apply tsum_congr
      intro k
      by_cases hj : j = i
      · have hl : l ≠ i := fun h => hm ⟨hj,h⟩
        rw [lp.single_apply_ne (j := (k,l)) _ _ _ (fun he => hl (congrArg Prod.snd he)), mul_zero]
      · rw [lp.single_apply_ne (j := (j,k)) _ _ _ (fun he => hj (congrArg Prod.fst he)), zero_mul]
    · exact tsum_zero

end MatrixMaps

private theorem finiteSupport_dense [NormedAddCommGroup A] :
    Dense {x : L1 I A | (Function.support x).Finite} := by
  classical
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single (by simp : (1 : ℝ≥0∞) ≠ ⊤) x)
  apply Filter.Eventually.of_forall
  intro s
  apply s.finite_toSet.subset
  intro i hi
  by_contra hni
  apply hi
  change ((∑ j ∈ s, lp.single 1 j (x j) : L1 I A) : I → A) i = 0
  rw [lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j hj => lp.single_apply_ne _ _ _ (fun he => hni (he.symm ▸ hj))

section Flatten

variable [NormedAddCommGroup A]

private theorem flat_summable (x : L1 I (L1 J A)) :
    Summable fun p : I × J => ‖x p.1 p.2‖ :=
  (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨fun i => norm_summable (x i), by simpa only [← norm_formula] using norm_summable x⟩

private theorem split_summable (x : L1 (I × J) A) :
    (∀ i, Summable fun j => ‖x (i,j)‖) ∧ Summable (fun i => ∑' j, ‖x (i,j)‖) :=
  (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp (norm_summable x)

private noncomputable def packRows (x : L1 (I × J) A) : L1 I (L1 J A) :=
  pack (fun i => pack (fun j => x (i,j)) ((split_summable x).1 i))
    (by simpa only [norm_formula, pack_apply] using (split_summable x).2)

variable [NormedSpace ℂ A]

private noncomputable def flattenRows : L1 I (L1 J A) ≃ₗᵢ[ℂ] L1 (I × J) A where
  toFun x := pack (fun p => x p.1 p.2) (flat_summable x)
  invFun := packRows
  left_inv x := by ext i j; rfl
  right_inv x := by ext p; rfl
  map_add' x y := by ext p; rfl
  map_smul' c x := by ext p; rfl
  norm_map' x := by
    change ‖pack (fun p : I × J => x p.1 p.2) (flat_summable x)‖ = ‖x‖
    simp only [norm_formula, pack_apply]
    exact (flat_summable x).tsum_prod

private noncomputable def reindexL1 (e : I ≃ J) : L1 I A ≃ₗᵢ[ℂ] L1 J A where
  toFun x := pack (fun j => x (e.symm j)) ((norm_summable x).comp_injective e.symm.injective)
  invFun x := pack (fun i => x (e i)) ((norm_summable x).comp_injective e.injective)
  left_inv x := by ext i; simp
  right_inv x := by ext j; simp
  map_add' x y := by ext p; rfl
  map_smul' c x := by ext p; rfl
  norm_map' x := by
    change ‖pack (fun j => x (e.symm j)) ((norm_summable x).comp_injective e.symm.injective)‖ = ‖x‖
    simp only [norm_formula, pack_apply]
    exact e.symm.tsum_eq (fun i : I => ‖x i‖)

private def flattenIndex : ((ℕ × ℕ) × (ℕ × ℕ)) ≃ ℕ × ℕ where
  toFun p := (Nat.pair p.1.1 p.2.1, Nat.pair p.1.2 p.2.2)
  invFun p := ((p.1.unpair.1, p.2.unpair.1), (p.1.unpair.2, p.2.unpair.2))
  left_inv p := by rcases p with ⟨⟨i,j⟩,⟨k,l⟩⟩; simp
  right_inv p := by rcases p with ⟨i,j⟩; simp

noncomputable def flattenMatrix : Matrix1 ℕ (Matrix1 ℕ A) ≃ₗᵢ[ℂ] Matrix1 ℕ A :=
  flattenRows.trans (reindexL1 flattenIndex)

@[simp] theorem flattenMatrix_apply (x : Matrix1 ℕ (Matrix1 ℕ A)) (i j k l : ℕ) :
    flattenMatrix x (Nat.pair i k, Nat.pair j l) = x (i,j) (k,l) := by
  change x ((Nat.pair i k).unpair.1, (Nat.pair j l).unpair.1)
    ((Nat.pair i k).unpair.2, (Nat.pair j l).unpair.2) = _
  simp

end Flatten

section FlattenMultiplication

variable [NonUnitalNormedRing A] [CompleteSpace A] [NormedSpace ℂ A]

private noncomputable def entryCLM (i : I) : L1 I A →L[ℂ] A where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (lp.lipschitzWith_one_eval (E := fun _ : I => A) 1 i).continuous

private theorem flattenMatrix_product_entry (x y : Matrix1 ℕ (Matrix1 ℕ A)) (i j k l : ℕ) :
    (∑' a, product (x (i,a)) (y (a,j))) (k,l) =
      product (flattenMatrix x) (flattenMatrix y) (Nat.pair i k, Nat.pair j l) := by
  have hAbs : Summable fun a => ‖product (x (i,a)) (y (a,j))‖ :=
    (entry_major_summable x y (i,j)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun _ => product_norm _ _)
  have hEval :
      (∑' a, product (x (i,a)) (y (a,j))) (k,l) =
        ∑' a, product (x (i,a)) (y (a,j)) (k,l) :=
    (entryCLM (k,l)).map_tsum hAbs.of_norm
  rw [hEval, product_apply]
  let terms (p : ℕ × ℕ) : A := x (i,p.1) (k,p.2) * y (p.1,j) (p.2,l)
  have h : ∀ p : ℕ × ℕ,
      flattenMatrix x (Nat.pair i k, Nat.pairEquiv p) *
        flattenMatrix y (Nat.pairEquiv p, Nat.pair j l) = terms p := by
    rintro ⟨a,b⟩
    change flattenMatrix x (Nat.pair i k, Nat.pair a b) *
      flattenMatrix y (Nat.pair a b, Nat.pair j l) = _
    simp [terms]
  have hs0 := entry_summable (flattenMatrix x) (flattenMatrix y) (Nat.pair i k, Nat.pair j l)
  have hs : Summable terms := (hs0.comp_injective Nat.pairEquiv.injective).congr h
  calc
    _ = ∑' a, ∑' b, terms (a,b) := by simp only [terms, product_apply]
    _ = ∑' p, terms p := hs.tsum_prod.symm
    _ = ∑' p : ℕ × ℕ, flattenMatrix x (Nat.pair i k, Nat.pairEquiv p) *
        flattenMatrix y (Nat.pairEquiv p, Nat.pair j l) := tsum_congr fun p => (h p).symm
    _ = _ := Nat.pairEquiv.tsum_eq (fun a : ℕ =>
      flattenMatrix x (Nat.pair i k,a) * flattenMatrix y (a,Nat.pair j l))

end FlattenMultiplication

end MatrixStabilization118931

namespace MatrixStabilization118931

open OMA.S_mo_118931 (BanachAlgebra Hom Stabilization)

private noncomputable abbrev stabilizeObj (A : BanachAlgebra) : BanachAlgebra :=
  letI : NonUnitalNormedRing (Matrix1 ℕ A.Carrier) := matrixNormedRing
  { Carrier := Matrix1 ℕ A.Carrier
    ring := inferInstance
    space := inferInstance
    complete := inferInstance
    tower := ⟨smul_product⟩
    comm := ⟨fun c x y => (product_smul c x y).symm⟩ }

private noncomputable def stabilizeMap {A B : BanachAlgebra} (f : Hom A B) :
    Hom (stabilizeObj A) (stabilizeObj B) where
  linear := mapEntries f.linear
  multiplicative := mapEntries_product f.linear f.multiplicative

private noncomputable def cornerHom (A : BanachAlgebra) : Hom A (stabilizeObj A) where
  linear := lp.singleContinuousLinearMap ℂ (fun _ : ℕ × ℕ => A.Carrier) 1 (0,0)
  multiplicative a b := (single_product_same a b (0 : ℕ)).symm

private theorem corner_entry_formula (A : BanachAlgebra) (a : A.Carrier) (p : ℕ × ℕ) :
    ((cornerHom A).linear a : Matrix1 ℕ A.Carrier) p = if p = (0,0) then a else 0 := by
  change (lp.single 1 (0,0) a : Matrix1 ℕ A.Carrier) p = _
  by_cases hp : p = (0,0)
  · subst p
    simp
  · rw [if_neg hp, lp.single_apply_ne _ _ _ hp]

private theorem flatten_map {A B : BanachAlgebra} (f : Hom A B)
    (x : (stabilizeObj (stabilizeObj A)).Carrier) :
    (stabilizeMap f).linear (flattenMatrix x) =
      flattenMatrix ((stabilizeMap (stabilizeMap f)).linear x) := by
  ext ⟨u,v⟩
  obtain ⟨⟨i,k⟩, rfl⟩ := Nat.pairEquiv.surjective u
  obtain ⟨⟨j,l⟩, rfl⟩ := Nat.pairEquiv.surjective v
  change mapEntries f.linear (flattenMatrix x) (Nat.pair i k, Nat.pair j l) =
    flattenMatrix (mapEntries (mapEntries f.linear) x) (Nat.pair i k, Nat.pair j l)
  simp

private theorem flatten_mul_obj (A : BanachAlgebra) (x y : (stabilizeObj (stabilizeObj A)).Carrier) :
    letI : NonUnitalNormedRing (stabilizeObj A).Carrier := (stabilizeObj A).ring
    letI : NonUnitalNormedRing (stabilizeObj (stabilizeObj A)).Carrier := (stabilizeObj (stabilizeObj A)).ring
    (flattenMatrix (x * y) : (stabilizeObj A).Carrier) = flattenMatrix x * flattenMatrix y := by
  let : NonUnitalNormedRing (stabilizeObj A).Carrier := (stabilizeObj A).ring
  let : NonUnitalNormedRing (stabilizeObj (stabilizeObj A)).Carrier := (stabilizeObj (stabilizeObj A)).ring
  change flattenMatrix (x * y) = product (flattenMatrix x) (flattenMatrix y)
  ext ⟨u,v⟩
  obtain ⟨⟨i,k⟩, rfl⟩ := Nat.pairEquiv.surjective u
  obtain ⟨⟨j,l⟩, rfl⟩ := Nat.pairEquiv.surjective v
  change flattenMatrix (x * y) (Nat.pair i k, Nat.pair j l) =
    product (flattenMatrix x) (flattenMatrix y) (Nat.pair i k, Nat.pair j l)
  rw [flattenMatrix_apply]
  change (∑' a, product (x (i,a)) (y (a,j))) (k,l) = _
  exact flattenMatrix_product_entry x y i j k l

set_option maxHeartbeats 1200000 in
private noncomputable def stabilization : Stabilization where
  obj := stabilizeObj
  entries := fun _ => LinearIsometryEquiv.refl ℂ _
  entry_product _ x y i j := product_apply x y (i,j)
  finite_dense _ := finiteSupport_dense
  map := stabilizeMap
  map_entry f x p := mapEntries_apply f.linear x p
  map_id A x := by
    change mapEntries (ContinuousLinearMap.id ℂ A.Carrier) x = x
    ext p
    rfl
  map_comp g f x := by
    change mapEntries (g.linear.comp f.linear) x = mapEntries g.linear (mapEntries f.linear x)
    ext p
    rfl
  corner := cornerHom
  corner_entry := corner_entry_formula
  corner_isometry A := lp.isometry_single (E := fun _ : ℕ × ℕ => A.Carrier) (p := 1) (0,0)
  corner_natural f a := by
    change mapEntries f.linear ((cornerHom _).linear a) = (cornerHom _).linear (f.linear a)
    ext p
    rw [mapEntries_apply, corner_entry_formula, corner_entry_formula]
    split <;> simp
  flatten _ := flattenMatrix
  flatten_entry _ := flattenMatrix_apply
  flatten_mul := flatten_mul_obj
  flatten_natural := flatten_map

end MatrixStabilization118931

open MatrixStabilization118931

theorem OMA.solution : type_of% @OMA.S_mo_118931.main := ⟨stabilization⟩
