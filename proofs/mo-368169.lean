import OMAStatements.S_mo_368169

open OMA.S_mo_368169

open scoped BigOperators

namespace PluckerProof

variable {F : Type*} [Field F] {n k : ℕ}

noncomputable def rows (r : Fin k → Fin n) (A : Matrix (Fin n) (Fin k) F) :
    Matrix (Fin k) (Fin k) F := Matrix.of (fun i j => A (r i) j)

def restrictRows (r : Fin k → Fin n) : (Fin n → F) →ₗ[F] (Fin k → F) where
  toFun x := x ∘ r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def rowForm (r : Fin k → Fin n) : (⋀[F]^k (Fin n → F)) →ₗ[F] F :=
  exteriorPower.alternatingMapLinearEquiv
    (Matrix.detRowAlternating.compLinearMap (restrictRows r))

noncomputable def wedge (A : Matrix (Fin n) (Fin k) F) : ⋀[F]^k (Fin n → F) :=
  exteriorPower.ιMulti F k A.col

lemma rowForm_wedge (r : Fin k → Fin n) (A : Matrix (Fin n) (Fin k) F) :
    rowForm r (wedge A) = (rows r A).det := by
  unfold rowForm wedge
  have h := (exteriorPower.alternatingMapLinearEquiv (R := F) (n := k)).symm_apply_apply
    (Matrix.detRowAlternating.compLinearMap (restrictRows r))
  have he := DFunLike.congr_fun h A.col
  change (exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating.compLinearMap
    (restrictRows r))) (exteriorPower.ιMulti F k A.col) = (rows r A).transpose.det at he
  rw [he]
  exact Matrix.det_transpose _

noncomputable def rowIndex (s : Set.powersetCard (Fin n) k) : Fin k → Fin n :=
  s.val.orderEmbOfFin s.property

lemma extBasis (s : Set.powersetCard (Fin n) k) :
    (Pi.basisFun F (Fin n)).exteriorPower k s =
      exteriorPower.ιMulti F k (fun j => Pi.basisFun F (Fin n) (rowIndex s j)) := by
  rw [Module.Basis.exteriorPower, Module.Basis.mk_apply]
  rfl

lemma wedge_mem (A : Frames F n k) : wedge A.val ∈ (plucker (columnSpace A)).submodule := by
  unfold plucker
  rw [Projectivization.submodule_mk'']
  let v : Fin k → (columnSpace A).val := fun j =>
    ⟨A.val.col j, Submodule.subset_span (Set.mem_range_self j)⟩
  exact ⟨exteriorPower.ιMulti F k v, exteriorPower.map_apply_ιMulti _ _⟩

lemma homogeneous_scale {ι : Type*} (p : MvPolynomial ι F) {d : ℕ}
    (h : p.IsHomogeneous d) (c : F) (x : ι → F) :
    MvPolynomial.eval (c • x) p = c ^ d * MvPolynomial.eval x p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : (∑ i ∈ m.support, m i) = d := by
    simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using h (MvPolynomial.mem_support_iff.mp hm)
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring
lemma rowIndex_range (s : Set.powersetCard (Fin n) k) :
    Set.range (rowIndex s) = (s.val : Set (Fin n)) :=
  Finset.range_orderEmbOfFin _ _

lemma coord_eq (s : Set.powersetCard (Fin n) k) (v : ⋀[F]^k (Fin n → F)) :
    wedgeCoordinates v s = rowForm (rowIndex s) v := by
  classical
  let b := (Pi.basisFun F (Fin n)).exteriorPower k
  change b.coord s v = _
  suffices hh : b.coord s = rowForm (rowIndex s) by rw [hh]
  apply b.ext
  intro t
  change b.coord s (b t) = rowForm (rowIndex s) (b t)
  rw [Module.Basis.coord_apply, Module.Basis.repr_self]
  change _ = rowForm (rowIndex s) ((Pi.basisFun F (Fin n)).exteriorPower k t)
  rw [extBasis]
  let A : Matrix (Fin n) (Fin k) F := Matrix.of (fun i j => Pi.basisFun F (Fin n) (rowIndex t j) i)
  change _ = rowForm (rowIndex s) (wedge A)
  rw [rowForm_wedge]
  by_cases h : s = t
  · subst t
    have hh : rows (rowIndex s) A = 1 := by
      ext i j
      simp [rows, A, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm,
        (s.val.orderEmbOfFin s.property).injective.eq_iff, rowIndex]
    simp [hh]
  · have hs : ¬ s.val ⊆ t.val := by
      intro hh
      apply h
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hh (by rw [s.property, t.property]))
    have hs' : ∃ i, i ∈ s.val ∧ i ∉ t.val := by
      by_contra! hh
      exact hs (fun i hi => hh i hi)
    obtain ⟨i, hi, hit⟩ := hs'
    have hi' : i ∈ Set.range (rowIndex s) := by rw [rowIndex_range]; exact hi
    obtain ⟨a, rfl⟩ := hi'
    have hzero : ∀ j, rows (rowIndex s) A a j = 0 := by
      intro j
      have hh : rowIndex t j ≠ rowIndex s a := by
        intro he
        apply hit
        rw [← he]
        have hj := Set.mem_range_self (f := rowIndex t) j
        rwa [rowIndex_range] at hj
      simp [rows, A, Pi.basisFun_apply, Pi.single_apply, hh, Ne.symm hh]
    rw [Matrix.det_eq_zero_of_row_eq_zero a hzero]
    simp [h, Ne.symm h]

lemma basis_wedge_ne {V : Type*} [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin k) F V) : exteriorPower.ιMulti F k b ≠ 0 := by
  classical
  intro h
  have hm := congrArg (exteriorPower.map k b.equivFun.toLinearMap) h
  rw [exteriorPower.map_apply_ιMulti, map_zero] at hm
  have hb : (⇑b.equivFun.toLinearMap ∘ ⇑b) =
      (1 : Matrix (Fin k) (Fin k) F).col := by
    funext j i
    simp [Module.Basis.equivFun_apply, Matrix.one_apply, Matrix.col, eq_comm]
  rw [hb, ← wedge] at hm
  have hr := congrArg (rowForm id) hm
  rw [rowForm_wedge, map_zero] at hr
  have hrows : rows id (1 : Matrix (Fin k) (Fin k) F) = 1 := rfl
  rw [hrows, Matrix.det_one] at hr
  exact one_ne_zero hr

lemma wedge_ne (A : Frames F n k) : wedge A.val ≠ 0 := by
  classical
  have hi : LinearIndependent F A.val.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    exact A.property.symm.trans A.val.rank_eq_finrank_span_cols
  let v : Fin k → (columnSpace A).val := fun j =>
    ⟨A.val.col j, Submodule.subset_span (Set.mem_range_self j)⟩
  have hv : LinearIndependent F v := hi.of_comp (columnSpace A).val.subtype
  have hs : ⊤ ≤ Submodule.span F (Set.range v) := by
    let W := (columnSpace A).val
    have hmap : (Submodule.span F (Set.range v)).map W.subtype = W := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    intro x _
    have hx : (x : Fin n → F) ∈ (Submodule.span F (Set.range v)).map W.subtype :=
      hmap.symm ▸ x.property
    obtain ⟨y, hy, he⟩ := hx
    have he' : y = x := Subtype.ext he
    exact he' ▸ hy
  let b := Module.Basis.mk hv hs
  have hb : (⇑b : Fin k → (columnSpace A).val) = v := Module.Basis.mk_apply hv hs |> fun h => funext h
  have hw : exteriorPower.map k (columnSpace A).val.subtype (exteriorPower.ιMulti F k b) =
      wedge A.val := by
    rw [exteriorPower.map_apply_ιMulti, hb]
    rfl
  rw [← hw]
  simpa only [map_zero] using
    (exteriorPower.map_injective_field (columnSpace A).val.subtype_injective).ne (basis_wedge_ne b)

lemma wedge_scalar (A : Frames F n k) :
    ∃ c : F, c ≠ 0 ∧ wedge A.val = c • (plucker (columnSpace A)).rep := by
  have hm := wedge_mem A
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, ?_, hc.symm⟩
  intro h
  exact wedge_ne A (by simpa [h] using hc.symm)

lemma surj : Function.Surjective (@columnSpace F _ n k) := by
  intro W
  classical
  let b := Module.finBasisOfFinrankEq F W.val W.property
  let A : Matrix (Fin n) (Fin k) F := Matrix.of (fun i j => (b j : Fin n → F) i)
  have he : Submodule.span F (Set.range A.col) = W.val := by
    change Submodule.span F (Set.range (W.val.subtype ∘ b)) = W.val
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact ⟨⟨A, by rw [Matrix.rank_eq_finrank_span_cols, he, W.property]⟩, Subtype.ext he⟩
lemma det_update_one (r : Fin k → F) (j : Fin k) :
    ((1 : Matrix (Fin k) (Fin k) F).updateRow j r).det = r j := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, Equiv.Perm.one_apply, one_mul]
    change (∏ i, (1 : Matrix (Fin k) (Fin k) F).updateRow j r i i) = _
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hi
      simp [Matrix.updateRow_ne, hi]
    · simp
  · intro σ _ hσ
    have hex : ∃ i, i ≠ j ∧ σ i ≠ i := by
      by_contra! h
      apply hσ
      apply Equiv.ext
      intro i
      change σ i = i
      by_cases hi : i = j
      · subst i
        by_contra hj
        have hfix := h (σ j) hj
        exact hj (σ.injective hfix)
      · exact h i hi
    obtain ⟨i, hij, hi⟩ := hex
    have hp : (∏ l, ((1 : Matrix (Fin k) (Fin k) F).updateRow j r).transpose (σ l) l) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Matrix.updateRow_ne, hij, Matrix.one_apply, hi, Ne.symm hi]
    rw [hp, mul_zero]
  · simp

lemma span_mul_le (A : Matrix (Fin n) (Fin k) F) (D : Matrix (Fin k) (Fin k) F) :
    Submodule.span F (Set.range (A * D).col) ≤ Submodule.span F (Set.range A.col) := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have he : (A * D).col j = ∑ i, D i j • A.col i := by
    funext l
    simp [Matrix.col, Matrix.mul_apply, mul_comm]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i)))

lemma rows_mul (r : Fin k → Fin n) (A : Matrix (Fin n) (Fin k) F)
    (D : Matrix (Fin k) (Fin k) F) : rows r (A * D) = rows r A * D := rfl

lemma normalize (A : Frames F n k) (r : Fin k → Fin n) (h : (rows r A.val).det ≠ 0) :
    ∃ B : Frames F n k, columnSpace B = columnSpace A ∧ ∀ i j,
      B.val i j = (rows (Function.update r j i) A.val).det / (rows r A.val).det := by
  classical
  let M := rows r A.val
  let B := A.val * M⁻¹
  have hm : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  have hB : B * M = A.val := by
    change A.val * M⁻¹ * M = A.val
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hm, Matrix.mul_one]
  have hass : Submodule.span F (Set.range B.col) = Submodule.span F (Set.range A.val.col) := by
    apply le_antisymm (span_mul_le _ _)
    simpa only [hB] using span_mul_le B M
  refine ⟨⟨B, by rw [Matrix.rank_eq_finrank_span_cols, hass, ← Matrix.rank_eq_finrank_span_cols]
                 exact A.property⟩, Subtype.ext hass, ?_⟩
  intro i j
  have hR : rows (Function.update r j i) A.val = M.updateRow j (A.val i) := by
    ext a b
    by_cases ha : a = j
    · subst a
      simp [rows]
    · simp [rows, M, ha, Matrix.updateRow_ne]
  have hmul : (M.updateRow j (A.val i)) * M⁻¹ = (1 : Matrix (Fin k) (Fin k) F).updateRow j (B i) := by
    rw [Matrix.updateRow_mul, Matrix.mul_nonsing_inv _ hm]
    rfl
  have hd := congrArg Matrix.det hmul
  rw [Matrix.det_mul, det_update_one] at hd
  have hd' := congrArg Matrix.det (Matrix.mul_nonsing_inv M hm)
  rw [Matrix.det_mul, Matrix.det_one] at hd'
  change B i j = _ / M.det
  rw [hR, eq_div_iff hm.ne_zero, ← hd]
  linear_combination (M.updateRow j (A.val i)).det * hd'
open MvPolynomial

noncomputable def minorPolynomial (r : Fin k → Fin n) : MvPolynomial (Fin n × Fin k) F :=
  (Matrix.of (fun i j => X (r i, j))).det

lemma eval_minor (A : Matrix (Fin n) (Fin k) F) (r : Fin k → Fin n) :
    eval (fun i => A i.1 i.2) (minorPolynomial r) = (rows r A).det := by
  classical
  unfold minorPolynomial
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [rows]

lemma eval_substitution {ι κ : Type*} (x : κ → F) (g : ι → MvPolynomial κ F)
    (p : MvPolynomial ι F) :
    eval x (eval₂ C g p) = eval (fun i => eval x (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma homogenize_ratios {ι κ : Type*} (D : MvPolynomial κ F) (g : ι → MvPolynomial κ F)
    (hD : D.IsHomogeneous 1) (hg : ∀ i, (g i).IsHomogeneous 1) (p : MvPolynomial ι F) :
    ∃ (H : MvPolynomial κ F) (d : ℕ), H.IsHomogeneous d ∧
      ∀ x : κ → F, eval x D ≠ 0 →
        eval x H = (eval x D) ^ d * eval (fun i => eval x (g i) / eval x D) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, isHomogeneous_C _ _, by simp⟩
  | add p q hp hq =>
    obtain ⟨P, a, hP, hp⟩ := hp
    obtain ⟨Q, b, hQ, hq⟩ := hq
    have h₁ : (P * D ^ b).IsHomogeneous (a + b) := by simpa using hP.mul (hD.pow b)
    have h₂ : (Q * D ^ a).IsHomogeneous (a + b) := by
      simpa [Nat.add_comm] using hQ.mul (hD.pow a)
    refine ⟨P * D ^ b + Q * D ^ a, a + b, h₁.add h₂, ?_⟩
    intro x hx
    simp [hp x hx, hq x hx, pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨P, a, hP, hp⟩ := hp
    refine ⟨P * g i, a + 1, hP.mul (hg i), ?_⟩
    intro x hx
    simp [hp x hx, pow_succ]
    field_simp <;> ring

noncomputable def linearPolynomial (l : (⋀[F]^k (Fin n → F)) →ₗ[F] F) :
    MvPolynomial (Set.powersetCard (Fin n) k) F := by
  classical
  exact ∑ s, C (l ((Pi.basisFun F (Fin n)).exteriorPower k s)) * X s

lemma linearPolynomial_hom (l : (⋀[F]^k (Fin n → F)) →ₗ[F] F) :
    (linearPolynomial l).IsHomogeneous 1 := by
  classical
  unfold linearPolynomial
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)

lemma eval_linearPolynomial (l : (⋀[F]^k (Fin n → F)) →ₗ[F] F)
    (v : ⋀[F]^k (Fin n → F)) :
    eval (wedgeCoordinates v) (linearPolynomial l) = l v := by
  classical
  let b := (Pi.basisFun F (Fin n)).exteriorPower k
  unfold linearPolynomial
  simp only [map_sum, map_mul, eval_C, eval_X]
  have hv : (∑ s, wedgeCoordinates v s • b s) = v := b.sum_repr v
  conv_rhs => rw [← hv, map_sum]
  simp [mul_comm, b]

noncomputable def chartMatrix (r : Fin k → Fin n) (W : Grassmannian F n k) :
    Matrix (Fin n) (Fin k) F := by
  classical
  exact Matrix.of (fun i j =>
    rowForm (Function.update r j i) (plucker W).rep / rowForm r (plucker W).rep)

lemma chart_frame (r : Fin k → Fin n) (W : Grassmannian F n k)
    (hr : rowForm r (plucker W).rep ≠ 0) :
    ∃ B : Frames F n k, columnSpace B = W ∧ B.val = chartMatrix r W := by
  classical
  obtain ⟨A, rfl⟩ := surj W
  obtain ⟨c, hc, hcw⟩ := wedge_scalar A
  have hm (r' : Fin k → Fin n) :
      (rows r' A.val).det = c * rowForm r' (plucker (columnSpace A)).rep := by
    rw [← rowForm_wedge, hcw, map_smul, smul_eq_mul]
  obtain ⟨B, hB, hval⟩ := normalize A r (by rw [hm]; exact mul_ne_zero hc hr)
  refine ⟨B, hB, ?_⟩
  ext i j
  rw [hval, hm, hm]
  change _ = _ / rowForm r (plucker (columnSpace A)).rep
  exact mul_div_mul_left _ _ hc
lemma projective_basic (p : MvPolynomial (Set.powersetCard (Fin n) k) F)
    (d : ℕ) (hp : p.IsHomogeneous d) :
    @IsOpen (Grassmannian F n k)
      (TopologicalSpace.induced plucker (projectiveZariski F n k))
      {W | eval (wedgeCoordinates (plucker W).rep) p ≠ 0} := by
  letI : TopologicalSpace (Projectivization F (⋀[F]^k (Fin n → F))) := projectiveZariski F n k
  rw [isOpen_induced_iff]
  exact ⟨_, TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, d, hp, rfl⟩, rfl⟩

lemma forward_basic (p : MvPolynomial (Set.powersetCard (Fin n) k) F)
    (d : ℕ) (hp : p.IsHomogeneous d) :
    @IsOpen (Frames F n k) (framesZariski F n k)
      {A | eval (wedgeCoordinates (plucker (columnSpace A)).rep) p ≠ 0} := by
  let q : MvPolynomial (Fin n × Fin k) F :=
    eval₂ C (fun s => minorPolynomial (rowIndex s)) p
  have he (A : Matrix (Fin n) (Fin k) F) :
      eval (fun i => A i.1 i.2) q = eval (wedgeCoordinates (wedge A)) p := by
    unfold q
    rw [eval_substitution]
    congr 2
    funext s
    rw [eval_minor, coord_eq, rowForm_wedge]
  letI : TopologicalSpace (Matrix (Fin n) (Fin k) F) := matrixZariski F n k
  rw [isOpen_induced_iff]
  refine ⟨{A | eval (fun i => A i.1 i.2) q ≠ 0},
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨q, rfl⟩, ?_⟩
  ext A
  change (eval (fun i => A.val i.1 i.2) q ≠ 0) ↔ _
  rw [he]
  obtain ⟨c, hc, hw⟩ := wedge_scalar A
  have hcoord : wedgeCoordinates (wedge A.val) =
      c • wedgeCoordinates (plucker (columnSpace A)).rep := by
    rw [hw]
    exact ((Pi.basisFun F (Fin n)).exteriorPower k).equivFun.map_smul c _
  rw [hcoord, homogeneous_scale p hp]
  simp [hc]

lemma forward (S : Set (Projectivization F (⋀[F]^k (Fin n → F))))
    (hS : @IsOpen _ (projectiveZariski F n k) S) :
    @IsOpen (Frames F n k) (framesZariski F n k) ((plucker ∘ columnSpace) ⁻¹' S) := by
  letI : TopologicalSpace (Frames F n k) := framesZariski F n k
  change TopologicalSpace.GenerateOpen _ S at hS
  induction hS with
  | basic S hS =>
    obtain ⟨p, d, hp, rfl⟩ := hS
    exact forward_basic p d hp
  | univ => simpa only [Set.preimage_univ] using (isOpen_univ : IsOpen (Set.univ : Set (Frames F n k)))
  | inter S T _ _ hS hT => exact hS.inter hT
  | sUnion S _ hS =>
    rw [Set.preimage_sUnion]
    exact isOpen_iUnion (fun U => isOpen_iUnion (fun hU => hS U hU))

lemma chart_open (r : Fin k → Fin n) (T : Set (Matrix (Fin n) (Fin k) F))
    (hT : @IsOpen _ (matrixZariski F n k) T) :
    @IsOpen (Grassmannian F n k)
      (TopologicalSpace.induced plucker (projectiveZariski F n k))
      {W | rowForm r (plucker W).rep ≠ 0 ∧ chartMatrix r W ∈ T} := by
  classical
  letI : TopologicalSpace (Grassmannian F n k) :=
    TopologicalSpace.induced plucker (projectiveZariski F n k)
  let D := linearPolynomial (rowForm (F := F) r)
  have hD (W : Grassmannian F n k) :
      eval (wedgeCoordinates (plucker W).rep) D = rowForm r (plucker W).rep :=
    eval_linearPolynomial _ _
  have hbase : IsOpen {W : Grassmannian F n k | rowForm r (plucker W).rep ≠ 0} := by
    simpa only [hD] using projective_basic D 1 (linearPolynomial_hom _)
  change TopologicalSpace.GenerateOpen _ T at hT
  induction hT with
  | basic T hT =>
    obtain ⟨p, rfl⟩ := hT
    let g : Fin n × Fin k → MvPolynomial (Set.powersetCard (Fin n) k) F :=
      fun ij => linearPolynomial (rowForm (Function.update r ij.2 ij.1))
    obtain ⟨H, d, hH, he⟩ := homogenize_ratios D g (linearPolynomial_hom _)
      (fun _ => linearPolynomial_hom _) p
    have he' (W : Grassmannian F n k) (hW : rowForm r (plucker W).rep ≠ 0) :
        eval (wedgeCoordinates (plucker W).rep) H =
          rowForm r (plucker W).rep ^ d *
            eval (fun ij => chartMatrix r W ij.1 ij.2) p := by
      rw [← hD W] at hW
      rw [he _ hW, hD]
      congr 3
      funext ij
      exact congrArg (fun x : F => x / rowForm r (plucker W).rep)
        (eval_linearPolynomial (rowForm (Function.update r ij.2 ij.1)) (plucker W).rep)
    convert hbase.inter (projective_basic H d hH) using 1
    ext W
    change (_ ∧ eval (fun ij => chartMatrix r W ij.1 ij.2) p ≠ 0) ↔
      (_ ∧ eval (wedgeCoordinates (plucker W).rep) H ≠ 0)
    by_cases hW : rowForm r (plucker W).rep = 0
    · simp [hW]
    · simp [hW, he' W hW]
  | univ => simpa using hbase
  | inter S T _ _ hS hT =>
    convert hS.inter hT using 1
    ext W
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    tauto
  | sUnion T _ hT =>
    convert isOpen_iUnion (fun U => isOpen_iUnion (fun hU => hT U hU)) using 1
    ext W
    simp only [Set.mem_setOf_eq, Set.mem_sUnion, Set.mem_iUnion]
    tauto

lemma some_chart (W : Grassmannian F n k) :
    ∃ r : Fin k → Fin n, rowForm r (plucker W).rep ≠ 0 := by
  classical
  by_contra! h
  have hz : wedgeCoordinates (plucker W).rep = wedgeCoordinates (0 : ⋀[F]^k (Fin n → F)) := by
    funext s
    rw [coord_eq, coord_eq, map_zero]
    exact h _
  exact (Projectivization.rep_nonzero _) (((Pi.basisFun F (Fin n)).exteriorPower k).equivFun.injective hz)

end PluckerProof

open PluckerProof

theorem OMA.solution : type_of% @OMA.S_mo_368169.main := by
  intro F _ _ _ n k _ _
  classical
  letI : TopologicalSpace (Matrix (Fin n) (Fin k) F) := matrixZariski F n k
  letI : TopologicalSpace (Projectivization F (⋀[F]^k (Fin n → F))) := projectiveZariski F n k
  apply TopologicalSpace.ext
  funext U
  apply propext
  change @IsOpen (Frames F n k) (framesZariski F n k) (columnSpace ⁻¹' U) ↔
    @IsOpen (Grassmannian F n k) (TopologicalSpace.induced plucker (projectiveZariski F n k)) U
  constructor
  · intro hU
    obtain ⟨T, hT, he⟩ := isOpen_induced_iff.mp hU
    letI : TopologicalSpace (Grassmannian F n k) :=
      TopologicalSpace.induced plucker (projectiveZariski F n k)
    have hcover : U = ⋃ r : Fin k → Fin n, {W | rowForm r (plucker W).rep ≠ 0 ∧ chartMatrix r W ∈ T} := by
      ext W
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      have hiff (r : Fin k → Fin n) (hr : rowForm r (plucker W).rep ≠ 0) :
          chartMatrix r W ∈ T ↔ W ∈ U := by
        obtain ⟨B, hB, hval⟩ := chart_frame r W hr
        rw [← hval, ← hB]
        exact Set.ext_iff.mp he B
      constructor
      · intro h
        obtain ⟨r, hr⟩ := some_chart W
        exact ⟨r, hr, (hiff r hr).mpr h⟩
      · rintro ⟨r, hr, h⟩
        exact (hiff r hr).mp h
    rw [hcover]
    exact isOpen_iUnion (fun r => chart_open r T hT)
  · intro hU
    obtain ⟨S, hS, rfl⟩ := isOpen_induced_iff.mp hU
    exact forward S hS
