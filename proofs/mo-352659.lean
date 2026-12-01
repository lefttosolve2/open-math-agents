import OMAStatements.S_mo_352659
namespace GU352659
open Matrix

private inductive Four where
  | z | o | a | b
deriving DecidableEq
open Four

private instance : Fintype Four := ⟨{z,o,a,b}, by intro x; cases x <;> decide⟩

private instance : Zero Four := ⟨z⟩
private instance : One Four := ⟨o⟩
private instance : Add Four := ⟨fun x y => match x,y with
  | z,y => y | x,z => x
  | o,o | a,a | b,b => z
  | o,a | a,o => b | o,b | b,o => a | a,b | b,a => o⟩
private instance : Mul Four := ⟨fun x y => match x,y with
  | z,_ | _,z => z | o,y => y | x,o => x
  | a,a => b | b,b => a | a,b | b,a => o⟩
private instance : Neg Four := ⟨id⟩
private instance : Inv Four := ⟨fun x => match x with | a => b | b => a | x => x⟩
private instance : Field Four := Field.ofMinimalAxioms Four
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide) (by decide) (by decide) ⟨z,o,by decide⟩

private def swap : Four → Four
  | a => b | b => a | x => x

private def σ : Four ≃+* Four where
  toFun := swap
  invFun := swap
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide
  map_add' := by decide

private theorem sigInv : ∀ x, σ (σ x) = x := by decide
private theorem sigNontrivial : ∃ x, σ x ≠ x := ⟨a, by decide⟩

private abbrev Mat := Matrix (Fin 3) (Fin 3) Four
private abbrev Vec := Fin 3 → Four
private def gram : Mat := !![o,o,b;o,o,o;a,o,o]
private def shift : Mat := !![z,z,a;o,z,z;z,o,z]

private theorem gramDet : gram.det ≠ 0 := by rw [Matrix.det_fin_three]; decide
private theorem shiftDet : shift.det ≠ 0 := by rw [Matrix.det_fin_three]; decide
private theorem herm : ∀ i j, gram j i = σ (gram i j) := by decide

private theorem preserves : (shift.transpose * gram) * σ.toRingHom.mapMatrix shift = gram := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private noncomputable def g : GL (Fin 3) Four := GeneralLinearGroup.mkOfDetNeZero shift shiftDet
private noncomputable def H : Subgroup (GL (Fin 3) Four) := Subgroup.zpowers g
private theorem gMem : g ∈ H := Subgroup.mem_zpowers g

private theorem preservePowers : ∀ (k : ℕ),
    (((g^k).val.transpose * gram) * σ.toRingHom.mapMatrix (g^k).val) = gram := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    change (((g^k).val * shift).transpose * gram) * σ.toRingHom.mapMatrix ((g^k).val * shift) = gram
    rw [Matrix.transpose_mul, map_mul]
    calc
      _ = (shift.transpose * ((((g^k).val.transpose * gram) * σ.toRingHom.mapMatrix (g^k).val))) * σ.toRingHom.mapMatrix shift := by simp only [Matrix.mul_assoc]
      _ = gram := by rw [ih, preserves]

private theorem powersOnly (h : GL (Fin 3) Four) (hh : h ∈ H) : ∃ k : ℕ, g^k = h := by
  classical
  have : Finite (GL (Fin 3) Four) := Finite.of_injective Units.val Units.val_injective
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hh)
  exact ⟨i, hi⟩

private def krylov (x : Vec) : Mat := !![x 0,a*x 2,a*x 1;x 1,x 0,a*x 2;x 2,x 1,x 0]

private theorem kvDet (x : Vec) (hx : x ≠ 0) : (krylov x).det ≠ 0 := by
  have h : ∀ s t u : Four, s ≠ z ∨ t ≠ z ∨ u ≠ z →
      s*(s*s-a*u*t) - (a*u)*(t*s-a*u*u) + (a*t)*(t*t-s*u) ≠ (0 : Four) := by decide
  have hz : x 0 ≠ z ∨ x 1 ≠ z ∨ x 2 ≠ z := by
    by_contra! h
    apply hx
    funext i
    fin_cases i <;> first | exact h.1 | exact h.2.1 | exact h.2.2
  rw [Matrix.det_fin_three]
  convert h (x 0) (x 1) (x 2) hz using 1
  simp [krylov]
  ring

private theorem shiftVec (x : Vec) : shift *ᵥ x = ![a*x 2, x 0, x 1] := by
  ext i
  fin_cases i <;> simp [shift, Matrix.mulVec, dotProduct, Fin.sum_univ_three, show z=(0:Four) from rfl, show o=(1:Four) from rfl]

private theorem kvVec (x c : Vec) : krylov x *ᵥ c =
    c 0 • x + c 1 • (shift *ᵥ x) + c 2 • (shift *ᵥ (shift *ᵥ x)) := by
  rw [shiftVec x, shiftVec]
  ext i
  fin_cases i <;> simp [krylov, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, vecHead, vecTail] <;> ring

private theorem irred (W : Submodule Four Vec)
    (hW : ∀ h ∈ H, ∀ w ∈ W, Matrix.mulVec (h : Mat) w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hw : W = ⊥
  · exact Or.inl hw
  · right
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
    have hx1 : shift *ᵥ x ∈ W := hW g gMem x hx
    have hx2 : shift *ᵥ (shift *ᵥ x) ∈ W := hW g gMem _ hx1
    apply top_unique
    intro y _
    obtain ⟨c,hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
      ((krylov x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (kvDet x hne)))) y
    rw [← hc, kvVec]
    exact W.add_mem (W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hx1)) (W.smul_mem _ hx2)

private noncomputable def E (i : Fin 3) : Vec := Pi.basisFun Four (Fin 3) i
private noncomputable def L (i : Fin 3) : Submodule Four Vec := Submodule.span Four {E i}
private theorem eMem (i : Fin 3) : E i ∈ L i := Submodule.mem_span_singleton_self _
private theorem eApp (i j : Fin 3) : E i j = if j=i then 1 else 0 := by
  simp [E, Pi.single_apply]

private theorem eNonzero (i : Fin 3) : E i ≠ 0 := by
  intro h
  have h' := congrFun h i
  rw [eApp, if_pos rfl] at h'
  exact one_ne_zero h'

private theorem lNonzero (i : Fin 3) : L i ≠ ⊥ :=
  (L i).ne_bot_iff.mpr ⟨_,eMem i,eNonzero i⟩

private theorem lInternal : DirectSum.IsInternal L := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact (Pi.basisFun Four (Fin 3)).linearIndependent.iSupIndep_span_singleton
  · change (⨆ i, Submodule.span Four {E i}) = ⊤
    rw [Submodule.iSup_span, Set.iUnion_singleton_eq_range]
    exact (Pi.basisFun Four (Fin 3)).span_eq

private theorem gLine (i : Fin 3) : ∃ j, (L i).map (Matrix.mulVecLin (g : Mat)) = L j := by
  let j : Fin 3 := i+1
  let scalar : Four := if i = 2 then a else o
  have hsc : scalar ≠ 0 := by fin_cases i <;> decide
  refine ⟨j, ?_⟩
  have h : shift *ᵥ E i = scalar • E j := by
    rw [shiftVec]
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, eApp]
    fin_cases i <;> fin_cases v <;> decide
  change (Submodule.span Four {E i}).map (Matrix.mulVecLin shift) = Submodule.span Four {E j}
  rw [Submodule.map_span, Set.image_singleton]
  change Submodule.span Four {shift *ᵥ E i} = _
  rw [h]
  exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hsc) _

private theorem permPowers (k : ℕ) (i : Fin 3) : ∃ j,
    (L i).map (Matrix.mulVecLin ((g^k : GL (Fin 3) Four) : Mat)) = L j := by
  induction k generalizing i with
  | zero => exact ⟨i, by simp⟩
  | succ k ih =>
    obtain ⟨j,hj⟩ := gLine i
    obtain ⟨l,hl⟩ := ih j
    refine ⟨l,?_⟩
    rw [pow_succ]
    change (L i).map (Matrix.mulVecLin ((g^k).val * g.val)) = L l
    rw [Matrix.mulVecLin_mul, Submodule.map_comp, hj, hl]

private theorem formLine (i j : Fin 3) (t : Four) :
    OMA.S_mo_352659.form σ gram (t • E i) (E j) = t * gram i j := by
  unfold OMA.S_mo_352659.form
  simp only [Pi.smul_apply, smul_eq_mul, eApp]
  simp [Finset.sum_ite_eq', mul_ite]

private theorem diagOne (i : Fin 3) : gram i i = 1 := by fin_cases i <;> decide

private theorem lineND (i : Fin 3) (v : Vec) (hv : v ∈ L i)
    (hz : ∀ w ∈ L i, OMA.S_mo_352659.form σ gram v w = 0) : v=0 := by
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have h := hz (E i) (eMem i)
  rw [formLine, diagOne, mul_one] at h
  rw [h, zero_smul]

theorem negative : ¬ (type_of% @OMA.S_mo_352659.main) := by
  intro h
  have hu := h Four σ sigInv sigNontrivial 3 gram herm gramDet H
    (fun h hh => by obtain ⟨k,rfl⟩ := powersOnly h hh; exact preservePowers k)
    irred 3 L (by decide) lNonzero lInternal
    (fun h hh i => by obtain ⟨k,rfl⟩ := powersOnly h hh; exact permPowers k i)
    lineND 0 1 (by decide) (E 0) (eMem 0) (E 1) (eMem 1)
  have he : E 0 = (1 : Four) • E 0 := by simp
  conv at hu => lhs; arg 3; rw [he]
  rw [formLine, one_mul] at hu
  exact (show gram 0 1 ≠ 0 by decide) hu
end GU352659

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352659.main) := GU352659.negative
