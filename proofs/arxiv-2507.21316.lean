import OMAStatements.S_arxiv_2507_21316

namespace OMA.S_arxiv_2507_21316

noncomputable section

/-! Evaluating a cleared-denominator lift in the rational quaternion
algebra gives a scaled idempotent whose i-coordinate vanishes. -/

abbrev Q := QuaternionAlgebra ℚ (-3) 0 (-1)
def qr : Q := ⟨-1/2, 1/2, 0, 0⟩
def qs : Q := ⟨0, 0, 1, 0⟩

def qRepFun (g : G) : Q := qr ^ g.fst.val * qs ^ g.snd.val

instance : DecidableEq Q := fun x y =>
  decidable_of_iff (x.re = y.re ∧ x.imI = y.imI ∧ x.imJ = y.imJ ∧ x.imK = y.imK)
    ⟨fun ⟨a,b,c,d⟩ => QuaternionAlgebra.ext a b c d, fun h => by subst y; exact ⟨rfl,rfl,rfl,rfl⟩⟩

set_option maxHeartbeats 4000000 in
def qRep : G →* Q where
  toFun := qRepFun
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def qEval : MonoidAlgebra ℤ G →ₐ[ℤ] Q := MonoidAlgebra.lift ℤ Q G qRep

def weight (g : G) : ℤ :=
  if g.snd.val % 2 = 1 then 0 else
    (if g.snd.val = 0 then 1 else -1) * (if g.fst.val = 1 then 1 else if g.fst.val = 2 then -1 else 0)

lemma coord_weight (g : G) : 2 * (qRep g).imI = (weight g : ℚ) := by
  change 2 * (qRepFun g).imI = (weight g : ℚ)
  revert g
  decide +kernel

def detect : MonoidAlgebra (ZMod 2) G →ₗ[ZMod 2] ZMod 2 :=
  (Finsupp.lsum (ZMod 2) (fun g => (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2).smulRight (weight g : ZMod 2))).comp (MonoidAlgebra.coeffLinearEquiv _).toLinearMap

def integralCoord : MonoidAlgebra ℤ G →ₗ[ℤ] ℤ :=
  (Finsupp.lsum ℤ (fun g => (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (weight g))).comp (MonoidAlgebra.coeffLinearEquiv _).toLinearMap

lemma coord_eval (a : MonoidAlgebra ℤ G) :
    2 * (qEval a).imI = (integralCoord a : ℚ) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
      simpa [qEval, integralCoord, MonoidAlgebra.of, MonoidAlgebra.lift_single] using coord_weight g
  | smul n a ha =>
      rw [map_smul, map_smul, ← Int.cast_smul_eq_zsmul ℚ, zsmul_eq_mul]
      rw [QuaternionAlgebra.imI_smul, smul_eq_mul, Int.cast_mul, ← ha]
      push_cast
      ring
  | add a b ha hb =>
      simp only [map_add, QuaternionAlgebra.imI_add, Int.cast_add]
      rw [mul_add, ha, hb]

lemma detect_red (a : MonoidAlgebra ℤ G) :
    detect (red a) = (integralCoord a : ZMod 2) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => simp [red, detect, integralCoord, MonoidAlgebra.of, MonoidAlgebra.mapRingHom_single]
  | smul n a ha =>
      rw [map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, ha]
      norm_cast
  | add a b ha hb => simp [ha, hb]

lemma imI_of_scaled_idempotent (x : Q) (k : ℚ) (h : x*x = k • x) :
    x.imI = 0 := by
  by_contra hb
  have hI := congrArg QuaternionAlgebra.imI h
  simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imI_smul, smul_eq_mul] at hI
  have hfac : (2*x.re-k)*x.imI = 0 := by nlinarith
  have hx : 2*x.re = k := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hb)
  have hre := congrArg QuaternionAlgebra.re h
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_smul, smul_eq_mul] at hre
  have hn : 0 < x.imI ^ 2 := sq_pos_of_ne_zero hb
  nlinarith [sq_nonneg x.re, sq_nonneg x.imJ, sq_nonneg x.imK, congrArg (· * x.re) hx]

def e : A :=
  MonoidAlgebra.single ⟨0,0⟩ 1 + MonoidAlgebra.single ⟨1,0⟩ 1 +
  MonoidAlgebra.single ⟨1,1⟩ 1 + MonoidAlgebra.single ⟨2,1⟩ 1 +
  MonoidAlgebra.single ⟨1,2⟩ 1 + MonoidAlgebra.single ⟨2,2⟩ 1


set_option maxHeartbeats 4000000 in
lemma e_idem : e*e = e := by
  ext g
  obtain ⟨i,j⟩ := g
  fin_cases i <;> fin_cases j <;>
    simp only [e, add_mul, mul_add, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.single_apply] <;> decide +kernel

lemma detect_single (g : G) : detect (MonoidAlgebra.single g 1) = (weight g : F) := by
  change (Finsupp.lsum F (fun h => (LinearMap.id : F →ₗ[F] F).smulRight (weight h : F))) _ = _
  change (Finsupp.lsum F (fun h => (LinearMap.id : F →ₗ[F] F).smulRight (weight h : F)))
    (MonoidAlgebra.single g (1:F)).coeff = _
  simp

lemma e_detect : detect e = 1 := by
  simp only [e, map_add, detect_single]
  decide +kernel

lemma e_not_lift : ¬ ∃ (a : MonoidAlgebra ℤ G) (k : ℤ),
    (k : F) = 1 ∧ a*a = k • a ∧ red a = e := by
  rintro ⟨a,k,_,ha,he⟩
  have hq : qEval a * qEval a = (k : ℚ) • qEval a := by
    rw [Int.cast_smul_eq_zsmul ℚ, ← map_smul, ← map_mul, ha]
  have hz := coord_eval a
  rw [imI_of_scaled_idempotent _ _ hq, mul_zero] at hz
  have h0 : integralCoord a = 0 := by exact_mod_cast hz.symm
  have h := detect_red a
  simp [he, h0, e_detect] at h

/-! On the range of r-1, the operator r satisfies X² + X + 1.
That range is a vector space over the four-element field. -/

open Polynomial

def p : F[X] := X^2 + (X + 1)

lemma pDegree : p.natDegree = 2 := by
  unfold p
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow, ← C_1, natDegree_X_add_C]
  decide

lemma pMonic : p.Monic := by
  apply monic_X_pow_add
  rw [← C_1, degree_X_add_C]
  decide

lemma pIrr : Irreducible p := by
  rw [pMonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [pDegree]) (by rw [pDegree]; decide)]
  apply Multiset.eq_zero_of_forall_notMem
  intro a ha
  have he := (mem_roots (pMonic.ne_zero)).mp ha
  simp only [IsRoot, p, eval_add, eval_pow, eval_X, eval_one] at he
  fin_cases a <;> revert he <;> decide +kernel

local instance : Fact (Irreducible p) := ⟨pIrr⟩

abbrev K := AdjoinRoot p

lemma even_finrank_of_q {V : Type} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (hT : T^2 + (T + 1) = 0) :
    2 ∣ Module.finrank F V := by
  have hp : aeval T p = 0 := by simpa [p] using hT
  let lift : K →+* Module.End F V :=
    Ideal.Quotient.lift (Ideal.span {p}) (aeval T).toRingHom (by
      intro g hg
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hg
      simp [hp])
  letI : Module K V := Module.compHom V lift
  letI : IsScalarTower F K V := IsScalarTower.of_algebraMap_smul (by
    intro c x
    change lift (Ideal.Quotient.mk _ (C c)) x = c • x
    change (aeval T (C c) : Module.End F V) x = c • x
    simp)
  have hk : Module.finrank F K = 2 := by
    exact (AdjoinRoot.powerBasis pMonic.ne_zero).finrank.trans (by simpa using pDegree)
  refine ⟨Module.finrank K V, ?_⟩
  exact (Module.finrank_mul_finrank F K V).symm.trans (congrArg (· * Module.finrank K V) hk)

lemma species_even {V : Type} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (hT : T ^ 3 = 1) : 2 ∣ (species T).2 := by
  let W := (T - 1).range
  have hstable : ∀ v ∈ W, T v ∈ W := by
    rintro v ⟨x, rfl⟩
    exact ⟨T x, by simp [map_sub]⟩
  let U : Module.End F W := T.restrict hstable
  suffices hq : U ^ 2 + (U + 1) = 0 from even_finrank_of_q U hq
  ext x
  change T (T x.val) + (T x.val + x.val) = 0
  obtain ⟨y, hy⟩ := x.property
  have hy' : x.val = T y - y := hy.symm
  have h3 : T (T (T y)) = y := by
    have hh := congrArg (fun f : Module.End F V => f y) hT
    simpa [pow_succ, Module.End.mul_apply] using hh
  simp only [hy', map_sub, h3]
  abel

/-! The integral trivial representation and the integral representation
on the third cyclotomic lattice generate all possible modular classes. -/

def trivial : G →* Matrix (Fin 1) (Fin 1) ℤ := 1

def stdR : Matrix (Fin 2) (Fin 2) ℤ := !![0,-1;1,-1]
def stdS : Matrix (Fin 2) (Fin 2) ℤ := !![1,-1;0,-1]
def stdFun (g : G) : Matrix (Fin 2) (Fin 2) ℤ := stdR ^ g.fst.val * stdS ^ g.snd.val

set_option maxHeartbeats 4000000 in
def std : G →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := stdFun
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

lemma trivial_class : integralClass trivial = (1,0) := by
  change species (Matrix.toLin' ((1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.castRingHom F))) = _
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  have h : Matrix.toLin' (1 : Matrix (Fin 1) (Fin 1) F) = 1 := by
    ext x k
    simp
  rw [h, species, sub_self]
  have hk : (0 : Module.End F (Fin 1 → F)).ker = ⊤ := by ext; simp
  simp
  calc
    _ = Module.finrank F (⊤ : Submodule F (Fin 1 → F)) :=
      congrArg (fun S : Submodule F (Fin 1 → F) => Module.finrank F S) hk
    _ = Module.finrank F (Fin 1 → F) := finrank_top F (Fin 1 → F)
    _ = 1 := Module.finrank_fin_fun F

lemma std_class : integralClass std = (0,2) := by
  let X : Module.End F (Fin 2 → F) := Matrix.toLin' ((std r).map (Int.castRingHom F))
  have hmat : (std r).map (Int.castRingHom F) = !![(0:F),1;1,1] := by decide +kernel
  have hinj : Function.Injective (X - (1 : Module.End F (Fin 2 → F))) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hfinite : ∀ x : Fin 2 → F, (!![(0:F),1;1,1]).mulVec x - x = 0 → x = 0 := by
      decide +kernel
    apply hfinite
    change Matrix.toLin' ((std r).map (Int.castRingHom F)) x - x = 0 at hx
    rwa [hmat, Matrix.toLin'_apply] at hx
  change species X = (0,2)
  have hk := LinearMap.ker_eq_bot.mpr hinj
  have he := LinearMap.finrank_range_add_finrank_ker (X - 1)
  rw [hk, finrank_bot, add_zero, Module.finrank_fin_fun] at he
  simp [species, hk, he]

lemma positive_classes : projectiveClassCondition := by
  intro n ρ _
  have hr : r ^ 3 = 1 := by decide +kernel
  have hT : (ρ r) ^ 3 = 1 := by rw [← map_pow, hr, map_one]
  obtain ⟨b, hb⟩ := species_even (ρ r) hT
  have ht : (1,0) ∈ positiveImage := AddSubmonoid.subset_closure ⟨1, trivial, trivial_class⟩
  have hs : (0,2) ∈ positiveImage := AddSubmonoid.subset_closure ⟨2, std, std_class⟩
  have hm := positiveImage.add_mem
    (positiveImage.nsmul_mem ht (species (ρ r)).1)
    (positiveImage.nsmul_mem hs b)
  convert hm using 1
  exact Prod.ext (by simp) (by simpa [mul_comm] using hb)

end

end OMA.S_arxiv_2507_21316

open OMA.S_arxiv_2507_21316 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_21316.main) :=
  fun h => e_not_lift (h.mpr positive_classes e e_idem)
