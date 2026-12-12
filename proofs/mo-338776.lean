import OMAStatements.S_mo_338776
import Mathlib

open OMA.S_mo_338776 Matrix
open scoped BigOperators Matrix

namespace OMA.P_mo_338776

variable {F : Type*} [Field F] {n : Nat} {I : Type*} {H : HermitianField F}

lemma fs (m : Nat) (f : Nat → F) : finSum m f = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

lemma sf (f : Fin n → F) : finSumFin f = ∑ i, f i := by
  simp [finSumFin, fs]

@[simp] lemma mid : (matId : Mat F n) = (1 : Matrix (Fin n) (Fin n) F) := rfl
@[simp] lemma mm (A B : Mat F n) : matMul A B =
    Matrix.of A * Matrix.of B := by
  ext i j; exact sf _
@[simp] lemma mv (A : Mat F n) (v : Vec F n) :
    matVecMul A v = Matrix.of A *ᵥ v := by
  funext i; exact sf _
@[simp] lemma ms (c : F) (A : Mat F n) : matSmul c A = c • (A : Matrix (Fin n) (Fin n) F) := rfl

lemma iu (A : Mat F n) : IsInvertible A ↔ IsUnit (Matrix.of A) := by
  unfold IsInvertible
  simp only [mm, mid]
  exact ⟨fun ⟨B, h, k⟩ => ⟨⟨A, B, h, k⟩, rfl⟩,
    fun ⟨u, h⟩ => ⟨↑u⁻¹, h ▸ u.val_inv, h ▸ u.inv_val⟩⟩

def hs (H : HermitianField F) : StarRing F where
  star := H.conj
  star_involutive := H.conj_conj
  star_mul a b := by rw [H.conj_mul, mul_comm]
  star_add := H.conj_add

lemma schur (ρ : UnitaryRep H I n) (hi : IsIrreducible ρ) (he : HasEigenvalue F n)
    (M : Matrix (Fin n) (Fin n) F) (hc : ∀ g, M * (Matrix.of (ρ.rep g)) = (Matrix.of (ρ.rep g)) * M) :
    ∃ c : F, M = c • (1 : Matrix (Fin n) (Fin n) F) := by
  obtain ⟨c, v, ⟨i, hi'⟩, hv⟩ := he M
  let W : Vec F n → Prop := fun w => M *ᵥ w = c • w
  have hW : IsInvariantSubspace ρ W := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change M *ᵥ (0 : Vec F n) = c • (0 : Vec F n)
      rw [Matrix.mulVec_zero, smul_zero]
    · intro u w hu hw
      change M *ᵥ (u+w) = c • (u+w)
      rw [Matrix.mulVec_add, smul_add, show M *ᵥ u = c • u from hu, show M *ᵥ w = c • w from hw]
    · intro a w hw
      change M *ᵥ (a • w) = c • (a • w)
      rw [Matrix.mulVec_smul, show M *ᵥ w = c • w from hw, smul_comm]
    · intro g w hw
      dsimp [W]
      rw [mv, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec,
        show M *ᵥ w = c • w from hw, Matrix.mulVec_smul]
  refine ⟨c, Matrix.ext_of_mulVec_single fun j => ?_⟩
  have hv' : W v := (mv (fun i j => M i j) v).symm.trans hv
  have hw := (hi W hW).resolve_left (fun h => hi' (h v hv' i))
  simpa only [Matrix.smul_mulVec, Matrix.one_mulVec] using hw (Pi.single j 1)

lemma normsum {α : Type*} [Fintype α] (H : HermitianField F) (f : α → F)
    (h : ∑ i, H.conj (f i) * f i = 0) (a : α) : f a = 0 := by
  classical
  let e := Fintype.equivFin α
  let g : Nat → F := fun i => if hi : i < Fintype.card α then f (e.symm ⟨i, hi⟩) else 0
  have hg : finSum (Fintype.card α) (fun i => H.conj (g i) * g i) = 0 := by
    rw [fs]
    refine (Fintype.sum_equiv e.symm _ _ fun i => ?_).trans h
    simp [g, i.isLt]
  simpa [g, (e a).isLt] using H.sum_norm_sq_eq_zero _ g hg (e a) (e a).isLt

lemma gram (H : HermitianField F) (A : Matrix (Fin n) (Fin n) F) (hA : A ≠ 0) :
    letI := hs H
    trace (Aᴴ * A) ≠ 0 := by
  letI := hs H
  intro h
  apply hA
  ext i j
  apply normsum H (fun p : Fin n × Fin n => A p.2 p.1) _ (j, i)
  rw [Fintype.sum_prod_type]
  exact h

lemma traceConj (U T V : Matrix (Fin n) (Fin n) F) (h : V * U = 1) :
    trace (U * T * V) = trace T := by rw [trace_mul_comm, ← mul_assoc, h, one_mul]

lemma modulus (H : HermitianField F) (A U : Matrix (Fin n) (Fin n) F) (hA : A ≠ 0)
    (χ : F) (hU : IsUnitary H U) (h : A * U = χ • (U * A)) :
    letI := hs H
    H.conj χ * χ = 1 ∧ Uᴴ * (Aᴴ * A) = (Aᴴ * A) * Uᴴ := by
  letI := hs H
  have h1 : Uᴴ * U = 1 := (mm (matConjTranspose H U) U).symm.trans hU.1
  have h2 : U * Uᴴ = 1 := (mm U (matConjTranspose H U)).symm.trans hU.2
  have h3 : (A * U)ᴴ * (A * U) = (H.conj χ * χ) • (Aᴴ * A) := by
    rw [h, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc Uᴴ, h1, one_mul]
    rfl
  have ht := congrArg trace h3
  rw [Matrix.conjTranspose_mul, mul_assoc Uᴴ, ← mul_assoc Aᴴ A, ← mul_assoc Uᴴ, traceConj _ _ _ h2, trace_smul] at ht
  have hc : H.conj χ * χ = 1 := by
    change _ = _ * _ at ht
    exact mul_right_cancel₀ (gram H A hA) ((one_mul _).trans ht)
      |>.symm
  refine ⟨hc, ?_⟩
  rw [hc, one_smul, Matrix.conjTranspose_mul, mul_assoc Uᴴ, ← mul_assoc Aᴴ A, ← mul_assoc Uᴴ] at h3
  simpa [mul_assoc, h2] using congrArg (fun X => X * Uᴴ) h3

lemma same (ρ : UnitaryRep H I n) (hi : IsIrreducible ρ) (he : HasEigenvalue F n)
    (A B : Matrix (Fin n) (Fin n) F) (hA : IsUnit A) (hB : B ≠ 0)
    (h : ∀ g, ∃ χ : F, A * (Matrix.of (ρ.rep g)) = χ • (Matrix.of (ρ.rep g) * Matrix.of A) ∧
      B * (Matrix.of (ρ.rep g)) = χ • ((Matrix.of (ρ.rep g)) * B)) : ProjEq A B := by
  obtain ⟨a, rfl⟩ := hA
  have ha (g : I) : (↑a⁻¹ : Matrix (Fin n) (Fin n) F) * B * (Matrix.of (ρ.rep g)) =
      (Matrix.of (ρ.rep g)) * ((↑a⁻¹ : Matrix (Fin n) (Fin n) F) * B) := by
    obtain ⟨χ, hχ, hk⟩ := h g
    let U := Matrix.of (ρ.rep g)
    let V : Matrix (Fin n) (Fin n) F := ↑a⁻¹
    have hL : V * (↑a : Matrix (Fin n) (Fin n) F) = 1 := a.inv_val
    have hR : (↑a : Matrix (Fin n) (Fin n) F) * V = 1 := a.val_inv
    change (↑a : Matrix (Fin n) (Fin n) F) * U = χ • (U * (↑a : Matrix (Fin n) (Fin n) F)) at hχ
    have hx : U * V = χ • (V * U) := calc
      U * V = V * ((↑a : Matrix (Fin n) (Fin n) F) * U) * V := by
        rw [← mul_assoc V, hL, one_mul]
      _ = χ • (V * U) := by
        rw [hχ, Matrix.mul_smul, Matrix.smul_mul, mul_assoc V, mul_assoc U, hR, mul_one]
    rw [mul_assoc, hk, Matrix.mul_smul, ← mul_assoc, ← Matrix.smul_mul, ← hx, mul_assoc]
  obtain ⟨c, hc⟩ := schur ρ hi he _ ha
  have hB' : B = c • (↑a : Matrix (Fin n) (Fin n) F) := by
    simpa [Matrix.mul_smul, ← mul_assoc] using
      congrArg (fun X => (↑a : Matrix (Fin n) (Fin n) F) * X) hc
  exact ⟨c, fun h0 => hB (by simpa [h0] using hB'), hB'⟩

lemma comm_iff (A U : Mat F n) (x : F) :
    matMul A U = matSmul x (matMul U A) ↔
    Matrix.of A * Matrix.of U = x • (Matrix.of U * Matrix.of A) := by
  have hr : matSmul x (matMul U A) = x • (Matrix.of U * Matrix.of A) :=
    (ms _ _).trans (congrArg (fun M : Matrix (Fin n) (Fin n) F => x • M) (mm U A))
  exact ⟨fun h => (mm A U).symm.trans (h.trans hr), fun h => (mm A U).trans (h.trans hr.symm)⟩

lemma unitRep (ρ : UnitaryRep H I n) (g : I) : @IsUnit (Matrix (Fin n) (Fin n) F) _ ((Matrix.of (ρ.rep g))) :=
  (iu ((Matrix.of (ρ.rep g)))).mp ⟨_, (ρ.unitary g).2, (ρ.unitary g).1⟩

lemma multProd (A B U : Matrix (Fin n) (Fin n) F) (a b : F)
    (ha : A * U = a • (U * A)) (hb : B * U = b • (U * B)) :
    (A * B) * U = (a * b) • (U * (A * B)) := by
  rw [mul_assoc, hb, Matrix.mul_smul, ← mul_assoc, ha, Matrix.smul_mul, smul_smul, mul_assoc, mul_comm b]

lemma cc (A U : Matrix (Fin n) (Fin n) F) (hA : IsUnit A) (x : F)
    (h : A * U = x • (U * A)) (ht : trace U ≠ 0) : x = 1 := by
  obtain ⟨a, rfl⟩ := hA
  have hh : (↑a : Matrix (Fin n) (Fin n) F) * U * (↑a⁻¹ : Matrix (Fin n) (Fin n) F) = x • U := by
    simpa [Matrix.smul_mul, mul_assoc] using congrArg (fun X => X * (↑a⁻¹ : Matrix (Fin n) (Fin n) F)) h
  have hh' := congrArg trace hh
  rw [traceConj _ _ _ (show (↑a⁻¹ : Matrix (Fin n) (Fin n) F) * ↑a = 1 from a.inv_val), trace_smul] at hh'
  exact mul_right_cancel₀ ht (hh'.symm.trans (one_mul _).symm)

noncomputable def Hc : HermitianField ℂ where
  conj := star
  conj_zero := star_zero _
  conj_one := star_one _
  conj_add := star_add
  conj_neg := star_neg
  conj_mul := fun a b => (star_mul a b).trans (mul_comm _ _)
  conj_conj := star_star
  sum_norm_sq_eq_zero m f h i hi := by
    rw [fs] at h
    simp_rw [show ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) from
      fun z => (mul_comm _ _).trans (Complex.mul_conj z)] at h
    have hr : (∑ j : Fin m, Complex.normSq (f j)) = 0 := by
      exact Complex.ofReal_injective (by simpa only [Complex.ofReal_sum, Complex.ofReal_zero] using h)
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun (j : Fin m) (_ : j ∈ Finset.univ) => Complex.normSq_nonneg (f j))).mp hr ⟨i, hi⟩ (Finset.mem_univ _))

abbrev C2 := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def d (z : ℂ) : C2 := !![1, 0; 0, z]
noncomputable def r (a b : ℂ) : C2 := !![a, -b; b, a]

lemma irr2 (ρ : UnitaryRep Hc I 2) (g k : I) (z a b : ℂ)
    (hg : ρ.rep g = d z) (hk : ρ.rep k = r a b) (hz : 1 - z ≠ 0) (hb : b ≠ 0) :
    IsIrreducible ρ := by
  intro W hw
  by_cases h : ∀ v, W v → ∀ i, v i = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨v, hv, i, hi⟩ := h
  have lin (x y : ℂ) (u v : Vec ℂ 2) (hu : W u) (hv : W v) :
      W ![x*u 0+y*v 0, x*u 1+y*v 1] := by
    convert hw.2.1 _ _ (hw.2.2.1 x u hu) (hw.2.2.1 y v hv) using 1
    funext j; fin_cases j <;> rfl
  have proj (u : Vec ℂ 2) (hu : W u) : W ![u 0, 0] := by
    have hd := hw.2.2.2 g u hu
    rw [mv, hg] at hd
    change W (d z *ᵥ u) at hd
    convert lin (1 / (1-z)) (-z / (1-z)) _ _ hd hu using 1
    funext j
    fin_cases j <;> simp [d, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp <;> ring
  have rot (u : Vec ℂ 2) (hu : W u) : W ![a*u 0-b*u 1, b*u 0+a*u 1] := by
    have hr := hw.2.2.2 k u hu
    rw [mv, hk] at hr
    change W (r a b *ᵥ u) at hr
    convert hr using 1
    funext j; fin_cases j <;> simp [r, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  have scale (u : Vec ℂ 2) (hu : W u) (hn : u 0 ≠ 0) : W ![1, 0] := by
    simpa [inv_mul_cancel₀ hn] using lin (u 0)⁻¹ 0 _ _ (proj u hu) hw.1
  have e : W ![1, 0] := by
    by_cases hn : v 0 = 0
    · have hn' : v 1 ≠ 0 := by
        fin_cases i
        · exact False.elim (hi hn)
        · exact hi
      exact scale _ (rot v hv) (by simpa [hn] using mul_ne_zero hb hn')
    · exact scale v hv hn
  right
  intro u
  have h' : W ![a,b] := by simpa using rot _ e
  convert lin (u 0 - u 1 / b * a) (u 1 / b) _ _ e h' using 1
  funext j; fin_cases j <;> simp [div_mul_cancel₀ _ hb]

lemma unitC (A : C2) (h : Aᴴ * A = 1) (k : A * Aᴴ = 1) : IsUnitary Hc A := by
  have h' : Matrix.of (matConjTranspose Hc A) * Matrix.of A = matId := h
  have k' : Matrix.of A * Matrix.of (matConjTranspose Hc A) = matId := k
  exact ⟨(mm _ _).trans h', (mm _ _).trans k'⟩

noncomputable def pauli : Fin 4 → C2 :=
  ![d 1, d (-1), r 0 1, !![0,-1;-1,0]]

lemma pauliU (i : Fin 4) : IsUnitary Hc (pauli i) := by
  apply unitC <;> ext j k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [pauli, d, r, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

noncomputable def exV : UnitaryRep Hc (Fin 2) 2 where
  rep g := pauli (if g = 0 then 1 else 2)
  unitary g := pauliU _

lemma complexV :
    ∃ (F : Type) (_ : Field F) (H : HermitianField F) (ρ : UnitaryRep H (Fin 2) 2),
      IsIrreducible ρ ∧ ∃ M : Fin 4 → Mat F 2,
        (∀ k, IsUnitary H (M k) ∧ IsProjCentralizer ρ (M k)) ∧
        (∀ j k, j ≠ k → ¬ ProjEq (M j) (M k)) := by
  refine ⟨ℂ, inferInstance, Hc, exV, irr2 exV 0 1 (-1) 0 1 rfl rfl (by norm_num) (by norm_num),
    fun j => pauli j, ?_, ?_⟩
  · intro j
    refine ⟨pauliU j, ⟨_, (pauliU j).2, (pauliU j).1⟩, ?_⟩
    intro g
    let c : Fin 4 → Fin 2 → ℂ := ![![1,1], ![1,-1], ![-1,1], ![-1,-1]]
    refine ⟨c j g, (comm_iff _ _ _).mpr ?_⟩
    let U := pauli (if g = 0 then 1 else 2)
    change pauli j * U = c j g • (U * pauli j)
    ext a b
    fin_cases j <;> fin_cases g <;> fin_cases a <;> fin_cases b <;>
      norm_num [c, U, pauli, d, r, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_two, Matrix.cons_val_three]
  · intro j k hjk h
    obtain ⟨x, hx, h⟩ := h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    have h2 := congrFun (congrFun h 0) 1
    have h3 := congrFun (congrFun h 1) 0
    fin_cases j <;> fin_cases k <;>
      norm_num [pauli, d, r, matSmul] at * <;> grind

noncomputable def tm (g : Fin 4) : C2 :=
  if g = 0 then d Complex.I else r (3/5) (4/5)

noncomputable def exT : UnitaryRep Hc (Fin 4) 2 where
  rep := fun g => tm g
  unitary g := by
    apply unitC <;> by_cases hg : g = 0 <;>
      simp only [tm, if_pos, if_neg, hg, not_false_eq_true] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, d, r,
        Complex.star_def, Complex.conj_I, Complex.conj_ofNat, Complex.I_mul_I]

lemma complexTrivial :
    ∃ (F : Type) (_ : Field F) (H : HermitianField F) (ρ : UnitaryRep H (Fin 4) 2),
      IsIrreducible ρ ∧ ∀ A : Mat F 2, IsProjCentralizer ρ A → IsScalarMat A := by
  have hz : (1 : ℂ) - Complex.I ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    norm_num at hh
  refine ⟨ℂ, inferInstance, Hc, exT, irr2 exT 0 1 Complex.I (3/5) (4/5) rfl rfl hz (by norm_num), ?_⟩
  intro A hA
  have com (g : Fin 4) (ht : trace (Matrix.of (exT.rep g)) ≠ 0) :
      Matrix.of A * Matrix.of (exT.rep g) = Matrix.of (exT.rep g) * Matrix.of A := by
    obtain ⟨x,hx⟩ := hA.2 g
    have h := (comm_iff A _ x).mp hx
    simpa [cc _ _ ((iu _).mp hA.1) x h ht] using h
  have t0 : trace (d Complex.I) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num [trace, d, Fin.sum_univ_two] at hh
  have t1 : trace (r (3/5) (4/5)) ≠ 0 := by
    norm_num [trace, r, Fin.sum_univ_two]
  have h0 : Matrix.of A * d Complex.I = d Complex.I * Matrix.of A := com 0 t0
  have h1 : Matrix.of A * r (3/5) (4/5) = r (3/5) (4/5) * Matrix.of A := com 1 t1
  have h01 := congrArg (fun M : C2 => M 0 1) h0
  have h10 := congrArg (fun M : C2 => M 1 0) h0
  have hdiag := congrArg (fun M : C2 => M 0 1) h1
  simp [d, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have h01' : A 0 1 = 0 := (mul_eq_zero.mp (show (1 - Complex.I) * A 0 1 = 0 by linear_combination -h01)).resolve_left hz
  have h10' : A 1 0 = 0 := (mul_eq_zero.mp (show (1 - Complex.I) * A 1 0 = 0 by linear_combination h10)).resolve_left hz
  simp [r, Matrix.mul_apply, Fin.sum_univ_two, h01'] at hdiag
  have h11 : A 1 1 = A 0 0 := by linear_combination (-5/4 : ℂ) * hdiag
  have heq : A = matSmul (A 0 0) matId := by
    funext i j; fin_cases i <;> fin_cases j <;> norm_num [matSmul, matId, h01', h10', h11]
  refine ⟨A 0 0, ?_, heq⟩
  intro h
  apply ((iu _).mp hA.1).ne_zero
  rw [show Matrix.of A = (A : C2) from rfl, heq, h]
  ext i j
  simp [matSmul]

end OMA.P_mo_338776

open OMA.P_mo_338776

theorem OMA.solution : type_of% @OMA.S_mo_338776.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F I _ H n hn he ρ hi A hA
    letI := hs H
    let i : Fin n := ⟨0, hn⟩
    have hA' : (A : Matrix (Fin n) (Fin n) F) ≠ 0 := by
      letI : Nonempty (Fin n) := ⟨i⟩
      exact ((iu _).mp hA.1).ne_zero
    have hm (g : I) (χ : F) (h : matMul A ((Matrix.of (ρ.rep g))) = matSmul χ (matMul ((Matrix.of (ρ.rep g))) A)) :=
      modulus H (Matrix.of A) (Matrix.of (ρ.rep g)) hA' χ (ρ.unitary g) ((comm_iff A _ χ).mp h)
    refine ⟨?_, fun g χ h => (hm g χ h).1⟩
    obtain ⟨c, hc⟩ := schur ρ hi he ((Matrix.of A)ᴴ * Matrix.of A) (fun g => by
      obtain ⟨χ, hχ⟩ := hA.2 g
      have hh := congrArg Matrix.conjTranspose (hm g χ hχ).2
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using hh)
    refine ⟨c, ?_, ?_, (mm (matConjTranspose H A) A).trans (hc.trans (ms c matId).symm)⟩
    · intro h
      apply gram H (Matrix.of A) hA'
      simp [hc, h]
    · have hc' := congrArg Matrix.conjTranspose hc
      have hh : ((Matrix.of A)ᴴ * Matrix.of A) = H.conj c • (1 : Matrix (Fin n) (Fin n) F) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_one] at hc'
        exact hc'
      have heq := congrArg (fun M : Matrix (Fin n) (Fin n) F => M i i) (hh.symm.trans hc)
      simpa using heq
  · intro F I _ H n hn he ρ hi
    let i : Fin n := ⟨0, hn⟩
    letI : Nonempty (Fin n) := ⟨i⟩
    refine ⟨?_, ?_, ?_⟩
    · intro A hA g a b ha hb
      have hh := ((comm_iff A _ a).mp ha).symm.trans ((comm_iff A _ b).mp hb)
      have h := ((unitRep ρ g).mul ((iu _).mp hA)).mul_right_cancel
        (by simpa only [Matrix.smul_mul, one_mul] using hh :
          (a • (1 : Matrix (Fin n) (Fin n) F)) * (Matrix.of (ρ.rep g) * Matrix.of A) =
          (b • (1 : Matrix (Fin n) (Fin n) F)) * (Matrix.of (ρ.rep g) * Matrix.of A))
      simpa using congrArg (fun M : Matrix (Fin n) (Fin n) F => M i i) h
    · intro A B hA hB h
      refine same ρ hi he A B ((iu _).mp hA.1) ((iu _).mp hB.1).ne_zero fun g => ?_
      obtain ⟨χ, hχ⟩ := hA.2 g
      exact ⟨χ, (comm_iff A _ χ).mp hχ, (comm_iff B _ χ).mp (h g χ hχ)⟩
    · intro A B hA hB
      have hAu := (iu _).mp hA.1
      have hBu := (iu _).mp hB.1
      rw [mm, mm]
      refine same ρ hi he (Matrix.of A * Matrix.of B) (Matrix.of B * Matrix.of A) (hAu.mul hBu) (hBu.mul hAu).ne_zero fun g => ?_
      obtain ⟨a, ha⟩ := hA.2 g
      obtain ⟨b, hb⟩ := hB.2 g
      have ha' := (comm_iff A _ a).mp ha
      have hb' := (comm_iff B _ b).mp hb
      exact ⟨a*b, multProd _ _ _ a b ha' hb', by simpa [mul_comm b a] using multProd _ _ _ b a hb' ha'⟩
  · exact complexV
  · exact complexTrivial
