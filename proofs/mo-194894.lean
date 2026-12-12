import OMAStatements.S_mo_194894

namespace PadicPairingAux

open OMA.S_mo_194894
open Matrix
open scoped Matrix BigOperators

section Cyclic

variable {ι : Type} [DecidableEq ι]

def q0 (d : ι → ℕ) (i : ι) : (j : ι) → ZMod (d j) :=
  Pi.single i 1

def q1 (d : ι → ℕ) (x : ι → ℤ) : (j : ι) → ZMod (d j) :=
  fun i => x i

lemma q2 (d : ι → ℕ) (i : ι) : d i • q0 d i = 0 := by
  ext j
  by_cases h : j = i
  · subst j
    simp [q0, nsmul_eq_mul]
  · simp [q0, Pi.single_eq_of_ne h]

lemma q3 [Fintype ι] (d : ι → ℕ) (x : ι → ℤ) :
    q1 d x = ∑ j, x j • q0 d j := by
  ext i
  simp only [q1, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single i]
  · simp [q0, zsmul_eq_mul]
  · intro j _ hj
    simp [q0, Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

lemma q4 (x : ℚ) : (x : RationalCircle) = 0 ↔ ∃ m : ℤ, (m : ℚ) = x := by
  rw [QuotientAddGroup.eq_zero_iff]
  simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]

lemma q5 (a b : ℚ) :
    (a : RationalCircle) = (b : RationalCircle) ↔ ∃ m : ℤ, (m : ℚ) = a - b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, q4]

noncomputable def q6 (n : ℕ) : ℤ →+ RationalCircle where
  toFun x := (((x : ℚ) / n : ℚ) : RationalCircle)
  map_zero' := by simp
  map_add' x y := by
    simp only [Int.cast_add, add_div, AddCircle.coe_add]

noncomputable def q7 (n : ℕ) (hn : n ≠ 0) : ZMod n →+ RationalCircle :=
  ZMod.lift n ⟨q6 n, by
    change ((((n : ℤ) : ℚ) / n : ℚ) : RationalCircle) = 0
    rw [Int.cast_natCast, div_self (by exact_mod_cast hn), AddCircle.coe_period]⟩

lemma q8 (n : ℕ) (hn : n ≠ 0) (a : ℤ) :
    q7 n hn a = ((((a : ℚ) / n) : ℚ) : RationalCircle) :=
  ZMod.lift_coe _ _ a

noncomputable def q9 (d : ι → ℕ) (hd : ∀ i, d i ≠ 0) (i : ι) :
    ((j : ι) → ZMod (d j)) →+ RationalCircle :=
  (q7 (d i) (hd i)).comp (Pi.evalAddMonoidHom (fun j => ZMod (d j)) i)

lemma q10 (d : ι → ℕ) (hd : ∀ i, d i ≠ 0) (i j : ι) :
    q9 d hd j (q0 d i) =
      (((if i = j then 1 / (d j : ℚ) else 0) : ℚ) : RationalCircle) := by
  by_cases h : i = j
  · subst j
    simpa [q9, q0] using (q8 (d i) (hd i) 1)
  · simp [q9, q0, h]

lemma q11 [Fintype ι] (d : ι → ℕ)
    (δ : ((j : ι) → ZMod (d j)) →+ ((j : ι) → ZMod (d j)) →+ RationalCircle)
    (M : Matrix ι ι ℚ) (hM : ∀ i j, (M i j : RationalCircle) = δ (q0 d i) (q0 d j))
    (i : ι) (y : ι → ℤ) :
    δ (q0 d i) (q1 d y) =
      ((M *ᵥ (fun j => (y j : ℚ))) i : RationalCircle) := by
  rw [q3, map_sum, Matrix.mulVec, dotProduct]
  change _ = (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, ← hM, mul_comm]
  rw [← zsmul_eq_mul, map_zsmul]
  rfl

lemma q12 [Fintype ι] (d : ι → ℕ)
    (δ : ((j : ι) → ZMod (d j)) →+ ((j : ι) → ZMod (d j)) →+ RationalCircle)
    (M : Matrix ι ι ℚ) (hM : ∀ i j, (M i j : RationalCircle) = δ (q0 d i) (q0 d j))
    (x y : ι → ℤ) :
    δ (q1 d x) (q1 d y) =
      ↑((fun i => (x i : ℚ)) ⬝ᵥ (M *ᵥ (fun i => (y i : ℚ)))) := by
  have hmap : (∑ i, x i • δ (q0 d i)) (q1 d y) =
      ∑ i, x i • δ (q0 d i) (q1 d y) := by simp
  rw [q3 d x, map_sum]
  simp only [map_zsmul]
  rw [hmap, dotProduct]
  change _ = (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [q11 d δ M hM]
  rw [← zsmul_eq_mul, map_zsmul]
  rfl

lemma q13 (p : ℕ) [Fact p.Prime] (G : Type) [AddCommGroup G] [Finite G]
    (hG : ∀ g : G, ∃ k : ℕ, p ^ k • g = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℕ), (∀ i, 0 < a i) ∧
      Nonempty (G ≃+ ((i : ι) → ZMod (p ^ a i))) := by
  classical
  obtain ⟨ι, inst, d, hd, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let f := e.trans (DirectSum.addEquivProd _)
  have hdiv (i : ι) : ∃ k : ℕ, d i ∣ p ^ k := by
    obtain ⟨k, hk⟩ := hG (f.symm (q0 d i))
    use k
    have h := congrArg f hk
    simp only [map_nsmul, AddEquiv.apply_symm_apply, map_zero] at h
    have h' := congrFun h i
    simp only [Pi.smul_apply, Pi.zero_apply, q0, Pi.single_eq_same, nsmul_eq_mul, mul_one] at h'
    exact (ZMod.natCast_eq_zero_iff _ _).mp h'
  have he (i : ι) : ∃ a : ℕ, d i = p ^ a ∧ 0 < a := by
    obtain ⟨k, hk⟩ := hdiv i
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hk
    refine ⟨a, ha, Nat.pos_of_ne_zero ?_⟩
    intro hz
    simp [hz] at ha
    simpa [ha] using hd i
  choose a ha apos using he
  refine ⟨ι, inst, a, apos, ⟨f.trans ?_⟩⟩
  exact AddEquiv.piCongrRight (fun i => (ZMod.ringEquivCongr (ha i)).toAddEquiv)

end Cyclic

section IntegralLift

variable {ι : Type} [DecidableEq ι]

lemma q14 (d : ι → ℕ)
    (δ : ((j : ι) → ZMod (d j)) →+ ((j : ι) → ZMod (d j)) →+ RationalCircle)
    (hδ : ∀ x y, δ x y = δ y x) :
    ∃ M : Matrix ι ι ℚ, M.IsSymm ∧ ∀ i j, (M i j : RationalCircle) = δ (q0 d i) (q0 d j) := by
  choose f hf using (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℚ)))
  let M : Matrix ι ι ℚ := fun i j => f (δ (q0 d i) (q0 d j))
  refine ⟨M, ?_, fun i j => hf _⟩
  ext i j
  exact congrArg f (hδ _ _)

lemma q15 (d : ι → ℕ)
    (δ : ((j : ι) → ZMod (d j)) →+ ((j : ι) → ZMod (d j)) →+ RationalCircle)
    (M : Matrix ι ι ℚ) (hM : ∀ i j, (M i j : RationalCircle) = δ (q0 d i) (q0 d j)) :
    ∃ K : Matrix ι ι ℤ, ∀ i j, (K i j : ℚ) = (d i : ℚ) * M i j := by
  have h (i j : ι) : ∃ k : ℤ, (k : ℚ) = (d i : ℚ) * M i j := by
    apply (q4 _).mp
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul, hM]
    have he := congrArg (fun f : ((j : ι) → ZMod (d j)) →+ RationalCircle => f (q0 d j))
      (δ.map_nsmul (d i) (q0 d i))
    rw [q2, map_zero] at he
    exact he.symm
  choose K hK using h
  exact ⟨K, hK⟩

lemma q16 [Fintype ι] (p : ℕ) (d : ι → ℕ)
    (hd : ∀ i, d i ≠ 0) (hp : ∀ i, p ∣ d i)
    (δ : ((j : ι) → ZMod (d j)) →+ ((j : ι) → ZMod (d j)) →+ RationalCircle)
    (hδ : ∀ x y, δ x y = δ y x) (hs : Function.Surjective δ)
    (M : Matrix ι ι ℚ) (hM : ∀ i j, (M i j : RationalCircle) = δ (q0 d i) (q0 d j))
    (K : Matrix ι ι ℤ) (hK : ∀ i j, (K i j : ℚ) = (d i : ℚ) * M i j) :
    ∃ L : Matrix ι ι ℤ,
      (K.map (Int.castRingHom (ZMod p))) * (L.map (Int.castRingHom (ZMod p))) = 1 := by
  choose y hy using fun j => hs (q9 d hd j)
  let L : Matrix ι ι ℤ := fun i j => ZMod.cast (y j i)
  refine ⟨L, ?_⟩
  have hrow (i j : ι) :
      (((M *ᵥ (fun k => (L k j : ℚ))) i : ℚ) : RationalCircle) =
        (((if i = j then 1 / (d j : ℚ) else 0) : ℚ) : RationalCircle) := by
    rw [← q11 d δ M hM]
    have he : q1 d (fun k => L k j) = y j := by
      funext k
      exact ZMod.intCast_zmod_cast _
    rw [he, hδ, hy]
    exact q10 d hd i j
  have hprod (i j : ι) :
      ((K * L) i j : ℚ) = (d i : ℚ) * (M *ᵥ (fun k => (L k j : ℚ))) i := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, hK,
      Finset.mul_sum, mul_assoc]
  have hdiag (i j : ι) :
      (d i : ℚ) * (if i = j then 1 / (d j : ℚ) else 0) = ((1 : Matrix ι ι ℤ) i j : ℚ) := by
    by_cases h : i = j
    · subst j
      simp [ne_of_gt (show (0 : ℚ) < d i by exact_mod_cast Nat.pos_of_ne_zero (hd i))]
    · simp [h]
  have hcast :
      (K * L).map (Int.castRingHom (ZMod p)) = (1 : Matrix ι ι (ZMod p)) := by
    ext i j
    obtain ⟨m, hm⟩ := (q5 _ _).mp (hrow i j)
    have heq : (K * L) i j = (1 : Matrix ι ι ℤ) i j + (d i : ℤ) * m := by
      have h := congrArg (fun t : ℚ => (d i : ℚ) * t) hm
      rw [mul_sub, ← hprod, hdiag] at h
      exact_mod_cast (eq_add_of_sub_eq' h.symm)
    change ((K * L) i j : ZMod p) = _
    have hz : ((d i : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (hp i)
    rw [heq, Int.cast_add, Int.cast_mul, Int.cast_natCast, hz, zero_mul, add_zero]
    simp [Matrix.one_apply]
  rw [← Matrix.map_mul (f := Int.castRingHom (ZMod p))]
  exact hcast

end IntegralLift

lemma q17 {ι : Type} (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun A : Matrix ι ι ℤ_[p] => A.map (algebraMap ℤ_[p] ℚ_[p])) := by
  intro A B h
  ext i j
  apply Subtype.coe_injective
  exact congrFun (congrFun h i) j

section PadicMatrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (p : ℕ) [Fact p.Prime]

lemma q18 (K L : Matrix ι ι ℤ)
    (h : K.map (Int.castRingHom (ZMod p)) * L.map (Int.castRingHom (ZMod p)) = 1) :
    IsUnit (K.map (Int.castRingHom ℤ_[p])).det := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  intro hz
  have hz' : PadicInt.toZMod ((K.map (Int.castRingHom ℤ_[p])).det) = 0 := by
    rw [PadicInt.toZMod_eq_residueField_comp_residue, RingHom.comp_apply, hz, map_zero]
  have he : (K.map (Int.castRingHom (ZMod p))).det = 0 := by
    rw [RingHom.map_det] at hz'
    simpa [RingHom.mapMatrix_apply, Matrix.map_map, Function.comp_def] using hz'
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, he, zero_mul, Matrix.det_one] at hdet
  exact zero_ne_one hdet

lemma q19 (d : ι → ℕ) (M : Matrix ι ι ℚ) (K : Matrix ι ι ℤ)
    (hK : ∀ i j, (K i j : ℚ) = (d i : ℚ) * M i j) :
    (Matrix.diagonal (fun i => (d i : ℤ_[p]))).map (algebraMap ℤ_[p] ℚ_[p]) *
      M.map (algebraMap ℚ ℚ_[p]) = (K.map (Int.castRingHom ℤ_[p])).map (algebraMap ℤ_[p] ℚ_[p]) := by
  ext i j
  simp only [Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul, Matrix.map_apply,
    Int.coe_castRingHom, map_natCast, map_intCast]
  simpa only [map_intCast, map_mul, map_natCast] using
    (congrArg (algebraMap ℚ ℚ_[p]) (hK i j)).symm

lemma q20 (d : ι → ℕ) (M : Matrix ι ι ℚ) (hM : M.IsSymm)
    (K : Matrix ι ι ℤ) (hK : ∀ i j, (K i j : ℚ) = (d i : ℚ) * M i j)
    (hunit : IsUnit (K.map (Int.castRingHom ℤ_[p])).det) :
    ∃ A : Matrix ι ι ℤ_[p],
      A.IsSymm ∧ (A.map (algebraMap ℤ_[p] ℚ_[p])).det ≠ 0 ∧
      (A.map (algebraMap ℤ_[p] ℚ_[p]))⁻¹ = M.map (algebraMap ℚ ℚ_[p]) ∧
      matrixImage p A = matrixImage p (Matrix.diagonal fun i => (d i : ℤ_[p])) := by
  let Q := algebraMap ℤ_[p] ℚ_[p]
  let D : Matrix ι ι ℤ_[p] := Matrix.diagonal fun i => (d i : ℤ_[p])
  let Kp := K.map (Int.castRingHom ℤ_[p])
  let Mp := M.map (algebraMap ℚ ℚ_[p])
  let A := Kp⁻¹ * D
  have hDK : D.map Q * Mp = Kp.map Q := q19 p d M K hK
  have hMp : Mpᵀ = Mp := hM.map (algebraMap ℚ ℚ_[p])
  have hAM : A.map Q * Mp = 1 := by
    change (Kp⁻¹ * D).map Q * Mp = 1
    rw [Matrix.map_mul, Matrix.mul_assoc, hDK, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hunit]
    exact map_one Q.mapMatrix
  have hMA : Mp * A.map Q = 1 := mul_eq_one_comm.mp hAM
  have hsym : A.IsSymm := by
    change Aᵀ = A
    apply q17 p
    change Aᵀ.map Q = A.map Q
    rw [Matrix.transpose_map]
    apply Matrix.left_inv_eq_left_inv (A := Mp)
    · calc
        _ = (Mp * A.map Q)ᵀ := by rw [Matrix.transpose_mul, hMp]
        _ = 1 := by rw [hMA, Matrix.transpose_one]
    · exact hAM
  have hdet : (A.map Q).det ≠ 0 := by
    intro h
    have hh := congrArg Matrix.det hAM
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at hh
    exact zero_ne_one hh
  have hDt : (D.map Q)ᵀ = D.map Q := by
    rw [← Matrix.transpose_map]
    congr 1
    exact Matrix.diagonal_transpose _
  have hMD : Mp * D.map Q = Kpᵀ.map Q := by
    simpa only [Matrix.transpose_mul, hMp, hDt, Matrix.transpose_map] using
      congrArg Matrix.transpose hDK
  have hD : A * Kpᵀ = D := by
    apply q17 p
    change (A * Kpᵀ).map Q = D.map Q
    rw [Matrix.map_mul, ← hMD, ← Matrix.mul_assoc, hAM, one_mul]
  have htunit : IsUnit Kpᵀ.det := by simpa only [Matrix.det_transpose] using hunit
  have hAeq : D * Kpᵀ⁻¹ = A := calc
    _ = (A * Kpᵀ) * Kpᵀ⁻¹ := congrArg (fun X => X * Kpᵀ⁻¹) hD.symm
    _ = A := Matrix.mul_nonsing_inv_cancel_right Kpᵀ A htunit
  have himage : matrixImage p A = matrixImage p D := by
    ext x
    change (∃ y, A *ᵥ y = x) ↔ ∃ y, D *ᵥ y = x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨Kpᵀ⁻¹ *ᵥ y, ?_⟩
      rw [Matrix.mulVec_mulVec, hAeq]
    · rintro ⟨y, rfl⟩
      refine ⟨Kpᵀ *ᵥ y, ?_⟩
      rw [Matrix.mulVec_mulVec, hD]
  exact ⟨A, hsym, hdet, Matrix.inv_eq_left_inv hMA, himage⟩

end PadicMatrix

section Reduction

variable {ι : Type}
variable (p : ℕ) [Fact p.Prime]

noncomputable def q21 (a : ι → ℕ) : (ι → ℤ_[p]) →+ ((i : ι) → ZMod (p ^ a i)) :=
  AddMonoidHom.piMap (fun i => (PadicInt.toZModPow (a i)).toAddMonoidHom)

lemma q22 (a : ι → ℕ) (x : ι → ℤ) :
    q21 p a (fun i => (x i : ℤ_[p])) = q1 (fun i => p ^ a i) x := by
  funext i
  exact map_intCast (PadicInt.toZModPow (a i)) (x i)

lemma q23 (a : ι → ℕ) : Function.Surjective (q21 p a) := by
  intro x
  use fun i => ((ZMod.cast (x i) : ℤ) : ℤ_[p])
  rw [q22]
  funext i
  exact ZMod.intCast_zmod_cast _

variable [Fintype ι] [DecidableEq ι]

lemma q24 (a : ι → ℕ) :
    matrixImage p (Matrix.diagonal fun i => ((p ^ a i : ℕ) : ℤ_[p])) = (q21 p a).ker := by
  ext x
  have h (i : ι) : (PadicInt.toZModPow (a i)) (x i) = 0 ↔
      ∃ y : ℤ_[p], ((p ^ a i : ℕ) : ℤ_[p]) * y = x i := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Nat.cast_pow]
    exact exists_congr (fun _ => eq_comm)
  constructor
  · rintro ⟨y, rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    funext i
    apply (h i).mpr
    exact ⟨y i, (Matrix.mulVec_diagonal (fun j => ((p ^ a j : ℕ) : ℤ_[p])) y i).symm⟩
  · intro hx
    have hz := AddMonoidHom.mem_ker.mp hx
    have hh (i : ι) : ∃ y : ℤ_[p], ((p ^ a i : ℕ) : ℤ_[p]) * y = x i :=
      (h i).mp (congrFun hz i)
    choose y hy using hh
    refine ⟨y, ?_⟩
    funext i
    exact (Matrix.mulVec_diagonal _ _ _).trans (hy i)

lemma q25 (x : ℤ_[p]) : padicClass p (algebraMap ℤ_[p] ℚ_[p] x) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩

lemma q26 (x : ℚ) :
    rationalToPadic p (x : RationalCircle) = padicClass p (algebraMap ℚ ℚ_[p] x) := rfl

lemma q27 (d : ι → ℕ) (M : Matrix ι ι ℚ) (hM : M.IsSymm)
    (K : Matrix ι ι ℤ) (hK : ∀ i j, (K i j : ℚ) = (d i : ℚ) * M i j)
    (x x' y y' u v : ι → ℤ_[p])
    (hx : x - x' = (Matrix.diagonal fun i => (d i : ℤ_[p])) *ᵥ u)
    (hy : y - y' = (Matrix.diagonal fun i => (d i : ℤ_[p])) *ᵥ v) :
    padicClass p ((algebraMap ℤ_[p] ℚ_[p] ∘ x) ⬝ᵥ
      (M.map (algebraMap ℚ ℚ_[p]) *ᵥ (algebraMap ℤ_[p] ℚ_[p] ∘ y))) =
    padicClass p ((algebraMap ℤ_[p] ℚ_[p] ∘ x') ⬝ᵥ
      (M.map (algebraMap ℚ ℚ_[p]) *ᵥ (algebraMap ℤ_[p] ℚ_[p] ∘ y'))) := by
  let Q := algebraMap ℤ_[p] ℚ_[p]
  let D : Matrix ι ι ℤ_[p] := Matrix.diagonal fun i => (d i : ℤ_[p])
  let Kp := K.map (Int.castRingHom ℤ_[p])
  let Mp := M.map (algebraMap ℚ ℚ_[p])
  have hDK : D.map Q * Mp = Kp.map Q := q19 p d M K hK
  have hDt : (D.map Q)ᵀ = D.map Q := by
    rw [← Matrix.transpose_map]
    congr 1
    exact Matrix.diagonal_transpose _
  have hMt : Mpᵀ = Mp := hM.map (algebraMap ℚ ℚ_[p])
  have hMD : Mp * D.map Q = Kpᵀ.map Q := by
    simpa only [Matrix.transpose_mul, hMt, hDt, Matrix.transpose_map] using
      congrArg Matrix.transpose hDK
  have hcast (b b' w : ι → ℤ_[p]) (h : b - b' = D *ᵥ w) :
      Q ∘ b - Q ∘ b' = D.map Q *ᵥ (Q ∘ w) := by
    funext i
    change Q (b i) - Q (b' i) = _
    rw [← RingHom.map_mulVec, ← h]
    exact (map_sub Q (b i) (b' i)).symm
  have hcastDot (E : Matrix ι ι ℤ_[p]) (u v : ι → ℤ_[p]) :
      (Q ∘ u) ⬝ᵥ (E.map Q *ᵥ (Q ∘ v)) = Q (u ⬝ᵥ (E *ᵥ v)) := by
    rw [RingHom.map_dotProduct]
    congr 1
    funext i
    exact (RingHom.map_mulVec Q E v i).symm
  change padicClass p ((Q ∘ x) ⬝ᵥ (Mp *ᵥ (Q ∘ y))) =
    padicClass p ((Q ∘ x') ⬝ᵥ (Mp *ᵥ (Q ∘ y')))
  calc
    _ = padicClass p ((Q ∘ x') ⬝ᵥ (Mp *ᵥ (Q ∘ y))) := by
      apply sub_eq_zero.mp
      have hfold : (D.map Q *ᵥ (Q ∘ u)) ⬝ᵥ (Mp *ᵥ (Q ∘ y)) =
          (Q ∘ u) ⬝ᵥ ((D.map Q * Mp) *ᵥ (Q ∘ y)) := calc
        _ = (Mp *ᵥ (Q ∘ y)) ⬝ᵥ ((D.map Q)ᵀ *ᵥ (Q ∘ u)) := by
          rw [hDt, dotProduct_comm]
        _ = _ := by rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec]
      rw [← map_sub, ← sub_dotProduct, hcast x x' u hx, hfold, hDK, hcastDot]
      exact q25 p _
    _ = _ := by
      apply sub_eq_zero.mp
      rw [← map_sub, ← dotProduct_sub, ← Matrix.mulVec_sub, hcast y y' v hy,
        Matrix.mulVec_mulVec, hMD, hcastDot]
      exact q25 p _

lemma q28 (a : ι → ℕ)
    (δ : ((j : ι) → ZMod (p ^ a j)) →+ ((j : ι) → ZMod (p ^ a j)) →+ RationalCircle)
    (M : Matrix ι ι ℚ) (hM : M.IsSymm)
    (hlift : ∀ i j, (M i j : RationalCircle) =
      δ (q0 (fun k => p ^ a k) i) (q0 (fun k => p ^ a k) j))
    (K : Matrix ι ι ℤ) (hK : ∀ i j, (K i j : ℚ) = ((p ^ a i : ℕ) : ℚ) * M i j)
    (x y : ι → ℤ_[p]) :
    padicClass p ((algebraMap ℤ_[p] ℚ_[p] ∘ x) ⬝ᵥ
      (M.map (algebraMap ℚ ℚ_[p]) *ᵥ (algebraMap ℤ_[p] ℚ_[p] ∘ y))) =
      rationalToPadic p (δ (q21 p a x) (q21 p a y)) := by
  let ix (i : ι) := (ZMod.cast (q21 p a x i) : ℤ)
  let iy (i : ι) := (ZMod.cast (q21 p a y i) : ℤ)
  let x' (i : ι) : ℤ_[p] := ix i
  let y' (i : ι) : ℤ_[p] := iy i
  have hx' : q21 p a x' = q21 p a x := by
    rw [q22]
    funext i
    exact ZMod.intCast_zmod_cast _
  have hy' : q21 p a y' = q21 p a y := by
    rw [q22]
    funext i
    exact ZMod.intCast_zmod_cast _
  have hx : x - x' ∈ (q21 p a).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, hx', sub_self]
  have hy : y - y' ∈ (q21 p a).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, hy', sub_self]
  rw [← q24] at hx hy
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  rw [q27 p _ M hM K hK x x' y y' u v hu.symm hv.symm,
    ← hx', ← hy', q22, q22, q12 _ δ M hlift,
    q26]
  congr 1
  rw [RingHom.map_dotProduct]
  apply congrArg₂ (· ⬝ᵥ ·)
  · funext i
    simp [x']
  · funext i
    rw [Function.comp_apply, RingHom.map_mulVec]
    congr 1

lemma q29 (a : ι → ℕ) (ha : ∀ i, 0 < a i)
    (δ : ((j : ι) → ZMod (p ^ a j)) →+ ((j : ι) → ZMod (p ^ a j)) →+ RationalCircle)
    (hδ : ∀ x y, δ x y = δ y x) (hs : Function.Surjective δ) :
    ∃ A : Matrix ι ι ℤ_[p], A.IsSymm ∧ (A.map (algebraMap ℤ_[p] ℚ_[p])).det ≠ 0 ∧
      ∃ e : ((ι → ℤ_[p]) ⧸ matrixImage p A) ≃+ ((j : ι) → ZMod (p ^ a j)),
        ∀ x y : ι → ℤ_[p], linkingValue p A x y = rationalToPadic p (δ (e x) (e y)) := by
  let d (i : ι) := p ^ a i
  have hd (i : ι) : d i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hp (i : ι) : p ∣ d i := dvd_pow_self _ (ha i).ne'
  obtain ⟨M, hM, hlift⟩ := q14 d δ hδ
  obtain ⟨K, hK⟩ := q15 d δ M hlift
  obtain ⟨L, hL⟩ := q16 p d hd hp δ hδ hs M hlift K hK
  have hunit := q18 p K L hL
  obtain ⟨A, hA, hdet, hInv, hIm⟩ := q20 p d M hM K hK hunit
  let kerEq : matrixImage p A = (q21 p a).ker := hIm.trans (q24 p a)
  let e := (QuotientAddGroup.quotientAddEquivOfEq kerEq).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (q21 p a) (q23 p a))
  refine ⟨A, hA, hdet, e, fun x y => ?_⟩
  have he (z : ι → ℤ_[p]) : e z = q21 p a z := rfl
  rw [he, he, linkingValue, hInv]
  exact q28 p a δ M hM hlift K hK x y

end Reduction

section Transport

variable (p : ℕ) [Fact p.Prime]
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def q30 (e : G ≃+ H) (δ : G →+ G →+ RationalCircle) :
    H →+ H →+ RationalCircle where
  toFun x := (δ (e.symm x)).comp e.symm.toAddMonoidHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

lemma q31 (e : G ≃+ H) (δ : G →+ G →+ RationalCircle) (hs : Function.Surjective δ) :
    Function.Surjective (q30 e δ) := by
  intro f
  obtain ⟨x, hx⟩ := hs (f.comp e.toAddMonoidHom)
  refine ⟨e x, ?_⟩
  ext y
  simp [q30, hx]

lemma q32 [Subsingleton G] (δ : G →+ G →+ RationalCircle) :
    ∃ A : Matrix (Fin 1) (Fin 1) ℤ_[p], A.IsSymm ∧ (A.map (algebraMap ℤ_[p] ℚ_[p])).det ≠ 0 ∧
      ∃ e : ((Fin 1 → ℤ_[p]) ⧸ matrixImage p A) ≃+ G,
        ∀ x y : Fin 1 → ℤ_[p], linkingValue p A x y = rationalToPadic p (δ (e x) (e y)) := by
  have hI : matrixImage p (1 : Matrix (Fin 1) (Fin 1) ℤ_[p]) = ⊤ := by
    simp [matrixImage]
  have : Subsingleton ((Fin 1 → ℤ_[p]) ⧸ matrixImage p (1 : Matrix (Fin 1) (Fin 1) ℤ_[p])) :=
    hI ▸ QuotientAddGroup.subsingleton_quotient_top
  let e : ((Fin 1 → ℤ_[p]) ⧸ matrixImage p (1 : Matrix (Fin 1) (Fin 1) ℤ_[p])) ≃+ G :=
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_add' := by simp }
  refine ⟨1, Matrix.isSymm_one, by simp, e, fun x y => ?_⟩
  change linkingValue p 1 x y = rationalToPadic p (δ 0 0)
  have hm := map_one ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (m := Fin 1))
  change (1 : Matrix (Fin 1) (Fin 1) ℤ_[p]).map (algebraMap ℤ_[p] ℚ_[p]) = 1 at hm
  simp only [linkingValue, hm, inv_one, Matrix.one_mulVec, map_zero]
  change padicClass p (((algebraMap ℤ_[p] ℚ_[p]) ∘ x) ⬝ᵥ ((algebraMap ℤ_[p] ℚ_[p]) ∘ y)) = 0
  rw [← RingHom.map_dotProduct]
  exact q25 p _

lemma q33 (G : Type) [AddCommGroup G] [Finite G]
    (hG : ∀ g : G, ∃ k : ℕ, p ^ k • g = 0)
    (δ : G →+ G →+ RationalCircle)
    (hδ : ∀ g h, δ g h = δ h g) (hbij : Function.Bijective δ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), Nonempty ι ∧
      ∃ A : Matrix ι ι ℤ_[p], A.IsSymm ∧ (A.map (algebraMap ℤ_[p] ℚ_[p])).det ≠ 0 ∧
        ∃ e : ((ι → ℤ_[p]) ⧸ matrixImage p A) ≃+ G,
          ∀ x y : ι → ℤ_[p], linkingValue p A x y = rationalToPadic p (δ (e x) (e y)) := by
  classical
  obtain ⟨ι, fi, a, ha, ⟨f⟩⟩ := q13 p G hG
  by_cases hι : Nonempty ι
  · refine ⟨ι, fi, Classical.decEq ι, hι, ?_⟩
    obtain ⟨A, hA, hdet, e, hp⟩ := q29 p a ha (q30 f δ)
      (fun x y => hδ (f.symm x) (f.symm y)) (q31 f δ hbij.surjective)
    exact ⟨A, hA, hdet, e.trans f.symm, hp⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have : Subsingleton G := ⟨fun x y => f.injective (Subsingleton.elim _ _)⟩
    exact ⟨Fin 1, inferInstance, inferInstance, inferInstance, q32 p δ⟩

end Transport

end PadicPairingAux

theorem OMA.solution : type_of% @OMA.S_mo_194894.main := by
  intro p _ G _ _ hG δ hδ hbij
  exact PadicPairingAux.q33 p G hG δ hδ hbij
