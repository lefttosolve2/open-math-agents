import OMAStatements.S_mo_368160

open OMA.S_mo_368160 DihedralGroup

private abbrev K := ZMod 2
private abbrev D := DihedralGroup 8
private abbrev A := MonoidAlgebra K D

private noncomputable def e : D →* A := MonoidAlgebra.of K D

private noncomputable def witness : A := e (r 0) + e (r 1) + e (sr 0)

private theorem witness_sq :
    witness ^ 2 = e (r 2) + e (sr 7) + e (sr 1) := by
  simp only [witness, pow_two, add_mul, mul_add, ← map_mul e,
    r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr]
  ext g
  simp only [e, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  cases g with
  | r j => fin_cases j <;> decide
  | sr j => fin_cases j <;> decide

private theorem witness_four :
    witness ^ 4 = e (r 2) + e (r 4) + e (r 6) + e (sr 7) + e (sr 5) +
      e (sr 3) + e (sr 1) := by
  change witness ^ (2 * 2) = _
  rw [pow_mul, witness_sq]
  simp only [pow_two, add_mul, mul_add, ← map_mul e,
    r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr]
  ext g
  simp only [e, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  cases g with
  | r j => fin_cases j <;> decide
  | sr j => fin_cases j <;> decide

private theorem witness_eight : witness ^ 8 = 1 := by
  change witness ^ (4 * 2) = _
  rw [pow_mul, witness_four, ← map_one e, DihedralGroup.one_def]
  simp only [pow_two, add_mul, mul_add, ← map_mul e,
    r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr]
  ext g
  simp only [e, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  cases g with
  | r j => fin_cases j <;> decide
  | sr j => fin_cases j <;> decide

private theorem witness_rel :
    witness ^ 2 * e (sr 6) = e (r 4) * (e (sr 6) * witness ^ 2) := by
  simp only [witness_sq, add_mul, mul_add, ← map_mul e,
    r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr]
  ext g
  simp only [e, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  cases g with
  | r j => fin_cases j <;> decide
  | sr j => fin_cases j <;> decide

private theorem rotated_rel :
    (e (r 1) * witness) ^ 2 * e (sr 5) =
      e (r 4) * (e (sr 5) * (e (r 1) * witness) ^ 2) := by
  simp only [witness, pow_two, add_mul, mul_add, ← map_mul e,
    r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr]
  ext g
  simp only [e, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  cases g with
  | r j => fin_cases j <;> decide
  | sr j => fin_cases j <;> decide

private noncomputable def witnessUnit : normalizedUnits K D := by
  let u := Units.ofPowEqOne witness 8 witness_eight (by decide)
  refine ⟨u, ?_⟩
  apply Units.ext
  change augmentation K D witness = 1
  simp only [witness, e, augmentation, map_add, MonoidAlgebra.lift_of, MonoidHom.one_apply]
  decide

private theorem either_commutes (g : D) :
    g ^ 2 * sr 6 = sr 6 * g ^ 2 ∨
      (r 1 * g) ^ 2 * sr 5 = sr 5 * (r 1 * g) ^ 2 := by
  cases g with
  | r j => fin_cases j <;> decide
  | sr j => fin_cases j <;> decide

-- The two relations implement Ivory's obstruction for the dihedral group.
-- See https://doi.org/10.1090/S0002-9939-1980-0560574-4.
private theorem D_no_retraction : ¬ HasRetraction K D := by
  rintro ⟨f, hf⟩
  let b := basisUnits K D
  have hb : ∀ g, f (b g) = g := hf
  have h₁ : witnessUnit ^ 2 * b (sr 6) = b (r 4) * (b (sr 6) * witnessUnit ^ 2) := by
    apply Subtype.ext
    apply Units.ext
    exact witness_rel
  have h₂ : (b (r 1) * witnessUnit) ^ 2 * b (sr 5) =
      b (r 4) * (b (sr 5) * (b (r 1) * witnessUnit) ^ 2) := by
    apply Subtype.ext
    apply Units.ext
    exact rotated_rel
  have h₁' := congrArg f h₁
  have h₂' := congrArg f h₂
  simp only [map_mul, map_pow, hb] at h₁' h₂'
  have hne : (1 : D) ≠ r 4 := by decide
  rcases either_commutes (f witnessUnit) with h | h
  · rw [h] at h₁'
    apply hne
    apply mul_right_cancel (b := sr 6 * f witnessUnit ^ 2)
    simpa only [one_mul] using h₁'
  · rw [h] at h₂'
    apply hne
    apply mul_right_cancel (b := sr 5 * (r 1 * f witnessUnit) ^ 2)
    simpa only [one_mul] using h₂'

private abbrev M := Matrix (Fin 5) (Fin 5) K
private abbrev Tri := Matrix.blockTriangularSubalgebra K K (id : Fin 5 → Fin 5)
private abbrev G := Triˣ

-- The matrices are transposes of multiplication by 1 + z and substitution
-- z ↦ z / (1 + z), acting on the basis of K[z]/(z^5).
private def rotMatrix : M :=
  !![1, 1, 0, 0, 0;
     0, 1, 1, 0, 0;
     0, 0, 1, 1, 0;
     0, 0, 0, 1, 1;
     0, 0, 0, 0, 1]

private def reflMatrix : M :=
  !![1, 0, 0, 0, 0;
     0, 1, 1, 1, 1;
     0, 0, 1, 0, 1;
     0, 0, 0, 1, 1;
     0, 0, 0, 0, 1]

private def rot : Tri := ⟨rotMatrix, by change rotMatrix.IsUpperTriangular; decide⟩
private def reflection : Tri := ⟨reflMatrix, by change reflMatrix.IsUpperTriangular; decide⟩

private theorem rot_pow_eight : rot ^ 8 = 1 := by
  apply Subtype.ext
  change rotMatrix ^ 8 = 1
  decide

private theorem refl_sq : reflection ^ 2 = 1 := by
  apply Subtype.ext
  change reflMatrix ^ 2 = 1
  decide

private def R : G := Units.ofPowEqOne rot 8 rot_pow_eight (by decide)
private def S : G := Units.ofPowEqOne reflection 2 refl_sq (by decide)

private theorem R_pow_four_ne : R ^ 4 ≠ 1 := by
  intro h
  have he := congrArg (fun u : G => ((u.val : Tri) : M) 0 4) h
  change (rotMatrix ^ 4) 0 4 = (1 : M) 0 4 at he
  exact (by decide : (rotMatrix ^ 4) 0 4 ≠ (1 : M) 0 4) he

private theorem R_order : orderOf R = 8 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 2) R_pow_four_ne
    (Units.pow_ofPowEqOne rot_pow_eight (by decide))

private theorem S_sq : S ^ 2 = 1 :=
  Units.pow_ofPowEqOne refl_sq (by decide)

private theorem R_mul_S : R * S = S * R⁻¹ := by
  apply mul_right_cancel (b := R)
  rw [mul_assoc S, inv_mul_cancel, mul_one]
  apply Units.ext
  apply Subtype.ext
  change rotMatrix * reflMatrix * rotMatrix = reflMatrix
  decide

private def rotationUnit (j : ZMod 8) : G := R ^ j.val

private theorem rotationUnit_zero : rotationUnit 0 = 1 := by simp [rotationUnit]

private theorem rotationUnit_one : rotationUnit 1 = R := by decide

private theorem rotationUnit_add (i j : ZMod 8) :
    rotationUnit (i + j) = rotationUnit i * rotationUnit j := by
  have hp := pow_mod_orderOf R (i.val + j.val)
  rw [R_order] at hp
  simp only [rotationUnit, ZMod.val_add, hp, pow_add]

private theorem rotationUnit_neg (i : ZMod 8) : rotationUnit (-i) = (rotationUnit i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rotationUnit_add, neg_add_cancel, rotationUnit_zero]

private theorem rotationUnit_mul_S (i : ZMod 8) : rotationUnit i * S = S * rotationUnit (-i) := by
  rw [rotationUnit_neg, rotationUnit, ← inv_pow]
  exact (show SemiconjBy S R⁻¹ R from R_mul_S.symm).pow_right i.val |>.eq.symm

private theorem S_mul_S : S * S = 1 := by simpa only [pow_two] using S_sq

private def embedding : D →* G where
  toFun
    | r j => rotationUnit j
    | sr j => S * rotationUnit j
  map_one' := rotationUnit_zero
  map_mul' := by
    rintro (i | i) (j | j)
    · exact rotationUnit_add _ _
    · change S * rotationUnit (j - i) = rotationUnit i * (S * rotationUnit j)
      rw [← mul_assoc, rotationUnit_mul_S, mul_assoc, ← rotationUnit_add, sub_eq_add_neg, add_comm]
    · change S * rotationUnit (i + j) = (S * rotationUnit i) * rotationUnit j
      rw [rotationUnit_add, mul_assoc]
    · change rotationUnit (j - i) = (S * rotationUnit i) * (S * rotationUnit j)
      rw [mul_assoc, ← mul_assoc (rotationUnit i), rotationUnit_mul_S,
        mul_assoc S (rotationUnit (-i)), ← mul_assoc S S, S_mul_S, one_mul,
        ← rotationUnit_add, sub_eq_add_neg, add_comm]

private theorem rotationUnit_injective : Function.Injective rotationUnit := by
  intro i j h
  apply ZMod.val_injective 8
  exact pow_injOn_Iio_orderOf (by simpa [R_order] using i.val_lt)
    (by simpa [R_order] using j.val_lt) h

private theorem no_rotationUnit_eq_S (i : ZMod 8) : rotationUnit i ≠ S := by
  intro hi
  have h : Commute R S := by
    rw [← hi]
    exact (Commute.refl R).pow_right _
  have he : R = R⁻¹ := mul_left_cancel (h.eq.symm.trans R_mul_S)
  have h2 : R ^ 2 = 1 := by
    rw [pow_two]
    calc R * R = R⁻¹ * R := congrArg (· * R) he
         _ = 1 := inv_mul_cancel R
  apply R_pow_four_ne
  change R ^ (2 * 2) = 1
  rw [pow_mul, h2, one_pow]

private theorem embedding_injective : Function.Injective embedding := by
  have mixed (i j : ZMod 8) (h : rotationUnit i = S * rotationUnit j) : False := by
    apply no_rotationUnit_eq_S (i + -j)
    rw [rotationUnit_add, rotationUnit_neg, h, mul_assoc, mul_inv_cancel, mul_one]
  rintro (i | i) (j | j) h
  · exact congrArg r (rotationUnit_injective h)
  · exact (mixed i j h).elim
  · exact (mixed j i h.symm).elim
  · exact congrArg sr (rotationUnit_injective (mul_left_cancel h))

private theorem diag_mul {U V : M} (hU : U.IsUpperTriangular) (hV : V.IsUpperTriangular)
    (i : Fin 5) : (U * V) i i = U i i * V i i := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hU h, zero_mul]
    · rw [hV h, mul_zero]
  · simp

private theorem strict_power {N : M} (hN : ∀ i j : Fin 5, j ≤ i → N i j = 0)
    (n : ℕ) (i j : Fin 5) (h : j.val < i.val + n) : (N ^ n) i j = 0 := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne]
    intro he
    subst j
    omega
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val < i.val + n
    · rw [ih i k hk, zero_mul]
    · rw [hN k j (by change j.val ≤ k.val; omega), mul_zero]

private theorem G_is_p_group : IsPGroup 2 G := by
  intro u
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨3, ?_⟩
  apply Units.ext
  apply Subtype.ext
  let U : M := u.val
  let V : M := u.inv
  have hU : U.IsUpperTriangular := u.val.property
  have hV : V.IsUpperTriangular := u.inv.property
  have huv : U * V = 1 := congrArg Subtype.val u.val_inv
  have hDiag (i : Fin 5) : U i i = 1 := by
    have h : U i i * V i i = 1 := by rw [← diag_mul hU hV, huv, Matrix.one_apply_eq]
    rcases (show ∀ x : K, x = 0 ∨ x = 1 by decide) (U i i) with hz | ho
    · simp [hz] at h
    · exact ho
  let N : M := U - 1
  have hN : ∀ i j : Fin 5, j ≤ i → N i j = 0 := by
    intro i j hij
    rcases lt_or_eq_of_le hij with hj | rfl
    · simp [N, hU hj, Matrix.one_apply_ne hj.ne']
    · simp [N, hDiag]
  have hn : N ^ (2 ^ 3 : ℕ) = 0 := by
    ext i j
    exact strict_power hN _ i j (by have := j.isLt; omega)
  change U ^ (2 ^ 3 : ℕ) = 1
  rw [show N ^ (2 ^ 3 : ℕ) = U ^ (2 ^ 3 : ℕ) - 1 by
    simpa [N] using sub_pow_char_pow_of_commute 2 3 (Commute.one_right U)] at hn
  exact sub_eq_zero.mp hn

-- Evaluating a group-algebra element on its underlying algebra units
-- gives a retraction of the group basis.
private theorem G_has_retraction : HasRetraction K G := by
  let eval : MonoidAlgebra K G →ₐ[K] Tri :=
    MonoidAlgebra.lift K Tri G (Units.coeHom Tri)
  refine ⟨(Units.map eval.toMonoidHom).comp (normalizedUnits K G).subtype, ?_⟩
  intro g
  apply Units.ext
  exact MonoidAlgebra.lift_of (Units.coeHom Tri) g

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368160.main) := by
  intro h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite Tri := Finite.of_injective Subtype.val Subtype.val_injective
  let : Finite G := Finite.of_injective Units.val Units.val_injective
  exact D_no_retraction (h 2 K (by simp [K, Nat.card_eq_fintype_card]) G G_is_p_group
    G_has_retraction D embedding embedding_injective)
