import OMAStatements.S_mo_368939

open OMA.S_mo_368939
open scoped BigOperators

noncomputable section

private abbrev P := Poly ℚ 5
private abbrev Aff := affinePart ℚ 5
private abbrev End := Module.End ℚ Aff
private abbrev X (j : Fin 5) : P := MvPolynomial.X j

-- This shear adds two linear vector fields to the last two translations.
private noncomputable def shear : (Fin 5 → P) ≃ₗ[P] (Fin 5 → P) where
  toFun v := ![v 0 + v 4 * X 1, v 1 + v 3 * X 0 - v 4 * X 2, v 2 + v 3 * X 1, v 3, v 4]
  invFun v := ![v 0 - v 4 * X 1, v 1 - v 3 * X 0 + v 4 * X 2, v 2 - v 3 * X 1, v 3, v 4]
  left_inv v := by
    funext j
    fin_cases j <;> (simp; try ring)
  right_inv v := by
    funext j
    fin_cases j <;> (simp; try ring)
  map_add' u v := by
    funext j
    fin_cases j <;> (simp; try ring)
  map_smul' c v := by
    funext j
    fin_cases j <;> simp [smul_eq_mul] <;> ring

private noncomputable def derivationEquiv : (Fin 5 → P) ≃ₗ[P] Derivation ℚ P P where
  toFun := MvPolynomial.mkDerivation ℚ
  invFun d j := d (X j)
  left_inv v := funext (MvPolynomial.mkDerivation_X ℚ v)
  right_inv d := MvPolynomial.derivation_ext (MvPolynomial.mkDerivation_X ℚ _)
  map_add' u v := MvPolynomial.derivation_ext (fun j => by simp)
  map_smul' c v := MvPolynomial.derivation_ext (fun j => by simp [Derivation.smul_apply])

private noncomputable def D : Module.Basis (Fin 5) P (Derivation ℚ P P) :=
  (Pi.basisFun P (Fin 5)).map (shear.trans derivationEquiv)

private theorem D_X (i j : Fin 5) : D i (X j) = shear (Pi.single i 1) j := by
  simp [D, derivationEquiv]

private theorem one_mem : (1 : P) ∈ Aff :=
  Submodule.subset_span (Set.mem_insert _ _)

private theorem X_mem (j : Fin 5) : X j ∈ Aff :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j))

private theorem invariant (i : Fin 5) (p : P) (hp : p ∈ Aff) : D i p ∈ Aff := by
  refine Submodule.span_induction (p := fun p _ => D i p ∈ Aff) ?_ ?_ ?_ ?_ hp
  · rintro p (rfl | ⟨j, rfl⟩)
    · simp
    · rw [D_X]
      fin_cases i <;> fin_cases j <;>
        simp [shear, one_mem, X_mem]
  · simp
  · intro p q _ _ hp hq
    simpa only [map_add] using Submodule.add_mem Aff hp hq
  · intro a p _ hp
    simpa only [Derivation.map_smul] using Submodule.smul_mem Aff a hp

private def one : Aff := ⟨1, one_mem⟩
private def x (j : Fin 5) : Aff := ⟨X j, X_mem j⟩

private noncomputable def R (i : Fin 5) : End :=
  (D i).toLinearMap.restrict (invariant i)

private theorem R_one (i : Fin 5) : R i one = 0 := by
  apply Subtype.ext
  change D i 1 = 0
  simp

private theorem R_X (i j : Fin 5) :
    R i (x j) =
      (if i = j then one else 0) +
        (if i = 3 then ![0, x 0, x 1, 0, 0] j else 0) +
        (if i = 4 then ![x 1, -x 2, 0, 0, 0] j else 0) := by
  apply Subtype.ext
  change D i (X j) = _
  rw [D_X]
  fin_cases i <;> fin_cases j <;>
    simp [shear, one, x]

private noncomputable def T (c : Fin 5 → ℚ) : End := ∑ i, c i • R i

private theorem T_one (c : Fin 5 → ℚ) : T c one = 0 := by
  simp [T, LinearMap.sum_apply, R_one]

private theorem T_X (c : Fin 5 → ℚ) (j : Fin 5) :
    T c (x j) = c j • one +
      c 3 • ![0, x 0, x 1, 0, 0] j + c 4 • ![x 1, -x 2, 0, 0, 0] j := by
  fin_cases j <;>
    (simp [T, R_X, Fin.sum_univ_succ]; try module)

private theorem fourth_power (c : Fin 5 → ℚ) : T c ^ 4 = 0 := by
  have hone : (T c ^ 4) one = 0 := by
    simp [pow_succ, Module.End.mul_apply, T_one]
  have hx (j : Fin 5) : (T c ^ 4) (x j) = 0 := by
    fin_cases j <;>
      simp [pow_succ, Module.End.mul_apply, T_X, T_one, map_smul] <;> module
  apply LinearMap.ext
  rintro ⟨p, hp⟩
  change (T c ^ 4) ⟨p, hp⟩ = 0
  refine Submodule.span_induction (p := fun p hp => (T c ^ 4) ⟨p, hp⟩ = 0) ?_ ?_ ?_ ?_ hp
  · rintro p (rfl | ⟨j, rfl⟩)
    · exact hone
    · exact hx j
  · exact map_zero _
  · intro p q hp hq hp' hq'
    exact (map_add _ (⟨p, hp⟩ : Aff) ⟨q, hq⟩).trans (by simp only [hp', hq', add_zero])
  · intro a p hp hp'
    exact (map_smul _ a (⟨p, hp⟩ : Aff)).trans (by simp only [hp', smul_zero])

private theorem R_mem (i : Fin 5) : R i ∈ restrictedSpan D invariant :=
  Submodule.subset_span (Set.mem_range_self i)

private theorem nilpotent_mem (F : End) (hF : F ∈ restrictedSpan D invariant) : IsNilpotent F := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hF
  exact ⟨4, fourth_power c⟩

private theorem fixed_X : (R 3 * R 4) (x 0) = x 0 := by
  rw [Module.End.mul_apply]
  rw [show R 4 (x 0) = x 1 by simp [R_X]]
  simp [R_X]

private theorem x_ne_zero : x 0 ≠ 0 := by
  intro h
  exact MvPolynomial.X_ne_zero (R := ℚ) 0 (congrArg Subtype.val h)

private theorem product_pow_ne_zero (n : ℕ) : (R 3 * R 4) ^ n ≠ 0 := by
  have hf : ((R 3 * R 4) ^ n) (x 0) = x 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Module.End.mul_apply, fixed_X, ih]
  intro h
  rw [h, LinearMap.zero_apply] at hf
  exact x_ne_zero hf.symm

private theorem product_pow_mem (n : ℕ) :
    (R 3 * R 4) ^ n ∈ (restrictedSpan D invariant) ^ (n * 2) := by
  induction n with
  | zero =>
    simp only [zero_mul, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | succ n ih =>
    rw [Nat.succ_mul, pow_add, pow_succ (R 3 * R 4)]
    apply Submodule.mul_mem_mul ih
    rw [pow_two]
    exact Submodule.mul_mem_mul (R_mem 3) (R_mem 4)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368939.main) := by
  intro h
  obtain ⟨m, hm, hzero⟩ := h ℚ 5 D invariant nilpotent_mem
  have hmem := product_pow_mem m
  rw [Nat.mul_two, pow_add, hzero, Submodule.bot_mul, Submodule.mem_bot] at hmem
  exact product_pow_ne_zero m hmem

end
