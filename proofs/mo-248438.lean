import OMAStatements.S_mo_248438
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

-- Crux:
-- ∀ {R : Type*} [CommRing R] (f g : LaurentPolynomial R),
--   laurentDeriv (f * g) = laurentDeriv f * g + f * laurentDeriv g

open OMA.S_mo_248438 LaurentPolynomial

private theorem deriv_add {R : Type*} [CommRing R] (f g : LaurentPolynomial R) :
    laurentDeriv (f + g) = laurentDeriv f + laurentDeriv g := by
  unfold laurentDeriv
  change (f.coeff + g.coeff).sum _ = _
  apply Finsupp.sum_add_index'
  · intro k
    simp
  · intro k a b
    simp [mul_add, add_mul]

private theorem deriv_single {R : Type*} [CommRing R] (k : ℤ) (a : R) :
    laurentDeriv (AddMonoidAlgebra.single k a) =
      AddMonoidAlgebra.single (k - 1) ((k : R) * a) := by
  rw [laurentDeriv, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · exact (single_eq_C_mul_T _ _).symm
  · simp

private theorem deriv_mul {R : Type*} [CommRing R] (f g : LaurentPolynomial R) :
    laurentDeriv (f * g) = laurentDeriv f * g + f * laurentDeriv g := by
  induction f using LaurentPolynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    rw [add_mul, deriv_add, h₁, h₂, deriv_add, add_mul, add_mul, add_add_add_comm]
  | C_mul_T k a =>
    induction g using LaurentPolynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ =>
      rw [mul_add, deriv_add, h₁, h₂, deriv_add, mul_add, mul_add, add_add_add_comm]
    | C_mul_T l b =>
      simp only [← single_eq_C_mul_T, AddMonoidAlgebra.single_mul_single, deriv_single]
      have hk : k - 1 + l = k + l - 1 := by omega
      have hl : k + (l - 1) = k + l - 1 := by omega
      rw [hk, hl, ← AddMonoidAlgebra.single_add]
      congr 1
      push_cast
      ring

private theorem deriv_zero {R : Type*} [CommRing R] :
    laurentDeriv (0 : LaurentPolynomial R) = 0 := by
  simp [laurentDeriv]

private theorem deriv_one {R : Type*} [CommRing R] :
    laurentDeriv (1 : LaurentPolynomial R) = 0 := by
  simpa [single_eq_C_mul_T] using deriv_single (R := R) 0 1

private theorem deriv_coeff {R : Type*} [CommRing R] (f : LaurentPolynomial R) (k : ℤ) :
    (laurentDeriv f).coeff (k - 1) = (k : R) * f.coeff k := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    rw [deriv_add]
    change (laurentDeriv f).coeff (k - 1) + (laurentDeriv g).coeff (k - 1) =
      (k : R) * (f.coeff k + g.coeff k)
    rw [hf, hg, mul_add]
  | C_mul_T l a =>
    simp only [← single_eq_C_mul_T, deriv_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases h : l = k
    · subst l
      simp
    · have h' : l - 1 ≠ k - 1 := by omega
      simp [h, h']

private noncomputable def derivHom (R : Type*) [CommRing R] :
    LaurentPolynomial R →+ LaurentPolynomial R where
  toFun := laurentDeriv
  map_zero' := deriv_zero
  map_add' := deriv_add

private abbrev LMat (R : Type*) [CommRing R] (n : ℕ) :=
  Matrix (Fin n) (Fin n) (LaurentPolynomial R)

private abbrev LUnit (R : Type*) [CommRing R] (n : ℕ) := (LMat R n)ˣ

private theorem mat_deriv_one {R : Type*} [CommRing R] {n : ℕ} :
    matDeriv (1 : LMat R n) = 0 := by
  ext i j : 1
  by_cases h : i = j <;> simp [matDeriv, Matrix.one_apply, h, deriv_one, deriv_zero]

private theorem mat_deriv_mul {R : Type*} [CommRing R] {n : ℕ} (M N : LMat R n) :
    matDeriv (M * N) = matDeriv M * N + M * matDeriv N := by
  ext i j : 1
  change derivHom R ((M * N) i j) = (matDeriv M * N) i j + (M * matDeriv N) i j
  simp only [Matrix.mul_apply, map_sum, matDeriv, Matrix.of_apply]
  change (∑ k, laurentDeriv (M i k * N k j)) = _
  simp only [deriv_mul, Finset.sum_add_distrib]

private theorem action_one {R : Type*} [CommRing R] {n : ℕ} (A : LMat R n) :
    gaugeAct (1 : LUnit R n) A = A := by
  simp [gaugeAct, mat_deriv_one]

private theorem action_iff {R : Type*} [CommRing R] {n : ℕ}
    (g : LUnit R n) (A B : LMat R n) :
    gaugeAct g A = B ↔ matDeriv (g : LMat R n) + B * (g : LMat R n) = (g : LMat R n) * A := by
  constructor
  · intro h
    rw [← h]
    simp only [gaugeAct, sub_mul, mul_assoc, Units.inv_mul, mul_one]
    abel
  · intro h
    have hh := congrArg (fun M : LMat R n => M * ((g⁻¹ : LUnit R n) : LMat R n)) h
    simp only [add_mul, mul_assoc B, Units.mul_inv, mul_one] at hh
    rw [gaugeAct, ← hh]
    abel

private theorem action_mul {R : Type*} [CommRing R] {n : ℕ}
    (g₁ g₂ : LUnit R n) (A : LMat R n) :
    gaugeAct (g₁ * g₂) A = gaugeAct g₁ (gaugeAct g₂ A) := by
  have h₁ := (action_iff g₁ (gaugeAct g₂ A) _).mp rfl
  have h₂ := (action_iff g₂ A _).mp rfl
  apply (action_iff _ _ _).mpr
  rw [Units.val_mul, mat_deriv_mul]
  calc
    _ = (g₁ : LMat R n) * matDeriv (g₂ : LMat R n) +
        (matDeriv (g₁ : LMat R n) + gaugeAct g₁ (gaugeAct g₂ A) * (g₁ : LMat R n)) *
          (g₂ : LMat R n) := by
        rw [add_mul, mul_assoc (gaugeAct g₁ (gaugeAct g₂ A))]
        abel
    _ = (g₁ : LMat R n) *
          (matDeriv (g₂ : LMat R n) + gaugeAct g₂ A * (g₂ : LMat R n)) := by
        rw [h₁, mul_add, mul_assoc]
    _ = _ := by rw [h₂, mul_assoc]

private theorem action_inv_of_eq {R : Type*} [CommRing R] {n : ℕ}
    (g : LUnit R n) {A B : LMat R n} (h : gaugeAct g A = B) :
    gaugeAct g⁻¹ B = A := by
  calc
    gaugeAct g⁻¹ B = gaugeAct (g⁻¹ * g) A := by rw [action_mul, h]
    _ = A := by simp [action_one]

private def RegMatrix {R : Type*} [CommRing R] {n : ℕ} (P : ℤ → Prop) (M : LMat R n) :
    Prop :=
  ∀ i j k, P k → (M i j).coeff k = 0

private theorem reg_matrix_one {R : Type*} [CommRing R] {n : ℕ}
    {P : ℤ → Prop} (hzero : ¬ P 0) : RegMatrix P (1 : LMat R n) := by
  intro i j k hk
  have h : (0 : ℤ) ≠ k := fun e => hzero (e.symm ▸ hk)
  have hone : (1 : LaurentPolynomial R) = AddMonoidAlgebra.single 0 1 := by
    simp [single_eq_C_mul_T]
  rw [Matrix.one_apply]
  split
  · rw [hone, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg h]
  · simp

private theorem reg_matrix_mul {R : Type*} [CommRing R] {n : ℕ}
    {P : ℤ → Prop} (hadd : ∀ a b, P (a + b) → P a ∨ P b)
    {M N : LMat R n} (hM : RegMatrix P M) (hN : RegMatrix P N) :
    RegMatrix P (M * N) := by
  intro i j k hk
  let coeffAt : LaurentPolynomial R →+ R :=
    (Finsupp.applyAddHom k).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  change coeffAt ((M * N) i j) = 0
  rw [Matrix.mul_apply, map_sum]
  apply Finset.sum_eq_zero
  intro l _
  change ((M i l) * (N l j)).coeff k = 0
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  change (if a + b = k then (M i l).coeff a * (N l j).coeff b else 0) = 0
  by_cases e : a + b = k
  · rw [if_pos e]
    rcases hadd a b (e.symm ▸ hk) with ha | hb
    · rw [hM i l a ha, zero_mul]
    · rw [hN l j b hb, mul_zero]
  · rw [if_neg e]

private def chartStabilizer {R : Type*} [CommRing R] {n : ℕ} (A : LMat R n)
    (P : ℤ → Prop) (hzero : ¬ P 0) (hadd : ∀ a b, P (a + b) → P a ∨ P b) :
    Subgroup (LUnit R n) where
  carrier := {g |
    (RegMatrix P (g : LMat R n) ∧ RegMatrix P ((g⁻¹ : LUnit R n) : LMat R n)) ∧
      gaugeAct g A = A}
  one_mem' := by
    refine ⟨⟨reg_matrix_one hzero, ?_⟩, action_one A⟩
    simpa using reg_matrix_one (R := R) (n := n) hzero
  mul_mem' := by
    rintro g h ⟨⟨hg, hgi⟩, hgA⟩ ⟨⟨hh, hhi⟩, hhA⟩
    refine ⟨⟨reg_matrix_mul hadd hg hh, ?_⟩, ?_⟩
    · simpa only [mul_inv_rev, Units.val_mul] using reg_matrix_mul hadd hhi hgi
    · rw [action_mul, hhA, hgA]
  inv_mem' := by
    rintro g ⟨⟨hg, hgi⟩, hgA⟩
    exact ⟨⟨hgi, by simpa only [inv_inv] using hg⟩, action_inv_of_eq g hgA⟩

private abbrev chartU1 {R : Type*} [CommRing R] {n : ℕ} (A : LMat R n) :
    Subgroup (LUnit R n) :=
  chartStabilizer A (fun k => k < 0) (by omega) (by intro a b; omega)

private abbrev chartU2 {R : Type*} [CommRing R] {n : ℕ} (A : LMat R n) :
    Subgroup (LUnit R n) :=
  chartStabilizer A (fun k => 0 < k) (by omega) (by intro a b; omega)

private theorem gluing_equivalence {R : Type*} [CommRing R] {n : ℕ} (A B : LMat R n) :
    Equivalence (GluingIso A B) := by
  have bridge (x y : Gluing A B) : GluingIso A B x y ↔
      ∃ h₁ ∈ chartU1 A, ∃ h₂ ∈ chartU2 B, y.1 = h₂ * x.1 * h₁⁻¹ := by
    constructor
    · rintro ⟨h₁, h₂, hr₁, ha₁, hr₂, ha₂, h⟩
      exact ⟨h₁, ⟨hr₁, ha₁⟩, h₂, ⟨hr₂, ha₂⟩, h⟩
    · rintro ⟨h₁, ⟨hr₁, ha₁⟩, h₂, ⟨hr₂, ha₂⟩, h⟩
      exact ⟨h₁, h₂, hr₁, ha₁, hr₂, ha₂, h⟩
  constructor
  · intro x
    exact (bridge x x).mpr ⟨1, (chartU1 A).one_mem, 1, (chartU2 B).one_mem, by simp⟩
  · intro x y h
    obtain ⟨h₁, hh₁, h₂, hh₂, hy⟩ := (bridge x y).mp h
    refine (bridge y x).mpr
      ⟨h₁⁻¹, (chartU1 A).inv_mem hh₁, h₂⁻¹, (chartU2 B).inv_mem hh₂, ?_⟩
    simp [hy, mul_assoc]
  · intro x y z hxy hyz
    obtain ⟨h₁, hh₁, h₂, hh₂, hy⟩ := (bridge x y).mp hxy
    obtain ⟨k₁, hk₁, k₂, hk₂, hz⟩ := (bridge y z).mp hyz
    refine (bridge x z).mpr
      ⟨k₁ * h₁, (chartU1 A).mul_mem hk₁ hh₁, k₂ * h₂, (chartU2 B).mul_mem hk₂ hh₂, ?_⟩
    simp [hz, hy, mul_inv_rev, mul_assoc]

private noncomputable def gluingEquiv {R : Type*} [CommRing R] {n : ℕ}
    {A B : LMat R n} (g₀ : Gluing A B) : Aut12 A ≃ Gluing A B where
  toFun γ := ⟨g₀.1 * γ.1, by rw [action_mul, γ.2, g₀.2]⟩
  invFun x := ⟨g₀.1⁻¹ * x.1, by rw [action_mul, x.2, action_inv_of_eq _ g₀.2]⟩
  left_inv γ := Subtype.ext (inv_mul_cancel_left g₀.1 γ.1)
  right_inv x := Subtype.ext (mul_inv_cancel_left g₀.1 x.1)

private theorem gluingEquiv_rel {R : Type*} [CommRing R] {n : ℕ}
    {A B : LMat R n} (g₀ : Gluing A B) (γ δ : Aut12 A) :
    DoubleCosetRel A B g₀ γ δ ↔ GluingIso A B (gluingEquiv g₀ γ) (gluingEquiv g₀ δ) := by
  constructor
  · rintro ⟨h₁, h₂, hr₁, ha₁, hr₂, ha₂, h⟩
    refine ⟨h₁, h₂, hr₁, ha₁, hr₂, ha₂, ?_⟩
    change g₀.1 * δ.1 = h₂ * (g₀.1 * γ.1) * h₁⁻¹
    simp [h, mul_assoc]
  · rintro ⟨h₁, h₂, hr₁, ha₁, hr₂, ha₂, h⟩
    refine ⟨h₁, h₂, hr₁, ha₁, hr₂, ha₂, ?_⟩
    change g₀.1 * δ.1 = h₂ * (g₀.1 * γ.1) * h₁⁻¹ at h
    rw [← inv_mul_cancel_left g₀.1 δ.1, h]
    simp only [mul_assoc]

private theorem zero_coeff {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (γ : Aut12 (0 : LMat K n)) :
    ∀ i j (k : ℤ), k ≠ 0 → ((γ.1 : LMat K n) i j).coeff k = 0 := by
  have hd : matDeriv (γ.1 : LMat K n) = 0 := by
    simpa using (action_iff γ.1 0 0).mp γ.2
  intro i j k hk
  have hij : laurentDeriv ((γ.1 : LMat K n) i j) = 0 :=
    congrArg (fun M : LMat K n => M i j) hd
  have hc : (k : K) * ((γ.1 : LMat K n) i j).coeff k = 0 := by
    rw [← deriv_coeff, hij]
    simp
  exact (mul_eq_zero.mp hc).resolve_left fun e => hk (Int.cast_eq_zero.mp e)

private theorem zero_regular {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (γ : Aut12 (0 : LMat K n)) : IsRegUnitU1 γ.1 ∧ IsRegUnitU2 γ.1 := by
  have hc := zero_coeff γ
  have hi := zero_coeff (⟨γ.1⁻¹, action_inv_of_eq γ.1 γ.2⟩ : Aut12 (0 : LMat K n))
  exact ⟨⟨fun i j k hk => hc i j k (ne_of_lt hk), fun i j k hk => hi i j k (ne_of_lt hk)⟩,
    ⟨fun i j k hk => hc i j k (ne_of_gt hk), fun i j k hk => hi i j k (ne_of_gt hk)⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_248438.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ n A B g g₁ g₂
    exact ⟨action_one A, action_mul g₁ g₂ A, action_iff g A B⟩
  · intro R _ n A B g₀
    have hG := gluing_equivalence A B
    refine ⟨hG, ?_, ⟨(Quot.congr (gluingEquiv g₀) (gluingEquiv_rel g₀)).symm⟩⟩
    have hrel : DoubleCosetRel A B g₀ = Function.onFun (GluingIso A B) (gluingEquiv g₀) :=
      funext fun γ => funext fun δ => propext (gluingEquiv_rel g₀ γ δ)
    rw [hrel]
    exact hG.comap (gluingEquiv g₀)
  · intro K _ _ n
    let e : Gluing (0 : LMat K n) 0 := ⟨1, action_one 0⟩
    refine ⟨fun γ => ⟨zero_coeff γ, zero_regular γ⟩, ⟨Quot.mk _ e⟩, ?_⟩
    have he (g : Gluing (0 : LMat K n) 0) : GluingIso _ _ e g := by
      exact ⟨1, g.1, (zero_regular e).1, e.2, (zero_regular g).2, g.2, by simp [e]⟩
    have uniq (x : Quot (GluingIso (0 : LMat K n) 0)) : Quot.mk _ e = x := by
      exact Quot.inductionOn x fun g => Quot.sound (he g)
    exact ⟨fun x y => (uniq x).symm.trans (uniq y)⟩
