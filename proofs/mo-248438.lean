import OMAStatements.S_mo_248438
import Mathlib.Tactic

/-! Proof of MO 248438 (statement by @kent234535). -/

open LaurentPolynomial OMA.S_mo_248438

namespace OMA.P_mo_248438

section deriv
variable {R : Type*} [CommRing R]

lemma D_zero : laurentDeriv (0 : LaurentPolynomial R) = 0 := by
  simp [laurentDeriv]

lemma D_add (f g : LaurentPolynomial R) :
    laurentDeriv (f + g) = laurentDeriv f + laurentDeriv g := by
  unfold laurentDeriv
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun k => by simp) (fun k c₁ c₂ => by simp [mul_add, add_mul])

lemma D_CT (a : R) (n : ℤ) : laurentDeriv (C a * T n) = C ((n : R) * a) * T (n - 1) := by
  unfold laurentDeriv
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

lemma D_mul (f g : LaurentPolynomial R) :
    laurentDeriv (f * g) = laurentDeriv f * g + f * laurentDeriv g := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, D_add, D_add, hp, hq]; ring
  | C_mul_T n a =>
    induction g using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [mul_add, D_add, D_add, hp, hq]; ring
    | C_mul_T m b =>
      have e0 : C a * T n * (C b * T m) = C (a * b) * T (n + m) := by
        rw [T_add, map_mul]; ring
      have e1 : C ((n : R) * a) * T (n - 1) * (C b * T m)
          = C ((n : R) * a * b) * T (n + m - 1) := by
        rw [show n + m - 1 = (n - 1) + m by ring, T_add]; simp only [map_mul]; ring
      have e2 : C a * T n * (C ((m : R) * b) * T (m - 1))
          = C (a * ((m : R) * b)) * T (n + m - 1) := by
        rw [show n + m - 1 = n + (m - 1) by ring, T_add]; simp only [map_mul]; ring
      rw [e0, D_CT, D_CT, D_CT, e1, e2, ← add_mul, ← map_add]
      congr 2
      push_cast
      ring

lemma D_one : laurentDeriv (1 : LaurentPolynomial R) = 0 := by
  have h : (1 : LaurentPolynomial R) = C 1 * T 0 := by simp
  rw [h, D_CT]; simp

/-- The Laurent derivative as an additive map. -/
noncomputable def Dhom : LaurentPolynomial R →+ LaurentPolynomial R :=
  ⟨⟨laurentDeriv, D_zero⟩, D_add⟩

lemma D_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial R) :
    laurentDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, laurentDeriv (f i) :=
  map_sum (Dhom (R := R)) f s

lemma D_coeff (f : LaurentPolynomial R) (j : ℤ) :
    (laurentDeriv f).coeff j = ((j + 1 : ℤ) : R) * f.coeff (j + 1) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [D_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  | C_mul_T n a =>
    rw [D_CT, ← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : n - 1 = j
    · subst h
      rw [if_pos rfl, if_pos (by ring)]
      push_cast
      ring
    · rw [if_neg h, if_neg (by omega), mul_zero]

variable {n : ℕ}

lemma matD_add (M N : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) :
    matDeriv (M + N) = matDeriv M + matDeriv N := by
  ext i j; simp [matDeriv, D_add]

lemma matD_mul (M N : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) :
    matDeriv (M * N) = matDeriv M * N + M * matDeriv N := by
  ext i j
  simp only [matDeriv, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, D_sum, D_mul,
    Finset.sum_add_distrib]

lemma matD_one : matDeriv (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) = 0 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [matDeriv, D_one]
  · simp [matDeriv, Matrix.one_apply_ne h, D_zero]

end deriv

section gauge
variable {R : Type*} [CommRing R] {n : ℕ}

abbrev Mat (R : Type*) [CommRing R] (n : ℕ) := Matrix (Fin n) (Fin n) (LaurentPolynomial R)

lemma gauge_one (A : Mat R n) : gaugeAct (1 : (Mat R n)ˣ) A = A := by
  simp [gaugeAct, matD_one]

lemma gauge_mul (g₁ g₂ : (Mat R n)ˣ) (A : Mat R n) :
    gaugeAct (g₁ * g₂) A = gaugeAct g₁ (gaugeAct g₂ A) := by
  simp only [gaugeAct, mul_inv_rev, Units.val_mul, matD_mul]
  have e : matDeriv (g₁ : Mat R n) * (g₂ : Mat R n) * ((g₂⁻¹ : (Mat R n)ˣ) * (g₁⁻¹ : (Mat R n)ˣ) : Mat R n)
      = matDeriv (g₁ : Mat R n) * ((g₁⁻¹ : (Mat R n)ˣ) : Mat R n) := by
    rw [mul_assoc, ← mul_assoc (g₂ : Mat R n), Units.mul_inv, one_mul]
  rw [add_mul, e]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

lemma gauge_iff (g : (Mat R n)ˣ) (A₁ A₂ : Mat R n) :
    gaugeAct g A₁ = A₂ ↔ matDeriv (g : Mat R n) + A₂ * (g : Mat R n) = (g : Mat R n) * A₁ := by
  constructor
  · intro h
    rw [← h]
    simp only [gaugeAct, sub_mul, mul_assoc, Units.inv_mul, mul_one]
    abel
  · intro h
    have h' : (g : Mat R n) * A₁ - matDeriv (g : Mat R n) = A₂ * (g : Mat R n) := by
      rw [← h]; abel
    simp only [gaugeAct]
    rw [← sub_mul, h', mul_assoc, Units.mul_inv, mul_one]

lemma gauge_inv {g : (Mat R n)ˣ} {A : Mat R n} (h : gaugeAct g A = A) : gaugeAct g⁻¹ A = A := by
  conv_lhs => rw [← h]
  rw [← gauge_mul, inv_mul_cancel, gauge_one]

/-- Entries of a unit and of its inverse lie in a subring. -/
def UnitIn (S : Subring (LaurentPolynomial R)) (h : (Mat R n)ˣ) : Prop :=
  (∀ i j, (h : Mat R n) i j ∈ S) ∧ (∀ i j, ((h⁻¹ : (Mat R n)ˣ) : Mat R n) i j ∈ S)

lemma matIn_one (S : Subring (LaurentPolynomial R)) (i j : Fin n) : (1 : Mat R n) i j ∈ S := by
  by_cases h : i = j
  · subst h; simp [S.one_mem]
  · simp [Matrix.one_apply_ne h, S.zero_mem]

lemma matIn_mul (S : Subring (LaurentPolynomial R)) {M N : Mat R n}
    (hM : ∀ i j, M i j ∈ S) (hN : ∀ i j, N i j ∈ S) (i j : Fin n) : (M * N) i j ∈ S := by
  rw [Matrix.mul_apply]
  exact S.sum_mem fun k _ => S.mul_mem (hM i k) (hN k j)

lemma unitIn_one (S : Subring (LaurentPolynomial R)) : UnitIn S (1 : (Mat R n)ˣ) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · simpa using matIn_one S i j
  · simpa using matIn_one S i j

lemma unitIn_mul (S : Subring (LaurentPolynomial R)) {a b : (Mat R n)ˣ}
    (ha : UnitIn S a) (hb : UnitIn S b) : UnitIn S (a * b) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [Units.val_mul]; exact matIn_mul S ha.1 hb.1 i j
  · rw [mul_inv_rev, Units.val_mul]; exact matIn_mul S hb.2 ha.2 i j

lemma unitIn_inv (S : Subring (LaurentPolynomial R)) {a : (Mat R n)ˣ}
    (ha : UnitIn S a) : UnitIn S a⁻¹ := by
  refine ⟨ha.2, fun i j => ?_⟩
  rw [inv_inv]; exact ha.1 i j

/-- Laurent polynomials regular on `U1`, as a subring. -/
def S1 : Subring (LaurentPolynomial R) where
  carrier := {f | IsRegU1 f}
  mul_mem' := by
    intro f g hf hg k hk
    show (f * g).coeff k = 0
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    apply Finset.sum_eq_zero
    intro m₁ _
    apply Finset.sum_eq_zero
    intro m₂ _
    dsimp only
    split_ifs with h
    · rcases lt_or_ge m₁ 0 with h1 | h1
      · rw [hf m₁ h1, zero_mul]
      · rw [hg m₂ (by omega), mul_zero]
    · rfl
  one_mem' := by
    intro k hk
    show (1 : LaurentPolynomial R).coeff k = 0
    rw [show (1 : LaurentPolynomial R) = T 0 by simp, T_apply, if_neg (by omega)]
  add_mem' := by
    intro f g hf hg k hk
    show (f + g).coeff k = 0
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf k hk, hg k hk, add_zero]
  zero_mem' := by intro k _; rfl
  neg_mem' := by
    intro f hf k hk
    show (-f).coeff k = 0
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hf k hk, neg_zero]

/-- Laurent polynomials regular on `U2`, as a subring. -/
def S2 : Subring (LaurentPolynomial R) where
  carrier := {f | IsRegU2 f}
  mul_mem' := by
    intro f g hf hg k hk
    show (f * g).coeff k = 0
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    apply Finset.sum_eq_zero
    intro m₁ _
    apply Finset.sum_eq_zero
    intro m₂ _
    dsimp only
    split_ifs with h
    · rcases lt_or_ge 0 m₁ with h1 | h1
      · rw [hf m₁ h1, zero_mul]
      · rw [hg m₂ (by omega), mul_zero]
    · rfl
  one_mem' := by
    intro k hk
    show (1 : LaurentPolynomial R).coeff k = 0
    rw [show (1 : LaurentPolynomial R) = T 0 by simp, T_apply, if_neg (by omega)]
  add_mem' := by
    intro f g hf hg k hk
    show (f + g).coeff k = 0
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf k hk, hg k hk, add_zero]
  zero_mem' := by intro k _; rfl
  neg_mem' := by
    intro f hf k hk
    show (-f).coeff k = 0
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hf k hk, neg_zero]

lemma reg1_iff (h : (Mat R n)ˣ) : IsRegUnitU1 h ↔ UnitIn S1 h := Iff.rfl
lemma reg2_iff (h : (Mat R n)ˣ) : IsRegUnitU2 h ↔ UnitIn S2 h := Iff.rfl


lemma equivG (A₁ A₂ : Mat R n) : Equivalence (GluingIso A₁ A₂) where
  refl g := by
    unfold GluingIso
    exact ⟨1, 1, unitIn_one S1, gauge_one A₁, unitIn_one S2, gauge_one A₂, by simp⟩
  symm := by
    intro g g' h
    obtain ⟨h₁, h₂, r1, a1, r2, a2, e⟩ := h
    unfold GluingIso
    refine ⟨h₁⁻¹, h₂⁻¹, unitIn_inv S1 r1, gauge_inv a1, unitIn_inv S2 r2, gauge_inv a2, ?_⟩
    rw [e]; group
  trans := by
    intro g g' g'' h k
    obtain ⟨h₁, h₂, r1, a1, r2, a2, e⟩ := h
    obtain ⟨k₁, k₂, s1, b1, s2, b2, f⟩ := k
    unfold GluingIso
    refine ⟨k₁ * h₁, k₂ * h₂, unitIn_mul S1 s1 r1, by rw [gauge_mul, a1, b1],
      unitIn_mul S2 s2 r2, by rw [gauge_mul, a2, b2], ?_⟩
    rw [f, e]; group

lemma equivD (A₁ A₂ : Mat R n) (g₀ : Gluing A₁ A₂) : Equivalence (DoubleCosetRel A₁ A₂ g₀) where
  refl γ := by
    unfold DoubleCosetRel
    exact ⟨1, 1, unitIn_one S1, gauge_one A₁, unitIn_one S2, gauge_one A₂, by group⟩
  symm := by
    intro γ γ' h
    obtain ⟨h₁, h₂, r1, a1, r2, a2, e⟩ := h
    unfold DoubleCosetRel
    refine ⟨h₁⁻¹, h₂⁻¹, unitIn_inv S1 r1, gauge_inv a1, unitIn_inv S2 r2, gauge_inv a2, ?_⟩
    rw [e]; group
  trans := by
    intro γ γ' γ'' h k
    obtain ⟨h₁, h₂, r1, a1, r2, a2, e⟩ := h
    obtain ⟨k₁, k₂, s1, b1, s2, b2, f⟩ := k
    unfold DoubleCosetRel
    refine ⟨k₁ * h₁, k₂ * h₂, unitIn_mul S1 s1 r1, by rw [gauge_mul, a1, b1],
      unitIn_mul S2 s2 r2, by rw [gauge_mul, a2, b2], ?_⟩
    rw [f, e]; group

lemma gauge_back (g : (Mat R n)ˣ) {A₁ A₂ : Mat R n} (h : gaugeAct g A₁ = A₂) :
    gaugeAct g⁻¹ A₂ = A₁ := by
  rw [← h, ← gauge_mul, inv_mul_cancel, gauge_one]

/-- From a gluing to an automorphism of the overlap. -/
noncomputable def toAut (A₁ A₂ : Mat R n) (g₀ g : Gluing A₁ A₂) : Aut12 A₁ :=
  ⟨g₀.1⁻¹ * g.1, by rw [gauge_mul, g.2]; exact gauge_back g₀.1 g₀.2⟩

/-- From an automorphism of the overlap to a gluing. -/
noncomputable def toGl (A₁ A₂ : Mat R n) (g₀ : Gluing A₁ A₂) (γ : Aut12 A₁) : Gluing A₁ A₂ :=
  ⟨g₀.1 * γ.1, by rw [gauge_mul, γ.2, g₀.2]⟩

/-- The canonical bijection between isomorphism classes and double cosets. -/
noncomputable def quotEquiv (A₁ A₂ : Mat R n) (g₀ : Gluing A₁ A₂) :
    Quot (GluingIso A₁ A₂) ≃ Quot (DoubleCosetRel A₁ A₂ g₀) where
  toFun := Quot.map (toAut A₁ A₂ g₀) (by
    intro g g' h
    obtain ⟨h₁, h₂, r1, a1, r2, a2, e⟩ := h
    unfold DoubleCosetRel
    refine ⟨h₁, h₂, r1, a1, r2, a2, ?_⟩
    simp only [toAut]
    rw [e]; group)
  invFun := Quot.map (toGl A₁ A₂ g₀) (by
    intro γ γ' h
    obtain ⟨h₁, h₂, r1, a1, r2, a2, e⟩ := h
    unfold GluingIso
    refine ⟨h₁, h₂, r1, a1, r2, a2, ?_⟩
    simp only [toGl]
    rw [e]; group)
  left_inv := by
    intro q
    induction q using Quot.ind with
    | mk g => exact congrArg (Quot.mk _) (Subtype.ext (by simp [toAut, toGl]))
  right_inv := by
    intro q
    induction q using Quot.ind with
    | mk γ => exact congrArg (Quot.mk _) (Subtype.ext (by simp [toAut, toGl]))

end gauge

section part3
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

lemma flat_coeff {f : LaurentPolynomial K} (hf : laurentDeriv f = 0) (k : ℤ) (hk : k ≠ 0) :
    f.coeff k = 0 := by
  have h := D_coeff f (k - 1)
  rw [hf, sub_add_cancel] at h
  have h0 : ((k : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hk
  have h1 : ((k : ℤ) : K) * f.coeff k = 0 := by rw [← h]; rfl
  exact (mul_eq_zero.mp h1).resolve_left h0

lemma gauge_zero_iff (γ : (Mat K n)ˣ) : gaugeAct γ 0 = 0 ↔ matDeriv (γ : Mat K n) = 0 := by
  rw [gauge_iff]; simp

lemma flat_entry {M : Mat K n} (h : matDeriv M = 0) (i j : Fin n) (k : ℤ) (hk : k ≠ 0) :
    (M i j).coeff k = 0 :=
  flat_coeff (by have := congrFun (congrFun h i) j; simpa [matDeriv] using this) k hk

lemma flat_unitIn {γ : (Mat K n)ˣ} (h : gaugeAct γ 0 = 0) : IsRegUnitU1 γ ∧ IsRegUnitU2 γ := by
  have h1 := (gauge_zero_iff γ).mp h
  have h2 := (gauge_zero_iff γ⁻¹).mp (gauge_inv h)
  exact ⟨⟨fun i j k hk => flat_entry h1 i j k hk.ne, fun i j k hk => flat_entry h2 i j k hk.ne⟩,
    ⟨fun i j k hk => flat_entry h1 i j k hk.ne', fun i j k hk => flat_entry h2 i j k hk.ne'⟩⟩

theorem part3 (n : ℕ) :
    (∀ γ : Aut12 (0 : Matrix (Fin n) (Fin n) (LaurentPolynomial K)),
        (∀ i j (k : ℤ), k ≠ 0 →
          ((γ.1 : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) i j).coeff k = 0) ∧
        IsRegUnitU1 γ.1 ∧ IsRegUnitU2 γ.1) ∧
      Nonempty (Quot (GluingIso (0 : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) 0)) ∧
      Subsingleton (Quot (GluingIso (0 : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) 0)) := by
  refine ⟨fun γ => ⟨fun i j k hk => flat_entry ((gauge_zero_iff γ.1).mp γ.2) i j k hk,
    flat_unitIn γ.2⟩, ⟨Quot.mk _ ⟨1, gauge_one 0⟩⟩, ⟨fun a b => ?_⟩⟩
  induction a using Quot.ind with
  | mk g =>
  induction b using Quot.ind with
  | mk g' =>
  apply Quot.sound
  have hh : gaugeAct (g'.1 * g.1⁻¹) (0 : Mat K n) = 0 := by
    rw [gauge_mul, gauge_inv g.2, g'.2]
  unfold GluingIso
  exact ⟨1, g'.1 * g.1⁻¹, unitIn_one S1, gauge_one 0, (flat_unitIn hh).2, hh, by group⟩

end part3

end OMA.P_mo_248438

open OMA.P_mo_248438 in
theorem OMA.solution : type_of% @OMA.S_mo_248438.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ n A₁ A₂ g g₁ g₂
    exact ⟨gauge_one A₁, gauge_mul g₁ g₂ A₁, gauge_iff g A₁ A₂⟩
  · intro R _ n A₁ A₂ g₀
    exact ⟨equivG A₁ A₂, equivD A₁ A₂ g₀, ⟨quotEquiv A₁ A₂ g₀⟩⟩
  · intro K _ _ n
    exact part3 n
