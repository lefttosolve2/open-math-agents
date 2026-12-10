import OMAStatements.S_mo_337751
import Mathlib.Tactic.Abel

/- Crux

For every n : ℕ, every hn : 2 ≤ n, and every A : SpecialLinearGroup (Fin n) ℤ,
InCenterU A if and only if there exists m : ℤ such that A = cornerSL hn m.
-/

open Matrix OMA.S_mo_337751

private def firstIndex {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩

private def lastIndex {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨n - 1, by omega⟩

private theorem first_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : firstIndex hn ≤ i :=
  Nat.zero_le i.val

private theorem le_last {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : i ≤ lastIndex hn := by
  change i.val ≤ n - 1
  omega

private theorem first_lt_last {n : ℕ} (hn : 2 ≤ n) : firstIndex hn < lastIndex hn := by
  change 0 < n - 1
  omega

private theorem single_zero_on_lower {n : ℕ} {p q i j : Fin n}
    (hpq : p < q) (hji : j ≤ i) (m : ℤ) : Matrix.single p q m i j = 0 := by
  apply Matrix.single_apply_of_ne
  rintro ⟨rfl, rfl⟩
  exact hpq.not_ge hji

private theorem elem_upper {n : ℕ} {p q : Fin n} (hpq : p < q) (m : ℤ) :
    IsUpperUni (elemSL p q hpq.ne m) := by
  constructor
  · intro i
    simp [elemSL, elemMat, single_zero_on_lower hpq (le_refl i) m]
  · intro i j hji
    simp [elemSL, elemMat, single_zero_on_lower hpq hji.le m, hji.ne.symm]

private theorem mul_single_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (p q i j : Fin n) (m : ℤ) :
    (A * Matrix.single p q m) i j = if j = q then A i p * m else 0 := by
  simp [Matrix.mul_single_eq_updateCol_zero, Matrix.updateCol_apply, Int.mul_comm]

private theorem single_mul_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (p q i j : Fin n) (m : ℤ) :
    (Matrix.single p q m * A) i j = if i = p then m * A q j else 0 := by
  simp [Matrix.single_mul_eq_updateRow_zero, Matrix.updateRow_apply]

private theorem upper_corner_products {n : ℕ} (hn : 2 ≤ n)
    (B : SpecialLinearGroup (Fin n) ℤ) (hB : IsUpperUni B) (m : ℤ) :
    B.1 * Matrix.single (firstIndex hn) (lastIndex hn) m =
        Matrix.single (firstIndex hn) (lastIndex hn) m ∧
      Matrix.single (firstIndex hn) (lastIndex hn) m * B.1 =
        Matrix.single (firstIndex hn) (lastIndex hn) m := by
  constructor <;> apply Matrix.ext <;> intro i j
  · by_cases hi : i = firstIndex hn
    · subst i
      simp [mul_single_entry, Matrix.single_apply, hB.1, eq_comm]
    · have hz := hB.2 i (firstIndex hn) (lt_of_le_of_ne (first_le hn i) (Ne.symm hi))
      simp [mul_single_entry, hz, Ne.symm hi]
  · by_cases hj : j = lastIndex hn
    · subst j
      simp [single_mul_entry, Matrix.single_apply, hB.1, eq_comm]
    · have hz := hB.2 (lastIndex hn) j (lt_of_le_of_ne (le_last hn j) hj)
      simp [single_mul_entry, hz, Ne.symm hj]

private theorem center_iff {n : ℕ} (hn : 2 ≤ n) (A : SpecialLinearGroup (Fin n) ℤ) :
    InCenterU A ↔ ∃ m : ℤ, A = cornerSL hn m := by
  let p := firstIndex hn
  let q := lastIndex hn
  constructor
  · rintro ⟨hA, hcomm⟩
    -- Cancel the common entry before comparing the added row and column.
    have entry_eq (r s : Fin n) (hrs : r < s) (i j : Fin n) :
        (if j = s then A.1 i r else 0) = (if i = r then A.1 s j else 0) := by
      have h := congrArg (fun B : SpecialLinearGroup (Fin n) ℤ => B.1 i j)
        (hcomm (elemSL r s hrs.ne 1) (elem_upper hrs 1))
      change (A.1 * (1 + Matrix.single r s 1) : Matrix (Fin n) (Fin n) ℤ) i j =
        ((1 + Matrix.single r s 1) * A.1 : Matrix (Fin n) (Fin n) ℤ) i j at h
      simp only [Matrix.mul_add, Matrix.add_mul, mul_one, one_mul, Matrix.add_apply,
        add_left_cancel_iff, mul_single_entry, single_mul_entry] at h
      simpa using h
    refine ⟨A.1 p q, ?_⟩
    apply SpecialLinearGroup.ext
    intro i j
    change A.1 i j = (1 + Matrix.single p q (A.1 p q)) i j
    by_cases hij : i = j
    · subst j
      have hpq : p < q := first_lt_last hn
      simp [hA.1, single_zero_on_lower hpq (le_refl i)]
    · rw [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add]
      by_cases hi : i = p
      · subst i
        by_cases hj : j = q
        · subst j
          exact (Matrix.single_apply_same _ _ _).symm
        · -- Commuting with the transvection in position (j, q) isolates this entry.
          have hjq : j < q := lt_of_le_of_ne (le_last hn j) hj
          have hz : A.1 p j = 0 := by
            simpa [hij] using entry_eq j q hjq p q
          simp [Ne.symm hj, hz]
      · -- Commuting with the transvection in position (p, i) isolates this entry.
        have hpi : p < i := lt_of_le_of_ne (first_le hn i) (Ne.symm hi)
        have hz : A.1 i j = 0 := by
          simpa [Ne.symm hij] using (entry_eq p i hpi p j).symm
        simp [Ne.symm hi, hz]
  · rintro ⟨m, rfl⟩
    refine ⟨elem_upper (first_lt_last hn) m, ?_⟩
    intro B hB
    obtain ⟨hb, hc⟩ := upper_corner_products hn B hB m
    apply Subtype.ext
    change (1 + Matrix.single p q m) * B.1 = B.1 * (1 + Matrix.single p q m)
    simp [p, q, Matrix.add_mul, Matrix.mul_add, hb, hc]

private theorem corner_zero {n : ℕ} (hn : 2 ≤ n) : cornerSL hn 0 = 1 := by
  apply Subtype.ext
  change (1 + Matrix.single (firstIndex hn) (lastIndex hn) 0 : Matrix (Fin n) (Fin n) ℤ) = 1
  simp

private theorem corner_add {n : ℕ} (hn : 2 ≤ n) (m k : ℤ) :
    cornerSL hn m * cornerSL hn k = cornerSL hn (m + k) := by
  apply Subtype.ext
  let p := firstIndex hn
  let q := lastIndex hn
  have hqp : q ≠ p := (first_lt_last hn).ne.symm
  change (1 + Matrix.single p q m) * (1 + Matrix.single p q k) =
    1 + Matrix.single p q (m + k)
  simp [Matrix.mul_add, Matrix.add_mul, hqp, Matrix.single_add,
    add_assoc]

private theorem corner_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (cornerSL hn) := by
  intro m k h
  let p := firstIndex hn
  let q := lastIndex hn
  have h' := congrArg (fun A : SpecialLinearGroup (Fin n) ℤ => A.1 p q) h
  change (1 + Matrix.single p q m) p q = (1 + Matrix.single p q k) p q at h'
  simpa [Matrix.add_apply, Matrix.one_apply_ne (first_lt_last hn).ne] using h'

private theorem corner_zpow {n : ℕ} (hn : 2 ≤ n) (m k : ℤ) :
    cornerSL hn m ^ k = cornerSL hn (m * k) := by
  let f : Multiplicative ℤ →* SpecialLinearGroup (Fin n) ℤ :=
    { toFun := fun x => cornerSL hn x.toAdd
      map_one' := corner_zero hn
      map_mul' := fun x y => (corner_add hn x.toAdd y.toAdd).symm }
  change f (Multiplicative.ofAdd m) ^ k = _
  rw [← map_zpow]
  change cornerSL hn (k • m) = cornerSL hn (m * k)
  simp [mul_comm]

private theorem corner_generators {n : ℕ} (hn : 2 ≤ n)
    (A : SpecialLinearGroup (Fin n) ℤ) :
    (InCenterU A ∧ ∀ B : SpecialLinearGroup (Fin n) ℤ, InCenterU B → ∃ k : ℤ, B = A ^ k) ↔
      (A = cornerSL hn 1 ∨ A = cornerSL hn (-1)) := by
  constructor
  · rintro ⟨hA, hgen⟩
    obtain ⟨a, rfl⟩ := (center_iff hn A).mp hA
    obtain ⟨k, hk⟩ := hgen (cornerSL hn 1) ((center_iff hn _).mpr ⟨1, rfl⟩)
    rw [corner_zpow] at hk
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (corner_injective hn hk.symm) with ha | ha
    · exact Or.inl (congrArg (cornerSL hn) ha)
    · exact Or.inr (congrArg (cornerSL hn) ha)
  · rintro (rfl | rfl)
    · refine ⟨(center_iff hn _).mpr ⟨1, rfl⟩, ?_⟩
      intro B hB
      obtain ⟨b, rfl⟩ := (center_iff hn B).mp hB
      exact ⟨b, by simp [corner_zpow]⟩
    · refine ⟨(center_iff hn _).mpr ⟨-1, rfl⟩, ?_⟩
      intro B hB
      obtain ⟨b, rfl⟩ := (center_iff hn B).mp hB
      exact ⟨-b, by rw [corner_zpow, neg_mul_neg, one_mul]⟩

private theorem big_cell_preserved {n : ℕ} (hn : 2 ≤ n)
    (g : SpecialLinearGroup (Fin n) ℤ) (m : ℤ) :
    InBruhatBigCell g → InBruhatBigCell (g * cornerSL hn m) := by
  rintro ⟨L, D, U, hL, hD, hU, rfl⟩
  refine ⟨L, D, U * cornerSL hn m, hL, hD, ?_, mul_assoc _ _ _⟩
  let p := firstIndex hn
  let q := lastIndex hn
  have hmat : (U * cornerSL hn m).1 = U.1 + Matrix.single p q m := by
    change U.1 * (1 + Matrix.single p q m) = _
    simp [p, q, Matrix.mul_add, (upper_corner_products hn U hU m).1]
  have hpq : p < q := first_lt_last hn
  constructor
  · intro i
    rw [hmat, Matrix.add_apply, hU.1, single_zero_on_lower hpq le_rfl, add_zero]
  · intro i j hji
    rw [hmat, Matrix.add_apply, hU.2 i j hji, single_zero_on_lower hpq hji.le, add_zero]

private theorem highest_root {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    IsHighestPosRoot i j ↔ i = firstIndex hn ∧ j = lastIndex hn := by
  constructor
  · rintro ⟨_, hj, hi⟩
    exact ⟨le_antisymm (le_of_not_gt (hi _)) (first_le hn i),
      le_antisymm (le_last hn j) (le_of_not_gt (hj _))⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨first_lt_last hn, fun k => not_lt_of_ge (le_last hn k),
      fun k => not_lt_of_ge (first_le hn k)⟩

private theorem elementary_commutator {n : ℕ} (hn : 2 ≤ n) (k : Fin n)
    (hpk : firstIndex hn < k) (hkq : k < lastIndex hn) (m : ℤ) :
    let x := elemSL (firstIndex hn) k hpk.ne 1
    let y := elemSL k (lastIndex hn) hkq.ne m
    x * y * x⁻¹ * y⁻¹ = cornerSL hn m := by
  dsimp
  apply (mul_inv_eq_iff_eq_mul).2
  apply (mul_inv_eq_iff_eq_mul).2
  apply Subtype.ext
  let p := firstIndex hn
  let q := lastIndex hn
  have hqp : q ≠ p := (first_lt_last hn).ne.symm
  have hqk : q ≠ k := hkq.ne.symm
  change (1 + Matrix.single p k 1) * (1 + Matrix.single k q m) =
    (1 + Matrix.single p q m) * (1 + Matrix.single k q m) * (1 + Matrix.single p k 1)
  simp [Matrix.mul_add, Matrix.add_mul, hqp, hqk,
    add_assoc, add_comm, add_left_comm]

private theorem weyl_matrix {n : ℕ} (hn : 2 ≤ n) :
    (weylTheta hn).1 =
      1 + Matrix.single (firstIndex hn) (lastIndex hn) 1
        - Matrix.single (lastIndex hn) (firstIndex hn) 1
        - Matrix.single (firstIndex hn) (firstIndex hn) 1
        - Matrix.single (lastIndex hn) (lastIndex hn) 1 := by
  let p := firstIndex hn
  let q := lastIndex hn
  have hqp : q ≠ p := (first_lt_last hn).ne.symm
  change (1 + Matrix.single p q 1) * (1 + Matrix.single q p (-1)) *
      (1 + Matrix.single p q 1) =
    1 + Matrix.single p q 1 - Matrix.single q p 1 -
      Matrix.single p p 1 - Matrix.single q q 1
  simp [Matrix.mul_add, Matrix.add_mul, hqp]
  simp only [← Matrix.single_neg]
  abel

private theorem weyl_conjugates {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    weylTheta hn * cornerSL hn m * (weylTheta hn)⁻¹ = oppCornerSL hn (-m) := by
  apply (mul_inv_eq_iff_eq_mul).2
  apply Subtype.ext
  let p := firstIndex hn
  let q := lastIndex hn
  have hpq : p ≠ q := (first_lt_last hn).ne
  have hqp := hpq.symm
  change (weylTheta hn).1 * (1 + Matrix.single p q m) =
    (1 + Matrix.single q p (-m)) * (weylTheta hn).1
  rw [weyl_matrix]
  change (1 + Matrix.single p q 1 - Matrix.single q p 1 -
      Matrix.single p p 1 - Matrix.single q q 1) * (1 + Matrix.single p q m) =
    (1 + Matrix.single q p (-m)) * (1 + Matrix.single p q 1 - Matrix.single q p 1 -
      Matrix.single p p 1 - Matrix.single q q 1)
  simp [Matrix.mul_add, Matrix.add_mul, mul_sub, sub_mul, hpq, hqp]
  simp only [← Matrix.single_neg]
  abel

private theorem weyl_fourth_power {n : ℕ} (hn : 2 ≤ n) :
    weylTheta hn ^ (4 : ℕ) = 1 := by
  let p := firstIndex hn
  let q := lastIndex hn
  have hpq : p ≠ q := (first_lt_last hn).ne
  have hqp := hpq.symm
  let P : Matrix (Fin n) (Fin n) ℤ := Matrix.single p p 1
  let Q : Matrix (Fin n) (Fin n) ℤ := Matrix.single q q 1
  have hsq : (weylTheta hn ^ (2 : ℕ)).1 = 1 - P - P - Q - Q := by
    rw [pow_two]
    change (weylTheta hn).1 * (weylTheta hn).1 = _
    rw [weyl_matrix]
    simp [P, Q, p, q, Matrix.mul_add, Matrix.add_mul, mul_sub, sub_mul,
      show firstIndex hn ≠ lastIndex hn from hpq, show lastIndex hn ≠ firstIndex hn from hqp]
    abel
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
  apply Subtype.ext
  change (weylTheta hn ^ (2 : ℕ)).1 * (weylTheta hn ^ (2 : ℕ)).1 = 1
  rw [hsq]
  simp [P, Q, mul_sub, sub_mul, hpq, hqp]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_337751.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ hn A => center_iff hn A
  · exact fun _ hn => ⟨corner_zero hn, corner_add hn, corner_injective hn, corner_generators hn⟩
  · intro n hn k hk0 hkn m
    have hn' : 2 ≤ n := by omega
    exact elementary_commutator hn' k hk0 hkn m
  · exact fun _ hn => ⟨weyl_conjugates hn, weyl_fourth_power hn⟩
  · exact fun _ hn g m => big_cell_preserved hn g m
  · exact fun _ hn i j => highest_root hn i j
