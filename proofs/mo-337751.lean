import OMAStatements.S_mo_337751
import Mathlib

-- Problem: mo-337751
-- Upstream: https://mathoverflow.net/questions/337751
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_337751

open Matrix OMA.S_mo_337751

variable {n : ℕ}

private theorem same_mul (p q : Fin n) (h : p ≠ q) (a b : ℤ) :
    elemSL p q h a * elemSL p q h b = elemSL p q h (a + b) := by
  apply Subtype.ext
  change (1 + single p q a) * (1 + single p q b) = 1 + single p q (a + b)
  simp [add_mul, mul_add, Matrix.single_mul_single_of_ne, h.symm, Matrix.single_add]
  abel

private theorem elem_zero (p q : Fin n) (h : p ≠ q) :
    elemSL p q h 0 = 1 := by
  apply Subtype.ext
  change 1 + single p q (0 : ℤ) = 1
  simp

private theorem elem_neg (p q : Fin n) (h : p ≠ q) (m : ℤ) :
    (elemSL p q h m)⁻¹ = elemSL p q h (-m) := by
  apply inv_eq_of_mul_eq_one_right
  rw [same_mul, add_neg_cancel, elem_zero]

private theorem elem_inj (p q : Fin n) (h : p ≠ q) :
    Function.Injective (elemSL p q h) := by
  intro a b hab
  have e := congrArg (fun M : SpecialLinearGroup (Fin n) ℤ => M.1 p q) hab
  change (1 + single p q a) p q = (1 + single p q b) p q at e
  simpa using e

private theorem elem_zpow (p q : Fin n) (h : p ≠ q) (m k : ℤ) :
    elemSL p q h m ^ k = elemSL p q h (m * k) := by
  let f : Multiplicative ℤ →* SpecialLinearGroup (Fin n) ℤ :=
    { toFun := fun a => elemSL p q h a.toAdd
      map_one' := elem_zero p q h
      map_mul' := fun a b => (same_mul p q h a.toAdd b.toAdd).symm }
  change f (Multiplicative.ofAdd m) ^ k = f (Multiplicative.ofAdd (m * k))
  rw [Int.ofAdd_mul, map_zpow]

private theorem right_single (A : Matrix (Fin n) (Fin n) ℤ)
    (p q i j : Fin n) (m : ℤ) :
    (A * single p q m) i j = if j = q then A i p * m else 0 := by
  by_cases hj : j = q
  · subst j
    simp
  · simp [hj]

private theorem left_single (A : Matrix (Fin n) (Fin n) ℤ)
    (p q i j : Fin n) (m : ℤ) :
    (single p q m * A) i j = if i = p then m * A q j else 0 := by
  by_cases hi : i = p
  · subst i
    simp
  · simp [hi]

private theorem elem_upper (p q : Fin n) (hpq : p < q) (m : ℤ) :
    IsUpperUni (elemSL p q hpq.ne m) := by
  constructor
  · intro i
    change (1 + single p q m) i i = 1
    have h : ¬(p = i ∧ q = i) := by
      rintro ⟨rfl, rfl⟩
      exact (lt_irrefl _ hpq)
    simp [h]
  · intro i j hij
    change (1 + single p q m) i j = 0
    have h : ¬(p = i ∧ q = j) := by
      rintro ⟨rfl, rfl⟩
      exact (lt_asymm hpq hij)
    simp [h, hij.ne.symm]

private theorem center_elem (p q : Fin n) (hpq : p < q)
    (hp : ∀ i : Fin n, p ≤ i) (hq : ∀ i : Fin n, i ≤ q)
    (A : SpecialLinearGroup (Fin n) ℤ) :
    InCenterU A ↔ ∃ m : ℤ, A = elemSL p q hpq.ne m := by
  constructor
  · rintro ⟨hU, hC⟩
    have hc (a b : Fin n) (hab : a < b) :
        A.1 * single a b (1 : ℤ) = single a b (1 : ℤ) * A.1 := by
      have e := congrArg Subtype.val (hC (elemSL a b hab.ne 1) (elem_upper a b hab 1))
      change A.1 * (1 + single a b (1 : ℤ)) = (1 + single a b (1 : ℤ)) * A.1 at e
      simpa [mul_add, add_mul] using e
    refine ⟨A.1 p q, ?_⟩
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change A.1 i j = (1 + single p q (A.1 p q)) i j
    by_cases hij : i = j
    · subst j
      have h : ¬(p = i ∧ q = i) := fun ⟨a,b⟩ => hpq.ne (a.trans b.symm)
      simp [hU.1, h]
    · by_cases hcorner : p = i ∧ q = j
      · obtain ⟨rfl, rfl⟩ := hcorner
        simp [Matrix.one_apply_ne hpq.ne]
      · have z : A.1 i j = 0 := by
          rcases lt_or_gt_of_ne hij with hl | hl
          · by_cases hj : j = q
            · have hi : i ≠ p := fun e => hcorner ⟨e.symm,hj.symm⟩
              have hip : p < i := lt_of_le_of_ne (hp i) (Ne.symm hi)
              have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M p j) (hc p i hip)
              simpa [right_single, left_single, Ne.symm hij] using e.symm
            · have hjq : j < q := lt_of_le_of_ne (hq j) hj
              have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i q) (hc j q hjq)
              simpa [right_single, left_single, hij] using e
          · exact hU.2 i j hl
        simp [z, hcorner, Matrix.one_apply_ne hij]
  · rintro ⟨m, rfl⟩
    refine ⟨elem_upper p q hpq m, ?_⟩
    intro B hB
    apply Subtype.ext
    change (1 + single p q m) * B.1 = B.1 * (1 + single p q m)
    simp only [add_mul, mul_add, one_mul, mul_one, add_right_inj]
    ext i j
    rw [left_single, right_single]
    by_cases hi : i = p <;> by_cases hj : j = q
    · subst i; subst j
      simp [hB.1]
    · subst i
      have h : j < q := lt_of_le_of_ne (hq j) hj
      simp [hj, hB.2 q j h]
    · subst j
      have h : p < i := lt_of_le_of_ne (hp i) (Ne.symm hi)
      simp [hi, hB.2 i p h]
    · simp [hi,hj]

private theorem corner_center (hn : 2 ≤ n) (A : SpecialLinearGroup (Fin n) ℤ) :
    InCenterU A ↔ ∃ m : ℤ, A = cornerSL hn m := by
  apply center_elem
  · show (0 : ℕ) < n - 1
    omega
  · intro i
    show 0 ≤ i.val
    omega
  · intro i
    show i.val ≤ n - 1
    omega

private theorem corner_group (hn : 2 ≤ n) :
    cornerSL hn 0 = 1 ∧
    (∀ m k : ℤ, cornerSL hn m * cornerSL hn k = cornerSL hn (m + k)) ∧
    Function.Injective (cornerSL hn) ∧
    (∀ A : SpecialLinearGroup (Fin n) ℤ,
      (InCenterU A ∧ ∀ B : SpecialLinearGroup (Fin n) ℤ, InCenterU B → ∃ k : ℤ, B = A ^ k) ↔
        (A = cornerSL hn 1 ∨ A = cornerSL hn (-1))) := by
  have hz (m k : ℤ) : cornerSL hn m ^ k = cornerSL hn (m * k) := elem_zpow _ _ _ m k
  have hi : Function.Injective (cornerSL hn) := by
    unfold cornerSL
    apply elem_inj
  refine ⟨elem_zero _ _ _, fun m k => same_mul _ _ _ m k, hi, ?_⟩
  intro A
  constructor
  · rintro ⟨hC, hgen⟩
    obtain ⟨m, rfl⟩ := (corner_center hn A).mp hC
    obtain ⟨k, hk⟩ := hgen (cornerSL hn 1) ((corner_center hn _).mpr ⟨1,rfl⟩)
    rw [hz] at hk
    have e : 1 = m * k := hi hk
    have h : m ∣ (1 : ℤ) := ⟨k,e⟩
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h) with hm | hm
    · exact Or.inl (congrArg (cornerSL hn) hm)
    · exact Or.inr (congrArg (cornerSL hn) hm)
  · rintro (rfl | rfl)
    · refine ⟨(corner_center hn _).mpr ⟨1,rfl⟩, ?_⟩
      intro B hB
      obtain ⟨m,rfl⟩ := (corner_center hn _).mp hB
      exact ⟨m, by rw [hz, one_mul]⟩
    · refine ⟨(corner_center hn _).mpr ⟨-1,rfl⟩, ?_⟩
      intro B hB
      obtain ⟨m,rfl⟩ := (corner_center hn _).mp hB
      exact ⟨-m, by rw [hz]; simp⟩


private theorem comm_aux (p k q : Fin n) (hpk : p ≠ k) (hkq : k ≠ q) (hpq : p ≠ q)
    (m : ℤ) :
    elemSL p k hpk 1 * elemSL k q hkq m *
      (elemSL p k hpk 1)⁻¹ * (elemSL k q hkq m)⁻¹ = elemSL p q hpq m := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change (1 + single p k (1 : ℤ)) * (1 + single k q m) =
    (1 + single p q m) * (1 + single k q m) * (1 + single p k 1)
  simp [add_mul, mul_add, hkq.symm, hpq.symm]
  abel

private theorem weyl_mat (p q : Fin n) (h : p ≠ q) :
    (elemSL p q h 1 * elemSL q p h.symm (-1) * elemSL p q h 1).1 =
      1 + single p q (1 : ℤ) + single q p (-1) + single p p (-1) + single q q (-1) := by
  change (1 + single p q (1 : ℤ)) * (1 + single q p (-1)) * (1 + single p q 1) =
    1 + single p q 1 + single q p (-1) + single p p (-1) + single q q (-1)
  simp [add_mul, mul_add, h.symm]
  ext i j
  simp only [Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> ring

private theorem weyl_conj (p q : Fin n) (h : p ≠ q) (m : ℤ) :
    let w := elemSL p q h 1 * elemSL q p h.symm (-1) * elemSL p q h 1
    w * elemSL p q h m * w⁻¹ = elemSL q p h.symm (-m) := by
  dsimp only
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change (elemSL p q h 1 * elemSL q p h.symm (-1) * elemSL p q h 1).1 *
      (1 + single p q m) = (1 + single q p (-m)) *
        (elemSL p q h 1 * elemSL q p h.symm (-1) * elemSL p q h 1).1
  rw [weyl_mat]
  simp [add_mul, mul_add, h, h.symm]
  ext i j
  simp only [Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> ring

private theorem weyl_order (p q : Fin n) (h : p ≠ q) :
    (elemSL p q h 1 * elemSL q p h.symm (-1) * elemSL p q h 1) ^ (4 : ℕ) = 1 := by
  apply Subtype.ext
  change ((elemSL p q h 1 * elemSL q p h.symm (-1) * elemSL p q h 1).1) ^ (4 : ℕ) = 1
  rw [weyl_mat]
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  have hs : (1 + single p q (1 : ℤ) + single q p (-1) + single p p (-1) + single q q (-1)) ^ (2 : ℕ) =
      1 + single p p (-2) + single q q (-2) := by
    rw [pow_two]
    simp [add_mul, mul_add, h, h.symm]
    ext i j
    simp only [Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> ring
  rw [hs, pow_two]
  simp [add_mul, mul_add, h, h.symm]
  ext i j
  simp only [Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> ring

private theorem upper_right (p q : Fin n) (hpq : p < q)
    (hq : ∀ i : Fin n, i ≤ q)
    (U : SpecialLinearGroup (Fin n) ℤ) (hU : IsUpperUni U) (m : ℤ) :
    IsUpperUni (U * elemSL p q hpq.ne m) := by
  constructor
  · intro i
    change (U.1 * (1 + single p q m)) i i = 1
    rw [mul_add, mul_one, Matrix.add_apply, right_single]
    by_cases hi : i = q
    · subst i
      simp [hU.1, hU.2 q p hpq]
    · simp [hU.1, hi]
  · intro i j hij
    change (U.1 * (1 + single p q m)) i j = 0
    rw [mul_add, mul_one, Matrix.add_apply, right_single]
    have hj : j ≠ q := fun e => (not_lt_of_ge (hq i)) (e ▸ hij)
    simp [hU.2 i j hij, hj]

private theorem bruhat (hn : 2 ≤ n) (g : SpecialLinearGroup (Fin n) ℤ) (m : ℤ) :
    InBruhatBigCell g → InBruhatBigCell (g * cornerSL hn m) := by
  rintro ⟨L, D, U, hL, hD, hU, rfl⟩
  refine ⟨L,D,U * cornerSL hn m,hL,hD,?_,by rw [mul_assoc]⟩
  apply upper_right
  · show 0 < n - 1
    omega
  · intro i
    show i.val ≤ n - 1
    omega
  · exact hU

private theorem highest (hn : 2 ≤ n) (i j : Fin n) :
    IsHighestPosRoot i j ↔ i = ⟨0, by omega⟩ ∧ j = ⟨n - 1, by omega⟩ := by
  constructor
  · rintro ⟨_, hj, hi⟩
    have h1 := hi ⟨0, by omega⟩
    have h2 := hj ⟨n - 1, by omega⟩
    change ¬ 0 < i.val at h1
    change ¬ j.val < n - 1 at h2
    constructor <;> apply Fin.ext <;> dsimp <;> omega
  · rintro ⟨rfl,rfl⟩
    constructor
    · show 0 < n - 1
      omega
    · constructor
      · intro k
        change ¬ n - 1 < k.val
        omega
      · intro k
        change ¬ k.val < 0
        omega

end OMA.Aux_mo_337751

open OMA.Aux_mo_337751 in
theorem OMA.solution : type_of% @OMA.S_mo_337751.main := by
  refine ⟨fun _ => corner_center, fun _ => corner_group, ?_, ?_, fun _ => bruhat, fun _ => highest⟩
  · intro n hn k hk0 hkn m
    dsimp only
    apply comm_aux
  · intro n hn
    constructor
    · intro m
      apply weyl_conj
    · apply weyl_order
