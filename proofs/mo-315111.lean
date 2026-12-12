import OMAStatements.S_mo_315111

namespace OMA.S_mo_315111.Proof

open OMA.S_mo_315111

private theorem sq_nonneg' (x : ℤ) : 0 ≤ x ^ 2 := by
  by_cases h : 0 ≤ x
  · have h1 := Int.mul_nonneg h h
    have h2 : x ^ 2 = x * x := by ring
    omega
  · have h1 := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    have h2 : x ^ 2 = (-x) * (-x) := by ring
    omega

private theorem sq_eq_zero_iff' (x : ℤ) : x ^ 2 = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : x * x = 0 := by
      calc
        x * x = x ^ 2 := by ring
        _ = 0 := h
    exact mul_self_eq_zero.mp h1
  · intro h
    rw [h]
    ring

private theorem sq_ge_one_of_ne_zero {x : ℤ} (hx : x ≠ 0) : 1 ≤ x ^ 2 := by
  have hnn := sq_nonneg' x
  have hne : x ^ 2 ≠ 0 := fun h => hx ((sq_eq_zero_iff' x).mp h)
  omega

private theorem sq_ge_four_of_abs_ge_two {x : ℤ} (hx : x ≤ -2 ∨ 2 ≤ x) : 4 ≤ x ^ 2 := by
  cases hx with
  | inl h =>
    have h1 : 0 ≤ (-x) - 2 := by omega
    have h2 : 0 ≤ (-x) + 2 := by omega
    have h3 := Int.mul_nonneg h1 h2
    have h4 : ((-x) - 2) * ((-x) + 2) = x ^ 2 - 4 := by ring
    omega
  | inr h =>
    have h1 : 0 ≤ x - 2 := by omega
    have h2 : 0 ≤ x + 2 := by omega
    have h3 := Int.mul_nonneg h1 h2
    have h4 : (x - 2) * (x + 2) = x ^ 2 - 4 := by ring
    omega

private theorem nat_mul_eq_one' {m n : ℕ} : m * n = 1 ↔ m = 1 ∧ n = 1 := by
  constructor
  · intro h
    cases m with
    | zero => simp at h
    | succ m' =>
      cases n with
      | zero => simp at h
      | succ n' =>
        cases m' with
        | zero =>
          cases n' with
          | zero => exact ⟨rfl, rfl⟩
          | succ _ => simp at h
        | succ _ =>
          simp [Nat.add_mul, Nat.mul_add] at h
          omega
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem kunneth_props :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        kunnethProduct m n = (m * n, 0, 0) ∧
        2 * eulerChar (kunnethProduct m n) = productSelfInter m n ∧
        ((kunnethProduct m n).1 = 1 ↔ m = 1 ∧ n = 1) ∧
        (productSelfInter m n = 2 ↔ m = 1 ∧ n = 1)) ∧
    (kunnethProduct 1 1 = (1, 0, 0) ∧ productSelfInter 1 1 = 2) := by
  refine ⟨?_, ⟨rfl, rfl⟩⟩
  intro m n _ _
  have hk : kunnethProduct m n = (m * n, 0, 0) := by
    unfold kunnethProduct ellipticCohom
    simp
  refine ⟨hk, ?_, ?_, ?_⟩
  · rw [hk]
    unfold eulerChar productSelfInter
    simp only [Nat.cast_mul, Nat.cast_zero, sub_zero, add_zero]
    ring
  · rw [hk]
    exact nat_mul_eq_one'
  · unfold productSelfInter
    constructor
    · intro h
      have hmn_int : ((m * n : ℕ) : ℤ) = 1 := by
        rw [Nat.cast_mul]
        have h2 : 2 * ((m : ℤ) * (n : ℤ)) = 2 := by
          calc
            2 * ((m : ℤ) * (n : ℤ)) = 2 * (m : ℤ) * (n : ℤ) := by ring
            _ = 2 := h
        omega
      have hmn : m * n = 1 := Int.ofNat.inj hmn_int
      exact nat_mul_eq_one'.mp hmn
    · rintro ⟨rfl, rfl⟩
      rfl

private theorem pullback_functoriality :
    (∀ (g : Mat2) (H : Herm2) (x y : ZSqrtNeg5),
        hermEval (hermPullback g H) x y = hermEval H (matAct g x y).1 (matAct g x y).2) ∧
    (∀ (g : Mat2) (H : Herm2),
        hermDet (hermPullback g H) = zNorm (matDet g) * hermDet H) := by
  constructor
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ ⟨ha, ⟨r1, r2⟩, hc⟩ ⟨x1, x2⟩ ⟨y1, y2⟩
    unfold hermPullback
    unfold hermEval matAct zAdd zMul zConj zNorm
    dsimp only
    ring
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ ⟨ha, ⟨r1, r2⟩, hc⟩
    unfold hermDet hermPullback hermEval matDet zAdd zNeg zMul zConj zNorm
    dsimp only
    ring

private theorem f1_props (u v : ℤ) :
    0 ≤ 2 * u ^ 2 - 10 * u * v + 15 * v ^ 2 ∧
    (2 * u ^ 2 - 10 * u * v + 15 * v ^ 2 = 0 ↔ u = 0 ∧ v = 0) ∧
    2 * u ^ 2 - 10 * u * v + 15 * v ^ 2 ≠ 1 := by
  have hid : 2 * (2 * u ^ 2 - 10 * u * v + 15 * v ^ 2) = (2 * u - 5 * v) ^ 2 + 5 * v ^ 2 := by ring
  have h1 := sq_nonneg' (2 * u - 5 * v)
  have h2 := sq_nonneg' v
  refine ⟨by omega, ?_, ?_⟩
  · constructor
    · intro h0
      have hv2 : v ^ 2 = 0 := by omega
      have hv : v = 0 := (sq_eq_zero_iff' v).mp hv2
      have hu2 : (2 * u - 5 * v) ^ 2 = 0 := by omega
      have hu : 2 * u - 5 * v = 0 := (sq_eq_zero_iff' _).mp hu2
      exact ⟨by omega, hv⟩
    · rintro ⟨rfl, rfl⟩
      ring
  · intro h1eq
    by_cases hv : v = 0
    · rw [hv] at h1eq
      have heven : 2 * u ^ 2 = 1 := by
        calc
          2 * u ^ 2 = 2 * u ^ 2 - 10 * u * 0 + 15 * 0 ^ 2 := by ring
          _ = 1 := h1eq
      omega
    · have hv2 : 1 ≤ v ^ 2 := sq_ge_one_of_ne_zero hv
      omega

private theorem f2_props (u v : ℤ) :
    0 ≤ 10 * u ^ 2 + 10 * u * v + 3 * v ^ 2 ∧
    (10 * u ^ 2 + 10 * u * v + 3 * v ^ 2 = 0 ↔ u = 0 ∧ v = 0) ∧
    10 * u ^ 2 + 10 * u * v + 3 * v ^ 2 ≠ 1 := by
  have hid : 10 * (10 * u ^ 2 + 10 * u * v + 3 * v ^ 2) = (10 * u + 5 * v) ^ 2 + 5 * v ^ 2 := by ring
  have h1 := sq_nonneg' (10 * u + 5 * v)
  have h2 := sq_nonneg' v
  refine ⟨by omega, ?_, ?_⟩
  · constructor
    · intro h0
      have hv2 : v ^ 2 = 0 := by omega
      have hv : v = 0 := (sq_eq_zero_iff' v).mp hv2
      have hu2 : (10 * u + 5 * v) ^ 2 = 0 := by omega
      have hu : 10 * u + 5 * v = 0 := (sq_eq_zero_iff' _).mp hu2
      exact ⟨by omega, hv⟩
    · rintro ⟨rfl, rfl⟩
      ring
  · intro h1eq
    by_cases hv0 : v = 0
    · rw [hv0] at h1eq
      have h10 : 10 * u ^ 2 = 1 := by
        calc
          10 * u ^ 2 = 10 * u ^ 2 + 10 * u * 0 + 3 * 0 ^ 2 := by ring
          _ = 1 := h1eq
      omega
    · by_cases hv1 : v = 1
      · rw [hv1] at h1eq
        have hsq : 1 ≤ (2 * u + 1) ^ 2 := sq_ge_one_of_ne_zero (by omega)
        have h4 : 4 * (10 * u ^ 2 + 10 * u * 1 + 3 * 1 ^ 2) = 10 * (2 * u + 1) ^ 2 + 2 := by ring
        omega
      · by_cases hvm1 : v = -1
        · rw [hvm1] at h1eq
          have hsq : 1 ≤ (2 * u - 1) ^ 2 := sq_ge_one_of_ne_zero (by omega)
          have h4 : 4 * (10 * u ^ 2 + 10 * u * (-1) + 3 * (-1) ^ 2) = 10 * (2 * u - 1) ^ 2 + 2 := by
            ring
          omega
        · have hv2 : 4 ≤ v ^ 2 := sq_ge_four_of_abs_ge_two (by omega)
          omega

private theorem pol_comparison :
    hermDet prodPol = 1 ∧
    (∀ x y : ZSqrtNeg5, 0 ≤ hermEval prodPol x y ∧
      (hermEval prodPol x y = 0 ↔ x = ⟨0, 0⟩ ∧ y = ⟨0, 0⟩)) ∧
    hermEval prodPol ⟨1, 0⟩ ⟨0, 0⟩ = 1 ∧
    hermDet irredPol = 1 ∧
    (∀ x y : ZSqrtNeg5, 0 ≤ hermEval irredPol x y ∧
      (hermEval irredPol x y = 0 ↔ x = ⟨0, 0⟩ ∧ y = ⟨0, 0⟩)) ∧
    (∀ x y : ZSqrtNeg5, hermEval irredPol x y ≠ 1) ∧
    (¬ ∃ g : Mat2, hermPullback g irredPol = prodPol) := by
  have hirred_split : ∀ (x1 x2 y1 y2 : ℤ),
      hermEval irredPol ⟨x1, x2⟩ ⟨y1, y2⟩ =
        (2 * x1 ^ 2 - 10 * x1 * y2 + 15 * y2 ^ 2) + (10 * x2 ^ 2 + 10 * x2 * y1 + 3 * y1 ^ 2) := by
    intro x1 x2 y1 y2
    unfold hermEval irredPol zMul zConj zNorm
    dsimp only
    ring
  have hirred_ne1 : ∀ x y : ZSqrtNeg5, hermEval irredPol x y ≠ 1 := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    rw [hirred_split]
    obtain ⟨h1nn, _, h1ne⟩ := f1_props x1 y2
    obtain ⟨h2nn, _, h2ne⟩ := f2_props x2 y1
    omega
  refine ⟨rfl, ?_, rfl, rfl, ?_, hirred_ne1, ?_⟩
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    have hval : hermEval prodPol ⟨x1, x2⟩ ⟨y1, y2⟩ =
        x1 ^ 2 + 5 * x2 ^ 2 + y1 ^ 2 + 5 * y2 ^ 2 := by
      unfold hermEval prodPol zMul zConj zNorm
      dsimp only
      ring
    rw [hval]
    have hx1 := sq_nonneg' x1
    have hx2 := sq_nonneg' x2
    have hy1 := sq_nonneg' y1
    have hy2 := sq_nonneg' y2
    refine ⟨by omega, ?_⟩
    constructor
    · intro h0
      have e1 : x1 = 0 := (sq_eq_zero_iff' x1).mp (by omega)
      have e2 : x2 = 0 := (sq_eq_zero_iff' x2).mp (by omega)
      have e3 : y1 = 0 := (sq_eq_zero_iff' y1).mp (by omega)
      have e4 : y2 = 0 := (sq_eq_zero_iff' y2).mp (by omega)
      subst e1 e2 e3 e4
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      cases h1; cases h2
      ring
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    rw [hirred_split]
    obtain ⟨h1nn, h1z, _⟩ := f1_props x1 y2
    obtain ⟨h2nn, h2z, _⟩ := f2_props x2 y1
    refine ⟨by omega, ?_⟩
    constructor
    · intro h0
      have ⟨e1, e4⟩ := h1z.mp (by omega)
      have ⟨e2, e3⟩ := h2z.mp (by omega)
      subst e1 e2 e3 e4
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      cases h1; cases h2
      ring
  · rintro ⟨g, hg⟩
    have h1 : hermEval prodPol ⟨1, 0⟩ ⟨0, 0⟩ = 1 := rfl
    rw [← hg, pullback_functoriality.1] at h1
    exact hirred_ne1 _ _ h1

end OMA.S_mo_315111.Proof

theorem OMA.solution : type_of% @OMA.S_mo_315111.main :=
  ⟨OMA.S_mo_315111.Proof.kunneth_props,
   OMA.S_mo_315111.Proof.pullback_functoriality,
   OMA.S_mo_315111.Proof.pol_comparison⟩
