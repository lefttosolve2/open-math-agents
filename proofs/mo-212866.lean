import OMAStatements.S_mo_212866
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Abel

/-
Crux:
∀ (R S : Type*) [CommRing R] [Ring S] [Algebra R S]
    (J M : Submodule R S) (_ : J ≤ M) (μ : S →ₗ[R] S →ₗ[R] S),
  (∀ x y : S, μ x y ∈ M) →
  (∀ x y z : S, assocDefect μ x y z ∈ J) →
  (∀ x : S, ∀ j ∈ J, μ x j = 0 ∧ μ j x = 0) →
  (∀ m ∈ M, ∀ x y : S,
    assocDefect μ m x y = 0 ∧ assocDefect μ x m y = 0 ∧ assocDefect μ x y m = 0) →
  ∀ x y z w : S, hochDiff3 (assocDefect μ) x y z w = 0.
-/

open OMA.S_mo_212866

private theorem defect_cocycle {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (J M : Submodule R S) (μ : S →ₗ[R] S →ₗ[R] S)
    (hμ : ∀ x y : S, μ x y ∈ M)
    (hAin : ∀ x y z : S, assocDefect μ x y z ∈ J)
    (hJ : ∀ x : S, ∀ j ∈ J, μ x j = 0 ∧ μ j x = 0)
    (hM : ∀ m ∈ M, ∀ x y : S,
      assocDefect μ m x y = 0 ∧ assocDefect μ x m y = 0 ∧ assocDefect μ x y m = 0)
    (x y z w : S) : hochDiff3 (assocDefect μ) x y z w = 0 := by
  let p : S →ₗ[R] S →ₗ[R] S := LinearMap.mul R S + μ
  let A (a b c : S) : S := p (p a b) c - p a (p b c)
  have hp (a b : S) : p a b = a * b + μ a b := rfl
  have hA (a b c : S) : A a b c = assocDefect μ a b c := rfl
  have add_left (a b c d : S) : A (a + b) c d = A a c d + A b c d := by
    dsimp only [A]
    simp only [map_add, LinearMap.add_apply]
    abel
  have add_middle (a b c d : S) : A a (b + c) d = A a b d + A a c d := by
    dsimp only [A]
    simp only [map_add, LinearMap.add_apply]
    abel
  have add_right (a b c d : S) : A a b (c + d) = A a b c + A a b d := by
    dsimp only [A]
    simp only [map_add]
    abel
  -- Expand the five associators of the deformed multiplication.
  have identity : p x (A y z w) - A (p x y) z w + A x (p y z) w -
      A x y (p z w) + p (A x y z) w = 0 := by
    dsimp only [A]
    simp only [map_sub, LinearMap.sub_apply]
    abel
  have h₁ : p x (A y z w) = x * A y z w := by
    rw [hp, (hJ x _ (by rw [hA]; exact hAin y z w)).1, add_zero]
  have h₂ : A (p x y) z w = A (x * y) z w := by
    rw [hp, add_left, hA (μ x y) z w, (hM _ (hμ x y) z w).1, add_zero]
  have h₃ : A x (p y z) w = A x (y * z) w := by
    rw [hp, add_middle, hA x (μ y z) w, (hM _ (hμ y z) x w).2.1, add_zero]
  have h₄ : A x y (p z w) = A x y (z * w) := by
    rw [hp, add_right, hA x y (μ z w), (hM _ (hμ z w) x y).2.2, add_zero]
  have h₅ : p (A x y z) w = A x y z * w := by
    rw [hp, (hJ w _ (by rw [hA]; exact hAin x y z)).2, add_zero]
  rw [h₁, h₂, h₃, h₄, h₅] at identity
  simpa only [hA, hochDiff3] using identity

private theorem defect_eq {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (μ : S →ₗ[R] S →ₗ[R] S) (x y z : S) :
    assocDefect μ x y z = gerstComp μ μ x y z - hochDiff2 μ x y z := by
  simp only [assocDefect, gerstComp, hochDiff2, add_mul, mul_add, map_add,
    LinearMap.add_apply, mul_assoc]
  abel

private theorem defect_zero_iff {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (μ : S →ₗ[R] S →ₗ[R] S) :
    (∀ x y z : S, assocDefect μ x y z = 0) ↔
      (∀ x y z : S, hochDiff2 μ x y z = gerstComp μ μ x y z) := by
  constructor
  · intro h x y z
    have hz := h x y z
    rw [defect_eq, sub_eq_zero] at hz
    exact hz.symm
  · intro h x y z
    rw [defect_eq, sub_eq_zero]
    exact (h x y z).symm

theorem OMA.solution : type_of% @OMA.S_mo_212866.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S _ _ _ μ
    exact defect_zero_iff μ
  · intro R S _ _ _ μ μ'
    constructor
    · let mul₁ : S × S → S × S → S × S :=
        fun p q => (p.1 * q.1, p.1 * q.2 + p.2 * q.1 + μ p.1 q.1)
      have compare (a₀ a₁ b₀ b₁ c₀ c₁ : S) :
          mul₁ (mul₁ (a₀, a₁) (b₀, b₁)) (c₀, c₁) =
            mul₁ (a₀, a₁) (mul₁ (b₀, b₁) (c₀, c₁)) ↔
          hochDiff2 μ a₀ b₀ c₀ = 0 := by
        let l := mul₁ (mul₁ (a₀, a₁) (b₀, b₁)) (c₀, c₁)
        let r := mul₁ (a₀, a₁) (mul₁ (b₀, b₁) (c₀, c₁))
        change l = r ↔ _
        have hfst : l.1 = r.1 := mul_assoc a₀ b₀ c₀
        have hsnd : l.2 - r.2 = -hochDiff2 μ a₀ b₀ c₀ := by
          dsimp only [l, r, mul₁]
          simp only [add_mul, mul_add, mul_assoc, hochDiff2]
          abel
        rw [Prod.ext_iff, and_iff_right hfst, ← sub_eq_zero (a := l.2), hsnd, neg_eq_zero]
      exact ⟨fun h x y z => (compare x 0 y 0 z 0).mp (h x 0 y 0 z 0),
        fun h a₀ a₁ b₀ b₁ c₀ c₁ => (compare a₀ a₁ b₀ b₁ c₀ c₁).mpr (h a₀ b₀ c₀)⟩
    · intro φ
      let f : S × S → S × S := fun p => (p.1, p.2 + φ p.1)
      let mul₁ : S × S → S × S → S × S :=
        fun p q => (p.1 * q.1, p.1 * q.2 + p.2 * q.1 + μ p.1 q.1)
      let mul₂ : S × S → S × S → S × S :=
        fun p q => (p.1 * q.1, p.1 * q.2 + p.2 * q.1 + μ' p.1 q.1)
      have compare (a₀ a₁ b₀ b₁ : S) :
          f (mul₁ (a₀, a₁) (b₀, b₁)) = mul₂ (f (a₀, a₁)) (f (b₀, b₁)) ↔
          μ a₀ b₀ - μ' a₀ b₀ = hochDiff1 φ a₀ b₀ := by
        let l := f (mul₁ (a₀, a₁) (b₀, b₁))
        let r := mul₂ (f (a₀, a₁)) (f (b₀, b₁))
        change l = r ↔ _
        have hfst : l.1 = r.1 := rfl
        have hsnd : l.2 - r.2 = (μ a₀ b₀ - μ' a₀ b₀) - hochDiff1 φ a₀ b₀ := by
          dsimp only [l, r, f, mul₁, mul₂]
          simp only [add_mul, mul_add, hochDiff1]
          abel
        rw [Prod.ext_iff, and_iff_right hfst, ← sub_eq_zero (a := l.2), hsnd, sub_eq_zero]
      exact ⟨fun h x y => (compare x 0 y 0).mp (h x 0 y 0),
        fun h a₀ a₁ b₀ b₁ => (compare a₀ a₁ b₀ b₁).mpr (h a₀ b₀)⟩
  · intro R S _ _ _ J M hJM μ hμ hAin hJ hM
    have vary (η : S →ₗ[R] S →ₗ[R] S) (hη : ∀ x y : S, η x y ∈ J)
        (hηM : ∀ x : S, ∀ m ∈ M, η x m = 0 ∧ η m x = 0) (x y z : S) :
        assocDefect (μ + η) x y z = assocDefect μ x y z - hochDiff2 η x y z := by
      rw [defect_eq, defect_eq μ]
      simp only [gerstComp, hochDiff2, LinearMap.add_apply, map_add, mul_add, add_mul]
      rw [(hJ z _ (hη x y)).2, (hJ x _ (hη y z)).1,
        (hηM z _ (hμ x y)).2, (hηM x _ (hμ y z)).1,
        (hηM z _ (hJM (hη x y))).2, (hηM x _ (hJM (hη y z))).1]
      abel
    refine ⟨defect_cocycle J M μ hμ hAin hJ hM, vary, ?_⟩
    constructor
    · rintro ⟨η, hη, hηM, hzero⟩
      exact ⟨η, hη, hηM, fun x y z =>
        sub_eq_zero.mp ((vary η hη hηM x y z).symm.trans (hzero x y z))⟩
    · rintro ⟨η, hη, hηM, hEq⟩
      refine ⟨η, hη, hηM, fun x y z => ?_⟩
      rw [vary η hη hηM, hEq x y z, sub_self]
  · refine ⟨?_, ?_, ?_⟩
    · intro R S _ _ _ φ N hN
      dsimp only
      have hn : (-φ) ^ N = 0 := by
        rw [neg_pow (R := Module.End R S) φ N, hN, mul_zero]
      constructor
      · simpa only [sub_neg_eq_add, hn, sub_zero] using mul_neg_geom_sum (-φ) N
      · simpa only [sub_neg_eq_add, hn, sub_zero] using geom_sum_mul_neg (-φ) N
    · intro R S _ _ _ g μ h
      let p : S →ₗ[R] S →ₗ[R] S := LinearMap.mul R S + μ
      let q : S →ₗ[R] S →ₗ[R] S :=
        (((p.compr₂ g.toLinearMap).comp g.symm.toLinearMap).flip.comp g.symm.toLinearMap).flip
      let μ' := q - LinearMap.mul R S
      have hμ' (x y : S) :
          μ' x y = g (g.symm x * g.symm y + μ (g.symm x) (g.symm y)) - x * y := rfl
      have hprod (x y : S) :
          x * y + μ' x y = g (g.symm x * g.symm y + μ (g.symm x) (g.symm y)) := by
        rw [hμ']
        abel
      refine ⟨μ', hμ', (defect_zero_iff μ').mp ?_⟩
      intro x y z
      unfold assocDefect
      rw [sub_eq_zero, hprod (x * y + μ' x y) z, hprod x (y * z + μ' y z),
        hprod x y, hprod y z]
      simp only [LinearEquiv.symm_apply_apply]
      exact congrArg g (sub_eq_zero.mp (h (g.symm x) (g.symm y) (g.symm z)))
    · intro R L₁ L₂ M₁ M₂ _ _ _ _ _ _ _ _ _ dL brL dM brM f₁ f₂ hd hb x hx
      change (2 : R) • dL x + brL x x = 0 at hx
      change (2 : R) • dM (f₁ x) + brM (f₁ x) (f₁ x) = 0
      simpa only [map_add, map_smul, map_zero, hd x, hb x x] using congrArg f₂ hx
