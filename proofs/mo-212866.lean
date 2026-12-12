import OMAStatements.S_mo_212866
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_212866

namespace OMA.P_mo_212866

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]

lemma mc (μ : S →ₗ[R] S →ₗ[R] S) (x y z : S) :
    assocDefect μ x y z = 0 ↔ hochDiff2 μ x y z = gerstComp μ μ x y z := by
  simp only [assocDefect, hochDiff2, gerstComp, LinearMap.map_add₂, LinearMap.add_apply, map_add,
    add_mul, mul_add]
  constructor <;> intro h <;> linear_combination (norm := noncomm_ring) -h

lemma obstruction (J M : Submodule R S) (μ : S →ₗ[R] S →ₗ[R] S)
    (hμ : ∀ x y, μ x y ∈ M) (hA : ∀ x y z, assocDefect μ x y z ∈ J)
    (hJ : ∀ x j, j ∈ J → μ x j = 0 ∧ μ j x = 0)
    (hM : ∀ m, m ∈ M → ∀ x y,
      assocDefect μ m x y = 0 ∧ assocDefect μ x m y = 0 ∧ assocDefect μ x y m = 0)
    (x y z w : S) : hochDiff3 (assocDefect μ) x y z w = 0 := by
  let p := LinearMap.mul R S + μ
  let A := assocDefect μ
  have ha (a b c : S) : A a b c = p (p a b) c - p a (p b c) := rfl
  have hp (a b : S) : p a b = a * b + μ a b := rfl
  have add₁ (a b c d : S) : A (a + b) c d = A a c d + A b c d := by
    simp only [ha, LinearMap.map_add₂, LinearMap.add_apply]; abel
  have add₂ (a b c d : S) : A a (b + c) d = A a b d + A a c d := by
    simp only [ha, LinearMap.map_add₂, LinearMap.add_apply, map_add]; abel
  have add₃ (a b c d : S) : A a b (c + d) = A a b c + A a b d := by
    simp only [ha, map_add]; abel
  have pentagon :
      p x (A y z w) - A (p x y) z w + A x (p y z) w - A x y (p z w) +
        p (A x y z) w = 0 := by
    simp only [ha, map_sub, LinearMap.map_sub₂, LinearMap.sub_apply]
    abel
  rw [hp x (A y z w), hp (A x y z) w, (hJ x _ (hA y z w)).1,
    (hJ w _ (hA x y z)).2, add_zero, add_zero,
    hp x y, hp y z, hp z w, add₁, add₂, add₃] at pentagon
  dsimp only [A] at pentagon
  rw [(hM _ (hμ x y) z w).1, (hM _ (hμ y z) x w).2.1, (hM _ (hμ z w) x y).2.2,
    add_zero, add_zero, add_zero] at pentagon
  exact pentagon

lemma shift (J M : Submodule R S) (hJM : J ≤ M) (μ η : S →ₗ[R] S →ₗ[R] S)
    (hμ : ∀ x y, μ x y ∈ M) (hJ : ∀ x j, j ∈ J → μ x j = 0 ∧ μ j x = 0)
    (hη : ∀ x y, η x y ∈ J) (hM : ∀ x m, m ∈ M → η x m = 0 ∧ η m x = 0)
    (x y z : S) :
    assocDefect (μ + η) x y z = assocDefect μ x y z - hochDiff2 η x y z := by
  simp only [assocDefect, hochDiff2, LinearMap.add_apply, add_mul, mul_add,
    LinearMap.map_add₂, map_add]
  rw [(hJ z _ (hη x y)).2, (hJ x _ (hη y z)).1,
    (hM z _ (hμ x y)).2, (hM x _ (hμ y z)).1,
    (hM z _ (hJM (hη x y))).2, (hM x _ (hJM (hη y z))).1]
  abel

end OMA.P_mo_212866

open OMA.P_mo_212866

theorem OMA.solution : type_of% @OMA.S_mo_212866.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R S _ _ _ μ
    exact ⟨fun h x y z => (mc μ x y z).mp (h x y z),
      fun h x y z => (mc μ x y z).mpr (h x y z)⟩
  · intro R S _ _ _ μ μ'
    constructor
    · constructor
      · intro h x y z
        have e := congrArg Prod.snd (h x 0 y 0 z 0)
        simp only [mul_zero, zero_mul, add_zero, zero_add] at e
        unfold hochDiff2
        linear_combination (norm := noncomm_ring) -e
      · intro h a₀ a₁ b₀ b₁ c₀ c₁
        apply Prod.ext
        · exact mul_assoc _ _ _
        · dsimp only
          have e := h a₀ b₀ c₀
          unfold hochDiff2 at e
          linear_combination (norm := noncomm_ring) -e
    · intro φ
      constructor
      · intro h x y
        have e := congrArg Prod.snd (h x 0 y 0)
        simp only [mul_zero, zero_mul, add_zero, zero_add] at e
        unfold hochDiff1
        linear_combination (norm := noncomm_ring) e
      · intro h a₀ a₁ b₀ b₁
        apply Prod.ext
        · rfl
        · dsimp only
          have e := h a₀ b₀
          unfold hochDiff1 at e
          linear_combination (norm := noncomm_ring) e
  · intro R S _ _ _ J M hJM μ hμ hA hJ hM
    have hs η hη hηM := shift J M hJM μ η hμ hJ hη hηM
    refine ⟨obstruction J M μ hμ hA hJ hM, hs, ?_⟩
    constructor
    · rintro ⟨η, hη, hηM, e⟩
      exact ⟨η, hη, hηM, fun x y z =>
        sub_eq_zero.mp ((hs η hη hηM x y z).symm.trans (e x y z))⟩
    · rintro ⟨η, hη, hηM, e⟩
      exact ⟨η, hη, hηM, fun x y z =>
        (hs η hη hηM x y z).trans (sub_eq_zero.mpr (e x y z))⟩
  · intro R S _ _ _ φ N hN
    have hn : (-φ) ^ N = 0 := calc
      (-φ) ^ N = (-1 : Module.End R S) ^ N * φ ^ N := neg_pow φ N
      _ = 0 := by rw [hN, mul_zero]
    simpa only [sub_neg_eq_add, hn, sub_zero] using
      And.intro (mul_neg_geom_sum (-φ) N) (geom_sum_mul_neg (-φ) N)
  · intro R S _ _ _ g μ h
    let p := LinearMap.mul R S + μ
    let q := (p.compl₁₂ g.symm.toLinearMap g.symm.toLinearMap).compr₂ g.toLinearMap
    let ν := q - LinearMap.mul R S
    have hv (x y : S) : ν x y =
        g (g.symm x * g.symm y + μ (g.symm x) (g.symm y)) - x * y := rfl
    have he (x y : S) : x * y + ν x y = g (p (g.symm x) (g.symm y)) := by
      rw [hv]
      change x * y + (g (p (g.symm x) (g.symm y)) - x * y) = _
      abel
    refine ⟨ν, hv, fun x y z => (mc ν x y z).mp ?_⟩
    unfold assocDefect
    rw [he, he, he, he, g.symm_apply_apply, g.symm_apply_apply]
    apply sub_eq_zero.mpr
    apply congrArg g
    exact sub_eq_zero.mp (h (g.symm x) (g.symm y) (g.symm z))
  · intro R L₁ L₂ M₁ M₂ _ _ _ _ _ _ _ _ _ dL brL dM brM f₁ f₂ hd hb x hx
    change (2 : R) • dL x + brL x x = 0 at hx
    change (2 : R) • dM (f₁ x) + brM (f₁ x) (f₁ x) = 0
    simpa only [map_add, LinearMap.map_smul, hd, hb, map_zero] using congrArg f₂ hx
