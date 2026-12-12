import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2_H2_R1

/-!
Proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R2.H2.R1.H1`.

For any additive abelian group `A` with finite `2`-torsion `{x : A // (2 : ℕ) • x = 0}`:
1. We prove by induction on `k : ℕ` that `T k := {x : A // (2 ^ k : ℕ) • x = 0}` is finite:
   - `k = 0`: `1 • x = 0 ↔ x = 0`, so `T 0` is a subsingleton, hence finite.
   - `k → k + 1`: consider `φ : T (k + 1) → T k` defined by `φ ⟨x, hx⟩ = ⟨2 • x, ...⟩`.
     Every fiber `φ⁻¹({y})` is either empty or, fixing `x₀` with `φ x₀ = y`, injects into
     `{z : A // (2 : ℕ) • z = 0}` via `x ↦ x - x₀` (since `2 • (x - x₀) = 2 • x - 2 • x₀ = 0`).
     Using `Equiv.sigmaFiberEquiv φ`, `T (k + 1)` is equivalent to a sigma type of finite fibers
     over the finite base `T k`, hence is finite.
2. Given a uniform exponent bound `N`, the inclusion `{x : A // ∃ n, (2 ^ n : ℕ) • x = 0} ↪ T N`
   is injective, proving finiteness of the `2`-primary torsion subgroup.
-/

namespace OMA.P_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2_H2_R1_H1

private lemma finite_two_pow_torsion {A : Type} [AddCommGroup A]
    (h2 : Finite {x : A // (2 : ℕ) • x = 0}) :
    ∀ k : ℕ, Finite {x : A // (2 ^ k : ℕ) • x = 0} := by
  intro k
  induction k with
  | zero =>
    have : Subsingleton {x : A // (2 ^ 0 : ℕ) • x = 0} := by
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩
      simp only [pow_zero, one_nsmul] at hx hy
      exact hx.trans hy.symm
    infer_instance
  | succ k ih =>
    have : Finite {x : A // (2 ^ k : ℕ) • x = 0} := ih
    let φ : {x : A // (2 ^ (k + 1) : ℕ) • x = 0} → {y : A // (2 ^ k : ℕ) • y = 0} :=
      fun x => ⟨(2 : ℕ) • x.1, by
        rw [← mul_nsmul', ← pow_succ]
        exact x.2⟩
    have hfib : ∀ y : {y : A // (2 ^ k : ℕ) • y = 0}, Finite {x // φ x = y} := by
      intro y
      by_cases hne : Nonempty {x // φ x = y}
      · obtain ⟨x₀⟩ := hne
        haveI := h2
        refine Finite.of_injective
          (f := fun x : {x // φ x = y} =>
            (⟨x.1.1 - x₀.1.1, by
              have h1 : (2 : ℕ) • x.1.1 = y.1 := congrArg Subtype.val x.2
              have h2' : (2 : ℕ) • x₀.1.1 = y.1 := congrArg Subtype.val x₀.2
              rw [nsmul_sub, h1, h2', sub_self]⟩ : {z : A // (2 : ℕ) • z = 0})) ?_
        intro a b hab
        have hval : a.1.1 - x₀.1.1 = b.1.1 - x₀.1.1 := congrArg Subtype.val hab
        exact Subtype.ext (Subtype.ext (sub_left_inj.mp hval))
      · haveI : IsEmpty {x // φ x = y} := not_nonempty_iff.mp hne
        infer_instance
    haveI := hfib
    exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv φ)

end OMA.P_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2_H2_R1_H1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2_H2_R1.H1 := by
  intro A _ h2 ⟨N, hN⟩
  have : Finite {x : A // (2 ^ N : ℕ) • x = 0} :=
    OMA.P_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2_H2_R1_H1.finite_two_pow_torsion h2 N
  refine Finite.of_injective
    (f := fun x : {x : A // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0} => (⟨x.1, hN x.1 x.2⟩ : {x : A // (2 ^ N : ℕ) • x = 0})) ?_
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hval : a = b := congrArg (fun y : {x : A // (2 ^ N : ℕ) • x = 0} => y.1) hab
  exact Subtype.ext hval
