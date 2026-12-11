import OMAStatements.S_mo_420960
import Mathlib

-- Problem: mo-420960
-- Upstream: https://mathoverflow.net/questions/420960
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_420960

open scoped BigOperators
open OMA.S_mo_420960

lemma metric_spectral {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (B g : LinearMap.BilinForm ℝ E)
    (hB : ∀ x y, B x y = B y x)
    (hBp : ∀ x, x ≠ 0 → 0 < B x x)
    (hg : ∀ x y, g x y = g y x)
    (hgp : ∀ x, x ≠ 0 → 0 < g x x) :
    ∃ (A : E →ₗ[ℝ] E) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
      (r : Fin (Module.finrank ℝ E) → ℝ),
      (∀ x y, B (A x) y = g x y) ∧
      (∀ i, 0 ≤ r i) ∧ (∀ i, A (b i) = r i • b i) := by
  classical
  have hn : ∀ x, 0 ≤ B x x := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · exact (hBp x hx).le
  have hnd : B.Nondegenerate :=
    (LinearMap.BilinForm.nondegenerate_iff' B hn ⟨hB⟩).2 hBp
  let A : E →ₗ[ℝ] E := (B.toDual hnd).symm.toLinearMap.comp g
  have hA : ∀ x y, B (A x) y = g x y := by
    intro x y
    exact LinearMap.BilinForm.apply_toDual_symm_apply (hB := hnd) (g x) y
  let c : InnerProductSpace.Core ℝ E :=
    { inner := fun x y => B x y
      conj_inner_symm := by intro x y; simpa using hB y x
      re_inner_nonneg := hn
      add_left := by intro x y z; simp
      smul_left := by intro x y r; simp
      definite := by
        intro x hx
        by_contra h
        exact (ne_of_gt (hBp x h)) hx }
  let _ : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (cd := c)
  let _ : InnerProductSpace ℝ E := InnerProductSpace.ofCore c.toCore
  have hp : A.IsPositive := by
    constructor
    · intro x y
      change B (A x) y = B x (A y)
      rw [hA, hB x (A y), hA, hg]
    · intro x
      change 0 ≤ B (A x) x
      rw [hA]
      by_cases hx : x = 0
      · simp [hx]
      · exact (hgp x hx).le
  let b := hp.isSymmetric.eigenvectorBasis rfl
  let r := hp.isSymmetric.eigenvalues rfl
  refine ⟨A, b.toBasis, r, hA, hp.nonneg_eigenvalues rfl, ?_⟩
  intro i
  exact hp.isSymmetric.apply_eigenvectorBasis rfl i

end OMA.Aux_mo_420960

namespace OMA.Aux_mo_420960

open scoped BigOperators
open OMA.S_mo_420960

noncomputable def nk (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    LinearMap.BilinForm ℝ L := -killingForm ℝ L

section
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

lemma nk_symm (a b : L) : nk L a b = nk L b a := by
  change -killingForm ℝ L a b = -killingForm ℝ L b a
  rw [LieModule.traceForm_comm ℝ L L]

lemma nk_inv (a b c : L) : nk L ⁅a,b⁆ c = nk L a ⁅b,c⁆ := by
  change -killingForm ℝ L ⁅a,b⁆ c = -killingForm ℝ L a ⁅b,c⁆
  rw [LieModule.traceForm_apply_lie_apply ℝ L L]

lemma nk_nonneg (h : ∀ a : L, a ≠ 0 → killingForm ℝ L a a < 0) (a : L) :
    0 ≤ nk L a a := by
  by_cases ha : a = 0
  · simp [ha]
  · exact neg_nonneg.mpr (h a ha).le

variable (θ : L ≃ₗ⁅ℝ⁆ L)

lemma fixed_bracket (x y : tangentSpace θ) : θ ⁅x.val,y.val⁆ = ⁅x.val,y.val⁆ := by
  have hx : θ x.val + x.val = 0 := x.property
  have hy : θ y.val + y.val = 0 := y.property
  rw [LieEquiv.map_lie, eq_neg_of_add_eq_zero_left hx, eq_neg_of_add_eq_zero_left hy,
    neg_lie, lie_neg, neg_neg]

noncomputable def R (x y z w : tangentSpace θ) : ℝ :=
  nk L ⁅x.val,y.val⁆ ⁅z.val,w.val⁆

lemma R_symm (x y z w : tangentSpace θ) : R θ x y z w = R θ z w x y :=
  nk_symm _ _

lemma R_bianchi (x y z w : tangentSpace θ) :
    R θ x y z w = R θ x z y w - R θ x w y z := by
  unfold R
  rw [nk_inv, nk_inv, nk_inv]
  have h : ⁅y.val, ⁅z.val, w.val⁆⁆ = ⁅z.val, ⁅y.val, w.val⁆⁆ -
      ⁅w.val, ⁅y.val, z.val⁆⁆ := by
    rw [leibniz_lie, ← lie_skew ⁅y.val,z.val⁆ w.val]
    abel
  rw [h, map_sub]

variable (g : LinearMap.BilinForm ℝ (tangentSpace θ))
    (A : tangentSpace θ →ₗ[ℝ] tangentSpace θ)

lemma metric_R (hg : isSymmetricMetric θ g)
    (hA : ∀ x y, nk L (A x).val y.val = g x y) (x y z w : tangentSpace θ) :
    curvaturePairing θ g x y z w = R θ x y (A z) w := by
  let a : L := ⁅x.val, y.val⁆
  have ha : θ a = a := fixed_bracket θ x y
  have hz := hA z (isotropyAction θ a ha w)
  change nk L (A z).val ⁅a,w.val⁆ = g z (isotropyAction θ a ha w) at hz
  change -g (isotropyAction θ a ha w) z = nk L a ⁅(A z).val,w.val⁆
  rw [← lie_skew (A z).val w.val, map_neg, ← nk_inv, nk_symm, hz, hg.1]

lemma metric_R_other (hg : isSymmetricMetric θ g)
    (hA : ∀ x y, nk L (A x).val y.val = g x y) (x y z w : tangentSpace θ) :
    curvaturePairing θ g x y z w = R θ x y z (A w) := by
  let a : L := ⁅x.val, y.val⁆
  have ha : θ a = a := fixed_bracket θ x y
  have hw := hA w (isotropyAction θ a ha z)
  change nk L (A w).val ⁅a,z.val⁆ = g w (isotropyAction θ a ha z) at hw
  change -g (isotropyAction θ a ha w) z = nk L a ⁅z.val,(A w).val⁆
  rw [← nk_inv, nk_symm, hw]
  linarith [hg.2.2 a ha w z]

lemma transfer_R (hg : isSymmetricMetric θ g)
    (hA : ∀ x y, nk L (A x).val y.val = g x y) (x y z w : tangentSpace θ) :
    R θ (A x) y z w = R θ x y (A z) w := by
  have h₂ : ∀ p q s t, R θ p q (A s) t = R θ p q s (A t) := by
    intro p q s t
    rw [← metric_R θ g A hg hA, metric_R_other θ g A hg hA]
  have h₁ : ∀ p q s t, R θ (A p) q s t = R θ p (A q) s t := by
    intro p q s t
    rw [R_symm θ (A p) q s t, h₂, R_symm θ s t p (A q)]
  have e₁ := R_bianchi θ (A x) y z w
  have e₂ := R_bianchi θ x (A y) z w
  have e₃ := R_bianchi θ x y (A z) w
  have e₄ := R_bianchi θ x y z (A w)
  rw [h₁ x y z w, h₁ x z y w, h₁ x w y z] at e₁
  rw [h₂ x w y z] at e₂
  rw [← h₂ x y z w, ← h₂ x z y w] at e₄
  rw [h₁ x y z w]
  linarith

end

lemma weighted_nonneg {L : Type*} [AddCommGroup L] [Module ℝ L] {m : ℕ}
    (B : LinearMap.BilinForm ℝ L) (hB : ∀ a, 0 ≤ B a a)
    (v : Fin m → L) (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i)
    (horth : ∀ i j, r i * B (v i) (v j) = r j * B (v i) (v j)) :
    0 ≤ B (∑ i, v i) (∑ j, r j • v j) := by
  have heq : B (∑ i, v i) (∑ j, r j • v j) =
      B (∑ i, Real.sqrt (r i) • v i) (∑ j, Real.sqrt (r j) • v j) := by
    simp only [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : r i = r j
    · rw [h, ← mul_assoc, Real.mul_self_sqrt (hr j)]
    · have hz : B (v j) (v i) = 0 := by
        have ht : (r j - r i) * B (v j) (v i) = 0 := by
          rw [sub_mul, horth, sub_self]
        exact (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr (Ne.symm h))
      rw [hz, mul_zero, mul_zero, mul_zero]
  rw [heq]
  exact hB _

end OMA.Aux_mo_420960

open scoped BigOperators
open OMA.S_mo_420960 OMA.Aux_mo_420960

theorem OMA.solution : type_of% @OMA.S_mo_420960.main := by
  classical
  intro L _ _ _ θ _ hK g hg n x y
  let B : LinearMap.BilinForm ℝ (tangentSpace θ) := (nk L).restrict (tangentSpace θ)
  have hB : ∀ u v, B u v = B v u := fun u v => nk_symm u.val v.val
  have hBp : ∀ u, u ≠ 0 → 0 < B u u := by
    intro u hu
    have hu' : u.val ≠ 0 := fun h => hu (Subtype.ext h)
    exact neg_pos.mpr (hK u.val hu')
  obtain ⟨A,b,r,hA,hr,heig⟩ := metric_spectral B g hB hBp hg.1 hg.2.1
  have hA' : ∀ u v, nk L (A u).val v.val = g u v := hA
  let m := Module.finrank ℝ (tangentSpace θ)
  let t (i : Fin n) (k : Fin m) : tangentSpace θ := b.repr (x i) k • b k
  let v (k : Fin m) : L := ∑ i, ⁅(t i k).val, (y i).val⁆
  have ht : ∀ i, ∑ k, t i k = x i := fun i => b.sum_repr (x i)
  have hAt : ∀ i k, A (t i k) = r k • t i k := by
    intro i k
    simp only [t, map_smul, heig, smul_smul, mul_comm]
  have htA : ∀ i, A (x i) = ∑ k, r k • t i k := by
    intro i
    rw [← ht i, map_sum]
    exact Finset.sum_congr rfl fun k _ => hAt i k
  have ha : (∑ i, ⁅(x i).val,(y i).val⁆) = ∑ k, v k := by
    calc
      _ = ∑ i, ∑ k, ⁅(t i k).val,(y i).val⁆ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← ht i, Submodule.coe_sum, sum_lie]
      _ = _ := Finset.sum_comm
  have haA : (∑ i, ⁅(A (x i)).val,(y i).val⁆) = ∑ k, r k • v k := by
    calc
      _ = ∑ i, ∑ k, r k • ⁅(t i k).val,(y i).val⁆ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [htA i, Submodule.coe_sum, sum_lie]
        simp only [Submodule.coe_smul, smul_lie]
      _ = ∑ k, ∑ i, r k • ⁅(t i k).val,(y i).val⁆ := Finset.sum_comm
      _ = _ := by simp only [v, Finset.smul_sum]
  have horth : ∀ k l, r k * nk L (v k) (v l) = r l * nk L (v k) (v l) := by
    intro k l
    simp only [v, LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have h := transfer_R θ g A hg hA' (t i k) (y i) (t j l) (y j)
    rw [hAt, hAt] at h
    simpa only [R, Submodule.coe_smul, smul_lie, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right] using h
  simp only [metric_R θ g A hg hA', R]
  have hs : nk L (∑ i, ⁅(x i).val,(y i).val⁆)
      (∑ j, ⁅(A (x j)).val,(y j).val⁆) =
      ∑ i, ∑ j, nk L ⁅(x i).val,(y i).val⁆ ⁅(A (x j)).val,(y j).val⁆ := by
    rw [LinearMap.BilinForm.sum_left]
    simp only [LinearMap.BilinForm.sum_right]
  rw [← hs, ha, haA]
  exact weighted_nonneg (nk L) (nk_nonneg hK) v r hr horth
