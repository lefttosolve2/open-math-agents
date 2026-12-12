import OMAStatements.S_mo_108714
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions

-- Reduction mo-108714.R1 of Embeddings of hyperbolic $n$-manifolds in $R^{n+2}$
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_108714_R1

open Set OMA.S_mo_108714

private theorem height_gap {n : ℕ} {Γ : Subgroup (Euclidean n ≃ₜ Euclidean n)}
    {K : Set (Euclidean n)} (hK : IsCompact K)
    {f : Euclidean n → Euclidean (n + 1)} {h : Euclidean n → ℝ}
    (hf : Continuous f) (hh : Continuous h) (hinv : ∀ (g : Γ) x, f (g.val x) = f x)
    (hloc : ∀ x, ∃ U : Set (Euclidean n), IsOpen U ∧ x ∈ U ∧ InjOn f U)
    (hsep : ∀ x y, f x = f y → h x = h y → ∃ g : Γ, g.val x = y) :
    ∃ δ > (0 : ℝ), ∀ x ∈ K, ∀ y ∈ K, f x = f y →
      (¬ ∃ g : Γ, g.val x = y) → δ ≤ dist (h x) (h y) := by
  let W : Set (Euclidean n × Euclidean n) :=
    ⋃ (g : Γ) (U : Set (Euclidean n)) (_ : IsOpen U) (_ : InjOn f U),
      U ×ˢ (g.val.symm ⁻¹' U)
  have hW : IsOpen W := isOpen_iUnion fun g => isOpen_iUnion fun U =>
    isOpen_iUnion fun hU => isOpen_iUnion fun _ => hU.prod (hU.preimage g.val.symm.continuous)
  have hmem {x y : Euclidean n} (hxy : f x = f y) :
      (x, y) ∈ W ↔ ∃ g : Γ, g.val x = y := by
    change (x, y) ∈ ⋃ (g : Γ) (U : Set (Euclidean n)) (_ : IsOpen U) (_ : InjOn f U),
      U ×ˢ (g.val.symm ⁻¹' U) ↔ _
    simp only [mem_iUnion, mem_prod, mem_preimage]
    constructor
    · rintro ⟨g, U, _, hU, hx, hy⟩
      have heq : f x = f (g.val.symm y) := by
        rw [hxy, ← hinv g (g.val.symm y), g.val.apply_symm_apply]
      exact ⟨g, by rw [hU hx hy heq, g.val.apply_symm_apply]⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨U, hU, hx, hi⟩ := hloc x
      exact ⟨g, U, hU, hi, hx, by simpa using hx⟩
  let C : Set (Euclidean n × Euclidean n) :=
    ((K ×ˢ K) ∩ {p | f p.1 = f p.2}) \ W
  have hC : IsCompact C := ((hK.prod hK).inter_right
    (isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd))).diff hW
  by_cases hn : C.Nonempty
  · obtain ⟨p, hp, hm⟩ := hC.exists_isMinOn hn
      ((hh.comp continuous_fst).dist (hh.comp continuous_snd)).continuousOn
    have hd : 0 < dist (h p.1) (h p.2) := dist_pos.mpr fun heq =>
      hp.2 ((hmem hp.1.2).2 (hsep _ _ hp.1.2 heq))
    exact ⟨_, hd, fun x hx y hy hxy ho => hm (show (x, y) ∈ C from
      ⟨⟨⟨hx, hy⟩, hxy⟩, fun hw => ho ((hmem hxy).1 hw)⟩)⟩
  · refine ⟨1, zero_lt_one, fun x hx y hy hxy ho => ?_⟩
    exact (hn ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, fun hw => ho ((hmem hxy).1 hw)⟩).elim

private theorem pair_immersion {n : ℕ} {f : Euclidean n → Euclidean (n + 1)}
    {k : Euclidean n → ℝ} (hf : ContDiff ℝ ⊤ f) (hk : ContDiff ℝ ⊤ k)
    (hi : ∀ x, Function.Injective (fderiv ℝ f x))
    (e : (Euclidean (n + 1) × ℝ) ≃L[ℝ] Euclidean (n + 2)) (x : Euclidean n) :
    Function.Injective (fderiv ℝ (fun y => e (f y, k y)) x) := by
  have hf' := (hf.differentiable (by simp) x).hasFDerivAt
  have hk' := (hk.differentiable (by simp) x).hasFDerivAt
  have hd : HasFDerivAt (fun y => e (f y, k y))
      (e.toContinuousLinearMap.comp ((fderiv ℝ f x).prod (fderiv ℝ k x))) x :=
    e.toContinuousLinearMap.hasFDerivAt.comp x (hf'.prodMk hk')
  rw [hd.fderiv]
  intro a b hab
  exact hi x (congrArg Prod.fst (e.injective hab))

/-- A codimension-one immersion of a closed hyperbolic quotient has a continuous
height that separates its distinct sheets. -/
def H1 : Prop :=
  ∃ (n : ℕ) (Γ : Subgroup (Euclidean n ≃ₜ Euclidean n))
    (K : Set (Euclidean n)) (f : Euclidean n → Euclidean (n + 1)) (h : Euclidean n → ℝ),
    10000 < n ∧ IsHyperbolicAction Γ ∧ IsCompact K ∧
    (∀ x : Euclidean n, ∃ y ∈ K, ∃ g : Γ, g.val y = x) ∧
    ContDiff ℝ ⊤ f ∧ (∀ x, Function.Injective (fderiv ℝ f x)) ∧
    (∀ x, ∃ U : Set (Euclidean n), IsOpen U ∧ x ∈ U ∧ InjOn f U) ∧
    Continuous h ∧ (∀ (g : Γ) x, f (g.val x) = f x ∧ h (g.val x) = h x) ∧
    ∀ x y, f x = f y → h x = h y → ∃ g : Γ, g.val x = y

/-- Continuous real-valued functions on a closed hyperbolic quotient admit
uniform smooth approximation on the covering space by invariant functions. -/
def H2 : Prop :=
  ∀ (n : ℕ) (Γ : Subgroup (Euclidean n ≃ₜ Euclidean n)), IsHyperbolicAction Γ →
    (∃ K : Set (Euclidean n), IsCompact K ∧
      ∀ x : Euclidean n, ∃ y ∈ K, ∃ g : Γ, g.val y = x) →
    ∀ h : Euclidean n → ℝ, Continuous h → (∀ (g : Γ) x, h (g.val x) = h x) →
    ∀ ε > 0, ∃ k : Euclidean n → ℝ, ContDiff ℝ ⊤ k ∧
      (∀ (g : Γ) x, k (g.val x) = k x) ∧ ∀ x, dist (h x) (k x) < ε

theorem main : H1 → H2 → type_of% @OMA.S_mo_108714.main := by
  intro hGeometry hSmooth
  obtain ⟨n, Γ, K, f, h, hn, hΓ, hK, hcover, hf, hImm, hloc, hh, hinv, hsep⟩ := hGeometry
  obtain ⟨δ, hδ, hgap⟩ := height_gap hK hf.continuous hh (fun g x => (hinv g x).1) hloc hsep
  obtain ⟨k, hk, hkinv, hclose⟩ := hSmooth n Γ hΓ ⟨K, hK, hcover⟩ h hh
    (fun g x => (hinv g x).2) (δ / 3) (by positivity)
  let e : (Euclidean (n + 1) × ℝ) ≃L[ℝ] Euclidean (n + 2) :=
    (LinearEquiv.ofFinrankEq _ _ (by
      simp [Module.finrank_prod, Module.finrank_self])).toContinuousLinearEquiv
  refine ⟨n, Γ, fun x => e (f x, k x), hn, hΓ,
    e.contDiff.comp (hf.prodMk hk), pair_immersion hf hk hImm e, ?_, K, hK, hcover⟩
  intro x y
  constructor
  · intro heq
    have hp := e.injective heq
    obtain ⟨a, ha, g, rfl⟩ := hcover x
    obtain ⟨b, hb, j, rfl⟩ := hcover y
    have hf_eq : f a = f b := by simpa only [(hinv g a).1, (hinv j b).1] using congrArg Prod.fst hp
    have hk_eq : k a = k b := by simpa only [hkinv g a, hkinv j b] using congrArg Prod.snd hp
    have ho : ∃ q : Γ, q.val a = b := by
      by_contra hno
      have hbnd := hgap a ha b hb hf_eq hno
      have ht := dist_triangle (h a) (k a) (h b)
      rw [dist_comm (k a) (h b)] at ht
      have hclose_b := hclose b
      rw [← hk_eq] at hclose_b
      linarith [hclose a]
    obtain ⟨q, hq⟩ := ho
    refine ⟨j * q * g⁻¹, ?_⟩
    change ((j.val * q.val) * g.val⁻¹) (g.val a) = j.val b
    rw [Homeomorph.mul_apply, Homeomorph.inv_apply, g.val.symm_apply_apply,
      Homeomorph.mul_apply, hq]
  · rintro ⟨g, rfl⟩
    change e (f x, k x) = e (f (g.val x), k (g.val x))
    rw [(hinv g x).1, hkinv g x]

end OMA.R_mo_108714_R1
