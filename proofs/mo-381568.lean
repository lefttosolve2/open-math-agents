import OMAStatements.S_mo_381568
import Mathlib
-- Credit: @pankajarm

open Filter Topology

namespace OMA.S_mo_381568

lemma isUnit_inj {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {T : Op F} (h : IsUnit T) :
    Function.Injective T := by
  obtain ⟨u, rfl⟩ := h
  intro a b hab
  have h1 : ∀ z, ((↑u⁻¹ : Op F) * ↑u) z = z := by
    intro z; rw [Units.inv_mul]; rfl
  have := congrArg (fun z => (↑u⁻¹ : Op F) z) hab
  have ha := h1 a
  have hb := h1 b
  simp only [ContinuousLinearMap.mul_apply] at ha hb this
  rw [← ha, ← hb, this]

lemma isUnit_of_inj {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (T : Op F) (h : Function.Injective T) : IsUnit T := by
  have hs : Function.Surjective (T : F →ₗ[ℂ] F) :=
    LinearMap.injective_iff_surjective.1 h
  let e := LinearEquiv.ofBijective (T : F →ₗ[ℂ] F) ⟨h, hs⟩
  let Ti : Op F := LinearMap.toContinuousLinearMap (e.symm : F →ₗ[ℂ] F)
  refine ⟨⟨T, Ti, ?_, ?_⟩, rfl⟩
  · ext v
    exact e.apply_symm_apply v
  · ext v
    exact e.symm_apply_apply v

lemma inv_apply_cancel {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {T : Op F}
    (h : IsUnit T) (v : F) : T (Ring.inverse T v) = v := by
  have := Ring.mul_inverse_cancel T h
  exact congrArg (fun S : Op F => S v) this

lemma part1_fwd {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (x : E)
    (W : E → Submodule ℂ F) (h : HolSub W x) :
    ∃ Q : E → Op F, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ Q y ∧ Projects (Q y) (W y) := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  obtain ⟨B, hB⟩ := h
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (W x)
  let P0 : Op F := LinearMap.toContinuousLinearMap
    ((W x).subtype ∘ₗ Submodule.projectionOnto (W x) C hC)
  have hP0a : ∀ v, P0 v ∈ W x := fun v => (Submodule.projectionOnto (W x) C hC v).2
  have hP0b : ∀ v ∈ W x, P0 v = v := fun v hv => by
    show ((Submodule.projectionOnto (W x) C hC v : W x) : F) = v
    rw [Submodule.projectionOnto_apply_left hC ⟨v, hv⟩]
  refine ⟨fun y => B y * P0 * Ring.inverse (B y), ?_⟩
  filter_upwards [hB] with y hy
  obtain ⟨hd, hu, hiff⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · exact (hd.mul_const P0).mul (hd.inverse hu)
  · intro v
    show B y (P0 (Ring.inverse (B y) v)) ∈ W y
    exact (hiff _).2 (hP0a _)
  · intro v hv
    show B y (P0 (Ring.inverse (B y) v)) = v
    have hBi := inv_apply_cancel hu v
    have hm : Ring.inverse (B y) v ∈ W x := (hiff _).1 (hBi.symm ▸ hv)
    rw [hP0b _ hm, hBi]

lemma part1_bwd {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (x : E)
    (W : E → Submodule ℂ F) (Q : E → Op F)
    (hQ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ Q y ∧ Projects (Q y) (W y)) : HolSub W x := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  have hx := hQ.self_of_nhds
  let B : E → Op F := fun y => Q y * Q x + (1 - Q y) * (1 - Q x)
  have hBapp : ∀ y v, B y v = Q y (Q x v) + ((v - Q x v) - Q y (v - Q x v)) := by
    intro y v; rfl
  have hBx : B x = 1 := by
    ext v
    rw [hBapp]
    have h1 : Q x (Q x v) = Q x v := hx.2.2 _ (hx.2.1 v)
    simp only [map_sub, h1, ContinuousLinearMap.one_apply]
    abel
  have hBd : ∀ y, DifferentiableAt ℂ Q y → DifferentiableAt ℂ B y := fun y hd =>
    (hd.mul_const _).add (((differentiableAt_const _).sub hd).mul_const _)
  have hBc : ContinuousAt B x := (hBd x hx.1).continuousAt
  have hunit : ∀ᶠ y in 𝓝 x, IsUnit (B y) :=
    hBc.preimage_mem_nhds (Units.isOpen.mem_nhds (by rw [hBx]; exact isUnit_one))
  refine ⟨B, ?_⟩
  filter_upwards [hQ, hunit] with y hy hu
  obtain ⟨hd, hp⟩ := hy
  have key : ∀ w ∈ W x, B y w = Q y w := by
    intro w hw
    rw [hBapp, hx.2.2 w hw]
    simp
  refine ⟨hBd y hd, hu, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · have hQx : Q x v ∈ W x := hx.2.1 v
    have e1 : B y v = Q y (B y v) := (hp.2 _ hv).symm
    have e2 : Q y (B y v) = Q y (Q x v) := by
      rw [hBapp]
      have hi : ∀ z, Q y (Q y z) = Q y z := fun z => hp.2 _ (hp.1 z)
      simp only [map_add, map_sub, hi]
      abel
    have e3 : B y v = B y (Q x v) := by rw [e1, e2, key _ hQx]
    rw [isUnit_inj hu e3]
    exact hQx
  · rw [key v hv]
    exact hp.1 v

lemma part2 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (x : E)
    {ι : Type} [Fintype ι] (A : E → Op F) (μ : ι → E → ℂ) (P : ι → E → Op F)
    (hS : ∀ᶠ y in 𝓝 x, Spectral A μ P y) :
    ((∀ i, HolSub (eig A (μ i)) x) ↔ ∀ i, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (P i) y) := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  classical
  constructor
  swap
  · intro hd i
    apply part1_bwd x _ (P i)
    filter_upwards [hS, hd i] with y hs hdy
    exact ⟨hdy, hs.2.1 i⟩
  intro hH
  choose B hB using hH
  have hall : ∀ᶠ y in 𝓝 x, ∀ i, DifferentiableAt ℂ (B i) y ∧ IsUnit (B i y) ∧
      ∀ v, B i y v ∈ eig A (μ i) y ↔ v ∈ eig A (μ i) x := Filter.eventually_all.2 hB
  have hx := hS.self_of_nhds
  let S : E → Op F := fun y => ∑ i, B i y * P i x
  have hSapp : ∀ y v, S y v = ∑ i, B i y (P i x v) := by
    intro y v
    simp [S]
  -- good points
  have good : ∀ y, Spectral A μ P y → (∀ i, DifferentiableAt ℂ (B i) y ∧ IsUnit (B i y) ∧
      ∀ v, B i y v ∈ eig A (μ i) y ↔ v ∈ eig A (μ i) x) →
      IsUnit (S y) ∧ ∀ k, P k y = B k y * P k x * Ring.inverse (S y) := by
    intro y hs hb
    have hPS : ∀ k v, P k y (S y v) = B k y (P k x v) := by
      intro k v
      rw [hSapp, map_sum]
      rw [Finset.sum_eq_single k]
      · exact (hs.2.1 k).2 _ (((hb k).2.2 _).2 ((hx.2.1 k).1 v))
      · intro i _ hik
        exact hs.2.2 k i (Ne.symm hik) _ (((hb i).2.2 _).2 ((hx.2.1 i).1 v))
      · intro h; exact absurd (Finset.mem_univ k) h
    have hu : IsUnit (S y) := by
      apply isUnit_of_inj
      intro a b hab
      have h0 : ∀ k, B k y (P k x a) = B k y (P k x b) := fun k => by
        rw [← hPS, ← hPS, hab]
      have h1 : ∀ k, P k x a = P k x b := fun k => isUnit_inj (hb k).2.1 (h0 k)
      have hsum : (∑ i, P i x) = 1 := hx.1
      calc a = (∑ i, P i x) a := by rw [hsum]; rfl
        _ = ∑ i, P i x a := ContinuousLinearMap.sum_apply _ _ _
        _ = ∑ i, P i x b := by simp only [h1]
        _ = (∑ i, P i x) b := (ContinuousLinearMap.sum_apply _ _ _).symm
        _ = b := by rw [hsum]; rfl
    refine ⟨hu, fun k => ?_⟩
    ext v
    have hv := inv_apply_cancel hu v
    show P k y v = B k y (P k x (Ring.inverse (S y) v))
    rw [← hPS, hv]
  intro k
  have h2 : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, Spectral A μ P z ∧ (∀ i, DifferentiableAt ℂ (B i) z ∧
      IsUnit (B i z) ∧ ∀ v, B i z v ∈ eig A (μ i) z ↔ v ∈ eig A (μ i) x) :=
    (hS.and hall).eventually_nhds
  filter_upwards [h2] with y hy
  have hy0 := hy.self_of_nhds
  have hg := good y hy0.1 hy0.2
  have hSd : DifferentiableAt ℂ S y := by
    have : S = fun z => ∑ i ∈ Finset.univ, B i z * P i x := rfl
    rw [this]
    exact DifferentiableAt.fun_sum fun i _ => (hy0.2 i).1.mul_const _
  have hf : DifferentiableAt ℂ (fun z => B k z * P k x * Ring.inverse (S z)) y :=
    ((hy0.2 k).1.mul_const _).mul (hSd.inverse hg.1)
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [hy] with z hz
  exact (good z hz.1 hz.2).2 k

theorem solution_aux : type_of% @main := by
  intro E F _ _ _ _ _ x
  exact ⟨fun W => ⟨part1_fwd x W, fun ⟨Q, hQ⟩ => part1_bwd x W Q hQ⟩,
    fun A μ P hS => part2 x A μ P hS⟩

end OMA.S_mo_381568

theorem OMA.solution : type_of% @OMA.S_mo_381568.main := OMA.S_mo_381568.solution_aux
