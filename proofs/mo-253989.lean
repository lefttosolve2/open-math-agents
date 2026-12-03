import OMAStatements.S_mo_253989
import Mathlib

/-!
Proof of MathOverflow 253989 as stated: the analytic inverse function theorem holds for
`Φ = A + b` with `A` closed and `A + Db(x₀) : D → X` injective with a bounded right inverse.

Work on the graph `Γ = {(x, A x) | x ∈ D}`, a closed subspace of `X × X` and hence a Banach
space. On it `Φ̃ (x, y) = y + b x` is analytic near `p₀ = (x₀, A x₀)`. Its derivative at `p₀`,
`L (x, y) = y + Db(x₀) x`, is injective by hypothesis and surjective thanks to the right inverse
`S` (`L (S z, A (S z)) = z`). By the open mapping theorem `L` is an isomorphism `Γ ≃L X`. The
inverse function theorem makes `Φ̃` an open partial homeomorphism near `p₀`. Its inverse is
analytic at `Φ̃ p₀ = A x₀ + b x₀` (`OpenPartialHomeomorph.hasFPowerSeriesAt_symm`), hence on a
neighbourhood `V`. Put `Ψ z = fst (Φ̃⁻¹ z)`. It is analytic on `V`, lies in `D ∩ U` (shrinking
`V`), and `A (Ψ z) + b (Ψ z) = Φ̃ (Φ̃⁻¹ z) = z`.
-/

open OMA.S_mo_253989
open Topology Filter

theorem OMA.solution : type_of% @OMA.S_mo_253989.main := by
  intro 𝕜 _ X _ _ _ A U b x₀ hA hU hb hx₀U hinj hS
  -- the graph, a Banach space
  set Γ : Submodule 𝕜 (X × X) := A.graph with hΓ
  have : CompleteSpace Γ := (show IsClosed (Γ : Set (X × X)) from hA).completeSpace_coe
  let fstΓ : Γ →L[𝕜] X := (ContinuousLinearMap.fst 𝕜 X X).comp Γ.subtypeL
  let sndΓ : Γ →L[𝕜] X := (ContinuousLinearMap.snd 𝕜 X X).comp Γ.subtypeL
  let Φ : Γ → X := fun p => sndΓ p + b (fstΓ p)
  have hmem : ∀ p : Γ, ∃ y : A.domain, (y : X) = (p : X × X).1 ∧ A y = (p : X × X).2 :=
    fun p => (LinearPMap.mem_graph_iff A).1 p.2
  let p₀ : Γ := ⟨((x₀ : X), A x₀), (LinearPMap.mem_graph_iff A).2 ⟨x₀, rfl, rfl⟩⟩
  have hbx : AnalyticAt 𝕜 b (fstΓ p₀) := hb _ hx₀U
  have hΦan : AnalyticAt 𝕜 Φ p₀ := (sndΓ.analyticAt p₀).add (hbx.comp (fstΓ.analyticAt p₀))
  set D := fderiv 𝕜 b (x₀ : X) with hD
  let L : Γ →L[𝕜] X := sndΓ + D.comp fstΓ
  have hΦd : HasStrictFDerivAt Φ L p₀ := by
    have h2 : HasStrictFDerivAt b D (fstΓ p₀) := hbx.hasStrictFDerivAt
    exact sndΓ.hasStrictFDerivAt.add (h2.comp p₀ fstΓ.hasStrictFDerivAt)
  -- `L` is bijective
  have hLinj : Function.Injective L := by
    intro p q hpq
    have h0 : L (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    obtain ⟨y, hy1, hy2⟩ := hmem (p - q)
    have hLy : A y + D (y : X) = 0 := by
      have e : L (p - q) = sndΓ (p - q) + D (fstΓ (p - q)) := rfl
      have e1 : sndΓ (p - q) = A y := hy2.symm
      have e2 : fstΓ (p - q) = (y : X) := hy1.symm
      rw [← e1, ← e2, ← e, h0]
    have hy0 : y = 0 := hinj (hLy.trans (by simp))
    have hpq0 : ((p - q : Γ) : X × X) = 0 := by
      ext
      · rw [← hy1, hy0]; rfl
      · rw [← hy2, hy0]; simp
    have : p - q = 0 := Subtype.ext hpq0
    exact sub_eq_zero.mp this
  have hLsurj : Function.Surjective L := by
    intro z
    obtain ⟨S, hS⟩ := hS
    obtain ⟨h, hz⟩ := hS z
    refine ⟨⟨(S z, A ⟨S z, h⟩), (LinearPMap.mem_graph_iff A).2 ⟨⟨S z, h⟩, rfl, rfl⟩⟩, ?_⟩
    exact hz
  let Le : Γ ≃L[𝕜] X :=
    (LinearEquiv.ofBijective (L : Γ →ₗ[𝕜] X) ⟨hLinj, hLsurj⟩).toContinuousLinearEquivOfContinuous
      L.continuous
  have hLe : (Le : Γ →L[𝕜] X) = L := by ext p; rfl
  have hΦd' : HasStrictFDerivAt Φ (Le : Γ →L[𝕜] X) p₀ := by rw [hLe]; exact hΦd
  -- the inverse function theorem, analytic version
  set R := hΦd'.toOpenPartialHomeomorph Φ with hR
  have hsrc : p₀ ∈ R.source := hΦd'.mem_toOpenPartialHomeomorph_source
  have htgt : Φ p₀ ∈ R.target := hΦd'.image_mem_toOpenPartialHomeomorph_target
  obtain ⟨P, hP⟩ := hΦan
  have hP1 : P 1 = (continuousMultilinearCurryFin1 𝕜 Γ X).symm Le := by
    have h1 := hP.fderiv_eq
    have h2 : fderiv 𝕜 Φ p₀ = (Le : Γ →L[𝕜] X) := hΦd'.hasFDerivAt.fderiv
    rw [h2] at h1
    rw [h1, LinearIsometryEquiv.symm_apply_apply]
  have hsymm : AnalyticAt 𝕜 R.symm (Φ p₀) :=
    (R.hasFPowerSeriesAt_symm (i := Le) hsrc hP hP1).analyticAt
  have hleft : R.symm (Φ p₀) = p₀ := R.left_inv hsrc
  have e1 : ∀ᶠ z in 𝓝 (Φ p₀), AnalyticAt 𝕜 R.symm z := hsymm.eventually_analyticAt
  have e2 : ∀ᶠ z in 𝓝 (Φ p₀), z ∈ R.target := R.open_target.mem_nhds htgt
  have e3 : ∀ᶠ z in 𝓝 (Φ p₀), fstΓ (R.symm z) ∈ U := by
    have hc : ContinuousAt (fun z => fstΓ (R.symm z)) (Φ p₀) :=
      fstΓ.continuous.continuousAt.comp hsymm.continuousAt
    have hin : fstΓ (R.symm (Φ p₀)) ∈ U := by rw [hleft]; exact hx₀U
    exact hc (hU.mem_nhds hin)
  obtain ⟨V, hVsub, hVo, hz₀V⟩ := mem_nhds_iff.1 (e1.and (e2.and e3))
  refine ⟨V, fun z => fstΓ (R.symm z), hVo, hz₀V, ?_, ?_⟩
  · intro z hz
    exact (fstΓ.analyticAt _).comp (hVsub hz).1
  · intro z hz
    obtain ⟨-, hzt, hzU⟩ := hVsub hz
    obtain ⟨y, hy1, hy2⟩ := hmem (R.symm z)
    have hyΨ : (y : X) = fstΓ (R.symm z) := hy1
    have hdom : fstΓ (R.symm z) ∈ A.domain := by rw [← hyΨ]; exact y.2
    refine ⟨hdom, hzU, ?_⟩
    have hRz : Φ (R.symm z) = z := R.right_inv hzt
    have hy : (⟨fstΓ (R.symm z), hdom⟩ : A.domain) = y := Subtype.ext hyΨ.symm
    rw [hy, hy2]
    exact hRz
