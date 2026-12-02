import OMAStatements.S_mo_336823
import Mathlib

/-!
Proof for mo-336823. If `U = ∅`, the constant map is admissible for `ε = 1` and the expansion
condition is vacuous. If `p ∈ U` and `f` is admissible for `ε` and expanding, then
`g = λ f` with `λ = max 0 (1 - ε)` is admissible again (`λ ≤ 1`, `1 - ε ≤ λ`), but
`‖dg v‖ ≤ λ (1 + ε) |v| < |v|` for a nonzero tangent vector `v` at `p` (the differential of the
inclusion of the sphere is injective), so `g` is not expanding.
-/

open scoped Manifold ContDiff
open OMA.S_mo_336823 in
theorem OMA.solution : type_of% @OMA.S_mo_336823.main := by
  intro U hU
  constructor
  · rintro ⟨ε, hε, ⟨f, hf⟩, hall⟩
    by_contra hne
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 hne
    set lam := max 0 (1 - ε) with hlam
    have hl0 : 0 ≤ lam := le_max_left _ _
    have hl1 : 1 - ε ≤ lam := le_max_right _ _
    have hl2 : lam ≤ 1 := max_le zero_le_one (by linarith)
    have hl3 : lam * (1 + ε) < 1 := by
      rcases le_total ε 1 with h | h
      · rw [hlam, max_eq_right (by linarith)]
        nlinarith
      · rw [hlam, max_eq_left (by linarith)]
        norm_num
    let g : Sphere → Plane := (fun _ : Sphere => lam) • f
    have hder : ∀ q ∈ U, ∀ v, mvfderiv (𝓡 2) g q v = lam • mvfderiv (𝓡 2) f q v := by
      intro q hq v
      have hfd : MDifferentiableAt (𝓡 2) (𝓡 2) f q :=
        (hf.1.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
      have := mvfderiv_smul (I := 𝓡 2) (x := q) (a := fun _ : Sphere => lam)
        mdifferentiableAt_const hfd
      simp only [g, this, mvfderiv_const]
      simp
    have hg : AdmissibleMap U ε g := by
      refine ⟨(contMDiffOn_const (I' := 𝓘(ℝ, ℝ)) (c := lam)).smul hf.1, fun q hq v => ?_⟩
      rw [hder q hq v, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl0]
      have h1 := hall f ⟨hf.1, hf.2⟩ q hq v
      have h2 := (hf.2 q hq v).2
      have hr : 0 ≤ roundNorm q v := norm_nonneg _
      constructor <;> nlinarith
    have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
    let v : TangentSpace (𝓡 2) p := EuclideanSpace.single 0 1
    have hv : 0 < roundNorm p v := by
      unfold roundNorm
      rw [norm_pos_iff]
      intro h0
      have := injective_mvfderiv_subtypeVal_sphere p (h0.trans (map_zero _).symm)
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) this
      simp [v] at h1
      exact one_ne_zero (h1.trans rfl)
    have h3 := hall g hg p hp v
    rw [hder p hp v, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl0] at h3
    have h2 := (hf.2 p hp v).2
    nlinarith
  · rintro rfl
    refine ⟨1, one_pos, ⟨fun _ => 0, contMDiffOn_const, fun p hp => hp.elim⟩, ?_⟩
    intro f _ p hp
    exact hp.elim
