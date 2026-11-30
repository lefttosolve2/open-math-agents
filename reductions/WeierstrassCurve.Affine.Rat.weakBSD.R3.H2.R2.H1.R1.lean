import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1
-- Credit: @LiJiaHua1024

/-!
Splits the analytic rank-zero BSD step outside the congruent-number family into:
- H1: from a regularized analytic germ at 1 with U 1 ≠ 0, existence of an integer m ≥ 2
      such that multiplication by m is surjective on the rational point group.
- H2: finite generation of the rational point group (Mordell-Weil theorem) outside the
      congruent-number family.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1

open Filter
open scoped Topology

/-- Analytic-to-arithmetic descent step: a nonvanishing analytic germ at 1 yields a surjective
multiplication-by-m map on rational points for some m ≥ 2. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (U : ℂ → ℂ),
    (¬ ∃ (n : ℕ) (v : VariableChange ℚ), Squarefree n ∧
      E = v • (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ)) →
    HasseWeil.HasMeromorphicContinuation E U →
    AnalyticAt ℂ U 1 → U 1 ≠ 0 →
    ∃ m : ℕ, 2 ≤ m ∧ Function.Surjective (fun P : E.Point ↦ m • P)

/-- Mordell-Weil finite generation for rational elliptic curves outside the congruent-number family. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ (n : ℕ) (v : VariableChange ℚ), Squarefree n ∧
      E = v • (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ)) →
    AddGroup.FG E.Point

lemma regularize_at_one {E : WeierstrassCurve ℚ} {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation E L)
    (h0 : meromorphicOrderAt L 1 = 0) :
    ∃ U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E U ∧
      AnalyticAt ℂ U 1 ∧ U 1 ≠ 0 := by
  let U := toMeromorphicNFAt L 1
  have hm : MeromorphicAt L 1 := hL.1 1
  have hU : AnalyticAt ℂ U 1 :=
    hm.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.«mp» (by rw [h0])
  have he : ∀ z : ℂ, z ≠ 1 → U z = L z := fun z hz ↦
    (hm.«eqOn_compl_singleton_toMeromorphicNFAt» (show z ∈ ({1} : Set ℂ)ᶜ from hz)).symm
  refine ⟨U, ⟨?_, ?_⟩, hU, hm.meromorphicOrderAt_eq_zero_iff_toMeromorphicNFAt_ne_zero.«mp» h0⟩
  · intro z
    by_cases hz : z = 1
    · exact hz ▸ hU.meromorphicAt
    · have hEq : L =ᶠ[𝓝[≠] z] U := by
        filter_upwards [nhdsWithin_le_nhds (compl_singleton_mem_nhds hz)] with w hw
        exact (he w hw).symm
      exact (MeromorphicAt.meromorphicAt_congr hEq).«mp» (hL.1 z)
  · intro z hz
    have hne : z ≠ (1 : ℂ) := by
      rintro rfl
      norm_num at hz
    exact (he z hne).trans (hL.2 z hz)

lemma all_torsion_of_fg_of_surjective_nsmul {G : Type*} [AddCommGroup G]
    (hfg : AddGroup.FG G) {m : ℕ} (hm : 2 ≤ m)
    (hsurj : Function.Surjective (fun x : G ↦ m • x)) :
    ∀ x : G, IsOfFinAddOrder x := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr hfg
  let T : Submodule ℤ G := Submodule.torsion ℤ G
  let Q := G ⧸ T
  have : Module.Finite ℤ Q := inferInstance
  have : Module.IsTorsionFree ℤ Q := inferInstance
  have : Module.Free ℤ Q := Module.«free_of_finite_type_torsion_free'»
  have hsurjQ : Function.Surjective (fun q : Q ↦ m • q) := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.«mk_surjective» T q
    obtain ⟨y, hy⟩ := hsurj x
    dsimp only at hy
    refine ⟨Submodule.Quotient.«mk» y, ?_⟩
    change Submodule.Quotient.«mk» (m • y) = Submodule.Quotient.«mk» x
    rw [hy]
  let b := Module.Free.chooseBasis ℤ Q
  have hempty : IsEmpty (Module.Free.ChooseBasisIndex ℤ Q) := by
    refine ⟨fun i ↦ ?_⟩
    obtain ⟨y, hy⟩ := hsurjQ (b i)
    dsimp only at hy
    have hcoeff : (m : ℤ) * b.repr y i = 1 := by
      have h1 : b.repr (m • y) i = b.repr (b i) i := congrArg (fun q ↦ b.repr q i) hy
      rw [b.repr_self, Finsupp.single_eq_same] at h1
      have h2 : b.repr (m • y) i = (m : ℤ) * b.repr y i := by
        rw [← natCast_zsmul, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      linarith
    have hm2 : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hle : (m : ℤ) ∣ (1 : ℤ) := ⟨b.repr y i, hcoeff.symm⟩
    have habs : (m : ℤ) ≤ 1 := Int.«le_of_dvd» zero_lt_one hle
    omega
  have : IsEmpty (Module.Free.ChooseBasisIndex ℤ Q) := hempty
  have : Subsingleton Q := b.repr.toEquiv.subsingleton
  intro x
  have hmk : (Submodule.Quotient.«mk» x : Q) = 0 := Subsingleton.elim _ _
  have hxT : x ∈ T := (Submodule.Quotient.«mk_eq_zero» T).«mp» hmk
  obtain ⟨⟨k, hk0⟩, hkx⟩ := hxT
  change k • x = 0 at hkx
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨k.«natAbs», Int.«natAbs_pos».mpr (nonZeroDivisors.«ne_zero» hk0), ?_⟩
  rcases Int.«natAbs_eq» k with hk | hk
  · have h1 : (k.«natAbs» : ℤ) • x = 0 := by rw [← hk]; exact hkx
    rwa [natCast_zsmul] at h1
  · have h1 : -((k.«natAbs» : ℤ) • x) = 0 := by
      rw [← neg_smul, ← hk]
      exact hkx
    have h2 : (k.«natAbs» : ℤ) • x = 0 := neg_eq_zero.«mp» h1
    rwa [natCast_zsmul] at h2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2.H1 := by
  intro h1 h2 E _ L hnot hL h0
  obtain ⟨U, hUL, hUan, hUne⟩ := regularize_at_one hL h0
  obtain ⟨m, hm, hsurj⟩ := h1 E U hnot hUL hUan hUne
  have hfg : AddGroup.FG E.Point := h2 E hnot
  exact all_torsion_of_fg_of_surjective_nsmul hfg hm hsurj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1
