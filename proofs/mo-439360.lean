import OMAStatements.S_mo_439360
import Mathlib

namespace H439360
open scoped CStarAlgebra

universe u

def K : Set ℂ := {w | ‖w‖ ≤ 1 ∧ w.re = 0}

lemma K_compact : IsCompact K := by
  have : K = Metric.closedBall 0 1 ∩ {w : ℂ | w.re = 0} := by
    ext w; simp [K]
  rw [this]
  exact (isCompact_closedBall 0 1).inter_right (isClosed_eq Complex.continuous_re continuous_const)

instance : CompactSpace K := isCompact_iff_compactSpace.1 K_compact

noncomputable def zK : C(K, ℂ) := (ContinuousMap.id ℂ).restrict K

lemma zK_eq : Polynomial.toContinuousMapOnAlgHom K Polynomial.X = zK := by
  ext w
  simp [zK]

lemma kill {B : Type*} [CStarAlgebra B] (a b c : B) (ha : a * a = a) (hsa : star a = a)
    (hb : b * b = b) (hsb : star b = b) (h1 : a * c - c * a = b) (h2 : b * c - c * b = -a) :
    a = 0 ∧ b = 0 := by
  have e1 : a * b * a = 0 := by
    rw [← h1]
    calc a * (a * c - c * a) * a = (a * a) * c * a - a * c * (a * a) := by noncomm_ring
      _ = 0 := by rw [ha]; exact sub_self _
  have e2 : b * a = 0 := by
    rw [← CStarRing.star_mul_self_eq_zero_iff, star_mul, hsa, hsb]
    calc a * b * (b * a) = a * (b * b) * a := by noncomm_ring
      _ = 0 := by rw [hb, e1]
  have e3 : b = -(b * c * a) := by
    calc b = b * b := hb.symm
      _ = b * (a * c - c * a) := by rw [h1]
      _ = (b * a) * c - b * c * a := by noncomm_ring
      _ = -(b * c * a) := by rw [e2]; simp
  have e4 : b = 0 := by
    calc b = -(b * c * a) := e3
      _ = -(b * c * (a * a)) := by rw [ha]
      _ = (-(b * c * a)) * a := by noncomm_ring
      _ = b * a := by rw [← e3]
      _ = 0 := e2
  refine ⟨?_, e4⟩
  rw [e4] at h2
  simpa using h2.symm

lemma spec_sub {B : Type*} [CStarAlgebra B] (c : B) (hs : star c = -c) (hn : ‖c‖ ≤ 1) :
    spectrum ℂ c ⊆ K := by
  intro w hw
  constructor
  · rcases subsingleton_or_nontrivial B with h | h
    · rw [spectrum.of_subsingleton] at hw
      exact hw.elim
    · exact (spectrum.norm_le_norm_of_mem hw).trans hn
  · have hsa : IsSelfAdjoint (Complex.I • c) := by
      simp [IsSelfAdjoint, star_smul, hs]
    have hm : (Units.mk0 Complex.I Complex.I_ne_zero) • w ∈
        spectrum ℂ ((Units.mk0 Complex.I Complex.I_ne_zero) • c) :=
      spectrum.smul_mem_smul_iff.2 hw
    have h := hsa.mem_spectrum_eq_re hm
    have h' := congrArg Complex.im h
    simpa [Units.smul_def] using h'

theorem sol :
    ∃ (U : Type) (s : CStarAlgebra U),
      letI : CStarAlgebra U := s
      ∃ x y z : U, OMA.S_mo_439360.relations x y z ∧
        ∀ (B : Type u) [CStarAlgebra B] (a b c : B),
          OMA.S_mo_439360.relations a b c →
            ∃! f : StarAlgHom ℂ U B, f x = a ∧ f y = b ∧ f z = c := by
  refine ⟨C(K, ℂ), inferInstance, 0, 0, zK, ?_, ?_⟩
  · refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, ?_, ?_⟩
    · ext w
      have hw := w.2.2
      apply Complex.ext <;> simp [zK, hw]
    · exact (ContinuousMap.norm_le _ zero_le_one).2 fun w => w.2.1
  · intro B _ a b c hrel
    obtain ⟨ha, hsa, hb, hsb, h1, h2, hs, hn⟩ := hrel
    obtain ⟨ha0, hb0⟩ := kill a b c ha hsa hb hsb h1 h2
    subst ha0
    subst hb0
    have hc : IsStarNormal c := ⟨by rw [hs]; simp [Commute, SemiconjBy]⟩
    have hsub := spec_sub c hs hn
    have hfz : cfcHomSuperset hc hsub zK = c := by
      rw [cfcHomSuperset_apply]
      exact cfcHom_id hc
    refine ⟨cfcHomSuperset hc hsub, ⟨map_zero _, map_zero _, hfz⟩, ?_⟩
    rintro g ⟨-, -, hg⟩
    apply ContinuousMap.starAlgHom_ext_map_X (map_continuous g) (cfcHomSuperset_continuous hc hsub)
    rw [zK_eq, hg, hfz]

end H439360

theorem OMA.solution : type_of% @OMA.S_mo_439360.main := H439360.sol
