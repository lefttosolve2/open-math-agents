import OMAStatements.S_mo_357508
import Mathlib

-- Credit: @chaselario
-- Geometric strategy: @jdnsjxhbsjdhj, desk notes #1244380, #1244395,
-- #1741665 and #1741694, as cited in the statement.
namespace OMA.R_mo_357508_R1

open OMA.S_mo_357508 Set Topology
open scoped ContDiff

/-- Separation in the cut annulus. A traversing component corresponds to a
barrier with a strict margin, in either the regular or the convex regime.
The margin matters at a critical convex chord length. -/
def H1 : Prop := ∀ γ : C(Circle, Plane), Function.Injective γ → ∀ r : ℝ, 0 < r →
    ((ContDiff ℝ ∞ (fun t : ℝ => γ (phase t)) ∧ IsRegularLength γ r) ∨
      ∃ K : Set Plane, IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
        Set.range γ = frontier K) →
    (Traverses γ r ↔ ∃ s : ℝ, r < s ∧ ∀ c : C(unitInterval, Annulus),
      ((c 0).2 : ℝ) = 0 → ((c 1).2 : ℝ) = 1 → ∃ t, s ≤ liftedLength γ (c t))

/-- The dense regular values consequence of Sard's theorem, with no curve
or topological hypotheses. -/
def H2 : Prop := ∀ F : ℝ × ℝ → ℝ, ContDiff ℝ ∞ F →
    ∀ a b : ℝ, a < b → ∃ y ∈ Ioo a b, ∀ p, F p = y → fderiv ℝ F p ≠ 0

/-- Convex lower bound: every crossing of the cut annulus encounters
a chord at least as long as the minimum width. -/
def H3 : Prop := ∀ γ : C(Circle, Plane), Function.Injective γ →
    ∀ K : Set Plane, IsCompact K → Convex ℝ K → (interior K).Nonempty →
    Set.range γ = frontier K →
    ∀ c : C(unitInterval, Annulus), ((c 0).2 : ℝ) = 0 → ((c 1).2 : ℝ) = 1 →
      ∃ t, minWidth K ≤ liftedLength γ (c t)

/-- In any fixed direction one can sweep by parallel slices. The crossing
path need only obey the directional width bound, not minimize over directions. -/
def H4 : Prop := ∀ γ : C(Circle, Plane), Function.Injective γ →
    ∀ K : Set Plane, IsCompact K → Convex ℝ K → (interior K).Nonempty →
    Set.range γ = frontier K →
    ∀ u : Metric.sphere (0 : Plane) 1,
      let s := (fun x : Plane => inner ℝ (u : Plane) x) '' K
      ∃ c : C(unitInterval, Annulus), ((c 0).2 : ℝ) = 0 ∧ ((c 1).2 : ℝ) = 1 ∧
        ∀ t, liftedLength γ (c t) ≤ sSup s - sInf s

lemma compact_lengths (γ : C(Circle, Plane)) (c : C(unitInterval, Annulus)) :
    IsCompact (Set.range fun t => liftedLength γ (c t)) := by
  apply isCompact_range
  have hphase : Continuous phase :=
    Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  exact (γ.continuous.comp c.continuous.fst).dist
    (γ.continuous.comp (c.continuous.fst.mul
      (hphase.comp (continuous_subtype_val.comp c.continuous.snd))))

lemma lower (γ : C(Circle, Plane)) (a : ℝ)
    (ha : ∀ c : C(unitInterval, Annulus), ((c 0).2 : ℝ) = 0 →
      ((c 1).2 : ℝ) = 1 → ∃ t, a ≤ liftedLength γ (c t)) :
    a ≤ annulusThreshold γ := by
  apply le_csInf
  · let c : C(unitInterval, Annulus) := ⟨fun t => (1, t), by fun_prop⟩
    exact ⟨_, c, rfl, rfl, rfl⟩
  · rintro _ ⟨c, h₀, h₁, rfl⟩
    obtain ⟨t, ht⟩ := ha c h₀ h₁
    exact ht.trans (le_csSup (compact_lengths γ c).bddAbove (mem_range_self t))

lemma peak (γ : C(Circle, Plane)) (c : C(unitInterval, Annulus))
    (h₀ : ((c 0).2 : ℝ) = 0) (h₁ : ((c 1).2 : ℝ) = 1) :
    ∃ t, annulusThreshold γ ≤ liftedLength γ (c t) := by
  obtain ⟨t, ht⟩ := (compact_lengths γ c).sSup_mem (range_nonempty _)
  refine ⟨t, ?_⟩
  dsimp only at ht
  rw [ht]
  refine csInf_le ⟨0, ?_⟩ ⟨c, h₀, h₁, rfl⟩
  rintro _ ⟨d, _, _, rfl⟩
  exact le_trans (show 0 ≤ liftedLength γ (d 0) from dist_nonneg)
    (le_csSup (compact_lengths γ d).bddAbove (mem_range_self 0))

/-- Every path meets the halfway circle, where injectivity gives a
uniform strictly positive lower bound by compactness. -/
lemma positive (γ : C(Circle, Plane)) (hi : Function.Injective γ) :
    0 < annulusThreshold γ := by
  let f := fun x : Circle => dist (γ x) (γ (x * phase (1/2)))
  have hf : Continuous f := γ.continuous.dist
    (γ.continuous.comp (continuous_id.mul continuous_const))
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  have hpos : 0 < f x := by
    apply dist_pos.mpr
    intro heq
    have hh : phase (1/2) = 1 := mul_left_cancel ((hi heq).symm.trans (mul_one x).symm)
    unfold phase at hh
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring] at hh
    exact Circle.exp_pi_ne_one hh
  refine hpos.trans_le (lower γ (f x) ?_)
  intro c h₀ h₁
  have hc : Continuous (fun t => ((c t).2 : ℝ)) :=
    continuous_subtype_val.comp c.continuous.snd
  obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value
    (mem_univ (0 : unitInterval)) (mem_univ 1) hc.continuousOn
    (show (1/2 : ℝ) ∈ Icc ((c 0).2 : ℝ) ((c 1).2 : ℝ) by rw [h₀, h₁]; norm_num)
  refine ⟨t, ?_⟩
  unfold liftedLength
  rw [show ((c t).2 : ℝ) = 1/2 from ht]
  exact hx (mem_univ (c t).1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_357508.main := by
  intro barrier sard lowerWidth sweep γ hi
  have cut (r : ℝ) : (∃ s : ℝ, r < s ∧ ∀ c : C(unitInterval, Annulus),
      ((c 0).2 : ℝ) = 0 → ((c 1).2 : ℝ) = 1 → ∃ t, s ≤ liftedLength γ (c t)) ↔
      r < annulusThreshold γ := by
    constructor
    · rintro ⟨s, hs, hb⟩
      exact hs.trans_le (lower γ s hb)
    · exact fun hr => ⟨_, hr, peak γ⟩
  constructor
  · intro hs
    have hp := positive γ hi
    have reg (r : ℝ) (hr : IsRegularLength γ r) :
        Traverses γ r ↔ r < annulusThreshold γ :=
      (barrier γ hi r hr.1 (.inl ⟨hs, hr⟩)).trans (cut r)
    refine ⟨hp, reg, ?_⟩
    let F := fun p : ℝ × ℝ => dist (γ (phase p.1)) (γ (phase (p.1 + p.2))) ^ 2
    have hF : ContDiff ℝ ∞ F := by
      have hd := (hs.comp (contDiff_fst (E := ℝ) (F := ℝ))).sub
        (hs.comp (contDiff_fst.add contDiff_snd))
      simpa only [F, Function.comp_def, dist_eq_norm, real_inner_self_eq_norm_sq]
        using hd.inner ℝ hd
    have cofinal (a : ℝ) (ha : a < annulusThreshold γ) :
        ∃ r ∈ {r | IsRegularLength γ r ∧ Traverses γ r}, a < r := by
      have hlt : (max a 0)^2 < (annulusThreshold γ)^2 :=
        pow_lt_pow_left₀ (max_lt ha hp) (le_max_right _ _) (by decide)
      obtain ⟨y, ⟨hy, hy'⟩, hyv⟩ := sard F hF _ _ hlt
      have hny : 0 ≤ y := (sq_nonneg _).trans hy.le
      have hsq := Real.sq_sqrt hny
      have hgt : max a 0 < Real.sqrt y := by nlinarith [Real.sqrt_nonneg y]
      have hlt' : Real.sqrt y < annulusThreshold γ := by nlinarith [Real.sqrt_nonneg y]
      have hreg : IsRegularLength γ (Real.sqrt y) :=
        ⟨(le_max_right _ _).trans_lt hgt, fun p h => hyv p (h.trans hsq)⟩
      exact ⟨_, ⟨hreg, (reg _ hreg).mpr hlt'⟩, (le_max_left _ _).trans_lt hgt⟩
    obtain ⟨r, hr, _⟩ := cofinal 0 hp
    exact csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨r, hr⟩
      (fun t ht => ((reg _ ht.1).mp ht.2).le) cofinal
  · intro K hK hconv hne hγ
    have hwidth : annulusThreshold γ = minWidth K := by
      refine le_antisymm ?_ (lower γ _ (lowerWidth γ hi K hK hconv hne hγ))
      unfold minWidth
      have : Nonempty (Metric.sphere (0 : Plane) 1) :=
        (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
      apply le_csInf (range_nonempty _)
      rintro _ ⟨u, rfl⟩
      obtain ⟨c, h₀, h₁, hc⟩ := sweep γ hi K hK hconv hne hγ u
      obtain ⟨t, ht⟩ := peak γ c h₀ h₁
      exact ht.trans (hc t)
    refine ⟨hwidth, fun r => ?_⟩
    have hreg (hr : 0 < r) : Traverses γ r ↔ r < minWidth K := by
      rw [← hwidth]
      exact (barrier γ hi r hr (.inr ⟨K, hK, hconv, hne, hγ⟩)).trans (cut r)
    exact ⟨fun h => ⟨h.1, (hreg h.1).mp h⟩, fun h => (hreg h.1).mpr h.2⟩

end OMA.R_mo_357508_R1
