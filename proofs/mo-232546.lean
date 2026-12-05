import OMAStatements.S_mo_232546
import Mathlib

/-!
S lies in its geodesic hull, so the hull has at least the diameter of S. Conversely, if S has
finite diameter D, the CAT(0) inequality shows every closed ball is geodesically convex. Balls of
radius D around points of S contain S, hence the hull; so balls of radius D around hull points
contain S, hence the hull, and any two hull points are at distance at most D.
-/

theorem OMA.solution : type_of% @OMA.S_mo_232546.main := by
  intro M _ _ hcat S
  have hsub : S ⊆ OMA.S_mo_232546.geodesicHull S :=
    fun x hx => Set.mem_sInter.mpr fun K hK => hK.1 hx
  have hull_in : ∀ K : Set M, S ⊆ K → OMA.S_mo_232546.GeodesicallyConvex K →
      OMA.S_mo_232546.geodesicHull S ⊆ K :=
    fun K h1 h2 => Set.sInter_subset_of_mem ⟨h1, h2⟩
  have hball : ∀ (c : M) (r : ℝ), OMA.S_mo_232546.GeodesicallyConvex {z | dist z c ≤ r} := by
    intro c r x y z hx hy hxyz
    change dist x c ≤ r at hx
    change dist y c ≤ r at hy
    change dist z c ≤ r
    by_cases h0 : dist x y = 0
    · have hxz : dist x z = 0 := by
        linarith [dist_nonneg (x := x) (y := z), dist_nonneg (x := z) (y := y)]
      rw [dist_eq_zero] at hxz
      rw [← hxz]
      exact hx
    · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      have ht0 : 0 ≤ dist x z / dist x y := div_nonneg dist_nonneg dist_nonneg
      have h1 : dist x z = dist x z / dist x y * dist x y := by rw [div_mul_cancel₀ _ h0]
      have ht1 : dist x z / dist x y ≤ 1 := by
        rw [div_le_one hpos]
        linarith [dist_nonneg (x := z) (y := y)]
      have h2 : dist z y = (1 - dist x z / dist x y) * dist x y := by linarith
      have key := hcat.2 x y z c _ ht0 ht1 h1 h2
      have hr : 0 ≤ r := le_trans dist_nonneg hx
      have a1 : dist x c ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hx 2
      have a2 : dist y c ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hy 2
      have hsq : dist z c ^ 2 ≤ r ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left a1 (sub_nonneg.mpr ht1),
          mul_le_mul_of_nonneg_left a2 ht0,
          mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg (dist x y))]
      exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).mp hsq
  refine le_antisymm ?_ (Metric.ediam_mono hsub)
  by_cases htop : Metric.ediam S = ⊤
  · rw [htop]
    exact le_top
  have hD : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ (Metric.ediam S).toReal := by
    intro a ha b hb
    have h := Metric.edist_le_ediam_of_mem ha hb
    rw [edist_dist] at h
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp h
  have step1 : ∀ c ∈ S, ∀ h ∈ OMA.S_mo_232546.geodesicHull S,
      dist h c ≤ (Metric.ediam S).toReal :=
    fun c hc h hh => hull_in _ (fun a ha => hD a ha c hc) (hball c _) hh
  have step2 : ∀ h ∈ OMA.S_mo_232546.geodesicHull S, ∀ h' ∈ OMA.S_mo_232546.geodesicHull S,
      dist h' h ≤ (Metric.ediam S).toReal := by
    intro h hh h' hh'
    refine hull_in {z | dist z h ≤ (Metric.ediam S).toReal} ?_ (hball h _) hh'
    intro a ha
    change dist a h ≤ (Metric.ediam S).toReal
    rw [dist_comm]
    exact step1 a ha h hh
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [edist_dist, ← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal (step2 y hy x hx)
