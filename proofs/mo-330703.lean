import OMAStatements.S_mo_330703
import Mathlib

open Set Filter Metric OMA.S_mo_330703
open scoped Topology InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_330703.main := by
  intro m n Y z
  let feasible : Set (V n) := {x | ∀ i, 0 ≤ Y i x}
  have hclosed : IsClosed feasible := by
    change IsClosed {x | ∀ i, 0 ≤ Y i x}
    rw [show {x | ∀ i, 0 ≤ Y i x} = ⋂ i, {x | 0 ≤ Y i x} by ext x; simp]
    exact isClosed_iInter (fun i => isClosed_le continuous_const (Y i).continuous)
  obtain ⟨p, hp, hmin⟩ := hclosed.exists_infDist_eq_dist
    (show feasible.Nonempty from ⟨0, fun i => by simp⟩) z
  have hbest (x : V n) (hx : x ∈ feasible) : dist z p ≤ dist z x :=
    hmin ▸ infDist_le_dist_of_mem hx
  let s : Finset (Fin m) := Finset.univ.filter (fun i => Y i p = 0)
  let K : Submodule ℝ (V n) := ⨅ i : s, (Y i).ker
  have hpK : p ∈ K := by
    change p ∈ ⨅ i : s, (Y i).ker
    rw [Submodule.mem_iInf]
    intro i
    exact (Finset.mem_filter.mp i.property).2
  have hproj : candidate Y z s = p := by
    change K.starProjection z = p
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hpK
    intro d hd
    have hin : ∀ᶠ t : ℝ in 𝓝 0, p + t • d ∈ feasible := by
      apply Filter.eventually_all.2
      intro i
      by_cases hi : Y i p = 0
      · have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hd' : ∀ j : s, Y j d = 0 := by
          change d ∈ ⨅ j : s, (Y j).ker at hd
          rw [Submodule.mem_iInf] at hd
          intro j
          exact hd j
        have hz : Y i d = 0 := hd' ⟨i, hmem⟩
        exact Eventually.of_forall (fun t => by simp [hi, hz])
      · have hpos : 0 < Y i p := lt_of_le_of_ne (hp i) (Ne.symm hi)
        have hc : ContinuousAt (fun t : ℝ => Y i (p + t • d)) 0 := by fun_prop
        have he : 0 < (fun t : ℝ => Y i (p + t • d)) 0 := by simpa using hpos
        exact (Filter.Tendsto.eventually hc (Ioi_mem_nhds he)).mono (fun _ hh => le_of_lt hh)
    have hm : IsLocalMin (fun t : ℝ => ‖p + t • d - z‖ ^ 2) 0 := by
      filter_upwards [hin] with t ht
      have h := hbest (p + t • d) ht
      rw [dist_comm z p, dist_comm z (p + t • d), dist_eq_norm, dist_eq_norm] at h
      simpa using pow_le_pow_left₀ (norm_nonneg (p - z)) h 2
    let b : ℝ := 2 * ⟪p - z, d⟫_ℝ
    let c : ℝ := ‖d‖ ^ 2
    have he : (fun t : ℝ => ‖p + t • d - z‖ ^ 2) =
        fun t : ℝ => ‖p - z‖ ^ 2 + t * b + t ^ 2 * c := by
      funext t
      rw [show p + t • d - z = (p - z) + t • d by abel, norm_add_sq_real,
        real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      dsimp [b, c]
      ring
    have hD : HasDerivAt (fun t : ℝ => ‖p - z‖ ^ 2 + t * b + t ^ 2 * c) b 0 := by
      have h := ((((hasDerivAt_id (0 : ℝ)).mul_const b).const_add (‖p - z‖ ^ 2)).fun_add
        (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const c))
      simpa using h
    rw [he] at hm
    have hz : b = 0 := hD.deriv.symm.trans hm.deriv_eq_zero
    dsimp [b] at hz
    rw [← neg_sub p z, inner_neg_left]
    norm_num [show ⟪p - z, d⟫_ℝ = 0 by linarith]
  refine ⟨s, ?_, ?_⟩
  · rw [hproj]
    exact hp
  · intro x hx
    rw [hproj]
    exact hbest x hx
