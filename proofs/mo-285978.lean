import OMAStatements.S_mo_285978

open Set Filter OMA.S_mo_285978
open scoped Topology

private def jumpDist (x y : ℕ) : ℝ := if x = y then 0 else 1

private abbrev discreteNatMetric : MetricSpace ℕ := by
  refine MetricSpace.ofDistTopology jumpDist (by simp [jumpDist])
    (by intro x y; simp [jumpDist, eq_comm]) ?_ ?_ ?_
  · intro x y z
    by_cases hxy : x = y
    · subst y
      simp [jumpDist]
    · by_cases hyz : y = z <;> by_cases hxz : x = z <;>
        norm_num [jumpDist, hxy, hyz, hxz] <;> split <;> norm_num
  · intro s
    refine ⟨fun _ x hx => ⟨1, zero_lt_one, fun y hy => ?_⟩,
      fun _ => isOpen_discrete _⟩
    have hxy : x = y := by
      by_contra hne
      simp [jumpDist, hne] at hy
    rwa [← hxy]
  · intro x y h
    by_contra hne
    simp [jumpDist, hne] at h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285978.main) := by
  intro h
  let p : ℕ → WithTop ℕ
    | 0 => ⊤
    | n + 1 => n
  have hp : Function.Injective p := by
    intro x y hxy
    cases x <;> cases y <;> simpa [p] using hxy
  let Z : Set (ℕ × WithTop ℕ) := {z | p z.1 = z.2}
  have hpc : Continuous p := continuous_of_discreteTopology
  have hc : IsClosed Z := isClosed_eq (hpc.comp continuous_fst) continuous_snd
  let sq : ℕ → ℝ := fun n => (n : ℝ)^2
  have hsq : Function.Injective sq := by
    apply StrictMono.injective
    intro x y hxy
    change (x : ℝ)^2 < (y : ℝ)^2
    exact pow_lt_pow_left₀ (by exact_mod_cast hxy) (by positivity) (by decide)
  let e : Z → ℝ := fun z => sq z.1.1
  have hsc : Continuous sq := continuous_of_discreteTopology
  have he : Continuous e := hsc.comp (continuous_fst.comp continuous_subtype_val)
  have hei : Function.Injective e := by
    intro x y hh
    have hxy : x.1.1 = y.1.1 := hsq hh
    apply Subtype.ext
    exact Prod.ext hxy (x.property.symm.trans ((congrArg p hxy).trans y.property))
  let d : Z → Z → ℝ := fun x y => dist (e x) (e y)
  have hd : ContinuousMetric d := by
    refine ⟨(he.comp continuous_fst).dist (he.comp continuous_snd), fun _ _ => dist_nonneg, ?_,
      fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩
    exact fun x y => dist_eq_zero.trans hei.eq_iff
  have hs (x y : Z) (hh : x.1.2 = y.1.2) : d x y = jumpDist x.1.1 y.1.1 := by
    have hxy : x.1.1 = y.1.1 := hp (x.property.trans (hh.trans y.property.symm))
    simp [d, e, hxy, jumpDist]
  have hcoarse : ∃ R : ℝ, 0 ≤ R ∧ ∀ (y : ℕ) (a : WithTop ℕ),
      ∃ z : Z, z.1.2 = a ∧ jumpDist y z.1.1 ≤ R := by
    refine ⟨1, zero_le_one, fun y a => ?_⟩
    induction a using WithTop.recTopCoe with
    | top => exact ⟨⟨(0, ⊤), rfl⟩, rfl, by simp [jumpDist]; split <;> norm_num⟩
    | coe n => exact ⟨⟨(n+1, n), rfl⟩, rfl, by simp [jumpDist]; split <;> norm_num⟩
  have hlocal : LocallyCompactSpace ℕ := by
    constructor
    intro x U hU
    refine ⟨{x}, (isOpen_discrete _).mem_nhds (mem_singleton x), ?_, isCompact_singleton⟩
    exact singleton_subset_iff.mpr (mem_of_mem_nhds hU)
  obtain ⟨D, ⟨hD, _, hzero, _, htri⟩, hslice, hmajor⟩ :=
    @h ℕ (WithTop ℕ) discreteNatMetric hlocal inferInstance inferInstance inferInstance
      Z hc hcoarse d hd hs
  let o : Z := ⟨(0, ⊤), rfl⟩
  let z : ℕ → Z := fun n => ⟨(n+1, ↑n), rfl⟩
  have hlim : Tendsto (fun n : ℕ => D (0, (n : WithTop ℕ)) o) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => ((0, (n : WithTop ℕ)), (o : ℕ × WithTop ℕ)))
        atTop (𝓝 ((o : ℕ × WithTop ℕ), (o : ℕ × WithTop ℕ))) :=
      (tendsto_const_nhds.prodMk_nhds WithTop.tendsto_coe_atTop).prodMk_nhds tendsto_const_nhds
    simpa only [Function.comp_def, (hzero _ _).2 rfl] using hD.continuousAt.tendsto.comp ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const zero_lt_one)
  let n := N+1
  have hn := hN n (by dsimp [n]; omega)
  have hb := (hmajor (z n) o).trans (htri (z n) (0, (n : WithTop ℕ)) o)
  change dist (sq (n+1)) (sq 0) ≤ D (n+1, ↑n) (0, ↑n) + D (0, ↑n) o at hb
  simp only [sq, Nat.cast_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] at hb
  rw [hslice, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hb
  change ((↑(n+1 : ℕ) : ℝ)^2) ≤ jumpDist (n+1) 0 + D (0, ↑n) o at hb
  rw [show jumpDist (n+1) 0 = 1 by simp [jumpDist]] at hb
  push_cast at hb
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
  nlinarith
