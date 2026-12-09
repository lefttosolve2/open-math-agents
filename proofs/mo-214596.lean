import OMAStatements.S_mo_214596
import Mathlib

open Filter Topology OMA.S_mo_214596 in
theorem OMA.solution : type_of% @OMA.S_mo_214596.main := by
  intro n m K H G Hn Gn x xlim hK hKc hHc hHv hGc hGv ⟨y, hy, hGy⟩ hHn hGn hx hopt ⟨φ, hφ, hlim⟩
  have hP : map φ atTop ≤ atTop := hφ.tendsto_atTop
  have U : ∀ {F : ℕ → E n → ℝ} {f : E n → ℝ}, TendstoUniformlyOn F f atTop K →
      TendstoUniformlyOn F f (map φ atTop) K := fun h u hu => hP (h u hu)
  have hxK : ∀ k, x (φ k) ∈ K := fun k => (hx _).1
  have hlK : xlim ∈ K := hK.isClosed.mem_of_tendsto hlim (.of_forall hxK)
  have hW : Tendsto x (map φ atTop) (𝓝[K] xlim) :=
    tendsto_map'_iff.2 (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall hxK⟩)
  refine ⟨hlK, fun i => le_of_tendsto' ((U (hGn i)).tendsto_comp (hGc i xlim hlK) hW)
    fun N => Set.mem_iInter.1 (hx N).2 i, fun z hz hGz => ?_⟩
  have key : ∀ t ∈ Set.Ioo (0 : ℝ) 1, H xlim ≤ (1 - t) * H z + t * H y := fun t ht => by
    have h1 : (0 : ℝ) ≤ 1 - t := by linarith [ht.2]
    have hwK : (1 - t) • z + t • y ∈ K := hKc hz hy h1 ht.1.le (by ring)
    have hwG : ∀ i, G i ((1 - t) • z + t • y) < 0 := fun i => by
      have := (hGv i).2 hz hy h1 ht.1.le (by ring)
      simp only [smul_eq_mul] at this
      nlinarith [mul_nonneg h1 (neg_nonneg.2 (hGz i)), mul_pos ht.1 (neg_pos.2 (hGy i))]
    have hev : ∀ᶠ N in atTop, Hn N (x N) ≤ Hn N ((1 - t) • z + t • y) := by
      filter_upwards [eventually_all.2 fun i => ((hGn i).tendsto_at hwK).eventually_lt_const (hwG i)]
        with N hN
      exact hopt N _ ⟨hwK, Set.mem_iInter.2 fun i => (hN i).le⟩
    have := hHv.2 hz hy h1 ht.1.le (by ring)
    simp only [smul_eq_mul] at this
    exact (le_of_tendsto_of_tendsto ((U hHn).tendsto_comp (hHc xlim hlK) hW)
      (((hHn.tendsto_at hwK)).mono_left hP) (hP hev)).trans this
  have hT : Tendsto (fun t : ℝ => (1 - t) * H z + t * H y) (𝓝[>] 0) (𝓝 (H z)) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ => (1 - t) * H z + t * H y).tendsto 0).mono_left
      nhdsWithin_le_nhds
  exact ge_of_tendsto hT (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using key t ht)
