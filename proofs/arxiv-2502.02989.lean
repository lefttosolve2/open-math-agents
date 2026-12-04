import OMAStatements.S_arxiv_2502_02989

namespace OMA.P_arxiv_2502_02989

open OMA.S_arxiv_2502_02989 Filter Asymptotics
open scoped Topology

theorem solution : type_of% @OMA.S_arxiv_2502_02989.main := by
  intro n Ω d z M _ _ _ _ _ hz _ hlim
  rw [isLittleO_iff_tendsto']
  · have hscale : Tendsto (fun r : ℝ => z * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        have h := (tendsto_const_nhds (x := z)).mul hid
        rwa [mul_zero] at h
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact mul_pos hz hr
    have h1 : Tendsto (fun r : ℝ => sausageVolume Ω (z * r) / (z * r) ^ ((n : ℝ) - d))
        (𝓝[>] 0) (𝓝 M) := hlim.comp hscale
    have hdiff : Tendsto (fun r : ℝ =>
        z ^ ((n : ℝ) - d) *
          (sausageVolume Ω (z * r) / (z * r) ^ ((n : ℝ) - d) -
            sausageVolume Ω r / r ^ ((n : ℝ) - d)))
        (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := z ^ ((n : ℝ) - d))).mul (h1.sub hlim)
      rw [sub_self, mul_zero] at h
      exact h
    refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hr_pow : r ^ ((n : ℝ) - d) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    have hz_pow : z ^ ((n : ℝ) - d) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
    rw [Real.mul_rpow hz.le hr.le]
    field_simp [hr_pow, hz_pow]
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) hzero
    exact ((Real.rpow_pos_of_pos hr _).ne' hzero).elim

end OMA.P_arxiv_2502_02989

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02989.main :=
  OMA.P_arxiv_2502_02989.solution
