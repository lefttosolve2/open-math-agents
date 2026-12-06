import OMAStatements.S_arxiv_2412_17385

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17385.main := by
  intro L _ _ K _ x y a b himm hx hy hdist
  have hpos_of_notMem : ∀ z : L, z ∉ K → 0 < Metric.infDist z K := by
    intro z hz
    refine lt_of_le_of_ne Metric.infDist_nonneg (fun h0 => ?_)
    have hne : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
    have hmem_cl : z ∈ closure (K : Set L) :=
      (Metric.mem_closure_iff_infDist_zero hne).2 h0.symm
    obtain ⟨f, hf_mem, hf_lim⟩ := mem_closure_iff_seq_limit.1 hmem_cl
    let g : ℕ → K := fun n => ⟨f n, hf_mem n⟩
    have hgf : CauchySeq g := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hf_lim.cauchySeq ε hε
      exact ⟨N, fun m hm n hn => hN m hm n hn⟩
    obtain ⟨l, hl⟩ := CompleteSpace.complete hgf
    have hl_lim : Filter.Tendsto (fun n => (g n : L)) Filter.atTop (nhds (l : L)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hl
    have hzl : z = (l : L) := tendsto_nhds_unique hf_lim hl_lim
    exact hz (hzl ▸ l.2)
  have hstrict_lt : ∀ k : K, Metric.infDist y K < dist y (k : L) := by
    intro k
    by_contra hle
    push Not at hle
    have hw : y - (k : L) ≠ 0 := sub_ne_zero.2 fun h => hy (h ▸ k.2)
    obtain ⟨c, hc⟩ := himm (y - (k : L)) hw
    have hle2 : Metric.infDist y K ≤ dist y ((k + c : K) : L) :=
      Metric.infDist_le_dist_of_mem (k + c).2
    have heq1 : dist y ((k + c : K) : L) = ‖(y - (k : L)) - (c : L)‖ := by
      rw [dist_eq_norm]
      congr 1
      push_cast
      ring
    have heq2 : ‖y - (k : L)‖ = dist y (k : L) := (dist_eq_norm y (k : L)).symm
    linarith
  have ha0 : a ≠ 0 := by
    intro ha
    have hbad := hstrict_lt b
    rw [ha, ZeroMemClass.coe_zero, zero_mul, zero_add] at hdist
    linarith
  have ultra_eq : ∀ u v w : L, dist u v < dist u w → dist v w = dist u w := by
    intro u v w huvw
    refine le_antisymm ?_ ?_
    · calc
        dist v w ≤ max (dist v u) (dist u w) := IsUltrametricDist.dist_triangle_max v u w
        _ = max (dist u v) (dist u w) := by rw [dist_comm v u]
        _ = dist u w := max_eq_right huvw.le
    · have hle := IsUltrametricDist.dist_triangle_max u v w
      rcases le_max_iff.1 hle with hbad | hok
      · linarith
      · exact hok
  have hkey : ∀ k : K, ‖(a : L)‖ * dist x (k : L) = dist y ((a * k + b : K) : L) := by
    intro k
    have hlt : dist y ((a : L) * x + b) < dist y ((a * k + b : K) : L) :=
      lt_of_le_of_lt hdist (hstrict_lt (a * k + b))
    have heq := ultra_eq y ((a : L) * x + b) ((a * k + b : K) : L) hlt
    rw [← heq, dist_eq_norm, dist_eq_norm]
    have hsub : (a : L) * x + (b : L) - ((a * k + b : K) : L) = (a : L) * (x - (k : L)) := by
      push_cast
      ring
    rw [hsub, norm_mul]
  have hne : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
  have hle : ‖(a : L)‖ * Metric.infDist x K ≤ Metric.infDist y K := by
    refine (Metric.le_infDist hne).2 fun m hm => ?_
    let k : K := a⁻¹ * (⟨m, hm⟩ - b)
    have hmk : ((a * k + b : K) : L) = m := by
      have hk_eq : a * k + b = ⟨m, hm⟩ := by
        dsimp [k]
        rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul, sub_add_cancel]
      exact congrArg Subtype.val hk_eq
    have h1 := mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem (x := x) k.2)
      (norm_nonneg (a : L))
    rw [hkey k, hmk] at h1
    exact h1
  have ha_norm : 0 < ‖(a : L)‖ := by
    refine norm_pos_iff.2 ?_
    exact fun h => ha0 (Subtype.ext h)
  have hge : Metric.infDist y K ≤ ‖(a : L)‖ * Metric.infDist x K := by
    have hdiv : Metric.infDist y K / ‖(a : L)‖ ≤ Metric.infDist x K := by
      refine (Metric.le_infDist hne).2 fun m hm => ?_
      rw [div_le_iff₀ ha_norm, mul_comm]
      let k : K := ⟨m, hm⟩
      have h1 : Metric.infDist y K ≤ dist y ((a * k + b : K) : L) :=
        Metric.infDist_le_dist_of_mem (a * k + b).2
      rw [← hkey k] at h1
      exact h1
    rw [mul_comm ‖(a : L)‖]
    exact (div_le_iff₀ ha_norm).1 hdiv
  have hdx : 0 < Metric.infDist x K := hpos_of_notMem x hx
  exact eq_div_of_mul_eq hdx.ne' (le_antisymm hle hge)
