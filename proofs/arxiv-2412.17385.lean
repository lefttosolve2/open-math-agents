import OMAStatements.S_arxiv_2412_17385

def Pred59 := ∀ {L : Type} [NormedField L] (K : Subfield L) (x : L) (a b : K), a ≠ 0 → Metric.infDist ((a : L)*x+b) K = ‖(a : L)‖ * Metric.infDist x K

lemma strictDist59 {L : Type} [NormedField L] (K : Subfield L) (y : L) (hy : y ∉ K) (h : ∀ w : L, w ≠ 0 → ∃ k : K, ‖w - (k : L)‖ < ‖w‖) (b : K) : Metric.infDist y K < dist y (b : L) := by
  have hn : y - (b:L) ≠ 0 := sub_ne_zero.mpr (fun e => hy (e ▸ b.property))
  obtain ⟨k,hk⟩ := h _ hn
  apply lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (y := ((b+k:K):L)) (b+k).property)
  simpa [dist_eq_norm, sub_sub] using hk

theorem affine_dist_aux {L : Type} [NormedField L] (a b x k : L) :
    dist (a*x+b) (a*k+b) = ‖a‖ * dist x k := by
  simp only [dist_eq_norm]
  rw [show a*x+b-(a*k+b) = a*(x-k) by ring, norm_mul]

theorem pred_lemma_5_9 : Pred59 := by
  intro L inst K x a b ha
  have ha' : (a : L) ≠ 0 := by exact_mod_cast ha
  have hp := norm_pos_iff.mpr ha'
  have hK : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
  apply le_antisymm
  · rw [mul_comm ‖(a:L)‖, ← div_le_iff₀ hp]
    apply (Metric.le_infDist hK).2
    intro k hk
    rw [div_le_iff₀ hp, mul_comm (dist x k)]
    calc
      Metric.infDist ((a:L)*x+b) K ≤ dist ((a:L)*x+b) ((a:L)*(k:L)+b) :=
        Metric.infDist_le_dist_of_mem (K.add_mem (K.mul_mem a.property hk) b.property)
      _ = ‖(a:L)‖ * dist x k := affine_dist_aux (a:L) (b:L) x k
  · apply (Metric.le_infDist hK).2
    intro k hk
    let z : L := (k - b) / a
    have hz : z ∈ K := K.div_mem (K.sub_mem hk b.property) a.property
    have he : (a:L)*z+b = k := by dsimp [z]; field_simp; ring
    calc
      _ ≤ ‖(a:L)‖ * dist x z := mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hz) hp.le
      _ = dist ((a:L)*x+b) k := by rw [← affine_dist_aux (a:L) (b:L), he]

theorem zero_coeff_contra {L : Type} [NormedField L] [IsUltrametricDist L]
    (K : Subfield L) (y : L) (hy : y ∉ K)
    (happrox : ∀ w : L, w ≠ 0 → ∃ k : K, ‖w - (k : L)‖ < ‖w‖)
    (b : K) (hball : dist y (b : L) ≤ Metric.infDist y K) : False := by
  have hs := strictDist59 K y hy happrox b
  linarith

lemma infDist_ball59 {L : Type} [NormedField L] [IsUltrametricDist L] (K : Subfield L) (u v : L) (h : ∀ k : K, dist u v < dist u (k:L)) : Metric.infDist v K = Metric.infDist u K := by
  have he (k : L) (hk : k ∈ K) : dist v k = dist u k := by
    have hlt := h ⟨k,hk⟩
    change dist u v < dist u k at hlt
    apply le_antisymm
    · exact (IsUltrametricDist.dist_triangle_max v u k).trans (max_le (by simpa [dist_comm] using hlt.le) le_rfl)
    · exact (le_max_iff.mp (IsUltrametricDist.dist_triangle_max u v k)).resolve_left (not_le.mpr hlt)
  have hK : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
  apply le_antisymm <;> apply (Metric.le_infDist hK).2 <;> intro k hk
  · rw [← he k hk]; exact Metric.infDist_le_dist_of_mem hk
  · rw [he k hk]; exact Metric.infDist_le_dist_of_mem hk

lemma posDist59 {L : Type} [NormedField L] (K : Subfield L) [CompleteSpace K] (x : L) (hx : x ∉ K) : 0 < Metric.infDist x K := by
  have hc : IsComplete (K : Set L) := completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace K)
  apply (Metric.infDist_pos_iff_notMem_closure (s := (K:Set L)) ⟨0,K.zero_mem⟩).mp
  simpa [hc.isClosed.closure_eq] using hx

theorem main_of_pred_lemma_5_9 (h_pred_lemma_5_9 : Pred59) : ∀ (L : Type) [NormedField L] [IsUltrametricDist L] (K : Subfield L) [CompleteSpace K] (x y : L) (a b : K), (∀ w : L, w ≠ 0 → ∃ k : K, ‖w - (k : L)‖ < ‖w‖) → x ∉ K → y ∉ K → dist y ((a : L) * x + b) ≤ Metric.infDist y K → ‖(a : L)‖ = Metric.infDist y K / Metric.infDist x K := by
  intro L _ _ K _ x y a b happ hx hy hball
  have ha : a ≠ 0 := by
    intro ha
    subst a
    exact zero_coeff_contra K y hy happ b (by simpa using hball)
  have hz := infDist_ball59 K y ((a:L)*x+b) (fun k => hball.trans_lt (strictDist59 K y hy happ k))
  apply (eq_div_iff (posDist59 K x hx).ne').2
  exact (h_pred_lemma_5_9 K x a b ha).symm.trans hz

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17385.main := by
  exact main_of_pred_lemma_5_9 pred_lemma_5_9
