import OMAStatements.S_mo_244449

open Filter Set
open scoped Topology

private theorem monotone_tail {g dg : ℝ → ℝ} (a : ℝ)
    (hd : ∀ t ≥ a, HasDerivAt g (dg t) t) (hp : ∀ t ≥ a, 0 ≤ dg t) :
    MonotoneOn g (Ici a) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici a)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact hp _ (interior_subset ht)

theorem OMA.solution : type_of% @OMA.S_mo_244449.main := by
  intro E _ _ _ f x V dV hf hx hV hspeed hb
  let W := V ∘ x
  have hW : MonotoneOn W (Ici 0) :=
    monotone_tail 0 hV (fun t ht => (norm_nonneg _).trans (hspeed t ht))
  have disp (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      dist (x t) (x s) ≤ W t - W s := by
    obtain ⟨l, hl, he⟩ := exists_dual_vector'' ℝ (x t - x s)
    let g := fun u => W u - l (x u)
    have hder (u : ℝ) (hu : 0 ≤ u) :
        HasDerivAt g (dV u - l (f (x u))) u :=
      (hV u hu).sub (l.hasFDerivAt.comp_hasDerivAt u (hx u hu))
    have hnonneg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ dV u - l (f (x u)) := by
      have hb₁ : l (f (x u)) ≤ ‖f (x u)‖ := calc
        _ ≤ ‖l (f (x u))‖ := le_abs_self _
        _ ≤ ‖l‖ * ‖f (x u)‖ := l.le_opNorm _
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hl (norm_nonneg (f (x u)))
      exact sub_nonneg.mpr (hb₁.trans (hspeed u hu))
    have e := monotone_tail 0 hder hnonneg hs (hs.trans hst) hst
    change l (x t - x s) = ‖x t - x s‖ at he
    rw [dist_eq_norm, ← he, map_sub]
    dsimp [g] at e
    linarith
  have hc : CauchySeq x := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let S := W '' Ici (0 : ℝ)
    have hS : S.Nonempty := ⟨W 0, 0, mem_Ici.mpr (le_refl 0), rfl⟩
    obtain ⟨_, ⟨T, hT, rfl⟩, hTval⟩ :=
      exists_lt_of_lt_csSup hS (show sSup S - ε < sSup S by linarith)
    refine ⟨T, ?_⟩
    intro s hs t ht
    have bound (u : ℝ) (hu : T ≤ u) : sSup S - ε < W u ∧ W u ≤ sSup S :=
      ⟨hTval.trans_le (hW hT (hT.trans hu) hu), le_csSup hb ⟨u, hT.trans hu, rfl⟩⟩
    rcases le_total s t with h | h
    · rw [dist_comm]
      have e := disp s t (hT.trans hs) h
      linarith [(bound s hs).1, (bound t ht).2]
    · have e := disp t s (hT.trans ht) h
      linarith [(bound t ht).1, (bound s hs).2]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, ha, ?_⟩
  by_contra hne
  let c := ‖f a‖ / 2
  have hcpos : 0 < c := half_pos (norm_pos_iff.mpr hne)
  obtain ⟨l, hl, he⟩ := exists_dual_vector'' ℝ (f a)
  have htend : Tendsto (fun t => l (f (x t))) atTop (𝓝 (l (f a))) :=
    l.continuous.continuousAt.tendsto.comp (hf.continuousAt.tendsto.comp ha)
  have hevent := htend.eventually (eventually_gt_nhds
    (show c < l (f a) by rw [he]; dsimp [c] at *; linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hevent
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc c hcpos
  let t := max 0 (max T N)
  have ht0 : 0 ≤ t := le_max_left _ _
  have htT : T ≤ t := (le_max_left T N).trans (le_max_right _ _)
  have htN : N ≤ t := (le_max_right T N).trans (le_max_right _ _)
  let g := fun u => l (x u) - c * u
  have hmono : MonotoneOn g (Ici t) := by
    apply monotone_tail t (dg := fun u => l (f (x u)) - c)
    · intro u hu
      exact (l.hasFDerivAt.comp_hasDerivAt u (hx u (ht0.trans hu))).sub
        (by simpa using (hasDerivAt_id u).const_mul c)
    · intro u hu
      exact sub_nonneg.mpr (hT u (htT.trans hu)).le
  have h₁ := hmono (mem_Ici.mpr (le_refl t))
    (mem_Ici.mpr (by linarith : t ≤ t + 1)) (by linarith : t ≤ t + 1)
  change l (x t) - c * t ≤ l (x (t + 1)) - c * (t + 1) at h₁
  have h₂ := hN (t + 1) (by linarith) t htN
  rw [dist_eq_norm] at h₂
  have h₃ : l (x (t + 1) - x t) ≤ ‖x (t + 1) - x t‖ := calc
    _ ≤ ‖l (x (t + 1) - x t)‖ := le_abs_self _
    _ ≤ ‖l‖ * ‖x (t + 1) - x t‖ := l.le_opNorm _
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hl (norm_nonneg (x (t + 1) - x t))
  rw [map_sub] at h₃
  linarith
