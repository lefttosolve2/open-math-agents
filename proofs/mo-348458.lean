import OMAStatements.S_mo_348458
import Mathlib

open OMA.S_mo_348458 OMA.S_mo_348458.LexTriangle OMA.S_mo_348458.LexSharp

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_348458.main := by
  refine ⟨?_, ?_⟩
  · intro n S c b K t hb hbK ht hS hc hsum σ h0 hle x hx z hz
    have hK : 0 < K := hb.trans_le hbK
    have hxz : x (σ 0) ≤ z (σ 0) := hx.2 0 z hz (fun j hj => absurd hj (Fin.not_lt_zero j))
    have hs := hsum σ x hx z hz
    have h1 : ∑ i, c i * x i ≤
        ∑ i, (K * x i + if i = σ 0 then (c (σ 0) - K) * x (σ 0) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · rw [h]; exact le_of_eq (by ring)
      · have := mul_le_mul_of_nonneg_right (hle i h) (hS x hx.1 i)
        linarith
    have h2 : ∑ i, (b * z i + if i = σ 0 then (c (σ 0) - b) * z (σ 0) else 0)
        ≤ ∑ i, c i * z i := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · rw [h]; exact le_of_eq (by ring)
      · have := mul_le_mul_of_nonneg_right (hc i) (hS z hz i)
        linarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h1 h2
    have k1 : b * (c (σ 0) - K) ≤ K * (c (σ 0) - b) := by
      have := mul_le_mul_of_nonneg_right hbK (show 0 ≤ c (σ 0) by linarith)
      linarith only [this]
    have n1 : 0 ≤ K * (c (σ 0) - b) := mul_nonneg hK.le (by linarith)
    have k2 := mul_le_mul k1 hxz (hS x hx.1 _) n1
    have k3 := le_mul_of_one_le_left (mul_nonneg n1 (hS z hz (σ 0))) ht
    calc b * (∑ i, c i * x i) ≤ b * (K * ∑ i, x i + (c (σ 0) - K) * x (σ 0)) :=
          mul_le_mul_of_nonneg_left h1 hb.le
      _ ≤ b * (K * (t * ∑ i, z i) + (c (σ 0) - K) * x (σ 0)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hs hK.le) le_rfl) hb.le
      _ ≤ (t * K) * (b * ∑ i, z i + (c (σ 0) - b) * z (σ 0)) := by linarith only [k2, k3]
      _ ≤ (t * K) * ∑ i, c i * z i :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) hK.le)
  · intro b K M t C hb hbK hKM ht hC hCb
    have hK : 0 < K := hb.trans_le hbK
    have ht0 : 0 < t := by linarith
    have hE : 0 ≤ C * (M + K - 2 * b) := mul_nonneg hC (by linarith)
    have hE1 : 0 < C * (M + K - 2 * b) + 1 := by linarith
    have hg : 0 < t * K - C * b := by linarith
    obtain ⟨u, hu, hu4, huE⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ 1/4 ∧
        u * (C * (M + K - 2 * b) + 1) ≤ t * K - C * b :=
      ⟨min (1/4) ((t * K - C * b) / (C * (M + K - 2 * b) + 1)),
        lt_min (by norm_num) (div_pos hg hE1), min_le_left _ _,
        (le_div_iff₀ hE1).1 (min_le_right _ _)⟩
    have h12 : 0 < 1 - 2 * u := by linarith only [hu4]
    have hPH : P t u ⊆ {x : Point | 0 ≤ x 2 ∧ u * x 2 ≤ (1 - 2*u) * x 0 ∧
        u * x 2 ≤ (1 - 2*u) * x 1 ∧
        (1 - 2*u) * (x 0 + x 1) + (t - 2*u) * x 2 = t * (1 - 2*u) ∧
        1 ≤ x 0 + x 1 + x 2} := by
      refine convexHull_min ?_ ?_
      · have hm : 0 ≤ (1 - 2*u) * t := mul_nonneg h12.le ht0.le
        rintro x (rfl | rfl | rfl)
        · show 0 ≤ (0:ℝ) ∧ u * 0 ≤ (1 - 2*u) * t ∧ u * 0 ≤ (1 - 2*u) * 0 ∧
            (1 - 2*u) * (t + 0) + (t - 2*u) * 0 = t * (1 - 2*u) ∧ 1 ≤ t + 0 + 0
          refine ⟨le_rfl, ?_, ?_, by ring, ?_⟩
          · rw [mul_zero]; exact hm
          · rw [mul_zero, mul_zero]
          · rw [add_zero, add_zero]; exact ht
        · show 0 ≤ (0:ℝ) ∧ u * 0 ≤ (1 - 2*u) * 0 ∧ u * 0 ≤ (1 - 2*u) * t ∧
            (1 - 2*u) * (0 + t) + (t - 2*u) * 0 = t * (1 - 2*u) ∧ 1 ≤ 0 + t + 0
          refine ⟨le_rfl, ?_, ?_, by ring, ?_⟩
          · rw [mul_zero, mul_zero]
          · rw [mul_zero]; exact hm
          · rw [zero_add, add_zero]; exact ht
        · show 0 ≤ 1 - 2*u ∧ u * (1 - 2*u) ≤ (1 - 2*u) * u ∧ u * (1 - 2*u) ≤ (1 - 2*u) * u ∧
            (1 - 2*u) * (u + u) + (t - 2*u) * (1 - 2*u) = t * (1 - 2*u) ∧
            1 ≤ u + u + (1 - 2*u)
          exact ⟨h12.le, (mul_comm _ _).le, (mul_comm _ _).le, by ring, le_of_eq (by ring)⟩
      · rintro x ⟨x1, x2, x3, x4, x5⟩ y ⟨y1, y2, y3, y4, y5⟩ p q hp hq hpq
        simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine ⟨add_nonneg (mul_nonneg hp x1) (mul_nonneg hq y1), ?_, ?_, ?_, ?_⟩
        · linarith only [mul_le_mul_of_nonneg_left x2 hp, mul_le_mul_of_nonneg_left y2 hq]
        · linarith only [mul_le_mul_of_nonneg_left x3 hp, mul_le_mul_of_nonneg_left y3 hq]
        · linear_combination p * x4 + q * y4 + t * (1 - 2*u) * hpq
        · linarith only [mul_le_mul_of_nonneg_left x5 hp, mul_le_mul_of_nonneg_left y5 hq, hpq]
    have nonneg : ∀ x ∈ P t u, ∀ i, 0 ≤ x i := by
      intro x hx i
      obtain ⟨h1, h2, h3, _, _⟩ := hPH hx
      have e0 : 0 ≤ x 0 := le_of_not_gt fun h => by
        linarith only [mul_neg_of_pos_of_neg h12 h, mul_nonneg hu.le h1, h2]
      have e1 : 0 ≤ x 1 := le_of_not_gt fun h => by
        linarith only [mul_neg_of_pos_of_neg h12 h, mul_nonneg hu.le h1, h3]
      fin_cases i
      exacts [e0, e1, h1]
    have mem : ∀ x ∈ ({A t, B t, D u} : Set Point), x ∈ P t u :=
      fun x hx => subset_convexHull ℝ _ hx
    have key : ∀ j : Fin 3, j ≠ 2 → ∃ V : Point, (V = A t ∨ V = B t) ∧ V ∈ P t u ∧
        V j = 0 ∧ V 2 = 0 ∧ ∀ x ∈ P t u, x j = 0 → x = V := by
      intro j hj
      have cancel : ∀ y : ℝ, (1 - 2*u) * y = t * (1 - 2*u) → y = t :=
        fun y h => mul_left_cancel₀ (ne_of_gt h12) (h.trans (mul_comm _ _))
      fin_cases j
      · refine ⟨B t, Or.inr rfl, mem (B t) (by simp), rfl, rfl, fun x hx h => ?_⟩
        obtain ⟨h1, h2, h3, h4, h5⟩ := hPH hx
        change x 0 = 0 at h
        have hx2 : x 2 = 0 := le_antisymm (le_of_not_gt fun hp => by
          rw [h] at h2
          linarith only [h2, mul_pos hu hp]) h1
        rw [h, hx2] at h4
        have := cancel (x 1) (by linarith only [h4])
        funext i
        fin_cases i
        exacts [h, this, hx2]
      · refine ⟨A t, Or.inl rfl, mem (A t) (by simp), rfl, rfl, fun x hx h => ?_⟩
        obtain ⟨h1, h2, h3, h4, h5⟩ := hPH hx
        change x 1 = 0 at h
        have hx2 : x 2 = 0 := le_antisymm (le_of_not_gt fun hp => by
          rw [h] at h3
          linarith only [h3, mul_pos hu hp]) h1
        rw [h, hx2] at h4
        have := cancel (x 0) (by linarith only [h4])
        funext i
        fin_cases i
        exacts [this, h, hx2]
      · exact absurd rfl hj
    have lex : ∀ σ : Equiv.Perm (Fin 3), ∃ V : Point, (V = A t ∨ V = B t) ∧
        LexMin (P t u) σ V ∧ ∀ x, LexMin (P t u) σ x → x = V := by
      intro σ
      have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      obtain ⟨j, hj, hjdef⟩ : ∃ j : Fin 3, j ≠ 2 ∧ (σ 0 = j ∨ σ 0 = 2 ∧ σ 1 = j) := by
        by_cases h : σ 0 = 2
        · exact ⟨σ 1, fun h' => h01 (h.trans h'.symm), Or.inr ⟨h, rfl⟩⟩
        · exact ⟨σ 0, h, Or.inl rfl⟩
      obtain ⟨V, hV, hVP, hVj, hV2, huniq⟩ := key j hj
      refine ⟨V, hV, ⟨hVP, fun i z hz hag => ?_⟩, fun x hx => huniq x hx.1 ?_⟩
      · by_cases hi : σ i = j ∨ σ i = 2
        · have : V (σ i) = 0 := by
            rcases hi with h | h <;> rw [h] <;> assumption
          rw [this]; exact nonneg z hz _
        · have : z j = 0 := by
            rcases hjdef with h | ⟨h, h'⟩
            · have f : ∀ k : Fin 3, k ≠ 0 → 0 < k := by decide
              have := hag 0 (f i (fun e => hi (Or.inl (by rw [e]; exact h))))
              rwa [h, hVj] at this
            · have h0 : i ≠ 0 := fun e => hi (Or.inr (by rw [e, h]))
              have h1 : i ≠ 1 := fun e => hi (Or.inl (by rw [e, h']))
              have f : ∀ k : Fin 3, k ≠ 0 → k ≠ 1 → 1 < k := by decide
              have := hag 1 (f i h0 h1)
              rwa [h', hVj] at this
          exact (congrFun (huniq z hz this) (σ i)).ge
      · have first := hx.2 0 V hVP (fun k hk => absurd hk (Fin.not_lt_zero k))
        rcases hjdef with h | ⟨h, h'⟩
        · rw [h, hVj] at first
          exact le_antisymm first (nonneg x hx.1 _)
        · rw [h, hV2] at first
          have e : x 2 = 0 := le_antisymm first (nonneg x hx.1 _)
          have := hx.2 1 V hVP (fun k hk => by
            have f : ∀ k : Fin 3, k < 1 → k = 0 := by decide
            rw [f k hk, h, hV2, e])
          rw [h', hVj] at this
          exact le_antisymm this (nonneg x hx.1 _)
    have cD : cost (weights b K M) (D u) = b + u * (M + K - 2 * b) := by
      unfold cost
      rw [Fin.sum_univ_three]
      show M * u + K * u + b * (1 - 2*u) = _
      ring
    refine ⟨u, hu, by linarith only [hu4], nonneg, mem (D u) (by simp), ?_, fun z hz => ?_, ?_,
      fun σ => ?_, fun σ x hx => ?_⟩
    · rw [Fin.sum_univ_three]
      show u + u + (1 - 2*u) = 1
      ring
    · rw [Fin.sum_univ_three]
      obtain ⟨_, _, _, _, h⟩ := hPH hz
      exact h
    · rw [cD]
      have : 0 ≤ u * (M + K - 2 * b) := mul_nonneg hu.le (by linarith)
      linarith only [this, hb]
    · obtain ⟨V, _, h1, h2⟩ := lex σ
      exact ⟨V, h1, h2⟩
    · obtain ⟨V, hV, _, h2⟩ := lex σ
      have hlt : C * cost (weights b K M) (D u) < K * t := by
        rw [cD]
        linarith only [huE, hu]
      rw [h2 x hx]
      rcases hV with rfl | rfl
      · have e : cost (weights b K M) (A t) = M * t := by
          unfold cost
          rw [Fin.sum_univ_three]
          show M * t + K * 0 + b * 0 = M * t
          ring
        refine ⟨?_, ?_⟩
        · rw [Fin.sum_univ_three]
          show t + 0 + 0 = t
          ring
        · rw [e]
          exact hlt.trans_le (mul_le_mul_of_nonneg_right hKM ht0.le)
      · have e : cost (weights b K M) (B t) = K * t := by
          unfold cost
          rw [Fin.sum_univ_three]
          show M * 0 + K * t + b * 0 = K * t
          ring
        refine ⟨?_, ?_⟩
        · rw [Fin.sum_univ_three]
          show 0 + t + 0 = t
          ring
        · rw [e]
          exact hlt
