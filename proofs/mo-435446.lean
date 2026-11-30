import OMAStatements.S_mo_435446

open OMA.S_mo_435446
open scoped BigOperators

open EMetric Metric Filter Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_435446.main := by
  constructor
  · intro E _ _ A T L hA hL hcover
    have hbound : ∀ x, infEDist (T x) (T '' A) ≤ (L : ENNReal) * infEDist x A := by
      intro x
      have : Nonempty A := ⟨hA.some, hA.some_mem⟩
      rw [show infEDist x A = ⨅ a : A, edist x (a : E) by simp [infEDist, iInf_subtype],
        ENNReal.mul_iInf (by simp)]
      exact le_iInf fun a : A =>
        (infEDist_le_edist_of_mem (mem_image_of_mem T a.property)).trans (hL x a)
    apply hausdorffEDist_le_of_infEDist
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hcover hy
      refine (hbound x).trans ?_
      gcongr
      exact infEDist_le_hausdorffEDist_of_mem hx
    · intro y hy
      rw [infEDist_zero_of_mem (subset_closure (subset_convexHull ℝ _ hy))]
      exact bot_le
  · let r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
    let X : ℕ → Set ℝ := fun n => Icc 0 (r n / 2) ∪ {r n}
    have hp (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have hr (n : ℕ) : r (n + 1) = r n / 2 := by simp [r, pow_succ, div_eq_mul_inv, mul_comm]
    have h0 (n : ℕ) : 0 ∈ X n := Or.inl ⟨le_rfl, by linarith [hp n]⟩
    have hcap (n : ℕ) : X n ⊆ Icc 0 (r n) := by
      rintro x (hx | hx)
      · exact ⟨hx.1, by linarith [hx.2, hp n]⟩
      · rw [mem_singleton_iff] at hx
        subst x
        exact ⟨(hp n).le, le_rfl⟩
    have hle (n : ℕ) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hanti : Antitone X := antitone_nat_of_succ_le (by
      intro n x hx
      have hh := hcap (n + 1) hx
      rw [hr] at hh
      exact Or.inl hh)
    refine ⟨Icc 0 1, fun x => x ^ 2 / 4, X, ?_, hanti, ?_, ?_⟩
    · intro x hx
      exact ⟨by positivity, by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]⟩
    · intro n
      refine ⟨fun x hx => ⟨(hcap n hx).1, (hcap n hx).2.trans (hle n)⟩,
        isClosed_Icc.union isClosed_singleton, ?_, ?_⟩
      · intro hconv
        have ha : r n / 2 ∈ X n := Or.inl ⟨by linarith [hp n], le_rfl⟩
        have hb : r n ∈ X n := Or.inr rfl
        have hm := hconv.midpoint_mem ha hb
        rw [midpoint_eq_smul_add, smul_eq_mul] at hm
        norm_num [invOf_eq_inv] at hm
        rcases hm with hm | hm
        · linarith [hm.2, hp n]
        · linarith [mem_singleton_iff.mp hm, hp n]
      · intro x hx
        have h := hcap n hx
        refine Or.inl ⟨by positivity, ?_⟩
        have hx1 : x ≤ 1 := h.2.trans (hle n)
        nlinarith [mul_nonneg h.1 (sub_nonneg.mpr hx1), h.2, hp n]
    · have hα (n : ℕ) : nonconvexity (X n) ≤ ENNReal.ofReal (r n) := by
        have hsub : closure (convexHull ℝ (X n)) ⊆ Icc 0 (r n) :=
          closure_minimal (convexHull_min (hcap n) (convex_Icc _ _)) isClosed_Icc
        apply hausdorffEDist_le_of_mem_edist
        · intro y hy
          refine ⟨0, h0 n, ?_⟩
          rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (hsub hy).1]
          exact ENNReal.ofReal_le_ofReal (hsub hy).2
        · intro y hy
          exact ⟨y, subset_closure (subset_convexHull ℝ _ hy), by simp⟩
      have ht : Tendsto r atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ENNReal.tendsto_ofReal ht) (fun _ => bot_le) hα
