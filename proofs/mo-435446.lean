import OMAStatements.S_mo_435446

open OMA.S_mo_435446 EMetric Metric Filter Set Topology
theorem OMA.solution : type_of% @OMA.S_mo_435446.main := by
  constructor
  · intro E _ _ A T L hA hT hinc
    haveI : Nonempty A := hA.to_subtype
    apply hausdorffEDist_le_of_infEDist
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := hinc hz
      have hi : infEDist (T x) (T '' A) ≤ (L : ENNReal) * infEDist x A := by
        have he : infEDist x A = ⨅ y : A, edist x y := by
          simp only [infEDist, iInf_subtype]
        rw [he, ENNReal.mul_iInf (fun h => (ENNReal.coe_ne_top h).elim)]
        exact le_iInf fun y => (infEDist_le_edist_of_mem (mem_image_of_mem T y.property)).trans (hT x y)
      exact hi.trans (mul_le_mul_right (infEDist_le_hausdorffEDist_of_mem hx) _)
    · intro x hx
      rw [infEDist_zero_of_mem (subset_closure (subset_convexHull ℝ _ hx))]
      exact bot_le
  · let u (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
    let X (n : ℕ) : Set ℝ := closure (u '' Ici n)
    have hd : StrictAnti u := by
      intro i j hij
      apply one_div_lt_one_div_of_lt (by positivity)
      exact add_lt_add_left (Nat.cast_lt.mpr hij) _
    have mem (n k : ℕ) (hk : n ≤ k) : u k ∈ X n :=
      subset_closure ⟨k,hk,rfl⟩
    have bounds (n : ℕ) : X n ⊆ Icc 0 (u n) := by
      apply closure_minimal _ isClosed_Icc
      rintro _ ⟨k,hk,rfl⟩
      exact ⟨by dsimp [u]; positivity, hd.antitone hk⟩
    refine ⟨univ, id, X, fun _ _ => trivial,
      (fun _ _ h => closure_mono (image_mono (Ici_subset_Ici.mpr h))), ?_, ?_⟩
    · intro n
      refine ⟨subset_univ _, isClosed_closure, ?_, fun _ h => h⟩
      intro hc
      have hg : X n ⊆ Iic (u (n+1)) ∪ {u n} := by
        apply closure_minimal _ (isClosed_Iic.union isClosed_singleton)
        rintro _ ⟨k,hk,rfl⟩
        rcases Nat.eq_or_lt_of_le hk with e | e
        · subst k; exact Or.inr rfl
        · exact Or.inl (hd.antitone e)
      let m := (u n + u (n+1))/2
      have hgap := hd (Nat.lt_succ_self n)
      have hm : m ∈ Icc (u (n+1)) (u n) := by dsimp [m]; constructor <;> linarith
      have hmid := hg (hc.ordConnected.out (mem n (n+1) (Nat.le_succ n)) (mem n n le_rfl) hm)
      rcases hmid with h | h
      · change m ≤ u (n+1) at h; dsimp [m] at h; linarith
      · change m = u n at h; dsimp [m] at h; linarith
    · have upper (n : ℕ) : nonconvexity (X n) ≤ ENNReal.ofReal (u n) := by
        have inc : closure (convexHull ℝ (X n)) ⊆ Icc 0 (u n) :=
          closure_minimal (convexHull_min (bounds n) (convex_Icc ..)) isClosed_Icc
        have hn : (X n).Nonempty := ⟨_, mem n n le_rfl⟩
        have hc : (closure (convexHull ℝ (X n))).Nonempty :=
          hn.mono ((subset_convexHull ℝ _).trans subset_closure)
        exact (hausdorffEDist_le_ediam hc hn).trans <| (ediam_mono (union_subset inc (bounds n))).trans_eq
          (by rw [Real.ediam_Icc, sub_zero])
      have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ => bot_le) upper
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hu
