import OMAStatements.S_mo_303109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_303109.main := by
  classical
  have sum_sq_pos : ∀ {n : ℕ} {v : Fin n → ℝ}, v ≠ 0 →
      0 < ∑ i : Fin n, v i * v i := by
    intro n v hv
    have hex : ∃ i, v i ≠ 0 := by
      by_contra! h
      apply hv
      funext i
      exact h i
    obtain ⟨i, hi⟩ := hex
    have hle : v i * v i ≤ ∑ j : Fin n, v j * v j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
    exact lt_of_lt_of_le (mul_self_pos.mpr hi) hle
  have key : (∀ (n : ℕ) (U : Set (Fin n → ℝ))
      (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      IsOpen U →
      ContinuousOn A U →
      (∀ x ∈ U, ∀ v : Fin n → ℝ, v ≠ 0 →
        0 < ∑ i : Fin n, v i * ((A x).mulVec v) i) →
      ∀ K : Set (Fin n → ℝ), K ⊆ U → IsCompact K →
        ∃ c C : ℝ,
          0 < c ∧ c ≤ C ∧
            ∀ x ∈ K, ∀ v : Fin n → ℝ,
              c * (∑ i : Fin n, v i * v i) ≤
                ∑ i : Fin n, v i * ((A x).mulVec v) i ∧
              (∑ i : Fin n, v i * ((A x).mulVec v) i) ≤
                C * (∑ i : Fin n, v i * v i)) := by
    intro n U A _hU hA hPD K hKU hK
    by_cases hn : n = 0
    · subst n
      refine ⟨1, 1, by norm_num, le_rfl, ?_⟩
      intro _ _ _
      simp
    by_cases hKne : K.Nonempty
    · let S : Set (Fin n → ℝ) := {v | ∑ i, v i * v i = 1}
      let T : Set ((Fin n → ℝ) × (Fin n → ℝ)) := K ×ˢ S
      let Q : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
        fun p => ∑ i, p.2 i * ((A p.1).mulVec p.2) i
      have hSclosed : IsClosed S := by
        have hf : Continuous (fun v : Fin n → ℝ => ∑ i, v i * v i) := by
          fun_prop
        exact isClosed_eq hf continuous_const
      have hSsubset : S ⊆ Metric.closedBall (0 : Fin n → ℝ) 1 := by
        intro v hv
        have hv1 : ∑ i, v i * v i = 1 := hv
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have hi : v i * v i ≤ 1 := by
          calc
            v i * v i ≤ ∑ j : Fin n, v j * v j :=
              Finset.single_le_sum (fun j _ => mul_self_nonneg (v j))
                (Finset.mem_univ i)
            _ = 1 := hv1
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · nlinarith [sq_nonneg (v i + 1)]
        · nlinarith [sq_nonneg (v i - 1)]
      have hScompact : IsCompact S :=
        (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset
          hSclosed hSsubset
      have hSne : S.Nonempty := by
        let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        refine ⟨Pi.single i0 1, ?_⟩
        simp [S, Pi.single_apply]
      have hTcompact : IsCompact T := by
        simpa [T] using hK.prod hScompact
      have hTne : T.Nonempty := by
        obtain ⟨x, hx⟩ := hKne
        obtain ⟨v, hv⟩ := hSne
        exact ⟨(x, v), hx, hv⟩
      have ne_of_mem_S : ∀ {v : Fin n → ℝ}, v ∈ S → v ≠ 0 := by
        intro v hv hzero
        subst v
        norm_num [S] at hv
      have hAK : ContinuousOn A K := hA.mono hKU
      have hQ : ContinuousOn Q T := by
        have hfst : ContinuousOn
            (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1) T := continuousOn_fst
        have hAT : ContinuousOn
            (fun p : (Fin n → ℝ) × (Fin n → ℝ) => A p.1) T := by
          simpa only [Function.comp_def] using
            hAK.comp hfst (fun p hp => hp.1)
        have hentry (i j : Fin n) : ContinuousOn
            (fun p : (Fin n → ℝ) × (Fin n → ℝ) => A p.1 i j) T := by
          have hi : ContinuousOn
              (fun p : (Fin n → ℝ) × (Fin n → ℝ) => A p.1 i) T := by
            change ContinuousOn
              ((fun f : Fin n → Fin n → ℝ => f i) ∘
                (fun p : (Fin n → ℝ) × (Fin n → ℝ) => A p.1)) T
            exact (continuous_apply i).comp_continuousOn hAT
          change ContinuousOn
            ((fun f : Fin n → ℝ => f j) ∘
              (fun p : (Fin n → ℝ) × (Fin n → ℝ) => A p.1 i)) T
          exact (continuous_apply j).comp_continuousOn hi
        have hcoord (i : Fin n) : ContinuousOn
            (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.2 i) T := by
          simpa only [Function.comp_def] using
            (continuous_apply i).comp_continuousOn continuousOn_snd
        simp only [Q, Matrix.mulVec, dotProduct]
        apply continuousOn_finset_sum
        intro i _
        apply ContinuousOn.mul
        · exact hcoord i
        · apply continuousOn_finset_sum
          intro j _
          exact (hentry i j).mul (hcoord j)
      have hQpos : ∀ p ∈ T, 0 < Q p := by
        intro p hp
        exact hPD p.1 (hKU hp.1) p.2 (ne_of_mem_S hp.2)
      have hscale (x : Fin n → ℝ) (r : ℝ) (v : Fin n → ℝ) :
          Q (x, r • v) = (r * r) * Q (x, v) := by
        simp only [Q, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      obtain ⟨p, hpT, hpmin⟩ := hTcompact.exists_isMinOn hTne hQ
      obtain ⟨p', _, hpmax⟩ := hTcompact.exists_isMaxOn hTne hQ
      let c : ℝ := Q p
      let C : ℝ := max (Q p') c
      have hc : 0 < c := hQpos p hpT
      refine ⟨c, C, hc, le_max_right _ _, ?_⟩
      intro x hx v
      by_cases hv : v = 0
      · subst v
        simp [Q]
      · have hs : 0 < ∑ i, v i * v i := sum_sq_pos hv
        let t : ℝ := Real.sqrt (∑ i, v i * v i)
        have ht : 0 < t := Real.sqrt_pos.mpr hs
        have ht0 : t ≠ 0 := ne_of_gt ht
        have htsq : t * t = ∑ i, v i * v i := by
          simpa [t] using Real.mul_self_sqrt hs.le
        let w : Fin n → ℝ := t⁻¹ • v
        have htw : t • w = v := by
          simp [w, smul_smul, ht0]
        have hwS : w ∈ S := by
          change (∑ i, w i * w i) = 1
          calc
            (∑ i, w i * w i) = (t⁻¹ * t⁻¹) * (∑ i, v i * v i) := by
              simp only [w, Pi.smul_apply, smul_eq_mul]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              ring
            _ = 1 := by
              rw [← htsq]
              field_simp [ht0]
        have hmem : (x, w) ∈ T := ⟨hx, hwS⟩
        have hlo : c ≤ Q (x, w) := hpmin hmem
        have hhi : Q (x, w) ≤ C :=
          (hpmax hmem).trans (le_max_left _ _)
        have hQv : Q (x, v) = (∑ i, v i * v i) * Q (x, w) := by
          calc
            Q (x, v) = Q (x, t • w) := by rw [htw]
            _ = (t * t) * Q (x, w) := hscale x t w
            _ = (∑ i, v i * v i) * Q (x, w) := by rw [htsq]
        constructor
        · calc
            c * (∑ i, v i * v i) = (∑ i, v i * v i) * c := mul_comm _ _
            _ ≤ (∑ i, v i * v i) * Q (x, w) :=
              mul_le_mul_of_nonneg_left hlo hs.le
            _ = Q (x, v) := hQv.symm
        · calc
            Q (x, v) = (∑ i, v i * v i) * Q (x, w) := hQv
            _ ≤ (∑ i, v i * v i) * C :=
              mul_le_mul_of_nonneg_left hhi hs.le
            _ = C * (∑ i, v i * v i) := mul_comm _ _
    · refine ⟨1, 1, by norm_num, le_rfl, ?_⟩
      intro x hx
      exact (hKne ⟨x, hx⟩).elim
  refine ⟨key, ?_, ?_, ?_⟩
  · intro n U A _hU _hA hloc x hx v hv
    obtain ⟨c, C, hc, hcC, hbound⟩ :=
      hloc {x} (Set.singleton_subset_iff.mpr hx) isCompact_singleton
    have hb := (hbound x (Set.mem_singleton x) v).1
    exact lt_of_lt_of_le (mul_pos hc (sum_sq_pos hv)) hb
  · intro n U A lam _hU hA _hlam hlampos hbound K hKU hK
    refine key n U A _hU hA ?_ K hKU hK
    intro x hx v hv
    exact lt_of_lt_of_le (mul_pos (hlampos x hx) (sum_sq_pos hv))
      (hbound x hx v)
  · constructor
    · refine continuousOn_pi.mpr ?_
      intro i
      refine continuousOn_pi.mpr ?_
      intro j
      have hij : i = j := Subsingleton.elim _ _
      subst j
      have hid : ContinuousOn (fun y : ℝ => y) (Set.Ioo (0 : ℝ) 1) :=
        continuousOn_id
      simpa [Matrix.diagonal] using hid
    constructor
    · intro x hx v hv
      have hv0 : v 0 ≠ 0 := by
        intro h
        apply hv
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact h
      have heval :
          (∑ i : Fin 1, v i *
            ((Matrix.diagonal (fun _ : Fin 1 => x)).mulVec v) i) =
            x * (v 0 * v 0) := by
        calc
          (∑ i : Fin 1, v i *
            ((Matrix.diagonal (fun _ : Fin 1 => x)).mulVec v) i) =
              v 0 * (x * v 0) := by
            simp [Matrix.mulVec, dotProduct, Matrix.diagonal]
          _ = x * (v 0 * v 0) := by ring
      rw [heval]
      exact mul_pos hx.1 (mul_self_pos.mpr hv0)
    · rintro ⟨c, hc, hbound⟩
      let x : ℝ := min (c / 2) (1 / 2)
      have hx : x ∈ Set.Ioo (0 : ℝ) 1 := by
        constructor
        · exact lt_min (by linarith) (by norm_num)
        · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hb := hbound x hx (fun _ : Fin 1 => (1 : ℝ))
      have hcx : c ≤ x := by
        simpa [Matrix.mulVec, dotProduct, Matrix.diagonal] using hb
      have hxle : x ≤ c / 2 := min_le_left _ _
      have hhalf : c ≤ c / 2 := hcx.trans hxle
      linarith
