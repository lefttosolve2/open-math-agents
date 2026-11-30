import OMAStatements.S_mo_303109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_303109.main := by
  classical
  have sum_sq_pos : ∀ {n : ℕ} (v : Fin n → ℝ), v ≠ 0 →
      0 < ∑ i : Fin n, v i * v i := by
    intro n v hv
    have hnonneg : 0 ≤ ∑ i : Fin n, v i * v i :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    have hne : (∑ i : Fin n, v i * v i) ≠ 0 := by
      intro hsum
      apply hv
      funext i
      have hz : v i * v i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (s := Finset.univ) (fun j _ => mul_self_nonneg (v j))).mp hsum i
          (Finset.mem_univ i)
      simpa using mul_self_eq_zero.mp hz
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hforward :
      (∀ (n : ℕ) (U : Set (Fin n → ℝ))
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
    intro n U A _hU hA hpos K hKU hK
    let nsq : (Fin n → ℝ) → ℝ := fun v => ∑ i, v i * v i
    let q : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x v =>
      ∑ i, v i * ((A x).mulVec v) i
    rcases isEmpty_or_nonempty (Fin n) with hempty | hnonempty
    · letI : IsEmpty (Fin n) := hempty
      refine ⟨1, 1, zero_lt_one, le_rfl, ?_⟩
      intro _x _hx v
      have hv : v = 0 := Subsingleton.elim _ _
      subst v
      simp
    · rcases K.eq_empty_or_nonempty with rfl | hKne
      · refine ⟨1, 1, zero_lt_one, le_rfl, ?_⟩
        simp
      · let S : Set (Fin n → ℝ) := {v | nsq v = 1}
        let T : Set ((Fin n → ℝ) × (Fin n → ℝ)) := K ×ˢ S
        have hnsq_cont : Continuous nsq := by
          dsimp [nsq]
          fun_prop
        have hSclosed : IsClosed S := isClosed_eq hnsq_cont continuous_const
        have hSsub : S ⊆ Set.pi Set.univ
            (fun _ : Fin n => Set.Icc (-1 : ℝ) 1) := by
          intro v hv i _hi
          have hv1 : nsq v = 1 := hv
          have hi : v i * v i ≤ 1 := by
            calc
              v i * v i ≤ ∑ j, v j * v j := by
                exact Finset.single_le_sum
                  (f := fun j : Fin n => v j * v j) (s := Finset.univ)
                  (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
              _ = 1 := hv1
          constructor <;> nlinarith
        have hScube : IsCompact (Set.pi Set.univ
            (fun _ : Fin n => Set.Icc (-1 : ℝ) 1)) :=
          isCompact_univ_pi fun _ => isCompact_Icc
        have hScomp : IsCompact S :=
          hScube.of_isClosed_subset hSclosed hSsub
        have hTcomp : IsCompact T := hK.prod hScomp
        let i0 : Fin n := Classical.choice hnonempty
        let v0 : Fin n → ℝ := Pi.single i0 1
        have hv0 : nsq v0 = 1 := by
          simp [nsq, v0, Pi.single_apply]
        have hv0S : v0 ∈ S := hv0
        obtain ⟨x0, hx0⟩ := hKne
        have hTne : T.Nonempty := ⟨(x0, v0), hx0, hv0S⟩
        have hAT : ContinuousOn
            (fun p : (Fin n → ℝ) × (Fin n → ℝ) => A p.1) T :=
          hA.comp continuousOn_fst (fun p hp => hKU hp.1)
        have hqT : ContinuousOn
            (fun p : (Fin n → ℝ) × (Fin n → ℝ) => q p.1 p.2) T := by
          have hAentry : ∀ i j : Fin n, ContinuousOn
              (fun p : (Fin n → ℝ) × (Fin n → ℝ) => A p.1 i j) T := by
            intro i j
            have hrow : ContinuousOn
                (fun p : (Fin n → ℝ) × (Fin n → ℝ) => A p.1 i) T :=
              (continuous_apply i).comp_continuousOn hAT
            exact (continuous_apply j).comp_continuousOn hrow
          have hvcoord : ∀ i : Fin n, ContinuousOn
              (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.2 i) T := by
            intro i
            exact ((continuous_apply i).comp continuous_snd).continuousOn
          have hmul : ∀ i : Fin n, ContinuousOn
              (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
                ((A p.1).mulVec p.2) i) T := by
            intro i
            change ContinuousOn
              (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
                ∑ j, A p.1 i j * p.2 j) T
            apply continuousOn_finset_sum
            intro j _hj
            exact (hAentry i j).mul (hvcoord j)
          change ContinuousOn
            (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
              ∑ i, p.2 i * ((A p.1).mulVec p.2) i) T
          apply continuousOn_finset_sum
          intro i _hi
          exact (hvcoord i).mul (hmul i)
        obtain ⟨p, hpT, hpmin⟩ := hTcomp.exists_isMinOn hTne hqT
        obtain ⟨r, hrT, hrmax⟩ := hTcomp.exists_isMaxOn hTne hqT
        refine ⟨q p.1 p.2, q r.1 r.2, ?_, hpmin hrT, ?_⟩
        · apply hpos p.1 (hKU hpT.1) p.2
          intro hpv
          have hp1 : nsq p.2 = 1 := hpT.2
          have hzero : (0 : ℝ) = 1 := by
            calc
              0 = nsq p.2 := by simp [hpv, nsq]
              _ = 1 := hp1
          norm_num at hzero
        · intro x hx v
          change q p.1 p.2 * nsq v ≤ q x v ∧
            q x v ≤ q r.1 r.2 * nsq v
          by_cases hv : v = 0
          · subst v
            simp [q, nsq]
          have hs : 0 < nsq v := sum_sq_pos v hv
          have hs0 : 0 ≤ nsq v := le_of_lt hs
          have nsq_smul : ∀ (a : ℝ) (z : Fin n → ℝ),
              nsq (a • z) = a ^ 2 * nsq z := by
            intro a z
            simp only [nsq, Pi.smul_apply, smul_eq_mul]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _hi
            ring
          have q_smul : ∀ (a : ℝ) (z : Fin n → ℝ),
              q x (a • z) = a ^ 2 * q x z := by
            intro a z
            simp only [q, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _hi
            ring
          let a : ℝ := Real.sqrt (nsq v)
          let w : Fin n → ℝ := a⁻¹ • v
          have ha : 0 < a := Real.sqrt_pos.2 hs
          have hvw : v = a • w := by
            simp [w, smul_smul, ha.ne']
          have hwS : w ∈ S := by
            change nsq w = 1
            change nsq (a⁻¹ • v) = 1
            rw [nsq_smul, inv_pow, Real.sq_sqrt hs0,
              inv_mul_cancel₀ (ne_of_gt hs)]
          have hqv : q x v = nsq v * q x w := by
            calc
              q x v = q x (a • w) := congrArg (q x) hvw
              _ = a ^ 2 * q x w := q_smul a w
              _ = nsq v * q x w := by rw [Real.sq_sqrt hs0]
          have hxw : (x, w) ∈ T := ⟨hx, hwS⟩
          have hl := hpmin hxw
          have hu := hrmax hxw
          constructor
          · calc
              q p.1 p.2 * nsq v = nsq v * q p.1 p.2 := mul_comm _ _
              _ ≤ nsq v * q x w := mul_le_mul_of_nonneg_left hl hs0
              _ = q x v := hqv.symm
          · calc
              q x v = nsq v * q x w := hqv
              _ ≤ nsq v * q r.1 r.2 := mul_le_mul_of_nonneg_left hu hs0
              _ = q r.1 r.2 * nsq v := mul_comm _ _
  refine ⟨hforward, ?_, ?_, ?_⟩
  · intro n U A _hU _hA hbound x hx v hv
    obtain ⟨c, C, hc, _hcC, h⟩ :=
      hbound {x} (Set.singleton_subset_iff.mpr hx) isCompact_singleton
    have hnsq : 0 < ∑ i : Fin n, v i * v i := sum_sq_pos v hv
    exact lt_of_lt_of_le (mul_pos hc hnsq) (h x (Set.mem_singleton x) v).1
  · intro n U A lam hU hA _hlam hlampos hlam K hKU hK
    apply hforward n U A hU hA ?_ K hKU hK
    intro x hx v hv
    have hs : 0 < ∑ i : Fin n, v i * v i := sum_sq_pos v hv
    exact lt_of_lt_of_le (mul_pos (hlampos x hx) hs) (hlam x hx v)
  · have hdiag (x : ℝ) (v : Fin 1 → ℝ) :
        (∑ i : Fin 1, v i *
          ((Matrix.diagonal (fun _ : Fin 1 => x)).mulVec v) i) =
          x * (v 0 * v 0) := by
      simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
      ring
    refine ⟨?_, ?_, ?_⟩
    · have hcont : Continuous
          (fun x : ℝ => Matrix.diagonal (fun _ : Fin 1 => x)) := by
        apply continuous_pi
        intro i
        apply continuous_pi
        intro j
        by_cases hij : i = j
        · subst j
          simp only [Matrix.diagonal_apply, if_pos rfl]
          exact continuous_id
        · simp only [Matrix.diagonal_apply, if_neg hij]
          exact continuous_const
      exact hcont.continuousOn
    · intro x hx v hv
      have hv0 : v 0 ≠ 0 := by
        intro hv0
        apply hv
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        simpa using hv0
      have hp : 0 < x * (v 0 * v 0) :=
        mul_pos hx.1 (mul_self_pos.mpr hv0)
      rw [hdiag]
      exact hp
    · rintro ⟨c, hc, hbound⟩
      let x : ℝ := min (c / 2) (1 / 2)
      have hxpos : 0 < x := by
        dsimp [x]
        exact lt_min (by linarith) (by norm_num)
      have hxlt : x < 1 := by
        calc
          x ≤ 1 / 2 := min_le_right _ _
          _ < 1 := by norm_num
      have hxc : x < c := by
        calc
          x ≤ c / 2 := min_le_left _ _
          _ < c := by linarith
      have hb := hbound x ⟨hxpos, hxlt⟩ (fun _ : Fin 1 => 1)
      rw [hdiag] at hb
      have hbc : c ≤ x := by
        simpa using hb
      linarith
