import OMAStatements.S_mo_248668

open Matrix Finset

private noncomputable def qform {V : Type} [Fintype V] (X : Matrix V V ℝ)
    (u v : V → ℝ) : ℝ :=
  u ⬝ᵥ (X *ᵥ v)

private lemma qform_symm {V : Type} [Fintype V] {X : Matrix V V ℝ}
    (hX : X.PosSemidef) (u v : V → ℝ) :
    qform X u v = qform X v u := by
  have hT : Xᵀ = X := by simpa using hX.isHermitian.eq
  change u ⬝ᵥ (X *ᵥ v) = v ⬝ᵥ (X *ᵥ u)
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]

private lemma qform_nonneg {V : Type} [Fintype V] {X : Matrix V V ℝ}
    (hX : X.PosSemidef) (v : V → ℝ) :
    0 ≤ qform X v v := by
  simpa [qform] using hX.dotProduct_mulVec_nonneg v

private lemma qform_sub_left {V : Type} [Fintype V] (X : Matrix V V ℝ)
    (u₁ u₂ v : V → ℝ) :
    qform X (u₁ - u₂) v = qform X u₁ v - qform X u₂ v := by
  simp [qform, sub_dotProduct]

private lemma qform_sub_right {V : Type} [Fintype V] (X : Matrix V V ℝ)
    (u v₁ v₂ : V → ℝ) :
    qform X u (v₁ - v₂) = qform X u v₁ - qform X u v₂ := by
  simp [qform, mulVec_sub, dotProduct_sub]

private lemma qform_smul_left {V : Type} [Fintype V] (X : Matrix V V ℝ)
    (c : ℝ) (u v : V → ℝ) :
    qform X (c • u) v = c * qform X u v := by
  simp [qform, smul_dotProduct, smul_eq_mul]

private lemma qform_smul_right {V : Type} [Fintype V] (X : Matrix V V ℝ)
    (u v : V → ℝ) (c : ℝ) :
    qform X u (c • v) = c * qform X u v := by
  simp [qform, mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma qform_single {V : Type} [Fintype V] [DecidableEq V]
    (X : Matrix V V ℝ) (i j : V) :
    qform X (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) = X i j := by
  simp [qform, dotProduct, mulVec, Pi.single_apply]

private lemma qform_ones_single {V : Type} [Fintype V] [DecidableEq V]
    (X : Matrix V V ℝ) (i : V) :
    qform X (fun _ => (1 : ℝ)) (Pi.single i (1 : ℝ)) = ∑ k : V, X k i := by
  simp [qform, dotProduct, mulVec, Pi.single_apply]

private lemma qform_ones_ones {V : Type} [Fintype V] (X : Matrix V V ℝ) :
    qform X (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) = ∑ i : V, ∑ j : V, X i j := by
  simp [qform, dotProduct, mulVec]

private lemma sdp_diag_zero_col_sum_zero {V : Type} [Fintype V] [DecidableEq V]
    {X : Matrix V V ℝ} (hX : X.PosSemidef) (Z : ℝ)
    (hZ_eq : qform X (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) = Z)
    (hZ_pos : 0 < Z) (i : V) (hii : X i i = 0) :
    qform X (fun _ => (1 : ℝ)) (Pi.single i (1 : ℝ)) = 0 := by
  set s : V → ℝ := fun _ => 1
  set e : V → ℝ := Pi.single i (1 : ℝ)
  set bi := qform X s e
  have hnn := qform_nonneg hX (bi • s - Z • e)
  have he : qform X e e = 0 := by simpa [e, qform_single] using hii
  have hse : qform X e s = bi := qform_symm hX e s
  have hbi : qform X s e = bi := rfl
  have hexp : qform X (bi • s - Z • e) (bi • s - Z • e) = -Z * bi ^ 2 := by
    simp only [qform_sub_left, qform_sub_right, qform_smul_left, qform_smul_right,
      hZ_eq, he, hse, hbi]
    ring
  rw [hexp] at hnn
  have hsq : bi ^ 2 ≤ 0 := by nlinarith
  exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg bi))

private lemma sdp_exists_lp_feasible {V : Type} [Fintype V] (G : SimpleGraph V)
    {X : Matrix V V ℝ} (hF : OMA.S_mo_248668.SDPFeasible G X) :
    ∃ x : V → ℝ, OMA.S_mo_248668.LPFeasible G x ∧
      ∑ i : V, ∑ j : V, X i j ≤ ∑ i : V, x i := by
  classical
  rcases hF with ⟨htrace, hadj, hX⟩
  set s : V → ℝ := fun _ => 1
  set Z : ℝ := ∑ i : V, ∑ j : V, X i j
  have hZ_eq : qform X s s = Z := qform_ones_ones X
  have hZ_nonneg : 0 ≤ Z := hZ_eq ▸ qform_nonneg hX s
  rcases eq_or_lt_of_le hZ_nonneg with hZ0 | hZpos
  · refine ⟨0, ⟨fun i => ⟨le_rfl, zero_le_one⟩, fun i j _ => by norm_num⟩, ?_⟩
    simp [Z, ← hZ0]
  · set b : V → ℝ := fun i => qform X s (Pi.single i (1 : ℝ))
    set x : V → ℝ := fun i => if X i i = 0 then 0 else (b i) ^ 2 / (Z * X i i)
    have hdiag_nn : ∀ i : V, 0 ≤ X i i := fun i => hX.diag_nonneg
    have hx_bounds : ∀ i : V, 0 ≤ x i ∧ x i ≤ 1 := by
      intro i
      by_cases hii : X i i = 0
      · simp [x, hii]
      · have hii_pos : 0 < X i i := lt_of_le_of_ne (hdiag_nn i) (Ne.symm hii)
        have hden_pos : 0 < Z * X i i := mul_pos hZpos hii_pos
        refine ⟨by simp [x, hii]; positivity, ?_⟩
        simp only [x, hii, ↓reduceIte]
        rw [div_le_one hden_pos]
        set e : V → ℝ := Pi.single i (1 : ℝ)
        have hnn := qform_nonneg hX (X i i • s - b i • e)
        have hee : qform X e e = X i i := qform_single X i i
        have hes : qform X e s = b i := qform_symm hX e s
        have hse : qform X s e = b i := rfl
        have hexp :
            qform X (X i i • s - b i • e) (X i i • s - b i • e) =
              X i i * (Z * X i i - (b i) ^ 2) := by
          simp only [qform_sub_left, qform_sub_right, qform_smul_left,
            qform_smul_right, hZ_eq, hee, hes, hse]
          ring
        rw [hexp] at hnn
        have hsub : 0 ≤ Z * X i i - (b i) ^ 2 :=
          (mul_nonneg_iff_of_pos_left hii_pos).mp hnn
        linarith
    have hx_adj : ∀ i j : V, G.Adj i j → x i + x j ≤ 1 := by
      intro i j hij
      by_cases hii : X i i = 0
      · rw [show x i = 0 by simp [x, hii], zero_add]
        exact (hx_bounds j).2
      · by_cases hjj : X j j = 0
        · rw [show x j = 0 by simp [x, hjj], add_zero]
          exact (hx_bounds i).2
        · have hii_pos : 0 < X i i := lt_of_le_of_ne (hdiag_nn i) (Ne.symm hii)
          have hjj_pos : 0 < X j j := lt_of_le_of_ne (hdiag_nn j) (Ne.symm hjj)
          set ei : V → ℝ := Pi.single i (1 : ℝ)
          set ej : V → ℝ := Pi.single j (1 : ℝ)
          set α : ℝ := b i / X i i
          set β : ℝ := b j / X j j
          have hnn := qform_nonneg hX (s - α • ei - β • ej)
          have heii : qform X ei ei = X i i := qform_single X i i
          have hejj : qform X ej ej = X j j := qform_single X j j
          have heij : qform X ei ej = 0 := by
            rw [qform_single]
            exact hadj i j hij
          have heji : qform X ej ei = 0 := (qform_symm hX ej ei).trans heij
          have heis : qform X ei s = b i := qform_symm hX ei s
          have hejs : qform X ej s = b j := qform_symm hX ej s
          have hsi : qform X s ei = b i := rfl
          have hsj : qform X s ej = b j := rfl
          have hexp :
              qform X (s - α • ei - β • ej) (s - α • ei - β • ej) =
                Z - (b i) ^ 2 / X i i - (b j) ^ 2 / X j j := by
            simp only [qform_sub_left, qform_sub_right, qform_smul_left,
              qform_smul_right, hZ_eq, hsi, hsj, heii, hejj, heij, heji, heis, hejs]
            dsimp only [α, β]
            field_simp
            ring
          rw [hexp] at hnn
          have hx_rewrite :
              x i + x j = ((b i) ^ 2 / X i i + (b j) ^ 2 / X j j) / Z := by
            simp only [x, hii, hjj, ↓reduceIte]
            field_simp
          rw [hx_rewrite, div_le_one hZpos]
          linarith
    refine ⟨x, ⟨hx_bounds, hx_adj⟩, ?_⟩
    set u : V → ℝ := fun i => if X i i = 0 then 0 else b i / Real.sqrt (X i i)
    set w : V → ℝ := fun i => Real.sqrt (X i i)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) u w
    have huw : ∀ i : V, u i * w i = b i := by
      intro i
      by_cases hii : X i i = 0
      · have hbi0 : b i = 0 := by
          dsimp only [b, s]
          exact sdp_diag_zero_col_sum_zero hX Z hZ_eq hZpos i hii
        simp [u, hii, hbi0]
      · have hii_pos : 0 < X i i := lt_of_le_of_ne (hdiag_nn i) (Ne.symm hii)
        have hsq_ne : Real.sqrt (X i i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hii_pos)
        simp [u, w, hii, div_mul_cancel₀ _ hsq_ne]
    have hsum_b : ∑ i : V, b i = Z := by
      dsimp only [b, s]
      simp_rw [qform_ones_single]
      simpa [Z] using Finset.sum_comm
    have hu2 : ∀ i : V, (u i) ^ 2 = Z * x i := by
      intro i
      by_cases hii : X i i = 0
      · simp [u, x, hii]
      · simp only [u, x, hii, ↓reduceIte, div_pow, Real.sq_sqrt (hdiag_nn i)]
        field_simp
    have hw2 : ∑ i : V, (w i) ^ 2 = 1 := by
      have : ∀ i : V, (w i) ^ 2 = X i i := fun i => Real.sq_sqrt (hdiag_nn i)
      simp_rw [this]
      simpa [Matrix.trace] using htrace
    rw [Finset.sum_congr rfl (fun i _ => huw i), hsum_b,
      Finset.sum_congr rfl (fun i _ => hu2 i), ← Finset.mul_sum, hw2, mul_one] at hcs
    exact le_of_mul_le_mul_left (by simpa [sq] using hcs) hZpos

private lemma indep_sdp_feasible {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ X : Matrix V V ℝ, OMA.S_mo_248668.SDPFeasible G X ∧
      (G.indepNum : ℝ) = ∑ i : V, ∑ j : V, X i j := by
  classical
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have hv : ∃ v : V, True := ⟨Classical.arbitrary V, trivial⟩
  obtain ⟨v₀, _⟩ := hv
  have hsing : G.IsIndepSet (({v₀} : Finset V) : Set V) := by
    intro a ha b hb hab
    simp_all
  have h1le : 1 ≤ G.indepNum := by
    simpa using hsing.card_le_indepNum
  have hS_pos : 0 < (S.card : ℝ) := by
    have : 0 < S.card := hS.card_eq ▸ h1le
    exact_mod_cast this
  set c : ℝ := 1 / (S.card : ℝ)
  set X : Matrix V V ℝ := fun i j => if i ∈ S ∧ j ∈ S then c else 0
  refine ⟨X, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Matrix.trace, Matrix.diag, X, and_self]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    simp [c, mul_inv_cancel₀ (ne_of_gt hS_pos)]
  · intro i j hij
    by_cases hmem : i ∈ S ∧ j ∈ S
    · exfalso
      have hne : i ≠ j := hij.ne
      exact hS.isIndepSet hmem.1 hmem.2 hne hij
    · simp [X, hmem]
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · refine Matrix.ext fun i j => ?_
      rw [Matrix.conjTranspose_apply]
      simp [X, and_comm]
    · have hexp : star v ⬝ᵥ (X *ᵥ v) = c * (∑ i ∈ S, v i) ^ 2 := by
        simp only [star_trivial, dotProduct, mulVec, X]
        calc
          ∑ i : V, v i * ∑ j : V, (if i ∈ S ∧ j ∈ S then c else 0) * v j
              = ∑ i : V, if i ∈ S then v i * (c * ∑ j ∈ S, v j) else 0 := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  by_cases hi : i ∈ S
                  · simp [hi, Finset.mul_sum]
                  · simp [hi]
          _ = ∑ i ∈ S, v i * (c * ∑ j ∈ S, v j) := by simp
          _ = c * (∑ i ∈ S, v i) ^ 2 := by
                  rw [← Finset.sum_mul, sq]
                  ring
      rw [hexp]
      have hc0 : 0 ≤ c := by positivity
      exact mul_nonneg hc0 (sq_nonneg _)
  · calc
      (G.indepNum : ℝ) = (S.card : ℝ) := by rw [hS.card_eq]
      _ = (S.card : ℝ) * ((S.card : ℝ) * c) := by
          simp [c, mul_inv_cancel₀ (ne_of_gt hS_pos)]
      _ = ∑ i : V, ∑ j : V, X i j := by
          simp only [X]
          symm
          calc
            ∑ i : V, ∑ j : V, (if i ∈ S ∧ j ∈ S then c else 0)
                = ∑ i : V, if i ∈ S then ∑ j ∈ S, c else 0 := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    by_cases hi : i ∈ S <;> simp [hi]
            _ = ∑ i ∈ S, ∑ j ∈ S, c := by simp
            _ = (S.card : ℝ) * ((S.card : ℝ) * c) := by simp [nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_248668.main := by
  intro V _ _ G
  classical
  have hLP_bdd : BddAbove {z : ℝ | ∃ x : V → ℝ, OMA.S_mo_248668.LPFeasible G x ∧
      z = ∑ i : V, x i} := by
    refine ⟨(Fintype.card V : ℝ), ?_⟩
    rintro z ⟨x, hx, rfl⟩
    calc
      ∑ i : V, x i ≤ ∑ _i : V, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hx.1 i).2
      _ = (Fintype.card V : ℝ) := by simp
  have hSDP_bdd : BddAbove {z : ℝ | ∃ X : Matrix V V ℝ, OMA.S_mo_248668.SDPFeasible G X ∧
      z = ∑ i : V, ∑ j : V, X i j} := by
    refine ⟨(Fintype.card V : ℝ), ?_⟩
    rintro z ⟨X, hX, rfl⟩
    obtain ⟨x, hx, hzx⟩ := sdp_exists_lp_feasible G hX
    have hx_le : ∑ i : V, x i ≤ (Fintype.card V : ℝ) :=
      le_trans (Finset.sum_le_sum fun i _ => (hx.1 i).2) (by simp)
    exact hzx.trans hx_le
  obtain ⟨X₀, hX₀, hX₀_val⟩ := indep_sdp_feasible G
  constructor
  · rw [hX₀_val]
    exact le_csSup hSDP_bdd ⟨X₀, hX₀, rfl⟩
  · refine csSup_le ⟨∑ i : V, ∑ j : V, X₀ i j, X₀, hX₀, rfl⟩ ?_
    rintro z ⟨X, hX, rfl⟩
    obtain ⟨x, hx, hzx⟩ := sdp_exists_lp_feasible G hX
    exact hzx.trans (le_csSup hLP_bdd ⟨x, hx, rfl⟩)
