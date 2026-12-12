import OMAStatements.S_mo_108732
import Mathlib

/-!
Part 1: the symmetric and skew parts `2⁻¹ (a ± τ a)` give the splitting.
Part 2: `M * M = 1` since `σ` is an involution, the traces are computed from `tr M = -nFix`,
and the moved points come in pairs (strong induction removing `{a, σ a}`).
Part 3: direct matrix identities; explicit elementary matrices as witnesses.
-/

theorem OMA.solution : type_of% @OMA.S_mo_108732.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K A L _ _ _ _ _ _ τ ρ hττ hmul hρ
    have hk1 : ∀ x, x ∈ LinearMap.ker (τ - 1) ↔ τ x = x := fun x => by
      rw [LinearMap.mem_ker]
      show τ x - x = 0 ↔ τ x = x
      exact sub_eq_zero
    have hk2 : ∀ x, x ∈ LinearMap.ker (τ + 1) ↔ τ x = -x := fun x => by
      rw [LinearMap.mem_ker]
      show τ x + x = 0 ↔ τ x = -x
      exact add_eq_zero_iff_eq_neg
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · intro x a
      rw [map_sub, hmul, hmul, hρ]
      noncomm_ring
    · rw [Submodule.disjoint_def]
      intro x h1 h2
      rw [hk1] at h1
      rw [hk2] at h2
      have hx : x = -x := h1.symm.trans h2
      have h2x : (2 : K) • x = 0 := by
        rw [two_smul]
        nth_rewrite 2 [hx]
        exact add_neg_cancel x
      exact (smul_eq_zero.mp h2x).resolve_left two_ne_zero
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      rw [Submodule.mem_sup]
      refine ⟨(2 : K)⁻¹ • (x + τ x), (hk1 _).mpr ?_, (2 : K)⁻¹ • (x - τ x), (hk2 _).mpr ?_, ?_⟩
      · rw [map_smul, map_add, hττ, add_comm]
      · rw [map_smul, map_sub, hττ, ← smul_neg, neg_sub]
      · rw [← smul_add, show x + τ x + (x - τ x) = (2 : K) • x by rw [two_smul]; abel,
          smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    · intro φ
      refine ⟨((2 : K)⁻¹ • (φ + τ ∘ₗ φ), (2 : K)⁻¹ • (φ - τ ∘ₗ φ)),
        ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩, ?_⟩
      · show τ (((2 : K)⁻¹ • (φ + τ ∘ₗ φ)) x) = ((2 : K)⁻¹ • (φ + τ ∘ₗ φ)) x
        rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, map_smul, map_add,
          hττ, add_comm]
      · show τ (((2 : K)⁻¹ • (φ - τ ∘ₗ φ)) x) = -(((2 : K)⁻¹ • (φ - τ ∘ₗ φ)) x)
        rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_sub,
          hττ, ← smul_neg, neg_sub]
      · show φ x = ((2 : K)⁻¹ • (φ + τ ∘ₗ φ)) x + ((2 : K)⁻¹ • (φ - τ ∘ₗ φ)) x
        rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.comp_apply, ← smul_add,
          show φ x + τ (φ x) + (φ x - τ (φ x)) = (2 : K) • φ x by rw [two_smul]; abel,
          smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      · intro q hq
        obtain ⟨h1, h2, h3⟩ := hq
        refine Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
        · show q.1 x = ((2 : K)⁻¹ • (φ + τ ∘ₗ φ)) x
          rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, h3 x, map_add,
            h1, h2, show q.1 x + q.2 x + (q.1 x + -q.2 x) = (2 : K) • q.1 x by
              rw [two_smul]; abel,
            smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
        · show q.2 x = ((2 : K)⁻¹ • (φ - τ ∘ₗ φ)) x
          rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, h3 x, map_add,
            h1, h2, show q.1 x + q.2 x - (q.1 x + -q.2 x) = (2 : K) • q.2 x by
              rw [two_smul]; abel,
            smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · intro K S _ _ _ _ σ hσ M Palt Psym nFix nMov
    have hMe : ∀ i j, M i j = if j = σ i then -1 else 0 := fun _ _ => rfl
    have hMM : M * M = 1 := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)
        (fun k _ hk => by rw [hMe i k, if_neg hk, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), hMe i (σ i), hMe (σ i) j, if_pos rfl, hσ,
        Matrix.one_apply]
      by_cases h : i = j
      · rw [if_pos h.symm, if_pos h]
        norm_num
      · rw [if_neg (fun h' => h h'.symm), if_neg h]
        norm_num
    have h1m : (1 - M) * (1 - M) = (2 : K) • (1 - M) := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hMM, two_smul]
      abel
    have h1p : (1 + M) * (1 + M) = (2 : K) • (1 + M) := by
      rw [add_mul, one_mul, mul_add, mul_one, hMM, two_smul]
      abel
    have hmp : (1 - M) * (1 + M) = 0 := by
      rw [sub_mul, one_mul, mul_add, mul_one, hMM]
      abel
    have hpm : (1 + M) * (1 - M) = 0 := by
      rw [add_mul, one_mul, mul_sub, mul_one, hMM]
      abel
    have hcc : (2 : K)⁻¹ * (2 : K)⁻¹ * 2 = (2 : K)⁻¹ := by
      rw [mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
    have hdiag : ∀ i, M i i = -(if σ i = i then (1 : K) else 0) := by
      intro i
      rw [hMe i i]
      by_cases h : σ i = i
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (fun h' => h h'.symm), if_neg h, neg_zero]
    have htrM : M.trace = -(nFix : K) := by
      show M.trace = -(((Finset.univ.filter fun i : S => σ i = i).card : ℕ) : K)
      have hs : M.trace = ∑ i, -(if σ i = i then (1 : K) else 0) :=
        Finset.sum_congr rfl (fun i _ => hdiag i)
      rw [hs, Finset.sum_neg_distrib, Finset.sum_boole]
    have hcard : nFix + nMov = Fintype.card S :=
      (Finset.card_filter_add_card_filter_not _).trans Finset.card_univ
    have hEven : Even nMov := by
      have key : ∀ k, ∀ T : Finset S, T.card = k → (∀ i ∈ T, σ i ∈ T ∧ σ i ≠ i) → Even k := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro T hT hcl
          rcases T.eq_empty_or_nonempty with h | ⟨a, ha⟩
          · rw [← hT, h, Finset.card_empty]
            exact ⟨0, rfl⟩
          · obtain ⟨hσa, hne⟩ := hcl a ha
            have hmem : σ a ∈ T.erase a := Finset.mem_erase.mpr ⟨hne, hσa⟩
            have hc : ((T.erase a).erase (σ a)).card + 2 = k := by
              rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem ha]
              have hpos2 : 1 < T.card := by
                have := Finset.card_pos.mpr ⟨σ a, hmem⟩
                rw [Finset.card_erase_of_mem ha] at this
                omega
              omega
            have hev := ih _ (by omega) ((T.erase a).erase (σ a)) rfl (by
              intro i hi
              obtain ⟨hi1, hi2⟩ := Finset.mem_erase.mp hi
              obtain ⟨hi3, hi4⟩ := Finset.mem_erase.mp hi2
              obtain ⟨hσi, hnei⟩ := hcl i hi4
              refine ⟨Finset.mem_erase.mpr ⟨fun h => hi3 (by rw [← hσ i, h, hσ a]),
                Finset.mem_erase.mpr ⟨fun h => hi1 (by rw [← hσ i, h]), hσi⟩⟩, hnei⟩)
            rw [← hc]
            exact hev.add even_two
      exact key _ (Finset.univ.filter fun i => σ i ≠ i) rfl (fun i hi =>
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h =>
          (Finset.mem_filter.mp hi).2 (by rw [hσ] at h; exact h.symm)⟩,
          (Finset.mem_filter.mp hi).2⟩)
    have hmov0 : nMov = 0 ↔ ∀ i, σ i = i := by
      show (Finset.univ.filter fun i : S => σ i ≠ i).card = 0 ↔ _
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact ⟨fun h i => not_not.mp (h (Finset.mem_univ i)), fun h i _ hi => hi (h i)⟩
    obtain ⟨m, hm⟩ := hEven
    refine ⟨hMM, ?_, ?_, ?_, ?_, ?_, ⟨m, hm⟩, ?_, ?_, ?_, ?_⟩
    · show (2 : K)⁻¹ • (1 - M) * ((2 : K)⁻¹ • (1 - M)) = (2 : K)⁻¹ • (1 - M)
      rw [smul_mul_smul_comm, h1m, smul_smul, hcc]
    · show (2 : K)⁻¹ • (1 + M) * ((2 : K)⁻¹ • (1 + M)) = (2 : K)⁻¹ • (1 + M)
      rw [smul_mul_smul_comm, h1p, smul_smul, hcc]
    · show (2 : K)⁻¹ • (1 - M) * ((2 : K)⁻¹ • (1 + M)) = 0
      rw [smul_mul_smul_comm, hmp, smul_zero]
    · show (2 : K)⁻¹ • (1 + M) * ((2 : K)⁻¹ • (1 - M)) = 0
      rw [smul_mul_smul_comm, hpm, smul_zero]
    · show (2 : K)⁻¹ • (1 - M) + (2 : K)⁻¹ • (1 + M) = 1
      rw [← smul_add, show (1 - M) + (1 + M) = (2 : K) • (1 : Matrix S S K) by
        rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    · show ((2 : K)⁻¹ • ((1 : Matrix S S K) - M)).trace = ((nFix + nMov / 2 : ℕ) : K)
      rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, htrM, smul_eq_mul, ← hcard, hm,
        show (m + m) / 2 = m by omega]
      push_cast
      ring
    · show ((2 : K)⁻¹ • ((1 : Matrix S S K) + M)).trace = ((nMov / 2 : ℕ) : K)
      rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, htrM, smul_eq_mul, ← hcard, hm,
        show (m + m) / 2 = m by omega]
      push_cast
      ring
    · omega
    · refine ⟨⟨fun h i => ?_, fun h => ?_⟩, ⟨fun h => hmov0.mp (by omega), fun h => ?_⟩⟩
      · have h' : (2 : K)⁻¹ • ((1 : Matrix S S K) + M) = 0 := h
        have h2 : ((1 : Matrix S S K) + M) i i = 0 := by
          rw [(smul_eq_zero.mp h').resolve_left (inv_ne_zero two_ne_zero)]
          rfl
        rw [Matrix.add_apply, Matrix.one_apply_eq, hMe i i] at h2
        by_contra hne
        rw [if_neg (fun h'' => hne h''.symm)] at h2
        norm_num at h2
      · have hM1 : M = -1 := by
          ext i j
          rw [hMe i j, h i, Matrix.neg_apply, Matrix.one_apply]
          by_cases hij : i = j
          · rw [if_pos hij.symm, if_pos hij]
          · rw [if_neg (fun h' => hij h'.symm), if_neg hij, neg_zero]
        show (2 : K)⁻¹ • ((1 : Matrix S S K) + M) = 0
        rw [hM1, add_neg_cancel, smul_zero]
      · have := hmov0.mpr h
        omega
  · intro K _ _ n hn
    have hn0 : (n : K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    refine ⟨fun X Y Z => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · show (X * Y - Y * X).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]
    · show (X * Y + Y * X - (2 / (n : K)) • (X * Y).trace •
        (1 : Matrix (Fin n) (Fin n) K)).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, Matrix.trace_mul_comm Y X, smul_eq_mul, smul_eq_mul]
      linear_combination (-2 * (X * Y).trace) * mul_inv_cancel₀ hn0
    · show Y * X - X * Y = -(X * Y - Y * X)
      rw [neg_sub]
    · show Y * X + X * Y - (2 / (n : K)) • (Y * X).trace • (1 : Matrix (Fin n) (Fin n) K) =
        X * Y + Y * X - (2 / (n : K)) • (X * Y).trace • (1 : Matrix (Fin n) (Fin n) K)
      rw [Matrix.trace_mul_comm Y X, add_comm (Y * X)]
    · simp only [OMA.S_mo_108732.slBracket]
      noncomm_ring
    · have hcyc : (Z * (X * Y)).trace = (X * (Y * Z)).trace := by
        rw [Matrix.trace_mul_comm, mul_assoc]
      simp only [OMA.S_mo_108732.slBracket, OMA.S_mo_108732.slJordan, mul_sub, sub_mul, mul_add,
        add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.trace_sub, mul_assoc]
      rw [hcyc]
      module
    · have e1 : (X * Y * Z).trace = (Y * (Z * X)).trace := by
        rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc]
      have e2 : (Y * X * Z).trace = (Y * (X * Z)).trace := by
        rw [mul_assoc]
      show ((X * Y - Y * X) * Z).trace = -(Y * (X * Z - Z * X)).trace
      rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, e1, e2]
      ring
    · intro hY hZ
      have hY' : Y.trace = 0 := hY
      have hZ' : Z.trace = 0 := hZ
      have e1 : (X * Y * Z).trace = (Y * (Z * X)).trace := by
        rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc]
      have e2 : (Y * X * Z).trace = (Y * (X * Z)).trace := by
        rw [mul_assoc]
      simp only [OMA.S_mo_108732.slJordan, sub_mul, add_mul, mul_sub, mul_add, Matrix.trace_sub,
        Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.trace_smul, hY', hZ', smul_zero, sub_zero]
      rw [e1, e2]
      ring
    · obtain ⟨i0, i1, h01⟩ : ∃ i0 i1 : Fin n, i0 ≠ i1 := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
      refine ⟨Matrix.of fun i j => if i = i0 ∧ j = i1 then (1 : K) else 0,
        Matrix.of fun i j => if i = i1 ∧ j = i0 then (1 : K) else 0, ?_, ?_, ?_⟩
      · exact Finset.sum_eq_zero fun i _ =>
          (if_neg fun h => h01 (h.1.symm.trans h.2) :
            (if i = i0 ∧ i = i1 then (1 : K) else 0) = 0)
      · exact Finset.sum_eq_zero fun i _ =>
          (if_neg fun h => h01 (h.2.symm.trans h.1) :
            (if i = i1 ∧ i = i0 then (1 : K) else 0) = 0)
      · intro h
        have h00 := congrFun (congrFun h i0) i0
        simp [OMA.S_mo_108732.slBracket, Matrix.mul_apply, h01] at h00
    · intro X Y hX hY
      have hX' : X 0 0 + X 1 1 = 0 := by rw [← Matrix.trace_fin_two]; exact hX
      have hY' : Y 0 0 + Y 1 1 = 0 := by rw [← Matrix.trace_fin_two]; exact hY
      show X * Y + Y * X - (2 / ((2 : ℕ) : K)) • (X * Y).trace •
        (1 : Matrix (Fin 2) (Fin 2) K) = 0
      rw [Nat.cast_ofNat, div_self two_ne_zero, one_smul]
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
        linear_combination Y 0 0 * hX' - X 1 1 * hY'
      · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
        linear_combination Y 0 1 * hX' + X 0 1 * hY'
      · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
        linear_combination Y 1 0 * hX' + X 1 0 * hY'
      · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
        linear_combination X 1 1 * hY' - Y 0 0 * hX'
    · intro h3
      obtain ⟨i0, i1, i2, h01, h02, h12⟩ : ∃ i0 i1 i2 : Fin n, i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 :=
        ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp, by simp⟩
      have h21 : i2 ≠ i1 := fun h => h12 h.symm
      refine ⟨Matrix.of fun i j =>
        (if i = i0 ∧ j = i1 then (1 : K) else 0) + (if i = i1 ∧ j = i2 then (1 : K) else 0),
        ?_, ?_⟩
      · exact Finset.sum_eq_zero fun i _ =>
          (by rw [if_neg fun h => h01 (h.1.symm.trans h.2),
              if_neg fun h => h12 (h.1.symm.trans h.2), add_zero] :
            (if i = i0 ∧ i = i1 then (1 : K) else 0) +
              (if i = i1 ∧ i = i2 then (1 : K) else 0) = 0)
      · intro h
        have h02' := congrFun (congrFun h i0) i2
        simp [OMA.S_mo_108732.slJordan, Matrix.mul_apply, h01, h02, h21] at h02'
