import OMAStatements.S_mo_204356

open OMA.S_mo_204356

private lemma progression_card_nine (d M : ℕ) (hd : 0 < d) (hM : 3 ≤ M) :
    (progression (d : ℤ) ((M : ℤ) * (d : ℤ))).card = 9 := by
  unfold progression
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc] at ha hb
    have hmul : (a.1 + a.2 * (M : ℤ)) * (d : ℤ) = (b.1 + b.2 * (M : ℤ)) * (d : ℤ) := by
      linear_combination hab
    have hd0 : (d : ℤ) ≠ 0 := by omega
    have heq : a.1 + a.2 * (M : ℤ) = b.1 + b.2 * (M : ℤ) := mul_right_cancel₀ hd0 hmul
    have h2 : a.2 = b.2 := by
      rcases lt_trichotomy a.2 b.2 with h | h | h
      · have hsub : (1 : ℤ) ≤ b.2 - a.2 := by omega
        have hmulM : (M : ℤ) ≤ (b.2 - a.2) * (M : ℤ) := by nlinarith
        nlinarith
      · exact h
      · have hsub : (1 : ℤ) ≤ a.2 - b.2 := by omega
        have hmulM : (M : ℤ) ≤ (a.2 - b.2) * (M : ℤ) := by nlinarith
        nlinarith
    have h1 : a.1 = b.1 := by nlinarith
    exact Prod.ext h1 h2

private lemma part1 (C : ℝ) (hC : 0 < C) :
    ∃ p q : ℤ, (progression p q).card = 9 ∧ ∀ (α ε : ℝ) (N : ℤ), 0 < ε →
      progression p q ⊆ truncatedBohr α ε N →
        C * ((progression p q).card : ℝ) < ((truncatedBohr α ε N).card : ℝ) := by
  classical
  let M : ℕ := Nat.ceil (5 * C) + 5
  let d : ℕ := Nat.ceil (9 * C) + 1
  have hM5 : 5 ≤ M := by omega
  have hd0 : 0 < d := by omega
  refine ⟨(d : ℤ), (M : ℤ) * (d : ℤ), progression_card_nine d M hd0 (by omega), ?_⟩
  intro α ε N hε hsub
  rw [progression_card_nine d M hd0 (by omega)]
  have hp_mem : (d : ℤ) ∈ progression (d : ℤ) ((M : ℤ) * (d : ℤ)) := by
    unfold progression
    rw [Finset.mem_image]
    refine ⟨(1, 0), ?_, by ring⟩
    simp
  have hq_mem : (M : ℤ) * (d : ℤ) ∈ progression (d : ℤ) ((M : ℤ) * (d : ℤ)) := by
    unfold progression
    rw [Finset.mem_image]
    refine ⟨(0, 1), ?_, by ring⟩
    simp
  have hpq_mem : (d : ℤ) + (M : ℤ) * (d : ℤ) ∈ progression (d : ℤ) ((M : ℤ) * (d : ℤ)) := by
    unfold progression
    rw [Finset.mem_image]
    refine ⟨(1, 1), ?_, by ring⟩
    simp
  have hp_bohr := hsub hp_mem
  have hq_bohr := hsub hq_mem
  have hpq_bohr := hsub hpq_mem
  have hN : ((M : ℤ) + 1) * (d : ℤ) ≤ N := by
    unfold truncatedBohr at hpq_bohr
    rw [Finset.mem_filter, Finset.mem_Icc] at hpq_bohr
    linarith [hpq_bohr.1.2]
  have hN_nonneg : 0 ≤ N := by nlinarith
  by_cases hbig : (1 : ℝ) / ((M : ℝ) + 1) ≤ ε
  · let m : ℕ := M + 1
    let S : Finset ℤ := Finset.Icc 0 N
    let f : ℤ → ℕ := fun n => Int.toNat ⌊(m : ℝ) * Int.fract ((n : ℝ) * α)⌋
    have hf : ∀ n ∈ S, f n ∈ Finset.range m := by
      intro n _
      rw [Finset.mem_range]
      have hfr0 : 0 ≤ Int.fract ((n : ℝ) * α) := Int.fract_nonneg _
      have hfr1 : Int.fract ((n : ℝ) * α) < 1 := Int.fract_lt_one _
      have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
      have hfl : ⌊(m : ℝ) * Int.fract ((n : ℝ) * α)⌋ < (m : ℤ) := by
        rw [Int.floor_lt]
        have hmul : (m : ℝ) * Int.fract ((n : ℝ) * α) < (m : ℝ) := by nlinarith
        simpa using hmul
      have hfl0 : 0 ≤ ⌊(m : ℝ) * Int.fract ((n : ℝ) * α)⌋ := Int.floor_nonneg.mpr (by positivity)
      dsimp [f]
      omega
    have hfib : ∃ r ∈ Finset.range m, S.card ≤ m * (S.filter (fun n => f n = r)).card := by
      by_contra! hcon
      have hsum : S.card = ∑ r ∈ Finset.range m, (S.filter (fun n => f n = r)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext n
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hn => ⟨f n, hf n hn, hn, rfl⟩, fun ⟨_, _, hn, _⟩ => hn⟩
        · intro r _ s _ hrs
          rw [Function.onFun, Finset.disjoint_left]
          intro n hn1 hn2
          simp only [Finset.mem_filter] at hn1 hn2
          exact hrs (hn1.2.symm.trans hn2.2)
      have hlt : ∑ r ∈ Finset.range m, m * (S.filter (fun n => f n = r)).card < m * S.card := by
        calc ∑ r ∈ Finset.range m, m * (S.filter (fun n => f n = r)).card
            < ∑ _r ∈ Finset.range m, S.card := by
              apply Finset.sum_lt_sum_of_nonempty
              · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
              · intro r hr
                exact hcon r hr
          _ = m * S.card := by simp
      rw [← Finset.mul_sum, ← hsum] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨r, _, hr⟩ := hfib
    let F := S.filter (fun n => f n = r)
    have hS_eq : (S.card : ℤ) = N + 1 := by
      dsimp [S]
      rw [Int.card_Icc]
      omega
    have hF_ne : F.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hF0 : (S.filter (fun n => f n = r)).card = 0 := by simpa [F] using congrArg Finset.card hne
      rw [hF0, mul_zero] at hr
      omega
    let n₀ := F.min' hF_ne
    have hn₀_mem : n₀ ∈ F := Finset.min'_mem F hF_ne
    have hn₀_S : n₀ ∈ S := (Finset.mem_filter.mp hn₀_mem).1
    have hn₀_r : f n₀ = r := (Finset.mem_filter.mp hn₀_mem).2
    have hF_sub : F.image (fun n => n - n₀) ⊆ truncatedBohr α ε N := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨n, hnF, rfl⟩ := hx
      have hnS : n ∈ S := (Finset.mem_filter.mp hnF).1
      have hnr : f n = r := (Finset.mem_filter.mp hnF).2
      have hn_ge : n₀ ≤ n := Finset.min'_le F n hnF
      have hnS' := Finset.mem_Icc.mp hnS
      have hn₀S' := Finset.mem_Icc.mp hn₀_S
      unfold truncatedBohr
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ⌊(n : ℝ) * α⌋ - ⌊(n₀ : ℝ) * α⌋, ?_⟩
      have hfl_eq : ⌊(m : ℝ) * Int.fract ((n : ℝ) * α)⌋ = ⌊(m : ℝ) * Int.fract ((n₀ : ℝ) * α)⌋ := by
        have h1 : 0 ≤ ⌊(m : ℝ) * Int.fract ((n : ℝ) * α)⌋ := Int.floor_nonneg.mpr (by positivity)
        have h2 : 0 ≤ ⌊(m : ℝ) * Int.fract ((n₀ : ℝ) * α)⌋ := Int.floor_nonneg.mpr (by positivity)
        have hf_eq : f n = f n₀ := hnr.trans hn₀_r.symm
        dsimp [f] at hf_eq
        omega
      have hdiff : |Int.fract ((n : ℝ) * α) - Int.fract ((n₀ : ℝ) * α)| ≤ ε := by
        have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
        have h1 : (⌊(m : ℝ) * Int.fract ((n : ℝ) * α)⌋ : ℝ) ≤ (m : ℝ) * Int.fract ((n : ℝ) * α) :=
          Int.floor_le _
        have h2 : (m : ℝ) * Int.fract ((n : ℝ) * α) < (⌊(m : ℝ) * Int.fract ((n : ℝ) * α)⌋ : ℝ) + 1 :=
          Int.lt_floor_add_one _
        have h3 : (⌊(m : ℝ) * Int.fract ((n₀ : ℝ) * α)⌋ : ℝ) ≤ (m : ℝ) * Int.fract ((n₀ : ℝ) * α) :=
          Int.floor_le _
        have h4 : (m : ℝ) * Int.fract ((n₀ : ℝ) * α) < (⌊(m : ℝ) * Int.fract ((n₀ : ℝ) * α)⌋ : ℝ) + 1 :=
          Int.lt_floor_add_one _
        rw [hfl_eq] at h1 h2
        have habs : |(m : ℝ) * (Int.fract ((n : ℝ) * α) - Int.fract ((n₀ : ℝ) * α))| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith
        rw [abs_mul, abs_of_pos hm0] at habs
        have hle1m : |Int.fract ((n : ℝ) * α) - Int.fract ((n₀ : ℝ) * α)| ≤ 1 / (m : ℝ) := by
          rw [le_div_iff₀ hm0, mul_comm]
          exact habs
        have hm_cast : (1 : ℝ) / (m : ℝ) ≤ ε := by
          simpa [m, Nat.cast_add, Nat.cast_one] using hbig
        exact hle1m.trans hm_cast
      have hid : ((n - n₀ : ℤ) : ℝ) * α - ((⌊(n : ℝ) * α⌋ - ⌊(n₀ : ℝ) * α⌋ : ℤ) : ℝ) =
          Int.fract ((n : ℝ) * α) - Int.fract ((n₀ : ℝ) * α) := by
        simp only [Int.fract, Int.cast_sub]
        ring
      rw [hid]
      exact hdiff
    have hF_card : F.card ≤ (truncatedBohr α ε N).card := by
      calc F.card = (F.image (fun n => n - n₀)).card := by
            rw [Finset.card_image_of_injective]
            intro a b hab
            exact sub_left_inj.mp hab
        _ ≤ (truncatedBohr α ε N).card := Finset.card_le_card hF_sub
    have hm_d : m * d < m * F.card := by
      have hz1 : (m : ℤ) * (d : ℤ) ≤ N := by
        simpa [m] using hN
      have hz2 : N + 1 ≤ (m : ℤ) * (F.card : ℤ) := by
        rw [← hS_eq]
        exact_mod_cast hr
      have hz3 : (m : ℤ) * (d : ℤ) < (m : ℤ) * (F.card : ℤ) := by linarith
      exact_mod_cast hz3
    have hd_lt : d < F.card := Nat.lt_of_mul_lt_mul_left hm_d
    have hC_lt : C * ((9 : ℕ) : ℝ) < (d : ℝ) := by
      have hceil : 9 * C ≤ (Nat.ceil (9 * C) : ℝ) := Nat.le_ceil _
      have hd_cast : (d : ℝ) = (Nat.ceil (9 * C) : ℝ) + 1 := by simp [d]
      push_cast
      linarith
    have hd_real : (d : ℝ) < ((truncatedBohr α ε N).card : ℝ) := by exact_mod_cast (lt_of_lt_of_le hd_lt hF_card)
    linarith
  · push Not at hbig
    unfold truncatedBohr at hp_bohr hq_bohr
    rw [Finset.mem_filter] at hp_bohr hq_bohr
    obtain ⟨z₁, hz₁⟩ := hp_bohr.2
    obtain ⟨z₂, hz₂⟩ := hq_bohr.2
    have hz_eq : (M : ℤ) * z₁ = z₂ := by
      have h_tri : |((M : ℝ) * (z₁ : ℝ) - (z₂ : ℝ))| < 1 := by
        have h1 : |((M : ℝ) * ((d : ℝ) * α - (z₁ : ℝ)))| ≤ (M : ℝ) * ε := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
          exact mul_le_mul_of_nonneg_left hz₁ (Nat.cast_nonneg M)
        have h2 : |(((M : ℤ) * (d : ℤ) : ℤ) : ℝ) * α - (z₂ : ℝ)| ≤ ε := hz₂
        have h_add : |((M : ℝ) * (z₁ : ℝ) - (z₂ : ℝ))| ≤ (M : ℝ) * ε + ε := by
          have hid : (M : ℝ) * (z₁ : ℝ) - (z₂ : ℝ) =
              -((M : ℝ) * ((d : ℝ) * α - (z₁ : ℝ))) + ((((M : ℤ) * (d : ℤ) : ℤ) : ℝ) * α - (z₂ : ℝ)) := by
            push_cast; ring
          rw [hid]
          calc |(-((M : ℝ) * ((d : ℝ) * α - (z₁ : ℝ))) + ((((M : ℤ) * (d : ℤ) : ℤ) : ℝ) * α - (z₂ : ℝ)))|
              ≤ |-((M : ℝ) * ((d : ℝ) * α - (z₁ : ℝ)))| + |(((M : ℤ) * (d : ℤ) : ℤ) : ℝ) * α - (z₂ : ℝ)| := abs_add_le _ _
            _ = |(M : ℝ) * ((d : ℝ) * α - (z₁ : ℝ))| + |(((M : ℤ) * (d : ℤ) : ℤ) : ℝ) * α - (z₂ : ℝ)| := by
                rw [abs_neg]
            _ ≤ (M : ℝ) * ε + ε := add_le_add h1 h2
        have hm1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have hmul : ((M : ℝ) + 1) * ε < 1 := by
          rw [← lt_div_iff₀' hm1]
          exact hbig
        linarith
      have h_int : |((M : ℤ) * z₁ - z₂)| < 1 := by
        rw [← Int.cast_lt (R := ℝ)]
        push_cast
        exact h_tri
      have : (M : ℤ) * z₁ - z₂ = 0 := Int.abs_lt_one_iff.mp h_int
      omega
    have hz₁_small : |(d : ℝ) * α - (z₁ : ℝ)| ≤ ε / (M : ℝ) := by
      have hm0 : (0 : ℝ) < (M : ℝ) := by positivity
      rw [le_div_iff₀ hm0, mul_comm, ← abs_of_pos hm0, ← abs_mul]
      have h_id : (M : ℝ) * ((d : ℝ) * α - (z₁ : ℝ)) = (((M : ℤ) * (d : ℤ) : ℤ) : ℝ) * α - (z₂ : ℝ) := by
        rw [← hz_eq]
        push_cast
        ring
      rw [h_id]
      exact hz₂
    let K : Finset ℤ := Finset.Icc (-(M : ℤ)) M
    have hK_sub : K.image (fun k => k * (d : ℤ)) ⊆ truncatedBohr α ε N := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      rw [Finset.mem_Icc] at hk
      unfold truncatedBohr
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hkd1 : -N ≤ k * (d : ℤ) := by nlinarith
      have hkd2 : k * (d : ℤ) ≤ N := by nlinarith
      refine ⟨⟨hkd1, hkd2⟩, k * z₁, ?_⟩
      have hid : ((k * (d : ℤ) : ℤ) : ℝ) * α - ((k * z₁ : ℤ) : ℝ) = (k : ℝ) * ((d : ℝ) * α - (z₁ : ℝ)) := by
        push_cast; ring
      rw [hid, abs_mul]
      have hk_abs : |(k : ℝ)| ≤ (M : ℝ) := by
        rw [abs_le]
        exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
      have hm0 : (0 : ℝ) < (M : ℝ) := by positivity
      calc |(k : ℝ)| * |(d : ℝ) * α - (z₁ : ℝ)|
          ≤ (M : ℝ) * (ε / (M : ℝ)) := mul_le_mul hk_abs hz₁_small (abs_nonneg _) (Nat.cast_nonneg M)
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hm0)
    have hK_card : 2 * M + 1 ≤ (truncatedBohr α ε N).card := by
      have hK_eq : K.card = 2 * M + 1 := by
        dsimp [K]
        rw [Int.card_Icc]
        omega
      calc 2 * M + 1 = K.card := hK_eq.symm
        _ = (K.image (fun k => k * (d : ℤ))).card := by
            rw [Finset.card_image_of_injective]
            intro a b hab
            have : (d : ℤ) ≠ 0 := by omega
            exact mul_right_cancel₀ this hab
        _ ≤ (truncatedBohr α ε N).card := Finset.card_le_card hK_sub
    have hC_lt : C * ((9 : ℕ) : ℝ) < (2 * M + 1 : ℝ) := by
      have hceil : 5 * C ≤ (Nat.ceil (5 * C) : ℝ) := Nat.le_ceil _
      have hm_cast : (M : ℝ) = (Nat.ceil (5 * C) : ℝ) + 5 := by simp [M]
      push_cast
      linarith
    have hK_real : (2 * M + 1 : ℝ) ≤ ((truncatedBohr α ε N).card : ℝ) := by exact_mod_cast hK_card
    linarith

private lemma three_translates_bound (p q : ℤ) (L R : ℕ) (S : Finset ℤ)
    (hsub : ∀ n ∈ S, ∃ i j : ℤ, -(L : ℤ) ≤ i ∧ i ≤ L ∧ -3 * (R : ℤ) ≤ j ∧ j ≤ 3 * (R : ℤ) ∧
      n = i * p + j * q) :
    S.card ≤ 3 * (boundedProgression p q L R).card := by
  let P := boundedProgression p q L R
  let T1 := P.image (fun x => x - 2 * (R : ℤ) * q)
  let T2 := P.image (fun x => x + 2 * (R : ℤ) * q)
  have hS_sub : S ⊆ T1 ∪ P ∪ T2 := by
    intro n hn
    obtain ⟨i, j, hi1, hi2, hj1, hj2, rfl⟩ := hsub n hn
    rcases lt_or_ge j (-(R : ℤ)) with hj_lo | hj_ge
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨i * p + (j + 2 * (R : ℤ)) * q, ?_, by ring⟩
      dsimp [P]
      unfold boundedProgression
      rw [Finset.mem_image]
      refine ⟨(i, j + 2 * (R : ℤ)), ?_, rfl⟩
      simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hi1, hi2⟩, by omega, by omega⟩
    · rcases le_or_gt j (R : ℤ) with hj_mid | hj_hi
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        dsimp [P]
        unfold boundedProgression
        rw [Finset.mem_image]
        refine ⟨(i, j), ?_, rfl⟩
        simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hi1, hi2⟩, hj_ge, hj_mid⟩
      · apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨i * p + (j - 2 * (R : ℤ)) * q, ?_, by ring⟩
        dsimp [P]
        unfold boundedProgression
        rw [Finset.mem_image]
        refine ⟨(i, j - 2 * (R : ℤ)), ?_, rfl⟩
        simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hi1, hi2⟩, by omega, by omega⟩
  calc S.card ≤ (T1 ∪ P ∪ T2).card := Finset.card_le_card hS_sub
    _ ≤ (T1 ∪ P).card + T2.card := Finset.card_union_le _ _
    _ ≤ T1.card + P.card + T2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ P.card + P.card + P.card := by
        apply Nat.add_le_add
        · exact Nat.add_le_add_right Finset.card_image_le _
        · exact Finset.card_image_le
    _ = 3 * P.card := by omega

private lemma part2_le (p q : ℤ) (hp : 0 < p) (hq : 0 < q) (hcop : IsCoprime p q)
    (L R : ℕ) (hLR : (L : ℤ) * p ≤ (R : ℤ) * q) :
    ∃ (α ε : ℝ) (N : ℤ), 0 < ε ∧
      boundedProgression p q L R ⊆ truncatedBohr α ε N ∧
      (truncatedBohr α ε N).card ≤ 3 * (boundedProgression p q L R).card := by
  classical
  obtain ⟨u, v, huv⟩ := hcop
  let N : ℤ := (L : ℤ) * p + (R : ℤ) * q
  by_cases hLq : 2 * (L : ℤ) < q
  · refine ⟨(u : ℝ) / (q : ℝ), (2 * (L : ℝ) + 1) / (2 * (q : ℝ)), N, ?_, ?_, ?_⟩
    · positivity
    · intro n hn
      unfold boundedProgression at hn
      rw [Finset.mem_image] at hn
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := hn
      simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc] at hij
      unfold truncatedBohr
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, by nlinarith⟩, j * u - i * v, ?_⟩
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
      have hid : ((i * p + j * q : ℤ) : ℝ) * ((u : ℝ) / (q : ℝ)) - ((j * u - i * v : ℤ) : ℝ) =
          (i : ℝ) / (q : ℝ) := by
        have huvR : (u : ℝ) * (p : ℝ) + (v : ℝ) * (q : ℝ) = 1 := by exact_mod_cast huv
        push_cast
        field_simp [hq0]
        linear_combination (i : ℝ) * huvR
      rw [hid, abs_div, abs_of_pos (by exact_mod_cast hq : (0 : ℝ) < q)]
      have hi_abs : |(i : ℝ)| ≤ (L : ℝ) := by
        rw [abs_le]
        exact ⟨by exact_mod_cast hij.1.1, by exact_mod_cast hij.1.2⟩
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      calc |(i : ℝ)| / (q : ℝ) ≤ (L : ℝ) / (q : ℝ) :=
            div_le_div_of_nonneg_right hi_abs (by positivity)
        _ = (2 * (L : ℝ)) / (2 * (q : ℝ)) := by field_simp [ne_of_gt hq_pos]
        _ ≤ (2 * (L : ℝ) + 1) / (2 * (q : ℝ)) := by
            apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    · apply three_translates_bound
      intro n hn
      unfold truncatedBohr at hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨hnN, z, hz⟩ := hn
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hmul : 2 * |(n : ℝ) * (u : ℝ) - (q : ℝ) * (z : ℝ)| ≤ 2 * (L : ℝ) + 1 := by
        have hz' : 2 * (q : ℝ) * |(n : ℝ) * ((u : ℝ) / (q : ℝ)) - (z : ℝ)| ≤ 2 * (L : ℝ) + 1 := by
          calc 2 * (q : ℝ) * |(n : ℝ) * ((u : ℝ) / (q : ℝ)) - (z : ℝ)|
              ≤ 2 * (q : ℝ) * ((2 * (L : ℝ) + 1) / (2 * (q : ℝ))) :=
                mul_le_mul_of_nonneg_left hz (by positivity)
            _ = 2 * (L : ℝ) + 1 := by field_simp [ne_of_gt hq_pos]
        have hid0 : (q : ℝ) * ((n : ℝ) * ((u : ℝ) / (q : ℝ)) - (z : ℝ)) =
            (n : ℝ) * (u : ℝ) - (q : ℝ) * (z : ℝ) := by
          field_simp [ne_of_gt hq_pos]
        have hid : 2 * (q : ℝ) * |(n : ℝ) * ((u : ℝ) / (q : ℝ)) - (z : ℝ)| =
            2 * |(n : ℝ) * (u : ℝ) - (q : ℝ) * (z : ℝ)| := by
          rw [mul_assoc]
          congr 1
          conv_lhs => arg 1; rw [← abs_of_pos hq_pos]
          rw [← abs_mul, hid0]
        linarith
      have hmulZ : 2 * |n * u - q * z| ≤ 2 * (L : ℤ) + 1 := by
        rw [← Int.cast_le (R := ℝ)]
        push_cast
        exact hmul
      let i : ℤ := n * u - q * z
      let j : ℤ := z * p + n * v
      have hi_abs : |i| ≤ (L : ℤ) := by
        have hi_mul : 2 * |i| ≤ 2 * (L : ℤ) + 1 := hmulZ
        rcases abs_cases i with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have hnij : n = i * p + j * q := by
        calc n = n * (u * p + v * q) := by rw [huv, mul_one]
          _ = i * p + j * q := by dsimp [i, j]; ring
      have hjq : |j * q| ≤ 3 * (R : ℤ) * q := by
        have hjq_eq : j * q = n - i * p := by linear_combination -hnij
        rw [hjq_eq]
        have h1 : -(N : ℤ) ≤ n := hnN.1
        have h2 : n ≤ N := hnN.2
        have h3 : -(L : ℤ) ≤ i := (abs_le.mp hi_abs).1
        have h4 : i ≤ L := (abs_le.mp hi_abs).2
        rw [abs_le]
        constructor <;> nlinarith
      have hj_abs : |j| ≤ 3 * (R : ℤ) := by
        rw [abs_mul, abs_of_pos hq] at hjq
        nlinarith
      exact ⟨i, j, (abs_le.mp hi_abs).1, (abs_le.mp hi_abs).2,
        (abs_le.mp hj_abs).1, (abs_le.mp hj_abs).2, hnij⟩
  · refine ⟨0, 1, N, by norm_num, ?_, ?_⟩
    · intro n hn
      unfold boundedProgression at hn
      rw [Finset.mem_image] at hn
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := hn
      simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc] at hij
      unfold truncatedBohr
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, by nlinarith⟩, 0, by norm_num⟩
    · apply three_translates_bound
      intro n hn
      unfold truncatedBohr at hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨hnN, _, _⟩ := hn
      let r : ℤ := (n * u) % q
      let k₀ : ℤ := (n * u) / q
      have hr0 : 0 ≤ r := Int.emod_nonneg (n * u) (ne_of_gt hq)
      have hrq : r < q := Int.emod_lt_of_pos (n * u) hq
      have hdiv : q * k₀ + r = n * u := Int.mul_ediv_add_emod (n * u) q
      have hrep : ∃ k i : ℤ, n * u = k * q + i ∧ -q ≤ 2 * i ∧ 2 * i ≤ q := by
        by_cases hr2 : 2 * r ≤ q
        · exact ⟨k₀, r, by linarith, by omega, hr2⟩
        · exact ⟨k₀ + 1, r - q, by linarith, by omega, by omega⟩
      obtain ⟨k, i, hki, hi_lo, hi_hi⟩ := hrep
      let j : ℤ := k * p + n * v
      have hi_L : -(L : ℤ) ≤ i ∧ i ≤ L := by omega
      have hnij : n = i * p + j * q := by
        calc n = n * (u * p + v * q) := by rw [huv, mul_one]
          _ = (n * u) * p + n * v * q := by ring
          _ = (k * q + i) * p + n * v * q := by rw [hki]
          _ = i * p + j * q := by dsimp [j]; ring
      have hjq : 2 * |j * q| ≤ 6 * (R : ℤ) * q := by
        have hjq_eq : 2 * (j * q) = 2 * (n - i * p) := by linear_combination -2 * hnij
        have h2abs : |2 * (j * q)| ≤ 6 * (R : ℤ) * q := by
          rw [hjq_eq, abs_le]
          constructor
          · nlinarith [hnN.1, hnN.2]
          · nlinarith [hnN.1, hnN.2]
        simpa [abs_mul] using h2abs
      have hj_abs : |j| ≤ 3 * (R : ℤ) := by
        rw [abs_mul, abs_of_pos hq] at hjq
        nlinarith
      exact ⟨i, j, hi_L.1, hi_L.2, (abs_le.mp hj_abs).1, (abs_le.mp hj_abs).2, hnij⟩

private lemma boundedProgression_comm (p q : ℤ) (L R : ℕ) :
    boundedProgression q p R L = boundedProgression p q L R := by
  ext x
  unfold boundedProgression
  simp only [Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨j, i⟩, ⟨hj, hi⟩, rfl⟩
    exact ⟨(i, j), ⟨hi, hj⟩, by ring⟩
  · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩
    exact ⟨(j, i), ⟨hj, hi⟩, by ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_204356.main := by
  refine ⟨part1, ?_⟩
  intro p q hp hq hcop L R
  rcases le_or_gt ((L : ℤ) * p) ((R : ℤ) * q) with hLR | hRL
  · exact part2_le p q hp hq hcop L R hLR
  · rw [← boundedProgression_comm p q L R]
    exact part2_le q p hq hp hcop.symm R L (le_of_lt hRL)
