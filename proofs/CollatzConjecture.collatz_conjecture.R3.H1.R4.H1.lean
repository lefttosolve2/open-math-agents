import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4

/-!
# Proof of `CollatzConjecture.collatz_conjecture.R3.H1.R4.H1`

Proves via discrete Abel summation (summation by parts) that lower logarithmic density zero
implies lower natural density zero for any predicate `S : ℕ → Prop`.
-/

section

open Finset

/-- Discrete harmonic sum `H(Y) = ∑_{n < Y} 1 / (n + 1)` over `ℚ`. -/
private def harmQ (Y : ℕ) : ℚ :=
  ∑ n ∈ Finset.range Y, (1 : ℚ) / (n + 1)

private lemma harmQ_mono {a b : ℕ} (hab : a ≤ b) : harmQ a ≤ harmQ b := by
  unfold harmQ
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) ?_
  intro n _ _
  positivity

private lemma harmQ_two_pow_ge (m : ℕ) : (m : ℚ) / 2 ≤ harmQ (2 ^ m) := by
  induction m with
  | zero =>
    unfold harmQ
    norm_num
  | succ m ih =>
    unfold harmQ at ih ⊢
    have hsplit : Finset.range (2 ^ (m + 1)) =
        Finset.range (2 ^ m) ∪ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
      omega
    have hdisj : Disjoint (Finset.range (2 ^ m)) (Finset.Ico (2 ^ m) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rw [Finset.mem_Ico] at hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 : ℚ) / 2 ≤ ∑ n ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℚ) / ((n : ℚ) + 1) := by
      have hterm : ∀ n ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ),
          (1 : ℚ) / ((2 ^ (m + 1) : ℕ) : ℚ) ≤ (1 : ℚ) / ((n : ℚ) + 1) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hle : ((n : ℚ) + 1) ≤ ((2 ^ (m + 1) : ℕ) : ℚ) := by
          exact_mod_cast (show n + 1 ≤ 2 ^ (m + 1) by omega)
        have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
        exact one_div_le_one_div_of_le hpos hle
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
      have hcard : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by
        rw [pow_succ]
        omega
      rw [hcard] at hsum
      have hval : ((2 ^ m : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ (m + 1) : ℕ) : ℚ)) = 1 / 2 := by
        push_cast
        rw [pow_succ]
        have hne : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        field_simp [hne]
      linarith
    push_cast
    linarith

private lemma exists_harmQ_ge (B : ℚ) : ∃ M : ℕ, B ≤ harmQ M := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * B)
  refine ⟨2 ^ m, ?_⟩
  have h1 := harmQ_two_pow_ge m
  linarith

/-- Discrete Abel summation identity for `∑_{1 ≤ n < Y} a(n) / n`. -/
private lemma abel_sum_inv (a : ℕ → ℚ) (Y : ℕ) (hY : 1 ≤ Y) :
    ∑ n ∈ Finset.Ico 1 Y, a n / (n : ℚ) =
      (∑ n ∈ Finset.Ico 1 Y, a n) / (Y : ℚ) +
        ∑ k ∈ Finset.Ico 1 Y, (∑ n ∈ Finset.Ico 1 (k + 1), a n) *
          ((1 : ℚ) / (k : ℚ) - (1 : ℚ) / ((k + 1 : ℕ) : ℚ)) := by
  induction Y, hY using Nat.le_induction with
  | base =>
    simp
  | succ Y hY ih =>
    have hIco : Finset.Ico 1 (Y + 1) = insert Y (Finset.Ico 1 Y) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : Y ∉ Finset.Ico 1 Y := by simp
    rw [hIco, Finset.sum_insert hnot, Finset.sum_insert hnot, Finset.sum_insert hnot, ih]
    have hYpos : (Y : ℚ) ≠ 0 := by exact_mod_cast (show Y ≠ 0 by omega)
    have hY1pos : ((Y + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show Y + 1 ≠ 0 by omega)
    set S1 : ℚ := ∑ n ∈ Finset.Ico 1 Y, a n
    have hS2 : ∑ n ∈ Finset.Ico 1 (Y + 1), a n = a Y + S1 := by
      rw [hIco, Finset.sum_insert hnot]
    rw [hS2]
    field_simp [hYpos, hY1pos]
    ring

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4.H1 := by
  classical
  intro S hlog d N hd
  by_contra! hbad
  let a : ℕ → ℚ := fun n ↦ if S n then 1 else 0
  have ha_nonneg : ∀ n, 0 ≤ a n := by
    intro n
    dsimp only [a]
    split_ifs <;> norm_num
  set K0 : ℕ := max (max N 1) (2 * d)
  have hK0_geN : N ≤ K0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK0_ge1 : 1 ≤ K0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK0_ge2d : 2 * d ≤ K0 := le_max_right _ _
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hA_lower : ∀ m : ℕ, K0 ≤ m →
      (m : ℚ) / (2 * (d : ℚ)) ≤ ∑ n ∈ Finset.Ico 1 m, a n := by
    intro m hm
    have hNm : N ≤ m := hK0_geN.trans hm
    have h2dm : 2 * d ≤ m := hK0_ge2d.trans hm
    have hcard_ge : m ≤ d * ((Finset.range m).filter S).card := hbad m hNm
    have hsub : (Finset.range m).filter S ⊆ insert 0 ((Finset.Ico 1 m).filter S) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨⟨by omega, hx.1⟩, hx.2⟩
    have hcard_le : ((Finset.range m).filter S).card ≤ ((Finset.Ico 1 m).filter S).card + 1 := by
      calc ((Finset.range m).filter S).card
          ≤ (insert 0 ((Finset.Ico 1 m).filter S)).card := Finset.card_le_card hsub
        _ ≤ ((Finset.Ico 1 m).filter S).card + 1 := Finset.card_insert_le _ _
    have hsum_eq : ∑ n ∈ Finset.Ico 1 m, a n = (((Finset.Ico 1 m).filter S).card : ℚ) := by
      dsimp only [a]
      rw [Finset.sum_boole]
    rw [hsum_eq]
    have h1 : (m : ℚ) ≤ (d : ℚ) * ((((Finset.Ico 1 m).filter S).card : ℚ) + 1) := by
      have hnat : m ≤ d * (((Finset.Ico 1 m).filter S).card + 1) :=
        hcard_ge.trans (Nat.mul_le_mul_left d hcard_le)
      exact_mod_cast hnat
    have h2 : (2 : ℚ) * (d : ℚ) ≤ (m : ℚ) := by exact_mod_cast h2dm
    rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 * (d : ℚ))]
    nlinarith
  obtain ⟨M0, hM0⟩ := exists_harmQ_ge (2 * harmQ K0)
  set M : ℕ := max M0 (K0 + 1)
  have hM_geM0 : M0 ≤ M := le_max_left _ _
  have hM_geK0 : K0 ≤ M := le_trans (Nat.le_succ K0) (le_max_right _ _)
  obtain ⟨Y, hYM, hYlt⟩ := hlog (4 * d) M (by omega)
  have hYK0 : K0 ≤ Y := hM_geK0.trans hYM
  have hY1 : 1 ≤ Y := hK0_ge1.trans hYK0
  have hsum_filter :
      ∑ n ∈ (Finset.range Y).filter (fun n ↦ 1 ≤ n ∧ S n), (1 : ℚ) / (n : ℚ) =
        ∑ n ∈ Finset.Ico 1 Y, a n / (n : ℚ) := by
    have hset : (Finset.range Y).filter (fun n ↦ 1 ≤ n ∧ S n) = (Finset.Ico 1 Y).filter S := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      tauto
    rw [hset]
    have hzero : ∀ n ∈ Finset.Ico 1 Y, n ∉ (Finset.Ico 1 Y).filter S → a n / (n : ℚ) = 0 := by
      intro n hn hnot
      rw [Finset.mem_filter] at hnot
      have hnS : ¬ S n := fun hS ↦ hnot ⟨hn, hS⟩
      simp [a, hnS]
    rw [← Finset.sum_subset (Finset.filter_subset S (Finset.Ico 1 Y)) hzero]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hS : S n := (Finset.mem_filter.mp hn).2
    simp [a, hS]
  have habel := abel_sum_inv a Y hY1
  have hfirst_nn : 0 ≤ (∑ n ∈ Finset.Ico 1 Y, a n) / (Y : ℚ) :=
    div_nonneg (Finset.sum_nonneg fun n _ ↦ ha_nonneg n) (Nat.cast_nonneg Y)
  have hterm_nn : ∀ k ∈ Finset.Ico 1 Y,
      0 ≤ (∑ n ∈ Finset.Ico 1 (k + 1), a n) * ((1 : ℚ) / (k : ℚ) - (1 : ℚ) / ((k + 1 : ℕ) : ℚ)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    refine mul_nonneg (Finset.sum_nonneg fun n _ ↦ ha_nonneg n) ?_
    have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hkle : (k : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.le_succ k
    linarith [one_div_le_one_div_of_le hkpos hkle]
  have hsub_ico : Finset.Ico K0 Y ⊆ Finset.Ico 1 Y := by
    intro k hk
    rw [Finset.mem_Ico] at hk ⊢
    exact ⟨by omega, hk.2⟩
  have htail_ge :
      (1 / (2 * (d : ℚ))) * (harmQ Y - harmQ K0) ≤
        ∑ k ∈ Finset.Ico K0 Y, (∑ n ∈ Finset.Ico 1 (k + 1), a n) *
          ((1 : ℚ) / (k : ℚ) - (1 : ℚ) / ((k + 1 : ℕ) : ℚ)) := by
    have hdiff_harm : harmQ Y - harmQ K0 = ∑ k ∈ Finset.Ico K0 Y, (1 : ℚ) / (k + 1) := by
      unfold harmQ
      have hunion : Finset.range Y = Finset.range K0 ∪ Finset.Ico K0 Y := by
        ext x
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range K0) (Finset.Ico K0 Y) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_range] at hx1
        rw [Finset.mem_Ico] at hx2
        omega
      rw [hunion, Finset.sum_union hdisj]
      ring
    rw [hdiff_harm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hk1pos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    have hdiff_eq : (1 : ℚ) / (k : ℚ) - (1 : ℚ) / ((k + 1 : ℕ) : ℚ) =
        1 / ((k : ℚ) * ((k + 1 : ℕ) : ℚ)) := by
      push_cast
      field_simp [hkpos.ne']
      ring
    rw [hdiff_eq]
    have hAk := hA_lower (k + 1) (by omega)
    have hstep1 :
        (((k + 1 : ℕ) : ℚ) / (2 * (d : ℚ))) * (1 / ((k : ℚ) * ((k + 1 : ℕ) : ℚ))) ≤
          (∑ n ∈ Finset.Ico 1 (k + 1), a n) * (1 / ((k : ℚ) * ((k + 1 : ℕ) : ℚ))) :=
      mul_le_mul_of_nonneg_right hAk (by positivity)
    have hstep2 :
        (((k + 1 : ℕ) : ℚ) / (2 * (d : ℚ))) * (1 / ((k : ℚ) * ((k + 1 : ℕ) : ℚ))) =
          (1 / (2 * (d : ℚ))) * (1 / (k : ℚ)) := by
      field_simp [hkpos.ne', hk1pos.ne', hd_pos.ne']
    have hstep3 : (1 / (2 * (d : ℚ))) * ((1 : ℚ) / ((k : ℚ) + 1)) ≤
        (1 / (2 * (d : ℚ))) * (1 / (k : ℚ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact one_div_le_one_div_of_le hkpos (by linarith)
    linarith
  have hlog_ge : (1 / (2 * (d : ℚ))) * (harmQ Y - harmQ K0) ≤
      ∑ n ∈ (Finset.range Y).filter (fun n ↦ 1 ≤ n ∧ S n), (1 : ℚ) / (n : ℚ) := by
    rw [hsum_filter, habel]
    have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub_ico (fun k hk _ ↦ hterm_nn k hk)
    linarith
  have hHY_ge : 2 * harmQ K0 ≤ harmQ Y := hM0.trans (harmQ_mono (hM_geM0.trans hYM))
  have hmul : harmQ Y ≤ ((4 * d : ℕ) : ℚ) *
      ∑ n ∈ (Finset.range Y).filter (fun n ↦ 1 ≤ n ∧ S n), (1 : ℚ) / (n : ℚ) := by
    have hcast : ((4 * d : ℕ) : ℚ) = 4 * (d : ℚ) := by push_cast; rfl
    rw [hcast]
    have h1 := mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℚ) ≤ 4 * (d : ℚ))
    have h2 : 4 * (d : ℚ) * (1 / (2 * (d : ℚ)) * (harmQ Y - harmQ K0)) =
        2 * (harmQ Y - harmQ K0) := by
      field_simp [hd_pos.ne']
      ring
    linarith
  change ((4 * d : ℕ) : ℚ) *
      ∑ n ∈ (Finset.range Y).filter (fun n ↦ 1 ≤ n ∧ S n), (1 : ℚ) / (n : ℚ) < harmQ Y at hYlt
  linarith

end
