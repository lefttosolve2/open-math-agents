import OMAStatements.S_mo_411866
import Mathlib

/-!
The weight is positive and bounded by 1/((m+1)^2 (n+1)^2), a summable product, so it is summable;
part 1 follows by comparison. Part 3: c ≤ weight p bounds both coordinates by 1/c. Part 2: every
truncation error with all coefficients one equals the total sum minus the sum over the finite set,
and swapping the elements of V outside U (weight < c) for those of U outside V (weight ≥ c, at least
as many) can only increase the sum over the finite set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_411866.main := by
  have hg : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine h.congr (fun k => ?_)
    push_cast
    rfl
  have hg0 : (0 : ℕ → ℝ) ≤ fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
    intro k
    simp only [Pi.zero_apply]
    positivity
  have hprod := Summable.mul_of_nonneg hg hg hg0 hg0
  have den_ge : ∀ p : ℕ × ℕ, ((p.1 : ℝ) + 1) ≤ ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 *
      max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) ∧ ((p.2 : ℝ) + 1) ≤ ((p.1 : ℝ) + 1) ^ 2 *
      ((p.2 : ℝ) + 1) ^ 2 * max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := by
    intro p
    have h1 : (1 : ℝ) ≤ (p.1 : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) p.1
      linarith
    have h2 : (1 : ℝ) ≤ (p.2 : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) p.2
      linarith
    have hAB : (1 : ℝ) ≤ ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)
    have hM : max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) ≤ ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 *
        max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) :=
      le_mul_of_one_le_left (by linarith [le_max_left ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1)]) hAB
    exact ⟨(le_max_left _ _).trans hM, (le_max_right _ _).trans hM⟩
  have weight_pos : ∀ p : ℕ × ℕ, 0 < OMA.S_mo_411866.weight p := by
    intro p
    unfold OMA.S_mo_411866.weight
    have := (den_ge p).1
    have h0 := Nat.cast_nonneg (α := ℝ) p.1
    apply one_div_pos.mpr
    linarith
  have weight_le : ∀ p : ℕ × ℕ, OMA.S_mo_411866.weight p ≤
      1 / ((p.1 : ℝ) + 1) ^ 2 * (1 / ((p.2 : ℝ) + 1) ^ 2) := by
    intro p
    unfold OMA.S_mo_411866.weight
    rw [one_div_mul_one_div]
    have hAB : (0 : ℝ) < ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 := by positivity
    apply one_div_le_one_div_of_le hAB
    apply le_mul_of_one_le_right hAB.le
    have := Nat.cast_nonneg (α := ℝ) p.1
    exact le_max_of_le_left (by linarith)
  have hW : Summable OMA.S_mo_411866.weight :=
    Summable.of_nonneg_of_le (fun p => (weight_pos p).le) weight_le hprod
  have part1 : ∀ (a : ℕ × ℕ → ℝ), (∀ p, |a p| ≤ 1) →
      Summable (fun p => a p * OMA.S_mo_411866.weight p) ∧
      ∀ U : Finset (ℕ × ℕ), |OMA.S_mo_411866.tail U a| ≤ OMA.S_mo_411866.tail U (fun _ => 1) := by
    intro a ha
    have hbound : ∀ p, ‖a p * OMA.S_mo_411866.weight p‖ ≤ OMA.S_mo_411866.weight p := by
      intro p
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos p)]
      exact mul_le_of_le_one_left (weight_pos p).le (ha p)
    refine ⟨Summable.of_norm_bounded hW hbound, fun U => ?_⟩
    have hWU := hW.subtype (fun p => p ∉ U)
    have hnorm : Summable (fun x : {p // p ∉ U} => ‖a x * OMA.S_mo_411866.weight x‖) :=
      Summable.of_nonneg_of_le (fun x => norm_nonneg _) (fun x => hbound x) hWU
    unfold OMA.S_mo_411866.tail
    simp only [one_mul]
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hnorm).trans
      (Summable.tsum_le_tsum (fun x => hbound x) hnorm hWU)
  have tail_eq : ∀ T : Finset (ℕ × ℕ), OMA.S_mo_411866.tail T (fun _ => 1) =
      ∑' p, OMA.S_mo_411866.weight p - ∑ p ∈ T, OMA.S_mo_411866.weight p := by
    intro T
    have h := hW.sum_add_tsum_compl (s := T)
    have h2 : OMA.S_mo_411866.tail T (fun _ => 1) =
        ∑' x : ↥((T : Set (ℕ × ℕ))ᶜ), OMA.S_mo_411866.weight x := by
      unfold OMA.S_mo_411866.tail
      simp only [one_mul]
      rfl
    linarith
  have part2 : ∀ (U : Finset (ℕ × ℕ)) (c : ℝ), 0 ≤ c →
      (∀ p, p ∈ U ↔ c ≤ OMA.S_mo_411866.weight p) →
      ∀ V : Finset (ℕ × ℕ), V.card ≤ U.card →
        OMA.S_mo_411866.tail U (fun _ => 1) ≤ OMA.S_mo_411866.tail V (fun _ => 1) := by
    intro U c hc hU V hVU
    rw [tail_eq, tail_eq]
    have hV := Finset.sum_inter_add_sum_sdiff V U OMA.S_mo_411866.weight
    have hU2 := Finset.sum_inter_add_sum_sdiff U V OMA.S_mo_411866.weight
    rw [Finset.inter_comm U V] at hU2
    have hcV := Finset.card_sdiff_add_card_inter V U
    have hcU := Finset.card_sdiff_add_card_inter U V
    rw [Finset.inter_comm U V] at hcU
    have hcard : (V \ U).card ≤ (U \ V).card := by omega
    have hs1 := Finset.sum_le_card_nsmul (V \ U) OMA.S_mo_411866.weight c (by
      intro x hx
      have hxU := (Finset.mem_sdiff.mp hx).2
      rw [hU] at hxU
      exact (not_le.mp hxU).le)
    have hs2 := Finset.card_nsmul_le_sum (U \ V) OMA.S_mo_411866.weight c (by
      intro x hx
      exact (hU x).mp (Finset.mem_sdiff.mp hx).1)
    rw [nsmul_eq_mul] at hs1 hs2
    have hmul : ((V \ U).card : ℝ) * c ≤ ((U \ V).card : ℝ) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc
    linarith
  have part3 : ∀ c : ℝ, 0 < c → ∃ U : Finset (ℕ × ℕ), ∀ p, p ∈ U ↔ c ≤ OMA.S_mo_411866.weight p := by
    intro c hc
    have bound : ∀ p : ℕ × ℕ, c ≤ OMA.S_mo_411866.weight p →
        p.1 < ⌈1 / c⌉₊ ∧ p.2 < ⌈1 / c⌉₊ := by
      intro p hp
      unfold OMA.S_mo_411866.weight at hp
      have hD := den_ge p
      have h0 := Nat.cast_nonneg (α := ℝ) p.1
      have hDpos : (0 : ℝ) < ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 *
          max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := by linarith [hD.1]
      rw [le_div_iff₀ hDpos] at hp
      have hDc : ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 *
          max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) ≤ 1 / c := by
        rw [le_div_iff₀ hc]
        linarith
      have hceil := Nat.le_ceil (1 / c)
      constructor
      · have h3 : ((p.1 + 1 : ℕ) : ℝ) ≤ (⌈1 / c⌉₊ : ℝ) := by
          push_cast
          linarith [hD.1]
        have h4 := Nat.cast_le.mp h3
        omega
      · have h3 : ((p.2 + 1 : ℕ) : ℝ) ≤ (⌈1 / c⌉₊ : ℝ) := by
          push_cast
          linarith [hD.2]
        have h4 := Nat.cast_le.mp h3
        omega
    have hfin : Set.Finite {p : ℕ × ℕ | c ≤ OMA.S_mo_411866.weight p} := by
      apply ((Set.finite_Iio ⌈1 / c⌉₊).prod (Set.finite_Iio ⌈1 / c⌉₊)).subset
      intro p hp
      have hb := bound p hp
      exact Set.mem_prod.mpr ⟨Set.mem_Iio.mpr hb.1, Set.mem_Iio.mpr hb.2⟩
    exact ⟨hfin.toFinset, fun p => hfin.mem_toFinset⟩
  exact ⟨part1, part2, part3⟩
