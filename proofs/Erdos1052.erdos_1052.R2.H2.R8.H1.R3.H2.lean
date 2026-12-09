import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R3

namespace OMA.P_Erdos1052_R2_H2_R8_H1_R3_H2

open scoped BigOperators Classical

private lemma one_le_prod_f (T : Finset ℕ) : 1 ≤ ∏ p ∈ T, (1 + 1 / (p : ℚ)) :=
  Finset.one_le_prod fun p _ => by linarith [show (0 : ℚ) ≤ 1 / (p : ℚ) by positivity]

private lemma pow_le_lin (m : ℕ) {x : ℚ} (hx : 0 ≤ x) (hm : 2 * m * x ≤ 1) :
    (1 + x) ^ m ≤ 1 + 2 * m * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast at hm ⊢
    have := ih (by nlinarith)
    rw [pow_succ]; nlinarith

private lemma prod_le {T : Finset ℕ} {M m : ℕ} (hM : 0 < M) (hMp : ∀ p ∈ T, M ≤ p)
    (hcard : T.card ≤ m) : ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ (1 + 1 / (M : ℚ)) ^ m :=
  calc ∏ p ∈ T, (1 + 1 / (p : ℚ))
      ≤ ∏ _ ∈ T, (1 + 1 / (M : ℚ)) := Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => by
          linarith [one_div_le_one_div_of_le (by exact_mod_cast hM : (0 : ℚ) < M)
            (by exact_mod_cast hMp p hp : (M : ℚ) ≤ p)]
    _ = (1 + 1 / (M : ℚ)) ^ T.card := Finset.prod_const _
    _ ≤ (1 + 1 / (M : ℚ)) ^ m := pow_le_pow_right₀ (by linarith [show (0 : ℚ) ≤ 1 / M by positivity]) hcard

private lemma gap (K : ℕ) : ∀ r : ℚ, ∃ δ > 0, ∀ T : Finset ℕ, T.card ≤ K →
    (∏ p ∈ T, (1 + 1 / (p : ℚ))) < r → (∏ p ∈ T, (1 + 1 / (p : ℚ))) ≤ r - δ := by
  induction K with
  | zero =>
    intro r
    refine ⟨if 1 < r then r - 1 else 1, by split_ifs <;> linarith, fun T hT hlt => ?_⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hT), Finset.prod_empty] at hlt ⊢
    split_ifs <;> linarith
  | succ K ih =>
    intro r
    by_cases hr : 1 < r
    · set N : ℕ := 2 * (K + 1) + ⌈4 * ((K + 1 : ℕ) : ℚ) / (r - 1)⌉₊ + 1
      have hN : (0 : ℚ) < N := by positivity
      have h1 : 2 * ((K + 1 : ℕ) : ℚ) * (1 / N) ≤ 1 := by
        rw [mul_one_div, div_le_one hN]; exact_mod_cast (by omega : 2 * (K + 1) ≤ N)
      have h2 : 2 * ((K + 1 : ℕ) : ℚ) * (1 / N) ≤ (r - 1) / 2 := by
        have hc : 4 * ((K + 1 : ℕ) : ℚ) / (r - 1) ≤ N :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 * ((K + 1 : ℕ) : ℚ) / (r - 1)⌉₊ ≤ N))
        have := (div_le_iff₀ (by linarith : 0 < r - 1)).mp hc
        rw [mul_one_div, div_le_div_iff₀ hN (by norm_num : (0 : ℚ) < 2)]; linarith
      choose g hg using fun m : ℕ => ih (r / (1 + 1 / (m : ℚ)))
      have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
      set δ := min ((r - 1) / 2) ((Finset.range N).inf' hne g)
      refine ⟨δ, lt_min (by linarith) ((Finset.lt_inf'_iff hne).mpr fun m _ => (hg m).1), fun T hT hlt => ?_⟩
      by_cases hall : ∀ p ∈ T, N ≤ p
      · linarith [prod_le (by omega : 0 < N) hall hT,
          pow_le_lin (K + 1) (by positivity : (0 : ℚ) ≤ 1 / N) h1,
          min_le_left ((r - 1) / 2) ((Finset.range N).inf' hne g)]
      · obtain ⟨m, hmT, hmN⟩ : ∃ m ∈ T, m < N := by by_contra! h; exact hall h
        have hfm : 1 ≤ 1 + 1 / (m : ℚ) := by linarith [show (0 : ℚ) ≤ 1 / m by positivity]
        have hsp := Finset.mul_prod_erase T (fun p => 1 + 1 / (p : ℚ)) hmT
        have hih := (hg m).2 (T.erase m) (by have := Finset.card_erase_of_mem hmT; omega)
          ((lt_div_iff₀ (by linarith)).mpr (by linarith))
        have hmul := mul_le_mul_of_nonneg_left hih (by linarith : (0 : ℚ) ≤ 1 + 1 / m)
        rw [mul_sub, mul_div_cancel₀ _ (by linarith)] at hmul
        have hδ := (min_le_right ((r - 1) / 2) _).trans (Finset.inf'_le g (Finset.mem_range.mpr hmN))
        nlinarith [(hg m).1]
    · exact ⟨1, zero_lt_one, fun T _ hlt => by linarith [one_le_prod_f T]⟩

theorem main_h2 : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R3.H2 := by
  intro A B K hA hB
  set r : ℚ := (B : ℚ) / A
  obtain ⟨δ, hδ, hgap⟩ := gap K r
  refine (Set.finite_Iic (4 + ⌈6 * r / δ⌉₊)).subset ?_
  rintro a ⟨S, hpos, hcard, hsmall, heq⟩
  change a ≤ 4 + ⌈6 * r / δ⌉₊
  by_contra! haM
  have ha4 : 4 ≤ a := by omega
  have hbal : (1 + 1 / (2 : ℚ) ^ a) * ∏ p ∈ S, (1 + 1 / (p : ℚ)) = r := by
    have hQ : ((2 : ℚ) ^ a + 1) * A * ∏ p ∈ S, (1 + (p : ℚ)) =
        (2 : ℚ) ^ a * B * ∏ p ∈ S, (p : ℚ) := by simpa using congrArg (Nat.cast : ℕ → ℚ) heq
    have hpf : ∏ p ∈ S, (1 + 1 / (p : ℚ)) = (∏ p ∈ S, (1 + (p : ℚ))) / ∏ p ∈ S, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun p hp => by
        have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos p hp).ne'
        field_simp; ring
    have hpp : (∏ p ∈ S, (p : ℚ)) ≠ 0 :=
      (Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hpos p hp)).ne'
    rw [hpf]; dsimp [r]
    field_simp [hpp, (Nat.cast_pos.mpr hA).ne']
    linear_combination hQ
  set T := S.filter (· ≤ a ^ 2)
  set U := S \ T
  have hUT : (∏ p ∈ U, (1 + 1 / (p : ℚ))) * ∏ p ∈ T, (1 + 1 / (p : ℚ)) =
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) := Finset.prod_sdiff (Finset.filter_subset _ _)
  have hU1 := one_le_prod_f U
  have hT1 := one_le_prod_f T
  have hT_le : ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ r - δ := by
    have hST : ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by rw [← hUT]; nlinarith
    exact hgap T hsmall (by nlinarith [show (0 : ℚ) < 1 / (2 : ℚ) ^ a by positivity])
  have hU_lb : ∀ p ∈ U, a ^ 2 + 1 ≤ p := fun p hp => by
    have := Finset.mem_sdiff.mp hp
    simp only [T, Finset.mem_filter, not_and, not_le] at this
    exact this.2 this.1
  have hU_le : ∏ p ∈ U, (1 + 1 / (p : ℚ)) ≤ 1 + 4 / (a : ℚ) := by
    have h1 := prod_le (by positivity : 0 < a ^ 2 + 1) hU_lb
      ((Finset.card_le_card Finset.sdiff_subset).trans hcard)
    have h2 := pow_le_lin (a + 1) (by positivity : (0 : ℚ) ≤ 1 / ((a ^ 2 + 1 : ℕ) : ℚ)) (by
      rw [mul_one_div, div_le_one (by positivity)]
      exact_mod_cast (by nlinarith : 2 * (a + 1) ≤ a ^ 2 + 1))
    have h3 : 2 * ((a + 1 : ℕ) : ℚ) * (1 / ((a ^ 2 + 1 : ℕ) : ℚ)) ≤ 4 / (a : ℚ) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (by nlinarith : 2 * (a + 1) * a ≤ 4 * (a ^ 2 + 1))
    linarith
  have h2_le : 1 / (2 : ℚ) ^ a ≤ 1 / a :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.lt_two_pow_self (n := a)).le)
  have h4a : 4 / (a : ℚ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast ha4)
  have hcoeff : (1 + 1 / (2 : ℚ) ^ a) * ∏ p ∈ U, (1 + 1 / (p : ℚ)) ≤ 1 + 6 / (a : ℚ) := by
    have h0 : (0 : ℚ) ≤ 1 / a := by positivity
    have h1 := mul_le_mul (by linarith : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / a) hU_le (by linarith) (by positivity)
    nlinarith [show (1 + 1 / (a : ℚ)) * (1 + 4 / a) = 1 + 5 / a + (1 / a) * (4 / a) by ring,
      show (5 : ℚ) / a + 1 / a = 6 / a by ring]
  have hr_le : r ≤ (1 + 6 / (a : ℚ)) * (r - δ) :=
    calc r = ((1 + 1 / (2 : ℚ) ^ a) * (∏ p ∈ U, (1 + 1 / (p : ℚ)))) * (∏ p ∈ T, (1 + 1 / (p : ℚ))) := by
          rw [← hbal, ← hUT, mul_assoc]
      _ ≤ (1 + 6 / (a : ℚ)) * (r - δ) := mul_le_mul hcoeff hT_le (by linarith) (by positivity)
  have h6 : δ ≤ 6 * r / (a : ℚ) := by
    have : (0 : ℚ) ≤ 6 / a := by positivity
    nlinarith [show (6 / (a : ℚ)) * r = 6 * r / a by ring]
  have ha_le : (a : ℚ) ≤ ⌈6 * r / δ⌉₊ :=
    ((le_div_iff₀ hδ).mpr (by linarith [(le_div_iff₀ (by positivity : (0 : ℚ) < a)).mp h6])).trans (Nat.le_ceil _)
  exact absurd (Nat.cast_le.mp ha_le) (by omega)

end OMA.P_Erdos1052_R2_H2_R8_H1_R3_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R3.H2 :=
  OMA.P_Erdos1052_R2_H2_R8_H1_R3_H2.main_h2
