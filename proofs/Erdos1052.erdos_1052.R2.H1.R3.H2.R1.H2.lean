import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1
import Mathlib

namespace E1052W46042

lemma one_add_pow_le (k : ℕ) {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x) ^ k ≤ 1 + (3 : ℚ) ^ k * x := by
  induction k with
  | zero => simp [hx0]
  | succ k ih =>
    have hpow : (1 : ℚ) ≤ (3 : ℚ) ^ k := one_le_pow₀ (by norm_num)
    have hsq_le : (3 : ℚ) ^ k * x ^ 2 ≤ (3 : ℚ) ^ k * x := by
      have hx2 : x ^ 2 ≤ x := by nlinarith
      exact mul_le_mul_of_nonneg_left hx2 (by positivity)
    have hlin_le : 1 * x ≤ (3 : ℚ) ^ k * x := mul_le_mul_of_nonneg_right hpow hx0
    calc (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := pow_succ _ _
      _ ≤ (1 + (3 : ℚ) ^ k * x) * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + (3 : ℚ) ^ k * x + 1 * x + (3 : ℚ) ^ k * x ^ 2 := by ring
      _ ≤ 1 + (3 : ℚ) ^ k * x + (3 : ℚ) ^ k * x + (3 : ℚ) ^ k * x := by linarith
      _ = 1 + (3 : ℚ) ^ (k + 1) * x := by rw [pow_succ]; ring

lemma prod_ge_one {S : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ p ∈ S, 0 < f p) :
    (1 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (f p : ℚ)) := by
  apply Finset.one_le_prod
  intro p hp
  have hpos : (0 : ℚ) < (f p : ℚ) := Nat.cast_pos.mpr (hf p hp)
  have hdiv : (0 : ℚ) ≤ 1 / (f p : ℚ) := by positivity
  linarith

def minUpTo (g : ℕ → ℚ) (base : ℚ) : ℕ → ℚ
  | 0 => base
  | m + 1 => min (minUpTo g base m) (g m)

lemma minUpTo_pos {g : ℕ → ℚ} {base : ℚ} (hb : 0 < base) (hg : ∀ m, 0 < g m) :
    ∀ M : ℕ, 0 < minUpTo g base M
  | 0 => hb
  | m + 1 => lt_min (minUpTo_pos hb hg m) (hg m)

lemma minUpTo_le_base (g : ℕ → ℚ) (base : ℚ) : ∀ M : ℕ, minUpTo g base M ≤ base
  | 0 => le_rfl
  | m + 1 => (min_le_left _ _).trans (minUpTo_le_base g base m)

lemma minUpTo_le_at (g : ℕ → ℚ) (base : ℚ) : ∀ {M m : ℕ}, m < M → minUpTo g base M ≤ g m
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | M + 1, m, hm => by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hlt
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (minUpTo_le_at g base hlt)

lemma gap_exists : ∀ (K : ℕ) (q : ℚ), ∃ ε : ℚ, 0 < ε ∧
    ∀ (S : Finset ℕ) (f : ℕ → ℕ), S.card ≤ K → (∀ p ∈ S, 0 < f p) →
      (∏ p ∈ S, (1 + 1 / (f p : ℚ))) < q →
      (∏ p ∈ S, (1 + 1 / (f p : ℚ))) + ε ≤ q
  | 0, q => by
    by_cases hq : 1 < q
    · refine ⟨(q - 1) / 2, by linarith, fun S f hS _ _ => ?_⟩
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS), Finset.prod_empty]
      linarith
    · refine ⟨1, zero_lt_one, fun S f _ hf hlt => ?_⟩
      exfalso
      have hge := prod_ge_one hf
      linarith
  | K + 1, q => by
    classical
    by_cases hq : 1 < q
    · let δ : ℚ := q - 1
      have hδ : 0 < δ := sub_pos.mpr hq
      let M : ℕ := Nat.ceil ((3 : ℚ) ^ (K + 1) * 2 / δ) + 1
      have hM_pos : 0 < M := Nat.succ_pos _
      have hMr_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM_pos
      have hM_ge : (3 : ℚ) ^ (K + 1) * 2 / δ ≤ (M : ℚ) := by
        calc (3 : ℚ) ^ (K + 1) * 2 / δ
            ≤ (Nat.ceil ((3 : ℚ) ^ (K + 1) * 2 / δ) : ℚ) := Nat.le_ceil _
          _ ≤ (M : ℚ) := by dsimp [M]; push_cast; linarith
      have hsmall_gap : (3 : ℚ) ^ (K + 1) * (1 / (M : ℚ)) ≤ δ / 2 := by
        rw [mul_one_div, div_le_iff₀ hMr_pos]
        have h1 := (div_le_iff₀ hδ).mp hM_ge
        linarith
      choose g hg_pos hg_bound using fun m : ℕ => gap_exists K (q / (1 + 1 / (m : ℚ)))
      let ε : ℚ := minUpTo g (δ / 2) M
      refine ⟨ε, minUpTo_pos (by positivity) hg_pos M, fun S f hS hf hlt => ?_⟩
      by_cases hall : ∀ p ∈ S, M ≤ f p
      · have hterm : ∀ p ∈ S, 1 + 1 / (f p : ℚ) ≤ 1 + 1 / (M : ℚ) := by
          intro p hp
          have hfp : (M : ℚ) ≤ (f p : ℚ) := Nat.cast_le.mpr (hall p hp)
          linarith [one_div_le_one_div_of_le hMr_pos hfp]
        have h1M_ge1 : (1 : ℚ) ≤ 1 + 1 / (M : ℚ) := by
          have : (0 : ℚ) ≤ 1 / (M : ℚ) := by positivity
          linarith
        have h1M_le1 : 1 / (M : ℚ) ≤ 1 := by
          rw [div_le_iff₀ hMr_pos, one_mul]
          exact_mod_cast hM_pos
        have hprod_le : (∏ p ∈ S, (1 + 1 / (f p : ℚ))) ≤ 1 + δ / 2 := by
          calc (∏ p ∈ S, (1 + 1 / (f p : ℚ)))
              ≤ ∏ _p ∈ S, (1 + 1 / (M : ℚ)) := Finset.prod_le_prod (fun p hp => by positivity) hterm
            _ = (1 + 1 / (M : ℚ)) ^ S.card := by simp
            _ ≤ (1 + 1 / (M : ℚ)) ^ (K + 1) := pow_le_pow_right₀ h1M_ge1 hS
            _ ≤ 1 + (3 : ℚ) ^ (K + 1) * (1 / (M : ℚ)) := one_add_pow_le (K + 1) (by positivity) h1M_le1
            _ ≤ 1 + δ / 2 := by linarith
        have hε_le : ε ≤ δ / 2 := minUpTo_le_base g (δ / 2) M
        dsimp [δ] at hprod_le hε_le
        linarith
      · obtain ⟨p₀, hp₀, hltM⟩ : ∃ p₀ ∈ S, f p₀ < M := by
          by_contra hno
          apply hall
          intro p hp
          by_contra hlt'
          exact hno ⟨p, hp, Nat.lt_of_not_ge hlt'⟩
        let m := f p₀
        have hm_pos : 0 < m := hf p₀ hp₀
        have hc_ge1 : (1 : ℚ) ≤ 1 + 1 / (m : ℚ) := by
          have : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
          linarith
        have hc_pos : (0 : ℚ) < 1 + 1 / (m : ℚ) := lt_of_lt_of_le zero_lt_one hc_ge1
        let S' := S.erase p₀
        have hS'_card : S'.card ≤ K := by
          dsimp [S']
          rw [Finset.card_erase_of_mem hp₀]
          have hpos_card : 1 ≤ S.card := Finset.card_pos.mpr ⟨p₀, hp₀⟩
          omega
        have hf' : ∀ p ∈ S', 0 < f p := fun p hp => hf p (Finset.mem_of_mem_erase hp)
        have hsplit : (∏ p ∈ S', (1 + 1 / (f p : ℚ))) * (1 + 1 / (m : ℚ)) =
            ∏ p ∈ S, (1 + 1 / (f p : ℚ)) := Finset.prod_erase_mul S _ hp₀
        have hlt' : (∏ p ∈ S', (1 + 1 / (f p : ℚ))) < q / (1 + 1 / (m : ℚ)) := by
          rw [lt_div_iff₀ hc_pos]
          linarith
        have hih := hg_bound m S' f hS'_card hf' hlt'
        have hmul := mul_le_mul_of_nonneg_right hih hc_pos.le
        rw [add_mul, div_mul_cancel₀ q hc_pos.ne', hsplit] at hmul
        have hgm : g m ≤ g m * (1 + 1 / (m : ℚ)) := le_mul_of_one_le_right (hg_pos m).le hc_ge1
        have hε_gm : ε ≤ g m := minUpTo_le_at g (δ / 2) hltM
        linarith
    · refine ⟨1, zero_lt_one, fun S f _ hf hlt => ?_⟩
      exfalso
      have hge := prod_ge_one hf
      linarith

end E1052W46042

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1.H2 := by
  intro K
  obtain ⟨ε, hε_pos, hε⟩ := E1052W46042.gap_exists K 2
  let D : ℕ := Nat.ceil (2 / ε)
  refine ⟨D, fun S f hS hf hw => ?_⟩
  have hgap := hε S f hS hf hw
  have hD_pos : (0 : ℚ) < (D : ℚ) + 1 := by positivity
  have hD_ge : 2 / ε ≤ (D : ℚ) + 1 := by
    calc 2 / ε ≤ (Nat.ceil (2 / ε) : ℚ) := Nat.le_ceil _
      _ ≤ (D : ℚ) + 1 := by dsimp [D]; linarith
  have hdiv_le : 2 / ((D : ℚ) + 1) ≤ ε := by
    rw [div_le_iff₀ hD_pos]
    have h1 := (div_le_iff₀ hε_pos).mp hD_ge
    linarith
  have hw_nonneg : (0 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (f p : ℚ)) :=
    le_trans zero_le_one (E1052W46042.prod_ge_one hf)
  have hmul_le : (∏ p ∈ S, (1 + 1 / (f p : ℚ))) * (1 / ((D : ℚ) + 1)) ≤ ε := by
    calc (∏ p ∈ S, (1 + 1 / (f p : ℚ))) * (1 / ((D : ℚ) + 1))
        ≤ 2 * (1 / ((D : ℚ) + 1)) := mul_le_mul_of_nonneg_right hw.le (by positivity)
      _ = 2 / ((D : ℚ) + 1) := by ring
      _ ≤ ε := hdiv_le
  calc (∏ p ∈ S, (1 + 1 / (f p : ℚ))) * (1 + 1 / ((D : ℚ) + 1))
      = (∏ p ∈ S, (1 + 1 / (f p : ℚ))) + (∏ p ∈ S, (1 + 1 / (f p : ℚ))) * (1 / ((D : ℚ) + 1)) := by ring
    _ ≤ (∏ p ∈ S, (1 + 1 / (f p : ℚ))) + ε := by linarith
    _ ≤ 2 := hgap
