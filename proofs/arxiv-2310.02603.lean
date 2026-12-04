import OMAStatements.S_arxiv_2310_02603
import Mathlib

namespace OMA.S_arxiv_2310_02603

lemma pa_step (m : ℕ) (δ : ℝ) (k : ℕ) (hk : 0 < (k : ℝ) + δ)
    (hb : 0 < (k : ℝ) + 3 + δ + δ / m) :
    p m δ (k + 1) * ((k : ℝ) + 3 + δ + δ / m) = ((k : ℝ) + δ) * p m δ k := by
  unfold p
  push_cast
  rw [show (k : ℝ) + 1 + δ = ((k : ℝ) + δ) + 1 by ring,
    show (k : ℝ) + 1 + 3 + δ + δ / m = ((k : ℝ) + 3 + δ + δ / m) + 1 by ring,
    Real.Gamma_add_one hk.ne', Real.Gamma_add_one hb.ne']
  have h1 := Real.Gamma_pos_of_pos hb
  field_simp

lemma pa_pos (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : -(m : ℝ) < δ) (k : ℕ) (hk : m ≤ k) : 0 < p m δ k := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hdm : -1 < δ / m := by rw [lt_div_iff₀ hm0]; linarith
  have hkm : (m : ℝ) ≤ k := by exact_mod_cast hk
  unfold p
  have a1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < k + δ by linarith)
  have a2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m + 2 + δ + δ / m by linarith)
  have a3 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m + δ by linarith)
  have a4 := Real.Gamma_pos_of_pos (show (0 : ℝ) < k + 3 + δ + δ / m by linarith)
  have : 0 < 2 + δ / m := by linarith
  positivity

theorem pa_main : ∀ m : ℕ, 1 ≤ m → ∀ δ : ℝ, -(m : ℝ) < δ →
    p m δ m = (2 + δ / m) / (m + δ + 2 + δ / m) ∧
    (∀ k : ℕ, m < k →
      p m δ k = ((k : ℝ) - 1 + δ) / (2 + δ / m) * p m δ (k - 1) -
        ((k : ℝ) + δ) / (2 + δ / m) * p m δ k) ∧
    HasSum (fun j : ℕ => p m δ (m + j)) 1 := by
  intro m hm δ hδ
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hdm : -1 < δ / m := by rw [lt_div_iff₀ hm0]; linarith
  set c := 2 + δ / m with hc
  have hc1 : 1 < c := by rw [hc]; linarith
  have hstep : ∀ j : ℕ, p m δ (m + j + 1) * (((m + j : ℕ) : ℝ) + 1 + δ + c) =
      (((m + j : ℕ) : ℝ) + δ) * p m δ (m + j) := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have := pa_step m δ (m + j) (by push_cast; linarith) (by push_cast; linarith)
    rw [show ((m + j : ℕ) : ℝ) + 3 + δ + δ / m = ((m + j : ℕ) : ℝ) + 1 + δ + c by rw [hc]; ring] at this
    exact this
  have hpm : p m δ m = c / (m + δ + c) := by
    unfold p
    rw [show (m : ℝ) + 3 + δ + δ / m = ((m : ℝ) + 2 + δ + δ / m) + 1 by ring,
      Real.Gamma_add_one (by linarith)]
    have a2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m + 2 + δ + δ / m by linarith)
    have a3 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m + δ by linarith)
    have hden : (0 : ℝ) < m + 2 + δ + δ / m := by linarith
    generalize Real.Gamma (m + 2 + δ + δ / m) = G2 at a2 ⊢
    generalize Real.Gamma (m + δ) = G3 at a3 ⊢
    rw [show (m : ℝ) + 2 + δ + δ / m = m + δ + c by rw [hc]; ring]
    have hmc : (0 : ℝ) < m + δ + c := by linarith
    field_simp
    rw [hc]; field_simp
  refine ⟨by rw [hpm, hc]; ring_nf, ?_, ?_⟩
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = m + j + 1 := ⟨k - m - 1, by omega⟩
    have h := hstep j
    rw [show m + j + 1 - 1 = m + j by omega]
    push_cast at h ⊢
    field_simp
    linear_combination h
  · set q : ℕ → ℝ := fun j => (((m + j : ℕ) : ℝ) + δ) * p m δ (m + j) with hq
    have hpos : ∀ j, 0 < p m δ (m + j) := fun j => pa_pos m hm δ hδ (m + j) (by omega)
    have hmj : ∀ j : ℕ, (0 : ℝ) < ((m + j : ℕ) : ℝ) + δ := by
      intro j; push_cast; have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
    have hq0 : ∀ j, 0 < q j := fun j => mul_pos (hmj j) (hpos j)
    have hqs : ∀ j, c * p m δ (m + (j + 1)) = q j - q (j + 1) := by
      intro j
      have h := hstep j
      simp only [hq]
      rw [show m + (j + 1) = m + j + 1 by ring]
      push_cast at h ⊢
      linear_combination h
    have hS : ∀ N, ∑ j ∈ Finset.range (N + 1), p m δ (m + j) = 1 - q N / c := by
      intro N
      induction N with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, add_zero, hq]
        rw [hpm]
        have hmc : (0 : ℝ) < m + δ + c := by linarith
        push_cast
        field_simp
        ring
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have := hqs N
        field_simp
        linarith
    have hanti : Antitone q := by
      apply antitone_nat_of_succ_le
      intro j
      have := hqs j
      have := hpos (j + 1)
      nlinarith
    have hbdd : BddBelow (Set.range q) := ⟨0, by rintro _ ⟨j, rfl⟩; exact (hq0 j).le⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    set Lq := ⨅ j, q j with hLq
    have hL0 : 0 ≤ Lq := le_ciInf (fun j => (hq0 j).le)
    have hLz : Lq = 0 := by
      by_contra hne
      have hLp : 0 < Lq := lt_of_le_of_ne hL0 (Ne.symm hne)
      have hsum : Summable (fun j => p m δ (m + j)) := by
        apply summable_of_sum_range_le (c := 1) (fun j => (hpos j).le)
        intro N
        rcases N with _ | N
        · simp
        · rw [hS N]
          have := hq0 N
          have : 0 < q N / c := by positivity
          linarith
      obtain ⟨K, hK⟩ : ∃ K : ℕ, (m : ℝ) + δ ≤ K := ⟨m + ⌈δ⌉₊, by push_cast; linarith [Nat.le_ceil δ]⟩
      have hle : ∀ j : ℕ, Lq * (1 / ((j + K : ℕ) : ℝ)) ≤ p m δ (m + j) := by
        intro j
        have hqj : Lq ≤ q j := ciInf_le hbdd j
        have hjK : (0 : ℝ) < ((j + K : ℕ) : ℝ) := by
          push_cast; have := hmj j; push_cast at this
          have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
        have hden : ((m + j : ℕ) : ℝ) + δ ≤ ((j + K : ℕ) : ℝ) := by push_cast; linarith
        have : p m δ (m + j) = q j / (((m + j : ℕ) : ℝ) + δ) := by
          rw [eq_div_iff (hmj j).ne']; simp only [hq]; ring
        rw [this, mul_one_div]
        calc Lq / ((j + K : ℕ) : ℝ) ≤ q j / ((j + K : ℕ) : ℝ) := by gcongr
          _ ≤ q j / (((m + j : ℕ) : ℝ) + δ) := by
            apply div_le_div_of_nonneg_left (hq0 j).le (hmj j) hden
      have hs2 : Summable (fun j : ℕ => Lq * (1 / ((j + K : ℕ) : ℝ))) :=
        Summable.of_nonneg_of_le (fun j => by positivity) hle hsum
      have hs3 : Summable (fun j : ℕ => (1 / ((j + K : ℕ) : ℝ))) := by
        refine (hs2.mul_left (1 / Lq)).congr (fun j => ?_)
        field_simp
      have := (summable_nat_add_iff K (f := fun n : ℕ => 1 / (n : ℝ))).1 hs3
      exact Real.not_summable_one_div_natCast this
    rw [hLz] at hlim
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => (hpos j).le)]
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have : Filter.Tendsto (fun N => 1 - q N / c) Filter.atTop (nhds (1 - 0 / c)) :=
      tendsto_const_nhds.sub (hlim.div_const c)
    rw [zero_div, sub_zero] at this
    refine this.congr (fun N => (hS N).symm)

end OMA.S_arxiv_2310_02603

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_02603.main := by
  exact OMA.S_arxiv_2310_02603.pa_main
