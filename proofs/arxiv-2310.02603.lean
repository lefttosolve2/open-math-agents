import OMAStatements.S_arxiv_2310_02603
import Mathlib

open OMA.S_arxiv_2310_02603

namespace OMA.P_arxiv_2310_02603

/-- auxiliary ratio q_k = Γ(k+δ)/Γ(k+2+δ+δ/m). -/
noncomputable def q (m : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (k + δ) / Real.Gamma (k + 2 + δ + δ / m)

lemma dm_gt (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : -(m : ℝ) < δ) : -1 < δ / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [lt_div_iff₀ hm']; linarith

lemma q_succ (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : -(m : ℝ) < δ) (k : ℕ) (hk : m ≤ k) :
    q m δ (k + 1) = q m δ k * ((k + δ) / (k + 2 + δ + δ / m)) := by
  have h1 := dm_gt m hm δ hδ
  have hk' : (m : ℝ) ≤ k := by exact_mod_cast hk
  have ha : (k : ℝ) + δ ≠ 0 := by linarith
  have hb : (k : ℝ) + 2 + δ + δ / m ≠ 0 := by linarith
  unfold q
  push_cast
  rw [show (k : ℝ) + 1 + δ = (k + δ) + 1 by ring, Real.Gamma_add_one ha,
    show (k : ℝ) + 1 + 2 + δ + δ / m = (k + 2 + δ + δ / m) + 1 by ring, Real.Gamma_add_one hb]
  have hG : Real.Gamma ((k : ℝ) + 2 + δ + δ / m) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp

lemma q_pos (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : -(m : ℝ) < δ) (k : ℕ) (hk : m ≤ k) :
    0 < q m δ k := by
  have h1 := dm_gt m hm δ hδ
  have hk' : (m : ℝ) ≤ k := by exact_mod_cast hk
  unfold q
  exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))

lemma p_tele (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : -(m : ℝ) < δ) (k : ℕ) (hk : m ≤ k) :
    p m δ k = (q m δ k - q m δ (k + 1)) / q m δ m := by
  have h1 := dm_gt m hm δ hδ
  have hk' : (m : ℝ) ≤ k := by exact_mod_cast hk
  have hb : (k : ℝ) + 2 + δ + δ / m ≠ 0 := by linarith
  rw [q_succ m hm δ hδ k hk]
  unfold p q
  rw [show (k : ℝ) + 3 + δ + δ / m = (k + 2 + δ + δ / m) + 1 by ring, Real.Gamma_add_one hb]
  have hG : Real.Gamma ((k : ℝ) + 2 + δ + δ / m) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((m : ℝ) + δ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Real.Gamma ((m : ℝ) + 2 + δ + δ / m) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG4 : Real.Gamma ((k : ℝ) + δ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  generalize Real.Gamma ((k : ℝ) + 2 + δ + δ / m) = A at *
  generalize Real.Gamma ((m : ℝ) + δ) = B at *
  generalize Real.Gamma ((m : ℝ) + 2 + δ + δ / m) = C at *
  generalize Real.Gamma ((k : ℝ) + δ) = D at *
  generalize δ / (m : ℝ) = b at *
  field_simp
  ring

lemma q_bound (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : -(m : ℝ) < δ) (n : ℕ) :
    q m δ (m + n) * (m + δ + n) ≤ q m δ m * (m + δ) := by
  have h1 := dm_gt m hm δ hδ
  induction n with
  | zero => simp
  | succ n ih =>
    have hk' : (m : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m n
    rw [show m + (n + 1) = (m + n) + 1 by ring, q_succ m hm δ hδ (m + n) (Nat.le_add_right m n)]
    have hq := q_pos m hm δ hδ (m + n) (Nat.le_add_right m n)
    push_cast at hk' ⊢
    have hpos : (0 : ℝ) < m + n + 2 + δ + δ / m := by linarith
    have hfac : ((m : ℝ) + n + δ) / (m + n + 2 + δ + δ / m) * (m + δ + (n + 1)) ≤ m + δ + n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      have : (0 : ℝ) ≤ m + n + δ := by linarith
      nlinarith
    calc q m δ (m + n) * ((m + n + δ) / (m + n + 2 + δ + δ / m)) * (m + δ + (n + 1))
        = q m δ (m + n) * (((m + n + δ) / (m + n + 2 + δ + δ / m)) * (m + δ + (n + 1))) := by ring
      _ ≤ q m δ (m + n) * (m + δ + n) := mul_le_mul_of_nonneg_left hfac hq.le
      _ ≤ q m δ m * (m + δ) := ih

end OMA.P_arxiv_2310_02603

open OMA.P_arxiv_2310_02603 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_02603.main := by
  intro m hm δ hδ
  have h1 := dm_gt m hm δ hδ
  have hm0 : (0 : ℝ) < m + δ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hb : (m : ℝ) + 2 + δ + δ / m ≠ 0 := by linarith
    unfold p
    rw [show (m : ℝ) + 3 + δ + δ / m = (m + 2 + δ + δ / m) + 1 by ring, Real.Gamma_add_one hb]
    have hG2 : Real.Gamma ((m : ℝ) + δ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG3 : Real.Gamma ((m : ℝ) + 2 + δ + δ / m) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hd : (m : ℝ) + δ + 2 + δ / m ≠ 0 := by linarith
    generalize Real.Gamma ((m : ℝ) + δ) = B at *
    generalize Real.Gamma ((m : ℝ) + 2 + δ + δ / m) = C at *
    generalize δ / (m : ℝ) = b at *
    field_simp
    ring
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : m ≤ j := by omega
    have hj' : (m : ℝ) ≤ j := by exact_mod_cast hj
    rw [Nat.add_sub_cancel, p_tele m hm δ hδ j hj, p_tele m hm δ hδ (j + 1) (by omega),
      q_succ m hm δ hδ (j + 1) (by omega), q_succ m hm δ hδ j hj]
    have hqm := (q_pos m hm δ hδ m le_rfl).ne'
    push_cast
    have h2 : (2 : ℝ) + δ / m ≠ 0 := by linarith
    have h3 : (j : ℝ) + 2 + δ + δ / m ≠ 0 := by linarith
    have h4 : (j : ℝ) + 1 + 2 + δ + δ / m ≠ 0 := by linarith
    generalize q m δ m = Q at *
    generalize q m δ j = R at *
    generalize δ / (m : ℝ) = b at *
    field_simp
    ring
  · have hqm := q_pos m hm δ hδ m le_rfl
    have hnn : ∀ j, 0 ≤ p m δ (m + j) := by
      intro j
      unfold p
      have hk' : (m : ℝ) ≤ ((m + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m j
      apply div_nonneg
      · apply mul_nonneg (by linarith)
        exact mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (Real.Gamma_pos_of_pos (by linarith)).le
      · exact mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (Real.Gamma_pos_of_pos (by linarith)).le
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    have hsum : ∀ n, ∑ i ∈ Finset.range n, p m δ (m + i) = 1 - q m δ (m + n) / q m δ m := by
      intro n
      rw [Finset.sum_congr rfl (fun i _ => p_tele m hm δ hδ (m + i) (Nat.le_add_right m i)),
        ← Finset.sum_div]
      simp only [add_assoc]
      rw [Finset.sum_range_sub' (fun i => q m δ (m + i)) n]
      simp only [add_zero]
      field_simp
    simp_rw [hsum]
    have hlim : Filter.Tendsto (fun n : ℕ => q m δ (m + n)) Filter.atTop (nhds 0) := by
      have hden : Filter.Tendsto (fun n : ℕ => ((m : ℝ) + δ) + (n : ℝ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
      have h0 := (tendsto_const_nhds (x := q m δ m * (m + δ))).div_atTop hden
      refine squeeze_zero (fun n => (q_pos m hm δ hδ (m + n) (Nat.le_add_right m n)).le) ?_ h0
      intro n
      have hpos : (0 : ℝ) < m + δ + n := by positivity
      rw [le_div_iff₀ hpos]
      exact q_bound m hm δ hδ n
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim.div_const (q m δ m))
    simpa using this
