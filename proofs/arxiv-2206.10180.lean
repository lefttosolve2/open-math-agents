import OMAStatements.S_arxiv_2206_10180
import Mathlib

open OMA.S_arxiv_2206_10180 Real Filter Topology

namespace OMA.P_arxiv_2206_10180

lemma Gamma_contAt {s : ℝ} (hs : 0 < s) : ContinuousAt Gamma s := by
  refine (Real.differentiableAt_Gamma fun m => ?_).continuousAt
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith

noncomputable def f (x : ℝ) : ℝ := Gamma (2 * x) ^ 2 / (Gamma x * Gamma (3 * x))

noncomputable def h (j : ℕ) (z : ℝ) : ℝ := (z + j) * (3 * z + j) / (2 * z + j) ^ 2

lemma f_pos {x : ℝ} (hx : 0 < x) : 0 < f x := by
  unfold f
  have := Gamma_pos_of_pos (by linarith : (0:ℝ) < 2 * x)
  have := Gamma_pos_of_pos hx
  have := Gamma_pos_of_pos (by linarith : (0:ℝ) < 3 * x)
  positivity

lemma seq_eq {z : ℝ} (hz : 0 < z) {n : ℕ} (hn : 1 ≤ n) :
    GammaSeq (2 * z) n ^ 2 / (GammaSeq z n * GammaSeq (3 * z) n) =
      ∏ j ∈ Finset.range (n + 1), h j z := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hpow : (n:ℝ) ^ (2 * z) * (n:ℝ) ^ (2 * z) = (n:ℝ) ^ z * (n:ℝ) ^ (3 * z) := by
    rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]; ring_nf
  have hA : ∀ j ∈ Finset.range (n + 1), (0:ℝ) < 2 * z + j := fun j _ => by positivity
  have hB : ∀ j ∈ Finset.range (n + 1), (0:ℝ) < z + j := fun j _ => by positivity
  have hC : ∀ j ∈ Finset.range (n + 1), (0:ℝ) < 3 * z + j := fun j _ => by positivity
  have pA := Finset.prod_pos hA
  have pB := Finset.prod_pos hB
  have pC := Finset.prod_pos hC
  have hf : (0:ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hr1 : (0:ℝ) < (n:ℝ) ^ z := Real.rpow_pos_of_pos hnpos _
  have hr3 : (0:ℝ) < (n:ℝ) ^ (3 * z) := Real.rpow_pos_of_pos hnpos _
  unfold h GammaSeq
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
  field_simp
  rw [show ((n:ℝ) ^ (2 * z)) ^ 2 = (n:ℝ) ^ (2 * z) * (n:ℝ) ^ (2 * z) by ring, hpow]
  ring_nf

lemma tendsto_seq {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ => GammaSeq (2 * z) n ^ 2 / (GammaSeq z n * GammaSeq (3 * z) n))
      atTop (𝓝 (f z)) := by
  have h1 := GammaSeq_tendsto_Gamma (2 * z)
  have h2 := GammaSeq_tendsto_Gamma z
  have h3 := GammaSeq_tendsto_Gamma (3 * z)
  have hne : Gamma z * Gamma (3 * z) ≠ 0 :=
    (mul_pos (Gamma_pos_of_pos hz) (Gamma_pos_of_pos (by linarith))).ne'
  exact (h1.pow 2).div (h2.mul h3) hne

lemma h_eq (j : ℕ) {z : ℝ} (hz : 0 < z) : h j z = 1 - (z / (2 * z + j)) ^ 2 := by
  have : (0:ℝ) < 2 * z + j := by positivity
  unfold h
  field_simp
  ring

lemma ratio_mono (j : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x / (2 * x + j) ≤ y / (2 * y + j) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h1 : (0:ℝ) < 2 * x + j := by positivity
  have h2 : (0:ℝ) < 2 * y + j := by positivity
  rw [div_le_div_iff₀ h1 h2]
  have : (0:ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

lemma h_anti (j : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : h j y ≤ h j x := by
  rw [h_eq j hx, h_eq j (lt_of_lt_of_le hx hxy)]
  have h0 : 0 ≤ x / (2 * x + j) := by positivity
  have := ratio_mono j hx hxy
  nlinarith

lemma h_pos (j : ℕ) {z : ℝ} (hz : 0 < z) : 0 < h j z := by
  unfold h; positivity

lemma h1_strict {x y : ℝ} (hx : 0 < x) (hxy : x < y) : h 1 y < h 1 x := by
  rw [h_eq 1 hx, h_eq 1 (hx.trans hxy)]
  have hy : 0 < y := hx.trans hxy
  have h1 : (0:ℝ) < 2 * x + (1:ℕ) := by positivity
  have h2 : (0:ℝ) < 2 * y + (1:ℕ) := by positivity
  have h0 : 0 ≤ x / (2 * x + (1:ℕ)) := by positivity
  have : x / (2 * x + (1:ℕ)) < y / (2 * y + (1:ℕ)) := by
    rw [div_lt_div_iff₀ h1 h2]; push_cast; nlinarith
  nlinarith

lemma f_strict_anti {x y : ℝ} (hx : 0 < x) (hxy : x < y) : f y < f x := by
  have hy : 0 < y := hx.trans hxy
  set c := h 1 y / h 1 x with hc
  have h1x := h_pos 1 hx
  have hc1 : c < 1 := by rw [hc, div_lt_one h1x]; exact h1_strict hx hxy
  have key : ∀ n : ℕ, 1 ≤ n →
      GammaSeq (2 * y) n ^ 2 / (GammaSeq y n * GammaSeq (3 * y) n) ≤
        c * (GammaSeq (2 * x) n ^ 2 / (GammaSeq x n * GammaSeq (3 * x) n)) := by
    intro n hn
    rw [seq_eq hy hn, seq_eq hx hn]
    have hmem : (1:ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ (fun j => h j x) hmem]
    have hle : ∏ j ∈ (Finset.range (n + 1)).erase 1, h j y ≤
        ∏ j ∈ (Finset.range (n + 1)).erase 1, h j x :=
      Finset.prod_le_prod (fun j _ => (h_pos j hy).le) (fun j _ => h_anti j hx hxy.le)
    rw [hc]
    field_simp
    nlinarith [h_pos 1 hy]
  have hlim : f y ≤ c * f x := by
    refine le_of_tendsto_of_tendsto (tendsto_seq hy) ((tendsto_seq hx).const_mul c) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn using key n hn
  have := f_pos hx
  nlinarith

lemma rho_eq_f {p : ℝ} (hp : p ≠ 0) : rho p = 4 * f (1 / p) - 3 := by
  unfold rho f
  rw [show 2 * (1 / p) = 2 / p by ring, show 3 * (1 / p) = 3 / p by ring]
  ring

lemma Gamma_three : Gamma 3 = 2 := by
  rw [show (3:ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
  norm_num

lemma rho_eq_shift {p : ℝ} (hp : 0 < p) :
    rho p = 3 * Gamma (1 + 2 / p) ^ 2 / (Gamma (1 + 1 / p) * Gamma (1 + 3 / p)) - 3 := by
  have e : ∀ a : ℝ, 0 < a → Gamma (1 + a / p) = a / p * Gamma (a / p) := fun a ha => by
    rw [add_comm, Real.Gamma_add_one (by positivity)]
  rw [e 2 (by norm_num), e 1 (by norm_num), e 3 (by norm_num)]
  have g1 := Gamma_pos_of_pos (by positivity : (0:ℝ) < 1 / p)
  have g3 := Gamma_pos_of_pos (by positivity : (0:ℝ) < 3 / p)
  unfold rho
  field_simp
  ring

end OMA.P_arxiv_2206_10180

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_10180.main := by
  refine ⟨?_, ?_, ?_⟩
  · have hc : ContinuousAt rho 1 := by
      have hd : ∀ a : ℝ, 0 < a → ContinuousAt (fun p : ℝ => Gamma (a / p)) 1 := by
        intro a ha
        refine ContinuousAt.comp (g := Gamma) ?_ ?_
        · exact OMA.P_arxiv_2206_10180.Gamma_contAt (by simpa using ha)
        · exact continuousAt_const.div continuousAt_id one_ne_zero
      have hne : Gamma (1 / 1) * Gamma (3 / 1) ≠ 0 := by
        rw [div_one, div_one, Real.Gamma_one, OMA.P_arxiv_2206_10180.Gamma_three]; norm_num
      exact (((continuousAt_const.mul ((hd 2 two_pos).pow 2)).div
        ((hd 1 one_pos).mul (hd 3 (by norm_num))) hne).sub continuousAt_const)
    have hv : rho 1 = -1 := by
      unfold rho
      rw [div_one, div_one, div_one, Real.Gamma_two, Real.Gamma_one, OMA.P_arxiv_2206_10180.Gamma_three]
      norm_num
    rw [← hv]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  · have hg : ∀ a : ℝ, Tendsto (fun p : ℝ => Gamma (1 + a / p)) atTop (𝓝 1) := by
      intro a
      have h1 : Tendsto (fun p : ℝ => 1 + a / p) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := a)).div_atTop (tendsto_id (α := ℝ)))
      have := (OMA.P_arxiv_2206_10180.Gamma_contAt one_pos).tendsto.comp h1
      rwa [Real.Gamma_one] at this
    have hlim : Tendsto (fun p : ℝ =>
        3 * Gamma (1 + 2 / p) ^ 2 / (Gamma (1 + 1 / p) * Gamma (1 + 3 / p)) - 3) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := (3:ℝ))).mul ((hg 2).pow 2)).div
        ((hg 1).mul (hg 3)) (by norm_num)
      simpa using this.sub (tendsto_const_nhds (x := (3:ℝ)))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with p hp
    exact (OMA.P_arxiv_2206_10180.rho_eq_shift hp).symm
  · intro p hp q hq hpq
    have hp0 : (0:ℝ) < p := lt_of_lt_of_le one_pos hp
    have hq0 : (0:ℝ) < q := hp0.trans hpq
    rw [OMA.P_arxiv_2206_10180.rho_eq_f hp0.ne', OMA.P_arxiv_2206_10180.rho_eq_f hq0.ne']
    have : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp0 hpq
    have := OMA.P_arxiv_2206_10180.f_strict_anti (by positivity) this
    linarith
