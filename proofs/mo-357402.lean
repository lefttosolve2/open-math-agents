import OMAStatements.S_mo_357402
import Mathlib
open Set Polynomial Filter Topology

namespace X357402

lemma piece {a b l r : ℝ} {f : ℝ → ℝ} {P : ℝ[X]} (hab : a < b) (hlr : l < r) (hl : a ≤ l)
    (hr : r ≤ b) (hf : ContDiffOn ℝ 2 f (Icc a b)) (hP : ∀ t ∈ Icc l r, f t = P.eval t) :
    ∀ t ∈ Icc l r, derivWithin f (Icc a b) t = (derivative P).eval t ∧
      iteratedDerivWithin 2 f (Icc a b) t = (derivative (derivative P)).eval t := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hD1 : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
    hf.continuousOn_derivWithin hU (by norm_num)
  have hD2 : ContinuousOn (iteratedDerivWithin 2 f (Icc a b)) (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin (by norm_num) hU
  have hsub : Icc l r ⊆ Icc a b := Icc_subset_Icc hl hr
  have h1 : ∀ s ∈ Ioo l r, derivWithin f (Icc a b) s = (derivative P).eval s := by
    intro s hs
    have hn : Icc a b ∈ 𝓝 s := Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
    rw [derivWithin_of_mem_nhds hn]
    have : f =ᶠ[𝓝 s] fun t => P.eval t := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht using hP t (Ioo_subset_Icc_self ht)
    rw [this.deriv_eq, Polynomial.deriv]
  have h2 : ∀ s ∈ Ioo l r, iteratedDerivWithin 2 f (Icc a b) s =
      (derivative (derivative P)).eval s := by
    intro s hs
    have hn : Icc a b ∈ 𝓝 s := Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_of_mem_nhds hn]
    have : derivWithin f (Icc a b) =ᶠ[𝓝 s] fun t => (derivative P).eval t := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht using h1 t ht
    rw [this.deriv_eq, Polynomial.deriv]
  have hcl : Icc l r ⊆ closure (Ioo l r) := by rw [closure_Ioo hlr.ne]
  intro t ht
  constructor
  · exact Set.EqOn.of_subset_closure h1 (hD1.mono hsub) (Polynomial.continuousOn _)
      Ioo_subset_Icc_self hcl ht
  · exact Set.EqOn.of_subset_closure h2 (hD2.mono hsub) (Polynomial.continuousOn _)
      Ioo_subset_Icc_self hcl ht

lemma cubic_eval (P : ℝ[X]) (h : P.natDegree ≤ 3) (t : ℝ) :
    P.eval t = P.coeff 0 + P.coeff 1 * t + P.coeff 2 * t ^ 2 + P.coeff 3 * t ^ 3 := by
  rw [eval_eq_sum_range' (n := 4) (by omega)]
  simp [Finset.sum_range_succ]

lemma cubic_d1 (P : ℝ[X]) (h : P.natDegree ≤ 3) (t : ℝ) :
    (derivative P).eval t = P.coeff 1 + 2 * P.coeff 2 * t + 3 * P.coeff 3 * t ^ 2 := by
  have h4 : P.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [eval_eq_sum_range' (n := 4) (lt_of_le_of_lt (natDegree_derivative_le P) (by omega))]
  simp [Finset.sum_range_succ, coeff_derivative, h4]
  ring

lemma cubic_d2 (P : ℝ[X]) (h : P.natDegree ≤ 3) (t : ℝ) :
    (derivative (derivative P)).eval t = 2 * P.coeff 2 + 6 * P.coeff 3 * t := by
  have h4 : P.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h5 : P.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [eval_eq_sum_range' (n := 4) (lt_of_le_of_lt (natDegree_derivative_le _)
    (lt_of_le_of_lt (Nat.sub_le_sub_right (natDegree_derivative_le P) 1) (by omega)))]
  simp [Finset.sum_range_succ, coeff_derivative, h4, h5]
  ring


lemma piece_fact {a b l r vl vr : ℝ} {f : ℝ → ℝ} {P : ℝ[X]} (hab : a < b) (hlr : l < r)
    (hl : a ≤ l) (hr : r ≤ b) (hf : ContDiffOn ℝ 2 f (Icc a b)) (hdeg : P.natDegree ≤ 3)
    (hP : ∀ t ∈ Icc l r, f t = P.eval t) (hvl : f l = vl) (hvr : f r = vr) :
    derivWithin f (Icc a b) l = (vr - vl) / (r - l) - (r - l) *
        (2 * iteratedDerivWithin 2 f (Icc a b) l + iteratedDerivWithin 2 f (Icc a b) r) / 6 ∧
    derivWithin f (Icc a b) r = (vr - vl) / (r - l) + (r - l) *
        (iteratedDerivWithin 2 f (Icc a b) l + 2 * iteratedDerivWithin 2 f (Icc a b) r) / 6 ∧
    ∀ t ∈ Icc l r, |iteratedDerivWithin 2 f (Icc a b) t| ≤
      max |iteratedDerivWithin 2 f (Icc a b) l| |iteratedDerivWithin 2 f (Icc a b) r| := by
  have hpc := piece hab hlr hl hr hf hP
  have hlm : l ∈ Icc l r := ⟨le_rfl, hlr.le⟩
  have hrm : r ∈ Icc l r := ⟨hlr.le, le_rfl⟩
  obtain ⟨d1l, d2l⟩ := hpc l hlm
  obtain ⟨d1r, d2r⟩ := hpc r hrm
  have evl := hP l hlm
  have evr := hP r hrm
  rw [cubic_d1 P hdeg] at d1l d1r
  rw [cubic_d2 P hdeg] at d2l d2r
  rw [cubic_eval P hdeg] at evl evr
  have hne : r - l ≠ 0 := sub_ne_zero.mpr hlr.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [d1l, d2l, d2r, ← hvl, ← hvr, evl, evr]; field_simp; ring
  · rw [d1r, d2l, d2r, ← hvl, ← hvr, evl, evr]; field_simp; ring
  · intro t ht
    obtain ⟨_, d2t⟩ := hpc t ht
    rw [cubic_d2 P hdeg] at d2t
    set gl := iteratedDerivWithin 2 f (Icc a b) l
    set gr := iteratedDerivWithin 2 f (Icc a b) r
    set gt := iteratedDerivWithin 2 f (Icc a b) t
    have key : gt * (r - l) = (r - t) * gl + (t - l) * gr := by
      rw [d2t, d2l, d2r]; ring
    have hpos : 0 < r - l := sub_pos.mpr hlr
    have h1 : 0 ≤ r - t := sub_nonneg.mpr ht.2
    have h2 : 0 ≤ t - l := sub_nonneg.mpr ht.1
    have hb : |gt| * (r - l) ≤ max |gl| |gr| * (r - l) := by
      rw [← abs_of_pos hpos, ← abs_mul, key, abs_of_pos hpos]
      calc |(r - t) * gl + (t - l) * gr| ≤ |(r - t) * gl| + |(t - l) * gr| := abs_add_le _ _
        _ = (r - t) * |gl| + (t - l) * |gr| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
        _ ≤ (r - t) * max |gl| |gr| + (t - l) * max |gl| |gr| := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
        _ = max |gl| |gr| * (r - l) := by ring
    exact le_of_mul_le_mul_right hb hpos


lemma core (n : ℕ) (hn : 3 ≤ n) (X V M : ℕ → ℝ) (S : ℝ)
    (hXm : ∀ i, i + 1 < n → X i < X (i + 1)) (hM0 : M 0 = 0) (hM1 : M (n - 1) = 0)
    (node : ∀ j, j + 2 < n → (X (j + 1) - X j) * M j +
      2 * ((X (j + 1) - X j) + (X (j + 2) - X (j + 1))) * M (j + 1) +
      (X (j + 2) - X (j + 1)) * M (j + 2) =
      6 * ((V (j + 2) - V (j + 1)) / (X (j + 2) - X (j + 1)) - (V (j + 1) - V j) / (X (j + 1) - X j)))
    (hS : ∀ j, j + 2 < n →
      |(V (j + 2) - V (j + 1)) / (X (j + 2) - X (j + 1)) - (V (j + 1) - V j) / (X (j + 1) - X j)| /
        (X (j + 2) - X j) ≤ S) :
    ∀ k < n, |M k| ≤ 6 * S := by
  intro k hk
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.range n) (fun k => |M k|)
    ⟨0, by simp; omega⟩
  have h01 := hXm 0 (by omega)
  have h12 := hXm 1 (by omega)
  have Snn : 0 ≤ S := le_trans (div_nonneg (abs_nonneg _) (by norm_num at h01 h12 ⊢; linarith))
    (hS 0 (by omega))
  refine le_trans (hmax k (Finset.mem_range.mpr hk)) ?_
  rw [Finset.mem_range] at hm
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; rw [hM0]; simp; linarith
  by_cases hlast : m = n - 1
  · subst hlast; rw [hM1]; simp; linarith
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hj2 : j + 2 < n := by omega
  have a1 : |M j| ≤ |M (j + 1)| := hmax j (Finset.mem_range.mpr (by omega))
  have a2 : |M (j + 2)| ≤ |M (j + 1)| := hmax (j + 2) (Finset.mem_range.mpr hj2)
  have p1 : 0 < X (j + 1) - X j := sub_pos.mpr (hXm j (by omega))
  have p2 : 0 < X (j + 2) - X (j + 1) := sub_pos.mpr (hXm (j + 1) (by omega))
  have nd := node j hj2
  have sb := hS j hj2
  set h1 := X (j + 1) - X j with hh1
  set h2 := X (j + 2) - X (j + 1) with hh2
  set D := (V (j + 2) - V (j + 1)) / h2 - (V (j + 1) - V j) / h1 with hD
  have hsum : X (j + 2) - X j = h1 + h2 := by rw [hh1, hh2]; ring
  rw [hsum, div_le_iff₀ (by linarith)] at sb
  have b1 : h1 * M j ≤ h1 * |M j| := mul_le_mul_of_nonneg_left (le_abs_self _) p1.le
  have b2 : -(h1 * |M j|) ≤ h1 * M j := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) p1.le
  have b3 : h2 * M (j + 2) ≤ h2 * |M (j + 2)| := mul_le_mul_of_nonneg_left (le_abs_self _) p2.le
  have b4 : -(h2 * |M (j + 2)|) ≤ h2 * M (j + 2) := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) p2.le
  have c1 : h1 * |M j| ≤ h1 * |M (j + 1)| := mul_le_mul_of_nonneg_left a1 p1.le
  have c2 : h2 * |M (j + 2)| ≤ h2 * |M (j + 1)| := mul_le_mul_of_nonneg_left a2 p2.le
  have d1 := le_abs_self D
  have d2 := neg_abs_le D
  have key : (h1 + h2) * |M (j + 1)| ≤ 6 * |D| := by
    rcases abs_cases (M (j + 1)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
  have : (h1 + h2) * |M (j + 1)| ≤ (h1 + h2) * (6 * S) := by nlinarith
  show |M (j + 1)| ≤ 6 * S
  exact le_of_mul_le_mul_left this (by linarith)


end X357402

open X357402 in
theorem X357402.mainT :
    ∀ (n : ℕ) (hn : 3 ≤ n)
      (x v : Fin n → ℝ) (_hx : StrictMono x) (f : ℝ → ℝ),
      (∀ i : Fin n, f (x i) = v i) →
      ContDiffOn ℝ 2 f (Set.Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩)) →
      (∀ (i : ℕ) (hi : i + 1 < n),
        ∃ P : Polynomial ℝ, P.natDegree ≤ 3 ∧
          ∀ t ∈ Set.Icc (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩), f t = P.eval t) →
      iteratedDerivWithin 2 f (Set.Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩))
        (x ⟨0, by omega⟩) = 0 →
      iteratedDerivWithin 2 f (Set.Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩))
        (x ⟨n - 1, by omega⟩) = 0 →
      ∀ t ∈ Set.Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩),
        |iteratedDerivWithin 2 f (Set.Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩)) t| ≤
          6 * (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j : Fin (n - 2) =>
            |(v ⟨j.1 + 2, by omega⟩ - v ⟨j.1 + 1, by omega⟩) /
                (x ⟨j.1 + 2, by omega⟩ - x ⟨j.1 + 1, by omega⟩) -
              (v ⟨j.1 + 1, by omega⟩ - v ⟨j.1, by omega⟩) /
                (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩)| /
              (x ⟨j.1 + 2, by omega⟩ - x ⟨j.1, by omega⟩)) := by
  intro n hn x v hx f hv hf hP h0 h1 t ht
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, ∀ k (h : k < n), x ⟨k, h⟩ = X k :=
    ⟨fun k => if h : k < n then x ⟨k, h⟩ else 0, fun k h => by simp [h]⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, ∀ k (h : k < n), v ⟨k, h⟩ = V k :=
    ⟨fun k => if h : k < n then v ⟨k, h⟩ else 0, fun k h => by simp [h]⟩
  have hv' : ∀ k (h : k < n), f (X k) = V k := fun k h => by
    rw [← hX k h, ← hV k h]; exact hv _
  have hXlt : ∀ i j, i < j → j < n → X i < X j := by
    intro i j hij hj
    rw [← hX i (by omega), ← hX j hj]
    exact hx (Fin.mk_lt_mk.mpr hij)
  have hXle : ∀ i j, i ≤ j → j < n → X i ≤ X j := by
    intro i j hij hj
    rcases hij.lt_or_eq with h | h
    · exact (hXlt i j h hj).le
    · subst h; exact le_rfl
  simp only [hX, hV] at hf hP h0 h1 ht ⊢
  have hab : X 0 < X (n - 1) := hXlt 0 (n - 1) (by omega) (by omega)
  set I := Icc (X 0) (X (n - 1)) with hI
  set g := iteratedDerivWithin 2 f I with hg
  set D := derivWithin f I with hD
  have pf : ∀ i, i + 1 < n →
      D (X i) = (V (i + 1) - V i) / (X (i + 1) - X i) -
        (X (i + 1) - X i) * (2 * g (X i) + g (X (i + 1))) / 6 ∧
      D (X (i + 1)) = (V (i + 1) - V i) / (X (i + 1) - X i) +
        (X (i + 1) - X i) * (g (X i) + 2 * g (X (i + 1))) / 6 ∧
      ∀ t ∈ Icc (X i) (X (i + 1)), |g t| ≤ max |g (X i)| |g (X (i + 1))| := fun i hi => by
    obtain ⟨P, hdeg, hPP⟩ := hP i hi
    exact piece_fact hab (hXlt i (i + 1) (by omega) hi) (hXle 0 i (by omega) (by omega))
      (hXle (i + 1) (n - 1) (by omega) (by omega)) hf hdeg hPP (hv' i (by omega)) (hv' (i + 1) hi)
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ, ∀ k, g (X k) = M k := ⟨_, fun _ => rfl⟩
  simp only [hM] at pf h0 h1
  have node : ∀ j, j + 2 < n → (X (j + 1) - X j) * M j +
      2 * ((X (j + 1) - X j) + (X (j + 2) - X (j + 1))) * M (j + 1) +
      (X (j + 2) - X (j + 1)) * M (j + 2) =
      6 * ((V (j + 2) - V (j + 1)) / (X (j + 2) - X (j + 1)) -
        (V (j + 1) - V j) / (X (j + 1) - X j)) := by
    intro j hj
    have e1 := (pf j (by omega)).2.1
    have e2 := (pf (j + 1) (by omega)).1
    simp only [show j + 1 + 1 = j + 2 from rfl] at e2
    linear_combination 6 * (e2 - e1)
  -- locate t
  have hne : ((Finset.range (n - 1)).filter (fun k => X k ≤ t)).Nonempty :=
    ⟨0, by simp; exact ⟨by omega, ht.1⟩⟩
  set i := ((Finset.range (n - 1)).filter (fun k => X k ≤ t)).max' hne with hi
  have hmem := Finset.max'_mem _ hne
  rw [← hi, Finset.mem_filter, Finset.mem_range] at hmem
  have hti : t ∈ Icc (X i) (X (i + 1)) := by
    refine ⟨hmem.2, ?_⟩
    by_cases hl : i + 1 = n - 1
    · rw [hl]; exact ht.2
    · by_contra hc
      rw [not_le] at hc
      have : i + 1 ∈ (Finset.range (n - 1)).filter (fun k => X k ≤ t) := by
        rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hc.le⟩
      have := Finset.le_max' _ _ this
      rw [← hi] at this
      omega
  have hi1 : i + 1 < n := by omega
  refine le_trans ((pf i hi1).2.2 t hti) (max_le ?_ ?_) <;>
  · refine core n hn X V M _ (fun i hi => hXlt i (i + 1) (by omega) hi) h0 h1 node ?_ _ (by omega)
    intro j hj
    exact Finset.le_sup'_of_le _ (Finset.mem_univ (⟨j, by omega⟩ : Fin (n - 2))) le_rfl

theorem OMA.solution : type_of% @OMA.S_mo_357402.main := X357402.mainT
