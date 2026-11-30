import OMAStatements.S_mo_98703
import Mathlib

/-!
# mo-98703: the Baum–Welch emission update over doubly stochastic matrices

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/98703

Proof sketch.
* Existence: the doubly stochastic matrices form a compact set and the likelihood is
  continuous (the counts are nonnegative), so a maximizer exists.
* Sufficiency: if `c = e (α + β)` with `α + β ≥ 0`, then entrywise
  `x ^ c ≤ e ^ c * exp (x (α + β) - e (α + β))` (from `log u ≤ u - 1`), and the exponents
  sum to zero over any doubly stochastic `x`.
* Necessity: a maximizer `e` has positive likelihood (compare with the uniform matrix), so
  `e > 0` where `c > 0`.  Moving from `e` towards a doubly stochastic `m` and letting the
  step go to zero gives the first order condition `∑ (c / e) m ≤ ∑ c`.  For `w = c / e`,
  minimise `∑ α + ∑ β` over the potentials with `α i + β j ≥ w i j` (the minimum exists by
  compactness after normalising one coordinate).  At a minimiser the graph of tight pairs
  satisfies Hall's condition (otherwise a small shift lowers the objective), so by Hall's
  marriage theorem there is a permutation `σ` of tight pairs.  The first order condition at
  the permutation matrix of `σ` gives `∑ α + ∑ β ≤ ∑ c`, and complementary slackness yields
  `c = e (α + β)`.
-/

open OMA.S_mo_98703 Filter Topology

namespace OMA.P98703

variable {n : ℕ}

lemma lik_eq (c e : Matrix (Fin n) (Fin n) ℝ) :
    emissionLikelihood c e = ∏ i, ∏ j, (e i j) ^ (c i j) := rfl

lemma entry_le {x y s c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (hc : c = y * s) :
    x ^ c ≤ y ^ c * Real.exp (x * s - y * s) := by
  rcases eq_or_lt_of_le (mul_nonneg hy hs) with h0 | hpos
  · have hc0 : c = 0 := by rw [hc, ← h0]
    rw [hc0, Real.rpow_zero, Real.rpow_zero, one_mul, ← h0, sub_zero]
    exact Real.one_le_exp (mul_nonneg hx hs)
  · have hc0 : 0 < c := hc ▸ hpos
    have hy0 : 0 < y := by
      rcases eq_or_lt_of_le hy with h | h
      · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl _)
      · exact h
    rcases eq_or_lt_of_le hx with h | hx0
    · rw [← h, Real.zero_rpow hc0.ne']; positivity
    · rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hy0, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
      rw [Real.log_div hx0.ne' hy0.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 hc0.le
      have h3 : (x / y - 1) * c = x * s - y * s := by rw [hc]; field_simp
      rw [h3] at h2
      linarith [sub_mul (Real.log x) (Real.log y) c]

lemma entry_ge {x y c : ℝ} (hc : 0 ≤ c) (h : 0 < c → 0 < x ∧ 0 < y) :
    x ^ c * Real.exp (c * (1 - x / y)) ≤ y ^ c := by
  rcases eq_or_lt_of_le hc with h0 | hc0
  · simp [← h0]
  · obtain ⟨hx, hy⟩ := h hc0
    rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
    linarith [mul_sub c (Real.log x) (Real.log y), mul_sub c (x / y) 1, mul_sub c 1 (x / y),
      mul_comm c (Real.log x), mul_comm c (Real.log y)]

lemma ds_sum {m : Matrix (Fin n) (Fin n) ℝ} (hm : m ∈ doublyStochastic ℝ (Fin n))
    (α β : Fin n → ℝ) : ∑ i, ∑ j, m i j * (α i + β j) = ∑ i, α i + ∑ j, β j := by
  have h1 : ∑ i, ∑ j, m i j * α i = ∑ i, α i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hm, one_mul]
  have h2 : ∑ i, ∑ j, m i j * β j = ∑ j, β j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hm, one_mul]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h1, h2]

lemma suff {c e : Matrix (Fin n) (Fin n) ℝ} (he : e ∈ doublyStochastic ℝ (Fin n))
    {α β : Fin n → ℝ} (h : ∀ i j, 0 ≤ α i + β j ∧ c i j = e i j * (α i + β j))
    {e' : Matrix (Fin n) (Fin n) ℝ} (he' : e' ∈ doublyStochastic ℝ (Fin n)) :
    emissionLikelihood c e' ≤ emissionLikelihood c e := by
  rw [lik_eq, lik_eq]
  have hnn := fun i j => nonneg_of_mem_doublyStochastic he (i := i) (j := j)
  have hnn' := fun i j => nonneg_of_mem_doublyStochastic he' (i := i) (j := j)
  have key : ∏ i, ∏ j, (e' i j) ^ (c i j) ≤
      ∏ i, ∏ j, ((e i j) ^ (c i j) *
        Real.exp (e' i j * (α i + β j) - e i j * (α i + β j))) := by
    apply Finset.prod_le_prod
    · intro i _; exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hnn' i j) _
    · intro i _
      apply Finset.prod_le_prod
      · intro j _; exact Real.rpow_nonneg (hnn' i j) _
      · intro j _; exact entry_le (hnn' i j) (hnn i j) (h i j).1 (h i j).2
  refine key.trans (le_of_eq ?_)
  have hz : ∑ i, ∑ j, (e' i j * (α i + β j) - e i j * (α i + β j)) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [ds_sum he', ds_sum he, sub_self]
  simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  rw [hz, Real.exp_zero, mul_one]

lemma isCompact_ds :
    IsCompact {M : Fin n → Fin n → ℝ | Matrix.of M ∈
      doublyStochastic ℝ (Fin n)} := by
  have hcl : IsClosed {M : Fin n → Fin n → ℝ | Matrix.of M ∈
      doublyStochastic ℝ (Fin n)} := by
    have : {M : Fin n → Fin n → ℝ | Matrix.of M ∈
        doublyStochastic ℝ (Fin n)} =
        (⋂ i, ⋂ j, {M : Fin n → Fin n → ℝ | 0 ≤ M i j}) ∩
          ((⋂ i, {M : Fin n → Fin n → ℝ | ∑ j, M i j = 1}) ∩
            (⋂ j, {M : Fin n → Fin n → ℝ | ∑ i, M i j = 1})) := by
      ext M
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact mem_doublyStochastic_iff_sum
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
      (IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun j => ?_))
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc (a := (fun _ _ => 0 : Fin n → Fin n → ℝ)) (b := fun _ _ => 1)) hcl ?_
  intro M hM
  rw [Set.mem_Icc]
  exact ⟨Pi.le_def.mpr fun i => Pi.le_def.mpr fun j => nonneg_of_mem_doublyStochastic hM,
    Pi.le_def.mpr fun i => Pi.le_def.mpr fun j => le_one_of_mem_doublyStochastic hM⟩

lemma continuous_lik (c : Matrix (Fin n) (Fin n) ℝ) (hc : ∀ i j, 0 ≤ c i j) :
    Continuous fun M : Fin n → Fin n → ℝ => ∏ i, ∏ j, (M i j) ^ (c i j) := by
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  exact (Real.continuous_rpow_const (hc i j)).comp
    ((continuous_apply j).comp (continuous_apply i))

lemma exists_max (c : Matrix (Fin n) (Fin n) ℝ) (hc : ∀ i j, 0 ≤ c i j) :
    ∃ e ∈ doublyStochastic ℝ (Fin n), ∀ e' ∈ doublyStochastic ℝ (Fin n),
      emissionLikelihood c e' ≤ emissionLikelihood c e := by
  obtain ⟨e, he, hmax⟩ := (isCompact_ds (n := n)).exists_isMaxOn
    ⟨(1 : Matrix (Fin n) (Fin n) ℝ), one_mem (doublyStochastic ℝ (Fin n))⟩
    (continuous_lik c hc).continuousOn
  exact ⟨Matrix.of e, he, fun e' he' => (isMaxOn_iff.mp hmax) e' he'⟩

lemma lik_pos_of_max {c e : Matrix (Fin n) (Fin n) ℝ}
    (hmax : ∀ e' ∈ doublyStochastic ℝ (Fin n),
      emissionLikelihood c e' ≤ emissionLikelihood c e) :
    0 < emissionLikelihood c e := by
  have hU : (Matrix.of fun (_ _ : Fin n) => (1 : ℝ) / n) ∈
      doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    simp only [Matrix.of_apply]
    refine ⟨fun i j => by positivity, fun i => ?_, fun j => ?_⟩
    · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hn]
    · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos j).ne'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hn]
  refine lt_of_lt_of_le ?_ (hmax _ hU)
  rw [lik_eq]
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Real.rpow_pos_of_pos ?_ _
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  exact one_div_pos.mpr hn

lemma entry_pos {c e : Matrix (Fin n) (Fin n) ℝ} (he : e ∈ doublyStochastic ℝ (Fin n))
    (hL : 0 < emissionLikelihood c e) (i j : Fin n) (hcij : 0 < c i j) : 0 < e i j := by
  rcases eq_or_lt_of_le (nonneg_of_mem_doublyStochastic he (i := i) (j := j)) with h | h
  · exfalso
    rw [lik_eq] at hL
    have : ∏ i, ∏ j, (e i j) ^ (c i j) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [← h, Real.zero_rpow hcij.ne']
    linarith
  · exact h

lemma foc {c e e' : Matrix (Fin n) (Fin n) ℝ} (hc : ∀ i j, 0 ≤ c i j)
    (he : e ∈ doublyStochastic ℝ (Fin n)) (he' : e' ∈ doublyStochastic ℝ (Fin n))
    (hmax : ∀ m ∈ doublyStochastic ℝ (Fin n),
      emissionLikelihood c m ≤ emissionLikelihood c e) :
    ∑ i, ∑ j, c i j / e i j * e' i j ≤ ∑ i, ∑ j, c i j := by
  have hL := lik_pos_of_max hmax
  have hpos := entry_pos he hL
  have hnn := fun i j => nonneg_of_mem_doublyStochastic he (i := i) (j := j)
  have hnn' := fun i j => nonneg_of_mem_doublyStochastic he' (i := i) (j := j)
  have hterm : ∀ i j, Tendsto
      (fun t : ℝ => c i j * (e' i j - e i j) / ((1 - t) * e i j + t * e' i j)) (𝓝 0)
      (𝓝 (c i j * (e' i j - e i j) / ((1 - 0) * e i j + 0 * e' i j))) := by
    intro i j
    rcases eq_or_lt_of_le (hc i j) with h0 | h0
    · simp only [← h0, zero_mul, zero_div]; exact tendsto_const_nhds
    · have hne : (1 - (0 : ℝ)) * e i j + 0 * e' i j ≠ 0 := by
        simp only [sub_zero, one_mul, zero_mul, add_zero]; exact (hpos i j h0).ne'
      have hca : ContinuousAt
          (fun t : ℝ => c i j * (e' i j - e i j) / ((1 - t) * e i j + t * e' i j)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) hne
      exact hca
  have hT : Tendsto
      (fun t : ℝ => ∑ i, ∑ j, c i j * (e' i j - e i j) / ((1 - t) * e i j + t * e' i j))
      (𝓝 0)
      (𝓝 (∑ i, ∑ j, c i j * (e' i j - e i j) / ((1 - 0) * e i j + 0 * e' i j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hterm i j
  have hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∑ i, ∑ j, c i j * (e' i j - e i j) / ((1 - t) * e i j + t * e' i j) ≤ 0 := by
    rintro t ⟨ht0, ht1⟩
    have hm : (1 - t) • e + t • e' ∈ doublyStochastic ℝ (Fin n) :=
      convex_doublyStochastic he he' (by linarith) ht0.le (by ring)
    have hmdef : ∀ i j, ((1 - t) • e + t • e') i j = (1 - t) * e i j + t * e' i j := by
      intro i j; simp [Matrix.add_apply, Matrix.smul_apply]
    have h1 := hmax _ hm
    rw [lik_eq, lik_eq] at h1
    have hmpos : ∀ i j, 0 < c i j → 0 < (1 - t) * e i j + t * e' i j := by
      intro i j h
      have := hpos i j h
      have h2 : 0 < (1 - t) * e i j := mul_pos (by linarith) this
      have h3 : 0 ≤ t * e' i j := mul_nonneg ht0.le (hnn' i j)
      linarith
    have key : (∏ i, ∏ j, (e i j) ^ (c i j)) *
        Real.exp (∑ i, ∑ j, c i j * (1 - e i j / ((1 - t) * e i j + t * e' i j))) ≤
        ∏ i, ∏ j, ((1 - t) • e + t • e') i j ^ (c i j) := by
      rw [Real.exp_sum]
      simp_rw [Real.exp_sum]
      rw [← Finset.prod_mul_distrib]
      simp_rw [← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod
      · intro i _
        exact Finset.prod_nonneg fun j _ =>
          mul_nonneg (Real.rpow_nonneg (hnn i j) _) (Real.exp_pos _).le
      · intro i _
        apply Finset.prod_le_prod
        · intro j _
          exact mul_nonneg (Real.rpow_nonneg (hnn i j) _) (Real.exp_pos _).le
        · intro j _
          rw [hmdef]
          exact entry_ge (hc i j) fun h => ⟨hpos i j h, hmpos i j h⟩
    rw [lik_eq] at hL
    have h3 : ∑ i, ∑ j, c i j * (1 - e i j / ((1 - t) * e i j + t * e' i j)) ≤ 0 := by
      rw [← Real.exp_le_one_iff]
      by_contra hcon
      push_neg at hcon
      have := mul_lt_mul_of_pos_left hcon hL
      linarith
    have h4 : ∑ i, ∑ j, c i j * (1 - e i j / ((1 - t) * e i j + t * e' i j)) =
        t * ∑ i, ∑ j, c i j * (e' i j - e i j) / ((1 - t) * e i j + t * e' i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases eq_or_lt_of_le (hc i j) with h0 | h0
      · simp [← h0]
      · have hD := (hmpos i j h0).ne'
        have hq : 1 - e i j / ((1 - t) * e i j + t * e' i j) =
            t * (e' i j - e i j) / ((1 - t) * e i j + t * e' i j) := by
          rw [eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
          ring
        rw [hq]
        ring
    rw [h4] at h3
    by_contra hcon
    push_neg at hcon
    have := mul_pos ht0 hcon
    linarith
  have hlim : ∑ i, ∑ j, c i j * (e' i j - e i j) / ((1 - 0) * e i j + 0 * e' i j) ≤ 0 := by
    refine le_of_tendsto (hT.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht using hle t ht
  have h0 : ∑ i, ∑ j, c i j * (e' i j - e i j) / ((1 - 0) * e i j + 0 * e' i j) =
      ∑ i, ∑ j, c i j / e i j * e' i j - ∑ i, ∑ j, c i j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_lt_of_le (hc i j) with hz | hz
    · simp [← hz]
    · have hne := (hpos i j hz).ne'
      have h1 : e i j / e i j = 1 := div_self hne
      rw [sub_zero, one_mul, zero_mul, add_zero]
      calc c i j * (e' i j - e i j) / e i j
          = c i j / e i j * e' i j - c i j * (e i j / e i j) := by ring
        _ = c i j / e i j * e' i j - c i j := by rw [h1, mul_one]
  rw [h0] at hlim
  linarith

/-- Feasible potentials for the weight `w`. -/
def Feas (w : Fin n → Fin n → ℝ) (x : Fin n ⊕ Fin n → ℝ) : Prop :=
  ∀ i j, w i j ≤ x (Sum.inl i) + x (Sum.inr j)

lemma obj_split (x : Fin n ⊕ Fin n → ℝ) :
    ∑ k, x k = ∑ i, x (Sum.inl i) + ∑ j, x (Sum.inr j) := Fintype.sum_sum_type x

lemma pair_le {w : Fin n → Fin n → ℝ} (hw : ∀ i j, 0 ≤ w i j) {x : Fin n ⊕ Fin n → ℝ}
    (hx : Feas w x) (i j : Fin n) : x (Sum.inl i) + x (Sum.inr j) ≤ ∑ k, x k := by
  have e1 : ∑ k, x (Sum.inr (Equiv.swap i j k)) = ∑ k, x (Sum.inr k) :=
    Equiv.sum_comp (Equiv.swap i j) (fun k => x (Sum.inr k))
  rw [obj_split, ← e1, ← Finset.sum_add_distrib]
  have := Finset.single_le_sum (f := fun k => x (Sum.inl k) + x (Sum.inr (Equiv.swap i j k)))
    (fun k _ => le_trans (hw k _) (hx k _)) (Finset.mem_univ i)
  simp only [Equiv.swap_apply_left] at this
  exact this

lemma exists_min_feas (hn : 0 < n) (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j) :
    ∃ x, Feas w x ∧ ∀ y, Feas w y → ∑ k, x k ≤ ∑ k, y k := by
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x0, hx0⟩ : ∃ x0, Feas w x0 := by
    refine ⟨Sum.elim (fun i => ∑ j, w i j) (fun _ => 0), fun i j => ?_⟩
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
    exact Finset.single_le_sum (f := fun j => w i j) (fun j _ => hw i j) (Finset.mem_univ j)
  have hshift : ∀ x, Feas w x →
      ∃ y, Feas w y ∧ y (Sum.inl i0) = 0 ∧ ∑ k, y k = ∑ k, x k := by
    intro x hx
    refine ⟨Sum.elim (fun i => x (Sum.inl i) - x (Sum.inl i0))
      (fun j => x (Sum.inr j) + x (Sum.inl i0)), ?_, ?_, ?_⟩
    · intro i j
      simp only [Sum.elim_inl, Sum.elim_inr]
      linarith [hx i j]
    · simp
    · rw [obj_split, obj_split]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  obtain ⟨y0, hy0F, hy00, -⟩ := hshift x0 hx0
  have hKc : IsCompact {x : Fin n ⊕ Fin n → ℝ |
      Feas w x ∧ x (Sum.inl i0) = 0 ∧ ∑ k, x k ≤ ∑ k, y0 k} := by
    have hcl : IsClosed {x : Fin n ⊕ Fin n → ℝ |
        Feas w x ∧ x (Sum.inl i0) = 0 ∧ ∑ k, x k ≤ ∑ k, y0 k} := by
      have : {x : Fin n ⊕ Fin n → ℝ |
          Feas w x ∧ x (Sum.inl i0) = 0 ∧ ∑ k, x k ≤ ∑ k, y0 k} =
          (⋂ i, ⋂ j, {x : Fin n ⊕ Fin n → ℝ | w i j ≤ x (Sum.inl i) + x (Sum.inr j)}) ∩
            ({x : Fin n ⊕ Fin n → ℝ | x (Sum.inl i0) = 0} ∩
              {x : Fin n ⊕ Fin n → ℝ | ∑ k, x k ≤ ∑ k, y0 k}) := by
        ext x
        simp only [Set.mem_setOf_eq, Feas, Set.mem_inter_iff, Set.mem_iInter]
      rw [this]
      exact IsClosed.inter
        (isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_le continuous_const (by fun_prop))
        (IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
          (isClosed_le (by fun_prop) continuous_const))
    refine IsCompact.of_isClosed_subset
      (isCompact_Icc (a := (fun _ => -∑ k, y0 k : Fin n ⊕ Fin n → ℝ))
        (b := fun _ => ∑ k, y0 k)) hcl ?_
    rintro x ⟨hx, hx0', hxB⟩
    have hb : ∀ j, 0 ≤ x (Sum.inr j) ∧ x (Sum.inr j) ≤ ∑ k, y0 k := by
      intro j
      have h1 := hx i0 j
      have h2 := pair_le hw hx i0 j
      have h3 := hw i0 j
      rw [hx0'] at h1 h2
      constructor <;> linarith
    have ha : ∀ i, -∑ k, y0 k ≤ x (Sum.inl i) ∧ x (Sum.inl i) ≤ ∑ k, y0 k := by
      intro i
      have h1 := hx i i0
      have h2 := pair_le hw hx i i0
      have h3 := hw i i0
      have h4 := hb i0
      constructor <;> linarith
    rw [Set.mem_Icc]
    refine ⟨Pi.le_def.mpr ?_, Pi.le_def.mpr ?_⟩
    · intro k
      rcases k with i | j
      · exact (ha i).1
      · have h4 := hb j
        show -∑ k, y0 k ≤ x (Sum.inr j)
        linarith
    · intro k
      rcases k with i | j
      · exact (ha i).2
      · exact (hb j).2
  obtain ⟨x, hxK, hxmin⟩ := hKc.exists_isMinOn ⟨y0, hy0F, hy00, le_refl _⟩
    (f := fun x => ∑ k, x k) (Continuous.continuousOn (by fun_prop))
  refine ⟨x, hxK.1, fun y hy => ?_⟩
  obtain ⟨y', hy'F, hy'0, hy'e⟩ := hshift y hy
  rcases le_or_gt (∑ k, y k) (∑ k, y0 k) with h | h
  · have hy'K : y' ∈ {x : Fin n ⊕ Fin n → ℝ |
        Feas w x ∧ x (Sum.inl i0) = 0 ∧ ∑ k, x k ≤ ∑ k, y0 k} :=
      ⟨hy'F, hy'0, by rw [hy'e]; exact h⟩
    have := (isMinOn_iff.mp hxmin) y' hy'K
    rw [← hy'e]
    exact this
  · exact le_trans hxK.2.2 h.le

lemma exists_pos_le {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ k, 0 < f k) :
    ∃ ε > 0, ∀ k, ε ≤ f k := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun k => isEmptyElim k⟩
  · obtain ⟨k0, hk0⟩ := Finite.exists_min f
    exact ⟨f k0, hf k0, hk0⟩

lemma sum_ind (A : Finset (Fin n)) (ε : ℝ) :
    ∑ i, (if i ∈ A then ε else 0) = A.card * ε := by
  simp

lemma hall_of_min (w : Fin n → Fin n → ℝ) (x : Fin n ⊕ Fin n → ℝ) (hx : Feas w x)
    (hmin : ∀ y, Feas w y → ∑ k, x k ≤ ∑ k, y k) (A : Finset (Fin n)) :
    A.card ≤ (A.biUnion fun i =>
      Finset.univ.filter fun j => x (Sum.inl i) + x (Sum.inr j) = w i j).card := by
  by_contra hcon
  push_neg at hcon
  have hslack : ∀ p : {p : Fin n × Fin n // p.1 ∈ A ∧ p.2 ∉ (A.biUnion fun i =>
      Finset.univ.filter fun j => x (Sum.inl i) + x (Sum.inr j) = w i j)},
      0 < x (Sum.inl p.1.1) + x (Sum.inr p.1.2) - w p.1.1 p.1.2 := by
    rintro ⟨⟨i, j⟩, hi, hj⟩
    have h1 := hx i j
    have h2 : x (Sum.inl i) + x (Sum.inr j) ≠ w i j := by
      intro h
      apply hj
      rw [Finset.mem_biUnion]
      exact ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩
    have h3 := lt_of_le_of_ne h1 (Ne.symm h2)
    show 0 < x (Sum.inl i) + x (Sum.inr j) - w i j
    linarith
  obtain ⟨ε, hε, hεle⟩ := exists_pos_le _ hslack
  have hy : Feas w (Sum.elim (fun i => x (Sum.inl i) - if i ∈ A then ε else 0)
      (fun j => x (Sum.inr j) + if j ∈ (A.biUnion fun i =>
        Finset.univ.filter fun j => x (Sum.inl i) + x (Sum.inr j) = w i j) then ε else 0)) := by
    intro i j
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 := hx i j
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ (A.biUnion fun i =>
        Finset.univ.filter fun j => x (Sum.inl i) + x (Sum.inr j) = w i j)
      · rw [if_pos hi, if_pos hj]; linarith
      · have h2 : ε ≤ x (Sum.inl i) + x (Sum.inr j) - w i j := hεle ⟨(i, j), hi, hj⟩
        rw [if_pos hi, if_neg hj]; linarith
    · by_cases hj : j ∈ (A.biUnion fun i =>
        Finset.univ.filter fun j => x (Sum.inl i) + x (Sum.inr j) = w i j)
      · rw [if_neg hi, if_pos hj]; linarith
      · rw [if_neg hi, if_neg hj]; linarith
  have h3 := hmin _ hy
  rw [obj_split, obj_split] at h3
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_ind] at h3
  have h4 : (((A.biUnion fun i =>
      Finset.univ.filter fun j => x (Sum.inl i) + x (Sum.inr j) = w i j).card : ℕ) : ℝ) <
      A.card := by exact_mod_cast hcon
  have h5 := mul_lt_mul_of_pos_right h4 hε
  linarith

lemma potentials (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j) :
    ∃ (α β : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), (∀ i j, w i j ≤ α i + β j) ∧
      ∀ i, α i + β (σ i) = w i (σ i) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨0, 0, 1, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨x, hx, hmin⟩ := exists_min_feas hn w hw
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun i => Finset.univ.filter fun j => x (Sum.inl i) + x (Sum.inr j) = w i j)).mp
    (hall_of_min w x hx hmin)
  refine ⟨fun i => x (Sum.inl i), fun j => x (Sum.inr j),
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hx, fun i => ?_⟩
  exact (Finset.mem_filter.mp (hf i)).2

lemma nec {c e : Matrix (Fin n) (Fin n) ℝ} (hc : ∀ i j, 0 ≤ c i j)
    (he : e ∈ doublyStochastic ℝ (Fin n))
    (hmax : ∀ m ∈ doublyStochastic ℝ (Fin n),
      emissionLikelihood c m ≤ emissionLikelihood c e) :
    ∃ α β : Fin n → ℝ, ∀ i j, 0 ≤ α i + β j ∧ c i j = e i j * (α i + β j) := by
  have hL := lik_pos_of_max hmax
  have hpos := entry_pos he hL
  have hnn := fun i j => nonneg_of_mem_doublyStochastic he (i := i) (j := j)
  have hw : ∀ i j, 0 ≤ c i j / e i j := fun i j => div_nonneg (hc i j) (hnn i j)
  obtain ⟨α, β, σ, hfeas, htight⟩ := potentials (fun i j => c i j / e i j) hw
  have hP : (Matrix.of fun i j => if σ i = j then (1 : ℝ) else 0) ∈
      doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    simp only [Matrix.of_apply]
    refine ⟨fun i j => by split_ifs <;> norm_num, fun i => ?_, fun j => ?_⟩
    · simp
    · rw [Finset.sum_eq_single (σ.symm j)]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro h
        exact hb (by rw [← h, Equiv.symm_apply_apply])
      · intro h; exact absurd (Finset.mem_univ _) h
  have hfoc := foc hc he hP hmax
  simp only [Matrix.of_apply] at hfoc
  have hS1 : ∑ i, ∑ j, c i j / e i j * (if σ i = j then (1 : ℝ) else 0) =
      ∑ i, α i + ∑ j, β j := by
    have : ∀ i, ∑ j, c i j / e i j * (if σ i = j then (1 : ℝ) else 0) = α i + β (σ i) := by
      intro i
      rw [htight i]
      simp
    simp_rw [this]
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ β]
  rw [hS1] at hfoc
  have hcw : ∀ i j, c i j = e i j * (c i j / e i j) := by
    intro i j
    rcases eq_or_lt_of_le (hc i j) with hz | hz
    · simp [← hz]
    · have := (hpos i j hz).ne'
      field_simp
  have hd : ∀ i j, 0 ≤ e i j * (α i + β j - c i j / e i j) := fun i j =>
    mul_nonneg (hnn i j) (by linarith [hfeas i j])
  have hsum : ∑ i, ∑ j, e i j * (α i + β j - c i j / e i j) = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hd i j)
    have h1 : ∑ i, ∑ j, e i j * (α i + β j - c i j / e i j) =
        ∑ i, ∑ j, e i j * (α i + β j) - ∑ i, ∑ j, c i j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_sub, ← hcw i j]
    rw [h1, ds_sum he]
    linarith
  refine ⟨α, β, fun i j => ⟨le_trans (hw i j) (hfeas i j), ?_⟩⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => hd i j)).mp hsum i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hd i j)).mp h1 j (Finset.mem_univ j)
  rw [mul_sub, ← hcw i j] at h2
  linarith

end OMA.P98703

theorem OMA.solution : type_of% @OMA.S_mo_98703.main := by
  intro n c hc
  refine ⟨OMA.P98703.exists_max c hc, fun e he =>
    ⟨fun hmax => OMA.P98703.nec hc he hmax, ?_⟩⟩
  rintro ⟨α, β, h⟩ e' he'
  exact OMA.P98703.suff he h he'
