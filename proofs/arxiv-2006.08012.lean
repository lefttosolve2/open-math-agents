import OMAStatements.S_arxiv_2006_08012

/-!
Proof (the standard rank argument behind Lemma 2.2, written out here). Let `S` be the support of
a vertex `P` and suppose `|S| > nk - k + 1`, so `n = n' + 1` and `|S| > n'k + 1`. The linear map
sending `d : S → ℝ` to its total sum and to the marginal entries `(i, l)` with `l < n'` has a
target of dimension `n'k + 1`, so some `d ≠ 0` lies in its kernel; then every marginal of `d`
vanishes (the last entry of each marginal is the total minus the others). Extending `d` by zero
to `D` and taking `ε = min_S P / (∑ |D| + 1)`, both `P ± εD` lie in the polytope and `P` is their
midpoint, so `D = 0`, a contradiction.
-/

namespace OMA.S_arxiv_2006_08012

theorem marginal_lin {n k : ℕ} (P D : (Fin k → Fin n) → ℝ) (c : ℝ) (i : Fin k) (l : Fin n) :
    marginal (fun j => P j + c * D j) i l = marginal P i l + c * marginal D i l := by
  unfold marginal
  rw [Finset.sum_add_distrib, Finset.mul_sum]

theorem total_eq {n k : ℕ} (D : (Fin k → Fin n) → ℝ) (i : Fin k) :
    ∑ l, marginal D i l = ∑ j, D j := by
  unfold marginal
  exact Finset.sum_fiberwise Finset.univ (fun j => j i) D

end OMA.S_arxiv_2006_08012

open OMA.S_arxiv_2006_08012 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08012.main := by
  intro n k μ P hP
  obtain ⟨⟨hP0, hPm⟩, hPext⟩ := hP
  set S := Finset.univ.filter (fun j : Fin k → Fin n => P j ≠ 0) with hS
  by_contra hlt
  push Not at hlt
  -- n ≥ 1
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
    rcases n with _ | n'
    · exfalso
      have : S.card ≤ 0 + 1 := by
        rcases k with _ | k
        · exact (Finset.card_le_univ _).trans (by simp)
        · have : IsEmpty (Fin (k + 1) → Fin 0) := ⟨fun f => (f 0).elim0⟩
          rw [Finset.eq_empty_of_isEmpty S]; simp
      omega
    · exact ⟨n', rfl⟩
  have hcard : k * n' + 1 < S.card := by
    have : (n' + 1) * k - k + 1 = k * n' + 1 := by
      rw [add_mul, one_mul, Nat.add_sub_cancel, mul_comm]
    omega
  -- the linear map
  let Φ : (S → ℝ) →ₗ[ℝ] (Option (Fin k × Fin n') → ℝ) :=
    { toFun := fun d o => match o with
        | none => ∑ s, d s
        | some p => ∑ s ∈ Finset.univ.filter (fun s : S => s.1 p.1 = Fin.castSucc p.2), d s
      map_add' := by
        intro d e; funext o; cases o <;> simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c d; funext o; cases o <;> simp [Finset.mul_sum] }
  have hker : LinearMap.ker Φ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe]
    exact hcard
  obtain ⟨d, hdk, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hdk
  set D : (Fin k → Fin (n' + 1)) → ℝ := fun j => if h : j ∈ S then d ⟨j, h⟩ else 0 with hD
  have hsumD : ∀ p : (Fin k → Fin (n' + 1)) → Prop, [DecidablePred p] →
      ∑ j ∈ Finset.univ.filter p, D j = ∑ s ∈ Finset.univ.filter (fun s : S => p s.1), d s := by
    intro p _
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [hD, hj])]
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp [hD, s.2]
  have htot : ∑ j, D j = 0 := by
    have := congrFun hdk none
    have h2 := hsumD (fun _ => True)
    simp only [Finset.filter_true_of_mem (fun _ _ => trivial)] at h2
    rw [h2]; exact this
  have hmarg : ∀ i l, marginal D i l = 0 := by
    intro i l
    have hlow : ∀ l' : Fin n', marginal D i (Fin.castSucc l') = 0 := by
      intro l'
      unfold marginal
      rw [hsumD (fun j => j i = Fin.castSucc l')]
      exact congrFun hdk (some (i, l'))
    induction l using Fin.lastCases with
    | cast l' => exact hlow l'
    | last =>
      have h := total_eq D i
      rw [Fin.sum_univ_castSucc, htot] at h
      simp only [hlow, Finset.sum_const_zero, zero_add] at h
      exact h
  -- D is nonzero
  have hDne : ∃ j, D j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hd0
    funext s
    have := hall s.1
    simpa [hD, s.2] using this
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hDne
    refine ⟨j, ?_⟩
    by_contra hjS
    exact hj (by simp [hD, hjS])
  set δ := S.inf' hSne P with hδ
  have hδpos : 0 < δ := by
    rw [hδ, Finset.lt_inf'_iff]
    intro j hj
    have := (Finset.mem_filter.1 hj).2
    exact lt_of_le_of_ne (hP0 j) (Ne.symm this)
  set Mx := ∑ j, |D j| with hMx
  have hMx0 : 0 ≤ Mx := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  set ε := δ / (Mx + 1) with hε
  have hεpos : 0 < ε := div_pos hδpos (by linarith)
  have hbound : ∀ j, ε * |D j| ≤ P j := by
    intro j
    by_cases hj : j ∈ S
    · have h1 : |D j| ≤ Mx := Finset.single_le_sum (f := fun j => |D j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 : δ ≤ P j := Finset.inf'_le _ hj
      calc ε * |D j| ≤ ε * (Mx + 1) := mul_le_mul_of_nonneg_left (by linarith) hεpos.le
        _ = δ := by rw [hε]; field_simp
        _ ≤ P j := h2
    · have : D j = 0 := by simp [hD, hj]
      rw [this, abs_zero, mul_zero]; exact hP0 j
  have hmem : ∀ c : ℝ, |c| ≤ ε →
      (fun j => P j + c * D j) ∈ transportPolytope μ := by
    intro c hc
    refine ⟨fun j => ?_, fun i l => ?_⟩
    · have h1 : |c * D j| ≤ ε * |D j| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      have := hbound j
      linarith [neg_abs_le (c * D j)]
    · rw [marginal_lin, hmarg, mul_zero, add_zero]; exact hPm i l
  have hext := hPext (hmem (-ε) (by rw [abs_neg, abs_of_pos hεpos])) (hmem ε (by
    rw [abs_of_pos hεpos]))
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  obtain ⟨j, hj⟩ := hDne
  have h' : P j + -ε * D j = P j := congrFun hext j
  have : ε * D j = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hεpos.ne'
  · exact hj h
