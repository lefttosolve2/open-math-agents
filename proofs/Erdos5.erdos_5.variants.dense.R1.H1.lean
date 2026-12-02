import OMAReductions.R_Erdos5_erdos_5_variants_dense_R1

/-!
Constructs a strictly increasing subsequence of indices along which `Erdos5.normalizedGap`
converges to any nonnegative rational `a / b`, showing `a / b ∈ Erdos5.limitPointSet`, and uses
density of nonnegative rationals in `[0, ∞)` to conclude `Set.Ici 0 ⊆ closure Erdos5.limitPointSet`.
-/

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_dense_R1.H1 := by
  intro h2
  have hrat_mem : ∀ a b : ℕ, 1 ≤ b → ((a : ℝ) / (b : ℝ)) ∈ Erdos5.limitPointSet := by
    intro a b hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hstep : ∀ (k N : ℕ), 1 ≤ k →
        ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ |Erdos5.normalizedGap n - (a : ℝ) / (b : ℝ)| < 1 / (k : ℝ) := by
      intro k N hk
      obtain ⟨n, hnN, hn2, hineq⟩ := h2 a b k N hb hk
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      refine ⟨n, hnN, hn2, ?_⟩
      have hdiff : Erdos5.normalizedGap n - (a : ℝ) / (b : ℝ) =
          (((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) * (b : ℝ) -
            (a : ℝ) * Real.log (n : ℝ)) / ((b : ℝ) * Real.log (n : ℝ)) := by
        unfold Erdos5.normalizedGap primeGap
        field_simp
      rw [hdiff, abs_div, abs_of_pos (mul_pos hb_pos hlog_pos),
        div_lt_div_iff₀ (mul_pos hb_pos hlog_pos) hk_pos, one_mul]
      exact hineq
    let seq : ℕ → {n : ℕ // 2 ≤ n} := Nat.rec
      ⟨(hstep 1 2 (by omega)).choose, (hstep 1 2 (by omega)).choose_spec.2.1⟩
      (fun i prev =>
        let h := hstep (i + 2) (prev.1 + 1) (by omega)
        ⟨h.choose, h.choose_spec.2.1⟩)
    let f : ℕ → ℕ := fun i => (seq i).1
    have hf_strict : StrictMono f := by
      refine strictMono_nat_of_lt_succ fun i => ?_
      have h := (hstep (i + 2) ((seq i).1 + 1) (by omega)).choose_spec.1
      change (seq i).1 < (hstep (i + 2) ((seq i).1 + 1) (by omega)).choose
      omega
    have hf_close : ∀ i : ℕ, |Erdos5.normalizedGap (f i) - (a : ℝ) / (b : ℝ)| < 1 / ((i + 1 : ℕ) : ℝ) := by
      intro i
      cases i with
      | zero =>
        change |Erdos5.normalizedGap (hstep 1 2 (by omega)).choose - (a : ℝ) / (b : ℝ)| < 1 / ((0 + 1 : ℕ) : ℝ)
        simpa using (hstep 1 2 (by omega)).choose_spec.2.2
      | succ j =>
        change |Erdos5.normalizedGap (hstep (j + 2) ((seq j).1 + 1) (by omega)).choose - (a : ℝ) / (b : ℝ)| <
          1 / ((j + 1 + 1 : ℕ) : ℝ)
        exact (hstep (j + 2) ((seq j).1 + 1) (by omega)).choose_spec.2.2
    rw [Erdos5.mem_limitPointSet_iff]
    refine ⟨f, hf_strict, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨M, fun i hi => ?_⟩
    rw [Real.dist_eq]
    have hi_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
    have h1i : 1 / ((i + 1 : ℕ) : ℝ) < ε := by
      have hlt : 1 / ε < ((i + 1 : ℕ) : ℝ) :=
        lt_of_lt_of_le hM (by exact_mod_cast (by omega : M ≤ i + 1))
      rw [div_lt_iff₀ hi_pos]
      have h2' := (div_lt_iff₀ hε).mp hlt
      linarith
    exact lt_trans (hf_close i) h1i
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨b, hb⟩ := exists_nat_gt (1 / ε)
  have hb1 : 1 ≤ b := by
    have : (0 : ℝ) < (b : ℝ) := lt_trans (div_pos one_pos hε) hb
    have : 0 < b := by exact_mod_cast this
    omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  set a : ℕ := Nat.floor (x * (b : ℝ)) with ha_def
  refine ⟨(a : ℝ) / (b : ℝ), hrat_mem a b hb1, ?_⟩
  rw [Real.dist_eq]
  have hxb_nn : 0 ≤ x * (b : ℝ) := mul_nonneg hx hb_pos.le
  have hle : (a : ℝ) ≤ x * (b : ℝ) := Nat.floor_le hxb_nn
  have hlt : x * (b : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one (x * (b : ℝ))
  have hdiff : x - (a : ℝ) / (b : ℝ) = (x * (b : ℝ) - (a : ℝ)) / (b : ℝ) := by field_simp
  rw [hdiff, abs_of_nonneg (div_nonneg (by linarith) hb_pos.le)]
  have hlt1 : (x * (b : ℝ) - (a : ℝ)) / (b : ℝ) < 1 / (b : ℝ) :=
    div_lt_div_of_pos_right (by linarith) hb_pos
  have h1b : 1 / (b : ℝ) < ε := by
    rw [div_lt_iff₀ hb_pos]
    have h2' := (div_lt_iff₀ hε).mp hb
    linarith
  exact lt_trans hlt1 h1b
