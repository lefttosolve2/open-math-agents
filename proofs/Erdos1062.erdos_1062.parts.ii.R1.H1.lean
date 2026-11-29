import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1

-- Credit: @Oceanswave
/-! 1-Lipschitz monotonicity and quadratic-subsequence bridge (`Erdos1062.erdos_1062.parts.ii.R1.H1`). -/

open Filter
open scoped Topology Classical

private lemma forkFree_mono {A B : Set ℕ} (hAB : A ⊆ B) (hB : Erdos1062.ForkFree B) :
    Erdos1062.ForkFree A := by
  intro a ha x hx y hy
  exact hB a (hAB ha) ⟨⟨hAB hx.1.1, hx.1.2⟩, hx.2⟩ ⟨⟨hAB hy.1.1, hy.1.2⟩, hy.2⟩

private lemma exists_witness (n : ℕ) :
    ∃ A ⊆ Set.Icc 1 n, Erdos1062.ForkFree A ∧ A.ncard = Erdos1062.f n := by
  unfold Erdos1062.f
  have h0 : ∃ A ⊆ Set.Icc 1 n, Erdos1062.ForkFree A ∧ A.ncard = 0 :=
    ⟨∅, Set.empty_subset _, fun _ h => False.elim h, Set.ncard_empty _⟩
  exact Nat.findGreatest_spec (P := fun k => ∃ A ⊆ Set.Icc 1 n, Erdos1062.ForkFree A ∧ A.ncard = k)
    (Nat.zero_le n) h0

private lemma f_le_self (n : ℕ) : Erdos1062.f n ≤ n :=
  Nat.findGreatest_le n

private lemma f_le_succ (n : ℕ) : Erdos1062.f n ≤ Erdos1062.f (n + 1) := by
  obtain ⟨A, hA_sub, hA_ff, hA_card⟩ := exists_witness n
  have hsub : A ⊆ Set.Icc 1 (n + 1) := hA_sub.trans (Set.Icc_subset_Icc_right (Nat.le_succ n))
  have hle : Erdos1062.f n ≤ n + 1 := (f_le_self n).trans (Nat.le_succ n)
  exact Nat.le_findGreatest hle ⟨A, hsub, hA_ff, hA_card⟩

private lemma f_succ_le (n : ℕ) : Erdos1062.f (n + 1) ≤ Erdos1062.f n + 1 := by
  obtain ⟨A, hA_sub, hA_ff, hA_card⟩ := exists_witness (n + 1)
  let B : Set ℕ := A \ {n + 1}
  have hB_sub : B ⊆ Set.Icc 1 n := by
    intro x hx
    have hxI : 1 ≤ x ∧ x ≤ n + 1 := Set.mem_Icc.mp (hA_sub hx.1)
    have hxne : x ≠ n + 1 := hx.2
    exact ⟨hxI.1, by omega⟩
  have hB_ff : Erdos1062.ForkFree B := forkFree_mono Set.sdiff_subset hA_ff
  have hIcc_fin : (Set.Icc 1 n).Finite := Set.finite_Icc 1 n
  have hB_fin : B.Finite := hIcc_fin.subset hB_sub
  have hIcc_card : (Set.Icc 1 n).ncard = n := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  have hB_le_n : B.ncard ≤ n := by
    calc B.ncard ≤ (Set.Icc 1 n).ncard := Set.ncard_le_ncard hB_sub hIcc_fin
      _ = n := hIcc_card
  have hB_le_f : B.ncard ≤ Erdos1062.f n :=
    Nat.le_findGreatest hB_le_n ⟨B, hB_sub, hB_ff, rfl⟩
  have hA_le_ins : A ⊆ insert (n + 1) B := by
    intro x hx
    by_cases hxn : x = n + 1
    · exact Or.inl hxn
    · exact Or.inr ⟨hx, hxn⟩
  have hA_card_le : A.ncard ≤ B.ncard + 1 :=
    (Set.ncard_le_ncard hA_le_ins (hB_fin.insert (n + 1))).trans (Set.ncard_insert_le (n + 1) B)
  omega

private lemma f_add_bounds (m : ℕ) :
    ∀ d : ℕ, Erdos1062.f m ≤ Erdos1062.f (m + d) ∧ Erdos1062.f (m + d) ≤ Erdos1062.f m + d
  | 0 => ⟨le_rfl, le_rfl⟩
  | d + 1 => by
    have ih := f_add_bounds m d
    have h1 := f_le_succ (m + d)
    have h2 := f_succ_le (m + d)
    have heq : m + (d + 1) = (m + d) + 1 := by omega
    rw [heq]
    exact ⟨ih.1.trans h1, by omega⟩

private lemma f_mono_lip {m n : ℕ} (hmn : m ≤ n) :
    Erdos1062.f m ≤ Erdos1062.f n ∧ Erdos1062.f n ≤ Erdos1062.f m + (n - m) := by
  have h := f_add_bounds m (n - m)
  rwa [Nat.add_sub_of_le hmn] at h

theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R1.H1 := by
  rintro ⟨l, hl, h_irr⟩
  refine ⟨l, ?_, h_irr⟩
  let k : ℕ → ℕ := Nat.sqrt
  have hk_top : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨M ^ 2, fun n hn => ?_⟩
    exact Nat.le_sqrt.mpr (by simpa [sq] using hn)
  have hl_comp : Tendsto (fun n : ℕ => (Erdos1062.f (k n ^ 2) : ℝ) / ((k n ^ 2 : ℕ) : ℝ))
      atTop (𝓝 l) := hl.comp hk_top
  have hinv_zero : Tendsto (fun n : ℕ => (2 : ℝ) / (k n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (2 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact h1.comp hk_top
  have hratio_one : Tendsto (fun n : ℕ => (1 : ℝ) / (1 + (2 : ℝ) / (k n : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + (2 : ℝ) / (k n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv_zero
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (1 + (2 : ℝ) / (k n : ℝ))) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div h1 (by norm_num)
    simpa using h2
  have hlo : Tendsto
      (fun n : ℕ =>
        ((Erdos1062.f (k n ^ 2) : ℝ) / ((k n ^ 2 : ℕ) : ℝ)) *
          ((1 : ℝ) / (1 + (2 : ℝ) / (k n : ℝ))))
      atTop (𝓝 l) := by
    simpa using hl_comp.mul hratio_one
  have hhi : Tendsto
      (fun n : ℕ =>
        (Erdos1062.f (k n ^ 2) : ℝ) / ((k n ^ 2 : ℕ) : ℝ) + (2 : ℝ) / (k n : ℝ))
      atTop (𝓝 l) := by
    simpa using hl_comp.add hinv_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hk_pos : 1 ≤ k n := Nat.le_sqrt.mpr (by omega)
    have hk_rpos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast hk_pos
    have hksq_le : k n ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
    have hn_lt : n < (k n + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
    have hn_le : n ≤ k n ^ 2 + 2 * k n := by nlinarith
    have hf_le : (Erdos1062.f (k n ^ 2) : ℝ) ≤ (Erdos1062.f n : ℝ) := by
      exact_mod_cast (f_mono_lip hksq_le).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_le_r : (n : ℝ) ≤ (k n : ℝ) ^ 2 + 2 * (k n : ℝ) := by exact_mod_cast hn_le
    have hdenom_eq : ((k n ^ 2 : ℕ) : ℝ) * (1 + (2 : ℝ) / (k n : ℝ)) =
        (k n : ℝ) ^ 2 + 2 * (k n : ℝ) := by
      push_cast
      field_simp
    calc
      ((Erdos1062.f (k n ^ 2) : ℝ) / ((k n ^ 2 : ℕ) : ℝ)) *
          ((1 : ℝ) / (1 + (2 : ℝ) / (k n : ℝ)))
        = (Erdos1062.f (k n ^ 2) : ℝ) /
            (((k n ^ 2 : ℕ) : ℝ) * (1 + (2 : ℝ) / (k n : ℝ))) := by
            rw [div_mul_div_comm, mul_one]
      _ = (Erdos1062.f (k n ^ 2) : ℝ) / ((k n : ℝ) ^ 2 + 2 * (k n : ℝ)) := by rw [hdenom_eq]
      _ ≤ (Erdos1062.f (k n ^ 2) : ℝ) / (n : ℝ) := by gcongr
      _ ≤ (Erdos1062.f n : ℝ) / (n : ℝ) := by gcongr
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hk_pos : 1 ≤ k n := Nat.le_sqrt.mpr (by omega)
    have hk_rpos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast hk_pos
    have hksq_le : k n ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
    have hn_lt : n < (k n + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
    have hn_le : n ≤ k n ^ 2 + 2 * k n := by nlinarith
    have hdiff_le : n - k n ^ 2 ≤ 2 * k n := by omega
    have hf_lip : Erdos1062.f n ≤ Erdos1062.f (k n ^ 2) + 2 * k n :=
      (f_mono_lip hksq_le).2.trans (Nat.add_le_add_left hdiff_le _)
    have hf_lip_r : (Erdos1062.f n : ℝ) ≤ (Erdos1062.f (k n ^ 2) : ℝ) + 2 * (k n : ℝ) := by
      exact_mod_cast hf_lip
    have hksq_rpos : (0 : ℝ) < ((k n ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < k n ^ 2)
    have hksq_le_r : ((k n ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hksq_le
    calc
      (Erdos1062.f n : ℝ) / (n : ℝ)
        ≤ (Erdos1062.f n : ℝ) / ((k n ^ 2 : ℕ) : ℝ) := by gcongr
      _ ≤ ((Erdos1062.f (k n ^ 2) : ℝ) + 2 * (k n : ℝ)) / ((k n ^ 2 : ℕ) : ℝ) := by gcongr
      _ = (Erdos1062.f (k n ^ 2) : ℝ) / ((k n ^ 2 : ℕ) : ℝ) + (2 : ℝ) / (k n : ℝ) := by
          push_cast
          field_simp
