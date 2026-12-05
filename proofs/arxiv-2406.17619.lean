import OMAStatements.S_arxiv_2406_17619
import Mathlib

/-!
Write S for the tail masses. S 0 = 0, S j > 0 for j ≥ 1, S j = (1 - ψ (j+1)) S (j+1), so S is
monotone up to T. The fibres of `endpoint S` are explicit finite Boolean combinations of intervals,
hence measurable, and independence passes through composition. For 0 < v < t the fibre over v is
Ico (S (v-1)) (S v), whose conditional uniform mass on [0, S (t-1)) is (S v - S (v-1)) / S (t-1).
-/

open Set MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_17619.main := by
  intro Ω _ P _ T m hT _ ψ hψ1 hψ U hU hindep hlaw
  set S := OMA.S_arxiv_2406_17619.tailMass ψ T
  have hrec : ∀ j, j < T → S j = (1 - ψ (j + 1)) * S (j + 1) := by
    intro j hj
    show (∏ i ∈ Finset.Ioc j T, (1 - ψ i)) = (1 - ψ (j + 1)) * ∏ i ∈ Finset.Ioc (j + 1) T, (1 - ψ i)
    rw [← Finset.prod_Ioc_consecutive _ (Nat.le_succ j) (by omega : j + 1 ≤ T),
      Nat.Ioc_succ_singleton, Finset.prod_singleton]
  have hS0 : S 0 = 0 := by
    show (∏ i ∈ Finset.Ioc 0 T, (1 - ψ i)) = 0
    exact Finset.prod_eq_zero (i := 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      (by rw [hψ1, sub_self])
  have hSpos : ∀ j, 1 ≤ j → 0 < S j := by
    intro j hj
    show 0 < ∏ i ∈ Finset.Ioc j T, (1 - ψ i)
    refine Finset.prod_pos fun i hi => ?_
    have hi' := Finset.mem_Ioc.mp hi
    have := (hψ i (by omega) hi'.2).2
    linarith
  have hSnn : ∀ j, 0 ≤ S j := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [hS0]
    · exact (hSpos j hj).le
  have hstep : ∀ j, j < T → S j ≤ S (j + 1) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hS0]; exact hSnn 1
    · rw [hrec j hj]
      have h1 := hψ (j + 1) (by omega) (by omega)
      have h2 := hSpos (j + 1) (by omega)
      nlinarith [mul_pos h1.1 h2]
  have hmono : ∀ i j, i ≤ j → j ≤ T → S i ≤ S j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ n hn ih => intro hT'; exact (ih (by omega)).trans (hstep n (by omega))
  have hfib : ∀ x k, OMA.S_arxiv_2406_17619.endpoint S x = k + 1 ↔
      x ∈ Ico (S k) (S (k + 1)) ∧ ∀ j < k, x ∉ Ico (S j) (S (j + 1)) := by
    intro x k
    unfold OMA.S_arxiv_2406_17619.endpoint
    split_ifs with h
    · rw [Nat.add_right_cancel_iff, Nat.find_eq_iff]
    · constructor
      · intro h0; exact h0.elim
      · intro hk; exact absurd ⟨k, hk.1⟩ h
  have hfib0 : ∀ x, OMA.S_arxiv_2406_17619.endpoint S x = 0 ↔
      ¬ ∃ i, x ∈ Ico (S i) (S (i + 1)) := by
    intro x
    unfold OMA.S_arxiv_2406_17619.endpoint
    split_ifs with h
    · exact ⟨fun h0 => h0.elim, fun hn => absurd h hn⟩
    · exact ⟨fun _ => h, fun _ => rfl⟩
  have hmeas : Measurable (OMA.S_arxiv_2406_17619.endpoint S) := by
    apply measurable_to_countable'
    intro n
    cases n with
    | zero =>
      have : OMA.S_arxiv_2406_17619.endpoint S ⁻¹' {0} = (⋃ i, Ico (S i) (S (i + 1)))ᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion]
        exact hfib0 x
      rw [this]
      exact (MeasurableSet.iUnion fun i => measurableSet_Ico).compl
    | succ k =>
      have : OMA.S_arxiv_2406_17619.endpoint S ⁻¹' {k + 1} =
          Ico (S k) (S (k + 1)) ∩ ⋂ j, ⋂ (_ : j < k), (Ico (S j) (S (j + 1)))ᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_compl_iff]
        exact hfib x k
      rw [this]
      exact measurableSet_Ico.inter
        (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_Ico.compl)
  refine ⟨hindep.comp (fun _ => OMA.S_arxiv_2406_17619.endpoint S) (fun _ => hmeas), ?_⟩
  intro e v hv hve
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
  have he := e.1.property
  have hpre : OMA.S_arxiv_2406_17619.endpoint S ⁻¹' {k + 1} = Ico (S k) (S (k + 1)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [hfib x k]
    constructor
    · exact fun h => h.1
    · intro hx
      refine ⟨hx, fun j hj hj' => ?_⟩
      have := hmono (j + 1) k (by omega) (by omega)
      exact absurd (lt_of_lt_of_le hj'.2 this) (not_lt.mpr hx.1)
  have hc : 0 < S (e.1.val - 1) := hSpos _ (by omega)
  rw [Set.preimage_comp, hpre, ← Measure.map_apply (hU e) measurableSet_Ico, hlaw e,
    cond_apply measurableSet_Ico,
    Set.inter_eq_right.mpr (Set.Ico_subset_Ico (hSnn k)
      (hmono (k + 1) (e.1.val - 1) (by omega) (by omega))),
    Real.volume_Ico, Real.volume_Ico, sub_zero, ← ENNReal.ofReal_inv_of_pos hc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  congr 1
  rw [hrec k (by omega)]
  ring
