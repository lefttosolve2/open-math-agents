import OMAStatements.S_arxiv_2210_12251


open OMA.S_arxiv_2210_12251
open scoped BigOperators

/-- Choi’s exact two-cover of the integers, with positive initial returns. -/
def starts : Fin 19 → ℕ := ![1, 3, 2, 10, 4, 6, 8, 1, 2, 4, 7, 10, 13, 5, 11, 12, 22, 23, 29]
def periods : Fin 19 → ℕ := ![2, 3, 6, 10, 10, 10, 10, 15, 15, 15, 15, 15, 15, 30, 30, 30, 30, 30, 30]

set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2210_12251.main) := by
  intro h
  have gaps : ∀ n : ℕ, 0 < n →
      (∑ i : Fin 19, if n % periods i = starts i % periods i ∧ starts i ≤ n
        then (1 / 2 : ℚ) else 0) = 1 := by
    intro n hn
    have hdiv : ∀ i : Fin 19, periods i ∣ 30 := by decide
    have hle (i : Fin 19) (hr : n % periods i = starts i % periods i) :
        starts i ≤ n := by
      have hd : starts i ≤ periods i := (show ∀ j : Fin 19, starts j ≤ periods j by decide) i
      by_contra! hlt
      have hs : n < periods i := lt_of_lt_of_le hlt hd
      rw [Nat.mod_eq_of_lt hs] at hr
      rcases lt_or_eq_of_le hd with hl | he
      · rw [Nat.mod_eq_of_lt hl] at hr
        omega
      · rw [he, Nat.mod_self] at hr
        omega
    have heq (i : Fin 19) :
        (n % periods i = starts i % periods i ∧ starts i ≤ n) ↔
        (n % 30) % periods i = starts i % periods i := by
      rw [Nat.mod_mod_of_dvd _ (hdiv i)]
      exact ⟨And.left, fun hn => ⟨hn, hle i hn⟩⟩
    simp_rw [heq]
    let j : Fin 30 := ⟨n % 30, Nat.mod_lt _ (by decide)⟩
    exact (show ∀ j : Fin 30,
      (∑ i : Fin 19, if j.val % periods i = starts i % periods i then (1 / 2 : ℚ) else 0) = 1
      by decide +kernel) j
  have positive : ∀ i : Fin 19, 0 < starts i ∧ 0 < periods i := by decide
  obtain ⟨W, hW⟩ := h 19 starts periods (fun _ => 1 / 2)
    (fun i => ⟨(positive i).1, (positive i).2, by norm_num⟩)
    (by norm_num [half, Fin.sum_univ_succ, starts, periods]) gaps
  have eq (n : ℕ) (i j : Fin 19)
      (hc : (Finset.univ : Finset (Fin 19)).filter
        (fun x => n % periods x = starts x % periods x) = {i, j})
      (hi : i ≠ j) : i ∈ W ↔ j ∉ W := by
    have hex : ∃ x, n % periods x = starts x % periods x := by
      refine ⟨i, ?_⟩
      have hm : i ∈ (Finset.univ : Finset (Fin 19)).filter
          (fun x => n % periods x = starts x % periods x) := by simp [hc]
      exact (Finset.mem_filter.mp hm).2
    have hh := hW n
    rw [if_pos hex] at hh
    have heq : W.filter (fun x => n % periods x = starts x % periods x) =
        ({i, j} : Finset (Fin 19)).filter (fun x => x ∈ W) := by
      ext x
      have ht := Finset.ext_iff.mp hc x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Finset.mem_filter.trans ((and_congr_right fun _ => ht).trans (and_comm.trans Finset.mem_filter.symm))
    rw [heq] at hh
    by_cases h₁ : i ∈ W <;> by_cases h₂ : j ∈ W <;> simp_all [Finset.filter_insert, Finset.filter_singleton]
  have e1 := eq 1 0 7 (by decide) (by decide)
  have e2 := eq 16 7 5 (by decide) (by decide)
  have e3 := eq 6 5 1 (by decide) (by decide)
  have e4 := eq 0 1 3 (by decide) (by decide)
  have e5 := eq 20 3 2 (by decide) (by decide)
  have e6 := eq 2 2 8 (by decide) (by decide)
  have e7 := eq 17 8 0 (by decide) (by decide)
  tauto
