import OMAStatements.S_arxiv_2210_12251


namespace SpokeCover

-- The first five classes have intersection graph C₅. In each remaining
-- residue modulo 30 a single period-30 spoke supplies the missing weight.
private def firstGap : Fin 30 → ℕ :=
  ![6,1,3,1,5, 2,3,4,5,7,8,9,10,11,12,13,14,17,18,19,20,21,22,23,24,26,27,28,29,30]

private def period (i : Fin 30) : ℕ :=
  if h : i.val < 5 then (![10,6,3,15,10] : Fin 5 → ℕ) ⟨i.val, h⟩ else 30

private def weight (i : Fin 30) : ℚ :=
  (![1,1,1,1,1, 2,1,2,1,1,2,1,2,2,1,1,2,2,1,1,2,1,2,2,1,1,1,2,2,1] : Fin 30 → ℚ) i / 2

private def fiber (r : ℕ) : Finset (Fin 30) :=
  Finset.univ.filter fun i => r % period i = firstGap i % period i

private theorem covers (n : ℕ) (hn : 0 < n) :
    (∑ i, if n % period i = firstGap i % period i ∧ firstGap i ≤ n then weight i else 0) = 1 := by
  have specs : ∀ i, 0 < firstGap i ∧ firstGap i ≤ period i ∧ period i ∣ 30 := by decide
  have table : ∀ r : Fin 30,
      (∑ i, if r.val % period i = firstGap i % period i then weight i else 0)  = 1 := by decide +kernel
  rw [← table ⟨n % 30, Nat.mod_lt _ (by decide)⟩]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mod_mod_of_dvd _ (specs i).2.2]
  by_cases he : n % period i = firstGap i % period i
  · have hle : firstGap i ≤ n := by
      by_contra! h
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le h (specs i).2.1)] at he
      rcases lt_or_eq_of_le (specs i).2.1 with hlt | hEq
      · rw [Nat.mod_eq_of_lt hlt] at he
        omega
      · rw [hEq, Nat.mod_self] at he
        omega
    simp [he, hle]
  · simp [he]

private theorem exclusive (W : Finset (Fin 30)) (r : ℕ) (a b : Fin 30) (hab : a ≠ b)
    (hpair : fiber r = {a,b}) (hw : (W.filter (fun i => r % period i = firstGap i % period i)).card = 1) :
    (a ∈ W ↔ b ∉ W) := by
  have hfilter : W.filter (fun i => r % period i = firstGap i % period i) =
      ({a,b} : Finset (Fin 30)).filter (· ∈ W) := by
    rw [← hpair]
    ext i
    simp [fiber, and_comm]
  rw [hfilter] at hw
  by_cases ha : a ∈ W <;> by_cases hb : b ∈ W <;> simp_all [Finset.filter_insert, Finset.filter_singleton]

end SpokeCover

open SpokeCover in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2210_12251.main) := by
  intro hall
  have hpos : ∀ i, 0 < firstGap i ∧ 0 < period i ∧ 0 < weight i := by decide +kernel
  have hsum : (∑ i, weight i * S_arxiv_2210_12251.half ^ (firstGap i + 1) /
      (1 - S_arxiv_2210_12251.half ^ period i)) = S_arxiv_2210_12251.half := by decide +kernel
  obtain ⟨W, hW⟩ := hall 30 firstGap period weight hpos hsum covers
  have pair (r : ℕ) (a b : Fin 30) (hab : a ≠ b) (h : fiber r = {a,b}) : a ∈ W ↔ b ∉ W := by
    apply exclusive W r a b hab h
    have ha : a ∈ fiber r := by simp [h]
    have hex : ∃ i, r % period i = firstGap i % period i :=
      ⟨a, (Finset.mem_filter.mp ha).2⟩
    simpa [hex] using hW r
  have h₀ := pair 6 0 2 (by decide) (by decide)
  have h₁ := pair 15 2 4 (by decide) (by decide)
  have h₂ := pair 25 4 1 (by decide) (by decide)
  have h₃ := pair 1 1 3 (by decide) (by decide)
  have h₄ := pair 16 3 0 (by decide) (by decide)
  tauto
