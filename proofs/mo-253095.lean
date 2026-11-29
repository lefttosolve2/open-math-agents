import OMAStatements.S_mo_253095

open Finset

private def xorIndex {n : ℕ} (hn : 0 < n) (i j : Fin n) : Fin n :=
  ⟨(i.val ^^^ j.val) % n, Nat.mod_lt _ hn⟩

private def xorRows {n : ℕ} (hn : 0 < n)
    (inv : ∀ i j, xorIndex hn i (xorIndex hn i j) = j) : Fin n → Equiv.Perm (Fin n) :=
  fun i => ⟨xorIndex hn i, xorIndex hn i, inv i, inv i⟩

/-- Signs for the octonion multiplication matrix, in Cayley–Dickson order.
The first two and first four coordinates give the complex and quaternion subalgebras. -/
private def signs8 : Fin 8 → Fin 8 → ℤ :=
  ![![1, -1, -1, -1, -1, -1, -1, -1],
    ![1, 1, -1, 1, -1, 1, 1, -1],
    ![1, 1, 1, -1, -1, -1, 1, 1],
    ![1, -1, 1, 1, -1, 1, -1, 1],
    ![1, 1, 1, 1, 1, -1, -1, -1],
    ![1, -1, 1, -1, 1, 1, 1, -1],
    ![1, -1, -1, 1, 1, -1, 1, 1],
    ![1, 1, -1, -1, 1, 1, -1, 1]]

private def signs {n : ℕ} (hn : n ≤ 8) (i j : Fin n) : ℤ :=
  signs8 (Fin.castLE hn i) (Fin.castLE hn j)

private theorem paired_rows {n : ℕ} (s : Fin n → Equiv.Perm (Fin n))
    (sg : Fin n → Fin n → ℤ)
    (unitSigns : ∀ i j, sg i j = 1 ∨ sg i j = -1)
    (opposite : ∀ i k, i ≠ k → ∀ j,
      let pair := (s i).trans (s k).symm
      s i (pair j) = s k j ∧ sg i (pair j) * sg k (pair j) = -(sg i j * sg k j)) :
    ∃ (index : Fin n → Fin n → Fin n) (σ : Fin n → Fin n → ℤ),
      (∀ i j, σ i j = 1 ∨ σ i j = -1) ∧
      ∀ (x : Fin n → ℝ) (i k : Fin n),
        ∑ j, ((σ i j : ℝ) * x (index i j)) * ((σ k j : ℝ) * x (index k j)) =
          if i = k then ∑ j, x j ^ 2 else 0 := by
  refine ⟨fun i j => s i j, sg, unitSigns, ?_⟩
  intro x i k
  by_cases same : i = k
  · subst k
    rw [if_pos rfl]
    calc
      _ = ∑ j, x (s i j) ^ 2 := by
        apply sum_congr rfl
        intro j _
        rcases unitSigns i j with h | h <;> rw [h] <;> push_cast <;> ring
      _ = ∑ j, x j ^ 2 := Equiv.sum_comp (s i) (fun j => x j ^ 2)
  · rw [if_neg same]
    let p := (s i).trans (s k).symm
    let term (j : Fin n) := ((sg i j : ℝ) * x (s i j)) * ((sg k j : ℝ) * x (s k j))
    have termPair (j : Fin n) : term (p j) = -term j := by
      obtain ⟨hindex, hsign⟩ := opposite i k same j
      change s i (p j) = s k j at hindex
      change sg i (p j) * sg k (p j) = -(sg i j * sg k j) at hsign
      have hindex' : s k (p j) = s i j := by simp [p]
      have signed : (sg i (p j) : ℝ) * (sg k (p j) : ℝ) =
          -((sg i j : ℝ) * (sg k j : ℝ)) := by exact_mod_cast hsign
      dsimp [term]
      rw [hindex, hindex']
      calc
        _ = ((sg i (p j) : ℝ) * (sg k (p j) : ℝ)) * (x (s k j) * x (s i j)) := by ring
        _ = _ := by rw [signed]; ring
    have hsum := Equiv.sum_comp p term
    have paired : (∑ j, term (p j)) = -(∑ j, term j) := by
      simp only [termPair, sum_neg_distrib]
    rw [paired] at hsum
    change (∑ j, term j) = 0
    linarith

/-- Finite sign verification certifies pair cancellation for every real input vector. -/
theorem OMA.solution : type_of% @OMA.S_mo_253095.main := by
  intro n hn
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  all_goals
    refine paired_rows (xorRows (by decide) (by decide)) (signs (by decide)) ?_ ?_
    · decide
    · decide
