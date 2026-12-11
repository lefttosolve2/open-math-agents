import OMAStatements.S_mo_212568
import Mathlib

/-!
Row and column sums are rewritten as sums of `Bool.toNat`.
Odd `n`: the entrywise complement maps `T n` to itself (row sum `r` becomes `n - r`, column sum
`c` becomes `n - c`), is injective, and changes the entry sum `S` into `n * n - S`, of the
opposite parity; so it injects the even part into the odd part and conversely.
Even `n = m + 1`: every `m x m` matrix `B` is extended to an `n x n` matrix by a last column
making the first `m` row sums even, a last row making the first `m` column sums odd, and a
corner entry making the last row sum even; a parity count (using that `m` is odd) shows that the
last column sum is then odd. All row sums are even and all column sums odd, so the matrix is in
`T n` with even entry sum, and the extension map is injective.
-/

open OMA.S_mo_212568 in
theorem OMA.solution : type_of% @OMA.S_mo_212568.main := by
  intro n
  have hr : ∀ (A : Fin n → Fin n → Bool) (i : Fin n), rowSum A i = ∑ j, (A i j).toNat := by
    intro A i
    unfold rowSum
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ => by cases A i j <;> rfl
  have hc : ∀ (A : Fin n → Fin n → Bool) (j : Fin n), colSum A j = ∑ i, (A i j).toNat := by
    intro A j
    unfold colSum
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by cases A i j <;> rfl
  refine ⟨fun hodd => ?_, ?_⟩
  · have hb : ∀ b : Bool, b.toNat + (!b).toNat = 1 := by decide
    have hrow : ∀ (A : Fin n → Fin n → Bool) (i : Fin n),
        rowSum A i + rowSum (fun i j => !A i j) i = n := by
      intro A i
      rw [hr, hr, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => hb (A i j)]
      simp
    have hcol : ∀ (A : Fin n → Fin n → Bool) (j : Fin n),
        colSum A j + colSum (fun i j => !A i j) j = n := by
      intro A j
      rw [hc, hc, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hb (A i j)]
      simp
    have htot : ∀ A : Fin n → Fin n → Bool, total A + total (fun i j => !A i j) = n * n := by
      intro A
      unfold total
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hrow A i]
      simp
    have hT : ∀ A : Fin n → Fin n → Bool, A ∈ T n → (fun i j => !A i j) ∈ T n := by
      intro A hA
      have hA' := (Finset.mem_filter.mp hA).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro i j h
      have h1 := hrow A i
      have h2 := hcol A j
      exact hA' i j (by omega)
    have hinj : Function.Injective
        (fun (A : Fin n → Fin n → Bool) => fun (i j : Fin n) => !A i j) := by
      intro A B h
      funext i j
      exact Bool.not_inj (congrFun (congrFun h i) j)
    have hnn : Odd (n * n) := hodd.mul hodd
    apply le_antisymm
    · refine Finset.card_le_card_of_injOn (fun A => fun i j => !A i j) ?_ hinj.injOn
      intro A hA
      have hA' := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hT A hA'.1, ?_⟩)
      show Odd (total (fun i j => !A i j))
      have h1 := htot A
      rw [← h1] at hnn
      rcases hA'.2 with ⟨a, ha⟩
      rcases hnn with ⟨b, hb'⟩
      exact ⟨b - a, by omega⟩
    · refine Finset.card_le_card_of_injOn (fun A => fun i j => !A i j) ?_ hinj.injOn
      intro A hA
      have hA' := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hT A hA'.1, ?_⟩)
      show Even (total (fun i j => !A i j))
      have h1 := htot A
      rw [← h1] at hnn
      rcases hA'.2 with ⟨a, ha⟩
      rcases hnn with ⟨b, hb'⟩
      exact ⟨b - a, by omega⟩
  · intro heven hpos
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hm : m % 2 = 1 := by
      rcases heven with ⟨r, hr'⟩
      omega
    have hE : ∀ k : ℕ, Even (k + (decide (Odd k)).toNat) := by
      intro k
      rcases Nat.even_or_odd k with h | h
      · rw [decide_eq_false (Nat.not_odd_iff_even.mpr h)]
        exact h
      · rw [decide_eq_true h]
        exact h.add_one
    have hO : ∀ k : ℕ, Odd (k + (decide (Even k)).toNat) := by
      intro k
      rcases Nat.even_or_odd k with h | h
      · rw [decide_eq_true h]
        exact h.add_one
      · rw [decide_eq_false (Nat.not_even_iff_odd.mpr h)]
        exact h
    have hP1 : ∀ k : ℕ, (decide (Odd k)).toNat % 2 = k % 2 := by
      intro k
      rcases Nat.even_or_odd k with h | h
      · rw [decide_eq_false (Nat.not_odd_iff_even.mpr h)]
        exact (Nat.even_iff.mp h).symm
      · rw [decide_eq_true h]
        exact (Nat.odd_iff.mp h).symm
    have hP2 : ∀ k : ℕ, (decide (Even k)).toNat % 2 = (k + 1) % 2 := by
      intro k
      rcases Nat.even_or_odd k with h | h
      · rw [decide_eq_true h]
        have h1 := Nat.even_iff.mp h
        show (1 : ℕ) = (k + 1) % 2
        omega
      · rw [decide_eq_false (Nat.not_even_iff_odd.mpr h)]
        have h1 := Nat.odd_iff.mp h
        show (0 : ℕ) = (k + 1) % 2
        omega
    have hmod : ∀ a b : Fin m → ℕ, (∀ i, a i % 2 = b i % 2) →
        (∑ i, a i) % 2 = (∑ i, b i) % 2 := by
      intro a b h
      rw [Finset.sum_nat_mod, Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_nat_mod]
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (Fin m → Fin m → Bool) → Fin (m + 1) → Fin (m + 1) → Bool,
        ∀ B, Ψ B = Fin.snoc (α := fun _ => Fin (m + 1) → Bool)
          (fun i => Fin.snoc (α := fun _ => Bool) (B i)
            (decide (Odd (∑ j, (B i j).toNat))))
          (Fin.snoc (α := fun _ => Bool) (fun j => decide (Even (∑ i, (B i j).toNat)))
            (decide (Odd (∑ j, (decide (Even (∑ i, (B i j).toNat))).toNat)))) :=
      ⟨_, fun B => rfl⟩
    have e1 : ∀ B i j, Ψ B (Fin.castSucc i) (Fin.castSucc j) = B i j := by
      intro B i j
      rw [hΨ]
      simp only [Fin.snoc_castSucc]
    have e2 : ∀ B i, Ψ B (Fin.castSucc i) (Fin.last m) = decide (Odd (∑ j, (B i j).toNat)) := by
      intro B i
      rw [hΨ]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have e3 : ∀ B j, Ψ B (Fin.last m) (Fin.castSucc j)
        = decide (Even (∑ i, (B i j).toNat)) := by
      intro B j
      rw [hΨ]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have e4 : ∀ B, Ψ B (Fin.last m) (Fin.last m)
        = decide (Odd (∑ j, (decide (Even (∑ i, (B i j).toNat))).toNat)) := by
      intro B
      rw [hΨ]
      simp only [Fin.snoc_last]
    have hrowE : ∀ B (i : Fin (m + 1)), Even (rowSum (Ψ B) i) := by
      intro B i
      induction i using Fin.lastCases with
      | last =>
        rw [hr, Fin.sum_univ_castSucc]
        simp only [e3, e4]
        exact hE _
      | cast i =>
        rw [hr, Fin.sum_univ_castSucc]
        simp only [e1, e2]
        exact hE _
    have hcolO : ∀ B (j : Fin (m + 1)), Odd (colSum (Ψ B) j) := by
      intro B j
      induction j using Fin.lastCases with
      | last =>
        rw [hc, Fin.sum_univ_castSucc]
        simp only [e2, e4]
        have h1 : (∑ i, (decide (Odd (∑ j, (B i j).toNat))).toNat) % 2
            = (∑ i, ∑ j, (B i j).toNat) % 2 := hmod _ _ fun i => hP1 _
        have h2 : (∑ j, (decide (Even (∑ i, (B i j).toNat))).toNat) % 2
            = (∑ j, (∑ i, (B i j).toNat + 1)) % 2 := hmod _ _ fun j => hP2 _
        have h3 : ∑ j, (∑ i, (B i j).toNat + 1) = ∑ i, ∑ j, (B i j).toNat + m := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          simp
        have h4 := hP1 (∑ j, (decide (Even (∑ i, (B i j).toNat))).toNat)
        rw [h3] at h2
        rw [Nat.odd_iff]
        omega
      | cast j =>
        rw [hc, Fin.sum_univ_castSucc]
        simp only [e1, e3]
        exact hO _
    have hinj : Function.Injective Ψ := by
      intro B B' h
      funext i j
      have h1 := congrFun (congrFun h (Fin.castSucc i)) (Fin.castSucc j)
      rw [e1, e1] at h1
      exact h1
    calc 2 ^ (m ^ 2) = (Finset.univ : Finset (Fin m → Fin m → Bool)).card := by
          rw [pow_two, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, ← pow_mul]
      _ ≤ _ := by
          refine Finset.card_le_card_of_injOn Ψ ?_ hinj.injOn
          intro B _
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩)
          · intro i j h
            exact Nat.not_even_iff_odd.mpr (hcolO B j) (h ▸ hrowE B i)
          · exact Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero
              (fun i _ => hrowE B i)
