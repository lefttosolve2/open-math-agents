import OMAReductions.R_Erdos322_erdos_322_R3

-- Step Erdos322.erdos_322.R3.H2: hypothesis H2 of reduction Erdos322.erdos_322.R3
-- Credit: @ryanchard

open Erdos322

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R3.H2 := by
  intro k m N hk
  classical
  set S := ((Finset.univ : Finset (Fin (m+1) → Fin k → Fin (2*N+1))).filter
      (fun a ↦ (∀ j i, 0 < (a j i : ℕ)) ∧
        (∑ i, (a 0 i : ℕ)^k) ∈ Finset.Ioc N (2*N) ∧
        ∀ j, (∑ i, (a j i : ℕ)^k) = ∑ i, (a 0 i : ℕ)^k)) with hS
  -- split by the common row sum
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a => ∑ i, (a 0 i : ℕ)^k)
    (t := Finset.Ioc N (2*N)) (fun a ha => ((Finset.mem_filter.1 ha).2.2.1))]
  refine Finset.sum_le_sum fun n _ => ?_
  set R := ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)) with hR
  have hRc : representationCount k n = R.card := rfl
  rw [hRc, ← Fin.prod_const, ← Fintype.card_piFinset (fun _ : Fin (m+1) => R)]
  -- each entry of a row with sum n is at most n
  have hle : ∀ a ∈ S.filter (fun a => ∑ i, (a 0 i : ℕ)^k = n), ∀ j i, (a j i : ℕ) ≤ n := by
    intro a ha j i
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    obtain ⟨-, hpos, -, hrow⟩ := Finset.mem_filter.1 ha1
    have h1 : (a j i : ℕ) ≤ (a j i : ℕ) ^ k := Nat.le_self_pow (by omega) _
    have h2 : (a j i : ℕ) ^ k ≤ ∑ i', (a j i' : ℕ) ^ k :=
      Finset.single_le_sum (f := fun i' => (a j i' : ℕ) ^ k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [hrow j, ha2] at h2
    omega
  refine Finset.card_le_card_of_injOn
    (fun a j i => (⟨min (a j i : ℕ) n, by omega⟩ : Fin (n + 1))) ?_ ?_
  · intro a ha
    have hle' := hle a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    obtain ⟨-, hpos, -, hrow⟩ := Finset.mem_filter.1 ha1
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Fintype.coe_piFinset, Set.mem_pi,
      Set.mem_univ, true_implies]
    intro j
    rw [hR, Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_, ?_⟩
    · simp only [Nat.min_def, hle' j i, if_true]; exact hpos j i
    · simp only [Nat.min_def, hle' j, if_true]; rw [hrow j, ha2]
  · intro a ha b hb hab
    have hla := hle a ha
    have hlb := hle b hb
    funext j i
    have := congrFun (congrFun hab j) i
    simp only [Fin.mk.injEq, Nat.min_def, hla j i, hlb j i, if_true] at this
    exact Fin.ext this
