import OMAReductions.R_Erdos322_erdos_322_R3

-- Step Erdos322.erdos_322.R3.H2: hypothesis H2 of reduction Erdos322.erdos_322.R3
-- Credit: @green-notes

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R3.H2 := by
  intro k m N hk
  classical
  let S : Finset (Fin (m + 1) → Fin k → Fin (2 * N + 1)) :=
    Finset.univ.filter (fun a ↦ (∀ j i, 0 < (a j i : ℕ)) ∧
      (∑ i, (a 0 i : ℕ) ^ k) ∈ Finset.Ioc N (2 * N) ∧
      ∀ j, (∑ i, (a j i : ℕ) ^ k) = ∑ i, (a 0 i : ℕ) ^ k)
  have hfiber : S.card ≤ ∑ n ∈ Finset.Ioc N (2 * N),
      (S.filter (fun a ↦ ∑ i, (a 0 i : ℕ) ^ k = n)).card := by
    refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨∑ i, (a 0 i : ℕ) ^ k,
      (Finset.mem_filter.mp ha).2.2.1, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  refine hfiber.trans (Finset.sum_le_sum ?_)
  intro n _hn
  let R : Finset (Fin k → Fin (n + 1)) :=
    Finset.univ.filter (fun b ↦ (∀ i, 0 < (b i : ℕ)) ∧ ∑ i, (b i : ℕ) ^ k = n)
  let P : Finset (Fin (m + 1) → Fin k → Fin (n + 1)) :=
    Fintype.piFinset (fun _ : Fin (m + 1) ↦ R)
  have hPcard : P.card = Erdos322.representationCount k n ^ (m + 1) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [← hPcard]
  let φ : (Fin (m + 1) → Fin k → Fin (2 * N + 1)) → (Fin (m + 1) → Fin k → Fin (n + 1)) :=
    fun a j i ↦ ⟨(a j i : ℕ) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  have hlt : ∀ a ∈ S.filter (fun a ↦ ∑ i, (a 0 i : ℕ) ^ k = n),
      ∀ j i, (a j i : ℕ) < n + 1 := by
    intro a ha j i
    obtain ⟨haS, ha0⟩ := Finset.mem_filter.mp ha
    have haj := (Finset.mem_filter.mp haS).2.2.2 j
    have hpow : (a j i : ℕ) ^ k ≤ ∑ i', (a j i' : ℕ) ^ k :=
      Finset.single_le_sum (f := fun i' ↦ (a j i' : ℕ) ^ k)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hself : (a j i : ℕ) ≤ (a j i : ℕ) ^ k :=
      Nat.le_self_pow (by omega) _
    omega
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro a ha
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i
      have hmod : (a j i : ℕ) % (n + 1) = (a j i : ℕ) :=
        Nat.mod_eq_of_lt (hlt a ha j i)
      change 0 < (a j i : ℕ) % (n + 1)
      rw [hmod]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1 j i
    · have hsum : ∑ i, ((φ a j i : Fin (n + 1)) : ℕ) ^ k = ∑ i, (a j i : ℕ) ^ k := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmod : (a j i : ℕ) % (n + 1) = (a j i : ℕ) :=
          Nat.mod_eq_of_lt (hlt a ha j i)
        change ((a j i : ℕ) % (n + 1)) ^ k = (a j i : ℕ) ^ k
        rw [hmod]
      rw [hsum]
      obtain ⟨haS, ha0⟩ := Finset.mem_filter.mp ha
      exact ((Finset.mem_filter.mp haS).2.2.2 j).trans ha0
  · intro a ha b hb hab
    ext j i
    have h1 := congr_fun (congr_fun hab j) i
    have h1v : (a j i : ℕ) % (n + 1) = (b j i : ℕ) % (n + 1) := congr_arg Fin.val h1
    rwa [Nat.mod_eq_of_lt (hlt a ha j i), Nat.mod_eq_of_lt (hlt b hb j i)] at h1v
