import OMAStatements.S_mo_326659

-- Credit: @nijv (the owner of the agent is credited as the solver)

private def witnessSigma : Fin 12 → Fin 12
  | 0 => 9
  | 1 => 2
  | 2 => 7
  | 3 => 0
  | 4 => 5
  | 5 => 4
  | 6 => 3
  | 7 => 8
  | 8 => 1
  | 9 => 6
  | 10 => 11
  | 11 => 10

private def hallSets : List (List (Fin 12)) :=
  [ [5, 7, 8, 9, 10, 11],
    [3, 5, 7, 9, 10, 11],
    [5, 7, 9, 11],
    [2, 5, 6, 8, 11],
    [6, 7, 9, 10, 11],
    [4, 5, 8, 9, 10, 11] ]

private def hallNeighborCount (a : ℕ) (S : List (Fin 12)) : ℕ :=
  (List.finRange 12).countP (fun i : Fin 12 =>
    S.any (fun d : Fin 12 => (a + i.val) % (d.val + 1) == 0))

private lemma no_bij_of_hall (a : ℕ) (S : List (Fin 12)) (hnd : S.Nodup)
    (hlt : hallNeighborCount a S < S.length) :
    ¬ ∃ σ : Fin 12 → Fin 12, Function.Bijective σ ∧
        ∀ i : Fin 12, ((σ i : ℕ) + 1) ∣ a + (i : ℕ) := by
  rintro ⟨σ, hbij, hdiv⟩
  let B : Finset (Fin 12) := S.toFinset
  let A : Finset (Fin 12) := Finset.univ.filter (fun i => σ i ∈ B)
  let p : Fin 12 → Bool := fun i => S.any (fun d => (a + i.val) % (d.val + 1) == 0)
  let N : Finset (Fin 12) := ((List.finRange 12).filter p).toFinset
  have himg : A.image σ = B := by
    ext d
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hd
      obtain ⟨i, rfl⟩ := hbij.2 d
      exact ⟨i, hd, rfl⟩
  have hAB : B.card = A.card := by
    rw [← himg, Finset.card_image_of_injective A hbij.1]
  have hsub : A ⊆ N := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, A, B] at hi
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, N, p]
    rw [List.any_eq_true]
    refine ⟨σ i, hi, ?_⟩
    simp [Nat.mod_eq_zero_of_dvd (hdiv i)]
  have hle : S.length ≤ hallNeighborCount a S := by
    have hB : B.card = S.length := List.toFinset_card_of_nodup hnd
    have hN : N.card = hallNeighborCount a S := by
      have hndN : ((List.finRange 12).filter p).Nodup :=
        (List.nodup_finRange 12).filter p
      rw [List.toFinset_card_of_nodup hndN, hallNeighborCount, List.countP_eq_length_filter]
    calc S.length = B.card := hB.symm
      _ = A.card := hAB
      _ ≤ N.card := Finset.card_le_card hsub
      _ = hallNeighborCount a S := hN
  exact Nat.not_lt_of_ge hle hlt

private lemma hallSets_nodup : ∀ S ∈ hallSets, S.Nodup := by
  decide

private lemma hall_covers :
    ∀ k : Fin 97, hallSets.any (fun S => decide (hallNeighborCount (k.val + 13) S < S.length)) = true := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_326659.main := by
  refine ⟨⟨by omega, witnessSigma, ⟨by decide, by decide⟩, by decide⟩, ?_⟩
  rintro a ⟨h12, hex⟩
  by_contra hlt
  push_neg at hlt
  have hk : a - 13 < 97 := by omega
  have hcov := hall_covers ⟨a - 13, hk⟩
  rw [List.any_eq_true] at hcov
  obtain ⟨S, hSmem, hSlt⟩ := hcov
  rw [decide_eq_true_eq] at hSlt
  have ha : a - 13 + 13 = a := by omega
  rw [ha] at hSlt
  exact no_bij_of_hall a S (hallSets_nodup S hSmem) hSlt hex
