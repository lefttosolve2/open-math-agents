import OMAReductions.R_UnionClosed_union_closed_R1_H3_R1

-- Credit: @Oceanswave

/-!
# Full-support ground-set compression for the union-closed sets conjecture

Reduces `OMA.R_UnionClosed_union_closed_R1_H3_R1.H2` (the union-closed sets conjecture for families
without 1- or 2-element sets and with sufficiently many bad 3-trace witnesses) to full-support
families on `Fin m` with `3 ≤ m`, `Finset.univ ∈ A`, and the pure integer conclusion
`A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card`.

* `H1` (ground-set compression): every union-closed family `A` on `Fin m` containing a nonempty set
  and no 1- or 2-element sets compresses onto its maximum element `U = A.biUnion id ∈ A` via an
  embedding `ι : Fin m' ↪ Fin m` (`3 ≤ m'`) to a union-closed family `A'` with `Finset.univ ∈ A'`,
  no 1- or 2-element sets, and `A = A'.image (·.map ι)`.
* `H2`: the remaining conjecture for full-support union-closed families with `3 ≤ m` and
  `Finset.univ ∈ A`.
-/

namespace OMA.R_UnionClosed_union_closed_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))),
    UnionClosed.IsUnionClosed A → (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) → (∃ X ∈ A, X ≠ ∅) →
    ∃ (m' : ℕ) (ι : Fin m' ↪ Fin m) (A' : Finset (Finset (Fin m'))),
      3 ≤ m' ∧ Finset.univ ∈ A' ∧ UnionClosed.IsUnionClosed A' ∧
      (∀ X ∈ A', X.card ≠ 1 ∧ X.card ≠ 2) ∧
      A = A'.image (fun X => X.map ι)

def H2 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))), 3 ≤ m →
    Finset.univ ∈ A → UnionClosed.IsUnionClosed A →
    (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →
    (∀ e : Fin 3 ↪ Fin m, (Finset.univ : Finset (Fin 3)).map e ∈ A →
      let S := (Finset.univ : Finset (Fin 3)).map e
      let tr := fun X : Finset (Fin m) =>
        (Finset.univ : Finset (Fin 3)).filter (fun i => e i ∈ X)
      let patterns := fun B : Finset (Fin m) => (A.filter (fun X => X \ S = B)).image tr
      let bad := A.filter fun B => Disjoint B S ∧
        ∃ T ∈ (Finset.univ : Finset (Finset (Fin 3))),
          T.Nonempty ∧ T ≠ Finset.univ ∧ patterns B = insert Finset.univ T.powerset
      (if A.card % 2 = 0 then 6 else 3) ≤ bad.card) →
    ∃ i : Fin m, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card

theorem main : H1 → H2 → OMA.R_UnionClosed_union_closed_R1_H3_R1.H2 := by
  intro h1 h2 m A _hne huc hsz hneX hbad
  obtain ⟨m', ι, A', hm', huniv', huc', hsz', hA⟩ := h1 m A huc hsz hneX
  have hinj : Function.Injective (fun X : Finset (Fin m') => X.map ι) :=
    Finset.map_injective ι
  have hcardA : A.card = A'.card := by
    rw [hA, Finset.card_image_of_injective A' hinj]
  have hbad' : ∀ e' : Fin 3 ↪ Fin m', (Finset.univ : Finset (Fin 3)).map e' ∈ A' →
      let S' := (Finset.univ : Finset (Fin 3)).map e'
      let tr' := fun X : Finset (Fin m') =>
        (Finset.univ : Finset (Fin 3)).filter (fun i => e' i ∈ X)
      let patterns' := fun B : Finset (Fin m') => (A'.filter (fun X => X \ S' = B)).image tr'
      let bad' := A'.filter fun B => Disjoint B S' ∧
        ∃ T ∈ (Finset.univ : Finset (Finset (Fin 3))),
          T.Nonempty ∧ T ≠ Finset.univ ∧ patterns' B = insert Finset.univ T.powerset
      (if A'.card % 2 = 0 then 6 else 3) ≤ bad'.card := by
    intro e' he'
    let e : Fin 3 ↪ Fin m := e'.trans ι
    let S' : Finset (Fin m') := (Finset.univ : Finset (Fin 3)).map e'
    let S : Finset (Fin m) := (Finset.univ : Finset (Fin 3)).map e
    have hS_eq : S = S'.map ι := by
      dsimp only [S, S', e]
      rw [Finset.map_map]
    have hSm : S ∈ A := by
      rw [hA, hS_eq]
      exact Finset.mem_image.mpr ⟨S', he', rfl⟩
    have horig := hbad e hSm
    dsimp only at horig ⊢
    let tr := fun X : Finset (Fin m) =>
      (Finset.univ : Finset (Fin 3)).filter (fun i => e i ∈ X)
    let tr' := fun X : Finset (Fin m') =>
      (Finset.univ : Finset (Fin 3)).filter (fun i => e' i ∈ X)
    have htr : ∀ X' : Finset (Fin m'), tr (X'.map ι) = tr' X' := by
      intro X'
      ext j
      simp only [tr, tr', e, Function.Embedding.trans_apply, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_map']
    let patterns := fun B : Finset (Fin m) => (A.filter (fun X => X \ S = B)).image tr
    let patterns' := fun B : Finset (Fin m') => (A'.filter (fun X => X \ S' = B)).image tr'
    have hpat : ∀ B' : Finset (Fin m'), patterns (B'.map ι) = patterns' B' := by
      intro B'
      ext P
      simp only [patterns, patterns', Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨X, ⟨hXA, hXs⟩, rfl⟩
        rw [hA] at hXA
        rcases Finset.mem_image.mp hXA with ⟨X', hX'A', rfl⟩
        refine ⟨X', ⟨hX'A', ?_⟩, (htr X').symm⟩
        rw [hS_eq, ← Finset.map_sdiff] at hXs
        exact hinj hXs
      · rintro ⟨X', ⟨hX'A', hX's⟩, rfl⟩
        refine ⟨X'.map ι, ⟨?_, ?_⟩, htr X'⟩
        · rw [hA]
          exact Finset.mem_image.mpr ⟨X', hX'A', rfl⟩
        · rw [hS_eq, ← Finset.map_sdiff, hX's]
    let bad := A.filter fun B => Disjoint B S ∧
      ∃ T ∈ (Finset.univ : Finset (Finset (Fin 3))),
        T.Nonempty ∧ T ≠ Finset.univ ∧ patterns B = insert Finset.univ T.powerset
    let bad' := A'.filter fun B => Disjoint B S' ∧
      ∃ T ∈ (Finset.univ : Finset (Finset (Fin 3))),
        T.Nonempty ∧ T ≠ Finset.univ ∧ patterns' B = insert Finset.univ T.powerset
    have hbad_eq : bad = bad'.image (fun B' => B'.map ι) := by
      ext B
      simp only [bad, bad', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hBA, hdisj, hex⟩
        rw [hA] at hBA
        rcases Finset.mem_image.mp hBA with ⟨B', hB'A', rfl⟩
        refine ⟨B', ⟨hB'A', ?_, ?_⟩, rfl⟩
        · rw [hS_eq, Finset.disjoint_map] at hdisj
          exact hdisj
        · rw [hpat B'] at hex
          exact hex
      · rintro ⟨B', ⟨hB'A', hdisj', hex'⟩, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hA]
          exact Finset.mem_image.mpr ⟨B', hB'A', rfl⟩
        · rw [hS_eq, Finset.disjoint_map]
          exact hdisj'
        · rw [hpat B']
          exact hex'
    have hbad_card : bad.card = bad'.card := by
      rw [hbad_eq, Finset.card_image_of_injective bad' hinj]
    change (if A'.card % 2 = 0 then 6 else 3) ≤ bad'.card
    rw [← hcardA, ← hbad_card]
    exact horig
  obtain ⟨j, hj⟩ := h2 m' A' hm' huniv' huc' hsz' hbad'
  refine ⟨ι j, ?_⟩
  have hfilt : A.filter (fun X => ι j ∈ X) =
      (A'.filter (fun X' => j ∈ X')).image (fun X' => X'.map ι) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hXA, hjX⟩
      rw [hA] at hXA
      rcases Finset.mem_image.mp hXA with ⟨X', hX'A', rfl⟩
      exact ⟨X', ⟨hX'A', (Finset.mem_map' ι).mp hjX⟩, rfl⟩
    · rintro ⟨X', ⟨hX'A', hjX'⟩, rfl⟩
      refine ⟨?_, (Finset.mem_map' ι).mpr hjX'⟩
      rw [hA]
      exact Finset.mem_image.mpr ⟨X', hX'A', rfl⟩
  have hfilt_card : (A.filter (fun X => ι j ∈ X)).card = (A'.filter (fun X' => j ∈ X')).card := by
    rw [hfilt, Finset.card_image_of_injective _ hinj]
  have hnat : A.card ≤ 2 * (A.filter (fun X => ι j ∈ X)).card := by
    rw [hcardA, hfilt_card]
    exact hj
  have hq : (A.card : ℚ) ≤ 2 * ((A.filter (fun X => ι j ∈ X)).card : ℚ) := by
    exact_mod_cast hnat
  linarith

end OMA.R_UnionClosed_union_closed_R1_H3_R1_H2_R1
