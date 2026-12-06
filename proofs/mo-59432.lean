import OMAStatements.S_mo_59432
import Mathlib

/-!
# Proof of MO 59432: Sumset cardinality bounds for nonempty finite subsets of `ℤ`

For `A ⊆ ℤ` nonempty:
* Lower bound `2 * |A| - 1 ≤ |A + A|`: by induction on `|A|`, erasing `m = A.max'`. If `A' = A.erase m`
  is nonempty with maximum `m' < m`, then `m' + m` and `m + m` lie in `A + A` strictly above
  `A' + A'`, giving `|A + A| ≥ |A' + A'| + 2`.
* Upper bound `2 * |A + A| ≤ |A| * (|A| + 1)`: `A + A` is the image under `+` of
  `P = {p ∈ A ×ˢ A | p.1 ≤ p.2}`, whose symmetric partner `Q = {p ∈ A ×ˢ A | p.2 ≤ p.1}`
  satisfies `P ∪ Q = A ×ˢ A`, `P ∩ Q = diag A`, and `|P| = |Q|`.
-/

open Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_59432.main := by
  intro A hA
  constructor
  · suffices h : ∀ k : ℕ, ∀ B : Finset ℤ, B.card = k → B.Nonempty → 2 * B.card - 1 ≤ (B + B).card from
      h A.card A rfl hA
    intro k
    induction k with
    | zero =>
      intro B hcard hB
      simp [Finset.card_eq_zero.mp hcard] at hB
    | succ k ih =>
      intro B hcard hB
      let m := B.max' hB
      have hm : m ∈ B := Finset.max'_mem B hB
      let B' := B.erase m
      have hcard' : B'.card = k := by
        dsimp [B']
        have := Finset.card_erase_add_one hm
        omega
      by_cases hB' : B'.Nonempty
      · have hih := ih B' hcard' hB'
        let m' := B'.max' hB'
        have hm'B' : m' ∈ B' := Finset.max'_mem B' hB'
        have hm'B : m' ∈ B := Finset.mem_of_mem_erase hm'B'
        have hm'_ne : m' ≠ m := (Finset.mem_erase.mp hm'B').1
        have hm'_lt : m' < m := lt_of_le_of_ne (Finset.le_max' B m' hm'B) hm'_ne
        have hsub : B' + B' ⊆ B + B := Finset.add_subset_add (Finset.erase_subset m B) (Finset.erase_subset m B)
        have h1mem : m' + m ∈ B + B := Finset.add_mem_add hm'B hm
        have h2mem : m + m ∈ B + B := Finset.add_mem_add hm hm
        have hnotin1 : m' + m ∉ B' + B' := by
          intro hmem
          rcases Finset.mem_add.mp hmem with ⟨x, hx, y, hy, hxy⟩
          have hxle : x ≤ m' := Finset.le_max' B' x hx
          have hyle : y ≤ m' := Finset.le_max' B' y hy
          omega
        have hnotin2 : m + m ∉ insert (m' + m) (B' + B') := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with hEq | hmem'
          · omega
          · rcases Finset.mem_add.mp hmem' with ⟨x, hx, y, hy, hxy⟩
            have hxle : x ≤ m' := Finset.le_max' B' x hx
            have hyle : y ≤ m' := Finset.le_max' B' y hy
            omega
        have hins : insert (m + m) (insert (m' + m) (B' + B')) ⊆ B + B := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact h2mem
          · rcases Finset.mem_insert.mp hz' with rfl | hz''
            · exact h1mem
            · exact hsub hz''
        have hle := Finset.card_le_card hins
        rw [Finset.card_insert_of_notMem hnotin2, Finset.card_insert_of_notMem hnotin1] at hle
        omega
      · have hB'0 : B'.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hB')
        dsimp [B'] at hB'0
        have hm1 := Finset.card_erase_add_one hm
        have hB1 : B.card = 1 := by omega
        have hnon : (B + B).Nonempty := ⟨m + m, Finset.add_mem_add hm hm⟩
        have hpos : 1 ≤ (B + B).card := Finset.card_pos.mpr hnon
        omega
  · let P : Finset (ℤ × ℤ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2)
    let Q : Finset (ℤ × ℤ) := (A ×ˢ A).filter (fun p => p.2 ≤ p.1)
    have himg : A + A ⊆ P.image (fun p => p.1 + p.2) := by
      intro z hz
      rcases Finset.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
      rcases le_total a b with hab | hba
      · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hba⟩, add_comm b a⟩
    have hcard_le : (A + A).card ≤ P.card :=
      (Finset.card_le_card himg).trans Finset.card_image_le
    have hPQ_card : P.card = Q.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpA, hle⟩
        rcases Finset.mem_product.mp hpA with ⟨hp1, hp2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hle⟩
      · intro p₁ _ p₂ _ h
        ext <;> simp_all
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqA, hle⟩
        rcases Finset.mem_product.mp hqA with ⟨hq1, hq2⟩
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, hle⟩, by ext <;> rfl⟩
    have hunion : P ∪ Q = A ×ˢ A := by
      ext p
      simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases le_total p.1 p.2 with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
    have hinter : P ∩ Q = A.image (fun a => (a, a)) := by
      ext p
      simp only [P, Q, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨hp1, _⟩, h1⟩, ⟨_, h2⟩⟩
        refine ⟨p.1, hp1, ?_⟩
        ext <;> [rfl; exact le_antisymm h1 h2]
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨⟨ha, ha⟩, le_rfl⟩, ⟨⟨ha, ha⟩, le_rfl⟩⟩
    have hdiag : (A.image (fun a => (a, a))).card = A.card := by
      apply Finset.card_image_of_injective
      intro a₁ a₂ h
      exact (Prod.ext_iff.mp h).1
    have hsum := Finset.card_union_add_card_inter P Q
    rw [hunion, hinter, hdiag, Finset.card_product, ← hPQ_card] at hsum
    nlinarith
