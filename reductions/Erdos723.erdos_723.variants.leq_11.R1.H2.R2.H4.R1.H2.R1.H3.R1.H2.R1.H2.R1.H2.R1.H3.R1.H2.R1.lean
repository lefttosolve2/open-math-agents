import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-!
# Three normal forms for the third three-secant

The line joining support points 2 and 17 has exactly three support points.
Disjoint heavy-line incidences leave six choices for the last point. A
simultaneous permutation of the heavy lines, support, exterior columns and
one-secant rows takes the last four choices to one representative while
preserving the two previously fixed three-secants. The three hypotheses
exclude the resulting incidence matrices.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

open Finset

private theorem third_of_pair
    (M : (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) → (Fin 19 ⊕ Fin 92) → Bool)
    (D : Fin 19 → Finset (Fin 6))
    (pairs : ∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (three : ∀ b : Fin 37, (univ.filter fun p : Fin 19 =>
      M (.inr (.inl b)) (.inl p) = true).card = 3)
    (one : ∀ c : Fin 68, (univ.filter fun p : Fin 19 =>
      M (.inr (.inr c)) (.inl p) = true).card = 1)
    (columns : ∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p)
    (u v : Fin 19) (hne : u ≠ v) (hdis : Disjoint (D u) (D v)) :
    ∃ (b : Fin 37) (z : Fin 19), z ≠ u ∧ z ≠ v ∧ Disjoint (D u) (D z) ∧ Disjoint (D v) (D z) ∧
      ∀ p, M (.inr (.inl b)) (.inl p) = decide (p = u ∨ p = v ∨ p = z) := by
  have heavy (a : Fin 6) (p : Fin 19) : M (.inl a) (.inl p) = true ↔ a ∈ D p := by
    rw [← columns p]
    simp
  obtain ⟨l, ⟨hu, hv⟩, _⟩ := pairs (.inl u) (.inl v) (fun h => hne (Sum.inl.inj h))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp hdis ((heavy a u).mp hu) ((heavy a v).mp hv)).elim
  · let s := univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true
    have card_s : s.card = 3 := three b
    have hu' : u ∈ s := mem_filter.mpr ⟨mem_univ _, hu⟩
    have hv' : v ∈ s := mem_filter.mpr ⟨mem_univ _, hv⟩
    obtain ⟨z, hz', hzoutside⟩ := exists_mem_notMem_of_card_lt_card
      (show ({u, v} : Finset (Fin 19)).card < s.card by simp [card_s, hne])
    have hzu : z ≠ u := fun h => hzoutside (by simp [h])
    have hzv : z ≠ v := fun h => hzoutside (by simp [h])
    have hz := (mem_filter.mp hz').2
    have eq_support : ({u, v, z} : Finset (Fin 19)) = s := by
      apply eq_of_subset_of_card_le
      · intro p hp
        rcases (show p = u ∨ p = v ∨ p = z by simpa using hp) with rfl | rfl | rfl
        · exact hu'
        · exact hv'
        · exact hz'
      · simp [card_s, hne, hzu.symm, hzv.symm]
    have compatible (p : Fin 19) (hpz : z ≠ p)
        (hp : M (.inr (.inl b)) (.inl p) = true) : Disjoint (D p) (D z) := by
      apply disjoint_left.mpr
      intro a hap haz
      obtain ⟨_, _, unique⟩ := pairs (.inl z) (.inl p) (fun h => hpz (Sum.inl.inj h))
      have eq := (unique (.inr (.inl b)) ⟨hz, hp⟩).trans
        (unique (.inl a) ⟨(heavy a z).mpr haz, (heavy a p).mpr hap⟩).symm
      cases eq
    refine ⟨b, z, hzu, hzv, compatible u hzu hu, compatible v hzv hv, fun p => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [show M (.inr (.inl b)) (.inl p) = true ↔ p ∈ s by simp [s], ← eq_support]
    simp
  · have h := (card_le_one.mp (le_of_eq (one c))) u (mem_filter.mpr ⟨mem_univ _, hu⟩)
      v (mem_filter.mpr ⟨mem_univ _, hv⟩)
    exact (hne h).elim

-- The relabelings leave 11 and 12 fixed. In the other four cases they
-- send the representative 13 to the actual point and preserve the first rows.
set_option maxHeartbeats 5500000 in
set_option maxRecDepth 12000 in
private theorem relabel_columns :
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 92) := (([[4,5]] ++ (List.finRange 6).flatMap fun a => List.replicate (if 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset
  let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
  let rep (k : Fin 6) : Fin 19 := if k.val < 2 then ⟨11 + k.val, by omega⟩ else 13
  ∀ k : Fin 6, ∃ (α : Equiv.Perm (Fin 6)) (π : Equiv.Perm (Fin 19))
    (ε : Equiv.Perm (Fin 92)) (ρ : Equiv.Perm (Fin 68)),
    (∀ a p, α a ∈ D (π p) ↔ a ∈ D p) ∧
    (∀ a q, α a ∈ E (ε q) ↔ a ∈ E q) ∧
    (∀ c, g (ρ c) = π (g c)) ∧
    (∀ p, (π p = 0 ∨ π p = 17 ∨ π p = 18) ↔ (p = 0 ∨ p = 17 ∨ p = 18)) ∧
    (∀ q, (35 ≤ (ε q).val ∧ (ε q).val < 43) ↔ (35 ≤ q.val ∧ q.val < 43)) ∧
    (∀ p, (π p = 1 ∨ π p = 11 ∨ π p = 18) ↔ (p = 1 ∨ p = 11 ∨ p = 18)) ∧
    (∀ p, (π p = 2 ∨ π p = 17 ∨ π p = (⟨11 + k.val, by omega⟩ : Fin 19)) ↔
      (p = 2 ∨ p = 17 ∨ p = rep k)) := by
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 92) := (([[4,5]] ++ (List.finRange 6).flatMap fun a => List.replicate (if 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset
  let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
  let rep (k : Fin 6) : Fin 19 := if k.val < 2 then ⟨11 + k.val, by omega⟩ else 13
  let swapBlocks {n : Nat} [NeZero n] (left right width : Nat) : Equiv.Perm (Fin n) :=
    (List.range width).foldl (fun e j =>
      e.trans (Equiv.swap (Fin.ofNat n (left + j)) (Fin.ofNat n (right + j)))) (.refl _)
  let group (k : Fin 6) := if 4 ≤ k.val then 1 else 0
  let slot (k : Fin 6) := if 2 ≤ k.val then k.val % 2 else 0
  let α (k : Fin 6) : Equiv.Perm (Fin 6) := swapBlocks 2 (2 + group k) 1
  let π (k : Fin 6) : Equiv.Perm (Fin 19) := (swapBlocks 13 (13 + slot k) 1).trans
    ((swapBlocks 5 (5 + 2 * group k) 2).trans (swapBlocks 13 (13 + 2 * group k) 2))
  let ε (k : Fin 6) : Equiv.Perm (Fin 92) := swapBlocks 13 (13 + 6 * group k) 6
  let ρ (k : Fin 6) : Equiv.Perm (Fin 68) := (swapBlocks 50 (50 + 3 * slot k) 3).trans
    ((swapBlocks 22 (22 + 8 * group k) 8).trans (swapBlocks 50 (50 + 6 * group k) 6))
  have tables : ∀ k : Fin 6,
      (∀ a p, α k a ∈ D (π k p) ↔ a ∈ D p) ∧
      (∀ a q, α k a ∈ E (ε k q) ↔ a ∈ E q) ∧
      (∀ c, g (ρ k c) = π k (g c)) ∧
      (∀ p, (π k p = 0 ∨ π k p = 17 ∨ π k p = 18) ↔ (p = 0 ∨ p = 17 ∨ p = 18)) ∧
      (∀ q, (35 ≤ (ε k q).val ∧ (ε k q).val < 43) ↔ (35 ≤ q.val ∧ q.val < 43)) ∧
      (∀ p, (π k p = 1 ∨ π k p = 11 ∨ π k p = 18) ↔ (p = 1 ∨ p = 11 ∨ p = 18)) ∧
      (∀ p, (π k p = 2 ∨ π k p = 17 ∨ π k p = (⟨11 + k.val, by omega⟩ : Fin 19)) ↔
        (p = 2 ∨ p = 17 ∨ p = rep k)) := by decide +kernel
  exact fun k => ⟨α k, π k, ε k, ρ k, tables k⟩

open OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1 (card_filter_relabel unique_relabel)

/-- Exclude the third three-secant with support {2, 17, 11}. -/
def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 92) := (([[4,5]] ++ (List.finRange 6).flatMap fun a => List.replicate (if 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset
  let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
  let medium (b : Fin 37) : R := .inr (.inl b)
  let light (c : Fin 68) : R := .inr (.inr c)
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (medium b) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (light c) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, (univ.filter fun b : Fin 37 => M (medium b) (.inl p) = true).card + 2*(D p).card = 9) ∧
    (∀ q : Fin 92, (univ.filter fun b : Fin 37 => M (medium b) (.inr q) = true).card + 2*(E q).card = 4) ∧
    (∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p) ∧
    (∀ q : Fin 92, (univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true) = E q) ∧
    (∀ c p, M (light c) (.inl p) = decide (g c = p)) ∧
    (∀ p : Fin 19, M (medium 0) (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
    (∀ q : Fin 92, M (medium 0) (.inr q) = decide (35 ≤ q.val ∧ q.val < 43)) ∧
    (∀ p : Fin 19, M (medium 1) (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 18)) ∧
    (∀ p : Fin 19, M (medium 2) (.inl p) = decide (p = 2 ∨ p = 17 ∨ p = 11))

/-- Exclude the third three-secant with support {2, 17, 12}. -/
def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 92) := (([[4,5]] ++ (List.finRange 6).flatMap fun a => List.replicate (if 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset
  let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
  let medium (b : Fin 37) : R := .inr (.inl b)
  let light (c : Fin 68) : R := .inr (.inr c)
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (medium b) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (light c) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, (univ.filter fun b : Fin 37 => M (medium b) (.inl p) = true).card + 2*(D p).card = 9) ∧
    (∀ q : Fin 92, (univ.filter fun b : Fin 37 => M (medium b) (.inr q) = true).card + 2*(E q).card = 4) ∧
    (∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p) ∧
    (∀ q : Fin 92, (univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true) = E q) ∧
    (∀ c p, M (light c) (.inl p) = decide (g c = p)) ∧
    (∀ p : Fin 19, M (medium 0) (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
    (∀ q : Fin 92, M (medium 0) (.inr q) = decide (35 ≤ q.val ∧ q.val < 43)) ∧
    (∀ p : Fin 19, M (medium 1) (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 18)) ∧
    (∀ p : Fin 19, M (medium 2) (.inl p) = decide (p = 2 ∨ p = 17 ∨ p = 12))

/-- Exclude the third three-secant with support {2, 17, 13}. -/
def H3 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 92) := (([[4,5]] ++ (List.finRange 6).flatMap fun a => List.replicate (if 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset
  let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
  let medium (b : Fin 37) : R := .inr (.inl b)
  let light (c : Fin 68) : R := .inr (.inr c)
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (medium b) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (light c) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, (univ.filter fun b : Fin 37 => M (medium b) (.inl p) = true).card + 2*(D p).card = 9) ∧
    (∀ q : Fin 92, (univ.filter fun b : Fin 37 => M (medium b) (.inr q) = true).card + 2*(E q).card = 4) ∧
    (∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p) ∧
    (∀ q : Fin 92, (univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true) = E q) ∧
    (∀ c p, M (light c) (.inl p) = decide (g c = p)) ∧
    (∀ p : Fin 19, M (medium 0) (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
    (∀ q : Fin 92, M (medium 0) (.inr q) = decide (35 ≤ q.val ∧ q.val < 43)) ∧
    (∀ p : Fin 19, M (medium 1) (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 18)) ∧
    (∀ p : Fin 19, M (medium 2) (.inl p) = decide (p = 2 ∨ p = 17 ∨ p = 13))

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro exclude11 exclude12 exclude13
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2
  dsimp only
  rintro ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside,
    supD, supE, shortG, firstInside, firstOutside, secondInside⟩
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 92) := (([[4,5]] ++ (List.finRange 6).flatMap fun a => List.replicate (if 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset
  let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
  let rep (k : Fin 6) : Fin 19 := if k.val < 2 then ⟨11 + k.val, by omega⟩ else 13
  obtain ⟨b, t, ht2, ht17, htD2, htD17, secant⟩ := third_of_pair M D colPairs three one supD
    2 17 (by decide) (by decide +kernel)
  have atTwo : M (.inr (.inl b)) (.inl 2) = true := by rw [secant]; simp
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [firstInside] at atTwo
    exact Bool.false_ne_true atTwo
  have hb1 : b ≠ 1 := by
    rintro rfl
    rw [secondInside] at atTwo
    exact Bool.false_ne_true atTwo
  have alternatives : ∀ p : Fin 19, p ≠ 2 → p ≠ 17 → Disjoint (D 2) (D p) →
      Disjoint (D 17) (D p) → ∃ k : Fin 6, (⟨11 + k.val, by omega⟩ : Fin 19) = p := by
    decide +kernel
  obtain ⟨k, rfl⟩ := alternatives t ht2 ht17 htD2 htD17
  obtain ⟨α, π, ε, ρ, hD, hE, hG, hπ, hε, hsecond, hthird⟩ := relabel_columns k
  let σ := Equiv.swap (2 : Fin 37) b
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hb0.symm
  have hσ1 : σ 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hb1.symm
  have hσ2 : σ 2 = b := Equiv.swap_apply_left 2 b
  let r := Equiv.sumCongr α (Equiv.sumCongr σ ρ)
  let c := Equiv.sumCongr π ε
  let N (l : Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) (p : Fin 19 ⊕ Fin 92) := M (r l) (c p)
  have supD' (p : Fin 19) : (univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true) = D p := by
    ext a
    have hh := hD a p
    dsimp only at hh
    rw [← supD (π p)] at hh
    simp only [mem_filter, mem_univ, true_and]
    change M (.inl (α a)) (.inl (π p)) = true ↔ _
    simpa only [mem_filter, mem_univ, true_and] using hh
  have supE' (q : Fin 92) : (univ.filter fun a : Fin 6 => N (.inl a) (.inr q) = true) = E q := by
    ext a
    have hh := hE a q
    dsimp only at hh
    rw [← supE (ε q)] at hh
    simp only [mem_filter, mem_univ, true_and]
    change M (.inl (α a)) (.inr (ε q)) = true ↔ _
    simpa only [mem_filter, mem_univ, true_and] using hh
  have normalized :
    (∀ l, (univ.filter fun p => N l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => N l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, N l p = true ∧ N m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, N l p = true ∧ N l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => N (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => N (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => N (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card + 2*(D p).card = 9) ∧
    (∀ q : Fin 92, (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr q) = true).card + 2*(E q).card = 4) ∧
    (∀ p : Fin 19, (univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true) = D p) ∧
    (∀ q : Fin 92, (univ.filter fun a : Fin 6 => N (.inl a) (.inr q) = true) = E q) ∧
    (∀ c p, N (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
    (∀ p : Fin 19, N (.inr (.inl 0)) (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
    (∀ q : Fin 92, N (.inr (.inl 0)) (.inr q) = decide (35 ≤ q.val ∧ q.val < 43)) ∧
    (∀ p : Fin 19, N (.inr (.inl 1)) (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 18)) ∧
    (∀ p : Fin 19, N (.inr (.inl 2)) (.inl p) = decide (p = 2 ∨ p = 17 ∨ p = rep k)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, supD', supE', ?_, ?_, ?_, ?_, ?_⟩
    · intro l
      exact (card_filter_relabel c (fun p => M (r l) p = true)).trans (rows (r l))
    · intro p
      exact (card_filter_relabel r (fun l => M l (c p) = true)).trans (cols (c p))
    · intro l m h
      exact unique_relabel c _ (rowPairs (r l) (r m) (fun eq => h (r.injective eq)))
    · intro p q h
      exact unique_relabel r _ (colPairs (c p) (c q) (fun eq => h (c.injective eq)))
    · intro a
      exact (card_filter_relabel π (fun p : Fin 19 => M (.inl (α a)) (.inl p) = true)).trans (five (α a))
    · intro b
      exact (card_filter_relabel π (fun p : Fin 19 => M (.inr (.inl (σ b))) (.inl p) = true)).trans (three (σ b))
    · intro b
      exact (card_filter_relabel π (fun p : Fin 19 => M (.inr (.inr (ρ b))) (.inl p) = true)).trans (one (ρ b))
    · intro p
      have hB := card_filter_relabel σ (fun b : Fin 37 => M (.inr (.inl b)) (.inl (π p)) = true)
      have hA := card_filter_relabel α (fun a : Fin 6 => M (.inl a) (.inl (π p)) = true)
      change (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card +
        2 * (D p).card = 9
      rw [← supD' p]
      rw [show (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card = _ from hB,
          show (univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true).card = _ from hA, supD]
      exact inside (π p)
    · intro q
      have hB := card_filter_relabel σ (fun b : Fin 37 => M (.inr (.inl b)) (.inr (ε q)) = true)
      have hA := card_filter_relabel α (fun a : Fin 6 => M (.inl a) (.inr (ε q)) = true)
      change (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr q) = true).card +
        2 * (E q).card = 4
      rw [← supE' q]
      rw [show (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr q) = true).card = _ from hB,
          show (univ.filter fun a : Fin 6 => N (.inl a) (.inr q) = true).card = _ from hA, supE]
      exact outside (ε q)
    · intro b p
      change M (.inr (.inr (ρ b))) (.inl (π p)) = _
      rw [shortG]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      have h := hG b
      dsimp only at h
      rw [h]
      exact π.apply_eq_iff_eq
    · intro p
      change M (.inr (.inl (σ 0))) (.inl (π p)) = _
      rw [hσ0, firstInside]
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using hπ p
    · intro q
      change M (.inr (.inl (σ 0))) (.inr (ε q)) = _
      rw [hσ0, firstOutside]
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using hε q
    · intro p
      change M (.inr (.inl (σ 1))) (.inl (π p)) = _
      rw [hσ1, secondInside]
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hsecond p)
    · intro p
      change M (.inr (.inl (σ 2))) (.inl (π p)) = _
      rw [hσ2, secant]
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hthird p)
  have representatives : ∀ j : Fin 6, rep j = 11 ∨ rep j = 12 ∨ rep j = 13 := by decide +kernel
  rcases representatives k with h | h | h
  · exact exclude11 ⟨N, by simpa only [h] using normalized⟩
  · exact exclude12 ⟨N, by simpa only [h] using normalized⟩
  · exact exclude13 ⟨N, by simpa only [h] using normalized⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
