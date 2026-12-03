import OMAStatements.S_mo_182266

namespace OMA.S_mo_182266

open Finset

variable {v : ℕ} [NeZero v]

private def shift (D : Finset (ZMod v)) : Finset (ZMod v) :=
  D.map ((Equiv.addRight (-1 : ZMod v)).toEmbedding)

private theorem mem_shift (D : Finset (ZMod v)) (x : ZMod v) :
    x ∈ shift D ↔ x + 1 ∈ D := by
  unfold shift
  rw [mem_map]
  constructor
  · rintro ⟨y, hy, he⟩
    change y + -1 = x at he
    have h : x + 1 = y := by rw [← he]; simp
    rwa [h]
  · intro h
    refine ⟨x + 1, h, ?_⟩
    change x + 1 + -1 = x
    simp

/-- Membership in the set changes at exactly the marked positions on the circle. -/
private def boundary (D : Finset (ZMod v)) : Finset (ZMod v) :=
  (D \ shift D) ∪ (shift D \ D)

private theorem mem_boundary (D : Finset (ZMod v)) (x : ZMod v) :
    x ∈ boundary D ↔ (x ∈ D ∧ x + 1 ∉ D) ∨ (x ∉ D ∧ x + 1 ∈ D) := by
  simp only [boundary, mem_union, mem_sdiff, mem_shift]
  tauto

private theorem boundary_card (D : Finset (ZMod v)) :
    (boundary D).card = 2 * (D.card - differenceCount D 1) := by
  have hI : D ∩ shift D = D.filter (fun x => x + 1 ∈ D) := by
    ext x
    simp [mem_shift]
  have hOther : Disjoint (D \ shift D) (shift D \ D) := by
    rw [disjoint_left]
    simp only [mem_sdiff]
    tauto
  have hShift : (shift D).card = D.card := card_map _
  rw [boundary, card_union_of_disjoint hOther, card_sdiff, card_sdiff,
    inter_comm (shift D) D, hI, hShift, differenceCount, two_mul]

private def encode (D : Finset (ZMod v)) : Bool × Finset (ZMod v) :=
  (decide (0 ∈ D), boundary D)

private theorem encode_injective :
    Function.Injective (encode (v := v)) := by
  intro A B h
  have hbool : decide (0 ∈ A) = decide (0 ∈ B) := congrArg Prod.fst h
  have hboundary : boundary A = boundary B := congrArg Prod.snd h
  have hNat (i : ℕ) : (i : ZMod v) ∈ A ↔ (i : ZMod v) ∈ B := by
    induction i with
    | zero =>
        simp only [Nat.cast_zero]
        by_cases hA : (0 : ZMod v) ∈ A <;> by_cases hB : (0 : ZMod v) ∈ B <;>
          simp [hA,hB] at hbool ⊢
    | succ i ih =>
        have hsign : (i : ZMod v) ∈ boundary A ↔ (i : ZMod v) ∈ boundary B := by
          rw [hboundary]
        rw [mem_boundary A, mem_boundary B] at hsign
        rw [Nat.cast_succ]
        tauto
  ext x
  simpa only [ZMod.natCast_zmod_val] using hNat x.val

end OMA.S_mo_182266

open Finset OMA.S_mo_182266 in
theorem OMA.solution : type_of% @OMA.S_mo_182266.main := by
  intro v n hv
  by_cases h1 : v = 1
  · subst v
    rw [if_pos rfl]
    have h := card_le_card (subset_univ (ofOrder 1 n))
    simpa [Fintype.card_finset, ZMod.card] using h
  · rw [if_neg h1]
    have hone : (1 : ZMod v) ≠ 0 := by
      intro he
      have hd : v ∣ 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using he)
      exact h1 (Nat.dvd_one.mp hd)
    let P := (univ : Finset Bool) ×ˢ (univ : Finset (ZMod v)).powersetCard (2*n)
    have hCard : (ofOrder v n).card ≤ P.card := by
      apply card_le_card_of_injOn encode
      · intro D hD
        have hs : n ≤ D.card ∧ ∀ b : ZMod v, b ≠ 0 → differenceCount D b = D.card - n := by
          simpa [ofOrder] using hD
        apply mem_product.mpr
        refine ⟨mem_univ _, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩⟩
        change (boundary D).card = 2 * n
        rw [boundary_card, hs.2 1 hone]
        have h : D.card - (D.card - n) = n := by omega
        rw [h]
      · exact encode_injective.injOn
    simpa [P, Fintype.card_bool, ZMod.card] using hCard
