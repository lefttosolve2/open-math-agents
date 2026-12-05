import OMAStatements.S_mo_346972

-- Problem: MO 346972 (how large a subset of M_2(F_q) determines all determinants)
-- Credit: @dashu-code

namespace S346972

open OMA.S_mo_346972 Finset

/-- The number of `2 x 2` matrices over `K` whose determinant is `c`. -/
def deg (K : Type) [CommRing K] [Fintype K] [DecidableEq K] (c : K) : ℕ :=
  (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K => A.det = c)).card

/-- `Covers K 2 m` holds exactly when, for every `c`, the matrices whose determinant is not `c`
form a set of fewer than `m` elements. -/
theorem covers_iff {K : Type} [CommRing K] [Fintype K] [DecidableEq K] (m : ℕ) :
    OMA.S_mo_346972.Covers K 2 m ↔
      ∀ c : K, Fintype.card (Matrix (Fin 2) (Fin 2) K) - deg K c < m := by
  have hcompl : ∀ c : K,
      (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K => A.det ≠ c)).card
        = Fintype.card (Matrix (Fin 2) (Fin 2) K) - deg K c := by
    intro c
    have h := card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) K)))
        (p := fun A => A.det = c)
    simp only [Finset.card_univ, ne_eq] at h ⊢
    have hdegval : deg K c
        = (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K => A.det = c)).card := rfl
    omega
  have hdeg : ∀ c : K, deg K c ≤ Fintype.card (Matrix (Fin 2) (Fin 2) K) := by
    intro c
    rw [deg]
    calc (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K => A.det = c)).card
        ≤ (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) K)).card := Finset.card_filter_le _ _
      _ = Fintype.card (Matrix (Fin 2) (Fin 2) K) := Finset.card_univ
  constructor
  · intro h c
    by_contra hle
    push_neg at hle
    obtain ⟨A, hAQ, hAc⟩ :=
      h (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K => A.det ≠ c))
        (by rw [hcompl]; exact hle) c
    rw [Finset.mem_filter] at hAQ
    exact hAQ.2 hAc
  · intro h Q hQ c
    by_contra hcon
    push_neg at hcon
    have hsub : Q ⊆ Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K => A.det ≠ c) := by
      intro A hA
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ A, hcon A hA⟩
    have hle := Finset.card_le_card hsub
    rw [hcompl] at hle
    have := h c
    have := hdeg c
    omega

end S346972

theorem OMA.solution : type_of% @OMA.S_mo_346972.main := by
  have hN2 : OMA.S_mo_346972.N 2 2 = 11 := by decide
  have hN3 : OMA.S_mo_346972.N 3 2 = 58 := by decide
  constructor
  · rw [hN2]
    constructor
    · show OMA.S_mo_346972.Covers (ZMod 2) 2 11
      rw [S346972.covers_iff]; decide
    · intro m hm
      simp only [Set.mem_ofPred_eq] at hm
      rw [S346972.covers_iff] at hm
      have h1 := hm 1
      have hc : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 16 := by decide
      have hd : S346972.deg (ZMod 2) 1 = 6 := by decide
      omega
  · rw [hN3]
    constructor
    · show OMA.S_mo_346972.Covers (ZMod 3) 2 58
      rw [S346972.covers_iff]; decide
    · intro m hm
      simp only [Set.mem_ofPred_eq] at hm
      rw [S346972.covers_iff] at hm
      have h1 := hm 1
      have hc : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 3)) = 81 := by decide
      have hd : S346972.deg (ZMod 3) 1 = 24 := by decide
      omega
