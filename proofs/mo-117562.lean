import OMAStatements.S_mo_117562

open OMA.S_mo_117562

private lemma card_two {α : Type*} [DecidableEq α] {x y : α} (h : x ≠ y) :
    ({x, y} : Finset α).card = 2 := by
  rw [show ({x, y} : Finset α) = insert x {y} from rfl]
  rw [Finset.card_insert_of_notMem (by simp [h])]
  rw [Finset.card_singleton]

private lemma card_three {α : Type*} [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset α).card = 3 := by
  rw [show ({x, y, z} : Finset α) = insert x ({y, z} : Finset α) from rfl]
  rw [Finset.card_insert_of_notMem (by simp [hxy, hxz])]
  rw [card_two hyz]

private lemma sign_inv_self {n : ℕ} (s : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign s⁻¹ = Equiv.Perm.sign s := by
  have h : Equiv.Perm.sign s * Equiv.Perm.sign s⁻¹ = 1 := by
    rw [← Equiv.Perm.sign_mul, mul_inv_cancel, Equiv.Perm.sign_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs
  · rw [hs, one_mul] at h
    rw [hs]
    exact h
  · rw [hs] at h ⊢
    rcases Int.units_eq_one_or (Equiv.Perm.sign s⁻¹) with h2 | h2
    · rw [h2] at h
      exact absurd h (by decide)
    · exact h2

theorem OMA.solution : type_of% @OMA.S_mo_117562.main := by
  constructor
  · -- n = 2
    constructor
    · rw [Fintype.card_perm, Fintype.card_fin]
      norm_num
    · intro s t
      let τ : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
      have hcard2 : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
        rw [Fintype.card_perm, Fintype.card_fin]; norm_num
      have hτne : τ ≠ 1 := by decide
      have hττ : τ * τ = 1 := by decide
      have hset : ({1, τ} : Finset (Equiv.Perm (Fin 2))) = Finset.univ := by
        apply Finset.eq_univ_of_card
        exact (card_two (Ne.symm hτne)).trans hcard2.symm
      have hAdj1τ : Adj 2 1 τ := by
        refine ⟨0, 1, by decide, ?_⟩
        simp [τ]
      have hAdjτ1 : Adj 2 τ 1 := by
        refine ⟨0, 1, by decide, ?_⟩
        simp [τ, hττ]
      constructor
      · intro hAdj hst
        rcases hAdj with ⟨i, j, hij, ht⟩
        have h : s = s * Equiv.swap i j := by
          calc s = t := hst
            _ = s * Equiv.swap i j := ht
        have hswap1 : Equiv.swap i j = 1 := by
          have hh := congrArg (fun x => s⁻¹ * x) h
          simpa [mul_assoc] using hh.symm
        have hji : j = i := by
          have hh := congrArg (fun e : Equiv.Perm (Fin 2) => e i) hswap1
          simp only [Equiv.Perm.coe_one, id_eq] at hh
          have h2 : (Equiv.swap i j) i = j := Equiv.swap_apply_left i j
          rw [h2] at hh
          exact hh
        exact hij hji.symm
      · intro hst
        have hs : s = 1 ∨ s = τ := by
          have hh : s ∈ ({1, τ} : Finset (Equiv.Perm (Fin 2))) := by rw [hset]; simp
          simpa [Finset.mem_insert, Finset.mem_singleton] using hh
        have ht : t = 1 ∨ t = τ := by
          have hh : t ∈ ({1, τ} : Finset (Equiv.Perm (Fin 2))) := by rw [hset]; simp
          simpa [Finset.mem_insert, Finset.mem_singleton] using hh
        rcases hs with rfl | rfl
        · rcases ht with rfl | rfl
          · exact (hst rfl).elim
          · exact hAdj1τ
        · rcases ht with rfl | rfl
          · exact hAdjτ1
          · exact (hst rfl).elim
  · -- n = 3
    let G3 := Equiv.Perm (Fin 3)
    let E : Finset G3 := Finset.univ.filter (fun s => Equiv.Perm.sign s = 1)
    let O : Finset G3 := Finset.univ.filter (fun s => Equiv.Perm.sign s = -1)
    let a : G3 := Equiv.swap (0 : Fin 3) 1
    let b : G3 := Equiv.swap (0 : Fin 3) 2
    let c : G3 := Equiv.swap (1 : Fin 3) 2
    let S_even : Finset G3 := {1, a * b, b * a}
    let S_odd : Finset G3 := {a, b, c}
    have hab : a ≠ b := by decide
    have hac : a ≠ c := by decide
    have hbc : b ≠ c := by decide
    have hsign_a : Equiv.Perm.sign a = -1 := by
      dsimp only [a]
      exact Equiv.Perm.sign_swap (x := (0 : Fin 3)) (y := 1) (by decide)
    have hsign_b : Equiv.Perm.sign b = -1 := by
      dsimp only [b]
      exact Equiv.Perm.sign_swap (x := (0 : Fin 3)) (y := 2) (by decide)
    have hsign_c : Equiv.Perm.sign c = -1 := by
      dsimp only [c]
      exact Equiv.Perm.sign_swap (x := (1 : Fin 3)) (y := 2) (by decide)
    have hsign_ab : Equiv.Perm.sign (a * b) = 1 := by
      rw [Equiv.Perm.sign_mul, hsign_a, hsign_b]; decide
    have hsign_ba : Equiv.Perm.sign (b * a) = 1 := by
      rw [Equiv.Perm.sign_mul, hsign_b, hsign_a]; decide
    have h_ab_ne_one : a * b ≠ 1 := by decide
    have h_ba_ne_one : b * a ≠ 1 := by decide
    have h_ab_ne_ba : a * b ≠ b * a := by decide
    have hE_sub : S_even ⊆ E := by
      intro s hs
      dsimp only [S_even] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.sign_one]
      · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hsign_ab]
      · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hsign_ba]
    have hO_sub : S_odd ⊆ O := by
      intro s hs
      dsimp only [S_odd] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, hsign_a]
      · simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, hsign_b]
      · simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, hsign_c]
    have hE_card3 : S_even.card = 3 := by
      dsimp only [S_even]
      exact card_three (Ne.symm h_ab_ne_one) (Ne.symm h_ba_ne_one) h_ab_ne_ba
    have hO_card3 : S_odd.card = 3 := by
      dsimp only [S_odd]
      exact card_three hab hac hbc
    have hE_card_ge : 3 ≤ E.card := by
      calc 3 = S_even.card := hE_card3.symm
        _ ≤ E.card := Finset.card_le_card hE_sub
    have hO_card_ge : 3 ≤ O.card := by
      calc 3 = S_odd.card := hO_card3.symm
        _ ≤ O.card := Finset.card_le_card hO_sub
    have hpart : E ∪ O = Finset.univ := by
      ext s
      simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => Int.units_eq_one_or (Equiv.Perm.sign s)⟩
    have hdisj : Disjoint E O := by
      rw [Finset.disjoint_left]
      intro s hsE hsO
      simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at hsE hsO
      have h : (1 : ℤˣ) = -1 := hsE.symm.trans hsO
      exact absurd h (by decide)
    have hcardG3 : Fintype.card G3 = 6 := by
      dsimp only [G3]
      rw [Fintype.card_perm, Fintype.card_fin]
      norm_num
    have hsum : E.card + O.card = 6 := by
      have h := Finset.card_union_of_disjoint hdisj
      rw [hpart, Finset.card_univ, hcardG3] at h
      omega
    have hEcard : E.card = 3 := by omega
    have hOcard : O.card = 3 := by omega
    have hO_eq' : S_odd = O := by
      apply Finset.eq_of_subset_of_card_le hO_sub
      omega
    have hO_eq : O = S_odd := hO_eq'.symm
    constructor
    · simpa only [E, G3] using hEcard
    · constructor
      · simpa only [O, G3] using hOcard
      · intro s t
        constructor
        · intro hAdj hst
          rcases hAdj with ⟨i, j, hij, ht⟩
          have hsign_swap : Equiv.Perm.sign (Equiv.swap i j) = -1 :=
            Equiv.Perm.sign_swap (x := i) (y := j) (h := hij)
          have hst' : Equiv.Perm.sign s = Equiv.Perm.sign s * (-1) := by
            calc Equiv.Perm.sign s = Equiv.Perm.sign t := hst
              _ = Equiv.Perm.sign (s * Equiv.swap i j) := by rw [ht]
              _ = Equiv.Perm.sign s * Equiv.Perm.sign (Equiv.swap i j) := by
                    rw [Equiv.Perm.sign_mul]
              _ = Equiv.Perm.sign s * (-1) := by rw [hsign_swap]
          have hne : Equiv.Perm.sign s ≠ Equiv.Perm.sign s * (-1) := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h
            · rw [h]; decide
            · rw [h]; decide
          exact hne hst'
        · intro hne
          let u := s⁻¹ * t
          have hsign_u : Equiv.Perm.sign u = -1 := by
            have hmul : Equiv.Perm.sign u =
                Equiv.Perm.sign s⁻¹ * Equiv.Perm.sign t := by
              dsimp only [u]; rw [Equiv.Perm.sign_mul]
            have hs_inv : Equiv.Perm.sign s⁻¹ = Equiv.Perm.sign s := sign_inv_self s
            rw [hmul, hs_inv]
            rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs <;>
              rcases Int.units_eq_one_or (Equiv.Perm.sign t) with ht | ht
            · exact absurd (hs.trans ht.symm) hne
            · rw [hs, ht]; decide
            · rw [hs, ht]; decide
            · exact absurd (hs.trans ht.symm) hne
          have hu_mem : u ∈ S_odd := by
            have hO : u ∈ O := by
              simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hsign_u
            rw [hO_eq] at hO
            exact hO
          have h_t : t = s * u := by
            dsimp only [u]
            rw [← mul_assoc, mul_inv_cancel, one_mul]
          have hu_cases : u = a ∨ u = b ∨ u = c := by
            have hmem := hu_mem
            dsimp only [S_odd] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            exact hmem
          rcases hu_cases with hu | hu | hu
          · refine ⟨0, 1, by decide, ?_⟩
            rw [h_t, hu]
          · refine ⟨0, 2, by decide, ?_⟩
            rw [h_t, hu]
          · refine ⟨1, 2, by decide, ?_⟩
            rw [h_t, hu]
