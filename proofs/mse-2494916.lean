import OMAStatements.S_mse_2494916

/-!
# Ore's commutator assertion for A₅

Proves `OMA.S_mse_2494916.main`: every even permutation `g : Equiv.Perm (Fin 5)` is a commutator
`a * b * a⁻¹ * b⁻¹` of two even permutations `a, b : Equiv.Perm (Fin 5)`.
Every nontrivial even permutation on `Fin 5` is conjugate in `S₅` to `(0 1)(2 3)`, `(0 1 2)`,
or `(0 1 2 3 4)` (analyzed directly by orbit decomposition and parity of `Equiv.Perm.sign`),
each representative has an explicit `A₅` commutator decomposition, and conjugation in `S₅`
transports both the commutator relation and even parity.
-/

namespace OMA.P_mse_2494916

abbrev P := OMA.S_mse_2494916.P

private def rep22 : P := Equiv.swap 0 1 * Equiv.swap 2 3
private def rep3 : P := Equiv.swap 0 1 * Equiv.swap 1 2
private def rep5 : P := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

private lemma exists_comm_of_conj (r g : P)
    (hr : ∃ a₀ b₀ : P, Equiv.Perm.sign a₀ = 1 ∧ Equiv.Perm.sign b₀ = 1 ∧
      a₀ * b₀ * a₀⁻¹ * b₀⁻¹ = r)
    (hconj : ∃ c : P, c * r * c⁻¹ = g) :
    ∃ a b : P, Equiv.Perm.sign a = 1 ∧ Equiv.Perm.sign b = 1 ∧ a * b * a⁻¹ * b⁻¹ = g := by
  rcases hr with ⟨a₀, b₀, ha₀, hb₀, hcomm⟩
  rcases hconj with ⟨c, rfl⟩
  refine ⟨c * a₀ * c⁻¹, c * b₀ * c⁻¹, ?_, ?_, ?_⟩
  · simp [Equiv.Perm.sign_mul, ha₀]
  · simp [Equiv.Perm.sign_mul, hb₀]
  · calc
      (c * a₀ * c⁻¹) * (c * b₀ * c⁻¹) * (c * a₀ * c⁻¹)⁻¹ * (c * b₀ * c⁻¹)⁻¹
        = c * (a₀ * b₀ * a₀⁻¹ * b₀⁻¹) * c⁻¹ := by group
      _ = c * r * c⁻¹ := by rw [hcomm]

private lemma rep22_comm :
    ∃ a₀ b₀ : P, Equiv.Perm.sign a₀ = 1 ∧ Equiv.Perm.sign b₀ = 1 ∧
      a₀ * b₀ * a₀⁻¹ * b₀⁻¹ = rep22 := by
  refine ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 2 1, ?_, ?_, ?_⟩
  · simp [Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3)]
  · simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 1)]
  · ext i; fin_cases i <;> decide

private lemma rep3_comm :
    ∃ a₀ b₀ : P, Equiv.Perm.sign a₀ = 1 ∧ Equiv.Perm.sign b₀ = 1 ∧
      a₀ * b₀ * a₀⁻¹ * b₀⁻¹ = rep3 := by
  refine ⟨Equiv.swap 1 2 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 3 4, ?_, ?_, ?_⟩
  · simp [Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4)]
  · simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4)]
  · ext i; fin_cases i <;> decide

private lemma rep5_comm :
    ∃ a₀ b₀ : P, Equiv.Perm.sign a₀ = 1 ∧ Equiv.Perm.sign b₀ = 1 ∧
      a₀ * b₀ * a₀⁻¹ * b₀⁻¹ = rep5 := by
  refine ⟨Equiv.swap 2 3 * Equiv.swap 3 4,
      Equiv.swap 0 3 * Equiv.swap 3 4 * Equiv.swap 4 1 * Equiv.swap 1 2, ?_, ?_, ?_⟩
  · simp [Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4)]
  · simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4),
      Equiv.Perm.sign_swap (by decide : (4 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2)]
  · ext i; fin_cases i <;> decide

private lemma perm_of_five {v₀ v₁ v₂ v₃ v₄ : Fin 5}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄) :
    ∃ c : P, c 0 = v₀ ∧ c 1 = v₁ ∧ c 2 = v₂ ∧ c 3 = v₃ ∧ c 4 = v₄ := by
  let f : Fin 5 → Fin 5 := ![v₀, v₁, v₂, v₃, v₄]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij
    all_goals first
      | rfl
      | exact absurd hij h01 | exact absurd hij.symm h01
      | exact absurd hij h02 | exact absurd hij.symm h02
      | exact absurd hij h03 | exact absurd hij.symm h03
      | exact absurd hij h04 | exact absurd hij.symm h04
      | exact absurd hij h12 | exact absurd hij.symm h12
      | exact absurd hij h13 | exact absurd hij.symm h13
      | exact absurd hij h14 | exact absurd hij.symm h14
      | exact absurd hij h23 | exact absurd hij.symm h23
      | exact absurd hij h24 | exact absurd hij.symm h24
      | exact absurd hij h34 | exact absurd hij.symm h34
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
  exact ⟨Equiv.ofBijective f hbij, rfl, rfl, rfl, rfl, rfl⟩

private lemma exists_fresh4 (v₀ v₁ v₂ v₃ : Fin 5) :
    ∃ v₄ : Fin 5, v₀ ≠ v₄ ∧ v₁ ≠ v₄ ∧ v₂ ≠ v₄ ∧ v₃ ≠ v₄ := by
  have hle : ({v₀, v₁, v₂, v₃} : Finset (Fin 5)).card ≤ 4 := by
    have h1 := Finset.card_insert_le v₀ {v₁, v₂, v₃}
    have h2 := Finset.card_insert_le v₁ {v₂, v₃}
    have h3 := Finset.card_insert_le v₂ ({v₃} : Finset (Fin 5))
    simp only [Finset.card_singleton] at h3
    omega
  have hne : ((Finset.univ : Finset (Fin 5)) \ {v₀, v₁, v₂, v₃}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
    omega
  obtain ⟨v₄, hv₄⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hv₄
  exact ⟨v₄, Ne.symm hv₄.1, Ne.symm hv₄.2.1, Ne.symm hv₄.2.2.1, Ne.symm hv₄.2.2.2⟩

private lemma exists_fresh3 (v₀ v₁ v₂ : Fin 5) :
    ∃ v₃ v₄ : Fin 5, v₀ ≠ v₃ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      v₀ ≠ v₄ ∧ v₁ ≠ v₄ ∧ v₂ ≠ v₄ ∧ v₃ ≠ v₄ := by
  obtain ⟨v₃, h03, h13, h23, _⟩ := exists_fresh4 v₀ v₁ v₂ v₂
  obtain ⟨v₄, h04, h14, h24, h34⟩ := exists_fresh4 v₀ v₁ v₂ v₃
  exact ⟨v₃, v₄, h03, h13, h23, h04, h14, h24, h34⟩

private lemma five_exhaust {v₀ v₁ v₂ v₃ v₄ : Fin 5}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄) (x : Fin 5) :
    x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃ ∨ x = v₄ := by
  have hcard : ({v₀, v₁, v₂, v₃, v₄} : Finset (Fin 5)).card = 5 := by
    simp [Finset.card_insert_of_notMem, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
  have huniv : ({v₀, v₁, v₂, v₃, v₄} : Finset (Fin 5)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
  have hmem : x ∈ ({v₀, v₁, v₂, v₃, v₄} : Finset (Fin 5)) := by
    rw [huniv]; exact Finset.mem_univ x
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private lemma conj_eq_of_vals {r g c : P} (hc : ∀ j : Fin 5, g (c j) = c (r j)) :
    c * r * c⁻¹ = g := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Equiv.ext fun j => ?_
  exact (Equiv.Perm.mul_apply c r j).trans ((hc j).symm.trans (Equiv.Perm.mul_apply g c j).symm)

private lemma main_aux : ∀ (g : P) (_hg : Equiv.Perm.sign g = 1),
    ∃ a b : P, Equiv.Perm.sign a = 1 ∧ Equiv.Perm.sign b = 1 ∧
      a * b * a⁻¹ * b⁻¹ = g := by
  intro g hg
  by_cases hg1 : g = 1
  · subst hg1
    exact ⟨1, 1, by simp, by simp, by simp⟩
  have hmoved : ∃ v₀ : Fin 5, g v₀ ≠ v₀ := by
    by_contra hfix
    push Not at hfix
    exact hg1 (Equiv.ext hfix)
  obtain ⟨v₀, hv₀⟩ := hmoved
  let v₁ : Fin 5 := g v₀
  have h01 : v₀ ≠ v₁ := Ne.symm hv₀
  by_cases h2cyc : g v₁ = v₀
  · have hnot_swap : ¬ (∀ x : Fin 5, x ≠ v₀ → x ≠ v₁ → g x = x) := by
      intro hfix
      have hgeq : g = Equiv.swap v₀ v₁ := by
        ext x
        by_cases hx0 : x = v₀
        · subst hx0; simp [v₁, Equiv.swap_apply_left]
        · by_cases hx1 : x = v₁
          · subst hx1; simp [h2cyc, Equiv.swap_apply_right]
          · simp [hfix x hx0 hx1, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
      rw [hgeq, Equiv.Perm.sign_swap h01] at hg
      exact absurd hg (by decide)
    push Not at hnot_swap
    obtain ⟨v₂, hv20, hv21, hv2g⟩ := hnot_swap
    let v₃ : Fin 5 := g v₂
    have h02 : v₀ ≠ v₂ := Ne.symm hv20
    have h12 : v₁ ≠ v₂ := Ne.symm hv21
    have h23 : v₂ ≠ v₃ := Ne.symm hv2g
    have h03 : v₀ ≠ v₃ := fun h => h12 (g.injective (h2cyc.trans h))
    have h13 : v₁ ≠ v₃ := fun h => h02 (g.injective h)
    obtain ⟨v₄, h04, h14, h24, h34⟩ := exists_fresh4 v₀ v₁ v₂ v₃
    have hex := five_exhaust h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    have hg3_cases : g v₃ = v₂ ∨ g v₃ = v₄ := by
      rcases hex (g v₃) with h | h | h | h | h
      · exact absurd (g.injective (h.trans h2cyc.symm)) h13.symm
      · exact absurd (g.injective h) h03.symm
      · exact Or.inl h
      · exact absurd (g.injective h) h23.symm
      · exact Or.inr h
    have hg3 : g v₃ = v₂ := by
      rcases hg3_cases with h | h34g
      · exact h
      · have hg4 : g v₄ = v₂ := by
          rcases hex (g v₄) with h | h | h | h | h
          · exact absurd (g.injective (h.trans h2cyc.symm)) h14.symm
          · exact absurd (g.injective h) h04.symm
          · exact h
          · exact absurd (g.injective h) h24.symm
          · exact absurd (g.injective (h.trans h34g.symm)) h34.symm
        have hgeq : g = Equiv.swap v₀ v₁ * (Equiv.swap v₂ v₃ * Equiv.swap v₃ v₄) := by
          refine Equiv.ext fun x => ?_
          rcases hex x with rfl | rfl | rfl | rfl | rfl <;>
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def,
              h01.symm, h02, h02.symm, h03, h03.symm, h04, h04.symm,
              h12, h12.symm, h13, h13.symm, h14, h14.symm,
              h23, h23.symm, h24, h24.symm, h34.symm, ↓reduceIte]
          · rfl
          · exact h2cyc
          · rfl
          · exact h34g
          · exact hg4
        rw [hgeq, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul,
          Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h23, Equiv.Perm.sign_swap h34] at hg
        exact absurd hg (by decide)
    have hg4 : g v₄ = v₄ := by
      rcases hex (g v₄) with h | h | h | h | h
      · exact absurd (g.injective (h.trans h2cyc.symm)) h14.symm
      · exact absurd (g.injective h) h04.symm
      · exact absurd (g.injective (h.trans hg3.symm)) h34.symm
      · exact absurd (g.injective h) h24.symm
      · exact h
    obtain ⟨c, hc0, hc1, hc2, hc3, hc4⟩ :=
      perm_of_five h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    refine exists_comm_of_conj rep22 g rep22_comm ⟨c, conj_eq_of_vals fun j => ?_⟩
    fin_cases j
    · change g (c 0) = c (rep22 0); rw [hc0, show rep22 0 = 1 by decide, hc1]
    · change g (c 1) = c (rep22 1); rw [hc1, show rep22 1 = 0 by decide, hc0, h2cyc]
    · change g (c 2) = c (rep22 2); rw [hc2, show rep22 2 = 3 by decide, hc3]
    · change g (c 3) = c (rep22 3); rw [hc3, show rep22 3 = 2 by decide, hc2, hg3]
    · change g (c 4) = c (rep22 4); rw [hc4, show rep22 4 = 4 by decide, hc4, hg4]
  · let v₂ : Fin 5 := g v₁
    have h02 : v₀ ≠ v₂ := Ne.symm h2cyc
    have h12 : v₁ ≠ v₂ := fun h => h01 (g.injective h)
    by_cases h3cyc : g v₂ = v₀
    · obtain ⟨v₃, v₄, h03, h13, h23, h04, h14, h24, h34⟩ := exists_fresh3 v₀ v₁ v₂
      have hex := five_exhaust h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      have hg3_cases : g v₃ = v₃ ∨ g v₃ = v₄ := by
        rcases hex (g v₃) with h | h | h | h | h
        · exact absurd (g.injective (h.trans h3cyc.symm)) h23.symm
        · exact absurd (g.injective h) h03.symm
        · exact absurd (g.injective h) h13.symm
        · exact Or.inl h
        · exact Or.inr h
      have hg3 : g v₃ = v₃ := by
        rcases hg3_cases with h | h34g
        · exact h
        · have hg4 : g v₄ = v₃ := by
            rcases hex (g v₄) with h | h | h | h | h
            · exact absurd (g.injective (h.trans h3cyc.symm)) h24.symm
            · exact absurd (g.injective h) h04.symm
            · exact absurd (g.injective h) h14.symm
            · exact h
            · exact absurd (g.injective (h.trans h34g.symm)) h34.symm
          have hgeq : g = (Equiv.swap v₀ v₁ * Equiv.swap v₁ v₂) * Equiv.swap v₃ v₄ := by
            refine Equiv.ext fun x => ?_
            rcases hex x with rfl | rfl | rfl | rfl | rfl <;>
              simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def,
                h01, h01.symm, h02, h02.symm, h03, h03.symm, h04, h04.symm,
                h12.symm, h13, h13.symm, h14, h14.symm,
                h23, h23.symm, h24, h24.symm, h34.symm, ↓reduceIte]
            · rfl
            · rfl
            · exact h3cyc
            · exact h34g
            · exact hg4
          rw [hgeq, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul,
            Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12, Equiv.Perm.sign_swap h34] at hg
          exact absurd hg (by decide)
      have hg4 : g v₄ = v₄ := by
        rcases hex (g v₄) with h | h | h | h | h
        · exact absurd (g.injective (h.trans h3cyc.symm)) h24.symm
        · exact absurd (g.injective h) h04.symm
        · exact absurd (g.injective h) h14.symm
        · exact absurd (g.injective (h.trans hg3.symm)) h34.symm
        · exact h
      obtain ⟨c, hc0, hc1, hc2, hc3, hc4⟩ :=
        perm_of_five h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      refine exists_comm_of_conj rep3 g rep3_comm ⟨c, conj_eq_of_vals fun j => ?_⟩
      fin_cases j
      · change g (c 0) = c (rep3 0); rw [hc0, show rep3 0 = 1 by decide, hc1]
      · change g (c 1) = c (rep3 1); rw [hc1, show rep3 1 = 2 by decide, hc2]
      · change g (c 2) = c (rep3 2); rw [hc2, show rep3 2 = 0 by decide, hc0, h3cyc]
      · change g (c 3) = c (rep3 3); rw [hc3, show rep3 3 = 3 by decide, hc3, hg3]
      · change g (c 4) = c (rep3 4); rw [hc4, show rep3 4 = 4 by decide, hc4, hg4]
    · let v₃ : Fin 5 := g v₂
      have h03 : v₀ ≠ v₃ := Ne.symm h3cyc
      have h13 : v₁ ≠ v₃ := fun h => h02 (g.injective h)
      have h23 : v₂ ≠ v₃ := fun h => h12 (g.injective h)
      obtain ⟨v₄, h04, h14, h24, h34⟩ := exists_fresh4 v₀ v₁ v₂ v₃
      have hex := five_exhaust h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      have hg3_cases : g v₃ = v₀ ∨ g v₃ = v₄ := by
        rcases hex (g v₃) with h | h | h | h | h
        · exact Or.inl h
        · exact absurd (g.injective h) h03.symm
        · exact absurd (g.injective h) h13.symm
        · exact absurd (g.injective h) h23.symm
        · exact Or.inr h
      have hg3 : g v₃ = v₄ := by
        rcases hg3_cases with h4cyc | h
        · have hg4 : g v₄ = v₄ := by
            rcases hex (g v₄) with h | h | h | h | h
            · exact absurd (g.injective (h.trans h4cyc.symm)) h34.symm
            · exact absurd (g.injective h) h04.symm
            · exact absurd (g.injective h) h14.symm
            · exact absurd (g.injective h) h24.symm
            · exact h
          have hgeq : g = Equiv.swap v₀ v₁ * Equiv.swap v₁ v₂ * Equiv.swap v₂ v₃ := by
            refine Equiv.ext fun x => ?_
            rcases hex x with rfl | rfl | rfl | rfl | rfl <;>
              simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def,
                h01, h01.symm, h02, h02.symm, h03, h03.symm, h04.symm,
                h12, h12.symm, h13, h13.symm, h14.symm,
                h23.symm, h24.symm, h34.symm, ↓reduceIte]
            · rfl
            · rfl
            · rfl
            · exact h4cyc
            · exact hg4
          rw [hgeq, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul,
            Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12, Equiv.Perm.sign_swap h23] at hg
          exact absurd hg (by decide)
        · exact h
      have hg4 : g v₄ = v₀ := by
        rcases hex (g v₄) with h | h | h | h | h
        · exact h
        · exact absurd (g.injective h) h04.symm
        · exact absurd (g.injective h) h14.symm
        · exact absurd (g.injective h) h24.symm
        · exact absurd (g.injective (h.trans hg3.symm)) h34.symm
      obtain ⟨c, hc0, hc1, hc2, hc3, hc4⟩ :=
        perm_of_five h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      refine exists_comm_of_conj rep5 g rep5_comm ⟨c, conj_eq_of_vals fun j => ?_⟩
      fin_cases j
      · change g (c 0) = c (rep5 0); rw [hc0, show rep5 0 = 1 by decide, hc1]
      · change g (c 1) = c (rep5 1); rw [hc1, show rep5 1 = 2 by decide, hc2]
      · change g (c 2) = c (rep5 2); rw [hc2, show rep5 2 = 3 by decide, hc3]
      · change g (c 3) = c (rep5 3); rw [hc3, show rep5 3 = 4 by decide, hc4, hg3]
      · change g (c 4) = c (rep5 4); rw [hc4, show rep5 4 = 0 by decide, hc0, hg4]

end OMA.P_mse_2494916

theorem OMA.solution : type_of% @OMA.S_mse_2494916.main := OMA.P_mse_2494916.main_aux
