import OMAReductions.R_Erdos872_erdos_872_parts_i_R1

-- Step Erdos872.erdos_872.parts.i.R1.H1
-- Credit: @xor2k

open Filter Erdos872
open scoped Classical

private lemma prolonger_invariant_sound {n T : ℕ}
    (Inv : GamePos n → Prop) (σ : GamePos n → ℕ)
    (hInv : ∀ p : GamePos n, Inv p →
      ((legalMoves p).Nonempty →
        σ p ∈ legalMoves p ∧
        let p₁ := applyMove p (σ p)
        ((legalMoves p₁).Nonempty →
          ∀ y ∈ legalMoves p₁, Inv (applyMove p₁ y)) ∧
        (¬ (legalMoves p₁).Nonempty → T ≤ p₁.claimed.card)) ∧
      (¬ (legalMoves p).Nonempty → T ≤ p.claimed.card)) :
    ∀ (fuel : ℕ) (p : GamePos n), Inv p → p.pool.card ≤ fuel →
      T ≤ gameValueAux fuel true p := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro p hp hle
    have hspec := hInv p hp
    rcases fuel with _ | fuel
    · have hpool0 : p.pool = ∅ := Finset.card_eq_zero.mp (by omega)
      have hemp : ¬ (legalMoves p).Nonempty := by
        intro ⟨x, hx⟩
        have hxpool : x ∈ p.pool := (mem_legalMoves.mp hx).1
        rw [hpool0] at hxpool
        exact Finset.notMem_empty x hxpool
      simp only [gameValueAux]
      exact hspec.2 hemp
    · simp only [gameValueAux]
      by_cases hne : (legalMoves p).Nonempty
      · rw [dif_pos hne]
        simp only [↓reduceIte]
        obtain ⟨hσmem, hafter, hterm₁⟩ := hspec.1 hne
        set p₁ := applyMove p (σ p)
        have hσpool : σ p ∈ p.pool := (mem_legalMoves.mp hσmem).1
        have hp₁_card : p₁.pool.card = p.pool.card - 1 := Finset.card_erase_of_mem hσpool
        have hpool_pos : 0 < p.pool.card := Finset.card_pos.mpr ⟨σ p, hσpool⟩
        have hle₁ : p₁.pool.card ≤ fuel := by omega
        have hval_ge : T ≤ gameValueAux fuel false p₁ := by
          rcases fuel with _ | fuel'
          · have hpool1 : p₁.pool = ∅ := Finset.card_eq_zero.mp (by omega)
            have hemp1 : ¬ (legalMoves p₁).Nonempty := by
              intro ⟨y, hy⟩
              have hypool : y ∈ p₁.pool := (mem_legalMoves.mp hy).1
              rw [hpool1] at hypool
              exact Finset.notMem_empty y hypool
            simp only [gameValueAux]
            exact hterm₁ hemp1
          · simp only [gameValueAux]
            by_cases hne1 : (legalMoves p₁).Nonempty
            · rw [dif_pos hne1]
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine Finset.le_min' _ _ _ fun v hv => ?_
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
              have hypool : y ∈ p₁.pool := (mem_legalMoves.mp hy).1
              have hp₂_card : (applyMove p₁ y).pool.card = p₁.pool.card - 1 :=
                Finset.card_erase_of_mem hypool
              have hp₁_pos : 0 < p₁.pool.card := Finset.card_pos.mpr ⟨y, hypool⟩
              exact ih fuel' (by omega) (applyMove p₁ y) (hafter hne1 y hy) (by omega)
            · rw [dif_neg hne1]
              exact hterm₁ hne1
        have hmem_img : gameValueAux fuel false p₁ ∈
            (legalMoves p).image (fun x => gameValueAux fuel (!true) (applyMove p x)) :=
          Finset.mem_image.mpr ⟨σ p, hσmem, rfl⟩
        exact hval_ge.trans (Finset.le_max' _ _ hmem_img)
      · rw [dif_neg hne]
        exact hspec.2 hne

theorem OMA.solution : OMA.R_Erdos872_erdos_872_parts_i_R1.H1 := by
  rintro ⟨K, N, hK, hall⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine ⟨1 / (K : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨T, hT, Inv, σ, hstart, hInv⟩ := hall n hn
  have hL : T ≤ L n := prolonger_invariant_sound Inv σ hInv _ (startPos n) hstart le_rfl
  have hKT : n ≤ K * L n := hT.trans (Nat.mul_le_mul_left K hL)
  have hKTR : (n : ℝ) ≤ (K : ℝ) * (L n : ℝ) := by exact_mod_cast hKT
  rw [ge_iff_le, one_div, inv_mul_le_iff₀ hK_pos]
  exact hKTR
