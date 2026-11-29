import OMAReductions.R_Erdos872_erdos_872_parts_i_R1

-- Credit: @Oceanswave
/-! Minimax strategy-invariant soundness and pure-`ℕ` linear bridge (`Erdos872.erdos_872.parts.i.R1.H1`). -/

open Filter
open scoped Classical

private lemma not_nonempty_legalMoves_of_pool_empty {n : ℕ} {p : Erdos872.GamePos n}
    (h : p.pool.card = 0) : ¬ (Erdos872.legalMoves p).Nonempty := by
  rintro ⟨x, hx⟩
  have hxpool : x ∈ p.pool := (Erdos872.mem_legalMoves.mp hx).1
  have hpos : 0 < p.pool.card := Finset.card_pos.mpr ⟨x, hxpool⟩
  omega

private lemma gameValueAux_ge_of_inv {n T : ℕ}
    (Inv : Erdos872.GamePos n → Prop) (σ : Erdos872.GamePos n → ℕ)
    (hstep : ∀ p : Erdos872.GamePos n, Inv p →
      ((Erdos872.legalMoves p).Nonempty →
        σ p ∈ Erdos872.legalMoves p ∧
        let p₁ := Erdos872.applyMove p (σ p)
        ((Erdos872.legalMoves p₁).Nonempty →
          ∀ y ∈ Erdos872.legalMoves p₁, Inv (Erdos872.applyMove p₁ y)) ∧
        (¬ (Erdos872.legalMoves p₁).Nonempty → T ≤ p₁.claimed.card)) ∧
      (¬ (Erdos872.legalMoves p).Nonempty → T ≤ p.claimed.card)) :
    ∀ fuel : ℕ, ∀ p : Erdos872.GamePos n, p.pool.card ≤ fuel → Inv p →
      T ≤ Erdos872.gameValueAux fuel true p := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro k ih p hpool hInv
  match k with
  | 0 =>
    have hempty : ¬ (Erdos872.legalMoves p).Nonempty :=
      not_nonempty_legalMoves_of_pool_empty (by omega)
    simpa [Erdos872.gameValueAux] using (hstep p hInv).2 hempty
  | m + 1 =>
    simp only [Erdos872.gameValueAux, Bool.not_true, ite_true]
    split_ifs with hmoves
    · obtain ⟨hσ, hshort, hterm₁⟩ := (hstep p hInv).1 hmoves
      set p₁ := Erdos872.applyMove p (σ p)
      have hσpool : σ p ∈ p.pool := (Erdos872.mem_legalMoves.mp hσ).1
      have hp₁_card : p₁.pool.card ≤ m := by
        have h1 : (p.pool.erase (σ p)).card = p.pool.card - 1 := Finset.card_erase_of_mem hσpool
        have hpos : 0 < p.pool.card := Finset.card_pos.mpr ⟨σ p, hσpool⟩
        show (p.pool.erase (σ p)).card ≤ m
        omega
      have hmem_max : Erdos872.gameValueAux m false p₁ ∈
          (Erdos872.legalMoves p).image (fun x => Erdos872.gameValueAux m false (Erdos872.applyMove p x)) :=
        Finset.mem_image.mpr ⟨σ p, hσ, rfl⟩
      have hle_max : Erdos872.gameValueAux m false p₁ ≤
          ((Erdos872.legalMoves p).image (fun x => Erdos872.gameValueAux m false (Erdos872.applyMove p x))).max'
            (hmoves.image _) :=
        Finset.le_max' _ _ hmem_max
      refine le_trans ?_ hle_max
      match m with
      | 0 =>
        have hempty₁ : ¬ (Erdos872.legalMoves p₁).Nonempty :=
          not_nonempty_legalMoves_of_pool_empty (by omega)
        simpa [Erdos872.gameValueAux] using hterm₁ hempty₁
      | m' + 1 =>
        simp only [Erdos872.gameValueAux, Bool.not_false, Bool.false_eq_true, ite_false]
        split_ifs with hmoves₁
        · refine Finset.le_min' _ _ _ ?_
          intro v hv
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
          have hypool : y ∈ p₁.pool := (Erdos872.mem_legalMoves.mp hy).1
          have hp₂_card : (Erdos872.applyMove p₁ y).pool.card ≤ m' := by
            have h1 : (p₁.pool.erase y).card = p₁.pool.card - 1 := Finset.card_erase_of_mem hypool
            have hpos : 0 < p₁.pool.card := Finset.card_pos.mpr ⟨y, hypool⟩
            show (p₁.pool.erase y).card ≤ m'
            omega
          exact ih m' (by omega) (Erdos872.applyMove p₁ y) hp₂_card (hshort hmoves₁ y hy)
        · exact hterm₁ hmoves₁
    · exact (hstep p hInv).2 hmoves

theorem OMA.solution : OMA.R_Erdos872_erdos_872_parts_i_R1.H1 := by
  rintro ⟨K, N, hK, hmain⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine ⟨(1 : ℝ) / (K : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨T, hKT, Inv, σ, hstart, hstep⟩ := hmain n hn
  have hTL : T ≤ Erdos872.L n :=
    gameValueAux_ge_of_inv Inv σ hstep (Erdos872.startPos n).pool.card (Erdos872.startPos n) le_rfl hstart
  have hKT_r : (n : ℝ) ≤ (K : ℝ) * (T : ℝ) := by exact_mod_cast hKT
  have hTL_r : (T : ℝ) ≤ (Erdos872.L n : ℝ) := by exact_mod_cast hTL
  have hdiv : (1 : ℝ) / (K : ℝ) * (n : ℝ) ≤ (T : ℝ) := by
    rw [one_div, inv_mul_le_iff₀ hK_pos]
    exact hKT_r
  exact hdiv.trans hTL_r
