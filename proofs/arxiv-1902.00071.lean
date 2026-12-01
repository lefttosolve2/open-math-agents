import OMAStatements.S_arxiv_1902_00071
-- Credit: @Oceanswave

/-!
Double-counting pairs `(B, j)` with `i, j ∈ B` over all `b`-element batches `B` containing `i`
shows that `i` appears in `C(n-1, b-1)` batches and each `j ≠ i` appears in `C(n-2, b-2)`
batches (or `0` when `b = 1`), yielding Theorem 2's simple expected-smoothness bound.
-/

open OMA.S_arxiv_1902_00071 (expectedSmoothness simpleBound)

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_00071.main := by
  intro n b hn hb1 hbn L LB hLB
  let S : Fin n → Finset (Finset (Fin n)) :=
    fun i => (Finset.univ.powersetCard b).filter fun B => i ∈ B
  have hcard1 : ∀ i : Fin n, (S i).card = (n - 1).choose (b - 1) := by
    intro i
    have h := Finset.card_nbij' (s := S i)
      (t := (Finset.univ.erase i).powersetCard (b - 1))
      (fun B => B.erase i) (fun A => insert i A)
      (fun B hB => by
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and] at hB ⊢
        exact ⟨Finset.erase_subset_erase i (Finset.subset_univ B),
          by rw [Finset.card_erase_of_mem hB.2, hB.1]⟩)
      (fun A hA => by
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
        have hiA : i ∉ A := fun h => Finset.notMem_erase i Finset.univ (hA.1 h)
        exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hiA, hA.2]; omega⟩,
          Finset.mem_insert_self i A⟩)
      (fun B hB => by
        simp only [S, Finset.mem_coe, Finset.mem_filter] at hB
        exact Finset.insert_erase hB.2)
      (fun A hA => by
        simp only [Finset.mem_coe, Finset.mem_powersetCard] at hA
        exact Finset.erase_insert (fun h => Finset.notMem_erase i Finset.univ (hA.1 h)))
    rw [h, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hcard2 : ∀ i j : Fin n, j ≠ i →
      ((S i).filter fun B => j ∈ B).card =
        if b = 1 then 0 else (n - 2).choose (b - 2) := by
    intro i j hji
    by_cases hb_eq : b = 1
    · rw [if_pos hb_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro B hB
      simp only [S, Finset.mem_filter, Finset.mem_powersetCard, hb_eq] at hB
      rcases Finset.card_eq_one.mp hB.1.1.2 with ⟨a, rfl⟩
      exact hji ((Finset.mem_singleton.mp hB.2).trans (Finset.mem_singleton.mp hB.1.2).symm)
    · rw [if_neg hb_eq]
      have h := Finset.card_nbij' (s := (S i).filter fun B => j ∈ B)
        (t := ((Finset.univ.erase i).erase j).powersetCard (b - 2))
        (fun B => (B.erase i).erase j) (fun A => insert i (insert j A))
        (fun B hB => by
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
          have hjBi : j ∈ B.erase i := Finset.mem_erase.mpr ⟨hji, hB.2⟩
          refine ⟨Finset.erase_subset_erase j (Finset.erase_subset_erase i (Finset.subset_univ B)),
            ?_⟩
          rw [Finset.card_erase_of_mem hjBi, Finset.card_erase_of_mem hB.1.2, hB.1.1.2]
          omega)
        (fun A hA => by
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
          have hjA : j ∉ A := fun h => Finset.notMem_erase j _ (hA.1 h)
          have hiA : i ∉ A := fun h =>
            Finset.notMem_erase i Finset.univ (Finset.mem_of_mem_erase (hA.1 h))
          have hi_jA : i ∉ insert j A := by
            intro h
            rcases Finset.mem_insert.mp h with hij | hia
            · exact hji hij.symm
            · exact hiA hia
          refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i _⟩,
            Finset.mem_insert_of_mem (Finset.mem_insert_self j A)⟩
          rw [Finset.card_insert_of_notMem hi_jA, Finset.card_insert_of_notMem hjA, hA.2]
          omega)
        (fun B hB => by
          simp only [S, Finset.mem_coe, Finset.mem_filter] at hB
          have hjBi : j ∈ B.erase i := Finset.mem_erase.mpr ⟨hji, hB.2⟩
          dsimp only
          rw [Finset.insert_erase hjBi, Finset.insert_erase hB.1.2])
        (fun A hA => by
          simp only [Finset.mem_coe, Finset.mem_powersetCard] at hA
          have hjA : j ∉ A := fun h => Finset.notMem_erase j _ (hA.1 h)
          have hiA : i ∉ A := fun h =>
            Finset.notMem_erase i Finset.univ (Finset.mem_of_mem_erase (hA.1 h))
          have hi_jA : i ∉ insert j A := by
            intro h
            rcases Finset.mem_insert.mp h with hij | hia
            · exact hji hij.symm
            · exact hiA hia
          dsimp only
          rw [Finset.erase_insert hi_jA, Finset.erase_insert hjA])
      have hj_ui : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      rw [h, Finset.card_powersetCard, Finset.card_erase_of_mem hj_ui,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      congr 1
  let C : ℝ := ((n - 1).choose (b - 1) : ℝ)
  let c₂ : ℝ := if b = 1 then 0 else ((n - 2).choose (b - 2) : ℝ)
  have hC_pos : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hratio : c₂ * ((n : ℝ) - 1) = ((b : ℝ) - 1) * C := by
    by_cases hb_eq : b = 1
    · simp [c₂, hb_eq]
    · simp only [c₂, if_neg hb_eq]
      have hnat : (n - 2 + 1) * (n - 2).choose (b - 2) =
          (n - 2 + 1).choose (b - 2 + 1) * (b - 2 + 1) :=
        Nat.add_one_mul_choose_eq (n - 2) (b - 2)
      have hn_eq : n - 2 + 1 = n - 1 := by omega
      have hb_eq2 : b - 2 + 1 = b - 1 := by omega
      rw [hn_eq, hb_eq2] at hnat
      have hcast : ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (b - 2) : ℝ) =
          ((n - 1).choose (b - 1) : ℝ) * ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hcast
      rw [mul_comm, hcast, mul_comm]
  have hsb : ((n : ℝ) - 1) * (b : ℝ) * simpleBound n b L =
      ((b : ℝ) - 1) * (∑ j : Fin n, L j) + ((n : ℝ) - (b : ℝ)) * (⨆ j : Fin n, L j) := by
    unfold simpleBound
    have h1 : ((n : ℝ) - 1) * (b : ℝ) *
        (((n : ℝ) / (b : ℝ)) * (((b : ℝ) - 1) / ((n : ℝ) - 1)) * ((1 / (n : ℝ)) * ∑ i, L i)) =
        ((b : ℝ) - 1) * ∑ i, L i := by
      have hnb : (b : ℝ) * ((n : ℝ) / (b : ℝ)) = (n : ℝ) := mul_div_cancel₀ _ hb_pos.ne'
      have hnn : (n : ℝ) * (1 / (n : ℝ)) = 1 := by rw [one_div, mul_inv_cancel₀ hn_pos.ne']
      have hnm : ((n : ℝ) - 1) * (((b : ℝ) - 1) / ((n : ℝ) - 1)) = (b : ℝ) - 1 :=
        mul_div_cancel₀ _ hn1_pos.ne'
      calc ((n : ℝ) - 1) * (b : ℝ) *
            (((n : ℝ) / (b : ℝ)) * (((b : ℝ) - 1) / ((n : ℝ) - 1)) * ((1 / (n : ℝ)) * ∑ i, L i))
          = ((b : ℝ) * ((n : ℝ) / (b : ℝ))) * (1 / (n : ℝ)) *
              (((n : ℝ) - 1) * (((b : ℝ) - 1) / ((n : ℝ) - 1))) * ∑ i, L i := by ring
        _ = (n : ℝ) * (1 / (n : ℝ)) * ((b : ℝ) - 1) * ∑ i, L i := by rw [hnb, hnm]
        _ = ((b : ℝ) - 1) * ∑ i, L i := by rw [hnn, one_mul]
    have h2 : ((n : ℝ) - 1) * (b : ℝ) *
        ((1 / (b : ℝ)) * (((n : ℝ) - (b : ℝ)) / ((n : ℝ) - 1)) * ⨆ i : Fin n, L i) =
        ((n : ℝ) - (b : ℝ)) * ⨆ i : Fin n, L i := by
      have hbb : (b : ℝ) * (1 / (b : ℝ)) = 1 := by rw [one_div, mul_inv_cancel₀ hb_pos.ne']
      have hnm : ((n : ℝ) - 1) * (((n : ℝ) - (b : ℝ)) / ((n : ℝ) - 1)) = (n : ℝ) - (b : ℝ) :=
        mul_div_cancel₀ _ hn1_pos.ne'
      calc ((n : ℝ) - 1) * (b : ℝ) *
            ((1 / (b : ℝ)) * (((n : ℝ) - (b : ℝ)) / ((n : ℝ) - 1)) * ⨆ i : Fin n, L i)
          = ((b : ℝ) * (1 / (b : ℝ))) *
              (((n : ℝ) - 1) * (((n : ℝ) - (b : ℝ)) / ((n : ℝ) - 1))) * ⨆ i : Fin n, L i := by
              ring
        _ = ((n : ℝ) - (b : ℝ)) * ⨆ i : Fin n, L i := by rw [hbb, hnm, one_mul]
    rw [mul_add, h1, h2]
  have hpoint : ∀ i : Fin n, ∑ B ∈ S i, LB B ≤ C * simpleBound n b L := by
    intro i
    have hsum_le : ∑ B ∈ S i, LB B ≤ (1 / (b : ℝ)) * ∑ B ∈ S i, ∑ j ∈ B, L j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun B hB => ?_
      exact hLB B (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
    have hswap : ∑ B ∈ S i, ∑ j ∈ B, L j =
        C * L i + c₂ * ((∑ j : Fin n, L j) - L i) := by
      have h1 : ∑ B ∈ S i, ∑ j ∈ B, L j =
          ∑ j : Fin n, (((S i).filter fun B => j ∈ B).card : ℝ) * L j := by
        calc ∑ B ∈ S i, ∑ j ∈ B, L j
            = ∑ B ∈ S i, ∑ j : Fin n, if j ∈ B then L j else 0 := by
                refine Finset.sum_congr rfl fun B _ => ?_
                rw [← Finset.sum_filter]
                exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
          _ = ∑ j : Fin n, ∑ B ∈ S i, if j ∈ B then L j else 0 := Finset.sum_comm
          _ = ∑ j : Fin n, (((S i).filter fun B => j ∈ B).card : ℝ) * L j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hself : ((S i).filter fun B => i ∈ B) = S i := by
        ext B; simp only [S, Finset.mem_filter]; tauto
      have herase : ∑ j ∈ Finset.univ.erase i,
          (((S i).filter fun B => j ∈ B).card : ℝ) * L j =
          c₂ * ∑ j ∈ Finset.univ.erase i, L j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hcard2 i j (Finset.ne_of_mem_erase hj)]
        by_cases hb_eq : b = 1 <;> simp [c₂, hb_eq]
      have hrest : ∑ j ∈ Finset.univ.erase i, L j = (∑ j : Fin n, L j) - L i := by
        have htot := Finset.add_sum_erase Finset.univ L (Finset.mem_univ i)
        linarith
      rw [hself, hcard1 i, herase, hrest]
    have hLi : L i ≤ ⨆ j : Fin n, L j := le_ciSup (Set.finite_range L).bddAbove i
    have hnb_nn : (0 : ℝ) ≤ (n : ℝ) - (b : ℝ) := by
      have : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
      linarith
    have hscaled : ((n : ℝ) - 1) * (∑ B ∈ S i, ∑ j ∈ B, L j) ≤
        ((n : ℝ) - 1) * (b : ℝ) * (C * simpleBound n b L) := by
      rw [hswap]
      have hlhs : ((n : ℝ) - 1) * (C * L i + c₂ * ((∑ j : Fin n, L j) - L i)) =
          C * (((b : ℝ) - 1) * (∑ j : Fin n, L j) + ((n : ℝ) - (b : ℝ)) * L i) := by
        linear_combination ((∑ j : Fin n, L j) - L i) * hratio
      have hrhs : ((n : ℝ) - 1) * (b : ℝ) * (C * simpleBound n b L) =
          C * (((b : ℝ) - 1) * (∑ j : Fin n, L j) + ((n : ℝ) - (b : ℝ)) * (⨆ j : Fin n, L j)) := by
        linear_combination C * hsb
      rw [hlhs, hrhs]
      have hterm : ((n : ℝ) - (b : ℝ)) * L i ≤ ((n : ℝ) - (b : ℝ)) * ⨆ j : Fin n, L j :=
        mul_le_mul_of_nonneg_left hLi hnb_nn
      exact mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
    have hdiv_le : ∑ B ∈ S i, ∑ j ∈ B, L j ≤ (b : ℝ) * (C * simpleBound n b L) := by
      rw [mul_assoc] at hscaled
      exact le_of_mul_le_mul_left hscaled hn1_pos
    calc ∑ B ∈ S i, LB B
        ≤ (1 / (b : ℝ)) * ∑ B ∈ S i, ∑ j ∈ B, L j := hsum_le
      _ ≤ (1 / (b : ℝ)) * ((b : ℝ) * (C * simpleBound n b L)) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = C * simpleBound n b L := by rw [← mul_assoc, one_div, inv_mul_cancel₀ hb_pos.ne', one_mul]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsup : ⨆ i : Fin n, ∑ B ∈ S i, LB B ≤ C * simpleBound n b L := ciSup_le hpoint
  unfold expectedSmoothness
  calc (1 / C) * (⨆ i : Fin n, ∑ B ∈ S i, LB B)
      ≤ (1 / C) * (C * simpleBound n b L) :=
        mul_le_mul_of_nonneg_left hsup (by positivity)
    _ = simpleBound n b L := by rw [← mul_assoc, one_div, inv_mul_cancel₀ hC_pos.ne', one_mul]
