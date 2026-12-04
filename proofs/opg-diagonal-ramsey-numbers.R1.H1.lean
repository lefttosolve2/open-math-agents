import OMAReductions.R_opg_diagonal_ramsey_numbers_R1

-- Credit: @Oceanswave

/-!
# Proof of `opg-diagonal-ramsey-numbers.R1.H1`

Establishes the existence of `lim_{k → ∞} diagonalRamsey k ^ (1 / k)` from the unit-fraction
Cauchy criterion on `Real.log (diagonalRamsey k) / k`:
1. Proves finite off-diagonal Ramsey's theorem by double induction (`N₁ + N₂ + 1`), ensuring the
   defining set of `diagonalRamsey k` is nonempty and hence `0 < diagonalRamsey k` for `1 ≤ k`.
2. Converts the unit-fraction hypothesis into `CauchySeq (fun k => Real.log (diagonalRamsey k) / k)`
   via `exists_nat_one_div_lt` and `Metric.cauchySeq_iff`.
3. Applies completeness of `ℝ` (`cauchySeq_tendsto_of_complete`), composes with `Real.continuous_exp`,
   and transfers back to `rpow` for `k ≥ 1` via `Real.rpow_def_of_pos`.
-/

open Filter Topology OMA.S_opg_diagonal_ramsey_numbers

private lemma extend_copy {V : Type} {G : SimpleGraph V} {s : ℕ} (v₀ : V)
    (f : Fin s → V) (hf_adj : ∀ i j, i ≠ j → G.Adj (f i) (f j))
    (hf_inj : Function.Injective f) (hv₀ : ∀ i, G.Adj v₀ (f i)) :
    (⊤ : SimpleGraph (Fin (s + 1))).IsContained G := by
  refine ⟨⟨⟨Fin.cases v₀ f, ?_⟩, ?_⟩⟩
  · intro a b hab
    rw [SimpleGraph.top_adj] at hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ j =>
        simp only [Fin.cases_zero, Fin.cases_succ]
        exact hv₀ j
    | succ i =>
      cases b using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero, Fin.cases_succ]
        exact G.adj_symm (hv₀ i)
      | succ j =>
        simp only [Fin.cases_succ]
        exact hf_adj i j (fun h => hab (congrArg Fin.succ h))
  · intro a b hab
    change Fin.cases (motive := fun _ => V) v₀ f a = Fin.cases (motive := fun _ => V) v₀ f b at hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [Fin.cases_zero, Fin.cases_succ] at hab
        exact absurd hab (G.ne_of_adj (hv₀ j))
    | succ i =>
      cases b using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero, Fin.cases_succ] at hab
        exact absurd hab.symm (G.ne_of_adj (hv₀ i))
      | succ j =>
        simp only [Fin.cases_succ] at hab
        exact congrArg Fin.succ (hf_inj hab)

private theorem ramsey_exists (s : ℕ) : ∀ t : ℕ, ∃ N : ℕ,
    ∀ (V : Type) [Fintype V], N ≤ Fintype.card V → ∀ (C : SimpleGraph V),
      (⊤ : SimpleGraph (Fin s)).IsContained C ∨ (⊤ : SimpleGraph (Fin t)).IsContained Cᶜ := by
  induction s with
  | zero =>
    intro t
    refine ⟨0, fun V _ _ C =>
      Or.inl ⟨⟨⟨Fin.elim0, by intro a; exact Fin.elim0 a⟩, by intro a; exact Fin.elim0 a⟩⟩⟩
  | succ s ihs =>
    intro t
    induction t with
    | zero =>
      refine ⟨0, fun V _ _ C =>
        Or.inr ⟨⟨⟨Fin.elim0, by intro a; exact Fin.elim0 a⟩, by intro a; exact Fin.elim0 a⟩⟩⟩
    | succ t iht =>
      obtain ⟨N₁, hN₁⟩ := ihs (t + 1)
      obtain ⟨N₂, hN₂⟩ := iht
      refine ⟨N₁ + N₂ + 1, fun V _ hcard C => ?_⟩
      classical
      have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v₀⟩ := hne
      let U : Finset V := Finset.univ.erase v₀
      let A : Finset V := U.filter (fun w => C.Adj v₀ w)
      let B : Finset V := U.filter (fun w => ¬ C.Adj v₀ w)
      have hsum : A.card + B.card = U.card :=
        Finset.card_filter_add_card_filter_not (fun w => C.Adj v₀ w)
      have hU : U.card = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
      have hsplit : N₁ ≤ A.card ∨ N₂ ≤ B.card := by omega
      rcases hsplit with hA | hB
      · have hcardA : N₁ ≤ Fintype.card {w : V // w ∈ A} := by
          rw [Fintype.card_coe]
          exact hA
        rcases hN₁ {w : V // w ∈ A} hcardA (C.comap Subtype.val) with h1 | h2
        · obtain ⟨f⟩ := h1
          exact Or.inl (extend_copy v₀ (fun i => (f i).val)
            (fun i j hij => f.toHom.map_rel ((SimpleGraph.top_adj i j).mpr hij))
            (by intro i j hij; exact f.injective (Subtype.ext hij))
            (fun i => (Finset.mem_filter.mp (f i).prop).2))
        · obtain ⟨f⟩ := h2
          refine Or.inr ⟨⟨⟨fun i => (f i).val, ?_⟩,
            by intro i j hij; exact f.injective (Subtype.ext hij)⟩⟩
          intro i j hij
          have hadj := f.toHom.map_rel hij
          rw [SimpleGraph.compl_adj] at hadj ⊢
          exact ⟨fun h => hadj.1 (Subtype.ext h), hadj.2⟩
      · have hcardB : N₂ ≤ Fintype.card {w : V // w ∈ B} := by
          rw [Fintype.card_coe]
          exact hB
        rcases hN₂ {w : V // w ∈ B} hcardB (C.comap Subtype.val) with h1 | h2
        · obtain ⟨f⟩ := h1
          exact Or.inl ⟨⟨⟨fun i => (f i).val, by intro i j hij; exact f.toHom.map_rel hij⟩,
            by intro i j hij; exact f.injective (Subtype.ext hij)⟩⟩
        · obtain ⟨f⟩ := h2
          refine Or.inr (extend_copy (G := Cᶜ) v₀ (fun i => (f i).val) ?_
            (by intro i j hij; exact f.injective (Subtype.ext hij)) ?_)
          · intro i j hij
            have hadj := f.toHom.map_rel ((SimpleGraph.top_adj i j).mpr hij)
            rw [SimpleGraph.compl_adj] at hadj ⊢
            exact ⟨fun h => hadj.1 (Subtype.ext h), hadj.2⟩
          · intro i
            have hmem := Finset.mem_filter.mp (f i).prop
            have hne' : (f i).val ≠ v₀ := (Finset.mem_erase.mp hmem.1).1
            exact (SimpleGraph.compl_adj C _ _).mpr ⟨hne'.symm, hmem.2⟩

private theorem diagonalRamsey_pos {k : ℕ} (hk : 1 ≤ k) : 0 < diagonalRamsey k := by
  have hne : {N : ℕ | ∀ C : SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin k)).IsContained C ∨
        (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ}.Nonempty := by
    obtain ⟨N, hN⟩ := ramsey_exists k k
    exact ⟨N, fun C => hN (Fin N) (by rw [Fintype.card_fin]) C⟩
  have hmem := csInf_mem hne
  by_contra h0
  have hz : diagonalRamsey k = 0 := by omega
  change ∀ C : SimpleGraph (Fin (diagonalRamsey k)),
    (⊤ : SimpleGraph (Fin k)).IsContained C ∨ (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ at hmem
  rw [hz] at hmem
  rcases hmem ⊥ with h1 | h2
  · obtain ⟨f⟩ := h1
    exact Fin.elim0 (f ⟨0, by omega⟩)
  · obtain ⟨f⟩ := h2
    exact Fin.elim0 (f ⟨0, by omega⟩)

theorem OMA.solution : OMA.R_opg_diagonal_ramsey_numbers_R1.H1 := by
  intro hcauchy
  let u : ℕ → ℝ := fun k => Real.log (diagonalRamsey k : ℝ) / (k : ℝ)
  have hu : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hcauchy m
    refine ⟨N, fun j hj k hk => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hN j k hj hk) hm
  obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨Real.exp L₀, ?_⟩
  have hexp : Tendsto (fun k : ℕ => Real.exp (u k)) atTop (𝓝 (Real.exp L₀)) :=
    (Real.continuous_exp.tendsto L₀).comp hL₀
  have hev : (fun k : ℕ => Real.exp (u k)) =ᶠ[atTop]
      (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hpos : (0 : ℝ) < (diagonalRamsey k : ℝ) := Nat.cast_pos.mpr (diagonalRamsey_pos hk)
    rw [Real.rpow_def_of_pos hpos, mul_one_div]
  exact hexp.congr' hev
