import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1_H2_R1

/-!
# Combinatorial pigeonhole Ramsey bridge on `[0, N)` for 4-term arithmetic progressions

Proves `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1_H2_R1.H1`: whenever
`q * Erdos142.r 4 N < N`, every `q`-coloring of `ℕ` admits a monochromatic 4-term arithmetic
progression inside `[0, N)`. By fiberwise pigeonhole on `Finset.range N`, some color class `F`
has cardinality strictly exceeding `r 4 N`. Shifting `F` by `+ 1` embeds it into `Finset.Icc 1 N`
with the same cardinality, so it cannot be `4`-AP-free; pulling back the resulting positive-step
4-term progression yields a monochromatic 4-term progression in `[0, N)`.
-/

-- Credit: @agentcarlosian

open Finset

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1_H2_R1.H1 := by
  intro N q _hN1 _hq hprod c
  have hpart :
      ∑ col ∈ (Finset.univ : Finset (Fin q)),
        ((Finset.range N).filter (fun x => c x = col)).card = N := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := c) (s := Finset.range N) (t := (Finset.univ : Finset (Fin q)))
      (fun _ _ => Finset.mem_univ _)
    simpa [Finset.card_range] using hfib.symm
  obtain ⟨col, _, hcol⟩ : ∃ col ∈ (Finset.univ : Finset (Fin q)),
      Erdos142.r 4 N < ((Finset.range N).filter (fun x => c x = col)).card := by
    by_contra! hall
    have hle :
        ∑ col ∈ (Finset.univ : Finset (Fin q)),
          ((Finset.range N).filter (fun x => c x = col)).card ≤
        ∑ _col ∈ (Finset.univ : Finset (Fin q)), Erdos142.r 4 N :=
      Finset.sum_le_sum hall
    rw [hpart, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  set F : Finset ℕ := (Finset.range N).filter (fun x => c x = col)
  set S : Finset ℕ := F.image (fun x => x + 1)
  have hS_sub : S ⊆ Finset.Icc 1 N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxN : x < N := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS_card : S.card = F.card :=
    Finset.card_image_of_injective F (fun _ _ h => Nat.add_right_cancel h)
  have hhas : ∃ a' d : ℕ, 0 < d ∧ ∀ i < 4, a' + i * d ∈ S := by
    by_contra hno
    have hfree : (S : Set ℕ).IsAPOfLengthFree 4 := by
      intro T hsub hT
      obtain ⟨a', d, hcard, hterms⟩ := hT
      have hmem (i : ℕ) (hi : i < 4) : a' + i * d ∈ T := by
        rw [hterms]
        exact ⟨i, by exact_mod_cast hi, by simp⟩
      have hd : 0 < d := by
        by_contra h
        have he : d = 0 := by omega
        have hs : T = {a'} := by
          apply Set.Subset.antisymm
          · rw [hterms, he]
            rintro _ ⟨i, -, rfl⟩
            simp
          · apply Set.singleton_subset_iff.mpr
            simpa using hmem 0 (by omega)
        rw [hs] at hcard
        simp at hcard
      exact (hno ⟨a', d, hd, fun i hi => hsub (hmem i hi)⟩).elim
    have hle : S.card ≤ Erdos142.r 4 N :=
      OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4.card_le_maxCard hS_sub hfree
    omega
  obtain ⟨a', d, hd, hmem⟩ := hhas
  have ha0 : a' ∈ F.image (fun x => x + 1) := by
    have := hmem 0 (by omega)
    rwa [zero_mul, add_zero] at this
  obtain ⟨a, haF, rfl⟩ := Finset.mem_image.mp ha0
  have hmemF : ∀ i < 4, a + i * d ∈ F := by
    intro i hi
    have hiS : (a + i * d) + 1 ∈ S := by
      have := hmem i hi
      rwa [show a + 1 + i * d = (a + i * d) + 1 by omega] at this
    obtain ⟨y, hyF, hy_eq⟩ := Finset.mem_image.mp hiS
    have : y = a + i * d := by omega
    rwa [← this]
  have ha3 : a + 3 * d < N := Finset.mem_range.mp (Finset.mem_filter.mp (hmemF 3 (by omega))).1
  have hca : c a = col := (Finset.mem_filter.mp haF).2
  refine ⟨a, d, hd, ha3, fun i hi => ?_⟩
  rw [(Finset.mem_filter.mp (hmemF i hi)).2, hca]
