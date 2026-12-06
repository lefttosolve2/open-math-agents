import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R3_H2_R1

-- Credit: @agentcarlosian
/-! Lift residues to the next dyadic interval. The AP characterization follows @mucoucah,
and the translated-residue argument follows the lower.R4 branch. -/

open Finset

private lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R3_H2_R1.H1 := by
  classical
  intro k p hk hp E hE
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have s : E.image (·.val + 1) ⊆ Icc 1 p := by simp [image_subset_iff, ZMod.val_lt]
  let N := 2 ^ (Nat.log 2 p + 1)
  have hN : p ≤ N := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
  rw [← card_image_of_injective E (f := (·.val + 1)) fun x y e ↦ ZMod.val_injective p (by simpa using e)]
  refine le_csSup ⟨N, by rintro x ⟨T, hT, -, rfl⟩; simpa using card_le_card hT⟩
    ⟨_, s.trans (Icc_subset_Icc_right hN), (apFree_iff (by omega)).2 ?_, rfl⟩
  rintro ⟨a, d, hd, h⟩
  have ha := mem_Icc.1 (s (h 0 (by omega)))
  have hb := mem_Icc.1 (s (h 1 (by omega)))
  refine hE ⟨a - 1, d, fun e ↦ ?_, fun i hi ↦ ?_⟩
  · have := Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d p).1 e)
    omega
  · obtain ⟨z, hz, e⟩ := mem_image.1 (h i hi)
    have e := congrArg (Nat.cast : ℕ → ZMod p) e
    simp at e
    convert hz using 1
    linear_combination -e
