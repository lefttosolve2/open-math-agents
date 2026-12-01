import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R2_H2_R2

/-!
# An upper bound for progression-free subsets of `ZMod p`

Any subset `E` of `ZMod p` that contains no non-degenerate `k`-term arithmetic progression has
at most `r k p` elements, where `r k p` is the maximal size of a subset of `{1, …, p}` that
contains no non-trivial `k`-term arithmetic progression.

We translate `E` to the integer interval `{1, …, p}` via `x ↦ x.val + 1`. This map is injective,
so cardinalities agree, and it lies in `Icc 1 p`. A `k`-term arithmetic progression inside the
image pulls back to a non-degenerate progression in `E`: writing the progression as
`a + i * d` with `a ≥ 1` and `a + (k - 1) * d ≤ p`, the common difference satisfies `0 < d < p`,
so it is nonzero modulo `p`. Hence the image is progression-free, and its cardinality is one of
the candidates in the supremum defining `r k p`.
-/

namespace OMA

open Finset

theorem oma_zmod_bound : ∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    E.card ≤ Erdos142.r k p := by
  intro k p hk hp E hE
  haveI : NeZero p := NeZero.of_pos hp
  let S : Finset ℕ := E.image (fun x => x.val + 1)
  have hcard : S.card = E.card := by
    dsimp only [S]
    rw [Finset.card_image_of_injOn]
    intro x hx y hy hxy
    change x.val + 1 = y.val + 1 at hxy
    have : x.val = y.val := by omega
    exact ZMod.val_injective p this
  have hsub : S ⊆ Finset.Icc 1 p := by
    intro s hs
    simp only [S, Finset.mem_image] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    simp only [Finset.mem_Icc]
    constructor
    · omega
    · have hlt := ZMod.val_lt x
      omega
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    intro t ht hAP
    exfalso
    obtain ⟨a, d, hAd⟩ := hAP
    have hd : d ≠ 0 := by
      intro hd0
      have hset : t = {a} := by
        rw [Set.IsAPOfLengthWith.eq hAd]
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hd0, nsmul_zero, add_zero]
        constructor
        · rintro ⟨n, hn, rfl⟩
          rfl
        · intro hx
          exact ⟨0, ENat.natCast_lt_natCast.mpr (by omega), by rw [hx]⟩
      have hcard' := Set.IsAPOfLengthWith.card hAd
      rw [hset] at hcard'
      simp at hcard'
      have : k = 1 := ENat.natCast_inj.mp hcard'.symm
      omega
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have ha_mem : a ∈ t := by
      rw [Set.IsAPOfLengthWith.eq hAd]
      exact ⟨0, ENat.natCast_lt_natCast.mpr (by omega : 0 < k), by simp⟩
    have haS : a ∈ S := ht ha_mem
    have ha_ge : 1 ≤ a := (Finset.mem_Icc.mp (hsub haS)).1
    have hterm : ∀ i : ℕ, i < k → a + i * d ∈ S := by
      intro i hi
      have hmem_t : a + i • d ∈ t := by
        rw [Set.IsAPOfLengthWith.eq hAd]
        exact ⟨i, ENat.natCast_lt_natCast.mpr hi, rfl⟩
      have hh := ht hmem_t
      simpa [nsmul_eq_mul] using hh
    have hdlt : d < p := by
      have hkm1 : k - 1 < k := by omega
      have hmem : a + (k - 1) * d ∈ S := hterm (k - 1) hkm1
      have hle : a + (k - 1) * d ≤ p := (Finset.mem_Icc.mp (hsub hmem)).2
      have hk1 : 1 ≤ k - 1 := by omega
      have hmul : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d hk1
      omega
    have hDne : ((d : ℕ) : ZMod p) ≠ 0 := by
      intro hzero
      rw [ZMod.natCast_eq_zero_iff] at hzero
      have := Nat.le_of_dvd hdpos hzero
      omega
    refine hE ⟨((a - 1 : ℕ) : ZMod p), ((d : ℕ) : ZMod p), hDne, ?_⟩
    intro i hi
    have hmem : a + i * d ∈ S := hterm i hi
    simp only [S, Finset.mem_image] at hmem
    obtain ⟨x, hxE, hxval⟩ := hmem
    have hxv : x.val = a + i * d - 1 := by omega
    have heq : ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * ((d : ℕ) : ZMod p) =
        (x.val : ZMod p) := by
      rw [← Nat.cast_mul, ← Nat.cast_add]
      congr 1
      omega
    rw [heq, ZMod.natCast_zmod_val]
    exact hxE
  have hmem : S.card ∈ {Finset.card T | (T) (_ : T ⊆ Finset.Icc 1 p) (_ : (T : Set ℕ).IsAPOfLengthFree k)} := by
    exact ⟨S, hsub, hfree, rfl⟩
  have hbdd : BddAbove {Finset.card T | (T) (_ : T ⊆ Finset.Icc 1 p) (_ : (T : Set ℕ).IsAPOfLengthFree k)} := by
    refine ⟨p, ?_⟩
    rintro n ⟨T, hTsub, -, rfl⟩
    calc T.card ≤ (Finset.Icc 1 p).card := Finset.card_le_card hTsub
      _ = p := by rw [Nat.card_Icc]; omega
  have hle := le_csSup hbdd hmem
  calc E.card = S.card := hcard.symm
    _ ≤ Erdos142.r k p := hle

end OMA

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R2_H2_R2.H1 :=
  OMA.oma_zmod_bound
