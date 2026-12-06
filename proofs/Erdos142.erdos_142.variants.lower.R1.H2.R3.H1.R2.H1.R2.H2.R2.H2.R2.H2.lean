import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R2

namespace OMA.TransferAux

open Erdos142

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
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

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma transfer (k p : ℕ) (hk : 2 ≤ k) (hp : p.Prime) (E : Finset (ZMod p))
    (hE : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ r k p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set S : Finset ℕ := E.image (fun x => x.val + 1) with hSdef
  have hinj : Set.InjOn (fun x : ZMod p => x.val + 1) (E : Set (ZMod p)) := by
    intro x _ y _ hxy
    exact ZMod.val_injective p (by simpa using hxy)
  have hcard : S.card = E.card := Finset.card_image_of_injOn hinj
  have hsub : S ⊆ Finset.Icc 1 p := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    have := ZMod.val_lt x
    simp only [Finset.mem_Icc]
    omega
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega)]
    rintro ⟨a, d, hd, hmem⟩
    have hmem' : ∀ i, i < k → ∃ x ∈ E, x.val + 1 = a + i * d := by
      intro i hi
      have := hmem i hi
      simpa [hSdef] using this
    obtain ⟨x0, -, hx0⟩ := hmem' 0 (by omega)
    obtain ⟨x1, -, hx1⟩ := hmem' (k - 1) (by omega)
    have hx1lt := ZMod.val_lt x1
    have hdlt : d < p := by
      have h1 : (k - 1) * d ≥ d := Nat.le_mul_of_pos_left d (by omega)
      omega
    apply hE
    refine ⟨((a : ℕ) : ZMod p) - 1, (d : ZMod p), ?_, ?_⟩
    · intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact absurd (Nat.le_of_dvd hd h0) (by omega)
    · intro i hi
      obtain ⟨x, hx, hxv⟩ := hmem' i hi
      have hcast : ((x.val + 1 : ℕ) : ZMod p) = ((a + i * d : ℕ) : ZMod p) := by rw [hxv]
      push_cast at hcast
      rw [ZMod.natCast_zmod_val] at hcast
      have : ((a : ℕ) : ZMod p) - 1 + (i : ZMod p) * (d : ZMod p) = x := by
        linear_combination -hcast
      rw [this]
      exact hx
  rw [← hcard]
  exact card_le_r hsub hfree

end OMA.TransferAux

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R2.H2 := by
  intro k p hk hp E hE
  exact OMA.TransferAux.transfer k p hk hp E hE
