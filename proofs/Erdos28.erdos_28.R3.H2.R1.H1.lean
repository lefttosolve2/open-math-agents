import OMAReductions.R_Erdos28_erdos_28_R3_H2_R1

/-!
Proof of `Erdos28.erdos_28.R3.H2.R1.H1`.

1. **Representation ceiling**: by `AdditiveCombinatorics.sumRep_def`,
   `sumRep A n = ((Finset.antidiagonal n).filter _).card ≤ (Finset.antidiagonal n).card = n + 1`.
2. **Asymptotic basis density lower bound**: since `(A + A)ᶜ` is finite, setting
   `K = (A + A)ᶜ.toFinset.sup id + 1` ensures `m ∈ A + A` for every `m ≥ K`. Thus every
   `m ∈ Finset.Ico K N` is of the form `a + b` with `a, b ∈ (Finset.Icc 0 N).filter (· ∈ A)`,
   showing `Finset.Ico K N ⊆ (S ×ˢ S).image (fun p => p.1 + p.2)` and hence
   `N - K ≤ (S ×ˢ S).card = S.card ^ 2`.
-/

namespace OMA.P_Erdos28_erdos_28_R3_H2_R1_H1

open Set Finset AdditiveCombinatorics
open scoped Pointwise Classical

private lemma sumRep_le_succ (A : Set ℕ) (n : ℕ) : sumRep A n ≤ n + 1 := by
  rw [AdditiveCombinatorics.sumRep_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.Nat.card_antidiagonal n)

private lemma basis_density_lower (A : Set ℕ) (hfin : (A + A)ᶜ.Finite) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → N - K ≤ ((Finset.Icc 0 N).filter (· ∈ A)).card ^ 2 := by
  let F : Finset ℕ := hfin.toFinset
  let K : ℕ := F.sup id + 1
  refine ⟨K, fun N hKN => ?_⟩
  let S := (Finset.Icc 0 N).filter (· ∈ A)
  have hsub : Finset.Ico K N ⊆ (S ×ˢ S).image (fun p : ℕ × ℕ => p.1 + p.2) := by
    intro m hm
    have hmK : K ≤ m := (Finset.mem_Ico.mp hm).1
    have hmN : m < N := (Finset.mem_Ico.mp hm).2
    have hmem : m ∈ A + A := by
      by_contra hnot
      have hmF : m ∈ F := hfin.mem_toFinset.mpr hnot
      have hle : m ≤ F.sup id := Finset.le_sup (f := id) hmF
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hmem
    refine Finset.mem_image.mpr ⟨(a, b), ?_, hab⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le a, by omega⟩, ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le b, by omega⟩, hb⟩
  calc N - K = (Finset.Ico K N).card := (Nat.card_Ico K N).symm
    _ ≤ ((S ×ˢ S).image (fun p : ℕ × ℕ => p.1 + p.2)).card := Finset.card_le_card hsub
    _ ≤ (S ×ˢ S).card := Finset.card_image_le
    _ = S.card ^ 2 := by rw [Finset.card_product, sq]

end OMA.P_Erdos28_erdos_28_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R3_H2_R1.H1 :=
  ⟨OMA.P_Erdos28_erdos_28_R3_H2_R1_H1.sumRep_le_succ,
   OMA.P_Erdos28_erdos_28_R3_H2_R1_H1.basis_density_lower⟩
