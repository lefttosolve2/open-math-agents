import OMAReductions.R_Erdos672_erdos_672_R1

/-!
The progression n, n + d, ..., n + (k - 1) d is a k-element set (d ≥ 1) which is an arithmetic
progression of length k with product q ^ p, contradicting Erdos672With k p; and p > 1.
-/

theorem OMA.solution : OMA.R_Erdos672_erdos_672_R1.H1 := by
  rintro ⟨k, p, n, d, q, hk, hp, hn, hd, hgcd, hprod⟩
  refine ⟨k, hk, p, hp.one_lt, fun hW => ?_⟩
  have hinj : Function.Injective (fun i : ℕ => n + i * d) := by
    intro i j hij
    nlinarith
  have hcard : ((Finset.range k).image (fun i : ℕ => n + i * d)).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  refine hW ((Finset.range k).image (fun i : ℕ => n + i * d)) hcard n (by omega) d (by omega) hgcd
    ⟨?_, ?_⟩ q ?_
  · show (((Finset.range k).image (fun i : ℕ => n + i * d) : Finset ℕ) : Set ℕ).encard = (k : ℕ∞)
    rw [Set.encard_coe_eq_coe_finsetCard, hcard]
  · aesop
  · rw [Finset.prod_image (fun a _ b _ hab => hinj hab)]
    exact hprod
