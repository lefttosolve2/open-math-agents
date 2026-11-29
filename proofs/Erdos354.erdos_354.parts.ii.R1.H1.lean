import OMAReductions.R_Erdos354_erdos_354_parts_ii_R1

-- Credit: @Oceanswave
/-! Even/odd interleaving decoupling, `Nat.floor` to `Int.floor` transfer, and irrationality
incommensurability bridge for `Erdos354.erdos_354.parts.ii.R1.H1`. -/

open Filter

theorem OMA.solution : OMA.R_Erdos354_erdos_354_parts_ii_R1.H1 := by
  rintro ⟨γ, hγ1, hγ2, hγ⟩
  refine ⟨γ, ⟨hγ1, hγ2⟩, fun α hα β hβ hirr => ?_⟩
  have hincomm : ∀ p q : ℕ, 1 ≤ q → (q : ℝ) * α ≠ (p : ℝ) * β := by
    intro p q hq heq
    have hβne : β ≠ 0 := hβ.ne'
    have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hrat : α / β = (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) := by
      push_cast
      rw [div_eq_div_iff hβne hqne]
      linarith
    exact hirr ⟨(p : ℚ) / (q : ℚ), hrat.symm⟩
  obtain ⟨K₀, hK₀⟩ := hγ α β hα hβ hincomm
  unfold IsAddCompleteNatSeq'
  rw [eventually_atTop]
  refine ⟨(K₀ : ℤ), fun k hk => ?_⟩
  have hk0 : 0 ≤ k := le_trans (Nat.cast_nonneg K₀) hk
  have hkK₀ : K₀ ≤ k.toNat := by
    have h1 : (K₀ : ℤ) ≤ (k.toNat : ℤ) := by rwa [Int.toNat_of_nonneg hk0]
    exact_mod_cast h1
  obtain ⟨S, T, hkST⟩ := hK₀ k.toNat hkK₀
  let S' : Finset ℕ := S.image (fun i => 2 * i)
  let T' : Finset ℕ := T.image (fun j => 2 * j + 1)
  have hdisj : Disjoint S' T' := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxT
    omega
  refine ⟨S' ∪ T', ?_⟩
  rw [Finset.sum_union hdisj]
  have hsumS : ∑ m ∈ S', Erdos354.FloorMultiples.interleave α β γ m =
      ((∑ i ∈ S, ⌊γ ^ i * α⌋₊ : ℕ) : ℤ) := by
    dsimp only [S']
    rw [Finset.sum_image (fun x _ y _ h => by omega), Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Erdos354.FloorMultiples.interleave Erdos354.FloorMultiples
    rw [if_pos (by omega), Nat.mul_div_right i (by omega : 0 < 2)]
    exact (Int.natCast_floor_eq_floor (by positivity : (0 : ℝ) ≤ γ ^ i * α)).symm
  have hsumT : ∑ m ∈ T', Erdos354.FloorMultiples.interleave α β γ m =
      ((∑ j ∈ T, ⌊γ ^ j * β⌋₊ : ℕ) : ℤ) := by
    dsimp only [T']
    rw [Finset.sum_image (fun x _ y _ h => by omega), Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold Erdos354.FloorMultiples.interleave Erdos354.FloorMultiples
    rw [if_neg (by omega)]
    have hdiv : (2 * j + 1) / 2 = j := by omega
    rw [hdiv]
    exact (Int.natCast_floor_eq_floor (by positivity : (0 : ℝ) ≤ γ ^ j * β)).symm
  rw [hsumS, hsumT, ← Nat.cast_add, ← hkST, Int.toNat_of_nonneg hk0]
