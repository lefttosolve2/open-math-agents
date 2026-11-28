import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2

/-!
# Cyclic-to-integer progression-free unwrap bound in `ZMod p` for `k = 4`

We prove `Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H1`: for `p.Prime`, mapping
`x ↦ ZMod.val x + 1` embeds any `4`-AP-free `E : Finset (ZMod p)` injectively into
`Finset.Icc 1 p` as a `4`-AP-free subset of `ℕ`, giving `E.card ≤ r 4 p`.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2.H1 := by
  classical
  intro p hprime E hfree
  have hp : 0 < p := hprime.pos
  have : NeZero p := ⟨hp.ne'⟩
  let φ : ZMod p → ℕ := fun x => ZMod.val x + 1
  have hφ_inj : Function.Injective φ := fun x y hxy =>
    ZMod.val_injective p (Nat.add_right_cancel hxy)
  let S : Finset ℕ := E.image φ
  have hcard : S.card = E.card := Finset.card_image_of_injective E hφ_inj
  have hS : S ⊆ Finset.Icc 1 p := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    have hlt : ZMod.val x < p := ZMod.val_lt x
    dsimp [φ]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hap : (S : Set ℕ).IsAPOfLengthFree 4 := by
    change (S : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞)
    rw [OMA.R_Erdos142_erdos_142_variants_lower_R3.apFree_iff (by decide)]
    rintro ⟨a, d, hd, hmem⟩
    have ha1 : 1 ≤ a := by
      have h0 := hS (hmem 0 (by decide))
      simpa using (Finset.mem_Icc.mp h0).1
    have hadp : a + d ≤ p := by
      have h1 := hS (hmem 1 (by decide))
      simpa using (Finset.mem_Icc.mp h1).2
    have hdp : d < p := by omega
    have hd_nz : (d : ZMod p) ≠ 0 := by
      intro hz
      have hv : ZMod.val (d : ZMod p) = 0 := by rw [hz, ZMod.val_zero]
      rw [ZMod.val_natCast_of_lt hdp] at hv
      omega
    refine hfree ⟨(a : ZMod p) - 1, (d : ZMod p), hd_nz, fun i hi => ?_⟩
    obtain ⟨x, hxE, hx_eq⟩ := Finset.mem_image.mp (hmem i hi)
    have hcast : ((φ x : ℕ) : ZMod p) = ((a + i * d : ℕ) : ZMod p) := congrArg Nat.cast hx_eq
    have hφ_cast : ((φ x : ℕ) : ZMod p) = x + 1 := by
      dsimp [φ]
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [hφ_cast, Nat.cast_add, Nat.cast_mul] at hcast
    have hx_val : x = (a : ZMod p) - 1 + (i : ZMod p) * (d : ZMod p) := by
      linear_combination hcast
    exact hx_val ▸ hxE
  rw [← hcard]
  exact OMA.R_Erdos142_erdos_142_variants_lower_R3.card_le_r hS hap
