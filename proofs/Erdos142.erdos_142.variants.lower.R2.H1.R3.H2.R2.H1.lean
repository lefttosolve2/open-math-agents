import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2

/-!
# Cyclic-to-integer progression-free unwrap bound in `ZMod p`

We prove `Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R2.H1`: for `4 ≤ k` and `p.Prime`,
mapping `x ↦ ZMod.val x + 1` embeds any `k`-AP-free subset `E ⊆ ZMod p` injectively into
`Finset.Icc 1 p` as a `k`-AP-free subset of `ℕ`, giving `E.card ≤ r k p`.
-/

private lemma apFree_iff_nat {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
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

private lemma card_le_r_nat {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2.H1 := by
  classical
  intro k p hk hprime E hfree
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
  have hap : (S : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff_nat (by omega)]
    rintro ⟨a, d, hd, hmem⟩
    have ha1 : 1 ≤ a := by
      have h0 := hS (hmem 0 (by omega))
      simpa using (Finset.mem_Icc.mp h0).1
    have hadp : a + d ≤ p := by
      have h1 := hS (hmem 1 (by omega))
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
  exact card_le_r_nat hS hap
