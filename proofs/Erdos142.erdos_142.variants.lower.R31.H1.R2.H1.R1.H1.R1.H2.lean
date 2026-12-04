import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1

theorem e142_step {p : ℕ} [NeZero p] (t : Set (ZMod p)) (hsmall : ∀ y ∈ t, 2 * y.val < p)
    (a d : ZMod p) (k : ℕ) (ht : t = {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))})
    (hk : 2 ≤ k) : ∀ n < k, ((a + n • d).val : ℤ) = (a.val : ℤ) + n * (((a + d).val : ℤ) - a.val) := by
  have mem : ∀ n < k, a + n • d ∈ t := fun n hn => by
    rw [ht]; exact ⟨n, by exact_mod_cast hn, rfl⟩
  have cast : ∀ y : ZMod p, (((y.val : ℕ) : ℤ) : ZMod p) = y := fun y => by
    push_cast; exact ZMod.natCast_zmod_val y
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (by omega)
    have h1 := hsmall _ (mem (n+1) hn)
    have h2 := hsmall _ (mem n (by omega))
    have h3 := hsmall _ (mem 1 (by omega))
    have h4 := hsmall _ (mem 0 (by omega))
    simp only [one_smul, zero_smul, add_zero] at h3 h4
    set X := ((a + (n+1) • d).val : ℤ) - (a + n • d).val - (((a + d).val : ℤ) - a.val) with hX
    have hdvd : (p : ℤ) ∣ X := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [hX]; push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [succ_nsmul]; ring
    have habs : |X| < p := by
      rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hdvd habs
    push_cast
    linarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1.H2 := by
  intro k p hk A hA hfree
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    have : A = ∅ := Finset.eq_empty_of_forall_notMem (fun a ha => by have := hA a ha; omega)
    subst this
    refine ⟨∅, by simp, ?_⟩
    intro t ht hap
    have : t = ∅ := by simpa using ht
    subst this
    exact absurd hap (Set.not_isAPOfLength_empty (by exact_mod_cast (show 0 < k by omega)))
  haveI : NeZero p := ⟨by omega⟩
  refine ⟨A.image (fun a : ℕ => (a : ZMod p)), ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := hA x hx; have hy' := hA y hy
    have := congrArg ZMod.val hxy
    simp only at this
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  intro t ht hap
  exfalso
  have hval : ∀ y ∈ t, y.val ∈ A ∧ 2 * y.val < p := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (ht hy)
    have := hA x hx
    rw [ZMod.val_natCast_of_lt (by omega)]
    exact ⟨hx, this⟩
  obtain ⟨a, d, hcard, heq⟩ := hap
  have hf := e142_step t (fun y hy => (hval y hy).2) a d k heq (by omega)
  have mem : ∀ n < k, a + n • d ∈ t := fun n hn => by
    rw [heq]; exact ⟨n, by exact_mod_cast hn, rfl⟩
  set T : Set ℕ := (fun y : ZMod p => y.val) '' t with hT
  have hTA : T ⊆ (A : Set ℕ) := by
    rintro _ ⟨y, hy, rfl⟩; exact (hval y hy).1
  have hTcard : ENat.card T = (k : ℕ∞) := by
    rw [← hcard]
    exact (ZMod.val_injective p).encard_image t
  have memT : ∀ z, z ∈ T ↔ ∃ n < k, ((z : ℕ) : ℤ) = (a.val : ℤ) + n * (((a + d).val : ℤ) - a.val) := by
    intro z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [heq] at hy
      obtain ⟨n, hn, rfl⟩ := hy
      have hn' : n < k := by exact_mod_cast hn
      exact ⟨n, hn', hf n hn'⟩
    · rintro ⟨n, hn, hz⟩
      refine ⟨a + n • d, mem n hn, ?_⟩
      have := hf n hn
      simp only
      omega
  set δ : ℤ := ((a + d).val : ℤ) - a.val with hδ
  have hAP : T.IsAPOfLength (k : ℕ∞) := by
    rcases le_or_gt 0 δ with hpos | hneg
    · refine ⟨a.val, δ.toNat, hTcard, ?_⟩
      ext z
      rw [memT]
      constructor
      · rintro ⟨n, hn, hz⟩
        refine ⟨n, by exact_mod_cast hn, ?_⟩
        simp only [smul_eq_mul]
        have : ((n * δ.toNat : ℕ) : ℤ) = n * δ := by
          push_cast; rw [Int.toNat_of_nonneg hpos]
        omega
      · rintro ⟨n, hn, hz⟩
        have hn' : n < k := by exact_mod_cast hn
        refine ⟨n, hn', ?_⟩
        simp only [smul_eq_mul] at hz
        have : ((n * δ.toNat : ℕ) : ℤ) = n * δ := by
          push_cast; rw [Int.toNat_of_nonneg hpos]
        omega
    · have hlast := hf (k-1) (by omega)
      refine ⟨(a + (k-1) • d).val, (-δ).toNat, hTcard, ?_⟩
      have hnd : ((-δ).toNat : ℤ) = -δ := Int.toNat_of_nonneg (by omega)
      ext z
      rw [memT]
      constructor
      · rintro ⟨n, hn, hz⟩
        refine ⟨k - 1 - n, by exact_mod_cast (show k - 1 - n < k by omega), ?_⟩
        simp only [smul_eq_mul]
        have e1 : (((k - 1 - n : ℕ) : ℤ)) = (k : ℤ) - 1 - n := by omega
        have : ((((k - 1 - n) * (-δ).toNat : ℕ)) : ℤ) = ((k : ℤ) - 1 - n) * (-δ) := by
          push_cast [e1]; rw [hnd]
        have e2 : (((k - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 := by omega
        rw [e2] at hlast
        zify
        rw [e1, hnd, hlast, hz]; ring
      · rintro ⟨n, hn, hz⟩
        have hn' : n < k := by exact_mod_cast hn
        refine ⟨k - 1 - n, by omega, ?_⟩
        simp only [smul_eq_mul] at hz
        have e1 : (((k - 1 - n : ℕ) : ℤ)) = (k : ℤ) - 1 - n := by omega
        have : (((n * (-δ).toNat : ℕ)) : ℤ) = (n : ℤ) * (-δ) := by
          push_cast; rw [hnd]
        have e2 : (((k - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 := by omega
        rw [e2] at hlast
        rw [e1, ← hz]; push_cast; rw [hnd, hlast]; ring
  have := hfree T hTA hAP
  have : k ≤ 1 := by exact_mod_cast this
  omega
