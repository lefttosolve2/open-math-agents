import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1_H1_R1

-- Credit: @NathanNT
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R60.H3.R1.H1.R2.H1.R1.H2.lean#L6-L113 (via LTS Wiki)
private theorem apfree_key (k N q : ℕ) (hk : 3 ≤ k) (hq : 2 * N ≤ q) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hfree : (S : Set ℕ).IsAPOfLengthFree k) (x y : ZMod q)
    (hxy : ∀ i : Fin k, x + (i.val : ZMod q) * y ∈ S.image (fun n : ℕ => (n : ZMod q))) :
    y = 0 := by
  by_contra hy
  have hex : ∀ i : ℕ, ∃ s : ℕ, i < k → (s ∈ S ∧ (s : ZMod q) = x + (i : ZMod q) * y) := by
    intro i
    by_cases h : i < k
    · obtain ⟨s, hs, hs2⟩ := Finset.mem_image.1 (hxy ⟨i, h⟩)
      exact ⟨s, fun _ => ⟨hs, hs2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose s hs using hex
  have hb : ∀ i, i < k → 1 ≤ s i ∧ s i ≤ N := fun i hi => by
    have := Finset.mem_Icc.1 (hS (hs i hi).1)
    exact this
  have hrec : ∀ i, i + 2 < k → (s (i+2) : ℤ) + s i = 2 * s (i+1) := by
    intro i hi
    have h0 := hs i (by omega)
    have h1 := hs (i+1) (by omega)
    have h2 := hs (i+2) (by omega)
    have hz : (((s (i+2) : ℤ) + s i - 2 * s (i+1) : ℤ) : ZMod q) = 0 := by
      push_cast
      rw [h0.2, h1.2, h2.2]
      push_cast
      ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    have b0 := hb i (by omega)
    have b1 := hb (i+1) (by omega)
    have b2 := hb (i+2) (by omega)
    have := Int.eq_zero_of_abs_lt_dvd hz (by
      rw [abs_lt]; constructor <;> omega)
    omega
  have hlin : ∀ i, i < k → (s i : ℤ) = s 0 + i * ((s 1 : ℤ) - s 0) := by
    have : ∀ i, i + 1 < k → ((s i : ℤ) = s 0 + i * ((s 1 : ℤ) - s 0) ∧
        (s (i+1) : ℤ) = s 0 + (i+1:ℕ) * ((s 1 : ℤ) - s 0)) := by
      intro i
      induction i with
      | zero => intro _; constructor <;> push_cast <;> ring
      | succ n ih =>
        intro hn
        obtain ⟨a, b⟩ := ih (by omega)
        refine ⟨b, ?_⟩
        have := hrec n (by omega)
        push_cast at *
        nlinarith
    intro i hi
    by_cases h : i + 1 < k
    · exact (this i h).1
    · obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
      have := (this j (by omega)).2
      exact_mod_cast this
  have hs0 := hs 0 (by omega)
  have hs1 := hs 1 (by omega)
  have he0 : (s 1 : ℤ) - s 0 ≠ 0 := by
    intro h0
    apply hy
    have h1 : s 1 = s 0 := by omega
    have h2 := hs1.2
    rw [h1, hs0.2] at h2
    simp at h2
    exact h2
  have hAP : ∀ a d : ℕ, 0 < d → (∀ n, n < k → a + n * d ∈ S) → False := by
    intro a d hd h
    have hset : {a + n • d | (n : ℕ) (_ : n < (k:ℕ∞))} =
        (((Finset.range k).image (fun n => a + n * d) : Finset ℕ) : Set ℕ) := by
      ext z
      simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
        Set.mem_Iio, smul_eq_mul]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨n, by exact_mod_cast hn, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨n, by exact_mod_cast hn, rfl⟩
    have hsub : {a + n • d | (n : ℕ) (_ : n < (k:ℕ∞))} ⊆ (S : Set ℕ) := by
      rintro _ ⟨n, hn, rfl⟩
      simpa using h n (by exact_mod_cast hn)
    have hcard : ENat.card {a + n • d | (n : ℕ) (_ : n < (k:ℕ∞))} = (k : ℕ∞) := by
      rw [hset]
      show Set.encard _ = _
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective, Finset.card_range]
      intro m n hmn
      simp only at hmn
      exact Nat.eq_of_mul_eq_mul_right hd (by omega)
    have := hfree _ hsub ⟨a, d, hcard, rfl⟩
    have h3 : (3 : ℕ∞) ≤ k := by exact_mod_cast hk
    have h4 : (k : ℕ∞) ≤ 1 := this
    have : (3 : ℕ∞) ≤ 1 := h3.trans h4
    exact absurd this (by decide)
  rcases lt_or_gt_of_ne he0 with hneg | hpos
  · refine hAP (s (k-1)) (-((s 1 : ℤ) - s 0)).toNat (by omega) (fun n hn => ?_)
    have h1 := hlin (k-1) (by omega)
    have h2 := hlin (k-1-n) (by omega)
    have h3 : ((k-1-n:ℕ):ℤ) = (k:ℤ)-1-n := by omega
    have h4 : (((k-1:ℕ)):ℤ) = (k:ℤ)-1 := by omega
    have h5 : (((-((s 1 : ℤ) - s 0)).toNat : ℕ) : ℤ) = -((s 1 : ℤ) - s 0) := Int.toNat_of_nonneg (by omega)
    have : s (k-1-n) = s (k-1) + n * (-((s 1 : ℤ) - s 0)).toNat := by
      zify
      rw [h2, h1, h5, h3, h4]; ring
    rw [← this]
    exact (hs _ (by omega)).1
  · refine hAP (s 0) ((s 1 : ℤ) - s 0).toNat (by omega) (fun n hn => ?_)
    have h2 := hlin n hn
    have h5 : ((((s 1 : ℤ) - s 0).toNat : ℕ) : ℤ) = ((s 1 : ℤ) - s 0) := Int.toNat_of_nonneg (by omega)
    have : s n = s 0 + n * ((s 1 : ℤ) - s 0).toNat := by
      zify
      rw [h2, h5]
    rw [← this]
    exact (hs _ hn).1

-- Work with the given composite cycle, transporting its addition to ZMod.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1_H1_R1.H2 := by
  intro k j hk S sub free
  let M := 4 * 2 ^ j
  let _ : NeZero M := ⟨by unfold M; positivity⟩
  let e := ZMod.finEquiv M
  let f := fun a : ℕ => e.symm (a : ZMod M)
  have size : 2 * (2 ^ (j+1)) ≤ M := by unfold M; rw [pow_succ]; omega
  have room : S ⊆ Icc 1 (2 ^ (j+1)) := by
    intro a ha
    obtain ⟨lo, hi⟩ := mem_Ico.mp (sub ha)
    exact mem_Icc.mpr ⟨le_trans (show 0 < 2 ^ j by positivity) lo, hi.le⟩
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb eq
    have cast : (a : ZMod M) = (b : ZMod M) := e.symm.injective eq
    have am : a < M := lt_of_lt_of_le (mem_Ico.mp (sub ha)).2 (by omega)
    have bm : b < M := lt_of_lt_of_le (mem_Ico.mp (sub hb)).2 (by omega)
    exact ((ZMod.natCast_eq_natCast_iff a b M).mp cast).eq_of_lt_of_lt am bm
  refine ⟨S.image f, card_image_of_injOn inj, ?_⟩
  intro P good
  have zero (p : Fin M × Fin M) (hp : p ∈ P) : p.2 = 0 := by
    apply e.injective
    rw [map_zero]
    apply apfree_key k (2 ^ (j+1)) M (by omega) size S room free (e p.1) (e p.2)
    intro i
    obtain ⟨a, ha, heq⟩ := mem_image.mp (good p hp i)
    refine mem_image.mpr ⟨a, ha, ?_⟩
    have h := congrArg e (show e.symm (a : ZMod M) = p.1 + i.val • p.2 from heq)
    simpa only [RingEquiv.apply_symm_apply, map_add, map_nsmul, nsmul_eq_mul] using h
  have once : Set.InjOn Prod.fst (P : Set (Fin M × Fin M)) := by
    intro p hp q hq same
    exact Prod.ext same ((zero p hp).trans (zero q hq).symm)
  exact (card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) once).trans
    (by simp [M])
