import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H1_R1

-- Step CongruentNumber.Tunnell_even_converse.R1.H2.R1.H1.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `CongruentNumber.Tunnell_even_converse.R1.H2.R1.H1.R1.H1`

Proves all three arithmetic and counting identities for even congruent-number ternary forms:
1. **Mod-8 classification**: a squarefree even integer is divisible by `2` and not by `4 = 2 * 2`,
   forcing `n % 8 = 2 ∨ n % 8 = 6`.
2. **Emptiness for `n % 8 = 6`**: `8x² + 2y² + 16z²` and `8x² + 2y² + 64z²` take only residues
   `0` and `2` modulo `8` (according to the parity of `y`), so `C n = ∅` and `D n = ∅`.
3. **Odd-`z` partition bijection**: `D n` is finite (contained in `[-n, n]³`) and splits disjointly
   into its even-`z` and odd-`z` subsets; the injective map `(x, y, z) ↦ (x, y, 2z)` maps `C n`
   onto the even-`z` subset of `D n`, yielding `(D n).ncard = (C n).ncard + |D_odd n|`.
-/

namespace OMA.TunnellEvenMod8H1

private lemma squarefree_even_mod_eight (n : ℕ) (hsq : Squarefree n) (heven : Even n) :
    n % 8 = 2 ∨ n % 8 = 6 := by
  obtain ⟨k, hk⟩ := heven
  have h2 : n % 2 = 0 := by omega
  have h4 : ¬ 4 ∣ n := by
    intro h4n
    have hunit : IsUnit (2 : ℕ) := hsq 2 h4n
    rw [Nat.isUnit_iff] at hunit
    omega
  have h4m : n % 4 ≠ 0 := fun h0 => h4 (Nat.dvd_of_mod_eq_zero h0)
  omega

private lemma ne_form_of_mod_eight_six (n : ℕ) (hn : n % 8 = 6) (x y z : ℤ) :
    (n : ℤ) ≠ 8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2 := by
  intro heq
  have hn8 : (n : ℤ) % 8 = 6 := by omega
  rcases Int.even_or_odd y with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hmod : (8 * x ^ 2 + 2 * (q + q) ^ 2 + 16 * z ^ 2) % 8 = 0 := by
      have : 8 * x ^ 2 + 2 * (q + q) ^ 2 + 16 * z ^ 2 = 8 * (x ^ 2 + q ^ 2 + 2 * z ^ 2) := by ring
      rw [this]
      omega
    omega
  · have hmod : (8 * x ^ 2 + 2 * (2 * q + 1) ^ 2 + 16 * z ^ 2) % 8 = 2 := by
      have : 8 * x ^ 2 + 2 * (2 * q + 1) ^ 2 + 16 * z ^ 2 =
          8 * (x ^ 2 + q ^ 2 + q + 2 * z ^ 2) + 2 := by ring
      rw [this]
      omega
    omega

private lemma mod_eight_six_empty (n : ℕ) (hn : n % 8 = 6) :
    CongruentNumber.C n = ∅ ∧ CongruentNumber.D n = ∅ := by
  constructor
  · ext ⟨x, y, z⟩
    simp only [CongruentNumber.C, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
    intro h
    apply ne_form_of_mod_eight_six n hn x y (2 * z)
    linear_combination h
  · ext ⟨x, y, z⟩
    simp only [CongruentNumber.D, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
    exact ne_form_of_mod_eight_six n hn x y z

private lemma D_finite (n : ℕ) : (CongruentNumber.D n).Finite := by
  have hsub : CongruentNumber.D n ⊆
      Set.Icc (-(n : ℤ)) (n : ℤ) ×ˢ (Set.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Set.Icc (-(n : ℤ)) (n : ℤ)) := by
    rintro ⟨x, y, z⟩ h
    change (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2 at h
    have hx2 : x ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy2 : y ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz2 : z ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hbound : ∀ t : ℤ, t ^ 2 ≤ (n : ℤ) → t ∈ Set.Icc (-(n : ℤ)) (n : ℤ) := by
      intro t ht
      have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      refine ⟨?_, ?_⟩
      · by_contra hlt
        have ht_neg : t ≤ -(n : ℤ) - 1 := by omega
        nlinarith [sq_nonneg (t + (n : ℤ) + 1), hn0]
      · by_contra hgt
        have ht_pos : (n : ℤ) + 1 ≤ t := by omega
        nlinarith [sq_nonneg (t - (n : ℤ) - 1), hn0]
    exact ⟨hbound x hx2, hbound y hy2, hbound z hz2⟩
  exact ((Set.finite_Icc (-(n : ℤ)) (n : ℤ)).prod
    ((Set.finite_Icc (-(n : ℤ)) (n : ℤ)).prod (Set.finite_Icc (-(n : ℤ)) (n : ℤ)))).subset hsub

private lemma D_ncard_eq_C_add_odd (n : ℕ) :
    (CongruentNumber.D n).ncard =
      (CongruentNumber.C n).ncard +
        ({p : ℤ × ℤ × ℤ | p ∈ CongruentNumber.D n ∧ Odd p.2.2}).ncard := by
  let De : Set (ℤ × ℤ × ℤ) := {p | p ∈ CongruentNumber.D n ∧ Even p.2.2}
  let Do : Set (ℤ × ℤ × ℤ) := {p | p ∈ CongruentNumber.D n ∧ Odd p.2.2}
  have hfinD : (CongruentNumber.D n).Finite := D_finite n
  have hfinDe : De.Finite := hfinD.subset (fun _ hp => hp.1)
  have hfinDo : Do.Finite := hfinD.subset (fun _ hp => hp.1)
  have hdisj : Disjoint De Do := by
    rw [Set.disjoint_left]
    rintro ⟨x, y, z⟩ ⟨_, ⟨a, ha⟩⟩ ⟨_, ⟨b, hb⟩⟩
    omega
  have hunion : De ∪ Do = CongruentNumber.D n := by
    ext ⟨x, y, z⟩
    simp only [De, Do, Set.mem_union, Set.mem_ofPred]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases Int.even_or_odd z with he | ho
      · exact Or.inl ⟨h, he⟩
      · exact Or.inr ⟨h, ho⟩
  let f : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun p => (p.1, p.2.1, 2 * p.2.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (by linarith [h.2.2]))
  have himg : f '' CongruentNumber.C n = De := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_image, De, Set.mem_ofPred]
    constructor
    · rintro ⟨⟨x', y', z'⟩, hc, hfeq⟩
      simp only [f, Prod.mk.injEq] at hfeq
      obtain ⟨rfl, rfl, rfl⟩ := hfeq
      change (n : ℤ) = 8 * x' ^ 2 + 2 * y' ^ 2 + 64 * z' ^ 2 at hc
      refine ⟨?_, ⟨z', by ring⟩⟩
      change (n : ℤ) = 8 * x' ^ 2 + 2 * y' ^ 2 + 16 * (2 * z') ^ 2
      linear_combination hc
    · rintro ⟨hd, ⟨w, hw⟩⟩
      change (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2 at hd
      refine ⟨(x, y, w), ?_, ?_⟩
      · change (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 64 * w ^ 2
        rw [hw] at hd
        linear_combination hd
      · simp only [f]
        exact Prod.ext rfl (Prod.ext rfl (by rw [hw]; ring))
  have hDe_eq : De.ncard = (CongruentNumber.C n).ncard := by
    rw [← himg]
    exact Set.ncard_image_of_injective (CongruentNumber.C n) hf_inj
  conv_lhs => rw [← hunion]
  rw [Set.ncard_union_eq hdisj hfinDe hfinDo, hDe_eq]

end OMA.TunnellEvenMod8H1

open OMA.TunnellEvenMod8H1 in
theorem OMA.solution :
    OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H1_R1.H1 :=
  ⟨squarefree_even_mod_eight, mod_eight_six_empty, D_ncard_eq_C_add_odd⟩
