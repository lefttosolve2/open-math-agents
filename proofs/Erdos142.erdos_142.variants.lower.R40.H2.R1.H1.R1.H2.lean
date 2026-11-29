import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R1_H1_R1
import Mathlib

/-!
# Step: a progression in the image of `A ⊆ {1, …, N}` modulo `p > 2 N` lifts to a progression in `A`

Let `a + i d`, `i < k`, lie in the image of `A` in `ZMod p` with `d ≠ 0`, and take lifts `s i ∈ A`. Then
`s (i + 2) + s i` and `2 s (i + 1)` agree modulo `p` and are both at most `2 N < p`, so they are equal: `s` is
an integer progression, with `s 1 ≠ s 0` because `d ≠ 0`. So `s` or `s` read backwards is a `k`-term
progression in `A` with positive difference (`core`; `lift` is the statement).
-/

namespace E142Emb

/- Copied from this lane's accepted file for the step
`Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R1.H2` (our own bridge lemma there). -/
/-- For `k ≥ 2`, a set of naturals is `k`-AP-free in the sense of the Erdős 142 file iff it
contains no `a, a + d, …, a + (k - 1) d` with `d > 0`. -/
lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have hAP : Set.IsAPOfLength
        (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_range]
      · ext x
        simp [smul_eq_mul]
    have hsub : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have h1 : (k : ℕ∞) ≤ 1 := h _ hsub hAP
    have h2 : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro h t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          simp
        · intro hx
          have hx' : x = a := hx
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
      rw [ht1] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

/-- A progression with nonzero difference in the image of `S ⊆ {1, …, N}` in `ZMod p`, `p > 2 N`, lifts to a
progression in `S`: the lifts `s i` satisfy `s (i + 2) + s i = 2 s (i + 1)` because both sides are below `p`. -/
lemma core {k N p : ℕ} (hk : 2 ≤ k) (hp : 2 * N < p) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S)
    (x y : ZMod p) (hy : y ≠ 0)
    (h : ∀ i < k, ∃ s ∈ S, ((s : ℕ) : ZMod p) = x + (i : ZMod p) * y) : False := by
  choose! s hsS hs using h
  have hb : ∀ i < k, 1 ≤ s i ∧ s i ≤ N := fun i hi => Finset.mem_Icc.1 (hS (hsS i hi))
  have hrec : ∀ i, i + 2 < k → s (i + 2) + s i = 2 * s (i + 1) := by
    intro i hi
    have e : ((s (i + 2) + s i : ℕ) : ZMod p) = ((2 * s (i + 1) : ℕ) : ZMod p) := by
      push_cast
      rw [hs (i + 2) hi, hs i (by omega), hs (i + 1) (by omega)]
      push_cast
      ring
    rw [ZMod.natCast_eq_natCast_iff'] at e
    have b0 := hb i (by omega)
    have b1 := hb (i + 1) (by omega)
    have b2 := hb (i + 2) hi
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  have hne : s 1 ≠ s 0 := by
    intro e
    apply hy
    have h1 := hs 1 (by omega)
    have h0 := hs 0 (by omega)
    rw [e, h0] at h1
    simpa using h1
  have hlin : ∀ i, i < k → (s i : ℤ) = s 0 + i * ((s 1 : ℤ) - s 0) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases Nat.lt_or_ge i 2 with h2 | h2
      · interval_cases i
        · simp
        · push_cast
          ring
      · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
        have i0 := ih m (by omega) (by omega)
        have i1 := ih (m + 1) (by omega) (by omega)
        have r : ((s (m + 2) : ℤ)) + s m = 2 * s (m + 1) := by exact_mod_cast hrec m hi
        push_cast at i1 ⊢
        linear_combination r + 2 * i1 - i0
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · apply hfree (s (k - 1)) (s 0 - s 1) (by omega)
    intro i hi
    have e : s (k - 1) + i * (s 0 - s 1) = s (k - 1 - i) := by
      have a1 := hlin (k - 1) (by omega)
      have a2 := hlin (k - 1 - i) (by omega)
      have c : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - i := by omega
      zify [hlt.le]
      linear_combination a1 - a2 - ((s 1 : ℤ) - s 0) * c
    rw [e]
    exact hsS _ (by omega)
  · apply hfree (s 0) (s 1 - s 0) (by omega)
    intro i hi
    have e : s 0 + i * (s 1 - s 0) = s i := by
      have a := hlin i hi
      zify [hgt.le]
      linear_combination -a
    rw [e]
    exact hsS i hi

/-- Embedding of a `k`-AP-free `S ⊆ {1, …, N}` in `ZMod p` for a prime `2 N < p ≤ 4 N` (Bertrand): the image has
the same size and its only `k`-term progressions `(x, y)` are the trivial ones `(x, 0)`, `x` in the image. -/
theorem embed : ∀ (k N : ℕ) (S : Finset ℕ), 5 ≤ k → 2 ≤ N → S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree k →
    ∃ (p : ℕ) (_hp : Fact p.Prime), 2 * N < p ∧ p ≤ 4 * N ∧ ∃ T : Finset (ZMod p),
      T.card = S.card ∧ ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun z => ∀ i ∈ Finset.range k, z.1 + (i : ZMod p) * z.2 ∈ T)).card = S.card := by
  intro k N S hk hN hS hfree
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hfact : Fact p.Prime := ⟨hp⟩
  have hfree' := (isAPOfLengthFree_iff (by omega) _).1 hfree
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod p)) (S : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_Icc.1 (hS ha)
    have hb' := Finset.mem_Icc.1 (hS hb)
    have e : ((a : ℕ) : ZMod p) = ((b : ℕ) : ZMod p) := hab
    rw [ZMod.natCast_eq_natCast_iff'] at e
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  refine ⟨p, hfact, hlt, by omega, S.image (fun a : ℕ => (a : ZMod p)),
    Finset.card_image_of_injOn hinj, ?_⟩
  have hF : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun z => ∀ i ∈ Finset.range k,
          z.1 + (i : ZMod p) * z.2 ∈ S.image (fun a : ℕ => (a : ZMod p)))) =
      (S.image (fun a : ℕ => (a : ZMod p))).image (fun x => (x, (0 : ZMod p))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
      Finset.mem_range]
    constructor
    · intro h
      by_cases hy : y = 0
      · obtain ⟨a, ha, hax⟩ := h 0 (by omega)
        exact ⟨x, ⟨a, ha, by simpa using hax⟩, rfl, hy.symm⟩
      · exfalso
        exact core (by omega) hlt S hS hfree' x y hy (fun i hi => h i hi)
    · rintro ⟨x', ⟨a, ha, rfl⟩, rfl, rfl⟩
      intro i _
      exact ⟨a, ha, by simp⟩
  rw [hF, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
    Finset.card_image_of_injOn hinj]


lemma cast_inj {N p : ℕ} (hp : 2 * N < p) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) :
    Set.InjOn (fun a : ℕ => (a : ZMod p)) (S : Set ℕ) := by
  intro a ha b hb hab
  have ha' := Finset.mem_Icc.1 (hS ha)
  have hb' := Finset.mem_Icc.1 (hS hb)
  have e : ((a : ℕ) : ZMod p) = ((b : ℕ) : ZMod p) := hab
  rw [ZMod.natCast_eq_natCast_iff'] at e
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e

/-- One prime `2 N < p ≤ 4 N` works for every `S ⊆ {1, …, N}` and every length `k ≥ 2`: a progression with
nonzero difference in the image of `S` lifts to a progression in `S`. -/
theorem emb_b : ∀ N : ℕ, 0 < N → ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p ≤ 4 * N ∧
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → ∃ A : Finset (ZMod p), A.card = S.card ∧
      ∀ k : ℕ, 2 ≤ k → (∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i • d ∈ A) →
        ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ S := by
  intro N hN
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  refine ⟨p, hp, by omega, by omega, fun S hS => ?_⟩
  refine ⟨S.image (fun a : ℕ => (a : ZMod p)),
    Finset.card_image_of_injOn (cast_inj hlt S hS), ?_⟩
  rintro k hk ⟨a, d, hd, hall⟩
  by_contra hno
  have hfree : ∀ b e : ℕ, 0 < e → ¬ ∀ i < k, b + i * e ∈ S :=
    fun b e he hbe => hno ⟨b, e, he, hbe⟩
  refine core hk hlt S hS hfree a d hd (fun i hi => ?_)
  obtain ⟨s, hs, hsx⟩ := Finset.mem_image.1 (hall i hi)
  have h : ((s : ℕ) : ZMod p) = a + i • d := hsx
  exact ⟨s, hs, by rw [h, nsmul_eq_mul]⟩

/-- The embedding normalised by an affine map of `ZMod p` so that the image contains `0` and `1`. -/
theorem emb_c : ∀ (k N : ℕ) (S : Finset ℕ), 2 ≤ k → 1 ≤ N → S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) → 2 ≤ S.card →
    ∃ (p : ℕ) (E : Finset (ZMod p)), p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧ E.card = S.card ∧
      (0 : ZMod p) ∈ E ∧ (1 : ZMod p) ∈ E ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  intro k N S hk hN hS hfree hcard
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hfact : Fact p.Prime := ⟨hp⟩
  have hinj := cast_inj hlt S hS
  obtain ⟨s0, hs0, s1, hs1, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  have hc : ((s1 : ℕ) : ZMod p) - ((s0 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    exact hne (hinj hs0 hs1 (sub_eq_zero.1 h).symm)
  have hφinj : Function.Injective (fun x : ZMod p =>
      (x - ((s0 : ℕ) : ZMod p)) * (((s1 : ℕ) : ZMod p) - ((s0 : ℕ) : ZMod p))⁻¹) := by
    intro x y hxy
    have hxy' : (x - ((s0 : ℕ) : ZMod p)) * (((s1 : ℕ) : ZMod p) - ((s0 : ℕ) : ZMod p))⁻¹ =
        (y - ((s0 : ℕ) : ZMod p)) * (((s1 : ℕ) : ZMod p) - ((s0 : ℕ) : ZMod p))⁻¹ := hxy
    exact sub_left_inj.1 (mul_right_cancel₀ (inv_ne_zero hc) hxy')
  refine ⟨p, (S.image (fun a : ℕ => (a : ZMod p))).image (fun x : ZMod p =>
      (x - ((s0 : ℕ) : ZMod p)) * (((s1 : ℕ) : ZMod p) - ((s0 : ℕ) : ZMod p))⁻¹),
    hp, hlt, by omega, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hφinj, Finset.card_image_of_injOn hinj]
  · exact Finset.mem_image.2 ⟨((s0 : ℕ) : ZMod p), Finset.mem_image.2 ⟨s0, hs0, rfl⟩, by simp⟩
  · exact Finset.mem_image.2 ⟨((s1 : ℕ) : ZMod p), Finset.mem_image.2 ⟨s1, hs1, rfl⟩,
      mul_inv_cancel₀ hc⟩
  · rintro ⟨a, d, hd, hall⟩
    have hfree' : ∀ b e : ℕ, 0 < e → ¬ ∀ i < k, b + i * e ∈ S :=
      fun b e he hbe => hfree ⟨b, e, he, hbe⟩
    refine core hk hlt S hS hfree'
      (a * (((s1 : ℕ) : ZMod p) - ((s0 : ℕ) : ZMod p)) + ((s0 : ℕ) : ZMod p))
      (d * (((s1 : ℕ) : ZMod p) - ((s0 : ℕ) : ZMod p))) (mul_ne_zero hd hc) (fun i hi => ?_)
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (hall i hi)
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨s, hs, ?_⟩
    have h2 : (((s : ℕ) : ZMod p) - ((s0 : ℕ) : ZMod p)) *
        (((s1 : ℕ) : ZMod p) - ((s0 : ℕ) : ZMod p))⁻¹ = a + (i : ZMod p) * d := hxe
    have h1 : ((s : ℕ) : ZMod p) - ((s0 : ℕ) : ZMod p) =
        (a + (i : ZMod p) * d) * (((s1 : ℕ) : ZMod p) - ((s0 : ℕ) : ZMod p)) := by
      rw [← h2, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    have h3 : ((s : ℕ) : ZMod p) =
        (a + (i : ZMod p) * d) * (((s1 : ℕ) : ZMod p) - ((s0 : ℕ) : ZMod p)) +
          ((s0 : ℕ) : ZMod p) := by
      rw [← h1]
      ring
    exact h3.trans (by ring)

end E142Emb

namespace E142Emb

/-- A progression with nonzero difference in the image of `A ⊆ {1, …, N}` in `ZMod p`, `p > 2 N`, lifts to a
progression in `A` (possibly read backwards). -/
theorem lift : ∀ (N p k : ℕ) (A : Finset ℕ), 2 * N < p → 2 ≤ k → A ⊆ Finset.Icc 1 N →
    (∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
      a + i • d ∈ A.image (fun n : ℕ => (n : ZMod p))) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro N p k A hp hk hA ⟨a, d, hd, hall⟩
  by_contra hno
  have hfree : ∀ b e : ℕ, 0 < e → ¬ ∀ i < k, b + i * e ∈ A :=
    fun b e he hbe => hno ⟨b, e, he, hbe⟩
  refine core hk hp A hA hfree a d hd (fun i hi => ?_)
  obtain ⟨s, hs, hsx⟩ := Finset.mem_image.1 (hall i hi)
  have h : ((s : ℕ) : ZMod p) = a + i • d := hsx
  exact ⟨s, hs, by rw [h, nsmul_eq_mul]⟩

end E142Emb

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1_H1_R1.H2 :=
  E142Emb.lift
