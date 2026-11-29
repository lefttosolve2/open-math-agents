import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5
import Mathlib

/-! Base-`2n` product embedding: for an extremal `k`-progression-free `A ⊆ [1, n]`, the map
`x ↦ ∑ x_j (2n)^j` sends `A^k` injectively into `[1, (2n)^k]` with a `k`-progression-free image
(a progression of images is digitwise a progression in `A`, hence constant). Every subset of the
image of the required size lies in the free layer. -/

open Erdos142
open scoped Classical

namespace OMAProofLayer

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

/-- Base-`B` uniqueness with integer digits of absolute value below `B`. -/
theorem uniq (B : ℕ) : ∀ (m : ℕ) (w : Fin m → ℤ), (∀ j, |w j| < B) →
    ∑ j, w j * (B : ℤ) ^ (j : ℕ) = 0 → ∀ j, w j = 0 := by
  intro m
  induction m with
  | zero => intro w _ _ j; exact j.elim0
  | succ m ih =>
    intro w hw hsum
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at hsum
    have hB : (0 : ℤ) < B := lt_of_le_of_lt (abs_nonneg _) (hw 0)
    have hrest : ∑ j : Fin m, w j.succ * ((B : ℤ) ^ (j : ℕ) * B)
        = B * ∑ j : Fin m, w j.succ * (B : ℤ) ^ (j : ℕ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrest] at hsum
    have h0 : w 0 = 0 := by
      have hdvd : (B : ℤ) ∣ w 0 := ⟨-(∑ j : Fin m, w j.succ * (B : ℤ) ^ (j : ℕ)), by linarith⟩
      exact Int.eq_zero_of_abs_lt_dvd hdvd (hw 0)
    rw [h0, zero_add] at hsum
    have hs : ∑ j : Fin m, w j.succ * (B : ℤ) ^ (j : ℕ) = 0 := by
      rcases mul_eq_zero.mp hsum with h | h
      · exact absurd h hB.ne'
      · exact h
    have := ih (fun j => w j.succ) (fun j => hw _) hs
    intro j
    refine Fin.cases h0 (fun j => this j) j

theorem geom (B : ℕ) (hB : 1 ≤ B) : ∀ m : ℕ, ∑ j : Fin m, (B - 1) * B ^ (j : ℕ) + 1 = B ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have : (B - 1) * B ^ m + B ^ m = B * B ^ m := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hB]
    rw [pow_succ, mul_comm (B ^ m) B]; omega

theorem second_diff (y : ℕ → ℤ) (k : ℕ) (h : ∀ i, i + 2 < k → y i + y (i + 2) = 2 * y (i + 1)) :
    ∀ i, i < k → y i = y 0 + i * (y 1 - y 0) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    match i, ih with
    | 0, _ => simp
    | 1, _ => simp
    | i + 2, ih =>
      have h1 := ih (i + 1) (by omega) (by omega)
      have h0 := ih i (by omega) (by omega)
      have := h i hi
      push_cast at h1 h0 ⊢
      linarith

theorem solve (k n : ℕ) (hk : 4 ≤ k) (hn : 2 ≤ n) :
    ((r k n) ^ k).choose ((2 * n) ^ (k - 1)) ≤
      (((Finset.Icc 1 ((2 * n) ^ k)).powersetCard ((2 * n) ^ (k - 1))).filter
        fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k).card := by
  have hk1 : 1 < k := by omega
  -- an extremal progression-free set
  obtain ⟨A, hAsub, hAfree, hAcard⟩ : ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧
      (A : Set ℕ).IsAPOfLengthFree k ∧ A.card = r k n := by
    have hmem : r k n ∈ {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 n),
        ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x} := by
      unfold r Set.IsAPOfLengthFree.maxCard
      apply Nat.sSup_mem
      · refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
        rw [apFree_iff hk1]
        rintro ⟨a, d, -, h⟩
        simpa using h 0 (by omega)
      · refine ⟨n, ?_⟩
        rintro _ ⟨U, hU, -, rfl⟩
        simpa using Finset.card_le_card hU
    obtain ⟨S, hS, hf, hc⟩ := hmem
    exact ⟨S, hS, hf, hc⟩
  have hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n := fun x hx => Finset.mem_Icc.mp (hAsub hx)
  set B := 2 * n with hBdef
  let φ : (Fin k → ℕ) → ℕ := fun x => ∑ j, x j * B ^ (j : ℕ)
  let P := Fintype.piFinset fun _ : Fin k => A
  set T := P.image φ with hT
  have hPmem : ∀ x ∈ P, ∀ j, 1 ≤ x j ∧ x j ≤ n := fun x hx j =>
    hA _ (Fintype.mem_piFinset.mp hx j)
  have hφint : ∀ x, ((φ x : ℕ) : ℤ) = ∑ j, (x j : ℤ) * (B : ℤ) ^ (j : ℕ) := by
    intro x; simp [φ]
  -- injectivity
  have hinj : Set.InjOn φ P := by
    intro x hx y hy hxy
    have hw := uniq B k (fun j => (x j : ℤ) - (y j : ℤ)) (fun j => by
      have h1 := hPmem x hx j; have h2 := hPmem y hy j
      rw [abs_lt]; constructor <;> push_cast <;> omega) (by
      have := congrArg (fun t : ℕ => (t : ℤ)) hxy
      simp only [hφint] at this
      simp only [sub_mul, Finset.sum_sub_distrib, this, sub_self])
    funext j; have := hw j; omega
  have hTcard : T.card = (r k n) ^ k := by
    rw [hT, Finset.card_image_of_injOn hinj, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hAcard]
  -- range
  have hTsub : T ⊆ Finset.Icc 1 (B ^ k) := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_Icc]
    constructor
    · have h0 : x ⟨0, by omega⟩ * B ^ ((⟨0, by omega⟩ : Fin k) : ℕ) ≤ φ x :=
        Finset.single_le_sum (f := fun j => x j * B ^ (j : ℕ)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ _)
      have := (hPmem x hx ⟨0, by omega⟩).1
      simp at h0; omega
    · have hle : φ x ≤ ∑ j : Fin k, (B - 1) * B ^ (j : ℕ) := by
        apply Finset.sum_le_sum
        intro j _
        apply Nat.mul_le_mul_right
        have := (hPmem x hx j).2; omega
      have := geom B (by omega) k
      omega
  -- progression-freeness
  have hTfree : (T : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff hk1]
    rintro ⟨a, d, hd, hmem⟩
    have hex : ∀ i : Fin k, ∃ y ∈ P, φ y = a + (i : ℕ) * d := fun i => by
      have := hmem i i.2
      rw [Finset.mem_coe, hT, Finset.mem_image] at this
      exact this
    choose X hXP hXφ using hex
    have hdig : ∀ i : ℕ, ∀ (h : i + 2 < k), ∀ j,
        (X ⟨i, by omega⟩ j : ℤ) + X ⟨i + 2, h⟩ j = 2 * X ⟨i + 1, by omega⟩ j := by
      intro i h
      have hw := uniq B k (fun j => (X ⟨i, by omega⟩ j : ℤ) + X ⟨i + 2, h⟩ j - 2 * X ⟨i + 1, by omega⟩ j)
        (fun j => by
          have h1 := hPmem _ (hXP ⟨i, by omega⟩) j
          have h2 := hPmem _ (hXP ⟨i + 2, h⟩) j
          have h3 := hPmem _ (hXP ⟨i + 1, by omega⟩) j
          rw [abs_lt]; constructor <;> push_cast <;> omega)
        (by
          have e1 := hφint (X ⟨i, by omega⟩)
          have e2 := hφint (X ⟨i + 2, h⟩)
          have e3 := hφint (X ⟨i + 1, by omega⟩)
          rw [hXφ] at e1 e2 e3
          simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc,
            ← Finset.mul_sum, ← e1, ← e2, ← e3]
          push_cast; ring)
      intro j; have := hw j; linarith
    have hconst : ∀ j, X ⟨1, by omega⟩ j = X ⟨0, by omega⟩ j := by
      intro j
      let y : ℕ → ℤ := fun i => if h : i < k then (X ⟨i, h⟩ j : ℤ) else 0
      have hy : ∀ i, i + 2 < k → y i + y (i + 2) = 2 * y (i + 1) := by
        intro i hi
        simp only [y, dif_pos hi, dif_pos (show i < k by omega), dif_pos (show i + 1 < k by omega)]
        exact hdig i hi j
      have hap := second_diff y k hy
      have y0 : y 0 = X ⟨0, by omega⟩ j := by simp [y, show 0 < k by omega]
      have y1 : y 1 = X ⟨1, by omega⟩ j := by simp [y, show 1 < k by omega]
      have hyA : ∀ i (hi : i < k), ∃ v ∈ A, (v : ℤ) = y i := fun i hi =>
        ⟨X ⟨i, hi⟩ j, Fintype.mem_piFinset.mp (hXP _) j, by simp [y, hi]⟩
      rcases lt_trichotomy (y 1) (y 0) with hlt | heq | hgt
      · exfalso
        rw [apFree_iff hk1] at hAfree
        obtain ⟨v, hv, hvy⟩ := hyA (k - 1) (by omega)
        apply hAfree
        refine ⟨v, (y 0 - y 1).toNat, by omega, fun i hi => ?_⟩
        obtain ⟨w, hw, hwy⟩ := hyA (k - 1 - i) (by omega)
        have e1 := hap (k - 1) (by omega)
        have e2 := hap (k - 1 - i) (by omega)
        have : (v : ℤ) + (i : ℤ) * (y 0 - y 1) = w := by
          rw [hvy, hwy, e1, e2]; push_cast [show i ≤ k - 1 by omega, show 1 ≤ k by omega]; ring
        have h' : v + i * (y 0 - y 1).toNat = w := by
          have : ((y 0 - y 1).toNat : ℤ) = y 0 - y 1 := Int.toNat_of_nonneg (by omega)
          zify; rw [this]; linarith
        rw [Finset.mem_coe, h']; exact hw
      · rw [y0, y1] at heq; exact_mod_cast heq
      · exfalso
        rw [apFree_iff hk1] at hAfree
        obtain ⟨v, hv, hvy⟩ := hyA 0 (by omega)
        apply hAfree
        refine ⟨v, (y 1 - y 0).toNat, by omega, fun i hi => ?_⟩
        obtain ⟨w, hw, hwy⟩ := hyA i hi
        have e2 := hap i hi
        have h' : v + i * (y 1 - y 0).toNat = w := by
          have : ((y 1 - y 0).toNat : ℤ) = y 1 - y 0 := Int.toNat_of_nonneg (by omega)
          zify; rw [this]; linarith
        rw [Finset.mem_coe, h']; exact hw
    have hX : X ⟨1, by omega⟩ = X ⟨0, by omega⟩ := funext hconst
    have e1 := hXφ ⟨1, by omega⟩
    have e0 := hXφ ⟨0, by omega⟩
    rw [hX, e0] at e1
    simp at e1; omega
  -- counting
  calc ((r k n) ^ k).choose ((2 * n) ^ (k - 1)) = (T.powersetCard ((2 * n) ^ (k - 1))).card := by
        rw [Finset.card_powersetCard, hTcard]
    _ ≤ _ := by
        apply Finset.card_le_card
        intro S hS
        rw [Finset.mem_powersetCard] at hS
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨hS.1.trans hTsub, hS.2⟩, fun t ht => hTfree t (ht.trans ?_)⟩
        exact_mod_cast hS.1

end OMAProofLayer

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5.H1 := by
  intro freeLayer k n hk hn
  exact OMAProofLayer.solve k n hk hn
