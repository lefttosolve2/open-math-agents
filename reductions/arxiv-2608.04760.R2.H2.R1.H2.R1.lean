import OMAReductions.R_arxiv_2608_04760_R2_H2_R1

/-!
# Separated restricted sums in the Freiman–Lev base range

Removing the maximum leaves a set containing zero. The usual endpoint sums
of this smaller set give at least twice its cardinality minus three sums.
Adding the deleted maximum to each remaining element gives one additional
sum per element if the two collections are disjoint. This holds if the
smaller set has a nontrivial common divisor, by primitivity of the original
set, or if the deleted maximum is at least twice the next largest element.
The residual base cases retain only primitive smaller sets with a closer
maximum and are grouped by cardinality.
-/

namespace OMA.R_arxiv_2608_04760_R2_H2_R1_H2_R1

open Finset OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

private def Supplied : Prop :=
  (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card → l + A.card - 2 ≤ (restrictedSumset A).card) ∧
  (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card → 3 * A.card - 7 ≤ (restrictedSumset A).card) ∧
  (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
    3 * A.card - 7 ≤ (restrictedSumset A).card)

private def ClosePrimitive (A : Finset ℕ) (l : ℕ) : Prop :=
  0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 →
  (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) → (A.erase l).gcd id = 1 →
  (∃ a ∈ A.erase l, l < 2 * a) → 3 * A.card - 7 ≤ (restrictedSumset A).card

/-- Primitive truncations with close maximum at sizes eight and nine. -/
def H1 : Prop := Supplied → ∀ (A : Finset ℕ) (l : ℕ), 8 ≤ A.card → A.card ≤ 9 → ClosePrimitive A l

/-- Primitive truncations with close maximum at sizes ten and eleven. -/
def H2 : Prop := Supplied → ∀ (A : Finset ℕ) (l : ℕ), 10 ≤ A.card → A.card ≤ 11 → ClosePrimitive A l

section

private theorem sum_witness {B : Finset ℕ} {s : ℕ} (hs : s ∈ restrictedSumset B) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x + y = s := by
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hs
  obtain ⟨hmem, hne⟩ := mem_filter.mp hxy
  exact ⟨x, (mem_product.mp hmem).1, y, (mem_product.mp hmem).2, hne, rfl⟩

private theorem endpoint_sums (B : Finset ℕ) (h0 : 0 ∈ B) (hsize : 1 < B.card) :
    2 * B.card ≤ (restrictedSumset B).card + 3 := by
  let b := B.max' ⟨0, h0⟩
  have hb : b ∈ B := B.max'_mem _
  have hmax (x : ℕ) (hx : x ∈ B) : x ≤ b := B.le_max' x hx
  have bpos : b ≠ 0 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hsize
    have hx' := hmax x hx
    have hy' := hmax y hy
    omega
  let L := B.erase 0
  let R := ((B.erase b).erase 0).image (b + ·)
  have hl : L ⊆ restrictedSumset B := by
    intro x hx
    simpa using add_mem_restrictedSumset h0 (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm
  have hr : R ⊆ restrictedSumset B := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    have hx' := mem_erase.mp (mem_erase.mp hx).2
    exact add_mem_restrictedSumset hb hx'.2 hx'.1.symm
  have hd : Disjoint L R := by
    apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    have hle := hmax _ (mem_erase.mp hs).2
    have hx0 := (mem_erase.mp hx).1
    omega
  have hL : L.card + 1 = B.card := card_erase_add_one h0
  have hR : R.card + 2 = B.card := by
    have hh := card_erase_add_one (mem_erase.mpr ⟨bpos.symm, h0⟩ : 0 ∈ B.erase b)
    have ht := card_erase_add_one hb
    change (((B.erase b).erase 0).image (b + ·)).card + 2 = B.card
    rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
    omega
  have h := card_le_card (union_subset hl hr)
  rw [card_union_of_disjoint hd] at h
  omega

private theorem separated_sums {A : Finset ℕ} {l : ℕ} (hl : l ∈ A) (h0 : 0 ∈ A.erase l)
    (hsize : 1 < (A.erase l).card)
    (disj : Disjoint (restrictedSumset (A.erase l)) ((A.erase l).image (l + ·))) :
    3 * A.card - 7 ≤ (restrictedSumset A).card := by
  let B := A.erase l
  have h₁ : restrictedSumset B ⊆ restrictedSumset A := by
    intro s hs
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := sum_witness hs
    exact add_mem_restrictedSumset (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy
  have h₂ : B.image (l + ·) ⊆ restrictedSumset A := by
    intro s hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact add_mem_restrictedSumset hl (mem_of_mem_erase hx) (mem_erase.mp hx).1.symm
  have h := card_le_card (union_subset h₁ h₂)
  rw [card_union_of_disjoint disj, card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)] at h
  have hend := endpoint_sums B h0 hsize
  have hcard : B.card + 1 = A.card := card_erase_add_one hl
  dsimp [B] at hend hcard
  omega

private theorem gcd_separates {A : Finset ℕ} {l : ℕ} (primitive : A.gcd id = 1)
    (nonprimitive : (A.erase l).gcd id ≠ 1) :
    Disjoint (restrictedSumset (A.erase l)) ((A.erase l).image (l + ·)) := by
  let d := (A.erase l).gcd id
  have hd (x : ℕ) (hx : x ∈ A.erase l) : d ∣ x := gcd_dvd hx
  have hn : ¬ d ∣ l := by
    intro h
    have hdiv : d ∣ A.gcd id := by
      apply Finset.dvd_gcd
      intro x hx
      by_cases hx' : x = l
      · simpa only [hx', id_eq] using h
      · exact hd x (mem_erase.mpr ⟨hx', hx⟩)
    exact nonprimitive (Nat.eq_one_of_dvd_one (primitive ▸ hdiv))
  apply disjoint_left.mpr
  intro s hs ht
  obtain ⟨x,hx,y,hy,_,rfl⟩ := sum_witness hs
  obtain ⟨z,hz,he⟩ := mem_image.mp ht
  have hdxy := Nat.dvd_add (hd x hx) (hd y hy)
  rw [← he] at hdxy
  exact hn ((Nat.dvd_add_iff_left (hd z hz)).mpr hdxy)

private theorem gap_separates {A : Finset ℕ} {l : ℕ} (bound : ∀ a ∈ A.erase l, 2 * a ≤ l) :
    Disjoint (restrictedSumset (A.erase l)) ((A.erase l).image (l + ·)) := by
  apply disjoint_left.mpr
  intro s hs ht
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := sum_witness hs
  obtain ⟨z,_,hz⟩ := mem_image.mp ht
  have h₁ := bound x hx
  have h₂ := bound y hy
  omega

theorem main : H1 → H2 → OMA.R_arxiv_2608_04760_R2_H2_R1.H2 := by
  intro smaller larger supplied A l h8 h11 h0 hl hmax primitive hhigh ha
  have lpos : l ≠ 0 := by omega
  have zero : 0 ∈ A.erase l := mem_erase.mpr ⟨lpos.symm,h0⟩
  have hs : 1 < (A.erase l).card := by have := card_erase_add_one hl; omega
  by_cases hd : (A.erase l).gcd id = 1
  · by_cases gap : ∀ a ∈ A.erase l, 2 * a ≤ l
    · exact separated_sums hl zero hs (gap_separates gap)
    · push Not at gap
      by_cases h9 : A.card ≤ 9
      · exact smaller supplied A l (by omega) h9 h0 hl hmax primitive hhigh ha hd gap
      · exact larger supplied A l (by omega) h11 h0 hl hmax primitive hhigh ha hd gap
  · exact separated_sums hl zero hs (gcd_separates primitive hd)

end

end OMA.R_arxiv_2608_04760_R2_H2_R1_H2_R1
