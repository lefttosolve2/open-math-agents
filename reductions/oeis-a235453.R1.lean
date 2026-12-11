import OMAStatements.S_oeis_a235453

/-!
Attaining the row bound forces every row and column to contain exactly two
points. A candidate can therefore be given by its two sorted entries in
each row. The remaining cases distinguish whether two rows use the same
pair of columns, which is exactly an axis-aligned rectangle.
-/

namespace OMA.R_oeis_a235453_R1

open Finset
open OMA.S_oeis_a235453 (NoThreeInLine)

private def fiber (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℤ) (k : ℤ) : Finset (ℤ × ℤ) :=
  S.filter fun p => c p = k

private theorem fiber_cap {S : Finset (ℤ × ℤ)} (hS : NoThreeInLine S)
    (c : ℤ × ℤ → ℤ) (k : ℤ)
    (hflat : ∀ p q r : ℤ × ℤ, c p = c q → c p = c r →
      (q.1 - p.1) * (r.2 - p.2) = (r.1 - p.1) * (q.2 - p.2)) :
    (fiber S c k).card ≤ 2 := by
  by_contra! hn
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card_iff.mp hn
  obtain ⟨hpS, hpK⟩ := mem_filter.mp hp
  obtain ⟨hqS, hqK⟩ := mem_filter.mp hq
  obtain ⟨hrS, hrK⟩ := mem_filter.mp hr
  exact hS p hpS q hqS r hrS hpq hpr hqr (hflat p q r (hpK.trans hqK.symm) (hpK.trans hrK.symm))

private theorem row_cap {S : Finset (ℤ × ℤ)} (hS : NoThreeInLine S) (k : ℤ) :
    (fiber S Prod.fst k).card ≤ 2 := by
  apply fiber_cap hS
  intro p q r hq hr
  simp [← hq, ← hr]

private theorem col_cap {S : Finset (ℤ × ℤ)} (hS : NoThreeInLine S) (k : ℤ) :
    (fiber S Prod.snd k).card ≤ 2 := by
  apply fiber_cap hS
  intro p q r hq hr
  simp [← hq, ← hr]

private noncomputable def indexSet (n : ℕ) : Finset ℤ := Ico 0 (n : ℤ)

private theorem saturated {n : ℕ} {S : Finset (ℤ × ℤ)} (hS : S.card = 2 * n)
    (c : ℤ × ℤ → ℤ) (hmem : ∀ p ∈ S, c p ∈ indexSet n)
    (hcap : ∀ k, (fiber S c k).card ≤ 2) {k : ℤ} (hk : k ∈ indexSet n) :
    (fiber S c k).card = 2 := by
  have hsum : (∑ j ∈ indexSet n, (fiber S c j).card) = 2 * n :=
    (card_eq_sum_card_fiberwise hmem).symm.trans hS
  by_contra hne
  have hlt : (fiber S c k).card < 2 := lt_of_le_of_ne (hcap k) hne
  have h := sum_lt_sum (s := indexSet n) (g := fun _ => 2)
    (fun j _ => hcap j) ⟨k, hk, hlt⟩
  have hI : (indexSet n).card = n := by simp [indexSet, Int.card_Ico]
  have hconst : (∑ _ ∈ indexSet n, (2 : ℕ)) = 2 * n := by
    simp [sum_const, hI, nsmul_eq_mul, Nat.mul_comm]
  exact (lt_irrefl (2 * n)) (calc
    2 * n = _ := hsum.symm
    _ < _ := h
    _ = 2 * n := hconst)

private theorem sorted_row {S : Finset (ℤ × ℤ)} {x : ℤ}
    (hcard : (fiber S Prod.fst x).card = 2) :
    ∃ l u : ℤ, l < u ∧ fiber S Prod.fst x = {(x, l), (x, u)} := by
  obtain ⟨p, q, hne, heq⟩ := Finset.card_eq_two.mp hcard
  have hp : p ∈ fiber S Prod.fst x := by rw [heq]; simp
  have hq : q ∈ fiber S Prod.fst x := by rw [heq]; simp
  have hpX : p.1 = x := (mem_filter.mp hp).2
  have hqX : q.1 = x := (mem_filter.mp hq).2
  have hpq : p.2 ≠ q.2 := fun h => hne (Prod.ext (hpX.trans hqX.symm) h)
  have hp' : p = (x, p.2) := Prod.ext hpX rfl
  have hq' : q = (x, q.2) := Prod.ext hqX rfl
  rcases lt_or_gt_of_ne hpq with h | h
  · exact ⟨p.2, q.2, h, by rw [heq, hp', hq']⟩
  · exact ⟨q.2, p.2, h, by rw [heq, hp', hq', pair_comm]⟩

private def rows {n : ℕ} (lo hi : Fin n → ℤ) : Finset (ℤ × ℤ) :=
  univ.biUnion fun i => {((i.val : ℤ), lo i), ((i.val : ℤ), hi i)}

private def Tight {n : ℕ} (lo hi : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, 0 ≤ lo i ∧ lo i < hi i ∧ hi i < n) ∧
  (∀ y ∈ indexSet n, (fiber (rows lo hi) Prod.snd y).card = 2) ∧
  NoThreeInLine (rows lo hi)

/-- Every configuration of size 2n is exactly the set of entries in a tight sorted row table. -/
theorem sorted_representation {n : ℕ} {S : Finset (ℤ × ℤ)}
    (hgrid : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n)
    (hline : NoThreeInLine S) (hcard : S.card = 2 * n) :
    ∃ lo hi : Fin n → ℤ, Tight lo hi ∧ rows lo hi = S := by
  have hx (p : ℤ × ℤ) (hp : p ∈ S) : p.1 ∈ indexSet n :=
    mem_Ico.mpr ⟨(hgrid p hp).1, (hgrid p hp).2.1⟩
  have hy (p : ℤ × ℤ) (hp : p ∈ S) : p.2 ∈ indexSet n := mem_Ico.mpr (hgrid p hp).2.2
  have hr (i : Fin n) : ∃ l u : ℤ, l < u ∧ fiber S Prod.fst i.val = {(↑i.val, l), (↑i.val, u)} := by
    exact sorted_row (saturated hcard Prod.fst hx (row_cap hline)
      (mem_Ico.mpr ⟨by positivity, by exact_mod_cast i.isLt⟩))
  choose lo hi hlt hrows using hr
  have hlo (i : Fin n) : ((i.val : ℤ), lo i) ∈ S := by
    have h : ((i.val : ℤ), lo i) ∈ fiber S Prod.fst i.val := by rw [hrows]; simp
    exact (mem_filter.mp h).1
  have hhi (i : Fin n) : ((i.val : ℤ), hi i) ∈ S := by
    have h : ((i.val : ℤ), hi i) ∈ fiber S Prod.fst i.val := by rw [hrows]; simp
    exact (mem_filter.mp h).1
  have heq : rows lo hi = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, _, hp⟩ := mem_biUnion.mp hp
      rcases (show p = ((i.val : ℤ), lo i) ∨ p = ((i.val : ℤ), hi i) by simpa using hp) with rfl | rfl
      · exact hlo i
      · exact hhi i
    · intro hp
      have hg := hgrid p hp
      have hcast : (p.1.toNat : ℤ) = p.1 := Int.toNat_of_nonneg hg.1
      let i : Fin n := ⟨p.1.toNat, by exact_mod_cast (show (p.1.toNat : ℤ) < n by rw [hcast]; exact hg.2.1)⟩
      have hh : p ∈ fiber S Prod.fst i.val := mem_filter.mpr ⟨hp, hcast.symm⟩
      rw [hrows] at hh
      exact mem_biUnion.mpr ⟨i, mem_univ _, hh⟩
  refine ⟨lo, hi, ⟨?_, ?_, ?_⟩, heq⟩
  · intro i
    exact ⟨(hgrid _ (hlo i)).2.2.1, hlt i, (hgrid _ (hhi i)).2.2.2⟩
  · rw [heq]
    exact fun y hy' => saturated hcard Prod.snd hy (col_cap hline) hy'
  · simpa only [heq] using hline

/-- Eventually no tight row table has a repeated pair of columns. -/
def H1 : Prop := ∃ N : ℕ, ∀ n ≥ N, ∀ lo hi : Fin n → ℤ,
  Tight lo hi → ¬ Function.Injective (fun i => (lo i, hi i)) → False

/-- Eventually no tight row table has pairwise different column pairs. -/
def H2 : Prop := ∃ N : ℕ, ∀ n ≥ N, ∀ lo hi : Fin n → ℤ,
  Tight lo hi → Function.Injective (fun i => (lo i, hi i)) → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235453.main := by
  rintro ⟨N, hN⟩ ⟨M, hM⟩
  refine ⟨max N M, fun n hn ⟨S, hgrid, hline, hcard⟩ => ?_⟩
  obtain ⟨lo, hi, ht, _⟩ := sorted_representation hgrid hline hcard
  by_cases h : Function.Injective (fun i => (lo i, hi i))
  · exact hM n ((le_max_right _ _).trans hn) lo hi ht h
  · exact hN n ((le_max_left _ _).trans hn) lo hi ht h

end OMA.R_oeis_a235453_R1
