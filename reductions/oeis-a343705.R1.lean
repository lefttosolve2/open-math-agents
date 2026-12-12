import OMAStatements.S_oeis_a343705

/-!
Eventual representation by four positive cubes implies that each sufficiently
large number has at least four unordered representations by five positive
cubes. Use sixteen choices of the fifth base, all divisible by three. This
preserves the residue modulo nine, and each unordered representation can
contain at most five of the chosen bases.
-/

namespace OMA.R_oeis_a343705_R1

open OMA.S_oeis_a343705

/-- Eventual four-cube representation in the extreme residue classes. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n ≥ B, n % 9 = 4 ∨ n % 9 = 5 →
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a^3 + b^3 + c^3 + d^3 = n

/-- Eventual four-cube representation in the other residue classes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n ≥ B, n % 9 ≠ 4 → n % 9 ≠ 5 →
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a^3 + b^3 + c^3 + d^3 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343705.main := by
  classical
  rintro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩
  let B := max B₁ B₂
  refine (Set.finite_lt_nat (B + 48^3)).subset ?_
  intro n hn
  change (representations n).ncard = 3 at hn
  change n < B + 48^3
  by_contra! hlarge
  have hfin : (representations n).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hcard : hfin.toFinset.card = 3 :=
    (Set.ncard_eq_toFinset_card (representations n) hfin).symm.trans hn
  let tags := (Finset.range 16).image (fun i : ℕ => 3 * (i + 1))
  have htags : tags.card = 16 := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j hij
    change 3 * (i + 1) = 3 * (j + 1) at hij
    omega
  have hcover : tags ⊆ hfin.toFinset.biUnion Multiset.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    let x := 3 * (i + 1)
    have hi' := Finset.mem_range.mp hi
    have hxpos : 0 < x := by dsimp [x]; omega
    have hxle : x^3 ≤ 48^3 := Nat.pow_le_pow_left (by dsimp [x]; omega) 3
    let m := n - x^3
    have hm : B ≤ m := by dsimp [m]; omega
    have hadd : x^3 + m = n := by dsimp [m]; omega
    have hmul : x^3 = 9 * (3 * (i + 1)^3) := by dsimp [x]; ring
    have hmod : m % 9 = n % 9 := by omega
    have hfour : ∃ a b c d : ℕ,
        0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a^3 + b^3 + c^3 + d^3 = m := by
      by_cases hr : n % 9 = 4 ∨ n % 9 = 5
      · exact h₁ m ((le_max_left B₁ B₂).trans hm) (by simpa only [hmod])
      · exact h₂ m ((le_max_right B₁ B₂).trans hm) (by omega) (by omega)
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum⟩ := hfour
    let s : Multiset ℕ := (↑([x, a, b, c, d] : List ℕ))
    have hs : s ∈ representations n := by
      refine ⟨by simp [s], ?_, ?_⟩
      · intro y hy
        simp [s] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
      · have heq : x^3 + a^3 + b^3 + c^3 + d^3 = n := by omega
        simpa [s, add_assoc] using heq
    apply Finset.mem_biUnion.mpr
    refine ⟨s, hfin.mem_toFinset.mpr hs, ?_⟩
    simp [s, x]
  have hbound : (hfin.toFinset.biUnion Multiset.toFinset).card ≤ hfin.toFinset.card * 5 := by
    apply Finset.card_biUnion_le_card_mul
    intro s hs
    exact (Multiset.toFinset_card_le s).trans (hfin.mem_toFinset.mp hs).1.le
  have hle := (Finset.card_le_card hcover).trans hbound
  rw [htags, hcard] at hle
  omega

end OMA.R_oeis_a343705_R1
