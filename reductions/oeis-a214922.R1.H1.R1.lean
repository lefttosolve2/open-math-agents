import OMAReductions.R_oeis_a214922_R1
import Mathlib.NumberTheory.SumTwoSquares

/-! A214922 after removing the finite prefix and the dilation by 64.
Fermat's two-square criterion turns each remaining choice of cubes into a
condition on the prime exponents of the remainder. The cases covered by cube
bases below five are removed before splitting the residual problem by parity. -/

namespace OMA.R_oeis_a214922_R1_H1_R1

private def Representable (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 3 + w ^ 3

/-- Fermat's criterion for the remainder, including the case of zero. -/
private def GoodRemainder (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, p % 4 = 3 → Even (padicValNat p n)

/-- None of the cube pairs with both bases below five works. -/
private def NeedsLargeCube (n : ℕ) : Prop :=
  ∀ z < 5, ∀ w < 5, z ^ 3 + w ^ 3 ≤ n → ¬ GoodRemainder (n - (z ^ 3 + w ^ 3))

private theorem of_remainder {n z w : ℕ} (hzw : z ^ 3 + w ^ 3 ≤ n)
    (h : GoodRemainder (n - (z ^ 3 + w ^ 3))) : Representable n := by
  obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr h
  exact ⟨x, y, z, w, by omega⟩

private def checksPair (n z w x : ℕ) : Bool :=
  let y := (n - (x ^ 2 + z ^ 3 + w ^ 3)).sqrt
  decide (n = x ^ 2 + y ^ 2 + z ^ 3 + w ^ 3)

private def covered (n : ℕ) : Bool :=
  (List.range 7).any fun z => (List.range 7).any fun w =>
    (List.range 17).any fun x => checksPair n z w x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem finiteCertificate : (List.range 257).all (fun n => n == 23 || covered n) = true := by
  decide +kernel

private theorem finitePart {n : ℕ} (hn : n ≤ 256) (hne : n ≠ 23) : Representable n := by
  have h := List.all_eq_true.mp finiteCertificate n (List.mem_range.mpr (by omega))
  have hcov : covered n = true := by simpa [hne] using h
  obtain ⟨z, _, hz⟩ := List.any_eq_true.mp hcov
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hz
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp hw
  exact ⟨x, _, z, w, of_decide_eq_true hx⟩

private theorem scale {n : ℕ} (h : Representable n) : Representable (64 * n) := by
  obtain ⟨x, y, z, w, he⟩ := h
  refine ⟨8 * x, 8 * y, 4 * z, 4 * w, ?_⟩
  rw [he]
  ring

private theorem large_cube_witness {n : ℕ} (hlarge : NeedsLargeCube n) (hn : Representable n) :
    ∃ z w : ℕ, 5 ≤ z ∧ w ≤ z ∧ z ^ 3 + w ^ 3 ≤ n ∧
      GoodRemainder (n - (z ^ 3 + w ^ 3)) := by
  obtain ⟨x, y, z, w, he⟩ := hn
  have build (a b : ℕ) (hle : b ≤ a) (hn : n = x ^ 2 + y ^ 2 + a ^ 3 + b ^ 3) :
      ∃ z w : ℕ, 5 ≤ z ∧ w ≤ z ∧ z ^ 3 + w ^ 3 ≤ n ∧
        GoodRemainder (n - (z ^ 3 + w ^ 3)) := by
    have hsum : a ^ 3 + b ^ 3 ≤ n := by omega
    have hgood : GoodRemainder (n - (a ^ 3 + b ^ 3)) :=
      Nat.eq_sq_add_sq_iff.mp ⟨x, y, by omega⟩
    have ha : 5 ≤ a := by
      by_contra! h
      exact hlarge a h b (hle.trans_lt h) hsum hgood
    exact ⟨a, b, ha, hle, hsum, hgood⟩
  rcases le_total w z with h | h
  · exact build z w h he
  · exact build w z h (by omega)

/-- The remaining odd inputs. -/
def H1 : Prop :=
  ∀ n : ℕ, 256 < n → Odd n →
    (∀ z < 5, ∀ w < 5, z ^ 3 + w ^ 3 ≤ n →
      ¬ ∀ p ∈ (n - (z ^ 3 + w ^ 3)).primeFactors, p % 4 = 3 →
        Even (padicValNat p (n - (z ^ 3 + w ^ 3)))) →
    ∃ z w : ℕ, 5 ≤ z ∧ w ≤ z ∧ z ^ 3 + w ^ 3 ≤ n ∧
      ∀ p ∈ (n - (z ^ 3 + w ^ 3)).primeFactors, p % 4 = 3 →
        Even (padicValNat p (n - (z ^ 3 + w ^ 3)))

/-- The remaining even inputs after removing the dilation by 64. -/
def H2 : Prop :=
  ∀ n : ℕ, 256 < n → Even n → ¬ 64 ∣ n →
    (∀ z < 5, ∀ w < 5, z ^ 3 + w ^ 3 ≤ n →
      ¬ ∀ p ∈ (n - (z ^ 3 + w ^ 3)).primeFactors, p % 4 = 3 →
        Even (padicValNat p (n - (z ^ 3 + w ^ 3)))) →
    ∃ z w : ℕ, 5 ≤ z ∧ w ≤ z ∧ z ^ 3 + w ^ 3 ≤ n ∧
      ∀ p ∈ (n - (z ^ 3 + w ^ 3)).primeFactors, p % 4 = 3 →
        Even (padicValNat p (n - (z ^ 3 + w ^ 3)))

theorem necessary (h : OMA.R_oeis_a214922_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro n hn _ hs
    exact large_cube_witness hs (h n (by omega))
  · intro n hn _ _ hs
    exact large_cube_witness hs (h n (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a214922_R1.H1 := by
  intro oddCase evenCase n hne
  change Representable n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 256
    · exact finitePart hn hne
    by_cases h64 : 64 ∣ n
    · obtain ⟨m, rfl⟩ := h64
      by_cases hm : m = 23
      · subst m
        exact ⟨4, 0, 11, 5, by decide⟩
      · exact scale (ih m (by omega) hm)
    by_cases small : NeedsLargeCube n
    · rcases Nat.even_or_odd n with he | ho
      · obtain ⟨z, w, _, _, hsum, hg⟩ := evenCase n (by omega) he h64 small
        exact of_remainder hsum hg
      · obtain ⟨z, w, _, _, hsum, hg⟩ := oddCase n (by omega) ho small
        exact of_remainder hsum hg
    · unfold NeedsLargeCube at small
      push_neg at small
      obtain ⟨z, _, w, _, hsum, hg⟩ := small
      exact of_remainder hsum hg

end OMA.R_oeis_a214922_R1_H1_R1
