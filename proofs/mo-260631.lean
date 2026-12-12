import OMAStatements.S_mo_260631
import Mathlib

/-!
Parts 1 and 2 are linear identities and sign arguments after unfolding pair3.
Part 3: the closed form of towerH and the telescoping identity are proved by
induction from the defining recursions; positivity follows by writing the basis sum
minus its last term as a sum of non-negative products.
-/

open OMA.S_mo_260631 in
theorem OMA.solution : type_of% @OMA.S_mo_260631.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n a b m
    have hF1 : pair3 n a b curveF1.1 curveF1.2.1 curveF1.2.2 = a := by
      change n * 0 - a * (-1) - b * 0 = a
      ring
    have hF2 : pair3 n a b curveF2.1 curveF2.2.1 curveF2.2.2 = b := by
      change n * 0 - a * 0 - b * (-1) = b
      ring
    have hL : pair3 n a b (curveLPrime m).1 (curveLPrime m).2.1 (curveLPrime m).2.2 =
        a - m * b := by
      change n * 0 - a * (-1) - b * m = a - m * b
      ring
    have hL1 : pair3 n 1 1 (curveLPrime m).1 (curveLPrime m).2.1 (curveLPrime m).2.2 =
        1 - m := by
      change n * 0 - 1 * (-1) - 1 * m = 1 - m
      ring
    refine ⟨hF1, hF2, hL, ?_, ?_, ?_⟩
    · intro hm
      rw [hF1, hF2, hL]
      constructor
      · rintro ⟨_, h2, h3⟩
        exact ⟨h2, by linarith⟩
      · rintro ⟨h1, h2⟩
        have h3 := mul_le_mul_of_nonneg_right hm h1.le
        exact ⟨by linarith, h1, by linarith⟩
    · intro hm
      rw [hL1]
      linarith
    · intro h
      rw [hL]
      linarith
  · intro n a b n1 n2 m h e1 e2
    have e : n * h - a * e1 - b * e2 = b * ((n2 * n1) * h - n2 * e1 - 1 * e2) +
        (a - n2 * b) * (n1 * h - 1 * e1 - 0 * e2) + (n - n1 * a) * h := by ring
    refine ⟨e, ?_, ?_⟩
    · change 0 < (n2 * n1) * 0 - n2 * (-1) - 1 * m ↔ m < n2
      constructor <;> intro h' <;> linarith
    · intro h1 h2 h3 h4 h5 h6
      change 0 < (n2 * n1) * h - n2 * e1 - 1 * e2 at h1
      change 0 ≤ n1 * h - 1 * e1 - 0 * e2 at h2
      change 0 < n * h - a * e1 - b * e2
      rw [e]
      have t1 := mul_pos h4 h1
      have t2 := mul_nonneg (sub_nonneg.mpr h5) h2
      have t3 := mul_nonneg (sub_nonneg.mpr h6) h3
      linarith
  · intro k hk steps a e n h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hH : ∀ r, towerH steps e h (r + 1) = steps r * towerH steps e h r - e r :=
      fun _ => rfl
    have hH0 : towerH steps e h 0 = h := rfl
    have hS : ∀ (a' e' : ℕ → ℤ) (i : ℕ),
        sumProd a' e' (i + 1) = sumProd a' e' i + a' i * e' i := fun _ _ _ => rfl
    have hS0 : ∀ (a' e' : ℕ → ℤ), sumProd a' e' 0 = 0 := fun _ _ => rfl
    have hT : ∀ r i, tailProd steps r (i + 1) =
        if r ≤ i then tailProd steps r i * steps i else 1 := fun _ _ => rfl
    have hT0 : ∀ r, tailProd steps r 0 = 1 := fun _ => rfl
    have hB1 : towerBasisSum steps a e h 1 = a 0 * towerH steps e h 1 := rfl
    have hB : ∀ i, towerBasisSum steps a e h (i + 1 + 1) =
        towerBasisSum steps a e h (i + 1) - a i * towerH steps e h (i + 1) +
        (a i - steps (i + 1) * a (i + 1)) * towerH steps e h (i + 1) +
        a (i + 1) * towerH steps e h (i + 1 + 1) := fun _ => rfl
    have hP : ∀ i, towerPair n a e h i = n * h - sumProd a e i := fun _ => rfl
    have aux : ∀ i m, m ≤ i → sumProd (fun r => tailProd steps (r + 1) (i + 1)) e m =
        steps i * sumProd (fun r => tailProd steps (r + 1) i) e m := by
      intro i m
      induction m with
      | zero =>
        intro _
        rw [hS0, hS0, mul_zero]
      | succ m ih =>
        intro hm
        simp only [hS]
        rw [ih (by omega), hT (m + 1) i, if_pos (by omega : m + 1 ≤ i)]
        ring
    have claim1 : ∀ i, towerH steps e h i =
        tailProd steps 0 i * h - sumProd (fun r => tailProd steps (r + 1) i) e i := by
      intro i
      induction i with
      | zero =>
        rw [hH0, hT0, hS0]
        ring
      | succ i ih =>
        rw [hH i, ih, hT 0 i, if_pos (Nat.zero_le i)]
        simp only [hS]
        rw [aux i i le_rfl, hT (i + 1) i, if_neg (by omega : ¬ i + 1 ≤ i)]
        ring
    have c1 : towerPair n a e h 1 =
        (n - steps 0 * a 0) * h + towerBasisSum steps a e h 1 := by
      rw [hP, hB1, hH 0, hH0, hS, hS0]
      ring
    have claim2 : ∀ i, towerPair n a e h (i + 1) =
        (n - steps 0 * a 0) * h + towerBasisSum steps a e h (i + 1) := by
      intro i
      induction i with
      | zero => exact c1
      | succ i ih =>
        rw [hP, hS] at ih
        rw [hP, hB i, hH (i + 1), hS, hS]
        linear_combination ih
    refine ⟨claim1 (j + 1), claim2 j, ?_⟩
    intro hpos hnn hak hmono hn
    rw [Nat.add_sub_cancel] at hak
    have nonneg : ∀ i, i ≤ j →
        0 ≤ towerBasisSum steps a e h (i + 1) - a i * towerH steps e h (i + 1) := by
      intro i
      induction i with
      | zero =>
        intro _
        exact le_of_eq (sub_eq_zero.mpr hB1).symm
      | succ i ih =>
        intro hi
        have ih' := ih (by omega)
        have h1 := hnn (i + 1) (by omega)
        have h2 := hmono i (by omega)
        have t := mul_nonneg (sub_nonneg.mpr h2) h1
        rw [hB i]
        linarith
    rw [claim2 j]
    have q := nonneg j le_rfl
    have h0 : 0 ≤ h := hnn 0 (Nat.succ_pos j)
    have t1 := mul_nonneg (sub_nonneg.mpr hn) h0
    have t2 := mul_pos hak hpos
    linarith
