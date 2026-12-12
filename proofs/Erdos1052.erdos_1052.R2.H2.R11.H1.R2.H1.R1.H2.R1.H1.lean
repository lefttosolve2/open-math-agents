import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H1_R1_H2_R1

/-
An integral version of the reciprocal-mass estimate. If A ≤ U and a exceeds
D = U(k+2), a prime at most D is forced. Removing this prime reduces k, and
the new numerator is bounded by UD. This avoids taking limits or extracting
subsequences. In fact neither the parity assumptions nor primality are needed.
-/

open Finset

/-- An integer union bound for the relative loss when replacing p+1 by p. -/
private lemma productLoss (D : ℕ) (w : ℕ → ℕ) (P : Finset ℕ)
    (hw : ∀ p ∈ P, D ≤ w p * (p + 1)) :
    D * (∏ p ∈ P, (p + 1)) ≤ D * (∏ p ∈ P, p) + (∑ p ∈ P, w p) * (∏ p ∈ P, (p + 1)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have h := ih (fun q hq => hw q (mem_insert_of_mem hq))
    have h₁ := Nat.mul_le_mul_left p h
    have h₂ := Nat.mul_le_mul_right (∏ q ∈ P, (q+1)) (hw p (mem_insert_self p P))
    rw [prod_insert hp, prod_insert hp, sum_insert hp]
    linarith only [h₁, h₂, Nat.zero_le ((∑ q ∈ P, w q) * (∏ q ∈ P, (q+1)))]

private lemma smallLoss {D a k : ℕ} {P : Finset ℕ} (ha : D < a) (hc : P.card ≤ a)
    (hsmall : (P.filter (fun p => p ≤ a^2)).card ≤ k) (hlarge : ∀ p ∈ P, D < p) :
    D * (∏ p ∈ P, (p + 1)) ≤ D * (∏ p ∈ P, p) + (k + 1) * (∏ p ∈ P, (p + 1)) := by
  let w (p : ℕ) := (if p ≤ a^2 then a else 0) + 1
  have hw : ∀ p ∈ P, a * D ≤ w p * (p+1) := by
    intro p hp
    by_cases hs : p ≤ a^2
    · simp only [w, if_pos hs]
      exact Nat.mul_le_mul (by omega) (by have := hlarge p hp; omega)
    · simp only [w, if_neg hs, zero_add, one_mul]
      exact (Nat.mul_le_mul_left a ha.le).trans (by rw [← pow_two]; omega)
  have hsum : (∑ p ∈ P, w p) ≤ a * (k+1) := by
    unfold w
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    have h := Nat.mul_le_mul_right a hsmall
    nlinarith only [h, hc]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < a)
  have he := Nat.mul_le_mul_right (∏ p ∈ P, (p+1)) hsum
  linarith only [productLoss (a*D) w P hw, he]

/-- The equation implies B < A. The whole-number gap exceeds the possible
loss from the product and the extra 1 in 2^a + 1. -/
private lemma forceSmall {A B U a k : ℕ} {P : Finset ℕ}
    (hB : 0 < B) (hU : A ≤ U) (ha : U*(k+2) < a) (hc : P.card ≤ a)
    (hs : (P.filter (fun p => p ≤ a^2)).card ≤ k)
    (he : (2^a+1)*B*(∏ p ∈ P, (p+1)) = 2^a*A*(∏ p ∈ P, p)) :
    ∃ p ∈ P, p ≤ U*(k+2) := by
  let X := ∏ p ∈ P, (p+1)
  let Y := ∏ p ∈ P, p
  have hx : 0 < X := prod_pos fun p _ => Nat.succ_pos p
  have hxy : Y ≤ X := prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.le_succ p)
  change (2^a+1)*B*X = 2^a*A*Y at he
  have hBA : B < A := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^a)
    apply Nat.lt_of_mul_lt_mul_right (a := X)
    calc
      _ < (2^a+1)*B*X := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hB) hx
      _ = _ := he
      _ ≤ _ := Nat.mul_le_mul_left _ hxy
  by_contra! h
  have hm := Nat.mul_le_mul_right (k+2) hU
  have loss : A*(k+2)*X ≤ A*(k+2)*Y + (k+1)*X :=
    smallLoss (hm.trans_lt ha) hc hs (fun p hp => hm.trans_lt (h p hp))
  have hl : (k+2)*B*X + X ≤ (k+2)*A*Y := by
    have hlower := Nat.mul_le_mul_right X (Nat.mul_le_mul_right (k+2) hBA)
    linarith only [hlower, loss]
  have hp : (k+2)*B < 2^a := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right (k+2) (hBA.le.trans hU)).trans_lt (ha.trans Nat.lt_two_pow_self)
  have h₁ := Nat.mul_lt_mul_of_pos_right hp hx
  have h₂ := Nat.mul_le_mul_left (2^a) hl
  have h₃ := congrArg (fun x : ℕ => (k+2)*x) he
  linarith only [h₁, h₂, h₃]

private def threshold (U : ℕ) : ℕ → ℕ
  | 0 => U * 2
  | k+1 => max (U * (k+3)) (threshold (U * (U * (k+3))) k)

private lemma boundSupport (k U A B a : ℕ) (P : Finset ℕ)
    (hB : 0 < B) (hU : A ≤ U) (hc : P.card ≤ a)
    (hs : (P.filter (fun p => p ≤ a^2)).card ≤ k)
    (he : (2^a+1)*B*(∏ p ∈ P, (p+1)) = 2^a*A*(∏ p ∈ P, p)) :
    a ≤ threshold U k := by
  induction k generalizing U A B P with
  | zero =>
    rw [threshold]
    by_contra! ha
    obtain ⟨p, hp, hpu⟩ := forceSmall hB hU ha hc hs he
    have hpa : p ≤ a^2 := by nlinarith
    have hpos := card_pos.mpr (show (P.filter (fun q => q ≤ a^2)).Nonempty from
      ⟨p, mem_filter.mpr ⟨hp, hpa⟩⟩)
    omega
  | succ k ih =>
    rw [threshold]
    by_cases ha : a ≤ U * (k+3)
    · exact ha.trans (le_max_left _ _)
    have hlt : U * (k+3) < a := lt_of_not_ge ha
    obtain ⟨p, hp, hpu⟩ := forceSmall hB hU hlt hc hs he
    have hpa : p ≤ a^2 := by nlinarith
    have hs' : ((P.erase p).filter (fun q => q ≤ a^2)).card ≤ k := by
      rw [filter_erase]
      have hmem : p ∈ P.filter (fun q => q ≤ a^2) := mem_filter.mpr ⟨hp, hpa⟩
      exact Nat.le_of_lt_succ ((card_erase_lt_of_mem hmem).trans_le hs)
    have he' : (2^a+1)*(B*(p+1))*(∏ q ∈ P.erase p, (q+1)) =
        2^a*(A*p)*(∏ q ∈ P.erase p, q) := by
      rw [← P.mul_prod_erase (fun q => q+1) hp, ← P.mul_prod_erase (fun q => q) hp] at he
      simpa only [mul_assoc] using he
    exact le_max_of_le_right (ih _ _ _ _ (Nat.mul_pos hB (Nat.succ_pos p))
      (Nat.mul_le_mul hU hpu) (card_erase_le.trans hc) hs' he')

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H1_R1_H2_R1.H1 := by
  intro A B k _ _ hB
  exact ⟨threshold A k, fun a P hc _ hs he => boundSupport k A A B a P hB le_rfl hc hs he⟩
