import OMAReductions.R_Erdos365_erdos_365_parts_ii_R2

namespace OMA.R_Erdos365_erdos_365_parts_ii_R2_H2_R1

/-- Extract the squarefree part of the powerful product. Each odd prime
exponent is at least three, so the squarefree part divides the square root
of the remaining factor. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Nat.Powerful n → Nat.Powerful (n + 1) →
    ∃ d y : ℕ, Squarefree d ∧ d ∣ y ∧ n * (n + 1) = d * y ^ 2

/-- Count only distinct squarefree coefficients admitting a small Pell
solution with second coordinate divisible by twice the coefficient. -/
def H2 : Prop :=
  ∃ C k N : ℕ, ∀ x : ℕ, N ≤ x →
    ∃ S : Finset ℕ, S.card ≤ C * (Nat.log 2 x + 1) ^ k ∧
      ∀ d u y : ℕ, Squarefree d → d ∣ y → 1 < u → u ≤ 2 * x + 1 →
        u ^ 2 = 1 + 4 * d * y ^ 2 → d ∈ S

/-- Two solutions with the same coefficient cannot share a dyadic interval.
The product of their two pronic numbers would be a square, but four times
that product lies strictly between consecutive squares. -/
lemma gap (m n d a b : ℕ) (hm : 0 < m) (hlt : m < n)
    (he : Nat.log 2 m = Nat.log 2 n)
    (ha : m * (m + 1) = d * a ^ 2) (hb : n * (n + 1) = d * b ^ 2) : False := by
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [← he, pow_succ] at hn
  have hnm : n < 2 * m := by
    have := Nat.pow_log_le_self 2 hm.ne'
    omega
  let A := 2 * m * n + m + n
  let B := 2 * d * a * b
  have hid : A ^ 2 + 2 * m * n = B ^ 2 + m ^ 2 + n ^ 2 := by
    dsimp [A, B]
    calc
      _ = 4 * (m * (m + 1)) * (n * (n + 1)) + m ^ 2 + n ^ 2 := by ring
      _ = _ := by rw [ha, hb]; ring
  have hBA : B < A := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2, sq_nonneg ((n : ℤ) - m - 1),
      Nat.sub_add_cancel hlt.le]
  have hmul : n * n ≤ 2 * m * n := Nat.mul_le_mul_right n hnm.le
  have hmul' : m * m ≤ m * n := Nat.mul_le_mul_left m hlt.le
  have haux : A ^ 2 < B ^ 2 + A := by
    unfold A at *
    nlinarith
  nlinarith [Nat.mul_le_mul_right A (show B + 1 ≤ A from hBA),
    Nat.mul_le_mul_left B (show B + 1 ≤ A from hBA)]

theorem main : H1 → H2 → OMA.R_Erdos365_erdos_365_parts_ii_R2.H2 := by
  intro h₁ h₂
  obtain ⟨C, k, N, h⟩ := h₂
  refine ⟨C, k + 1, N, ?_⟩
  intro x hx
  obtain ⟨S, hS, hmem⟩ := h x hx
  let T := {n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1)}
  have hex : ∀ n : ℕ, ∃ d y : ℕ, n ∈ T →
      Squarefree d ∧ d ∣ y ∧ n * (n + 1) = d * y ^ 2 := by
    intro n
    by_cases hn : n ∈ T
    · obtain ⟨d, y, hy⟩ := h₁ n hn.1 hn.2.2.1 hn.2.2.2
      exact ⟨d, y, fun _ => hy⟩
    · exact ⟨0, 0, fun hn' => (hn hn').elim⟩
  choose D Y hD using hex
  let U := S ×ˢ Finset.range (Nat.log 2 x + 1)
  have hf : ∀ n ∈ T, (D n, Nat.log 2 n) ∈ (↑U : Set (ℕ × ℕ)) := by
    intro n hn
    obtain ⟨hs, hd, he⟩ := hD n hn
    have hp := hn.1
    have hl := hn.2.1
    apply Finset.mem_product.mpr
    refine ⟨hmem _ (2 * n + 1) (Y n) hs hd (by omega) (by omega) ?_,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hl))⟩
    nlinarith
  have hi : Set.InjOn (fun n => (D n, Nat.log 2 n)) T := by
    intro m hm n hn he
    obtain ⟨hd, hl⟩ := Prod.mk.inj he
    have ha := (hD m hm).2.2
    have hb := (hD n hn).2.2
    rw [hd] at ha
    rcases lt_trichotomy m n with hlt | heq | hgt
    · exact (gap _ _ _ _ _ hm.1 hlt hl ha hb).elim
    · exact heq
    · exact (gap _ _ _ _ _ hn.1 hgt hl.symm hb ha).elim
  have hc := Set.ncard_le_ncard_of_injOn _ hf hi U.finite_toSet
  rw [Set.ncard_coe_finset] at hc
  simp only [U, Finset.card_product, Finset.card_range] at hc
  rw [pow_succ, ← mul_assoc]
  exact hc.trans (Nat.mul_le_mul_right _ hS)

end OMA.R_Erdos365_erdos_365_parts_ii_R2_H2_R1
