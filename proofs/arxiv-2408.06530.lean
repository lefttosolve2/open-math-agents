import OMAStatements.S_arxiv_2408_06530
import Mathlib

/-!
The second inclusion: for x in I ^ (ℓ + 1), x ^ q lies in (I ^ (ℓ + 1)) ^ q = I ^ ((ℓ + 1) q).
The first: by induction, I ^ m is spanned by the monomials ∏ g i ^ a i with ∑ a i = m. For such a
monomial with m = ℓ q + h (q - 1) + 1, write a i = q b i + r i with r i < q. Then ∑ r i ≤ h (q - 1),
so ∑ b i ≥ ℓ + 1, and the monomial is (∏ g i ^ b i) ^ q * ∏ g i ^ r i with ∏ g i ^ b i in I ^ (ℓ + 1).
-/

open Pointwise in
theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06530.main := by
  intro R _ p hp _ h g e ℓ
  dsimp only
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ e := ⟨_, rfl⟩
  rw [← hq]
  have hq0 : 0 < q := by rw [hq]; exact pow_pos hp.pos e
  unfold OMA.S_arxiv_2408_06530.frobeniusPower
  set I := Ideal.span (Set.range g)
  have hgI : ∀ i, g i ∈ I := fun i => Ideal.subset_span ⟨i, rfl⟩
  -- powers of I are spanned by monomials
  have hgen : ∀ m : ℕ, I ^ m ≤
      Ideal.span {y | ∃ a : Fin h → ℕ, ∑ i, a i = m ∧ y = ∏ i, g i ^ a i} := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨0, by simp, by simp⟩
    | succ m ih =>
      rw [pow_succ]
      calc I ^ m * I ≤ Ideal.span {y | ∃ a : Fin h → ℕ, ∑ i, a i = m ∧ y = ∏ i, g i ^ a i} *
            Ideal.span (Set.range g) := Ideal.mul_mono ih le_rfl
        _ = Ideal.span ({y | ∃ a : Fin h → ℕ, ∑ i, a i = m ∧ y = ∏ i, g i ^ a i} *
            Set.range g) := Ideal.span_mul_span' _ _
        _ ≤ _ := by
          rw [Ideal.span_le]
          rintro _ ⟨y, ⟨a, ha, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
          have hsing : ∏ i, g i ^ (Pi.single j 1 : Fin h → ℕ) i = g j := by
            rw [Fintype.prod_eq_single j (fun i hi => by rw [Pi.single_eq_of_ne hi, pow_zero]),
              Pi.single_eq_same, pow_one]
          have hsum : ∑ i, (Pi.single j 1 : Fin h → ℕ) i = 1 := by
            rw [Fintype.sum_eq_single j (fun i hi => Pi.single_eq_of_ne hi 1), Pi.single_eq_same]
          refine Ideal.subset_span ⟨a + Pi.single j 1, ?_, ?_⟩
          · simp only [Pi.add_apply, Finset.sum_add_distrib, hsum, ha]
          · show (∏ i, g i ^ a i) * g j = ∏ i, g i ^ (a + (Pi.single j 1 : Fin h → ℕ)) i
            rw [← hsing, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl (fun i _ => by rw [Pi.add_apply, pow_add])
  -- each monomial of the right degree lies in the Frobenius power
  have hmono : ∀ a : Fin h → ℕ, ∑ i, a i = ℓ * q + h * (q - 1) + 1 →
      ∏ i, g i ^ a i ∈ Ideal.span ((fun x : R => x ^ q) '' ((I ^ (ℓ + 1) : Ideal R) : Set R)) := by
    intro a ha
    have hr : ∑ i, a i % q ≤ h * (q - 1) := by
      calc ∑ i, a i % q ≤ ∑ _i : Fin h, (q - 1) :=
            Finset.sum_le_sum (fun i _ => by have := Nat.mod_lt (a i) hq0; omega)
        _ = h * (q - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hsplit : ∑ i, a i = q * ∑ i, a i / q + ∑ i, a i % q := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => (Nat.div_add_mod (a i) q).symm)
    have hB : ℓ + 1 ≤ ∑ i, a i / q := by
      by_contra hc
      rw [not_le] at hc
      have := Nat.mul_le_mul_left q (Nat.lt_succ_iff.mp hc)
      nlinarith
    have hy : ∏ i, g i ^ (a i / q) ∈ I ^ (ℓ + 1) := by
      apply Ideal.pow_le_pow_right hB
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod (fun i _ => Ideal.pow_mem_pow (hgI i) _)
    have heq : ∏ i, g i ^ a i = (∏ i, g i ^ (a i / q)) ^ q * ∏ i, g i ^ (a i % q) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => by
        rw [← pow_mul, ← pow_add, mul_comm, Nat.div_add_mod])
    rw [heq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, hy, rfl⟩)
  constructor
  · calc I ^ (ℓ * q + h * (q - 1) + 1)
          ≤ Ideal.span {y | ∃ a : Fin h → ℕ, ∑ i, a i = ℓ * q + h * (q - 1) + 1 ∧
            y = ∏ i, g i ^ a i} := hgen _
      _ ≤ _ := by
        rw [Ideal.span_le]
        rintro _ ⟨a, ha, rfl⟩
        exact hmono a ha
  · rw [Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [pow_mul]
    exact Ideal.pow_mem_pow hx q
