import OMAStatements.S_mo_227924
import Mathlib

open OMA.S_mo_227924

lemma mo227924_cos (q v : ℕ) (hq : 0 < q) (hv : 6 * v ≤ q) :
    1 / 2 ≤ (e q (v : ZMod q)).re := by
  unfold e
  rw [ZMod.val_cast_of_lt (by omega)]
  have h : (2 * Real.pi * Complex.I * (v : ℂ) / (q : ℂ)) =
      ((2 * Real.pi * v / q : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hx0 : 0 ≤ 2 * Real.pi * v / q := by positivity
  have hv' : (6 * v : ℝ) ≤ q := by exact_mod_cast hv
  have hx : 2 * Real.pi * v / q ≤ Real.pi / 3 := by
    rw [div_le_iff₀ hqR]; nlinarith [Real.pi_pos]
  have := Real.cos_le_cos_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos]) hx
  rw [Real.cos_pi_div_three] at this
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227924.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨q, hqN, hq⟩ := Nat.exists_infinite_primes (⌈(12 * |C| + 12) ^ 2⌉₊ + 144)
  haveI := Fact.mk hq
  have hq0 : 0 < q := hq.pos
  set K : ℕ := q / 6 with hK
  have hK6 : 6 * K ≤ q := Nat.mul_div_le q 6
  have hKq : K < q := by omega
  have hcop : ∀ v : ℕ, 0 < v → v < q → Nat.Coprime v q := fun v h0 h1 =>
    (Nat.coprime_of_lt_prime h0.ne' h1 hq).symm
  let A : Finset (ZMod q)ˣ :=
    Finset.univ.filter fun u => 0 < (u : ZMod q).val ∧ (u : ZMod q).val < K
  have hval : ∀ (v : ℕ) (h0 : 0 < v) (h1 : v < q),
      ((ZMod.unitOfCoprime v (hcop v h0 h1) : (ZMod q)ˣ) : ZMod q).val = v := by
    intro v h0 h1
    rw [ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt h1]
  -- card of A
  have hcard : K - 1 ≤ A.card := by
    have h := Finset.card_le_card_of_injOn (s := Finset.Ioo 0 K) (t := A)
      (fun v => if h : 0 < v ∧ v < q then ZMod.unitOfCoprime v (hcop v h.1 h.2) else 1)
      (by
        intro v hv
        have hv' := Finset.mem_Ioo.mp hv
        have hvq : v < q := by omega
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, A]
        rw [dif_pos ⟨hv'.1, hvq⟩, hval v hv'.1 hvq]
        exact hv')
      (by
        intro a ha b hb hab
        have ha' := Finset.mem_Ioo.mp ha
        have hb' := Finset.mem_Ioo.mp hb
        simp only at hab
        rw [dif_pos ⟨ha'.1, by omega⟩, dif_pos ⟨hb'.1, by omega⟩] at hab
        have := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q).val) hab
        try simp only at this
        rwa [hval a ha'.1 (by omega), hval b hb'.1 (by omega)] at this)
    simpa using h
  -- symmetry around K
  have hsym : ∃ K' : ZMod q, ∀ p ∈ A, IsUnit (K' - (p : ZMod q)) →
      ∃ r ∈ A, (r : ZMod q) = K' - p := by
    refine ⟨(K : ZMod q), fun p hp _ => ?_⟩
    have hp' := (Finset.mem_filter.mp hp).2
    set v := (p : ZMod q).val
    have h0 : 0 < K - v := by omega
    have h1 : K - v < q := by omega
    refine ⟨ZMod.unitOfCoprime (K - v) (hcop _ h0 h1), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
      rw [hval _ h0 h1]; omega
    · rw [ZMod.coe_unitOfCoprime, Nat.cast_sub hp'.2.le, ZMod.natCast_zmod_val]
  -- sizes as reals
  have hqR : (⌈(12 * |C| + 12) ^ 2⌉₊ : ℝ) + 144 ≤ q := by exact_mod_cast hqN
  have hceil := Nat.le_ceil ((12 * |C| + 12) ^ 2)
  set s := Real.sqrt q with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = q := Real.sq_sqrt (by positivity)
  have hsbig : 12 * |C| + 12 ≤ s := by
    rw [hs]; apply Real.le_sqrt_of_sq_le; linarith
  have hKR : (q : ℝ) / 6 - 1 ≤ K := by
    have : q < 6 * (K + 1) := by omega
    have : (q : ℝ) < 6 * (K + 1) := by exact_mod_cast this
    linarith
  have hcardR : (K : ℝ) - 1 ≤ A.card := by
    have := hcard
    have h2 : ((K - 1 : ℕ) : ℝ) ≤ A.card := by exact_mod_cast this
    have h3 : (K : ℝ) - 1 ≤ ((K - 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos K with h | h
      · rw [h]; simp
      · rw [Nat.cast_sub h]; simp
    linarith
  have hCabs := le_abs_self C
  have hsq : s ≤ A.card := by nlinarith
  have hmain := hC q hq0 1 0 A hsym hsq
  -- lower bound on the sum
  have hre : (A.card : ℝ) / 2 ≤ (Kl q 1 0 A).re := by
    unfold Kl
    rw [Complex.re_sum]
    have : ∀ p ∈ A, 1 / 2 ≤ (e q ((p : ZMod q) * ((1 : ℤ) : ZMod q) +
        ((0 : ℤ) : ZMod q) * ((p⁻¹ : (ZMod q)ˣ) : ZMod q))).re := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have e1 : (p : ZMod q) * ((1 : ℤ) : ZMod q) + ((0 : ℤ) : ZMod q) * ((p⁻¹ : (ZMod q)ˣ) : ZMod q) =
          (((p : ZMod q).val : ℕ) : ZMod q) := by rw [ZMod.natCast_zmod_val, Int.cast_one, Int.cast_zero, mul_one, zero_mul, add_zero]
      rw [e1]
      exact mo227924_cos q _ hq0 (by omega)
    calc (A.card : ℝ) / 2 = ∑ _p ∈ A, (1 / 2 : ℝ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum this
  have hnorm := Complex.re_le_norm (Kl q 1 0 A)
  nlinarith
