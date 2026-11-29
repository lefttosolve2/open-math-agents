import OMAStatements.S_mo_227924
import Mathlib

open OMA.S_mo_227924

/- Non-degenerate counterexample (m = 1, n = 0, so m is not divisible by c): c = p a large prime,
L = p / 7, A = the units q whose representative q.val lies in [1, L]. A is symmetric around
K = L + 1 (q.val = v maps to L + 1 - v), and card A = L is far above p^(1/2). Every term
exp(2 pi i q.val / p) has argument in [0, 2 pi / 7], so its real part is at least 1/2 and the
sum has norm at least L / 2, which is not O(p^(1/2)). -/

lemma e_re_hv (p : ℕ) (x : ZMod p) : (e p x).re = Real.cos (2 * Real.pi * (x.val : ℝ) / p) := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℕ) : ℂ) / (p : ℂ)
      = ((2 * Real.pi * (x.val : ℝ) / p : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

lemma cos_half_hv (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 1 / 2 ≤ Real.cos x := by
  have := Real.one_sub_sq_div_two_le_cos (x := x)
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227924.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (Nat.ceil ((14 * |C| + 14) ^ 2) + 100)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact (1 < p) := ⟨hp.one_lt⟩
  have h100 : 100 ≤ p := by omega
  obtain ⟨L, hL⟩ : ∃ L, L = p / 7 := ⟨_, rfl⟩
  have hLp : 7 * L ≤ p := by omega
  have hLp2 : p < 7 * (L + 1) := by omega
  set A : Finset (ZMod p)ˣ := Finset.univ.filter (fun q => (q : ZMod p).val ≤ L) with hA
  -- the size of A
  have hcop : ∀ j ∈ Finset.Icc 1 L, Nat.Coprime j p := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  let f : ℕ → (ZMod p)ˣ := fun j => if h : Nat.Coprime j p then ZMod.unitOfCoprime j h else 1
  have hf : ∀ j ∈ Finset.Icc 1 L, ((f j : (ZMod p)ˣ) : ZMod p) = (j : ZMod p) := by
    intro j hj
    simp only [f, dif_pos (hcop j hj), ZMod.coe_unitOfCoprime]
  have hcard : L ≤ A.card := by
    have h := Finset.card_le_card_of_injOn (s := Finset.Icc 1 L) (t := A) f ?_ ?_
    · simpa using h
    · intro j hj
      have hj' := hj
      rw [Finset.mem_coe, Finset.mem_Icc] at hj'
      rw [Finset.mem_coe, hA, Finset.mem_filter, hf j hj, ZMod.val_cast_of_lt (by omega)]
      exact ⟨Finset.mem_univ _, hj'.2⟩
    · intro i hi j hj hij
      have hi' := hi
      have hj' := hj
      rw [Finset.mem_coe, Finset.mem_Icc] at hi' hj'
      have h2 : ((f i : (ZMod p)ˣ) : ZMod p) = ((f j : (ZMod p)ˣ) : ZMod p) := by rw [hij]
      rw [hf i hi, hf j hj] at h2
      have h3 := congrArg ZMod.val h2
      rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at h3
  -- symmetry around K = L + 1
  have hsym : ∃ K : ZMod p, ∀ q ∈ A, IsUnit (K - (q : ZMod p)) →
      ∃ r ∈ A, (r : ZMod p) = K - q := by
    refine ⟨((L + 1 : ℕ) : ZMod p), fun q hq hu => ⟨hu.unit, ?_, hu.unit_spec⟩⟩
    rw [hA, Finset.mem_filter] at hq ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [IsUnit.unit_spec]
    have hv1 : (q : ZMod p).val ≠ 0 := by
      rw [Ne, ZMod.val_eq_zero]; exact Units.ne_zero q
    have hq' : (q : ZMod p) = (((q : ZMod p).val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val _).symm
    rw [hq', ← Nat.cast_sub (by omega), ZMod.val_cast_of_lt (by omega)]
    omega
  -- the real part of the sum
  have hre : (A.card : ℝ) / 2 ≤ (Kl p 1 0 A).re := by
    unfold Kl
    rw [Complex.re_sum]
    have hterm : ∀ q ∈ A, (1 / 2 : ℝ) ≤ (e p ((q : ZMod p) * ((1 : ℤ) : ZMod p)
        + ((0 : ℤ) : ZMod p) * ((q⁻¹ : (ZMod p)ˣ) : ZMod p))).re := by
      intro q hq
      rw [Int.cast_one, Int.cast_zero, mul_one, zero_mul, add_zero, e_re_hv]
      rw [hA, Finset.mem_filter] at hq
      have hv : ((q : ZMod p).val : ℝ) ≤ L := by exact_mod_cast hq.2
      have hLr : (7 : ℝ) * L ≤ p := by exact_mod_cast hLp
      have hpr : (0 : ℝ) < p := by positivity
      apply cos_half_hv
      · positivity
      · rw [div_le_one hpr]
        have := Real.pi_lt_d2
        have h0 : (0 : ℝ) ≤ ((q : ZMod p).val : ℝ) := by positivity
        nlinarith
    have := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  have hpR : (100 : ℝ) ≤ p := by exact_mod_cast h100
  have hss : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by positivity)
  have hbig : (14 * |C| + 14) ^ 2 ≤ (p : ℝ) := by
    have h1 := Nat.le_ceil ((14 * |C| + 14) ^ 2)
    have h2 : ((Nat.ceil ((14 * |C| + 14) ^ 2) : ℕ) : ℝ) ≤ p := by
      exact_mod_cast (by omega : Nat.ceil ((14 * |C| + 14) ^ 2) ≤ p)
    linarith
  have hs : 14 * |C| + 14 ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; exact hbig
  have hLr2 : (p : ℝ) < 7 * ((L : ℝ) + 1) := by exact_mod_cast hLp2
  have hcr : (L : ℝ) ≤ A.card := by exact_mod_cast hcard
  have hCa : C ≤ |C| := le_abs_self C
  have hCa0 : 0 ≤ |C| := abs_nonneg C
  have hs0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hkey : 2 * (|C| + 1) * Real.sqrt p ≤ (p : ℝ) / 7 := by nlinarith
  have hsize : Real.sqrt p ≤ (A.card : ℝ) := by nlinarith
  have h := hC p (by omega) 1 0 A hsym hsize
  have hn := Complex.re_le_norm (Kl p 1 0 A)
  nlinarith
