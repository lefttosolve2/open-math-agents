import OMAReductions.R_Erdos1074_erdos_1074_parts_i_R2

/-!
Separate convergence on powers of two from the distribution of EHS numbers
in adjacent blocks of length a power of two. The dilation estimate only needs
an error of one whole block, independent of the fixed number of blocks.
-/

namespace OMA.R_Erdos1074_erdos_1074_parts_i_R2_H2_R1

open Filter

/-- Stabilization of the proportions sampled at powers of two. -/
def H1 : Prop :=
  let C := (fun n : ℕ => ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℤ))
  ∀ M : ℕ, 0 < M → ∃ K : ℕ, ∀ a b : ℕ, K ≤ a → K ≤ b →
    (M : ℤ) * |C (2^a) * 2^b - C (2^b) * 2^a| ≤ 2^a * 2^b

/-- For each fixed dilation, the cumulative discrepancy from repeating
the first block is eventually at most the length of one block. -/
def H2 : Prop :=
  let C := (fun n : ℕ => ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℤ))
  ∀ j : ℕ, ∀ᶠ k : ℕ in atTop, |C (j * 2^k) - j * C (2^k)| ≤ 2^k

/-- A dyadic mesh with between L and 2L complete blocks. -/
def H3 : Prop :=
  ∀ L K n : ℕ, 0 < L → L * 2^K ≤ n →
    ∃ k j : ℕ, K ≤ k ∧ L ≤ j ∧ j < 2*L ∧ j * 2^k ≤ n ∧ n < (j+1) * 2^k

theorem mesh : H3 := by
  intro L K n hL hn
  have h : 2^K ≤ n / L := (Nat.le_div_iff_mul_le hL).2 (by rwa [mul_comm])
  obtain ⟨k, hk, hu⟩ := exists_nat_pow_near
    (show 1 ≤ n / L from le_trans (show 1 ≤ (2:ℕ)^K from Nat.succ_le_of_lt (by positivity)) h) (show 1 < (2 : ℕ) by decide)
  have hd : 0 < (2:ℕ)^k := by positivity
  refine ⟨k, n / 2^k, ?_, ?_, ?_, Nat.div_mul_le_self _ _, ?_⟩
  · by_contra! he
    exact hu.not_ge ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he).trans h)
  · exact (Nat.le_div_iff_mul_le hd).2 (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hL).1 hk)
  · apply (Nat.div_lt_iff_lt_mul hd).2
    convert (Nat.div_lt_iff_lt_mul hL).1 hu using 1
    ring
  · exact (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self _)

theorem monoC : Monotone (fun n : ℕ => ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℤ)) := by
  intro a b hab
  apply Int.ofNat_le.mpr
  exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.Iio_subset_Iio hab))
    ((Set.finite_Iio b).subset Set.inter_subset_right)

theorem boundC (n : ℕ) : (fun n : ℕ => ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℤ)) n ≤ n := by
  have h := Set.ncard_le_ncard (Set.inter_subset_right :
    Erdos1074.EHSNumbers ∩ Set.Iio n ⊆ Set.Iio n) (Set.finite_Iio n)
  simpa using (Int.ofNat_le.mpr h)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1074_erdos_1074_parts_i_R2.H2 := by
  let C := (fun n : ℕ => ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℤ))
  intro h1 h2 h3 M hM
  obtain ⟨B, hb⟩ := h1 (2*M) (by positivity)
  have ev : ∀ᶠ k : ℕ in atTop, ∀ j ∈ Set.Iic (2*(4*M)),
      |C (j * 2^k) - j * C (2^k)| ≤ 2^k :=
    (Set.finite_Iic _).eventually_all.mpr fun j _ => h2 j
  obtain ⟨K, hk⟩ := eventually_atTop.1 ev
  let a := 4*M * 2^(max K B)
  have ha : 4*M * 2^(max K B) < 2^a := Nat.lt_two_pow_self
  have haB : B ≤ a := by
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_max_right K B)).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans ha.le)
  refine ⟨2^a, by positivity, ?_⟩
  intro n hn
  obtain ⟨k,j,hk',hl,hj,lo,hi⟩ := h3 (4*M) (max K B) n (by positivity) (ha.le.trans hn)
  have H := hk k ((le_max_left _ _).trans hk')
  have left : -(2:ℤ)^k ≤ C n - j * C (2^k) := (abs_le.mp (H j hj.le)).1.trans
    (sub_le_sub (monoC lo) le_rfl)
  have right : C n - ((j:ℤ)+1) * C (2^k) ≤ 2^k := by
    exact (sub_le_sub (monoC hi.le) le_rfl).trans (by
      simpa only [Nat.cast_add, Nat.cast_one] using (abs_le.mp (H (j+1) hj)).2)
  have low : (j:ℤ)*2^k ≤ n := by exact_mod_cast lo
  have high : (n:ℤ) ≤ (j+1:ℤ)*2^k := by exact_mod_cast hi.le
  have hc : C (2^k) ≤ 2^k := by exact_mod_cast boundC (2^k)
  have cp : 0 ≤ C (2^k) := Int.ofNat_nonneg _
  have dp : (0:ℤ) < 2^k := by positivity
  have err : |C (2^k) * n - C n * 2^k| ≤ 2 * 2^k * 2^k := by
    have e := mul_le_mul_of_nonneg_right hc dp.le
    apply abs_le.mpr
    constructor
    · linarith only [e, mul_le_mul_of_nonneg_right right dp.le,
        mul_le_mul_of_nonneg_right low cp]
    · linarith only [e, mul_le_mul_of_nonneg_right left dp.le,
        mul_le_mul_of_nonneg_right high cp]
  have size : 4 * (M:ℤ) * 2^k ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_right (2^k) hl).trans lo
  have base : 2*(M:ℤ) * |C (2^a) * 2^k - C (2^k) * 2^a| ≤ 2^a * 2^k := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      hb a k haB ((le_max_right _ _).trans hk')
  rw [← abs_of_nonneg (show 0 ≤ 2*(M:ℤ) by positivity), ← abs_mul] at base
  have b := mul_le_mul_of_nonneg_right (abs_le.mp base).1 (Int.ofNat_nonneg n)
  have t := mul_le_mul_of_nonneg_right (abs_le.mp base).2 (Int.ofNat_nonneg n)
  have s := mul_le_mul_of_nonneg_right size (show (0:ℤ) ≤ 2^a * 2^k by positivity)
  have p : 0 ≤ (M:ℤ)*2^a := by positivity
  change (M:ℤ) * |C (2^a) * n - C n * ((2^a:ℕ):ℤ)| ≤ ((2^a:ℕ):ℤ) * n
  rw [Nat.cast_pow, Nat.cast_ofNat, ← abs_of_nonneg (Int.ofNat_nonneg M), ← abs_mul]
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_right _ dp
    linarith only [b, s, mul_le_mul_of_nonneg_right (abs_le.mp err).1 p]
  · apply le_of_mul_le_mul_right _ dp
    linarith only [t, s, mul_le_mul_of_nonneg_right (abs_le.mp err).2 p]

end OMA.R_Erdos1074_erdos_1074_parts_i_R2_H2_R1
