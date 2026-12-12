import OMAStatements.S_mo_115580

/-!
On an interval where π is constant, F moves by the same unit step every
time. This makes (F, π) injective. For congruence counts we add the
oriented remainder of F - r to the discrepancy multiplied by q. One
unit step preserves this corrected discrepancy. Reversing direction at a
prime costs at most q. Chebyshev's upper bound then proves both limits.

The cutoff identity and sign observation also appear in the earlier
Left to Solve desk note 642809 by @gjervis-max.
-/

open OMA.S_mo_115580
open Filter Topology

namespace AltPrime

private def step (n : ℕ) : ℤ := (-1 : ℤ) ^ n.primeCounting

private lemma step_sq (n : ℕ) : step n * step n = 1 := by
  unfold step
  rw [← mul_pow]
  norm_num

private lemma step_abs (n : ℕ) : |step n| = 1 := by simp [step, abs_pow]

private lemma F_next (n : ℕ) (hn : 1 ≤ n) : F (n + 1) = F n + step (n + 1) :=
  Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1) _

private lemma pc_next (n : ℕ) : (n + 1).primeCounting =
    n.primeCounting + if (n + 1).Prime then 1 else 0 := Nat.count_succ _ _

/-- Exact cutoff version of the alternating-prime formula. -/
theorem cutoff (n : ℕ) (hn : 1 ≤ n) :
    F n = (-1 : ℤ) ^ n.primeCounting * (n + 1) - 2 - 2 * A n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [F, A]
  | succ n hn ih =>
    rw [F_next n hn, ih]
    unfold step A
    simp only [Finset.sum_filter]
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1)]
    by_cases hp : (n + 1).Prime
    · simp only [pc_next n, hp, if_true, pow_succ, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [pc_next n, hp, if_false, add_zero, Nat.cast_add, Nat.cast_one]
      ring

private lemma abs_F_le (n : ℕ) (hn : 1 ≤ n) : |F n| ≤ (n : ℤ) - 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [F]
  | succ n hn ih =>
    rw [F_next n hn]
    have h := abs_add_le (F n) (step (n + 1))
    rw [step_abs] at h
    omega

theorem signed_cutoff (n : ℕ) (hn : 1 ≤ n) :
    |F n + 2| = |(n : ℤ) + 1 - 2 * (|A n|)| := by
  have hs : step n = 1 ∨ step n = -1 := by
    exact (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (step_abs n)
  have he := cutoff n hn
  change F n = step n * (n + 1) - 2 - 2 * A n at he
  have hf := abs_F_le n hn
  rw [abs_le] at hf
  rcases hs with h | h
  · rw [h, one_mul] at he
    rw [abs_of_nonneg (show 0 ≤ A n by omega)]
    congr 1
    omega
  · rw [h, neg_one_mul] at he
    rw [abs_of_nonpos (show A n ≤ 0 by omega), ← abs_neg (F n + 2)]
    congr 1
    omega

private lemma flat_step (x y : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y)
    (he : x.primeCounting = y.primeCounting) :
    F y = F x + (y - (x : ℤ)) * step x := by
  induction y, hxy using Nat.le_induction with
  | base => ring
  | succ y hy ih =>
    have he' : x.primeCounting = y.primeCounting :=
      le_antisymm (Nat.monotone_primeCounting hy)
        ((Nat.monotone_primeCounting (Nat.le_succ y)).trans he.ge)
    have hs : step (y + 1) = step x := by simp only [step, he]
    rw [F_next y (by omega), ih he', hs]
    push_cast
    ring

private lemma separate (x y : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y)
    (he : x.primeCounting = y.primeCounting) (hF : F x = F y) : x = y := by
  have hh := flat_step x y hx hxy he
  rw [← hF] at hh
  have hz : (y - (x : ℤ)) * step x = 0 := by omega
  have hn : step x ≠ 0 := by simp [step]
  have := (mul_eq_zero.mp hz).resolve_right hn
  omega

/-- On each plateau of the prime counting function F takes each value at most once. -/
theorem hit_bound (x : ℕ) (s : Finset ℤ) :
    hits x s ≤ s.card * (x.primeCounting + 1) := by
  rw [← Finset.card_range (x.primeCounting + 1), ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun n : ℕ ↦ (F n, n.primeCounting))
  · intro n hn
    obtain ⟨hi, hf⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_product.mpr ⟨hf, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.monotone_primeCounting (Finset.mem_Icc.mp hi).2))⟩
  · intro n hn m hm hh
    have hn₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hm₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have he : n.primeCounting = m.primeCounting := congrArg Prod.snd hh
    have hf : F n = F m := congrArg Prod.fst hh
    rcases le_total n m with h | h
    · exact separate n m (by omega) h he hf
    · exact (separate m n (by omega) h he.symm hf.symm).symm

private lemma wrap (z q : ℤ) (hq : 0 < q) :
    (z + 1) % q + (if q ∣ z + 1 then q else 0) = z % q + 1 := by
  have ha := Int.emod_nonneg z hq.ne'
  have hb := Int.emod_lt_of_pos z hq
  simp only [Int.dvd_iff_emod_eq_zero]
  rw [← Int.emod_add_emod z q 1]
  by_cases he : z % q + 1 = q
  · rw [he]
    simp
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp [show z % q + 1 ≠ 0 by omega]

private def offset (x q : ℕ) (r : ℤ) (s : ℤ) : ℤ :=
  (q : ℤ) * residues x q r - ((x : ℤ) - 1) + (s * (F x - r)) % q

private lemma offset_next (x q : ℕ) (r : ℤ) (hx : 1 ≤ x) (hq : 0 < q) :
    offset (x + 1) q r (step (x + 1)) = offset x q r (step (x + 1)) := by
  let s := step (x + 1)
  let z := s * (F x - r)
  have hs : s * s = 1 := step_sq _
  have he : s * (F (x + 1) - r) = z + 1 := by
    rw [F_next x hx]
    change s * (F x + s - r) = s * (F x - r) + 1
    linear_combination hs
  have he' : (q : ℤ) ∣ F (x + 1) - r ↔ (q : ℤ) ∣ z + 1 := by
    rw [← he]
    refine ⟨fun h ↦ dvd_mul_of_dvd_right h _, fun h ↦ ?_⟩
    have h' := dvd_mul_of_dvd_left h s
    rw [mul_right_comm, hs, one_mul] at h'
    exact h'
  have ha : residues (x + 1) q r =
      residues x q r + if (q : ℤ) ∣ F (x + 1) - r then 1 else 0 := by
    simp only [residues, Finset.card_filter]
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ x + 1)]
  have hw := wrap z q (by omega)
  change offset (x + 1) q r s = offset x q r s
  unfold offset
  rw [he, ha]
  simp only [he']
  change _ = _ + z % q
  split_ifs at hw ⊢ <;> push_cast <;> linarith

private lemma offset_bound (x q : ℕ) (r : ℤ) (hx : 1 ≤ x) (hq : 0 < q) :
    -((x.primeCounting : ℤ) * q) ≤ offset x q r (step x) ∧
    offset x q r (step x) ≤ (x.primeCounting : ℤ) * q + q := by
  induction x, hx using Nat.le_induction with
  | base =>
    have ha := Int.emod_nonneg (1 * (F 1 - r)) (by omega : (q : ℤ) ≠ 0)
    have hb := Int.emod_lt_of_pos (1 * (F 1 - r)) (by omega : (0 : ℤ) < q)
    simp [offset, residues, step, F] at ha hb ⊢
    omega
  | succ x hx ih =>
    rw [offset_next x q r hx hq]
    by_cases he : x.primeCounting = (x + 1).primeCounting
    · rw [show step (x + 1) = step x by simp only [step, he], ← he]
      exact ih
    · have hlt : x.primeCounting < (x + 1).primeCounting :=
        lt_of_le_of_ne (Nat.monotone_primeCounting (Nat.le_succ x)) he
      have hm := mul_le_mul_of_nonneg_right
        (show (x.primeCounting : ℤ) + 1 ≤ (x + 1).primeCounting by omega)
        (show (0 : ℤ) ≤ q by omega)
      rw [add_mul, one_mul] at hm
      have hm₁ (s : ℤ) := Int.emod_nonneg (s * (F x - r)) (by omega : (q : ℤ) ≠ 0)
      have hm₂ (s : ℤ) := Int.emod_lt_of_pos (s * (F x - r)) (by omega : (0 : ℤ) < q)
      unfold offset at ih ⊢
      specialize hm₁ (step x)
      have h₁ := Int.emod_nonneg (step (x + 1) * (F x - r)) (by omega : (q : ℤ) ≠ 0)
      have h₂ := hm₂ (step (x + 1))
      specialize hm₂ (step x)
      omega

theorem discrepancy (x q : ℕ) (r : ℤ) (hx : 1 ≤ x) (hq : 0 < q) :
    |(q : ℤ) * residues x q r - ((x : ℤ) - 1)| ≤ ((x.primeCounting : ℤ) + 1) * q := by
  have h := offset_bound x q r hx hq
  unfold offset at h
  have ha := Int.emod_nonneg (step x * (F x - r)) (by omega : (q : ℤ) ≠ 0)
  have hb := Int.emod_lt_of_pos (step x * (F x - r)) (by omega : (0 : ℤ) < q)
  rw [add_mul, one_mul, abs_le]
  omega

private lemma small_count (w b : ℕ → ℕ)
    (hw : Tendsto (fun x ↦ (w x : ℝ) / Real.log x) atTop (𝓝 0))
    (hb : ∀ x, 1 ≤ x → b x ≤ w x * (x.primeCounting + 1)) :
    Tendsto (fun x ↦ (b x : ℝ) / x) atTop (𝓝 0) := by
  have hpc := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  have ht := hw.mul_const (Real.log 4 + 2)
  rw [zero_mul] at ht
  refine squeeze_zero' (Eventually.of_forall fun x ↦ by positivity) ?_ ht
  filter_upwards [hpc, eventually_ge_atTop 2] with x hp hx
  rw [Nat.floor_natCast] at hp
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have hx₀ : (0 : ℝ) < x := by linarith
  have hl := Real.log_pos hx'
  have hp' : (x.primeCounting : ℝ) + 1 ≤ (Real.log 4 + 2) * x / Real.log x := by
    rw [le_div_iff₀ hl] at hp ⊢
    nlinarith [Real.log_le_sub_one_of_pos hx₀]
  have hb' : (b x : ℝ) ≤ (w x : ℝ) * (x.primeCounting + (1 : ℝ)) :=
    by exact_mod_cast hb x (by omega)
  calc
    _ ≤ (w x : ℝ) * ((Real.log 4 + 2) * x / Real.log x) / x :=
      div_le_div_of_nonneg_right
        (hb'.trans (mul_le_mul_of_nonneg_left hp' (by positivity))) hx₀.le
    _ = _ := by field_simp

/-- Density zero for every moving set of target values of size o(log X). -/
theorem sparse (s : ℕ → Finset ℤ)
    (hs : Tendsto (fun x ↦ ((s x).card : ℝ) / Real.log x) atTop (𝓝 0)) :
    Tendsto (fun x ↦ (hits x (s x) : ℝ) / x) atTop (𝓝 0) :=
  small_count (fun x ↦ (s x).card) _ hs fun x _ ↦ hit_bound x (s x)

private lemma one_over_log :
    Tendsto (fun x : ℕ ↦ 1 / Real.log x) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- In particular, |F| exceeds any prescribed o(log X) threshold in density. -/
theorem escape (t : ℕ → ℕ)
    (ht : Tendsto (fun x ↦ (t x : ℝ) / Real.log x) atTop (𝓝 0)) :
    Tendsto (fun x ↦ (hits x (Finset.Icc (-(t x : ℤ)) (t x)) : ℝ) / x) atTop (𝓝 0) := by
  apply sparse
  have h := (ht.add ht).add one_over_log
  rw [add_zero, add_zero] at h
  refine h.congr' <| Eventually.of_forall fun x ↦ ?_
  have he : (Finset.Icc (-(t x : ℤ)) (t x)).card = t x + t x + 1 := by
    rw [Int.card_Icc]
    omega
  dsimp only
  rw [he]
  push_cast
  ring

/-- Relative equidistribution, even if the residue and modulus vary with X. -/
theorem uniform (q : ℕ → ℕ) (r : ℕ → ℤ) (hq : ∀ x, 0 < q x)
    (ht : Tendsto (fun x ↦ (q x : ℝ) / Real.log x) atTop (𝓝 0)) :
    Tendsto (fun x ↦ (q x : ℝ) * residues x (q x) (r x) / x) atTop (𝓝 1) := by
  let D (x : ℕ) := (q x : ℤ) * residues x (q x) (r x) - ((x : ℤ) - 1)
  have hd : Tendsto (fun x ↦ (D x : ℝ) / x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := small_count q (fun x ↦ (D x).natAbs) ht (by
      intro x hx
      have h := discrepancy x (q x) (r x) hx (hq x)
      rw [mul_comm ((x.primeCounting : ℤ) + 1)] at h
      change (D x).natAbs ≤ _
      zify
      simpa [D] using h)
    simpa [Real.norm_eq_abs, abs_div] using hh
  have hu : Tendsto (fun x : ℕ ↦ (1 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hv := (hd.sub hu).add_const 1
  rw [sub_zero, zero_add] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  dsimp [D]
  push_cast
  field_simp
  ring

/-- A pointwise little-o estimate for F is equivalent to the corresponding
asymptotic for the alternating prime sum with a value cutoff. -/
theorem pointwise_iff :
    Tendsto (fun x : ℕ ↦ (F x : ℝ) / x) atTop (𝓝 0) ↔
    Tendsto (fun x : ℕ ↦ 2 * |(A x : ℝ)| / x) atTop (𝓝 1) := by
  let f := fun x : ℕ ↦ (F x : ℝ) / x
  let g := fun x : ℕ ↦ 2 * |(A x : ℝ)| / x
  let u := fun x : ℕ ↦ f x + 2 / x
  let v := fun x : ℕ ↦ 1 + 1 / (x : ℝ) - g x
  have h₁ : Tendsto (fun x : ℕ ↦ (1 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun x : ℕ ↦ (2 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₃ : Tendsto (fun x : ℕ ↦ 1 + 1 / (x : ℝ)) atTop (𝓝 1) := by
    simpa using h₁.const_add 1
  have huv : Tendsto u atTop (𝓝 0) ↔ Tendsto v atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero, tendsto_zero_iff_abs_tendsto_zero v]
    apply tendsto_congr'
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hs : |(F x : ℝ) + 2| = |(x : ℝ) + 1 - 2 * (|(A x : ℝ)|)| :=
      by exact_mod_cast signed_cutoff x hx
    have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
    dsimp [u, v, f, g]
    rw [← add_div, abs_div, hs, ← abs_div, sub_div, add_div, div_self hx']
  change Tendsto f atTop (𝓝 0) ↔ Tendsto g atTop (𝓝 1)
  constructor
  · intro hf
    have hu : Tendsto u atTop (𝓝 0) := by simpa [u] using hf.add h₂
    have hg := h₃.sub (huv.mp hu)
    simpa [v] using hg
  · intro hg
    have hv : Tendsto v atTop (𝓝 0) := by simpa [v] using h₃.sub hg
    simpa [u] using (huv.mpr hv).sub h₂

end AltPrime

open AltPrime

theorem OMA.solution : type_of% @OMA.S_mo_115580.main := by
  exact ⟨hit_bound, sparse, escape, discrepancy, uniform, cutoff, pointwise_iff⟩
