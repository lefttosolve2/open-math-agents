import OMAStatements.S_mo_194480
import Mathlib.Tactic

/- Crux. For every type K with Field K, LinearOrder K and IsStrictOrderedRing K,
   every r : K, every n : ℕ with 0 < n, and every k : ℤ with k.natAbs ≤ n,
   the sum over i ∈ Icc (-(n : ℤ)) (n : ℤ) of macdonaldCoeff r n i *
   plancherelMellin r (k + i) equals if k.natAbs = n then (1 + r) / 2 else 0. -/

namespace OMA.S_mo_194480

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private noncomputable def window (n : ℕ) : Finset ℤ := Icc (-(n : ℤ)) (n : ℤ)

private theorem mem_window {k : ℤ} {n : ℕ} : k ∈ window n ↔ k.natAbs ≤ n := by
  rw [window, mem_Icc]
  rcases Int.natAbs_eq k with h | h <;> omega

private theorem natAbs_eq_endpoints {k : ℤ} {n : ℕ} :
    k.natAbs = n ↔ k = -(n : ℤ) ∨ k = (n : ℤ) := by
  constructor
  · intro h
    rcases Int.natAbs_eq k with h' | h'
    · right
      omega
    · left
      omega
  · rintro (h | h) <;> simp [h]

private def primitive (r : K) (k : ℤ) : K :=
  if 0 ≤ k then r ^ k.toNat / 2 else -(r ^ (-k - 1).toNat) / 2

private theorem primitive_forward (r : K) (k : ℤ) (hk : 0 ≤ k) :
    primitive r (k + 1) = r * primitive r k := by
  have h : (k + 1).toNat = k.toNat + 1 := by omega
  rw [primitive, if_pos (by omega), primitive, if_pos hk, h, pow_succ]
  ring

private theorem primitive_backward (r : K) (k : ℤ) (hk : k < 0) :
    primitive r (k - 1) = r * primitive r k := by
  have h : (-(k - 1) - 1).toNat = (-k - 1).toNat + 1 := by omega
  rw [primitive, if_neg (by omega), primitive, if_neg (by omega), h, pow_succ]
  ring

private theorem mellin_difference (r : K) (k : ℤ) :
    plancherelMellin r k = primitive r k - primitive r (k - 1) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have h := Int.natAbs_of_nonneg (a := -k) (by omega)
    rw [Int.natAbs_neg] at h
    have he : k.natAbs - 1 = (-k - 1).toNat := by omega
    rw [primitive_backward r k hk, plancherelMellin, if_neg (by omega), he,
      primitive, if_neg (by omega)]
    ring
  · norm_num [plancherelMellin, primitive]
  · have h := Int.natAbs_of_nonneg hk.le
    have he : k.natAbs - 1 = (k - 1).toNat := by omega
    have hs := primitive_forward r (k - 1) (by omega)
    rw [sub_add_cancel] at hs
    rw [hs, plancherelMellin, if_neg (by omega), he, primitive, if_pos (by omega)]
    ring

private theorem sum_mellin (r : K) (a b : ℤ) (hab : a ≤ b) :
    (∑ k ∈ Icc a b, plancherelMellin r k) = primitive r b - primitive r (a - 1) := by
  let d := (b - a + 1).toNat
  have hd : (d : ℤ) = b - a + 1 := Int.toNat_of_nonneg (by omega)
  have h := sum_range_sub (fun i : ℕ => primitive r (a - 1 + i)) d
  have hz : a - 1 + ((0 : ℕ) : ℤ) = a - 1 := by omega
  rw [hz] at h
  rw [← show a - 1 + (d : ℤ) = b by omega, ← h]
  symm
  refine sum_bij (fun i _ => a + (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  · intro i _ j _ hij
    omega
  · intro k hk
    rw [mem_Icc] at hk
    refine ⟨(k - a).toNat, mem_range.mpr (by omega), by omega⟩
  · intro i _
    rw [mellin_difference]
    congr 1 <;> congr 1 <;> omega

private theorem sum_translate (f : ℤ → K) (a b k : ℤ) :
    (∑ i ∈ Icc a b, f (k + i)) = ∑ i ∈ Icc (k + a) (k + b), f i := by
  refine sum_bij (fun i _ => k + i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [mem_Icc] at hi ⊢
    omega
  · intro i _ j _ hij
    omega
  · intro i hi
    rw [mem_Icc] at hi
    exact ⟨i - k, mem_Icc.mpr (by omega), by omega⟩

private theorem shifted_mellin (r : K) (n : ℕ) (k : ℤ) :
    (∑ i ∈ window n, plancherelMellin r (k + i)) =
      primitive r (k + n) - primitive r (k - n - 1) := by
  unfold window
  rw [sum_translate, sum_mellin _ _ _ (by omega), sub_eq_add_neg k]

private theorem coeff_outside (r : K) {n : ℕ} {i : ℤ} (hi : i ∉ window n) :
    macdonaldCoeff r n i = 0 := by
  rw [mem_window, not_le] at hi
  by_cases hn : n = 0
  · have hz : i ≠ 0 := by
      rintro rfl
      simp at hi
    simp [macdonaldCoeff, hn, hz]
  · simp [macdonaldCoeff, hn, ne_of_gt hi, not_lt_of_gt hi]

private theorem coeff_interval (r : K) {n : ℕ} (hn : 0 < n) {i : ℤ}
    (hi : i ∈ window n) :
    macdonaldCoeff r n i = 1 - (if i ∈ window (n - 1) then r else 0) := by
  rw [mem_window] at hi
  simp only [mem_window, macdonaldCoeff, if_neg (ne_of_gt hn)]
  by_cases h : i.natAbs = n
  · rw [if_pos h, if_neg (by omega), sub_zero]
  · rw [if_neg h, if_pos (by omega), if_pos (by omega)]

private theorem inner_convolution (r : K) (n : ℕ) (hn : 0 < n) (k : ℤ)
    (hk : k ∈ window n) :
    (∑ i ∈ window n, macdonaldCoeff r n i * plancherelMellin r (k + i)) =
      if k.natAbs = n then (1 + r) / 2 else 0 := by
  have hf : (window n).filter (fun i => i ∈ window (n - 1)) = window (n - 1) := by
    ext i
    simp only [mem_filter, mem_window]
    omega
  have hs :
      (∑ i ∈ window n, macdonaldCoeff r n i * plancherelMellin r (k + i)) =
        (∑ i ∈ window n, plancherelMellin r (k + i)) -
        r * (∑ i ∈ window (n - 1), plancherelMellin r (k + i)) := by
    rw [mul_sum, ← hf, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [coeff_interval r hn hi, sub_mul, one_mul]
    split <;> simp_all
  rw [hs, shifted_mellin, shifted_mellin]
  have hc : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [hc]
  have hl := (mem_Icc.mp hk).1
  have hu := (mem_Icc.mp hk).2
  have hr :
      primitive r (k + n) - r * primitive r (k + ((n : ℤ) - 1)) =
        if k = -(n : ℤ) then (1 + r) / 2 else 0 := by
    split
    · rename_i he
      rw [show k + (n : ℤ) = 0 by omega, show k + ((n : ℤ) - 1) = -1 by omega]
      norm_num [primitive]
      ring
    · have h := primitive_forward r (k + ((n : ℤ) - 1)) (by omega)
      rw [show k + ((n : ℤ) - 1) + 1 = k + n by omega] at h
      rw [h, sub_self]
  have hs' :
      r * primitive r (k - ((n : ℤ) - 1) - 1) - primitive r (k - n - 1) =
        if k = (n : ℤ) then (1 + r) / 2 else 0 := by
    split
    · rename_i he
      rw [show k - ((n : ℤ) - 1) - 1 = 0 by omega, show k - (n : ℤ) - 1 = -1 by omega]
      norm_num [primitive]
      ring
    · rw [show k - ((n : ℤ) - 1) - 1 = k - n by omega,
        primitive_backward r (k - n) (by omega), sub_self]
  rw [show primitive r (k + n) - primitive r (k - n - 1) -
      r * (primitive r (k + ((n : ℤ) - 1)) - primitive r (k - ((n : ℤ) - 1) - 1)) =
      (primitive r (k + n) - r * primitive r (k + ((n : ℤ) - 1))) +
      (r * primitive r (k - ((n : ℤ) - 1) - 1) - primitive r (k - n - 1)) by ring,
    hr, hs']
  by_cases h₁ : k = -(n : ℤ)
  · have h₂ : k ≠ (n : ℤ) := by omega
    simp [natAbs_eq_endpoints, h₁, hn.ne']
  · by_cases h₂ : k = (n : ℤ) <;> simp [natAbs_eq_endpoints, h₁, h₂, hn.ne']

private theorem centered_mellin_sum (r : K) (n : ℕ) :
    (∑ k ∈ Icc (-(n : ℤ)) (n : ℤ), plancherelMellin r k) = r ^ n := by
  rw [sum_mellin _ _ _ (by omega)]
  have h : -(n : ℤ) - 1 < 0 := by omega
  have he : (-(-(n : ℤ) - 1) - 1).toNat = n := by omega
  rw [primitive, if_pos (by omega), primitive, if_neg (not_le.mpr h), he]
  simp
  ring

private theorem window_zero : window 0 = {0} := by simp [window]

private theorem first_pair (r : K) (m : ℕ) :
    plancherelPair r m (macdonaldCoeff r m) = if m = 0 then 1 + r else 0 := by
  by_cases hm : m = 0
  · subst m
    change (∑ k ∈ window 0, macdonaldCoeff r 0 k * plancherelMellin r k) = _
    simp [window_zero, macdonaldCoeff, plancherelMellin]
  · simpa [plancherelPair, window, hm, Ne.symm hm] using
      (inner_convolution r m (Nat.pos_of_ne_zero hm) 0 (mem_window.mpr (by simp)))

private noncomputable def productMoment (r : K) (m n : ℕ) : K :=
  ∑ j ∈ window m, ∑ i ∈ window n,
    macdonaldCoeff r m j * macdonaldCoeff r n i * plancherelMellin r (j + i)

private theorem pair_as_productMoment (r : K) (m n : ℕ) :
    plancherelPair r (m + n) (laurentMul (macdonaldCoeff r m) (macdonaldCoeff r n) m) =
      productMoment r m n := by
  change (∑ k ∈ window (m + n), (∑ j ∈ window m,
    macdonaldCoeff r m j * macdonaldCoeff r n (k - j)) * plancherelMellin r k) = _
  simp only [sum_mul, productMoment]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_Icc.mp hj
  have hs : Icc (j + -(n : ℤ)) (j + (n : ℤ)) ⊆ window (m + n) := by
    unfold window
    apply Icc_subset_Icc <;> omega
  let f (k : ℤ) :=
    macdonaldCoeff r m j * macdonaldCoeff r n (k - j) * plancherelMellin r k
  calc
    (∑ k ∈ window (m + n), f k) = ∑ k ∈ Icc (j + -(n : ℤ)) (j + (n : ℤ)), f k := by
      symm
      apply sum_subset hs
      intro k _ hk
      have hz : k - j ∉ window n := by
        intro h
        have h' := mem_Icc.mp h
        exact hk (mem_Icc.mpr (by omega))
      simp [f, coeff_outside r hz]
    _ = ∑ i ∈ window n,
        macdonaldCoeff r m j * macdonaldCoeff r n i * plancherelMellin r (j + i) := by
      rw [← sum_translate f _ _ j]
      apply sum_congr rfl
      intro i _
      simp [f]

private theorem productMoment_comm (r : K) (m n : ℕ) :
    productMoment r m n = productMoment r n m := by
  unfold productMoment
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm (macdonaldCoeff r m j), add_comm j i]

private theorem productMoment_of_le (r : K) {m n : ℕ} (hmn : m ≤ n) :
    productMoment r m n =
      if m = n then (if m = 0 then (1 + r) ^ 2 else 1 + r) else 0 := by
  by_cases hn : n = 0
  · obtain rfl : m = 0 := by omega
    subst n
    simp [productMoment, window_zero, macdonaldCoeff, plancherelMellin, pow_two]
  have hn' := Nat.pos_of_ne_zero hn
  have he : productMoment r m n = ∑ j ∈ window m,
      macdonaldCoeff r m j * (if j.natAbs = n then (1 + r) / 2 else 0) := by
    unfold productMoment
    apply sum_congr rfl
    intro j hj
    have h : j ∈ window n := mem_window.mpr ((mem_window.mp hj).trans hmn)
    simp only [mul_assoc, ← mul_sum, inner_convolution r n hn' j h]
  rw [he]
  by_cases h : m = n
  · subst m
    simp only [if_pos rfl, if_neg hn]
    have hf : (window n).filter (fun j => j.natAbs = n) = {-(n : ℤ), (n : ℤ)} := by
      ext j
      simp only [mem_filter, mem_window, mem_insert, mem_singleton]
      rw [and_iff_right_of_imp (fun heq => heq.le), natAbs_eq_endpoints]
    calc
      (∑ j ∈ window n, macdonaldCoeff r n j * (if j.natAbs = n then (1 + r) / 2 else 0)) =
          ∑ _j ∈ (window n).filter (fun j => j.natAbs = n), (1 + r) / 2 := by
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        by_cases hj : j.natAbs = n <;> simp [hj, macdonaldCoeff, hn]
      _ = 1 + r := by
        rw [hf, sum_insert (by rw [mem_singleton]; omega), sum_singleton]
        ring
  · rw [if_neg h]
    apply sum_eq_zero
    intro j hj
    have h' := mem_window.mp hj
    simp [show j.natAbs ≠ n by omega]

private theorem second_pair (r : K) (m n : ℕ) :
    plancherelPair r (m + n) (laurentMul (macdonaldCoeff r m) (macdonaldCoeff r n) m) =
      if m = n then (if m = 0 then (1 + r) ^ 2 else 1 + r) else 0 := by
  rw [pair_as_productMoment]
  rcases le_total m n with h | h
  · exact productMoment_of_le r h
  · rw [productMoment_comm, productMoment_of_le r h]
    by_cases he : m = n <;> simp [he, eq_comm]

private theorem mellin_neg (r : K) (k : ℤ) :
    plancherelMellin r (-k) = plancherelMellin r k := by
  simp [plancherelMellin]

private theorem mellin_nat_succ (r : K) (n : ℕ) :
    plancherelMellin r (n.succ : ℤ) = -(1 - r) / 2 * r ^ n := by
  have hn : (n.succ : ℤ) ≠ 0 := by omega
  rw [plancherelMellin, if_neg hn, Int.natAbs_natCast, Nat.succ_sub_one]

private theorem recurrence_nat (r : K) (n : ℕ) :
    (1 + r ^ 2) * plancherelMellin r (n : ℤ) -
      r * (plancherelMellin r ((n : ℤ) - 1) + plancherelMellin r ((n : ℤ) + 1)) =
        if (n : ℤ) = 0 then 1 + r else if (n : ℤ).natAbs = 1 then -(1 + r) / 2 else 0 := by
  cases n with
  | zero =>
    norm_num [plancherelMellin]
    ring
  | succ n =>
    cases n with
    | zero =>
      norm_num [plancherelMellin]
      ring
    | succ n =>
      have h₁ : (n.succ.succ : ℤ) - 1 = (n.succ : ℤ) := by omega
      have h₂ : (n.succ.succ : ℤ) + 1 = (n.succ.succ.succ : ℤ) := by omega
      have h₀ : (n.succ.succ : ℤ) ≠ 0 := by omega
      rw [h₁, h₂]
      simp only [mellin_nat_succ, if_neg h₀, Nat.succ_ne_zero, Int.natAbs_natCast,
        Nat.succ.injEq, if_false]
      rw [pow_succ r n.succ, pow_succ r n]
      ring

private theorem mellin_recurrence (r : K) (k : ℤ) :
    (1 + r ^ 2) * plancherelMellin r k -
      r * (plancherelMellin r (k - 1) + plancherelMellin r (k + 1)) =
        if k = 0 then 1 + r else if k.natAbs = 1 then -(1 + r) / 2 else 0 := by
  rcases Int.natAbs_eq k with hk | hk
  · rw [hk]
    exact recurrence_nat r _
  · rw [hk]
    let n : ℤ := k.natAbs
    change (1 + r ^ 2) * plancherelMellin r (-n) -
      r * (plancherelMellin r (-n - 1) + plancherelMellin r (-n + 1)) = _
    rw [show -n - 1 = -(n + 1) by omega, show -n + 1 = -(n - 1) by omega]
    simp only [mellin_neg, neg_eq_zero, Int.natAbs_neg]
    rw [add_comm (plancherelMellin r (n + 1))]
    exact recurrence_nat r _

private theorem mellin_decay [Archimedean K] (r : K) (hr : |r| < 1) (ε : K)
    (hε : 0 < ε) : ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → |plancherelMellin r k| < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hr
  refine ⟨N + 1, fun k hk => ?_⟩
  have hne : k ≠ 0 := by
    rintro rfl
    simp at hk
  have hc : |-(1 - r) / 2| ≤ 1 := by
    obtain ⟨hl, hu⟩ := abs_lt.mp hr
    rw [abs_le]
    constructor <;> linarith
  rw [plancherelMellin, if_neg hne, abs_mul, abs_pow]
  calc
    |-(1 - r) / 2| * |r| ^ (k.natAbs - 1) ≤ |r| ^ (k.natAbs - 1) :=
      mul_le_of_le_one_left (pow_nonneg (abs_nonneg r) _) hc
    _ ≤ |r| ^ N := pow_le_pow_of_le_one (abs_nonneg r) hr.le (by omega)
    _ < ε := hN

private theorem homogeneous_zero (r : K) (hr : |r| < 1) (D : ℤ → K)
    (hrec : ∀ k : ℤ, (1 + r ^ 2) * D k - r * (D (k - 1) + D (k + 1)) = 0)
    (hdecay : ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → |D k| < ε)
    (n : ℤ) : D n = 0 := by
  by_contra hne
  have hpos : 0 < |D n| := abs_pos.mpr hne
  obtain ⟨N, hN⟩ := hdecay _ hpos
  have hn : n ∈ window N := by
    apply mem_window.mpr
    by_contra! h
    exact (lt_irrefl _) (hN n h.le)
  obtain ⟨k, _, hm⟩ := exists_max_image (window N) (fun j => |D j|) ⟨n, hn⟩
  have hmax (j : ℤ) : |D j| ≤ |D k| := by
    by_cases hj : j ∈ window N
    · exact hm j hj
    · have h : N ≤ j.natAbs := le_of_lt (not_le.mp (fun hj' => hj (mem_window.mpr hj')))
      exact (hN j h).le.trans (hm n hn)
  have habs : (1 + r ^ 2) * |D k| = |r| * |D (k - 1) + D (k + 1)| := by
    have h := congrArg abs (sub_eq_zero.mp (hrec k))
    simpa only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + r ^ 2)] using h
  have hbound : (1 + r ^ 2) * |D k| ≤ (2 * |r|) * |D k| := calc
    _ = |r| * |D (k - 1) + D (k + 1)| := habs
    _ ≤ |r| * (|D (k - 1)| + |D (k + 1)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg r)
    _ ≤ |r| * (|D k| + |D k|) :=
      mul_le_mul_of_nonneg_left (add_le_add (hmax _) (hmax _)) (abs_nonneg r)
    _ = _ := by ring
  have hcoef : 2 * |r| < 1 + r ^ 2 := by
    have hsq : |r| ^ 2 = r ^ 2 := by
      rw [← abs_pow, abs_of_nonneg (sq_nonneg r)]
    have hgap : 0 < (1 - |r|) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hr))
    nlinarith only [hgap, hsq]
  exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_right hcoef (hpos.trans_le (hmax n)))

private theorem mellin_unique [Archimedean K] (r : K) (hr : |r| < 1) (M : ℤ → K)
    (hrec : ∀ k : ℤ, (1 + r ^ 2) * M k - r * (M (k - 1) + M (k + 1)) =
      if k = 0 then 1 + r else if k.natAbs = 1 then -(1 + r) / 2 else 0)
    (hdecay : ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → |M k| < ε)
    (n : ℤ) : M n = plancherelMellin r n := by
  let D (k : ℤ) := M k - plancherelMellin r k
  have hDrec (k : ℤ) : (1 + r ^ 2) * D k - r * (D (k - 1) + D (k + 1)) = 0 := by
    dsimp [D]
    linear_combination hrec k - mellin_recurrence r k
  have hDdecay (ε : K) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → |D k| < ε := by
    have hhalf : 0 < ε / 2 := by positivity
    obtain ⟨N, hN⟩ := hdecay (ε / 2) hhalf
    obtain ⟨N', hN'⟩ := mellin_decay r hr (ε / 2) hhalf
    refine ⟨max N N', fun k hk => ?_⟩
    have h₁ := hN k ((Nat.le_max_left N N').trans hk)
    have h₂ := hN' k ((Nat.le_max_right N N').trans hk)
    have h₃ := abs_sub (M k) (plancherelMellin r k)
    dsimp [D]
    linarith only [h₁, h₂, h₃]
  exact sub_eq_zero.mp (homogeneous_zero r hr D hDrec hDdecay n)

end OMA.S_mo_194480

open OMA.S_mo_194480 in
theorem OMA.solution : type_of% @OMA.S_mo_194480.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ _ r n
    exact mellin_recurrence r n
  · intro K _ _ _ _ r hr M hrec hdecay n
    exact mellin_unique r hr M hrec hdecay n
  · intro K _ _ _ r N
    exact centered_mellin_sum r N
  · intro K _ _ _ r m n
    exact ⟨first_pair r m, second_pair r m n⟩
