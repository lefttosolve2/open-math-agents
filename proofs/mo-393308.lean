import OMAStatements.S_mo_393308
import Mathlib

namespace OMA.P_mo_393308

open Finset PowerSeries OMA.S_mo_393308

private lemma factor_pos {r : ℕ} (hr : 1 ≤ r) (a : ℕ) : 0 < factor r a := by
  unfold factor
  have hr' : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  have hf : (0 : ℚ) < (a.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos a
  exact mul_pos (pow_pos hr' a) hf

private lemma z_pos (N : ℕ) (s : Multiset ℕ) : 0 < z N s := by
  unfold z
  apply Finset.prod_pos
  intro r hr
  exact factor_pos (Finset.mem_Icc.mp hr).1 _

private lemma density_pos {n : ℕ} (p : Nat.Partition n) : 0 < density p := by
  unfold density
  exact mul_pos (by positivity) (z_pos n p.parts)

private lemma z_eq_of_le {M N : ℕ} (hMN : M ≤ N) {s : Multiset ℕ} (hs : ∀ x ∈ s, x ≤ M) :
    z N s = z M s := by
  unfold z
  symm
  apply Finset.prod_subset (Finset.Icc_subset_Icc_right hMN)
  intro r hr hrM
  have hlt : M < r := by
    simp only [Finset.mem_Icc] at hr hrM
    omega
  have hnot : r ∉ s := fun h => absurd (hs r h) (not_le.mpr hlt)
  rw [Multiset.count_eq_zero.mpr hnot]
  simp [factor]

private lemma z_cons {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) (s : Multiset ℕ) :
    z N (r ::ₘ s) = (r : ℚ) * ((r ::ₘ s).count r : ℚ) * z N s := by
  unfold z
  have hmem : r ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hr1, hrN⟩
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
  have hrest :
      ∏ x ∈ (Finset.Icc 1 N).erase r, factor x ((r ::ₘ s).count x) =
      ∏ x ∈ (Finset.Icc 1 N).erase r, factor x (s.count x) := by
    apply Finset.prod_congr rfl
    intro x hx
    have hne : x ≠ r := (Finset.mem_erase.mp hx).1
    rw [Multiset.count_cons_of_ne hne]
  rw [hrest, Multiset.count_cons_self]
  simp only [factor, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private lemma multiset_sum_eq_sum_count {n : ℕ} (s : Multiset ℕ)
    (hs : ∀ x ∈ s, x ∈ Finset.Icc 1 n) :
    s.sum = ∑ r ∈ Finset.Icc 1 n, r * s.count r := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ∈ Finset.Icc 1 n := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, x ∈ Finset.Icc 1 n := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons, ih hs']
    have hstep :
        ∑ r ∈ Finset.Icc 1 n, r * (a ::ₘ s).count r =
        ∑ r ∈ Finset.Icc 1 n, (r * s.count r + if r = a then a else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hra : r = a
      · subst hra
        rw [Multiset.count_cons_self, if_pos rfl]
        ring
      · rw [Multiset.count_cons_of_ne hra, if_neg hra, add_zero]
    rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq' _ a, if_pos ha, add_comm]

private lemma partition_sum_count {n : ℕ} (p : Nat.Partition n) :
    (n : ℚ) = ∑ r ∈ Finset.Icc 1 n, (r : ℚ) * (p.parts.count r : ℚ) := by
  have hs : ∀ x ∈ p.parts, x ∈ Finset.Icc 1 n := by
    intro x hx
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact p.parts_pos hx
    · have := Multiset.le_sum_of_mem hx
      rw [p.parts_sum] at this
      exact this
  have hnat : n = ∑ r ∈ Finset.Icc 1 n, r * p.parts.count r := by
    have h := multiset_sum_eq_sum_count p.parts hs
    rwa [p.parts_sum] at h
  exact_mod_cast hnat

private def S (t : ℚ) (n : ℕ) : ℚ :=
  ∑ p : Nat.Partition n, t ^ p.parts.card / z n p.parts

private lemma S_zero (t : ℚ) : S t 0 = 1 := by
  unfold S
  have huniv : (Finset.univ : Finset (Nat.Partition 0)) = {Nat.Partition.indiscrete 0} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext x
    have h0 : p.parts = 0 := by
      by_contra hne
      obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
      have hpos := p.parts_pos hy
      have hle := Multiset.le_sum_of_mem hy
      rw [p.parts_sum] at hle
      omega
    have h1 : (Nat.Partition.indiscrete 0).parts = 0 := by
      simp [Nat.Partition.indiscrete]
    rw [h0, h1]
  rw [huniv, Finset.sum_singleton]
  have h1 : (Nat.Partition.indiscrete 0).parts = 0 := by simp [Nat.Partition.indiscrete]
  rw [h1]
  simp [z]

private lemma S_recurrence (t : ℚ) (n : ℕ) :
    ((n + 1 : ℕ) : ℚ) * S t (n + 1) = t * ∑ k ∈ Finset.range (n + 1), S t k := by
  unfold S
  rw [Finset.mul_sum]
  have h1 :
      ∑ p : Nat.Partition (n + 1), ((n + 1 : ℕ) : ℚ) * (t ^ p.parts.card / z (n + 1) p.parts) =
      ∑ p : Nat.Partition (n + 1), ∑ r ∈ Finset.Icc 1 (n + 1),
        (r : ℚ) * (p.parts.count r : ℚ) * (t ^ p.parts.card / z (n + 1) p.parts) := by
    apply Finset.sum_congr rfl
    intro p _
    rw [partition_sum_count p, Finset.sum_mul]
  rw [h1, Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.Icc 1 (n + 1),
      ∑ p : Nat.Partition (n + 1),
        (r : ℚ) * (p.parts.count r : ℚ) * (t ^ p.parts.card / z (n + 1) p.parts) =
      t * S t (n + 1 - r) := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrN⟩
    have hfilt :
        ∑ p : Nat.Partition (n + 1),
          (r : ℚ) * (p.parts.count r : ℚ) * (t ^ p.parts.card / z (n + 1) p.parts) =
        ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition (n + 1) => r ∈ p.parts),
          (r : ℚ) * (p.parts.count r : ℚ) * (t ^ p.parts.card / z (n + 1) p.parts) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      rw [Multiset.count_eq_zero.mpr hnot]
      simp
    rw [hfilt]
    unfold S
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun p hp =>
      ({ parts := p.parts.erase r
         parts_pos := by
           intro x hx
           exact p.parts_pos (Multiset.mem_of_mem_erase hx)
         parts_sum := by
           have hmem : r ∈ p.parts := (Finset.mem_filter.mp hp).2
           have hadd := Multiset.sum_erase hmem
           have hle : r ≤ p.parts.sum := Multiset.le_sum_of_mem hmem
           rw [p.parts_sum] at hadd hle
           omega } : Nat.Partition (n + 1 - r))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have hm₁ : r ∈ p₁.parts := (Finset.mem_filter.mp hp₁).2
      have hm₂ : r ∈ p₂.parts := (Finset.mem_filter.mp hp₂).2
      have hparts : p₁.parts.erase r = p₂.parts.erase r := congrArg Nat.Partition.parts heq
      ext x
      have h1 := Multiset.cons_erase hm₁
      have h2 := Multiset.cons_erase hm₂
      rw [← h1, ← h2, hparts]
    · intro q _
      let p : Nat.Partition (n + 1) :=
        { parts := r ::ₘ q.parts
          parts_pos := by
            intro x hx
            rcases Multiset.mem_cons.mp hx with rfl | hx'
            · omega
            · exact q.parts_pos hx'
          parts_sum := by
            rw [Multiset.sum_cons, q.parts_sum]
            omega }
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Multiset.mem_cons_self r q.parts⟩, ?_⟩
      ext x
      simp [p]
    · intro p hp
      have hmem : r ∈ p.parts := (Finset.mem_filter.mp hp).2
      have hcons : r ::ₘ p.parts.erase r = p.parts := Multiset.cons_erase hmem
      have hcard : p.parts.card = (p.parts.erase r).card + 1 := by
        conv_lhs => rw [← hcons]
        rw [Multiset.card_cons]
      have hz1 : z (n + 1) p.parts =
          (r : ℚ) * (p.parts.count r : ℚ) * z (n + 1) (p.parts.erase r) := by
        conv_lhs => rw [← hcons]
        rw [z_cons hr1 hrN, hcons]
      have hz2 : z (n + 1) (p.parts.erase r) = z (n + 1 - r) (p.parts.erase r) := by
        apply z_eq_of_le (by omega)
        intro x hx
        have hle := Multiset.le_sum_of_mem hx
        have hsum : (p.parts.erase r).sum = n + 1 - r := by
          have := Multiset.sum_erase hmem
          rw [p.parts_sum] at this
          omega
        omega
      have hrpos : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      have hcpos : (p.parts.count r : ℚ) ≠ 0 := by
        exact_mod_cast (Multiset.count_pos.mpr hmem).ne'
      have hzpos : z (n + 1 - r) (p.parts.erase r) ≠ 0 := (z_pos _ _).ne'
      rw [hz1, hz2, hcard, pow_succ]
      field_simp [hrpos, hcpos, hzpos]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun r _ => n + 1 - r) ?_ ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
    exact Finset.mem_range.mpr (by omega)
  · intro r₁ hr₁ r₂ hr₂ heq
    rcases Finset.mem_Icc.mp hr₁ with ⟨_, h1⟩
    rcases Finset.mem_Icc.mp hr₂ with ⟨_, h2⟩
    omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    exact ⟨n + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

private lemma S_step (t : ℚ) (n : ℕ) :
    ((n + 2 : ℕ) : ℚ) * S t (n + 2) = ((n + 1 : ℕ) + t) * S t (n + 1) := by
  have h1 := S_recurrence t (n + 1)
  have h2 := S_recurrence t n
  rw [Finset.sum_range_succ, mul_add, ← h2] at h1
  linarith

private lemma S_one (t : ℚ) : S t 1 = t := by
  have h := S_recurrence t 0
  simp [S_zero] at h
  exact h

private lemma S_half (n : ℕ) :
    S (1 / 2) (n + 1) = (Nat.doubleFactorial (2 * n + 1) : ℚ) / rowScale (n + 1) := by
  induction n with
  | zero =>
    rw [S_one]
    simp [rowScale]
  | succ k ih =>
    have hstep := S_step (1 / 2) k
    have hne : ((k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hS : S (1 / 2) (k + 2) = (((k + 1 : ℕ) : ℚ) + 1 / 2) * S (1 / 2) (k + 1) / ((k + 2 : ℕ) : ℚ) := by
      field_simp [hne]
      linarith
    rw [hS, ih]
    have hdf : Nat.doubleFactorial (2 * (k + 1) + 1) = (2 * k + 3) * Nat.doubleFactorial (2 * k + 1) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, Nat.doubleFactorial_add_two]
    have hrs : rowScale (k + 2) = 2 * ((k + 2 : ℕ) : ℚ) * rowScale (k + 1) := by
      simp only [rowScale, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      ring
    have hrs0 : rowScale (k + 1) ≠ 0 := by
      unfold rowScale
      positivity
    rw [hdf, hrs]
    push_cast
    field_simp [hne, hrs0]
    ring

private lemma S_two (n : ℕ) : S 2 n = (n + 1 : ℚ) := by
  induction n with
  | zero => simp [S_zero]
  | succ k ih =>
    cases k with
    | zero =>
      rw [S_one]
      norm_num
    | succ m =>
      have hstep := S_step 2 m
      rw [ih] at hstep
      have hne : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have : ((m + 2 : ℕ) : ℚ) * S 2 (m + 2) = ((m + 2 : ℕ) : ℚ) * ((m + 2 : ℕ) + 1 : ℚ) := by
        push_cast at hstep ⊢
        linarith
      exact mul_left_cancel₀ hne this

private lemma invOneSubPow_pow_eq (r : ℕ) :
    (invOneSubPow ℚ 1) ^ r = invOneSubPow ℚ r := by
  induction r with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← PowerSeries.invOneSubPow_add]

private lemma invOneSubPow_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, (invOneSubPow ℚ (f i)).val = (invOneSubPow ℚ (∑ i ∈ s, f i)).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PowerSeries.invOneSubPow_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, PowerSeries.invOneSubPow_add, Units.val_mul]

private lemma sum_part_eq {n : ℕ} (p : Nat.Partition n) :
    ∑ i : Idx p, part p i = n := by
  rw [← List.sum_ofFn]
  change (List.ofFn p.parts.toList.get).sum = n
  rw [List.ofFn_get, ← Multiset.sum_coe, Multiset.coe_toList, p.parts_sum]

private lemma sum_weight_eq_choose {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) (d : ℕ) :
    ∑ a : Alloc p d, weight p a = ((n + d - 1).choose (n - 1) : ℚ) := by
  have hprod :
      ∏ i : Idx p, (invOneSubPow ℚ (part p i)).val = (invOneSubPow ℚ n).val := by
    rw [invOneSubPow_prod, sum_part_eq]
  have hcoeff := congrArg (PowerSeries.coeff d) hprod
  rw [PowerSeries.coeff_prod] at hcoeff
  rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ n hn, PowerSeries.coeff_mk] at hcoeff
  have hadd : n - 1 + d = n + d - 1 := by omega
  rw [hadd] at hcoeff
  rw [← hcoeff]
  unfold Alloc allocations
  rw [Finset.univ_eq_attach]
  rw [← Finset.sum_attach (s := (Finset.univ : Finset (Idx p)).finsuppAntidiag d)
    (f := fun l => ∏ i : Idx p, PowerSeries.coeff (l i) (invOneSubPow ℚ (part p i)).val)]
  apply Finset.sum_congr rfl
  intro a _
  unfold weight
  apply Finset.prod_congr rfl
  intro i _
  have hpos : 0 < part p i := p.parts_pos (Multiset.mem_toList.mp (List.get_mem ..))
  rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ (part p i) hpos, PowerSeries.coeff_mk]

private lemma shape_parts_card {n d : ℕ} (p : Nat.Partition n) (a : Alloc p d) :
    (shape p a).parts.card = p.parts.card := by
  change ((List.ofFn fun i => part p i + a.val i : List ℕ) : Multiset ℕ).card = p.parts.card
  rw [Multiset.coe_card, List.length_ofFn, Multiset.length_toList]

private lemma part1 : mobius * (1 - X) = X := by
  unfold mobius
  have hinv : (1 - X : PowerSeries ℚ) = (invOneSubPow ℚ 1).inv := by
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one]
  rw [mul_assoc, hinv, Units.val_inv, mul_one]

private lemma part2 (r j : ℕ) (hr : 0 < r) :
    coeff j (mobius ^ r) = if r ≤ j then ((j - 1).choose (r - 1) : ℚ) else 0 := by
  unfold mobius
  rw [mul_pow, ← Units.val_pow_eq_pow_val, invOneSubPow_pow_eq]
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ r hr, PowerSeries.coeff_mk]
    have hidx : r - 1 + (j - r) = j - 1 := by omega
    rw [hidx]
  · rfl

private lemma part3_aux {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {γ : α → Type*} [∀ p, Fintype (γ p)]
    (sh : ∀ p, γ p → β) (w : ∀ p, γ p → ℚ) (f : α → ℚ) (h : β → ℚ) :
    ∑ q : β, (∑ p : α, f p * ∑ a : γ p, if sh p a = q then w p a else 0) * h q =
      ∑ p : α, f p * ∑ a : γ p, w p a * h (sh p a) := by
  have h1 :
      ∑ q : β, (∑ p : α, f p * ∑ a : γ p, if sh p a = q then w p a else 0) * h q =
      ∑ q : β, ∑ p : α, f p * ∑ a : γ p, if sh p a = q then w p a * h q else 0 := by
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> ring
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (sh p a)]
  · rw [if_pos rfl]
  · intro q _ hne
    rw [if_neg (Ne.symm hne)]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma part3 (n d : ℕ) (f : Profile n) (g : Profile (n + d)) :
    projection (transform d f) g =
      (∑ p : Nat.Partition n, f p * ∑ a : Alloc p d,
        weight p a * g (shape p a) * density (shape p a)) / hall g g := by
  unfold projection
  congr 1
  have hmul : hall (transform d f) g =
      ∑ q : Nat.Partition (n + d), transform d f q * (g q * density q) := by
    unfold hall density
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hmul]
  unfold transform
  have hmain := part3_aux (sh := fun p a => shape p a) (w := fun p a => weight p a)
    f (fun q => g q * density q)
  rw [hmain]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  ring

private lemma part4 (n d : ℕ) (hn : 0 < n) :
    projection (transform d (row n)) (row (n + d)) =
      ((n + d - 1).choose (n - 1) : ℚ) * Nat.doubleFactorial (2 * n - 1) /
        Nat.doubleFactorial (2 * (n + d) - 1) := by
  rw [part3]
  have hrow_dens : ∀ m (q : Nat.Partition m), row m q * density q = rowScale m := by
    intro m q
    unfold row density
    have hz : z m q.parts ≠ 0 := (z_pos m q.parts).ne'
    have h2 : (2 : ℚ) ^ q.parts.card ≠ 0 := by positivity
    field_simp [hz, h2]
  have hnum :
      ∑ p : Nat.Partition n, row n p * ∑ a : Alloc p d,
        weight p a * row (n + d) (shape p a) * density (shape p a) =
      rowScale (n + d) * ((n + d - 1).choose (n - 1) : ℚ) * rowScale n * S (1 / 2) n := by
    have hinner : ∀ p : Nat.Partition n,
        ∑ a : Alloc p d, weight p a * row (n + d) (shape p a) * density (shape p a) =
        ((n + d - 1).choose (n - 1) : ℚ) * rowScale (n + d) := by
      intro p
      have : ∀ a : Alloc p d,
          weight p a * row (n + d) (shape p a) * density (shape p a) =
          weight p a * rowScale (n + d) := by
        intro a
        rw [mul_assoc, hrow_dens]
      simp_rw [this, ← Finset.sum_mul, sum_weight_eq_choose hn p d]
    simp_rw [hinner]
    rw [← Finset.sum_mul]
    have hsum_row : ∑ p : Nat.Partition n, row n p = rowScale n * S (1 / 2) n := by
      unfold row S
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      have hz : z n p.parts ≠ 0 := (z_pos n p.parts).ne'
      have h2 : (2 : ℚ) ^ p.parts.card ≠ 0 := by positivity
      rw [one_div, inv_pow]
      field_simp [hz, h2]
    rw [hsum_row]
    ring
  have hden : hall (row (n + d)) (row (n + d)) =
      rowScale (n + d) * rowScale (n + d) * S (1 / 2) (n + d) := by
    unfold hall S
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    unfold row
    have hz : z (n + d) q.parts ≠ 0 := (z_pos (n + d) q.parts).ne'
    have h2 : (2 : ℚ) ^ q.parts.card ≠ 0 := by positivity
    rw [one_div, inv_pow]
    field_simp [hz, h2]
  rw [hnum, hden]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 : S (1 / 2) (k + 1) = (Nat.doubleFactorial (2 * k + 1) : ℚ) / rowScale (k + 1) :=
    S_half k
  have h2 : S (1 / 2) (k + 1 + d) =
      (Nat.doubleFactorial (2 * (k + d) + 1) : ℚ) / rowScale (k + 1 + d) := by
    have heq : k + 1 + d = (k + d) + 1 := by omega
    rw [heq, S_half (k + d)]
  rw [h1, h2]
  have hrs1 : rowScale (k + 1) ≠ 0 := by unfold rowScale; positivity
  have hrs2 : rowScale (k + 1 + d) ≠ 0 := by unfold rowScale; positivity
  have hidx1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hidx2 : 2 * (k + 1 + d) - 1 = 2 * (k + d) + 1 := by omega
  rw [hidx1, hidx2]
  have hdf2 : (Nat.doubleFactorial (2 * (k + d) + 1) : ℚ) ≠ 0 := by
    have : 0 < Nat.doubleFactorial (2 * (k + d) + 1) := by
      clear * -
      induction (k + d) with
      | zero => decide
      | succ m ih =>
        have : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        rw [this, Nat.doubleFactorial_add_two]
        exact Nat.mul_pos (by omega) ih
    exact_mod_cast this.ne'
  field_simp [hrs1, hrs2, hdf2]

private lemma part5 (n d : ℕ) (hn : 0 < n) :
    projection (transform d (col n)) (col (n + d)) =
      (-1 : ℚ) ^ (n + (n + d)) * ((n + d - 1).choose (n - 1) : ℚ) * (n + 1).factorial /
        (n + d + 1).factorial := by
  rw [part3]
  have hcol_dens : ∀ p : Nat.Partition n, ∀ a : Alloc p d,
      col (n + d) (shape p a) * density (shape p a) =
      (-1 : ℚ) ^ (n + d + p.parts.card) * ((n + d).factorial : ℚ) * (2 : ℚ) ^ p.parts.card := by
    intro p a
    unfold col density
    have hz : z (n + d) (shape p a).parts ≠ 0 := (z_pos _ _).ne'
    rw [shape_parts_card p a]
    field_simp [hz]
  have hnum :
      ∑ p : Nat.Partition n, col n p * ∑ a : Alloc p d,
        weight p a * col (n + d) (shape p a) * density (shape p a) =
      (-1 : ℚ) ^ (n + (n + d)) * ((n + d - 1).choose (n - 1) : ℚ) *
        (n.factorial : ℚ) * ((n + d).factorial : ℚ) * S 2 n := by
    have hinner : ∀ p : Nat.Partition n,
        ∑ a : Alloc p d, weight p a * col (n + d) (shape p a) * density (shape p a) =
        ((n + d - 1).choose (n - 1) : ℚ) *
          ((-1 : ℚ) ^ (n + d + p.parts.card) * ((n + d).factorial : ℚ) * (2 : ℚ) ^ p.parts.card) := by
      intro p
      have : ∀ a : Alloc p d,
          weight p a * col (n + d) (shape p a) * density (shape p a) =
          weight p a * ((-1 : ℚ) ^ (n + d + p.parts.card) * ((n + d).factorial : ℚ) * (2 : ℚ) ^ p.parts.card) := by
        intro a
        rw [mul_assoc, hcol_dens p a]
      simp_rw [this, ← Finset.sum_mul, sum_weight_eq_choose hn p d]
    simp_rw [hinner]
    unfold col S
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    have hsign : (-1 : ℚ) ^ (n + p.parts.card) * (-1 : ℚ) ^ (n + d + p.parts.card) =
        (-1 : ℚ) ^ (n + (n + d)) := by
      rw [← pow_add]
      have hexp : n + p.parts.card + (n + d + p.parts.card) = (n + (n + d)) + 2 * p.parts.card := by
        omega
      rw [hexp, pow_add, pow_mul]
      norm_num
    have hz : z n p.parts ≠ 0 := (z_pos n p.parts).ne'
    field_simp [hz]
    linear_combination ((n + d - 1).choose (n - 1) : ℚ) * hsign
  have hden : hall (col (n + d)) (col (n + d)) =
      ((n + d).factorial : ℚ) * ((n + d).factorial : ℚ) * S 2 (n + d) := by
    unfold hall col S
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    have hz : z (n + d) q.parts ≠ 0 := (z_pos (n + d) q.parts).ne'
    have hsq : (-1 : ℚ) ^ (n + d + q.parts.card) * (-1 : ℚ) ^ (n + d + q.parts.card) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    field_simp [hz]
    rw [sq, hsq]
  rw [hnum, hden, S_two n, S_two (n + d)]
  have hf1 : ((n + 1).factorial : ℚ) = ((n + 1 : ℚ)) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf2 : ((n + d + 1).factorial : ℚ) = ((n + d + 1 : ℚ)) * ((n + d).factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  have hnd : ((n + d).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n + d)).ne'
  have hnd1 : ((n + d + 1 : ℚ)) ≠ 0 := by positivity
  rw [hf1, hf2]
  push_cast
  field_simp [hnd, hnd1]

end OMA.P_mo_393308

theorem OMA.solution : type_of% @OMA.S_mo_393308.main := by
  exact ⟨OMA.P_mo_393308.part1, OMA.P_mo_393308.part2, OMA.P_mo_393308.part3,
    OMA.P_mo_393308.part4, OMA.P_mo_393308.part5⟩
