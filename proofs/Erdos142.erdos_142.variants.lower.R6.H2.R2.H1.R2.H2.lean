import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H1_R2
import Mathlib

/-!
# A logarithmic translate cover selected by a colouring

Step H2 of reduction R6.H2.R2.H1.R2 of Erdős 142 (reduction by @bennybuoy): for N ≥ 2 and
nonempty S ⊆ [1, N] there are r ≤ (2N/|S|) · 2 (1 + log N) integer shifts t and a colouring f
such that x + t (f x) lies in S for every x in [1, N]. A greedy covering argument.

Proof. For N = 2 the shifts -1, 0, 1 suffice. For N ≥ 3: for any U ⊆ [1, N], averaging over
the 2N shifts gives one that moves at least |U| |S| / (2N) points of U into S + N (`avg`).
Choosing shifts greedily, after n of them at most N (1 - |S|/(2N))^n ≤ N exp(-n |S| / (2N))
points of [1, N] are uncovered (`greedy`); with n = ⌈2 N log N / |S|⌉ + 1 this is below 1, and
n |S| ≤ 4 N log N (`cover5`), which gives the stated bound (`cover12`).
-/


namespace OMACoverN

open Finset

/-- Some shift t < 2N moves at least |U| |A| / (2N) points of U into A + N. -/
theorem avg (N : ℕ) (A U : Finset ℕ) (hU : U ⊆ Finset.Icc 1 N) (hA : A ⊆ Finset.Icc 1 N) :
    ∃ t : ℕ, U.card * A.card ≤ (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card * (2 * N) := by
  by_contra h
  push Not at h
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hU0 : U.card = 0 := by
      rw [Finset.card_eq_zero]
      apply Finset.subset_empty.mp
      rw [hN] at hU
      simpa using hU
    have h0 := h 0
    rw [hU0] at h0
    simp at h0
  · have hsum : ∑ t ∈ Finset.range (2 * N),
        (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card = U.card * A.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hx : ∀ x ∈ U, ∑ t ∈ Finset.range (2 * N),
          (if ∃ a ∈ A, x + t = a + N then 1 else 0) = A.card := by
        intro x hxU
        have hxb := Finset.mem_Icc.mp (hU hxU)
        rw [← Finset.card_filter]
        apply Finset.card_bij (fun t _ => x + t - N)
        · intro t ht
          obtain ⟨a, ha, e⟩ := (Finset.mem_filter.mp ht).2
          rw [show x + t - N = a by omega]
          exact ha
        · intro t ht t' ht' hab
          obtain ⟨a, ha, e⟩ := (Finset.mem_filter.mp ht).2
          obtain ⟨a', ha', e'⟩ := (Finset.mem_filter.mp ht').2
          have hab' : x + t - N = x + t' - N := hab
          omega
        · intro a ha
          have hab := Finset.mem_Icc.mp (hA ha)
          refine ⟨a + N - x, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, a, ha, by omega⟩
          · show x + (a + N - x) - N = a
            omega
      rw [Finset.sum_congr rfl hx]
      simp
    have hlt : ∑ t ∈ Finset.range (2 * N),
        (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card * (2 * N)
        < ∑ _t ∈ Finset.range (2 * N), U.card * A.card :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) (fun t _ => h t)
    rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      at hlt
    exact lt_irrefl _ hlt

/-- Greedy choice of n shifts leaves at most N (1 - |A|/(2N))^n points of [1, N] outside the
union of the shifted copies of A. -/
theorem greedy (N : ℕ) (hN : 0 < N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    ∀ n : ℕ, ∃ t : Fin n → ℕ,
      (((Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card : ℝ)
        ≤ N * (1 - (A.card : ℝ) / (2 * N)) ^ n := by
  intro n
  induction n with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨U, hU⟩ : ∃ U : Finset ℕ,
        U = (Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N) := ⟨_, rfl⟩
    rw [← hU] at ht
    have hUsub : U ⊆ Finset.Icc 1 N := by
      rw [hU]
      exact Finset.filter_subset _ _
    obtain ⟨t0, ht0⟩ := avg N A U hUsub hA
    refine ⟨Fin.cons t0 t, ?_⟩
    have hset : (Finset.Icc 1 N).filter
        (fun x => ∀ i : Fin (n + 1), ¬ ∃ a ∈ A, x + (Fin.cons t0 t : Fin (n + 1) → ℕ) i = a + N)
        = U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N) := by
      ext x
      simp only [Finset.mem_filter, hU, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      tauto
    rw [hset]
    have hsplit := Finset.card_filter_add_card_filter_not (s := U)
      (fun x => ∃ a ∈ A, x + t0 = a + N)
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hpR : (0 : ℝ) < 2 * (N : ℝ) := by linarith
    have h1 : (U.card : ℝ) * A.card
        ≤ ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ) * (2 * (N : ℝ)) := by
      exact_mod_cast ht0
    have h2 : ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        + ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ) = U.card := by
      exact_mod_cast hsplit
    have hle : (A.card : ℝ) ≤ 2 * (N : ℝ) := by
      have h := Finset.card_le_card hA
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h
      have h' : (A.card : ℝ) ≤ N := by exact_mod_cast h
      linarith
    have hr0 : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
      rw [sub_nonneg, div_le_one hpR]
      exact hle
    have h3 : ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        ≤ U.card * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := by
      have h4 : (U.card : ℝ) * A.card / (2 * (N : ℝ))
          ≤ ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ) := by
        rw [div_le_iff₀ hpR]
        exact h1
      have h5 : (U.card : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ)))
          = U.card - U.card * A.card / (2 * (N : ℝ)) := by ring
      linarith
    calc ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        ≤ U.card * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := h3
      _ ≤ ((N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ n)
            * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_right ht hr0
      _ = (N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ (n + 1) := by ring

/-- q shifts with q |A| ≤ 4 N log N move every point of [1, N] into A + N, with the shift
chosen by a colouring. -/
theorem cover5 (N : ℕ) (hN3 : 3 ≤ N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hne : A.Nonempty) :
    ∃ (q : ℕ) (c : ℕ → Fin q) (s : Fin q → ℕ),
      (q : ℝ) * A.card ≤ 4 * N * Real.log (N : ℝ) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ y ∈ A, x + s (c x) = y + N := by
  classical
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hcpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hne.card_pos
  have hcle : (A.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_card hA
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNR]
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hX0 : 0 ≤ 2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hcpos.le
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ)⌋₊ + 1 :=
    ⟨_, rfl⟩
  have hnpos : 0 < n := by
    rw [hn]
    exact Nat.succ_pos _
  have hn_gt : 2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ) < (n : ℝ) := by
    rw [hn]
    push_cast
    exact Nat.lt_floor_add_one _
  have hn_le : (n : ℝ) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ) + 1 := by
    rw [hn]
    push_cast
    linarith [Nat.floor_le hX0]
  obtain ⟨t, ht⟩ := greedy N hNpos A hA n
  have hsize : (n : ℝ) * (A.card : ℝ) ≤ 4 * (N : ℝ) * Real.log (N : ℝ) := by
    have h2 : (n : ℝ) * (A.card : ℝ) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) + (A.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hn_le hcpos.le
      rw [add_mul, div_mul_cancel₀ _ hcpos.ne', one_mul] at h
      exact h
    have h3 : (N : ℝ) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hlog1 hNR.le]
    linarith
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hρ : Real.log (N : ℝ) < (n : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))) := by
    have h := (div_lt_iff₀ hcpos).mp hn_gt
    rw [← mul_div_assoc, lt_div_iff₀ h2N]
    linarith
  have hr0 : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
    rw [sub_nonneg, div_le_one h2N]
    linarith
  have hpow : (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ n < Real.exp (-Real.log (N : ℝ)) := by
    calc (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ n
        ≤ Real.exp (-((A.card : ℝ) / (2 * (N : ℝ)))) ^ n :=
          pow_le_pow_left₀ hr0
            (by linarith [Real.add_one_le_exp (-((A.card : ℝ) / (2 * (N : ℝ))))]) _
      _ = Real.exp ((n : ℝ) * -((A.card : ℝ) / (2 * (N : ℝ)))) :=
          (Real.exp_nat_mul _ _).symm
      _ < Real.exp (-Real.log (N : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
  have hsmall : (((Finset.Icc 1 N).filter
      (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card : ℝ) < 1 := by
    calc (((Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card : ℝ)
        ≤ (N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ n := ht
      _ < (N : ℝ) * Real.exp (-Real.log (N : ℝ)) := mul_lt_mul_of_pos_left hpow hNR
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hNR, mul_inv_cancel₀ hNR.ne']
  have hzero : ((Finset.Icc 1 N).filter
      (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card = 0 := by
    have h : ((Finset.Icc 1 N).filter
        (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card < 1 := by
      exact_mod_cast hsmall
    omega
  have hall : ∀ x : ℕ, ∃ i : Fin n, x ∈ Finset.Icc 1 N → ∃ y ∈ A, x + t i = y + N := by
    intro x
    by_cases hx : x ∈ Finset.Icc 1 N
    · by_contra hno
      have hmem : x ∈ (Finset.Icc 1 N).filter
          (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N) := by
        rw [Finset.mem_filter]
        exact ⟨hx, fun i hi => hno ⟨i, fun _ => hi⟩⟩
      rw [Finset.card_eq_zero] at hzero
      rw [hzero] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    · exact ⟨⟨0, hnpos⟩, fun h => absurd h hx⟩
  choose c hc using hall
  exact ⟨n, c, t, hsize, fun x hx => hc x hx⟩

/-- r integer shifts with r ≤ (2N/|S|) · 2 (1 + log N), chosen by a colouring f, move every
point of [1, N] into S. -/
theorem cover12 (N : ℕ) (S : Finset ℕ) (hN : 2 ≤ N) (hS : S ⊆ Finset.Icc 1 N)
    (hc : 0 < S.card) :
    ∃ (r : ℕ) (f : ℕ → Fin r) (t : Fin r → ℤ),
      (r : ℝ) ≤ (2 * N / (S.card : ℝ)) * (2 * (1 + Real.log N)) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ s ∈ S, (s : ℤ) = (x : ℤ) + t (f x) := by
  have hne : S.Nonempty := Finset.card_pos.mp hc
  have hcR : (0 : ℝ) < S.card := by exact_mod_cast hc
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  rcases Nat.lt_or_ge N 3 with h3 | h3
  · have hN2 : N = 2 := by omega
    have hNR2 : (N : ℝ) = 2 := by exact_mod_cast hN2
    obtain ⟨s0, hs0⟩ := hne
    have hs0' := Finset.mem_Icc.mp (hS hs0)
    refine ⟨3, fun x => if h : s0 + 1 - x < 3 then ⟨s0 + 1 - x, h⟩ else 0,
      fun i => (i.val : ℤ) - 1, ?_, ?_⟩
    · have hcard : S.card ≤ N := by
        have h1 := Finset.card_le_card hS
        rw [Nat.card_Icc] at h1
        omega
      have hcR2 : (S.card : ℝ) ≤ N := by exact_mod_cast hcard
      have h1 : (2 : ℝ) ≤ 2 * (N : ℝ) / (S.card : ℝ) := by
        rw [le_div_iff₀ hcR]
        linarith
      have h2 : (2 : ℝ) ≤ 2 * (1 + Real.log (N : ℝ)) := by linarith
      have h4 : (2 : ℝ) * 2 ≤ (2 * (N : ℝ) / (S.card : ℝ)) * (2 * (1 + Real.log (N : ℝ))) :=
        mul_le_mul h1 h2 (by norm_num) (le_trans (by norm_num) h1)
      have h5 : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [h5]
      linarith
    · intro x hx
      have hx' := Finset.mem_Icc.mp hx
      refine ⟨s0, hs0, ?_⟩
      have hlt : s0 + 1 - x < 3 := by omega
      simp only [dif_pos hlt]
      show (s0 : ℤ) = (x : ℤ) + (((s0 + 1 - x : ℕ) : ℤ) - 1)
      omega
  · obtain ⟨q, c, s, hsize, hcov⟩ := cover5 N h3 S hS hne
    refine ⟨q, c, fun i => (s i : ℤ) - N, ?_, ?_⟩
    · have h1 : (q : ℝ) ≤ 4 * N * Real.log N / S.card := by
        rw [le_div_iff₀ hcR]
        exact hsize
      have h2 : 4 * (N : ℝ) * Real.log N / S.card
          ≤ (2 * N / (S.card : ℝ)) * (2 * (1 + Real.log N)) := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hcR.le
        nlinarith
      exact h1.trans h2
    · intro x hx
      obtain ⟨y, hy, e⟩ := hcov x hx
      refine ⟨y, hy, ?_⟩
      show (y : ℤ) = (x : ℤ) + ((s (c x) : ℤ) - N)
      omega

end OMACoverN

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H1_R2.H2 :=
  fun N S hN hS hc => OMACoverN.cover12 N S hN hS hc
