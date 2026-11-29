import OMAStatements.S_oeis_a292306

-- Problem: A292306
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Proof (original): a partition of n into k distinct parts has k(k+1) <= 2n, and there are at
-- most 2^(n+1) such partitions, so log a(n) <= (n+1) log 2 + sqrt(2n) n log n; the partition
-- {1, ..., K-1, n - K(K-1)/2} with K = floor(sqrt(2n)) - 1 gives log a(n) >= (sqrt(2n) - 2) n log n.
-- Both bounds are (sqrt(2n) - 1/2) n log n (1 + O(1/sqrt n)), which is the target function.

open Finset

namespace OMA.A292306Proof
open OMA.S_oeis_a292306

lemma sum_ge (s : Finset ℕ) : (∀ x ∈ s, 0 < x) → s.card * (s.card + 1) ≤ 2 * ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    intro hpos
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [card_insert_of_notMem ha, sum_insert ha]
    have h1 := ih (fun x hx => hpos x (mem_insert_of_mem hx))
    have hsub : s ⊆ Ico 1 a := by
      intro x hx
      rw [mem_Ico]
      exact ⟨hpos x (mem_insert_of_mem hx), hlt x hx⟩
    have h2 := card_le_card hsub
    rw [Nat.card_Ico] at h2
    have ha0 : 0 < a := hpos a (mem_insert_self _ _)
    have h2' : s.card + 1 ≤ a := by omega
    nlinarith

lemma parts_bound {n : ℕ} (p : Nat.Partition n) (hp : p.parts.Nodup) :
    p.parts.card * (p.parts.card + 1) ≤ 2 * n := by
  have e : p.parts = p.parts.toFinset.val := by rw [Multiset.toFinset_val, hp.dedup]
  have h := sum_ge p.parts.toFinset (fun x hx => p.parts_pos (Multiset.mem_toFinset.mp hx))
  have hc : p.parts.toFinset.card = p.parts.card := by
    rw [Finset.card, ← e]
  have hs : ∑ x ∈ p.parts.toFinset, x = n := by
    rw [Finset.sum, ← e, Multiset.map_id']; exact p.parts_sum
  rw [hc, hs] at h
  exact h

lemma card_le (n : ℕ) :
    ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.Nodup)).card ≤ 2 ^ (n + 1) := by
  have := Finset.card_le_card_of_injOn (fun p : Nat.Partition n => p.parts.toFinset)
    (s := (Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.Nodup))
    (t := (range (n + 1)).powerset) (by
      intro p _
      simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
      intro x hx
      rw [Multiset.mem_toFinset] at hx
      rw [mem_range, Nat.lt_succ_iff]
      have := Multiset.le_sum_of_mem hx
      rw [p.parts_sum] at this
      exact this) (by
      intro p hp q hq hpq
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hp hq
      apply Nat.Partition.ext
      rw [← hp.dedup, ← hq.dedup, ← Multiset.toFinset_val, ← Multiset.toFinset_val]
      simp only at hpq
      rw [hpq])
  rw [card_powerset, card_range] at this
  exact this

lemma upper (n : ℕ) (hn : 1 ≤ n) : a n ≤ 2 ^ (n + 1) * (n ^ n) ^ Nat.sqrt (2 * n) := by
  unfold a
  calc _ ≤ ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.Nodup),
        (n ^ n) ^ Nat.sqrt (2 * n) := by
        apply sum_le_sum
        intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        apply Nat.pow_le_pow_right (by positivity)
        have := parts_bound p hp
        rw [Nat.le_sqrt]
        nlinarith
    _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le n)

lemma gauss (L : ℕ) : (∑ i ∈ range L, (i + 1)) * 2 = L * (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ, add_mul, ih]; ring

lemma lower (n : ℕ) (L : ℕ) (hK : (L + 1) * (L + 2) ≤ 2 * n) : (n ^ n) ^ (L + 1) ≤ a n := by
  classical
  set G := ∑ i ∈ range L, (i + 1) with hGdef
  have hG := gauss L
  rw [← hGdef] at hG
  have hGn : G + (L + 1) ≤ n := by nlinarith
  set r := n - G
  have hr : L + 1 ≤ r := by omega
  let P : Nat.Partition n :=
    { parts := (range L).val.map (· + 1) + {r}
      parts_pos := by
        intro i hi
        rw [Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at hi
        rcases hi with ⟨j, -, rfl⟩ | rfl
        · omega
        · omega
      parts_sum := by
        rw [Multiset.sum_add, Multiset.sum_singleton]
        have : ((range L).val.map (· + 1)).sum = G := by rw [hGdef, Finset.sum]
        rw [this]; omega }
  have hnd : P.parts.Nodup := by
    show ((range L).val.map (· + 1) + {r}).Nodup
    rw [Multiset.nodup_add]
    refine ⟨(Finset.nodup _).map (fun x y h => by simpa using h), Multiset.nodup_singleton r, ?_⟩
    rw [Multiset.disjoint_singleton]
    intro hm
    rw [Multiset.mem_map] at hm
    obtain ⟨j, hj, hjr⟩ := hm
    have : j < L := by simpa using hj
    omega
  have hcard : P.parts.card = L + 1 := by
    show ((range L).val.map (· + 1) + {r}).card = L + 1
    simp
  have := Finset.single_le_sum (f := fun p : Nat.Partition n => (n ^ n) ^ p.parts.card)
    (s := (Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.Nodup))
    (fun _ _ => Nat.zero_le _) (a := P) (by simp only [mem_filter, mem_univ, true_and]; exact hnd)
  simp only [hcard] at this
  exact this


open Filter Topology Real


lemma a_pos (n : ℕ) (hn : 2 ≤ n) : 0 < a n := by
  have := lower n 0 (by omega)
  have h1 : 0 < (n ^ n) ^ (0 + 1) := by positivity
  omega

lemma bounds (n : ℕ) (hn : 3 ≤ n) :
    (√(2 * n) - 2) * (n * Real.log n) ≤ Real.log (a n) ∧
    Real.log (a n) ≤ (√(2 * n) + 2) * (n * Real.log n) := by
  set s := Nat.sqrt (2 * n) with hs
  have hs1 : s ^ 2 ≤ 2 * n := Nat.sqrt_le' (2 * n)
  have hs2 : 2 * n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' (2 * n)
  have hs3 : 2 ≤ s := by
    by_contra h; push Not at h
    have : s + 1 ≤ 2 := by omega
    nlinarith
  have hsr1 : (s : ℝ) ≤ √(2 * n) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hs1
  have hsr2 : √(2 * n) < s + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact_mod_cast hs2
  have hapos := a_pos n (by omega)
  have hlogn : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (0 : ℝ) < n := by positivity
  constructor
  · have hl := lower n (s - 2) (by
      have e1 : s - 2 + 1 = s - 1 := by omega
      have e2 : s - 2 + 2 = s := by omega
      rw [e1, e2]
      calc (s - 1) * s ≤ s * s := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = s ^ 2 := by ring
        _ ≤ _ := hs1)
    have hlr : ((n : ℝ) ^ n) ^ (s - 2 + 1) ≤ (a n : ℝ) := by exact_mod_cast hl
    have := Real.log_le_log (by positivity) hlr
    rw [Real.log_pow, Real.log_pow] at this
    have e : ((s - 2 + 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [show s - 2 + 1 = s - 1 by omega, Nat.cast_sub (by omega)]; simp
    rw [e] at this
    have : (√(2 * n) - 2) * (n * Real.log n) ≤ ((s : ℝ) - 1) * (n * Real.log n) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · have hu := upper n (by omega)
    have hur : (a n : ℝ) ≤ 2 ^ (n + 1) * ((n : ℝ) ^ n) ^ s := by exact_mod_cast hu
    have := Real.log_le_log (by positivity) hur
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at this
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have h1 : ((n + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * (n * Real.log n) := by
      push_cast
      have h3 : ((n : ℝ) + 1) * Real.log 2 ≤ ((n : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left hl2.le (by positivity)
      have h4 : (2 : ℝ) * n ≤ 2 * (n * Real.log n) := by nlinarith
      have h5 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h2 : (s : ℝ) * (n * Real.log n) ≤ √(2 * n) * (n * Real.log n) :=
      mul_le_mul_of_nonneg_right hsr1 (by positivity)
    nlinarith


lemma v_eq (n : ℕ) (hn : 1 ≤ n) :
    (Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2) - (n : ℝ) / 2) * Real.log (n : ℝ) =
      (√(2 * n) - 1 / 2) * (n * Real.log n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (n : ℝ) ^ ((3 : ℝ) / 2) = n * √n := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [e, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem main' : Asymptotics.IsEquivalent atTop (fun n : ℕ => Real.log (a n : ℝ))
    (fun n : ℕ => (Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2) - (n : ℝ) / 2) * Real.log (n : ℝ)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hx : Tendsto (fun n : ℕ => √(2 * (n : ℝ)) - 1 / 2) atTop atTop := by
    apply tendsto_atTop_add_const_right
    exact Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hh : Tendsto (fun n : ℕ => 1 / (√(2 * (n : ℝ)) - 1 / 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hx
  have hlo : Tendsto (fun n : ℕ => 1 - 3 / 2 * (1 / (√(2 * (n : ℝ)) - 1 / 2))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hh.const_mul (3 / 2))
  have hhi : Tendsto (fun n : ℕ => 1 + 5 / 2 * (1 / (√(2 * (n : ℝ)) - 1 / 2))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (hh.const_mul (5 / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨hl, -⟩ := bounds n hn
    simp only [Pi.div_apply]
    rw [v_eq n (by omega)]
    have hn0 : (0 : ℝ) < n := by positivity
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hN : 0 < (n : ℝ) * Real.log n := by positivity
    have hx2 : 2 < √(2 * (n : ℝ)) := by
      rw [Real.lt_sqrt (by norm_num)]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hd : 0 < √(2 * (n : ℝ)) - 1 / 2 := by linarith
    rw [le_div_iff₀ (by positivity)]
    have : (1 - 3 / 2 * (1 / (√(2 * (n : ℝ)) - 1 / 2))) * ((√(2 * n) - 1 / 2) * (n * Real.log n))
        = (√(2 * n) - 2) * (n * Real.log n) := by
      have hd' : √(2 * (n : ℝ)) - 1 / 2 ≠ 0 := hd.ne'
      have k : (1 - 3 / 2 * (1 / (√(2 * (n : ℝ)) - 1 / 2))) * (√(2 * n) - 1 / 2) = √(2 * n) - 2 := by
        rw [sub_mul, one_mul, mul_assoc, one_div_mul_cancel hd']; ring
      rw [← k]; ring
    rw [this]; exact hl
  · filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨-, hu⟩ := bounds n hn
    simp only [Pi.div_apply]
    rw [v_eq n (by omega)]
    have hn0 : (0 : ℝ) < n := by positivity
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hN : 0 < (n : ℝ) * Real.log n := by positivity
    have hx2 : 2 < √(2 * (n : ℝ)) := by
      rw [Real.lt_sqrt (by norm_num)]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hd : 0 < √(2 * (n : ℝ)) - 1 / 2 := by linarith
    rw [div_le_iff₀ (by positivity)]
    have : (1 + 5 / 2 * (1 / (√(2 * (n : ℝ)) - 1 / 2))) * ((√(2 * n) - 1 / 2) * (n * Real.log n))
        = (√(2 * n) + 2) * (n * Real.log n) := by
      have hd' : √(2 * (n : ℝ)) - 1 / 2 ≠ 0 := hd.ne'
      have k : (1 + 5 / 2 * (1 / (√(2 * (n : ℝ)) - 1 / 2))) * (√(2 * n) - 1 / 2) = √(2 * n) + 2 := by
        rw [add_mul, one_mul, mul_assoc, one_div_mul_cancel hd']; ring
      rw [← k]; ring
    rw [this]; exact hu

end OMA.A292306Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a292306.main := OMA.A292306Proof.main'
