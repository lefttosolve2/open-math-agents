import OMAStatements.S_mo_194480
import Mathlib

-- Problem: mo-194480
-- Upstream: https://mathoverflow.net/questions/194480
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Finset OMA.S_mo_194480
namespace OMA.Aux_mo_194480
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K)

lemma eqn (n : ℤ) :
    (1 + r ^ 2) * plancherelMellin r n -
      r * (plancherelMellin r (n - 1) + plancherelMellin r (n + 1)) =
    if n = 0 then 1 + r else if n.natAbs = 1 then -(1 + r) / 2 else 0 := by
  by_cases h : -1 ≤ n ∧ n ≤ 1
  · obtain ⟨hl, hu⟩ := h
    interval_cases n <;> norm_num [plancherelMellin] <;> ring
  simp only [plancherelMellin, if_neg (show n ≠ 0 by omega),
    if_neg (show n - 1 ≠ 0 by omega), if_neg (show n + 1 ≠ 0 by omega),
    if_neg (show n.natAbs ≠ 1 by omega)]
  by_cases hp : 0 < n
  · rw [show (n - 1).natAbs - 1 = n.natAbs - 2 by omega,
        show (n + 1).natAbs - 1 = n.natAbs - 2 + 2 by omega,
        show n.natAbs - 1 = n.natAbs - 2 + 1 by omega, pow_add, pow_succ]
    ring
  · rw [show (n + 1).natAbs - 1 = n.natAbs - 2 by omega,
        show (n - 1).natAbs - 1 = n.natAbs - 2 + 2 by omega,
        show n.natAbs - 1 = n.natAbs - 2 + 1 by omega, pow_add, pow_succ]
    ring

def edge (x : ℤ) : K :=
  if 0 ≤ x then r ^ x.toNat else -(r ^ (-x - 1).toNat)

lemma jump (x : ℤ) :
    2 * plancherelMellin r x = edge r x - edge r (x - 1) := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [plancherelMellin, if_neg h.ne, edge, if_neg (by omega), edge,
        if_neg (by omega), show (-x - 1).toNat = x.natAbs - 1 by omega,
        show (-(x - 1) - 1).toNat = x.natAbs - 1 + 1 by omega, pow_succ]
    ring
  · subst x
    norm_num [plancherelMellin, edge]
  · rw [plancherelMellin, if_neg h.ne', edge, if_pos (by omega), edge,
        if_pos (by omega), show (x - 1).toNat = x.natAbs - 1 by omega,
        show x.toNat = x.natAbs - 1 + 1 by omega, pow_succ]
    ring

lemma box (m : ℕ) (k : ℤ) :
    2 * (∑ j ∈ Icc (-(m : ℤ)) m, plancherelMellin r (j + k)) =
    edge r (m + k) - edge r (-(m : ℤ) + k - 1) := by
  induction m with
  | zero => simpa using jump r k
  | succ m ih =>
    push_cast
    rw [show Icc (-((m : ℤ) + 1)) (m + 1) =
      insert (-((m : ℤ) + 1)) (insert ((m : ℤ) + 1) (Icc (-(m : ℤ)) (m : ℤ))) by
        ext i
        simp only [mem_Icc, mem_insert]
        omega, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
        sum_insert (by simp only [mem_Icc]; omega), mul_add, mul_add, ih, jump, jump,
        show -((m : ℤ) + 1) + k = -m + k - 1 by ring,
        show (m : ℤ) + 1 + k - 1 = m + k by ring]
    ring

lemma endpoint (x : ℤ) :
    (1-r) * r ^ x.natAbs + r * (2 * plancherelMellin r x) =
      if x = 0 then 1+r else 0 := by
  by_cases h : x = 0
  · simp [h, plancherelMellin]
    ring
  rw [if_neg h, plancherelMellin, if_neg h,
    show r ^ x.natAbs = r ^ (x.natAbs - 1) * r by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  ring

lemma kernel (m : ℕ) (k : ℤ) (hk : k.natAbs ≤ m) :
    (∑ j ∈ Icc (-(m : ℤ)) m, macdonaldCoeff r m j * plancherelMellin r (j + k)) =
    ((if k = -(m : ℤ) then 1+r else 0) + (if k = (m : ℤ) then 1+r else 0)) / 2 := by
  let f := fun j : ℤ => plancherelMellin r (j + k)
  have he (j : ℤ) (hj : j ∈ Icc (-(m : ℤ)) m) :
      macdonaldCoeff r m j * plancherelMellin r (j + k) =
        (1-r) * f j + (if j = (m : ℤ) then r * f j else 0) +
          (if j = -(m : ℤ) then r * f j else 0) := by
    rw [mem_Icc] at hj
    change macdonaldCoeff r m j * f j = _
    unfold macdonaldCoeff
    split_ifs <;> first | omega | ring
  rw [sum_congr rfl he, sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_ite_eq', sum_ite_eq', if_pos (by rw [mem_Icc]; omega),
    if_pos (by rw [mem_Icc]; omega)]
  dsimp only [f]
  have hb := box r m k
  rw [edge, if_pos (by omega), edge, if_neg (by omega),
    show ((m : ℤ) + k).toNat = ((m : ℤ) + k).natAbs by omega,
    show (-(-(m : ℤ) + k - 1) - 1).toNat = (-(m : ℤ) + k).natAbs by omega] at hb
  have ha := endpoint r ((m : ℤ) + k)
  have hc := endpoint r (-(m : ℤ) + k)
  simp only [show ((m : ℤ) + k = 0) ↔ k = -(m : ℤ) by omega] at ha
  simp only [show (-(m : ℤ) + k = 0) ↔ k = (m : ℤ) by omega] at hc
  rw [← ha, ← hc]
  linear_combination (1-r)/2 * hb

noncomputable def pairing (m n : ℕ) : K :=
  ∑ j ∈ Icc (-(m : ℤ)) m, ∑ k ∈ Icc (-(n : ℤ)) n,
    macdonaldCoeff r m j * macdonaldCoeff r n k * plancherelMellin r (j + k)

omit [IsStrictOrderedRing K] in
lemma expandPair (m n : ℕ) :
    plancherelPair r (m+n) (laurentMul (macdonaldCoeff r m) (macdonaldCoeff r n) m) =
      pairing r m n := by
  unfold plancherelPair laurentMul pairing
  simp only [sum_mul, Nat.cast_add]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_Icc] at hj
  let s := Icc (-((m : ℤ) + n)) ((m : ℤ) + n)
  rw [← sum_subset (s₁ := s.filter (fun i => (i-j).natAbs ≤ n))
    (filter_subset _ _) ?_]
  · refine sum_bij' (fun i _ => i-j) (fun k _ => j+k) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_Icc] at *
      omega
    · intro k hk
      simp only [s, mem_filter, mem_Icc] at *
      omega
    · intros
      omega
    · intros
      omega
    · intro i _
      rw [add_sub_cancel]
  · intro i hi h
    have hg : n < (i-j).natAbs := lt_of_not_ge fun t => h (mem_filter.mpr ⟨hi,t⟩)
    have hz : macdonaldCoeff r n (i-j) = 0 := by
      unfold macdonaldCoeff
      split_ifs <;> first | omega | rfl
    rw [hz, mul_zero, zero_mul]

lemma ordered (m n : ℕ) (h : n ≤ m) :
    pairing r m n = if m = n then (if m = 0 then (1+r)^2 else 1+r) else 0 := by
  unfold pairing
  rw [sum_comm]
  have aux (k : ℤ) (hk : k ∈ Icc (-(n : ℤ)) n) :
      (∑ j ∈ Icc (-(m : ℤ)) m,
        macdonaldCoeff r m j * macdonaldCoeff r n k * plancherelMellin r (j + k)) =
      (if k = -(m : ℤ) then macdonaldCoeff r n k * ((1+r)/2) else 0) +
      (if k = (m : ℤ) then macdonaldCoeff r n k * ((1+r)/2) else 0) := by
    rw [mem_Icc] at hk
    simp only [mul_right_comm (macdonaldCoeff r m _) (macdonaldCoeff r n k)]
    rw [← sum_mul, kernel r m k (by omega)]
    split_ifs <;> ring
  rw [sum_congr rfl aux, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  by_cases he : m = n
  · subst n
    rw [if_pos rfl, if_pos (by rw [mem_Icc]; omega), if_pos (by rw [mem_Icc]; omega)]
    by_cases hm : m = 0
    · simp [hm, macdonaldCoeff]
      ring
    · simp [hm, macdonaldCoeff]
  · rw [if_neg he, if_neg (by rw [mem_Icc]; omega), if_neg (by rw [mem_Icc]; omega), add_zero]

lemma decay [Archimedean K] (hr : |r| < 1) (e : K) (he : 0 < e) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → |plancherelMellin r n| < e := by
  let c := |-(1-r)/2|
  have hc : 0 ≤ c := abs_nonneg _
  have hp : 0 < c+1 := by linarith
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (div_pos he hp) hr
  refine ⟨N+1, fun n hn => ?_⟩
  rw [plancherelMellin, if_neg (by omega), abs_mul, abs_pow]
  calc
    _ ≤ (c+1) * |r| ^ N := mul_le_mul (show c ≤ c+1 by linarith)
      (pow_le_pow_of_le_one (abs_nonneg _) hr.le (by omega)) (by positivity) hp.le
    _ < e := by rw [mul_comm]; exact (lt_div_iff₀ hp).mp hN

lemma vanish (hr : |r| < 1) (D : ℤ → K)
    (hd : ∀ i, (1+r^2) * D i = r * (D (i-1) + D (i+1)))
    (ht : ∀ e : K, 0 < e → ∃ N : ℕ, ∀ i : ℤ, N ≤ i.natAbs → |D i| < e)
    (n : ℤ) : D n = 0 := by
  by_contra hn
  have hp := abs_pos.mpr hn
  obtain ⟨N,hN⟩ := ht _ hp
  let s := Icc (-((N : ℤ) + n.natAbs)) ((N : ℤ) + n.natAbs)
  have hs : n ∈ s := by unfold s; rw [mem_Icc]; omega
  obtain ⟨i,_,hi⟩ := exists_max_image s (fun j => |D j|) ⟨n,hs⟩
  have hmax (j : ℤ) : |D j| ≤ |D i| := by
    by_cases hj : j ∈ s
    · exact hi j hj
    · unfold s at hj
      rw [mem_Icc] at hj
      exact (hN j (by omega)).le.trans (hi n hs)
  have hpos := hp.trans_le (hmax n)
  have he := congrArg abs (hd i)
  rw [abs_mul, abs_mul, abs_of_pos (show 0 < 1+r^2 by positivity)] at he
  have hle := mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add (hmax (i-1)) (hmax (i+1)))) (abs_nonneg r)
  have hlt : 2 * |r| < 1+r^2 := by
    nlinarith [sq_abs r, sq_pos_of_pos (sub_pos.mpr hr)]
  linarith [mul_lt_mul_of_pos_right hlt hpos]

end OMA.Aux_mo_194480

open OMA.Aux_mo_194480

theorem OMA.solution : type_of% @OMA.S_mo_194480.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ _ r n
    exact eqn r n
  · intro K _ _ _ _ r hr M hM ht n
    apply sub_eq_zero.mp
    refine vanish r hr (fun i => M i - plancherelMellin r i) ?_ ?_ n
    · intro i
      linear_combination hM i - eqn r i
    · intro e he
      obtain ⟨a,ha⟩ := ht _ (half_pos he)
      obtain ⟨b,hb⟩ := decay r hr _ (half_pos he)
      refine ⟨max a b, fun i hi => ?_⟩
      rw [sub_eq_add_neg]
      apply lt_of_le_of_lt (abs_add_le _ _)
      rw [abs_neg]
      exact (add_lt_add (ha i (by omega)) (hb i (by omega))).trans_eq (add_halves e)
  · intro K _ _ _ r N
    have h := box r N 0
    simp only [add_zero, edge, if_pos (show (0 : ℤ) ≤ N by omega),
      if_neg (show ¬ (0 : ℤ) ≤ -(N : ℤ) - 1 by omega),
      show (-(-(N : ℤ) - 1) - 1).toNat = N by omega, Int.toNat_natCast] at h
    linarith
  · intro K _ _ _ r m n
    constructor
    · have h := kernel r m 0 (by omega)
      by_cases hm : m = 0
      · subst m
        simp [plancherelPair, macdonaldCoeff, plancherelMellin]
      · simpa [plancherelPair, hm, eq_comm (a := (0 : ℤ))] using h
    · rw [expandPair]
      rcases le_or_gt n m with h|h
      · exact ordered r m n h
      have hs : pairing r m n = pairing r n m := by
        unfold pairing
        rw [sum_comm]
        refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
        rw [mul_comm (macdonaldCoeff r m j), add_comm j]
      rw [hs, ordered r n m h.le, if_neg h.ne', if_neg h.ne]
