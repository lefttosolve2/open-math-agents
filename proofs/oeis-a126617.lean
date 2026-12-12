import OMAStatements.S_oeis_a126617

namespace OMA.P_oeis_a126617

open OMA.S_oeis_a126617

private lemma q4 (f g : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

private lemma q2 (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [q4]
  simp

private lemma q3 (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [q4, Finset.sum_eq_single 1]
  · simp
  · intro b _ hb
    rw [PowerSeries.coeff_X, if_neg hb, zero_mul]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))

private lemma q5 (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (invOneSub f) = invOneSubAux f n := by
  unfold invOneSub; simp

private lemma qb (f : PowerSeries ℚ) :
    (1 - PowerSeries.X * f) * invOneSub f = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    rw [mul_assoc, q2, PowerSeries.coeff_one, if_pos rfl, q5]
    simp [invOneSubAux]
  | succ m =>
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), q5, invOneSubAux]
    rw [mul_assoc, q3, q4]
    have hsum : ∑ i ∈ Finset.range (m + 1),
          PowerSeries.coeff i f * PowerSeries.coeff (m - i) (invOneSub f) =
        ∑ i ∈ Finset.range (m + 1),
          PowerSeries.coeff i f * invOneSubAux f (m - i) :=
      Finset.sum_congr rfl (fun i _ => by rw [q5])
    rw [hsum, sub_self]

private lemma q7 (f : PowerSeries ℚ) (hc0 : PowerSeries.coeff 0 f = 1) :
    f * invUnit1 f = 1 := by
  have h1 : 1 - PowerSeries.X * PowerSeries.mk (fun n => -PowerSeries.coeff (n + 1) f) = f := by
    ext n
    rw [map_sub]
    cases n with
    | zero => rw [PowerSeries.coeff_one, if_pos rfl, q2, sub_zero, hc0]
    | succ m =>
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), q3,
        PowerSeries.coeff_mk, zero_sub, neg_neg]
  unfold invUnit1
  conv_lhs => arg 1; rw [← h1]
  exact qb _

private lemma qc (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (invUnit1 f) = 1 := by
  unfold invUnit1; rw [q5]; simp [invOneSubAux]

private lemma qg (f g : PowerSeries ℚ) (hc0 : PowerSeries.coeff 0 f = 1)
    (h : f * g = 1) : g = invUnit1 f := by
  have h1 := q7 f hc0
  calc
    g = 1 * g := (one_mul g).symm
    _ = (f * invUnit1 f) * g := by rw [h1]
    _ = invUnit1 f * (f * g) := by ring
    _ = invUnit1 f * 1 := by rw [h]
    _ = invUnit1 f := mul_one _

private lemma qd (f g : PowerSeries ℚ) (m : ℕ)
    (h : ∀ i < m, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    ∀ n ≤ m, PowerSeries.coeff n (invOneSub f) = PowerSeries.coeff n (invOneSub g) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnm
    rw [q5, q5]
    cases n with
    | zero => simp [invOneSubAux]
    | succ k =>
      simp only [invOneSubAux]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hilt : i < k + 1 := Finset.mem_range.mp hi
      have h1 : PowerSeries.coeff i f = PowerSeries.coeff i g := h i (by omega)
      have h2 : invOneSubAux f (k - i) = invOneSubAux g (k - i) := by
        rw [← q5, ← q5]
        exact ih (k - i) (by omega) (by omega)
      rw [h1, h2]

private lemma qa (f g : PowerSeries ℚ) (m : ℕ)
    (h : ∀ i ≤ m, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    ∀ n ≤ m, PowerSeries.coeff n (invUnit1 f) = PowerSeries.coeff n (invUnit1 g) := by
  unfold invUnit1
  refine qd _ _ m (fun i hi => ?_)
  simp only [PowerSeries.coeff_mk]
  rw [h (i + 1) (by omega)]

private lemma qf (f1 f2 g1 g2 : PowerSeries ℚ) (m : ℕ)
    (hf : ∀ i ≤ m, PowerSeries.coeff i f1 = PowerSeries.coeff i f2)
    (hg : ∀ i ≤ m, PowerSeries.coeff i g1 = PowerSeries.coeff i g2) :
    ∀ n ≤ m, PowerSeries.coeff n (f1 * g1) = PowerSeries.coeff n (f2 * g2) := by
  intro n hn
  rw [q4, q4]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hf i (by omega), hg (n - i) (by omega)]

private lemma qm (q : ℚ) : seqP q 0 = 1 := by
  simp [seqP, bellNum]

private lemma qn (q : ℚ) (n : ℕ) :
    seqP q (n + 1) = q * seqP q n + seqP (q + 1) n := by
  unfold seqP
  
  have hlhs : ∑ i ∈ Finset.range (n + 2),
        q ^ (n + 1 - i) * (bellNum i : ℚ) * (Nat.choose (n + 1) i : ℚ) =
      q * (∑ i ∈ Finset.range (n + 1), q ^ (n - i) * (bellNum i : ℚ) * (Nat.choose n i : ℚ)) +
      ∑ i ∈ Finset.range (n + 1), q ^ (n - i) * (bellNum (i + 1) : ℚ) * (Nat.choose n i : ℚ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hsplit : ∑ i ∈ Finset.range (n + 1),
          q ^ (n + 1 - (i + 1)) * (bellNum (i + 1) : ℚ) * (Nat.choose (n + 1) (i + 1) : ℚ) =
        (∑ i ∈ Finset.range (n + 1),
          q ^ (n - i) * (bellNum (i + 1) : ℚ) * (Nat.choose n (i + 1) : ℚ)) +
        (∑ i ∈ Finset.range (n + 1),
          q ^ (n - i) * (bellNum (i + 1) : ℚ) * (Nat.choose n i : ℚ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hsub : n + 1 - (i + 1) = n - i := by omega
      rw [hsub, Nat.choose_succ_succ]
      push_cast
      ring
    rw [hsplit]
    have hfirst : (∑ i ∈ Finset.range (n + 1),
          q ^ (n - i) * (bellNum (i + 1) : ℚ) * (Nat.choose n (i + 1) : ℚ)) +
        q ^ (n + 1) * (bellNum 0 : ℚ) =
        q * (∑ i ∈ Finset.range (n + 1), q ^ (n - i) * (bellNum i : ℚ) * (Nat.choose n i : ℚ)) := by
      rw [Finset.sum_range_succ]
      have hzero : Nat.choose n (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp only [hzero, Nat.cast_zero, mul_zero, add_zero]
      rw [Finset.mul_sum, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have h1 : q * (q ^ n * (bellNum 0 : ℚ)) = q ^ (n + 1) * (bellNum 0 : ℚ) := by
        rw [pow_succ']; ring
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hilt : i < n := Finset.mem_range.mp hi
      have hpow : q ^ (n - i) = q * q ^ (n - (i + 1)) := by
        rw [← pow_succ', show n - (i + 1) + 1 = n - i by omega]
      rw [hpow]; ring
    linarith
  rw [hlhs]
  congr 1
  
  have hbell : ∀ i : ℕ, (bellNum (i + 1) : ℚ) =
      ∑ j ∈ Finset.range (i + 1), (Nat.choose i j : ℚ) * (bellNum j : ℚ) := by
    intro i
    simp only [bellNum, Nat.cast_sum, Nat.cast_mul]
    exact Fin.sum_univ_eq_sum_range (fun j => (Nat.choose i j : ℚ) * (bellNum j : ℚ)) (i + 1)
  simp_rw [hbell]
  have hswap : ∑ i ∈ Finset.range (n + 1),
        q ^ (n - i) * (∑ j ∈ Finset.range (i + 1), (Nat.choose i j : ℚ) * (bellNum j : ℚ)) *
          (Nat.choose n i : ℚ) =
      ∑ j ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1),
          if j ≤ i then q ^ (n - i) * (Nat.choose i j : ℚ) * (bellNum j : ℚ) * (Nat.choose n i : ℚ)
          else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.mul_sum, Finset.sum_mul]
    have hsub : Finset.range (i + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [if_pos hjle]; ring
    · intro j _ hjnot
      have hgt : ¬ j ≤ i := by simp only [Finset.mem_range] at hjnot; omega
      rw [if_neg hgt]
  rw [hswap]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  
  have hfilter : (∑ i ∈ Finset.range (n + 1),
        if j ≤ i then q ^ (n - i) * (Nat.choose i j : ℚ) * (bellNum j : ℚ) * (Nat.choose n i : ℚ)
        else 0) =
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i => j ≤ i),
        q ^ (n - i) * (Nat.choose i j : ℚ) * (bellNum j : ℚ) * (Nat.choose n i : ℚ) := by
    rw [Finset.sum_filter]
  rw [hfilter]
  have hbij : ∑ i ∈ (Finset.range (n + 1)).filter (fun i => j ≤ i),
        q ^ (n - i) * (Nat.choose i j : ℚ) * (bellNum j : ℚ) * (Nat.choose n i : ℚ) =
      ∑ r ∈ Finset.range (n - j + 1),
        q ^ (n - j - r) * (Nat.choose (n - j) r : ℚ) * (bellNum j : ℚ) * (Nat.choose n j : ℚ) := by
    symm
    refine Finset.sum_nbij (fun r => j + r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      omega
    · intro r1 _ r2 _ h; dsimp only at h; omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨i - j, by simp only [Finset.mem_coe, Finset.mem_range]; omega, ?_⟩
      dsimp only; omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      have hsub : n - (j + r) = n - j - r := by omega
      have hch : Nat.choose n (j + r) * Nat.choose (j + r) j =
          Nat.choose n j * Nat.choose (n - j) r := by
        have h1 : Nat.choose n (j + r) * Nat.choose (j + r) j =
            Nat.choose n j * Nat.choose (n - j) (j + r - j) :=
          Nat.choose_mul (n := n) (k := j + r) (s := j) (by omega)
        have h2 : j + r - j = r := by omega
        rw [h2] at h1
        exact h1
      have hchq : (Nat.choose n (j + r) : ℚ) * (Nat.choose (j + r) j : ℚ) =
          (Nat.choose n j : ℚ) * (Nat.choose (n - j) r : ℚ) := by
        exact_mod_cast hch
      rw [hsub]
      linear_combination -(q ^ (n - j - r) * (bellNum j : ℚ)) * hchq
  rw [hbij]
  have hbin : (1 + q) ^ (n - j) =
      ∑ r ∈ Finset.range (n - j + 1), (1 : ℚ) ^ r * q ^ (n - j - r) * (Nat.choose (n - j) r : ℚ) :=
    add_pow 1 q (n - j)
  have hbin2 : (q + 1) ^ (n - j) =
      ∑ r ∈ Finset.range (n - j + 1), q ^ (n - j - r) * (Nat.choose (n - j) r : ℚ) := by
    rw [add_comm q 1, hbin]
    refine Finset.sum_congr rfl (fun r _ => by simp)
  rw [hbin2, Finset.sum_mul, Finset.sum_mul]

private noncomputable def qe (p : ℚ) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => seqP (p + (k : ℚ)) n)

private noncomputable def q0 (p : ℚ) (k : ℕ) : PowerSeries ℚ :=
  1 + PowerSeries.X * qe p k

private lemma q6 (p : ℚ) (k : ℕ) :
    PowerSeries.coeff 0 (q0 p k) = 1 := by
  unfold q0
  rw [map_add, PowerSeries.coeff_one, if_pos rfl, q2, add_zero]

private lemma q9 (p : ℚ) (k n : ℕ) :
    PowerSeries.coeff (n + 1) (q0 p k) = seqP (p + (k : ℚ)) n := by
  unfold q0 qe
  rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, q3,
    PowerSeries.coeff_mk]

private lemma ql (p : ℚ) (k : ℕ) :
    (1 - PowerSeries.C (p + (k : ℚ)) * PowerSeries.X) * (q0 p k - 1) =
      PowerSeries.X * q0 p (k + 1) := by
  ext n
  have hsub : q0 p k - 1 = PowerSeries.X * qe p k := by
    unfold q0; ring
  rw [hsub]
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, q2, mul_assoc,
      PowerSeries.coeff_C_mul, q2, mul_zero, sub_zero, q2]
  | succ m =>
    rw [sub_mul, one_mul, map_sub, q3, mul_assoc, PowerSeries.coeff_C_mul,
      q3, q3]
    cases m with
    | zero =>
      rw [q2, mul_zero, sub_zero, q6]
      unfold qe; rw [PowerSeries.coeff_mk, qm]
    | succ r =>
      rw [q3, q9]
      unfold qe
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hcast : p + ((k + 1 : ℕ) : ℚ) = (p + (k : ℚ)) + 1 := by push_cast; ring
      rw [hcast, qn (p + (k : ℚ)) r]
      ring

private noncomputable def q1 (p : ℚ) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.X + (1 - PowerSeries.C ((k : ℚ) - 1 + p) * PowerSeries.X) * invUnit1 (q0 p k)

private lemma q8 (p : ℚ) (k : ℕ) :
    PowerSeries.coeff 0 (q1 p k) = 1 := by
  unfold q1
  rw [map_add, PowerSeries.coeff_X, if_neg (by decide : (0 : ℕ) ≠ 1), zero_add,
    sub_mul, one_mul, map_sub, qc, mul_assoc, PowerSeries.coeff_C_mul,
    q2, mul_zero, sub_zero]

private lemma qk (p : ℚ) (k : ℕ) :
    q1 p k =
      1 + PowerSeries.C (2 - p - (k : ℚ)) * PowerSeries.X +
        PowerSeries.X * (PowerSeries.C ((k : ℚ) - 1 + p) * PowerSeries.X - 1) *
          invUnit1 (q1 p (k + 1)) := by
  have hinvS1 : q0 p (k + 1) * invUnit1 (q0 p (k + 1)) = 1 :=
    q7 (q0 p (k + 1)) (q6 p (k + 1))
  have hinvS0 : q0 p k * invUnit1 (q0 p k) = 1 :=
    q7 (q0 p k) (q6 p k)
  have hinvG1 : q1 p (k + 1) * invUnit1 (q1 p (k + 1)) = 1 :=
    q7 (q1 p (k + 1)) (q8 p (k + 1))
  have hrec := ql p k
  
  have hg1_sub : q1 p (k + 1) - PowerSeries.X =
      (1 - PowerSeries.C (p + (k : ℚ)) * PowerSeries.X) * invUnit1 (q0 p (k + 1)) := by
    unfold q1
    have hcoeff : ((k + 1 : ℕ) : ℚ) - 1 + p = p + (k : ℚ) := by push_cast; ring
    rw [hcoeff]; ring
  have hkey : q0 p k * (q1 p (k + 1) - PowerSeries.X) = q1 p (k + 1) := by
    have hprod : (q0 p k - 1) * (q1 p (k + 1) - PowerSeries.X) = PowerSeries.X := by
      calc
        (q0 p k - 1) * (q1 p (k + 1) - PowerSeries.X)
          = ((1 - PowerSeries.C (p + (k : ℚ)) * PowerSeries.X) * (q0 p k - 1)) *
              invUnit1 (q0 p (k + 1)) := by rw [hg1_sub]; ring
        _ = (PowerSeries.X * q0 p (k + 1)) * invUnit1 (q0 p (k + 1)) := by rw [hrec]
        _ = PowerSeries.X * (q0 p (k + 1) * invUnit1 (q0 p (k + 1))) := by ring
        _ = PowerSeries.X * 1 := by rw [hinvS1]
        _ = PowerSeries.X := mul_one _
    linear_combination hprod
  
  have hinv_eq : invUnit1 (q0 p k) = 1 - PowerSeries.X * invUnit1 (q1 p (k + 1)) := by
    have hmul : q0 p k * (1 - PowerSeries.X * invUnit1 (q1 p (k + 1))) = 1 := by
      calc
        q0 p k * (1 - PowerSeries.X * invUnit1 (q1 p (k + 1)))
          = q0 p k * ((q1 p (k + 1) - PowerSeries.X) * invUnit1 (q1 p (k + 1))) := by
              rw [sub_mul, hinvG1]
        _ = (q0 p k * (q1 p (k + 1) - PowerSeries.X)) * invUnit1 (q1 p (k + 1)) := by
              ring
        _ = q1 p (k + 1) * invUnit1 (q1 p (k + 1)) := by rw [hkey]
        _ = 1 := hinvG1
    exact (qg (q0 p k) _ (q6 p k) hmul).symm
  
  conv_lhs => unfold q1
  rw [hinv_eq]
  have hc_lin : PowerSeries.C (2 - p - (k : ℚ)) = 1 - PowerSeries.C ((k : ℚ) - 1 + p) := by
    rw [← map_one PowerSeries.C, ← map_sub]
    congr 1; ring
  rw [hc_lin]
  ring

private lemma qi (p : ℚ) (k d : ℕ) :
    cfFold p k d (q1 p (k + d)) = q1 p k := by
  induction d generalizing k with
  | zero => simp [cfFold]
  | succ d ih =>
    simp only [cfFold]
    have h1 := ih (k + 1)
    rw [show k + 1 + d = k + (d + 1) by omega] at h1
    rw [h1]
    exact (qk p k).symm

private lemma qh (p : ℚ) (k d : ℕ) (t1 t2 : PowerSeries ℚ)
    (hc0 : PowerSeries.coeff 0 t1 = PowerSeries.coeff 0 t2) :
    ∀ n ≤ d, PowerSeries.coeff n (cfFold p k d t1) = PowerSeries.coeff n (cfFold p k d t2) := by
  induction d generalizing k with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simpa [cfFold] using hc0
  | succ d ih =>
    intro n hn
    simp only [cfFold, map_add]
    congr 1
    have hrec : ∀ i ≤ d, PowerSeries.coeff i (cfFold p (k + 1) d t1) =
        PowerSeries.coeff i (cfFold p (k + 1) d t2) := ih (k + 1)
    have hinv : ∀ i ≤ d,
        PowerSeries.coeff i (invUnit1 (cfFold p (k + 1) d t1)) =
          PowerSeries.coeff i (invUnit1 (cfFold p (k + 1) d t2)) :=
      qa _ _ d hrec
    cases n with
    | zero =>
      rw [mul_assoc, q2, mul_assoc, q2]
    | succ m =>
      rw [mul_assoc, q3, mul_assoc, q3]
      exact qf _ _ _ _ d (fun _ _ => rfl) hinv m (by omega)

private lemma qj (p : ℚ) :
    (1 + PowerSeries.C (1 - p) * PowerSeries.X) * invUnit1 (q1 p 0 - PowerSeries.X) =
      q0 p 0 := by
  have hinvS0 : q0 p 0 * invUnit1 (q0 p 0) = 1 :=
    q7 (q0 p 0) (q6 p 0)
  have hg0 : q1 p 0 - PowerSeries.X =
      (1 + PowerSeries.C (1 - p) * PowerSeries.X) * invUnit1 (q0 p 0) := by
    unfold q1
    have hc : PowerSeries.C ((0 : ℕ) - 1 + p : ℚ) = -PowerSeries.C (1 - p) := by
      rw [← map_neg]; congr 1; push_cast; ring
    rw [hc]; ring
  have hc0 : PowerSeries.coeff 0 (q1 p 0 - PowerSeries.X) = 1 := by
    rw [map_sub, q8, PowerSeries.coeff_X, if_neg (by decide : (0 : ℕ) ≠ 1), sub_zero]
  have hinvG0 : (q1 p 0 - PowerSeries.X) * invUnit1 (q1 p 0 - PowerSeries.X) = 1 :=
    q7 _ hc0
  calc
    (1 + PowerSeries.C (1 - p) * PowerSeries.X) * invUnit1 (q1 p 0 - PowerSeries.X)
      = q0 p 0 * (((1 + PowerSeries.C (1 - p) * PowerSeries.X) * invUnit1 (q0 p 0)) *
          invUnit1 (q1 p 0 - PowerSeries.X)) := by
          calc
            (1 + PowerSeries.C (1 - p) * PowerSeries.X) * invUnit1 (q1 p 0 - PowerSeries.X)
              = 1 * ((1 + PowerSeries.C (1 - p) * PowerSeries.X) * invUnit1 (q1 p 0 - PowerSeries.X)) :=
                (one_mul _).symm
            _ = (q0 p 0 * invUnit1 (q0 p 0)) *
                  ((1 + PowerSeries.C (1 - p) * PowerSeries.X) * invUnit1 (q1 p 0 - PowerSeries.X)) := by
                rw [hinvS0]
            _ = q0 p 0 * (((1 + PowerSeries.C (1 - p) * PowerSeries.X) * invUnit1 (q0 p 0)) *
                  invUnit1 (q1 p 0 - PowerSeries.X)) := by ring
    _ = q0 p 0 * ((q1 p 0 - PowerSeries.X) * invUnit1 (q1 p 0 - PowerSeries.X)) := by
          rw [← hg0]
    _ = q0 p 0 * 1 := by rw [hinvG0]
    _ = q0 p 0 := mul_one _

theorem solution :
    ∀ (p : ℚ) (n d : ℕ), n + 1 ≤ d →
      PowerSeries.coeff 0 (cfApprox p d) = 1 ∧
      PowerSeries.coeff (n + 1) (cfApprox p d) = seqP p n := by
  intro p n d hd
  have hc0_tail : PowerSeries.coeff 0 (1 : PowerSeries ℚ) =
      PowerSeries.coeff 0 (q1 p (0 + d)) := by
    rw [PowerSeries.coeff_one, if_pos rfl, q8]
  have hcf : ∀ i ≤ d, PowerSeries.coeff i (cfFold p 0 d 1) = PowerSeries.coeff i (q1 p 0) := by
    intro i hi
    rw [← qi p 0 d]
    exact qh p 0 d 1 (q1 p (0 + d)) hc0_tail i hi
  have hsub : ∀ i ≤ d,
      PowerSeries.coeff i (cfFold p 0 d 1 - PowerSeries.X) =
        PowerSeries.coeff i (q1 p 0 - PowerSeries.X) := by
    intro i hi
    rw [map_sub, map_sub, hcf i hi]
  have hinv : ∀ i ≤ d,
      PowerSeries.coeff i (invUnit1 (cfFold p 0 d 1 - PowerSeries.X)) =
        PowerSeries.coeff i (invUnit1 (q1 p 0 - PowerSeries.X)) :=
    qa _ _ d hsub
  have hmul : ∀ i ≤ d,
      PowerSeries.coeff i (cfApprox p d) = PowerSeries.coeff i (q0 p 0) := by
    intro i hi
    unfold cfApprox
    rw [← qj p]
    exact qf _ _ _ _ d (fun _ _ => rfl) hinv i hi
  constructor
  · rw [hmul 0 (by omega), q6]
  · rw [hmul (n + 1) hd, q9]
    simp

end OMA.P_oeis_a126617

theorem OMA.solution : type_of% @OMA.S_oeis_a126617.main :=
  OMA.P_oeis_a126617.solution
