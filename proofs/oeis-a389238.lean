import OMAStatements.S_oeis_a389238
import Mathlib

open OMA.S_oeis_a389238

/-- Sorted list of positive divisors of `n`. -/
def Q6 (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun d => 1 ≤ d ∧ d ∣ n

/-- Sums of the maximal runs of positive entries. -/
def Q2 (acc : ℤ) : List ℤ → List ℤ
  | [] => if 0 < acc then [acc] else []
  | x :: xs =>
      if 0 < x then Q2 (acc + x) xs
      else (if 0 < acc then [acc] else []) ++ Q2 0 xs

/-- Add `x` to the first entry. -/
def Q15 (x : ℤ) : List ℤ → List ℤ
  | [] => []
  | y :: ys => (y + x) :: ys

theorem Q26 : ∀ (R : List ℤ) (acc x : ℤ), 0 < acc → 0 ≤ x →
    Q2 (acc + x) R = Q15 x (Q2 acc R)
  | [], acc, x, h, hx => by
    show (if 0 < acc + x then [acc + x] else []) = Q15 x (if 0 < acc then [acc] else [])
    rw [if_pos (by omega), if_pos h]
    rfl
  | r :: R, acc, x, h, hx => by
    show (if 0 < r then Q2 (acc + x + r) R
        else (if 0 < acc + x then [acc + x] else []) ++ Q2 0 R) =
      Q15 x (if 0 < r then Q2 (acc + r) R
        else (if 0 < acc then [acc] else []) ++ Q2 0 R)
    by_cases hr : 0 < r
    · rw [if_pos hr, if_pos hr, show acc + x + r = acc + r + x from by ring]
      exact Q26 R (acc + r) x (by omega) hx
    · rw [if_neg hr, if_neg hr, if_pos (by omega), if_pos h]
      rfl

theorem Q11 (f : ℕ → ℤ) (p r : ℕ) :
    (List.range (p + r)).map f = (List.range p).map f ++ (List.range r).map (fun t => f (p + t)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

/-- A positive prefix is absorbed into the accumulator. -/
theorem Q16 : ∀ (p : ℕ) (f : ℕ → ℤ) (acc : ℤ) (R : List ℤ), (∀ t, t < p → 0 < f t) →
    Q2 acc ((List.range p).map f ++ R) =
      Q2 (acc + ∑ t ∈ Finset.range p, f t) R := by
  intro p
  induction p with
  | zero => intro f acc R _; simp
  | succ p ih =>
    intro f acc R h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    show (if 0 < f 0 then Q2 (acc + f 0) ((List.range p).map (f ∘ Nat.succ) ++ R)
      else _) = _
    rw [if_pos (h 0 (by omega)), ih (f ∘ Nat.succ) (acc + f 0) R (fun t ht => h (t + 1) (by omega)),
      Finset.sum_range_succ']
    congr 1
    simp only [Function.comp, Nat.succ_eq_add_one]
    ring

/-- A non-positive prefix is skipped. -/
theorem Q41 : ∀ (p : ℕ) (f : ℕ → ℤ) (R : List ℤ), (∀ t, t < p → f t ≤ 0) →
    Q2 0 ((List.range p).map f ++ R) = Q2 0 R := by
  intro p
  induction p with
  | zero => intro f R _; simp
  | succ p ih =>
    intro f R h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    show (if 0 < f 0 then _ else (if (0 : ℤ) < 0 then [0] else []) ++
      Q2 0 ((List.range p).map (f ∘ Nat.succ) ++ R)) = _
    rw [if_neg (by have := h 0 (by omega); omega), if_neg (by norm_num), List.nil_append]
    exact ih (f ∘ Nat.succ) R (fun t ht => h (t + 1) (by omega))

/-- A non-empty non-positive block closes the current part. -/
theorem Q27 (p : ℕ) (f : ℕ → ℤ) (acc : ℤ) (R : List ℤ) (hacc : 0 < acc)
    (h : ∀ t, t < p + 1 → f t ≤ 0) :
    Q2 acc ((List.range (p + 1)).map f ++ R) = acc :: Q2 0 R := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
  show (if 0 < f 0 then _ else (if 0 < acc then [acc] else []) ++
    Q2 0 ((List.range p).map (f ∘ Nat.succ) ++ R)) = _
  rw [if_neg (by have := h 0 (by omega); omega), if_pos hacc,
    Q41 p (f ∘ Nat.succ) R (fun t ht => h (t + 1) (by omega))]
  rfl

theorem Q42 (r : ℕ) (f : ℕ → ℤ) (acc : ℤ) (hacc : 0 < acc) (h : ∀ t, t < r → f t ≤ 0) :
    Q2 acc ((List.range r).map f) = [acc] := by
  cases r with
  | zero =>
    show (if 0 < acc then [acc] else []) = [acc]
    rw [if_pos hacc]
  | succ r =>
    have := Q27 r f acc [] hacc h
    rw [List.append_nil] at this
    rw [this]
    rfl

/-- Number of intervals `(b, a]` of the list containing `z`. -/
def Q1 : List (ℤ × ℤ) → ℤ → ℤ
  | [], _ => 0
  | q :: J, z => (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + Q1 J z

/-- Intervals listed with strictly decreasing end points. -/
def Q18 : List (ℤ × ℤ) → Prop
  | [] => True
  | [q] => q.1 < q.2
  | q :: q' :: r => q.1 < q.2 ∧ q'.2 < q.2 ∧ q'.1 < q.1 ∧ Q18 (q' :: r)

/-- Sums of the lengths of the clusters of intervals. -/
def Q5 : ℤ → ℤ → List (ℤ × ℤ) → List ℤ
  | acc, _, [] => [acc]
  | acc, bl, q :: r => if q.2 < bl then acc :: Q5 (q.2 - q.1) q.1 r
      else Q5 (acc + (q.2 - q.1)) q.1 r

theorem Q28 : ∀ (r : List (ℤ × ℤ)) (acc bl x : ℤ),
    Q5 (acc + x) bl r = Q15 x (Q5 acc bl r)
  | [], acc, bl, x => rfl
  | q :: r, acc, bl, x => by
    show (if q.2 < bl then (acc + x) :: Q5 (q.2 - q.1) q.1 r
        else Q5 (acc + x + (q.2 - q.1)) q.1 r) =
      Q15 x (if q.2 < bl then acc :: Q5 (q.2 - q.1) q.1 r
        else Q5 (acc + (q.2 - q.1)) q.1 r)
    by_cases h : q.2 < bl
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h, show acc + x + (q.2 - q.1) = acc + (q.2 - q.1) + x from by ring]
      exact Q28 r _ _ x

theorem Q29 : ∀ (J : List (ℤ × ℤ)) (q0 : ℤ × ℤ), Q18 (q0 :: J) →
    ∀ q ∈ q0 :: J, q.2 ≤ q0.2 ∧ q.1 ≤ q0.1 ∧ q.1 < q.2
  | [], q0, h => by
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    exact ⟨le_rfl, le_rfl, h⟩
  | q1 :: J, q0, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨le_rfl, le_rfl, h1⟩
    · have := Q29 J q1 h4 q hq
      exact ⟨by omega, by omega, this.2.2⟩

theorem Q43 (J : List (ℤ × ℤ)) (z : ℤ) (h : ∀ q ∈ J, q.2 < z) :
    Q1 J z = 0 := by
  induction J with
  | nil => rfl
  | cons q J ih =>
    show (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + Q1 J z = 0
    rw [if_neg (by have := h q List.mem_cons_self; omega),
      ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
    rfl

theorem Q44 (J : List (ℤ × ℤ)) (z : ℤ) : 0 ≤ Q1 J z := by
  induction J with
  | nil => exact le_rfl
  | cons q J ih =>
    show 0 ≤ (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + Q1 J z
    split_ifs <;> omega

/-- The sweep of an interval list: the coverage at `hi, hi - 1, ...`. -/
def Q9 (I : List (ℤ × ℤ)) (hi : ℤ) (n : ℕ) : List ℤ :=
  (List.range n).map (fun t : ℕ => Q1 I (hi - (t : ℤ)))

theorem Q19 (p : ℕ) (f : ℕ → ℤ) (h : ∀ t, t < p → f t = 1) :
    ∑ t ∈ Finset.range p, f t = p := by
  rw [Finset.sum_congr rfl (fun t ht => h t (Finset.mem_range.mp ht))]
  simp

/-- The parts of a sweep are the cluster sums. -/
theorem Q45 : ∀ (I : List (ℤ × ℤ)) (b a : ℤ) (n : ℕ), Q18 ((b, a) :: I) →
    (∀ q ∈ (b, a) :: I, a - q.1 ≤ n) →
    Q2 0 (Q9 ((b, a) :: I) a n) = Q5 (a - b) b I := by
  intro I
  induction I with
  | nil =>
    intro b a n hval hn
    have hba : b < a := hval
    have hn' := hn (b, a) List.mem_cons_self
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - b by omega)
    obtain ⟨r, rfl⟩ : ∃ r, n = p + r := ⟨n - p, by omega⟩
    unfold Q9
    rw [Q11, Q16 p _ 0 _ (fun t ht => by
        show 0 < (if b < a - (t : ℤ) ∧ a - (t : ℤ) ≤ a then (1 : ℤ) else 0) + 0
        rw [if_pos (by omega)]
        norm_num),
      Q19 p _ (fun t ht => by
        show (if b < a - (t : ℤ) ∧ a - (t : ℤ) ≤ a then (1 : ℤ) else 0) + 0 = 1
        rw [if_pos (by omega)]
        norm_num),
      Q42 r _ _ (by omega) (fun t ht => by
        show (if b < a - ((p + t : ℕ) : ℤ) ∧ a - ((p + t : ℕ) : ℤ) ≤ a then (1 : ℤ) else 0) + 0 ≤ 0
        rw [if_neg (by push_cast; omega)]
        norm_num)]
    show [(0 : ℤ) + p] = [a - b]
    rw [hp]
    simp
  | cons q2 I' ih =>
    intro b a n hval hn
    obtain ⟨b2, a2⟩ := q2
    obtain ⟨hba, ha2, hb2, hvalJ⟩ := hval
    simp only at hba ha2 hb2
    have hle := Q29 I' (b2, a2) hvalJ
    have hb2a2 : b2 < a2 := (hle (b2, a2) List.mem_cons_self).2.2
    have hJ0 : ∀ z : ℤ, a2 < z → Q1 ((b2, a2) :: I') z = 0 := fun z hz =>
      Q43 _ z (fun q hq => by have := (hle q hq).1; simp only at this; omega)
    have hJ1 : ∀ z : ℤ, b2 < z → z ≤ a2 → 0 < Q1 ((b2, a2) :: I') z := by
      intro z h1 h2
      show 0 < (if b2 < z ∧ z ≤ a2 then (1 : ℤ) else 0) + Q1 I' z
      rw [if_pos ⟨h1, h2⟩]
      have := Q44 I' z
      omega
    have hcons : ∀ z : ℤ, Q1 ((b, a) :: (b2, a2) :: I') z =
        (if b < z ∧ z ≤ a then 1 else 0) + Q1 ((b2, a2) :: I') z := fun z => rfl
    have hn2 := hn (b2, a2) (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only at hn2
    by_cases hgap : a2 < b
    · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - b by omega)
      obtain ⟨g, hg⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - a2 - 1 by omega)
      obtain ⟨n'', rfl⟩ : ∃ n'', n = p + ((g + 1) + n'') := ⟨n - p - (g + 1), by omega⟩
      have hih := ih b2 a2 n'' hvalJ (fun q hq => by
        have := hn q (List.mem_cons_of_mem _ hq)
        push_cast at this
        omega)
      unfold Q9 at hih ⊢
      rw [Q11, Q11, Q16 p _ 0 _ (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        Q19 p _ (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        Q27 g _ _ _ (by omega) (fun t ht => by
          show Q1 ((b, a) :: (b2, a2) :: I') (a - ((p + t : ℕ) : ℤ)) ≤ 0
          rw [hcons, if_neg (by push_cast; omega), hJ0 _ (by push_cast; omega)]
          norm_num)]
      have hcg : (List.range n'').map (fun t => Q1 ((b, a) :: (b2, a2) :: I')
          (a - ((p + (g + 1 + t) : ℕ) : ℤ))) =
          (List.range n'').map (fun t : ℕ => Q1 ((b2, a2) :: I') (a2 - (t : ℤ))) := by
        apply List.map_congr_left
        intro t _
        rw [hcons, if_neg (by push_cast; omega), zero_add]
        congr 1
        push_cast
        omega
      rw [hcg, hih]
      show (0 + (p : ℤ)) :: _ = (if a2 < b then (a - b) :: Q5 (a2 - b2) b2 I'
        else Q5 (a - b + (a2 - b2)) b2 I')
      rw [if_pos hgap, hp, zero_add]
    · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - a2 by omega)
      obtain ⟨k1, hk1⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a2 - b by omega)
      obtain ⟨n'', rfl⟩ : ∃ n'', n = p + ((k1 + 1) + n'') := ⟨n - p - (k1 + 1), by omega⟩
      have hih := ih b2 a2 ((k1 + 1) + n'') hvalJ (fun q hq => by
        have := hn q (List.mem_cons_of_mem _ hq)
        push_cast at this ⊢
        omega)
      unfold Q9 at hih ⊢
      have hg1pos : ∀ t, t < k1 + 1 → 0 < Q1 ((b2, a2) :: I') (a2 - (t : ℤ)) :=
        fun t ht => hJ1 _ (by omega) (by omega)
      rw [Q11, Q16 (k1 + 1) _ 0 _ hg1pos] at hih
      rw [Q11, Q11, Q16 p _ 0 _ (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        Q19 p _ (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        Q16 (k1 + 1) _ _ _ (fun t ht => by
          show 0 < Q1 ((b, a) :: (b2, a2) :: I') (a - ((p + t : ℕ) : ℤ))
          rw [hcons]
          have := hJ1 (a - ((p + t : ℕ) : ℤ)) (by push_cast; omega) (by push_cast; omega)
          split_ifs <;> omega)]
      have hcg : (List.range n'').map (fun t => Q1 ((b, a) :: (b2, a2) :: I')
          (a - ((p + (k1 + 1 + t) : ℕ) : ℤ))) =
          (List.range n'').map (fun t => Q1 ((b2, a2) :: I')
            (a2 - ((k1 + 1 + t : ℕ) : ℤ))) := by
        apply List.map_congr_left
        intro t _
        rw [hcons, if_neg (by push_cast; omega), zero_add]
        congr 1
        push_cast
        omega
      have hsum : ∑ t ∈ Finset.range (k1 + 1), Q1 ((b, a) :: (b2, a2) :: I')
          (a - ((p + t : ℕ) : ℤ)) =
          ∑ t ∈ Finset.range (k1 + 1), Q1 ((b2, a2) :: I') (a2 - (t : ℤ)) + k1 := by
        have e : ∀ t ∈ Finset.range (k1 + 1), Q1 ((b, a) :: (b2, a2) :: I')
            (a - ((p + t : ℕ) : ℤ)) =
            Q1 ((b2, a2) :: I') (a2 - (t : ℤ)) + (if t < k1 then 1 else 0) := by
          intro t ht
          rw [Finset.mem_range] at ht
          rw [hcons, show a - ((p + t : ℕ) : ℤ) = a2 - (t : ℤ) from by push_cast; omega]
          by_cases h : t < k1
          · rw [if_pos (by omega), if_pos h]
            ring
          · rw [if_neg (by omega), if_neg h]
            ring
        have hind : ∑ x ∈ Finset.range (k1 + 1), (if x < k1 then (1 : ℤ) else 0) = k1 := by
          rw [Finset.sum_range_succ, if_neg (lt_irrefl k1), add_zero,
            Q19 k1 _ (fun t ht => by rw [if_pos ht])]
        rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, hind]
      have hpos : 0 < ∑ t ∈ Finset.range (k1 + 1),
          Q1 ((b2, a2) :: I') (a2 - (t : ℤ)) :=
        Finset.sum_pos (fun t ht => hg1pos t (Finset.mem_range.mp ht)) ⟨0, by simp⟩
      rw [hcg, hsum, show (0 : ℤ) + (p : ℤ) + (∑ t ∈ Finset.range (k1 + 1),
          Q1 ((b2, a2) :: I') (a2 - (t : ℤ)) + (k1 : ℤ)) =
          (0 + ∑ t ∈ Finset.range (k1 + 1), Q1 ((b2, a2) :: I') (a2 - (t : ℤ))) +
            (a - b) from by omega,
        Q26 _ _ _ (by omega) (by omega), hih, ← Q28]
      show _ = (if a2 < b then (a - b) :: Q5 (a2 - b2) b2 I'
        else Q5 (a - b + (a2 - b2)) b2 I')
      rw [if_neg hgap, add_comm]

theorem Q20 (j : ℕ) :
    srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧ 2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  have h1 := Nat.sqrt_le' (8 * j + 1)
  have h2 := Nat.lt_succ_sqrt' (8 * j + 1)
  generalize Nat.sqrt (8 * j + 1) = s at h1 h2
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at h2
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, r = (s - 1) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have a1 : 2 * r + 1 ≤ s := by omega
  have a2 : s + 1 ≤ 2 * r + 3 := by omega
  have b1 := Nat.mul_le_mul a1 a1
  have b2 := Nat.mul_le_mul a2 a2
  simp only [Nat.succ_eq_add_one] at h2
  constructor <;> nlinarith

theorem Q46 (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨h1, h2⟩ := Q20 j
  constructor
  · intro h
    have := Nat.mul_le_mul h (Nat.succ_le_succ h)
    simp only [Nat.succ_eq_add_one] at this
    linarith
  · intro h
    by_contra hc
    have hc' : srsRowLen j + 1 ≤ i := by omega
    have := Nat.mul_le_mul hc' (Nat.succ_le_succ hc')
    simp only [Nat.succ_eq_add_one] at this
    linarith

/-- Position `q` (counted from the centre) lies in one of the legs `k, k+1, ...`. -/
theorem Q17 (n k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    q ≤ srsLegTail n k ↔ k * (k + 2 * q - 1) ≤ 2 * n := by
  unfold srsLegTail
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have e1 : c + 1 + 2 * (p + 1) - 1 = c + 2 * p + 2 := by omega
  rw [e1]
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self (c + 1)
  have hL : (c + 1) * (c + 2 * p + 2) = (c + 1) * (c + 1 + 1) + 2 * (p * (c + 1)) := by ring
  by_cases h : 1 ≤ c + 1 ∧ (c + 1) * (c + 1 + 1) ≤ 2 * n
  · rw [if_pos h, Nat.le_div_iff_mul_le (by omega : 0 < 2 * (c + 1))]
    have hP : (p + 1) * (2 * (c + 1)) = 2 * (p * (c + 1)) + 2 * (c + 1) := by ring
    rw [hP, hL]
    have h2 := h.2
    generalize (c + 1) * (c + 1 + 1) = R at ht h2 ⊢
    generalize p * (c + 1) = M
    omega
  · rw [if_neg h]
    constructor
    · intro h0
      omega
    · intro h0
      exfalso
      apply h
      refine ⟨by omega, ?_⟩
      rw [hL] at h0
      omega

theorem Q7 (n k : ℕ) (hk : 1 ≤ k) : srsLegTail n (k + 1) ≤ srsLegTail n k := by
  rcases Nat.eq_zero_or_pos (srsLegTail n (k + 1)) with h | h
  · omega
  · have h1 := (Q17 n (k + 1) _ (by omega) h).mp le_rfl
    apply (Q17 n k _ hk h).mpr
    refine le_trans ?_ h1
    exact Nat.mul_le_mul (by omega) (by omega)

theorem Q7' (n lo : ℕ) (hlo : 1 ≤ lo) (m : ℕ) (h : lo ≤ m) :
    srsLegTail n m ≤ srsLegTail n lo := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact le_trans (Q7 n m (by omega)) ih

theorem Q21 (x y : ℕ) (h : ∀ q, 1 ≤ q → (q ≤ x ↔ q ≤ y)) : x = y := by
  apply Nat.le_antisymm
  · rcases Nat.eq_zero_or_pos x with h0 | h0
    · omega
    · exact (h x h0).mp le_rfl
  · rcases Nat.eq_zero_or_pos y with h0 | h0
    · omega
    · exact (h y h0).mpr le_rfl

theorem Q30 (n k : ℕ) (h : 2 * n < k * (k + 1)) : srsLegTail n k = 0 := by
  unfold srsLegTail
  rw [if_neg (by omega)]

/-- Every part is at least `B` as soon as every positive run of the list has at least `B` entries
(`c` entries of the current run, with sum `acc`, have already been read). -/

theorem Q31 (f : ℕ → ℕ) (g : ℕ → ℤ) (r : ℕ) :
    (((List.range r).map fun idx => List.replicate (f (idx + 1)) (g (idx + 1))).flatten).length =
      ∑ i ∈ Finset.range r, f (i + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
      Finset.sum_range_succ]
    simp

/-- Entry `t` of a list of blocks lies in block `j + 1` when `t` is between the partial sums. -/
theorem Q47 (f : ℕ → ℕ) (g : ℕ → ℤ) : ∀ r j t : ℕ, j < r →
    ∑ i ∈ Finset.range j, f (i + 1) ≤ t → t < ∑ i ∈ Finset.range (j + 1), f (i + 1) →
    (((List.range r).map fun idx => List.replicate (f (idx + 1)) (g (idx + 1))).flatten).getD t 0 =
      g (j + 1) := by
  intro r
  induction r with
  | zero => intro j t hj; omega
  | succ r ih =>
    intro j t hj h1 h2
    rw [List.range_succ, List.map_append, List.flatten_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hlen := Q31 f g r
    by_cases hjr : j < r
    · have hmono : ∑ i ∈ Finset.range (j + 1), f (i + 1) ≤ ∑ i ∈ Finset.range r, f (i + 1) :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
      rw [List.getD_append _ _ _ _ (by rw [hlen]; omega)]
      exact ih j t hjr h1 h2
    · have hjr' : j = r := by omega
      subst hjr'
      rw [Finset.sum_range_succ] at h2
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; exact h1), hlen]
      exact List.getD_replicate _ (by omega)

/-- For `n = 2^s m` with `m` odd, the width of leg `j` is the number of divisors `d` of `m` with
`d ≤ j < 2^(s+1) d`. -/
theorem Q48 (s m j : ℕ) (hm : m % 2 = 1) (hj : j ≤ 2 ^ s * m) :
    srsLegWidth (2 ^ s * m) j =
      ((m.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (s + 1) * d)).card : ℤ) := by
  unfold srsLegWidth
  have h : ∀ i : ℕ, (if i % 2 = 1 then a237048 (2 ^ s * m) i else -a237048 (2 ^ s * m) i) =
      (if i % 2 = 1 ∧ i ∣ 2 ^ s * m then (1 : ℤ) else 0) -
        (if i % 2 = 0 ∧ i ∣ (2 ^ s * m - i / 2) then 1 else 0) := by
    intro i
    unfold a237048
    by_cases h1 : i % 2 = 1
    · have h0 : ¬ (i % 2 = 0) := by omega
      simp [h1, h0]
    · have h0 : i % 2 = 0 := by omega
      simp [h1, h0]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hp : 0 < 2 ^ s := by positivity
  have hM : 2 ^ (s + 1) = 2 * 2 ^ s := by
    rw [pow_succ]
    ring
  have hodd : ∀ i c : ℕ, m = i * c → i % 2 = 1 := by
    intro i c hc
    by_contra ho
    have h0 : i % 2 = 0 := by omega
    rw [hc, Nat.mul_mod, h0] at hm
    simp at hm
  have c1 : (Finset.Icc 1 j).filter (fun i => i % 2 = 1 ∧ i ∣ 2 ^ s * m) =
      m.divisors.filter (fun d => d ≤ j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, h2⟩, h3, h4⟩
      have hc : Nat.Coprime i 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      exact ⟨⟨(Nat.Coprime.pow_right s hc).dvd_of_dvd_mul_left h4, by omega⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h3⟩
      obtain ⟨c, hc⟩ := h1
      refine ⟨⟨?_, h3⟩, hodd i c hc, Dvd.dvd.mul_left ⟨c, hc⟩ (2 ^ s)⟩
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        omega
      · exact h0
  have c2 : (Finset.Icc 1 j).filter (fun i => i % 2 = 0 ∧ i ∣ (2 ^ s * m - i / 2)) =
      (m.divisors.filter (fun d => 2 ^ (s + 1) * d ≤ j)).image (fun d => 2 ^ (s + 1) * d) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by omega⟩
      rw [show 2 * h / 2 = h from by omega] at h4
      obtain ⟨t, ht⟩ := h4
      have e : 2 ^ s * m = 2 * h * t + h := by omega
      have e2 : h * (2 * t + 1) = 2 ^ s * m := by
        rw [e]
        ring
      have hcop : Nat.Coprime (2 ^ s) (2 * t + 1) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      obtain ⟨d, rfl⟩ : 2 ^ s ∣ h := hcop.dvd_of_dvd_mul_right ⟨m, e2⟩
      have e3 : 2 ^ s * (d * (2 * t + 1)) = 2 ^ s * m := by
        rw [← e2]
        ring
      have e4 : d * (2 * t + 1) = m := Nat.eq_of_mul_eq_mul_left hp e3
      refine ⟨d, ⟨⟨⟨2 * t + 1, e4.symm⟩, by omega⟩, ?_⟩, ?_⟩
      · rw [hM]
        have : 2 * 2 ^ s * d = 2 * (2 ^ s * d) := by ring
        omega
      · rw [hM]
        ring
    · rintro ⟨d, ⟨⟨⟨c, hc⟩, _⟩, h3⟩, rfl⟩
      have hc1 : c % 2 = 1 := hodd c d (by rw [hc]; ring)
      have hd1 : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · subst h0
          omega
        · exact h0
      have e : 2 ^ (s + 1) * d = 2 * (2 ^ s * d) := by
        rw [hM]
        ring
      have hpd : 1 ≤ 2 ^ s * d := Nat.mul_pos hp hd1
      refine ⟨⟨by omega, h3⟩, by omega, ?_⟩
      obtain ⟨u, hu⟩ : ∃ u, c = 2 * u + 1 := ⟨c / 2, by omega⟩
      rw [e, show 2 * (2 ^ s * d) / 2 = 2 ^ s * d from by omega]
      refine ⟨u, ?_⟩
      apply Nat.sub_eq_of_eq_add
      rw [hc, hu]
      ring
  have hinj : Function.Injective (fun d : ℕ => 2 ^ (s + 1) * d) := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left (by positivity) hab
  rw [c1, c2, Finset.card_image_of_injective _ hinj]
  have hMd : ∀ d : ℕ, d ≤ 2 ^ (s + 1) * d := fun d => Nat.le_mul_of_pos_left d (by positivity)
  have hs := Finset.card_filter_add_card_filter_not (s := m.divisors.filter (fun d => d ≤ j))
    (fun d => 2 ^ (s + 1) * d ≤ j)
  rw [Finset.filter_filter, Finset.filter_filter] at hs
  have e1 : m.divisors.filter (fun d => d ≤ j ∧ 2 ^ (s + 1) * d ≤ j) =
      m.divisors.filter (fun d => 2 ^ (s + 1) * d ≤ j) := by
    apply Finset.filter_congr
    intro d _
    have := hMd d
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  have e2 : m.divisors.filter (fun d => d ≤ j ∧ ¬ 2 ^ (s + 1) * d ≤ j) =
      m.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (s + 1) * d) := by
    apply Finset.filter_congr
    intro d _
    constructor
    · exact fun h => ⟨h.1, by omega⟩
    · exact fun h => ⟨h.1, by omega⟩
  rw [e1, e2] at hs
  have hs' : ((m.divisors.filter (fun d => d ≤ j)).card : ℤ) =
      ((m.divisors.filter (fun d => 2 ^ (s + 1) * d ≤ j)).card : ℤ) +
        ((m.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (s + 1) * d)).card : ℤ) := by
    exact_mod_cast hs.symm
  linarith

theorem Q22 (n : ℕ) : srsLegTail n 1 = n := by
  apply Q21
  intro q hq
  rw [Q17 _ _ _ le_rfl hq]
  omega

/-- The tail at a divisor `d` of the odd part. -/
theorem Q32 (s d c : ℕ) (hd : 1 ≤ d) :
    srsLegTail (2 ^ s * (d * c)) d = (2 ^ (s + 1) * c + 1 - d) / 2 := by
  apply Q21
  intro q hq
  rw [Q17 _ _ _ hd hq, show 2 * (2 ^ s * (d * c)) = d * (2 ^ (s + 1) * c) from by
    rw [pow_succ]; ring, Nat.mul_le_mul_left_iff (by omega : 0 < d)]
  omega

/-- The tail at `2^(s+1) d`. -/
theorem Q33 (s d c : ℕ) (hd : 1 ≤ d) :
    srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) = (c + 1 - 2 ^ (s + 1) * d) / 2 := by
  have hpos : 1 ≤ 2 ^ (s + 1) * d := Nat.mul_pos (by positivity) hd
  apply Q21
  intro q hq
  rw [Q17 _ _ _ hpos hq, show 2 * (2 ^ s * (d * c)) = 2 ^ (s + 1) * d * c from by
    rw [pow_succ]; ring, Nat.mul_le_mul_left_iff (by omega : 0 < 2 ^ (s + 1) * d)]
  omega

theorem Q23 (n : ℕ) : ∀ i : ℕ,
    ∑ u ∈ Finset.range i, (srsLegTail n (u + 1) - srsLegTail n (u + 1 + 1)) + srsLegTail n (i + 1) =
      srsLegTail n 1 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have := Q7 n (i + 1) (by omega)
    omega

/-- Every entry of the half list is the width of the leg containing it. -/
theorem Q49 (n t : ℕ) (ht : t < n) :
    ∃ j, 1 ≤ j ∧ j ≤ srsRowLen n ∧ srsLegTail n (j + 1) < n - t ∧ n - t ≤ srsLegTail n j ∧
      (srsWidthsHalf n).getD t 0 = srsLegWidth n j := by
  have hrow := Q20 n
  have h0 : srsLegTail n (srsRowLen n + 1) = 0 := Q30 _ _ hrow.2
  have hex : ∃ j', srsLegTail n (j' + 1) < n - t := ⟨srsRowLen n, by omega⟩
  have hT1 := Q22 n
  have hj0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, zero_add] at this
    omega
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hspec := Nat.find_spec hex
  have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
  have hle := Nat.find_le (h := hex) (show srsLegTail n (srsRowLen n + 1) < n - t by omega)
  rw [hj] at hspec hle
  refine ⟨j + 1, by omega, hle, hspec, by omega, ?_⟩
  have c1 := Q23 n j
  have c2 := Q23 n (j + 1)
  exact Q47 (fun j => srsLegTail n j - srsLegTail n (j + 1))
    (fun j => srsLegWidth n j) (srsRowLen n) j t (by omega) (by omega) (by omega)

theorem Q34 (n : ℕ) : (srsWidthsHalf n).length = n := by
  have hrow := Q20 n
  have h0 : srsLegTail n (srsRowLen n + 1) = 0 := Q30 _ _ hrow.2
  have c := Q23 n (srsRowLen n)
  have hT1 := Q22 n
  have := Q31 (fun j => srsLegTail n j - srsLegTail n (j + 1))
    (fun j => srsLegWidth n j) (srsRowLen n)
  show (((List.range (srsRowLen n)).map fun idx => List.replicate
    (srsLegTail n (idx + 1) - srsLegTail n (idx + 1 + 1)) (srsLegWidth n (idx + 1))).flatten).length = n
  rw [this]
  omega

/-- Number of divisors of the odd part that are "active" at distance `x` from the centre. -/
def Q10 (s m x : ℕ) : ℕ :=
  (m.divisors.filter (fun d => srsLegTail (2 ^ s * m) (2 ^ (s + 1) * d) < x ∧
    x ≤ srsLegTail (2 ^ s * m) d)).card

theorem Q35 (s m t : ℕ) (hm : m % 2 = 1) (ht : t < 2 ^ s * m) :
    (srsWidthsHalf (2 ^ s * m)).getD t 0 = (Q10 s m (2 ^ s * m - t) : ℤ) := by
  obtain ⟨j, hj1, hjr, h1, h2, hv⟩ := Q49 (2 ^ s * m) t ht
  have hjn : j ≤ 2 ^ s * m := by
    have h := (Q46 (2 ^ s * m) j).mp hjr
    by_contra hc
    have := Nat.mul_le_mul (show 2 ^ s * m + 1 ≤ j by omega) (show 2 ≤ j + 1 by omega)
    omega
  rw [hv, Q48 s m j hm hjn]
  unfold Q10
  have hcongr : ∀ d ∈ m.divisors, (d ≤ j ∧ j < 2 ^ (s + 1) * d) ↔
      (srsLegTail (2 ^ s * m) (2 ^ (s + 1) * d) < 2 ^ s * m - t ∧
        2 ^ s * m - t ≤ srsLegTail (2 ^ s * m) d) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hMd1 : 1 ≤ 2 ^ (s + 1) * d := Nat.mul_pos (by positivity) hd1
    constructor
    · rintro ⟨a1, a2⟩
      have b1 := Q7' (2 ^ s * m) d hd1 j a1
      have b2 := Q7' (2 ^ s * m) (j + 1) (by omega) (2 ^ (s + 1) * d) (by omega)
      exact ⟨by omega, by omega⟩
    · rintro ⟨a1, a2⟩
      constructor
      · by_contra hc
        have := Q7' (2 ^ s * m) (j + 1) (by omega) d (by omega)
        omega
      · by_contra hc
        have := Q7' (2 ^ s * m) (2 ^ (s + 1) * d) hMd1 j (by omega)
        omega
  rw [Finset.filter_congr hcongr]

theorem Q50 (l : List ℤ) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by
  cases l <;> simp

theorem Q51 (s m x : ℕ) (h : 0 < Q10 s m x) : x ≤ 2 ^ s * m := by
  unfold Q10 at h
  rw [Finset.card_pos] at h
  obtain ⟨d, hd⟩ := h
  rw [Finset.mem_filter] at hd
  have := Q7' (2 ^ s * m) 1 le_rfl d (Nat.pos_of_mem_divisors hd.1)
  rw [Q22] at this
  omega

/-- Every entry of the full list, in terms of its distance from the centre. -/
theorem Q52 (s m t : ℕ) (hm : m % 2 = 1) :
    (srsWidthsFull (2 ^ s * m)).getD t 0 =
      (Q10 s m (if t < 2 ^ s * m then 2 ^ s * m - t else t + 2 - 2 ^ s * m) : ℤ) := by
  have hlen := Q34 (2 ^ s * m)
  show (srsWidthsHalf (2 ^ s * m) ++ (srsWidthsHalf (2 ^ s * m)).reverse.tail).getD t 0 = _
  by_cases ht : t < 2 ^ s * m
  · rw [if_pos ht, List.getD_append _ _ _ _ (by rw [hlen]; exact ht)]
    exact Q35 s m t hm ht
  · rw [if_neg ht, List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, Q50]
    by_cases h2 : t - 2 ^ s * m + 1 < 2 ^ s * m
    · rw [List.getD_reverse _ (by rw [hlen]; exact h2), hlen,
        Q35 s m _ hm (by omega)]
      rw [show 2 ^ s * m - (2 ^ s * m - 1 - (t - 2 ^ s * m + 1)) = t + 2 - 2 ^ s * m from by omega]
    · rw [List.getD_eq_default _ _ (by rw [List.length_reverse, hlen]; omega)]
      have hz : Q10 s m (t + 2 - 2 ^ s * m) = 0 := by
        by_contra hne
        have := Q51 s m _ (Nat.pos_of_ne_zero hne)
        omega
      rw [hz]
      rfl

theorem Q24 (n d : ℕ) (hn : 1 ≤ n) : d ∈ Q6 n ↔ 1 ≤ d ∧ d ∣ n := by
  unfold Q6
  rw [List.mem_filter, List.mem_range]
  simp only [decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) h.2), h⟩

theorem Q36 (n : ℕ) : (Q6 n).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem Q53 (n : ℕ) : (Q6 n).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem Q54 (n : ℕ) (hn : 1 ≤ n) : (Q6 n).toFinset = n.divisors := by
  ext d
  rw [List.mem_toFinset, Q24 n d hn, Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.2, by omega⟩
  · exact fun h => ⟨Nat.pos_of_dvd_of_pos h.1 (by omega), h.1⟩

theorem Q37 (iv : ℕ → ℤ × ℤ) (z : ℤ) : ∀ ds : List ℕ, ds.Nodup →
    Q1 (ds.map iv) z =
      ((ds.toFinset.filter (fun d => (iv d).1 < z ∧ z ≤ (iv d).2)).card : ℤ)
  | [], _ => by simp [Q1]
  | d :: ds, h => by
    rw [List.nodup_cons] at h
    show (if (iv d).1 < z ∧ z ≤ (iv d).2 then 1 else 0) + Q1 (ds.map iv) z = _
    rw [Q37 iv z ds h.2, List.toFinset_cons, Finset.filter_insert]
    by_cases hc : (iv d).1 < z ∧ z ≤ (iv d).2
    · rw [if_pos hc, if_pos hc, Finset.card_insert_of_notMem (fun hm =>
        h.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1))]
      push_cast
      ring
    · rw [if_neg hc, if_neg hc]
      ring

/-- Right end of the interval of the divisor `d` (signed distance from the centre). -/
def Q3 (s m d : ℕ) : ℤ := (((2 ^ (s + 1) * (m / d) : ℕ) : ℤ) + 1 - (d : ℤ)) / 2

/-- Left end (exclusive) of the interval of the divisor `d`. -/
def Q4 (s m d : ℕ) : ℤ := (((m / d : ℕ) : ℤ) + 1 - ((2 ^ (s + 1) * d : ℕ) : ℤ)) / 2

theorem Q12 (d c : ℕ) (h : (d * c) % 2 = 1) : d % 2 = 1 ∧ c % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one d with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one c with h2 | h2 <;>
    simp [Nat.mul_mod, h1, h2] at h ⊢

theorem Q8 (s x : ℕ) : (2 ^ (s + 1) * x) % 2 = 0 := by
  rw [pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ s), Nat.mul_assoc]
  omega

/-- Arithmetic of the intervals of two divisors `d < d'` of the odd number `m`. -/
theorem Q55 (s d c d' c' : ℕ) (hm : (d * c) % 2 = 1) (he : d * c = d' * c') (h : d < d')
    (hd1 : 1 ≤ d) :
    Q3 s (d * c) d' < Q3 s (d * c) d ∧
      Q4 s (d * c) d' < Q4 s (d * c) d ∧
      (Q3 s (d * c) d' < Q4 s (d * c) d ↔ 2 ^ (s + 1) * d < d') := by
  have hp := Q12 d c hm
  have hp' := Q12 d' c' (by rw [← he]; exact hm)
  have hc'1 : 1 ≤ c' := by
    rcases Nat.eq_zero_or_pos c' with h0 | h0
    · rw [h0] at hp'
      omega
    · exact h0
  have hcc : c' < c := by
    by_contra hc
    have h1 : d * c ≤ d * c' := Nat.mul_le_mul_left d (by omega)
    have h2 : d * c' < d' * c' := Nat.mul_lt_mul_of_pos_right h hc'1
    omega
  have hM : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  have e1 : (d * c) / d = c := Nat.mul_div_cancel_left c hd1
  have e2 : (d * c) / d' = c' := by rw [he]; exact Nat.mul_div_cancel_left c' (by omega)
  have m1 : 2 ^ (s + 1) * (c' + 1) ≤ 2 ^ (s + 1) * c := Nat.mul_le_mul_left _ hcc
  have m2 : 2 ^ (s + 1) * (d + 1) ≤ 2 ^ (s + 1) * d' := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add, Nat.mul_one] at m1 m2
  have v1 := Q8 s c
  have v2 := Q8 s c'
  have v3 := Q8 s d
  have v4 := Q8 s d'
  unfold Q3 Q4
  rw [e1, e2]
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro hlt
    by_contra hge
    have h3 : c * d ≤ c' * (2 ^ (s + 1) * d) := by
      calc c * d = d' * c' := by rw [← he]; ring
        _ ≤ (2 ^ (s + 1) * d) * c' := Nat.mul_le_mul_right c' (by omega)
        _ = c' * (2 ^ (s + 1) * d) := by ring
    have h4 : c ≤ 2 ^ (s + 1) * c' := by
      apply Nat.le_of_mul_le_mul_right (c := d) _ hd1
      calc c * d ≤ c' * (2 ^ (s + 1) * d) := h3
        _ = 2 ^ (s + 1) * c' * d := by ring
    omega
  · intro hlt
    have h3 : 2 ^ (s + 1) * c' * d < c * d := by
      calc 2 ^ (s + 1) * c' * d = c' * (2 ^ (s + 1) * d) := by ring
        _ < c' * d' := Nat.mul_lt_mul_of_pos_left hlt hc'1
        _ = c * d := by rw [Nat.mul_comm c d, he]; ring
    have h4 : 2 ^ (s + 1) * c' < c := Nat.lt_of_mul_lt_mul_right h3
    omega

theorem Q56 (s d c : ℕ) (hm : (d * c) % 2 = 1) (hd1 : 1 ≤ d) :
    Q4 s (d * c) d < Q3 s (d * c) d ∧
      2 * (Q3 s (d * c) d - Q4 s (d * c) d) =
        ((2 : ℤ) ^ (s + 1) - 1) * ((d : ℤ) + ((d * c / d : ℕ) : ℤ)) := by
  have hp := Q12 d c hm
  have hc1 : 1 ≤ c := by omega
  have hM : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  have e1 : (d * c) / d = c := Nat.mul_div_cancel_left c hd1
  have m1 : 2 * c ≤ 2 ^ (s + 1) * c := Nat.mul_le_mul_right c hM
  have m2 : 2 * d ≤ 2 ^ (s + 1) * d := Nat.mul_le_mul_right d hM
  have v1 := Q8 s c
  have v3 := Q8 s d
  unfold Q3 Q4
  rw [e1]
  constructor
  · omega
  · have hA : (((2 ^ (s + 1) * c : ℕ) : ℤ) + 1 - (d : ℤ)) / 2 * 2 = ((2 ^ (s + 1) * c : ℕ) : ℤ) + 1 - d := by
      omega
    have hB : (((c : ℕ) : ℤ) + 1 - ((2 ^ (s + 1) * d : ℕ) : ℤ)) / 2 * 2 = (c : ℤ) + 1 - ((2 ^ (s + 1) * d : ℕ) : ℤ) := by
      omega
    push_cast at hA hB ⊢
    linear_combination hA - hB

/-- The interval of the divisor `d` of the odd part. -/
def Q13 (s m d : ℕ) : ℤ × ℤ := (Q4 s m d, Q3 s m d)

theorem Q57 (s d c x : ℕ) (hd1 : 1 ≤ d) (hx : 1 ≤ x) (z : ℤ) (hz : z = x) :
    (srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) < x ∧ x ≤ srsLegTail (2 ^ s * (d * c)) d) ↔
      (Q4 s (d * c) d < z ∧ z ≤ Q3 s (d * c) d) := by
  rw [Q33 s d c hd1, Q32 s d c hd1]
  unfold Q3 Q4
  rw [Nat.mul_div_cancel_left c hd1]
  omega

theorem Q38 (s d c x : ℕ) (hm : (d * c) % 2 = 1) (hx : 1 ≤ x) (z : ℤ) (hz : z = 2 - x) :
    (srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) < x ∧ x ≤ srsLegTail (2 ^ s * (d * c)) d) ↔
      (Q4 s (d * c) c < z ∧ z ≤ Q3 s (d * c) c) := by
  have hp := Q12 d c hm
  have hd1 : 1 ≤ d := by omega
  have hc1 : 1 ≤ c := by omega
  have v1 := Q8 s c
  have v3 := Q8 s d
  rw [Q33 s d c hd1, Q32 s d c hd1]
  unfold Q3 Q4
  rw [Nat.mul_div_cancel d hc1]
  omega

/-- Every entry of the full list is the coverage of the intervals at its signed position. -/
theorem Q58 (s m t : ℕ) (hm : m % 2 = 1) :
    (srsWidthsFull (2 ^ s * m)).getD t 0 =
      Q1 ((Q6 m).map (Q13 s m)) (((2 ^ s * m : ℕ) : ℤ) - t) := by
  have hm1 : 1 ≤ m := by omega
  rw [Q52 s m t hm, Q37 _ _ _ (Q53 m),
    Q54 m hm1]
  unfold Q10
  congr 1
  by_cases ht : t < 2 ^ s * m
  · rw [if_pos ht]
    congr 1
    apply Finset.filter_congr
    intro d hd
    obtain ⟨c, rfl⟩ := (Nat.mem_divisors.mp hd).1
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    exact Q57 s d c _ hd1 (by omega) _ (by push_cast [Nat.cast_sub ht.le]; ring)
  · rw [if_neg ht]
    apply Finset.card_nbij' (fun d => m / d) (fun d => m / d)
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd ⊢
      obtain ⟨c, rfl⟩ := (Nat.mem_divisors.mp hd.1).1
      have hp := Q12 d c hm
      beta_reduce
      rw [Nat.mul_div_cancel_left c (by omega)]
      exact ⟨Nat.mem_divisors.mpr ⟨Dvd.intro_left d rfl, by omega⟩,
        (Q38 s d c _ hm (by omega) _ (by omega)).mp hd.2⟩
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
      obtain ⟨f, hf⟩ := (Nat.mem_divisors.mp he.1).1
      rw [Nat.mul_comm] at hf
      subst hf
      have hp := Q12 f e hm
      beta_reduce
      rw [Nat.mul_div_cancel f (by omega)]
      exact ⟨Nat.mem_divisors.mpr ⟨Dvd.intro e rfl, by omega⟩,
        (Q38 s f e _ hm (by omega) _ (by omega)).mpr he.2⟩
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd
      exact Nat.div_div_self (Nat.mem_divisors.mp hd.1).1 (by omega)
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd
      exact Nat.div_div_self (Nat.mem_divisors.mp hd.1).1 (by omega)

theorem Q59 (s m : ℕ) (hm : m % 2 = 1) :
    srsWidthsFull (2 ^ s * m) = Q9 ((Q6 m).map (Q13 s m))
      ((2 ^ s * m : ℕ) : ℤ) (2 * (2 ^ s * m) - 1) := by
  have hlen := Q34 (2 ^ s * m)
  have hk : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) (by omega)
  apply List.ext_getElem
  · show (srsWidthsHalf (2 ^ s * m) ++ (srsWidthsHalf (2 ^ s * m)).reverse.tail).length = _
    unfold Q9
    rw [List.length_append, List.length_tail, List.length_reverse, hlen, List.length_map,
      List.length_range]
    omega
  · intro i h1 h2
    rw [← List.getD_eq_getElem _ 0 h1, Q58 s m i hm]
    simp only [Q9, List.getElem_map, List.getElem_range]

/-- Cluster sums of a list of naturals scanned with a gap relation. -/
def Q14 (R : ℕ → ℕ → Bool) (g : ℕ → ℤ) : ℤ → ℕ → List ℕ → List ℤ
  | acc, _, [] => [acc]
  | acc, last, y :: ys => if R last y then acc :: Q14 R g (g y) y ys
      else Q14 R g (acc + g y) y ys

theorem Q60 (iv : ℕ → ℤ × ℤ) (R : ℕ → ℕ → Bool) (P : ℕ → Prop)
    (H : ∀ x y, P x → P y → x < y → ((iv y).2 < (iv x).1 ↔ R x y = true)) :
    ∀ (ys : List ℕ) (acc : ℤ) (last : ℕ), (last :: ys).Pairwise (· < ·) →
      (∀ x ∈ last :: ys, P x) →
      Q5 acc (iv last).1 (ys.map iv) =
        Q14 R (fun y => (iv y).2 - (iv y).1) acc last ys := by
  intro ys
  induction ys with
  | nil => intro acc last _ _; rfl
  | cons y ys ih =>
    intro acc last hpw hP
    have hly : last < y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    have hpw' := (List.pairwise_cons.mp hpw).2
    have hP' : ∀ x ∈ y :: ys, P x := fun x hx => hP x (List.mem_cons_of_mem _ hx)
    have hiff := H last y (hP last List.mem_cons_self) (hP' y List.mem_cons_self) hly
    show (if (iv y).2 < (iv last).1 then acc :: Q5 ((iv y).2 - (iv y).1) (iv y).1 (ys.map iv)
        else Q5 (acc + ((iv y).2 - (iv y).1)) (iv y).1 (ys.map iv)) =
      (if R last y then acc :: Q14 R (fun y => (iv y).2 - (iv y).1) ((iv y).2 - (iv y).1) y ys
        else Q14 R (fun y => (iv y).2 - (iv y).1) (acc + ((iv y).2 - (iv y).1)) y ys)
    by_cases hr : R last y = true
    · rw [if_pos (hiff.mpr hr), if_pos hr, ih _ _ hpw' hP']
    · rw [if_neg (fun h => hr (hiff.mp h)), if_neg hr, ih _ _ hpw' hP']

theorem Q61 (iv : ℕ → ℤ × ℤ) (P : ℕ → Prop)
    (Hm : ∀ x y, P x → P y → x < y → (iv y).2 < (iv x).2 ∧ (iv y).1 < (iv x).1)
    (Hp : ∀ x, P x → (iv x).1 < (iv x).2) :
    ∀ (ys : List ℕ) (last : ℕ), (last :: ys).Pairwise (· < ·) → (∀ x ∈ last :: ys, P x) →
      Q18 ((last :: ys).map iv) := by
  intro ys
  induction ys with
  | nil =>
    intro last _ hP
    exact Hp last (hP last List.mem_cons_self)
  | cons y ys ih =>
    intro last hpw hP
    have hly : last < y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    have hP' : ∀ x ∈ y :: ys, P x := fun x hx => hP x (List.mem_cons_of_mem _ hx)
    have hm := Hm last y (hP last List.mem_cons_self) (hP' y List.mem_cons_self) hly
    exact ⟨Hp last (hP last List.mem_cons_self), hm.1, hm.2,
      ih y (List.pairwise_cons.mp hpw).2 hP'⟩

theorem Q39 (s m d d' : ℕ) (hm : m % 2 = 1) (hd : d ∣ m) (hd' : d' ∣ m) (h : d < d')
    (hd1 : 1 ≤ d) :
    Q3 s m d' < Q3 s m d ∧
      Q4 s m d' < Q4 s m d ∧
      (Q3 s m d' < Q4 s m d ↔ 2 ^ (s + 1) * d < d') := by
  obtain ⟨c, rfl⟩ := hd
  obtain ⟨c', hc'⟩ := hd'
  exact Q55 s d c d' c' hm hc' h hd1

theorem Q62 (s m d : ℕ) (hm : m % 2 = 1) (hd : d ∣ m) (hd1 : 1 ≤ d) :
    Q4 s m d < Q3 s m d ∧
      2 * (Q3 s m d - Q4 s m d) =
        ((2 : ℤ) ^ (s + 1) - 1) * ((d : ℤ) + ((m / d : ℕ) : ℤ)) := by
  obtain ⟨c, rfl⟩ := hd
  exact Q56 s d c hm hd1

/-- The parts of `SRS(2^s m)`: cluster sums over the sorted divisors of the odd part. -/
theorem Q63 (s m : ℕ) (hm : m % 2 = 1) (ds : List ℕ) (hD : Q6 m = 1 :: ds) :
    Q2 0 (srsWidthsFull (2 ^ s * m)) = Q14 (fun x y => decide (2 ^ (s + 1) * x < y))
      (fun d => Q3 s m d - Q4 s m d)
      (Q3 s m 1 - Q4 s m 1) 1 ds := by
  have hm1 : 1 ≤ m := by omega
  have hpw := Q36 m
  have hmem : ∀ x ∈ (1 :: ds), 1 ≤ x ∧ x ∣ m := fun x hx => by
    rw [← hD] at hx
    exact (Q24 m x hm1).mp hx
  rw [hD] at hpw
  have hA1 : Q3 s m 1 = ((2 ^ s * m : ℕ) : ℤ) := by
    unfold Q3
    have e : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
      rw [pow_succ]
      ring
    rw [Nat.div_one, e]
    omega
  have hval := Q61 (Q13 s m) (fun x => 1 ≤ x ∧ x ∣ m)
    (fun x y hx hy hxy => by
      have := Q39 s m x y hm hx.2 hy.2 hxy hx.1
      exact ⟨this.1, this.2.1⟩)
    (fun x hx => (Q62 s m x hm hx.2 hx.1).1) ds 1 hpw hmem
  have hcl := Q60 (Q13 s m) (fun x y => decide (2 ^ (s + 1) * x < y))
    (fun x => 1 ≤ x ∧ x ∣ m)
    (fun x y hx hy hxy => by
      have := (Q39 s m x y hm hx.2 hy.2 hxy hx.1).2.2
      rw [decide_eq_true_eq]
      exact this) ds (Q3 s m 1 - Q4 s m 1) 1 hpw hmem
  show Q2 0 (srsWidthsFull (2 ^ s * m)) = _
  rw [Q59 s m hm, hD, List.map_cons, ← hA1]
  have hat := Q45 (ds.map (Q13 s m)) (Q4 s m 1)
    (Q3 s m 1) (2 * (2 ^ s * m) - 1) hval (fun q hq => by
      have hq' : q ∈ (1 :: ds).map (Q13 s m) := hq
      rw [List.mem_map] at hq'
      obtain ⟨d, hd, rfl⟩ := hq'
      have hdm := hmem d hd
      have hle : 2 ^ (s + 1) * d ≤ 2 ^ (s + 1) * m :=
        Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hdm.2)
      have e : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
        rw [pow_succ]
        ring
      rw [hA1]
      show ((2 ^ s * m : ℕ) : ℤ) - Q4 s m d ≤ _
      unfold Q4
      have hk : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) (by omega)
      have hc1 : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdm.2) hdm.1
      omega)
  exact hat.trans hcl


theorem Q25 : ∀ (l : List ℤ) (acc : ℤ), posRunSumsAux acc l = Q2 acc l
  | [], _ => rfl
  | x :: xs, acc => by
    show (if 0 < x then posRunSumsAux (acc + x) xs
        else (if 0 < acc then [acc] else []) ++ posRunSumsAux 0 xs) =
      (if 0 < x then Q2 (acc + x) xs
        else (if 0 < acc then [acc] else []) ++ Q2 0 xs)
    rw [Q25 xs, Q25 xs]

/-- The divisors of the counterexample `265727 = 7^2 * 11 * 17 * 29`. -/
theorem Q40 (d : ℕ) (h : d ∣ 265727) :
    d ∈ [1, 7, 11, 17, 29, 49, 77, 119, 187, 203, 319, 493, 539, 833, 1309, 1421, 2233, 3451,
      5423, 9163, 15631, 24157, 37961, 265727] := by
  have h' : d ∣ 7 ^ 2 * (11 * (17 * 29)) := h
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp h'
  obtain ⟨c, e, hc, he, rfl⟩ := Nat.dvd_mul.mp hb
  obtain ⟨f, g, hf, hg, rfl⟩ := Nat.dvd_mul.mp he
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp ha
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp hc with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hf with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 29)).mp hg with rfl | rfl <;>
    interval_cases i <;> decide

theorem Q64 : Q6 265727 =
    [1, 7, 11, 17, 29, 49, 77, 119, 187, 203, 319, 493, 539, 833, 1309, 1421, 2233, 3451,
      5423, 9163, 15631, 24157, 37961, 265727] := by
  have hb : ∀ d ∈ [1, 7, 11, 17, 29, 49, 77, 119, 187, 203, 319, 493, 539, 833, 1309, 1421, 2233,
      3451, 5423, 9163, 15631, 24157, 37961, 265727], 1 ≤ d ∧ d ∣ 265727 := by decide
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·)) (Q36 _) (by decide)
  intro d
  rw [Q24 _ d (by norm_num)]
  exact ⟨fun h => Q40 d h.2, hb d⟩

theorem Q65 : srsPartsList 265727 = [132864, 103632, 132864] := by
  have h : Q2 0 (srsWidthsFull 265727) = _ :=
    Q63 0 265727 (by norm_num) _ Q64
  show posRunSumsAux 0 (srsWidthsFull 265727) = _
  rw [Q25, h]
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a389238.main) := by
  intro h
  have hp := Q65
  obtain ⟨-, p, q, hp1, -, hpq, hq2, hk⟩ := h 265727 (by norm_num) ⟨132863, by norm_num⟩
    (by rw [hp]; rfl) (by rw [hp]; decide)
  have hd := Q40 p ⟨q, hk⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | omega | exact absurd hp1 (by norm_num)
