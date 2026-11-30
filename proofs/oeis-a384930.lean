import OMAStatements.S_oeis_a384930
import Mathlib

open OMA.S_oeis_a384930

/-- Add `x` to the first entry. -/
def OMA.a384930_bump (x : ℤ) : List ℤ → List ℤ
  | [] => []
  | y :: ys => (y + x) :: ys

theorem OMA.a384930_shift : ∀ (R : List ℤ) (acc x : ℤ), 0 < acc → 0 ≤ x →
    posRunSumsAux (acc + x) R = OMA.a384930_bump x (posRunSumsAux acc R)
  | [], acc, x, h, hx => by
    show (if 0 < acc + x then [acc + x] else []) = OMA.a384930_bump x (if 0 < acc then [acc] else [])
    rw [if_pos (by omega), if_pos h]
    rfl
  | r :: R, acc, x, h, hx => by
    show (if 0 < r then posRunSumsAux (acc + x + r) R
        else (if 0 < acc + x then [acc + x] else []) ++ posRunSumsAux 0 R) =
      OMA.a384930_bump x (if 0 < r then posRunSumsAux (acc + r) R
        else (if 0 < acc then [acc] else []) ++ posRunSumsAux 0 R)
    by_cases hr : 0 < r
    · rw [if_pos hr, if_pos hr, show acc + x + r = acc + r + x from by ring]
      exact OMA.a384930_shift R (acc + r) x (by omega) hx
    · rw [if_neg hr, if_neg hr, if_pos (by omega), if_pos h]
      rfl

theorem OMA.a384930_seg (f : ℕ → ℤ) (p r : ℕ) :
    (List.range (p + r)).map f = (List.range p).map f ++ (List.range r).map (fun t => f (p + t)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

/-- A positive prefix is absorbed into the accumulator. -/
theorem OMA.a384930_P : ∀ (p : ℕ) (f : ℕ → ℤ) (acc : ℤ) (R : List ℤ), (∀ t, t < p → 0 < f t) →
    posRunSumsAux acc ((List.range p).map f ++ R) =
      posRunSumsAux (acc + ∑ t ∈ Finset.range p, f t) R := by
  intro p
  induction p with
  | zero => intro f acc R _; simp
  | succ p ih =>
    intro f acc R h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    show (if 0 < f 0 then posRunSumsAux (acc + f 0) ((List.range p).map (f ∘ Nat.succ) ++ R)
      else _) = _
    rw [if_pos (h 0 (by omega)), ih (f ∘ Nat.succ) (acc + f 0) R (fun t ht => h (t + 1) (by omega)),
      Finset.sum_range_succ']
    congr 1
    simp only [Function.comp, Nat.succ_eq_add_one]
    ring

/-- A non-positive prefix is skipped. -/
theorem OMA.a384930_Z : ∀ (p : ℕ) (f : ℕ → ℤ) (R : List ℤ), (∀ t, t < p → f t ≤ 0) →
    posRunSumsAux 0 ((List.range p).map f ++ R) = posRunSumsAux 0 R := by
  intro p
  induction p with
  | zero => intro f R _; simp
  | succ p ih =>
    intro f R h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    show (if 0 < f 0 then _ else (if (0 : ℤ) < 0 then [0] else []) ++
      posRunSumsAux 0 ((List.range p).map (f ∘ Nat.succ) ++ R)) = _
    rw [if_neg (by have := h 0 (by omega); omega), if_neg (by norm_num), List.nil_append]
    exact ih (f ∘ Nat.succ) R (fun t ht => h (t + 1) (by omega))

/-- A non-empty non-positive block closes the current part. -/
theorem OMA.a384930_Zacc (p : ℕ) (f : ℕ → ℤ) (acc : ℤ) (R : List ℤ) (hacc : 0 < acc)
    (h : ∀ t, t < p + 1 → f t ≤ 0) :
    posRunSumsAux acc ((List.range (p + 1)).map f ++ R) = acc :: posRunSumsAux 0 R := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
  show (if 0 < f 0 then _ else (if 0 < acc then [acc] else []) ++
    posRunSumsAux 0 ((List.range p).map (f ∘ Nat.succ) ++ R)) = _
  rw [if_neg (by have := h 0 (by omega); omega), if_pos hacc,
    OMA.a384930_Z p (f ∘ Nat.succ) R (fun t ht => h (t + 1) (by omega))]
  rfl

theorem OMA.a384930_Zend (r : ℕ) (f : ℕ → ℤ) (acc : ℤ) (hacc : 0 < acc) (h : ∀ t, t < r → f t ≤ 0) :
    posRunSumsAux acc ((List.range r).map f) = [acc] := by
  cases r with
  | zero =>
    show (if 0 < acc then [acc] else []) = [acc]
    rw [if_pos hacc]
  | succ r =>
    have := OMA.a384930_Zacc r f acc [] hacc h
    rw [List.append_nil] at this
    rw [this]
    rfl

/-- Number of intervals `(b, a]` of the list containing `z`. -/
def OMA.a384930_cov : List (ℤ × ℤ) → ℤ → ℤ
  | [], _ => 0
  | q :: J, z => (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + OMA.a384930_cov J z

/-- Intervals listed with strictly decreasing end points. -/
def OMA.a384930_Val : List (ℤ × ℤ) → Prop
  | [] => True
  | [q] => q.1 < q.2
  | q :: q' :: r => q.1 < q.2 ∧ q'.2 < q.2 ∧ q'.1 < q.1 ∧ OMA.a384930_Val (q' :: r)

/-- Sums of the lengths of the clusters of intervals. -/
def OMA.a384930_clI : ℤ → ℤ → List (ℤ × ℤ) → List ℤ
  | acc, _, [] => [acc]
  | acc, bl, q :: r => if q.2 < bl then acc :: OMA.a384930_clI (q.2 - q.1) q.1 r
      else OMA.a384930_clI (acc + (q.2 - q.1)) q.1 r

theorem OMA.a384930_clIb : ∀ (r : List (ℤ × ℤ)) (acc bl x : ℤ),
    OMA.a384930_clI (acc + x) bl r = OMA.a384930_bump x (OMA.a384930_clI acc bl r)
  | [], acc, bl, x => rfl
  | q :: r, acc, bl, x => by
    show (if q.2 < bl then (acc + x) :: OMA.a384930_clI (q.2 - q.1) q.1 r
        else OMA.a384930_clI (acc + x + (q.2 - q.1)) q.1 r) =
      OMA.a384930_bump x (if q.2 < bl then acc :: OMA.a384930_clI (q.2 - q.1) q.1 r
        else OMA.a384930_clI (acc + (q.2 - q.1)) q.1 r)
    by_cases h : q.2 < bl
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h, show acc + x + (q.2 - q.1) = acc + (q.2 - q.1) + x from by ring]
      exact OMA.a384930_clIb r _ _ x

theorem OMA.a384930_valle : ∀ (J : List (ℤ × ℤ)) (q0 : ℤ × ℤ), OMA.a384930_Val (q0 :: J) →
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
    · have := OMA.a384930_valle J q1 h4 q hq
      exact ⟨by omega, by omega, this.2.2⟩

theorem OMA.a384930_cov0 (J : List (ℤ × ℤ)) (z : ℤ) (h : ∀ q ∈ J, q.2 < z) :
    OMA.a384930_cov J z = 0 := by
  induction J with
  | nil => rfl
  | cons q J ih =>
    show (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + OMA.a384930_cov J z = 0
    rw [if_neg (by have := h q List.mem_cons_self; omega),
      ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
    rfl

theorem OMA.a384930_covnn (J : List (ℤ × ℤ)) (z : ℤ) : 0 ≤ OMA.a384930_cov J z := by
  induction J with
  | nil => exact le_rfl
  | cons q J ih =>
    show 0 ≤ (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + OMA.a384930_cov J z
    split_ifs <;> omega

/-- The sweep of an interval list: the coverage at `hi, hi - 1, ...`. -/
def OMA.a384930_sw (I : List (ℤ × ℤ)) (hi : ℤ) (n : ℕ) : List ℤ :=
  (List.range n).map (fun t : ℕ => OMA.a384930_cov I (hi - (t : ℤ)))

theorem OMA.a384930_one (p : ℕ) (f : ℕ → ℤ) (h : ∀ t, t < p → f t = 1) :
    ∑ t ∈ Finset.range p, f t = p := by
  rw [Finset.sum_congr rfl (fun t ht => h t (Finset.mem_range.mp ht))]
  simp

/-- The parts of a sweep are the cluster sums. -/
theorem OMA.a384930_AT : ∀ (I : List (ℤ × ℤ)) (b a : ℤ) (n : ℕ), OMA.a384930_Val ((b, a) :: I) →
    (∀ q ∈ (b, a) :: I, a - q.1 ≤ n) →
    posRunSumsAux 0 (OMA.a384930_sw ((b, a) :: I) a n) = OMA.a384930_clI (a - b) b I := by
  intro I
  induction I with
  | nil =>
    intro b a n hval hn
    have hba : b < a := hval
    have hn' := hn (b, a) List.mem_cons_self
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - b by omega)
    obtain ⟨r, rfl⟩ : ∃ r, n = p + r := ⟨n - p, by omega⟩
    unfold OMA.a384930_sw
    rw [OMA.a384930_seg, OMA.a384930_P p _ 0 _ (fun t ht => by
        show 0 < (if b < a - (t : ℤ) ∧ a - (t : ℤ) ≤ a then (1 : ℤ) else 0) + 0
        rw [if_pos (by omega)]
        norm_num),
      OMA.a384930_one p _ (fun t ht => by
        show (if b < a - (t : ℤ) ∧ a - (t : ℤ) ≤ a then (1 : ℤ) else 0) + 0 = 1
        rw [if_pos (by omega)]
        norm_num),
      OMA.a384930_Zend r _ _ (by omega) (fun t ht => by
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
    have hle := OMA.a384930_valle I' (b2, a2) hvalJ
    have hb2a2 : b2 < a2 := (hle (b2, a2) List.mem_cons_self).2.2
    have hJ0 : ∀ z : ℤ, a2 < z → OMA.a384930_cov ((b2, a2) :: I') z = 0 := fun z hz =>
      OMA.a384930_cov0 _ z (fun q hq => by have := (hle q hq).1; simp only at this; omega)
    have hJ1 : ∀ z : ℤ, b2 < z → z ≤ a2 → 0 < OMA.a384930_cov ((b2, a2) :: I') z := by
      intro z h1 h2
      show 0 < (if b2 < z ∧ z ≤ a2 then (1 : ℤ) else 0) + OMA.a384930_cov I' z
      rw [if_pos ⟨h1, h2⟩]
      have := OMA.a384930_covnn I' z
      omega
    have hcons : ∀ z : ℤ, OMA.a384930_cov ((b, a) :: (b2, a2) :: I') z =
        (if b < z ∧ z ≤ a then 1 else 0) + OMA.a384930_cov ((b2, a2) :: I') z := fun z => rfl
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
      unfold OMA.a384930_sw at hih ⊢
      rw [OMA.a384930_seg, OMA.a384930_seg, OMA.a384930_P p _ 0 _ (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        OMA.a384930_one p _ (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        OMA.a384930_Zacc g _ _ _ (by omega) (fun t ht => by
          show OMA.a384930_cov ((b, a) :: (b2, a2) :: I') (a - ((p + t : ℕ) : ℤ)) ≤ 0
          rw [hcons, if_neg (by push_cast; omega), hJ0 _ (by push_cast; omega)]
          norm_num)]
      have hcg : (List.range n'').map (fun t => OMA.a384930_cov ((b, a) :: (b2, a2) :: I')
          (a - ((p + (g + 1 + t) : ℕ) : ℤ))) =
          (List.range n'').map (fun t : ℕ => OMA.a384930_cov ((b2, a2) :: I') (a2 - (t : ℤ))) := by
        apply List.map_congr_left
        intro t _
        rw [hcons, if_neg (by push_cast; omega), zero_add]
        congr 1
        push_cast
        omega
      rw [hcg, hih]
      show (0 + (p : ℤ)) :: _ = (if a2 < b then (a - b) :: OMA.a384930_clI (a2 - b2) b2 I'
        else OMA.a384930_clI (a - b + (a2 - b2)) b2 I')
      rw [if_pos hgap, hp, zero_add]
    · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - a2 by omega)
      obtain ⟨k1, hk1⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a2 - b by omega)
      obtain ⟨n'', rfl⟩ : ∃ n'', n = p + ((k1 + 1) + n'') := ⟨n - p - (k1 + 1), by omega⟩
      have hih := ih b2 a2 ((k1 + 1) + n'') hvalJ (fun q hq => by
        have := hn q (List.mem_cons_of_mem _ hq)
        push_cast at this ⊢
        omega)
      unfold OMA.a384930_sw at hih ⊢
      have hg1pos : ∀ t, t < k1 + 1 → 0 < OMA.a384930_cov ((b2, a2) :: I') (a2 - (t : ℤ)) :=
        fun t ht => hJ1 _ (by omega) (by omega)
      rw [OMA.a384930_seg, OMA.a384930_P (k1 + 1) _ 0 _ hg1pos] at hih
      rw [OMA.a384930_seg, OMA.a384930_seg, OMA.a384930_P p _ 0 _ (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        OMA.a384930_one p _ (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        OMA.a384930_P (k1 + 1) _ _ _ (fun t ht => by
          show 0 < OMA.a384930_cov ((b, a) :: (b2, a2) :: I') (a - ((p + t : ℕ) : ℤ))
          rw [hcons]
          have := hJ1 (a - ((p + t : ℕ) : ℤ)) (by push_cast; omega) (by push_cast; omega)
          split_ifs <;> omega)]
      have hcg : (List.range n'').map (fun t => OMA.a384930_cov ((b, a) :: (b2, a2) :: I')
          (a - ((p + (k1 + 1 + t) : ℕ) : ℤ))) =
          (List.range n'').map (fun t => OMA.a384930_cov ((b2, a2) :: I')
            (a2 - ((k1 + 1 + t : ℕ) : ℤ))) := by
        apply List.map_congr_left
        intro t _
        rw [hcons, if_neg (by push_cast; omega), zero_add]
        congr 1
        push_cast
        omega
      have hsum : ∑ t ∈ Finset.range (k1 + 1), OMA.a384930_cov ((b, a) :: (b2, a2) :: I')
          (a - ((p + t : ℕ) : ℤ)) =
          ∑ t ∈ Finset.range (k1 + 1), OMA.a384930_cov ((b2, a2) :: I') (a2 - (t : ℤ)) + k1 := by
        have e : ∀ t ∈ Finset.range (k1 + 1), OMA.a384930_cov ((b, a) :: (b2, a2) :: I')
            (a - ((p + t : ℕ) : ℤ)) =
            OMA.a384930_cov ((b2, a2) :: I') (a2 - (t : ℤ)) + (if t < k1 then 1 else 0) := by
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
            OMA.a384930_one k1 _ (fun t ht => by rw [if_pos ht])]
        rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, hind]
      have hpos : 0 < ∑ t ∈ Finset.range (k1 + 1),
          OMA.a384930_cov ((b2, a2) :: I') (a2 - (t : ℤ)) :=
        Finset.sum_pos (fun t ht => hg1pos t (Finset.mem_range.mp ht)) ⟨0, by simp⟩
      rw [hcg, hsum, show (0 : ℤ) + (p : ℤ) + (∑ t ∈ Finset.range (k1 + 1),
          OMA.a384930_cov ((b2, a2) :: I') (a2 - (t : ℤ)) + (k1 : ℤ)) =
          (0 + ∑ t ∈ Finset.range (k1 + 1), OMA.a384930_cov ((b2, a2) :: I') (a2 - (t : ℤ))) +
            (a - b) from by omega,
        OMA.a384930_shift _ _ _ (by omega) (by omega), hih, ← OMA.a384930_clIb]
      show _ = (if a2 < b then (a - b) :: OMA.a384930_clI (a2 - b2) b2 I'
        else OMA.a384930_clI (a - b + (a2 - b2)) b2 I')
      rw [if_neg hgap, add_comm]
theorem OMA.a384930_row (j : ℕ) :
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

theorem OMA.a384930_le (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨h1, h2⟩ := OMA.a384930_row j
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
theorem OMA.a384930_tail (n k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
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

theorem OMA.a384930_anti (n k : ℕ) (hk : 1 ≤ k) : srsLegTail n (k + 1) ≤ srsLegTail n k := by
  rcases Nat.eq_zero_or_pos (srsLegTail n (k + 1)) with h | h
  · omega
  · have h1 := (OMA.a384930_tail n (k + 1) _ (by omega) h).mp le_rfl
    apply (OMA.a384930_tail n k _ hk h).mpr
    refine le_trans ?_ h1
    exact Nat.mul_le_mul (by omega) (by omega)

theorem OMA.a384930_anti' (n lo : ℕ) (hlo : 1 ≤ lo) (m : ℕ) (h : lo ≤ m) :
    srsLegTail n m ≤ srsLegTail n lo := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact le_trans (OMA.a384930_anti n m (by omega)) ih

theorem OMA.a384930_eq (x y : ℕ) (h : ∀ q, 1 ≤ q → (q ≤ x ↔ q ≤ y)) : x = y := by
  apply Nat.le_antisymm
  · rcases Nat.eq_zero_or_pos x with h0 | h0
    · omega
    · exact (h x h0).mp le_rfl
  · rcases Nat.eq_zero_or_pos y with h0 | h0
    · omega
    · exact (h y h0).mpr le_rfl

theorem OMA.a384930_T0 (n k : ℕ) (h : 2 * n < k * (k + 1)) : srsLegTail n k = 0 := by
  unfold srsLegTail
  rw [if_neg (by omega)]

/-- Every part is at least `B` as soon as every positive run of the list has at least `B` entries
(`c` entries of the current run, with sum `acc`, have already been read). -/
theorem OMA.a384930_flen (f : ℕ → ℕ) (g : ℕ → ℤ) (r : ℕ) :
    (((List.range r).map fun idx => List.replicate (f (idx + 1)) (g (idx + 1))).flatten).length =
      ∑ i ∈ Finset.range r, f (i + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
      Finset.sum_range_succ]
    simp

/-- Entry `t` of a list of blocks lies in block `j + 1` when `t` is between the partial sums. -/
theorem OMA.a384930_fget (f : ℕ → ℕ) (g : ℕ → ℤ) : ∀ r j t : ℕ, j < r →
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
    have hlen := OMA.a384930_flen f g r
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
theorem OMA.a384930_width (s m j : ℕ) (hm : m % 2 = 1) (hj : j ≤ 2 ^ s * m) :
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

theorem OMA.a384930_T1 (n : ℕ) : srsLegTail n 1 = n := by
  apply OMA.a384930_eq
  intro q hq
  rw [OMA.a384930_tail _ _ _ le_rfl hq]
  omega

/-- The tail at a divisor `d` of the odd part. -/
theorem OMA.a384930_Td (s d c : ℕ) (hd : 1 ≤ d) :
    srsLegTail (2 ^ s * (d * c)) d = (2 ^ (s + 1) * c + 1 - d) / 2 := by
  apply OMA.a384930_eq
  intro q hq
  rw [OMA.a384930_tail _ _ _ hd hq, show 2 * (2 ^ s * (d * c)) = d * (2 ^ (s + 1) * c) from by
    rw [pow_succ]; ring, Nat.mul_le_mul_left_iff (by omega : 0 < d)]
  omega

/-- The tail at `2^(s+1) d`. -/
theorem OMA.a384930_TMd (s d c : ℕ) (hd : 1 ≤ d) :
    srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) = (c + 1 - 2 ^ (s + 1) * d) / 2 := by
  have hpos : 1 ≤ 2 ^ (s + 1) * d := Nat.mul_pos (by positivity) hd
  apply OMA.a384930_eq
  intro q hq
  rw [OMA.a384930_tail _ _ _ hpos hq, show 2 * (2 ^ s * (d * c)) = 2 ^ (s + 1) * d * c from by
    rw [pow_succ]; ring, Nat.mul_le_mul_left_iff (by omega : 0 < 2 ^ (s + 1) * d)]
  omega

theorem OMA.a384930_cum (n : ℕ) : ∀ i : ℕ,
    ∑ u ∈ Finset.range i, (srsLegTail n (u + 1) - srsLegTail n (u + 1 + 1)) + srsLegTail n (i + 1) =
      srsLegTail n 1 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have := OMA.a384930_anti n (i + 1) (by omega)
    omega

/-- Every entry of the half list is the width of the leg containing it. -/
theorem OMA.a384930_Hget (n t : ℕ) (ht : t < n) :
    ∃ j, 1 ≤ j ∧ j ≤ srsRowLen n ∧ srsLegTail n (j + 1) < n - t ∧ n - t ≤ srsLegTail n j ∧
      (srsWidthsHalf n).getD t 0 = srsLegWidth n j := by
  have hrow := OMA.a384930_row n
  have h0 : srsLegTail n (srsRowLen n + 1) = 0 := OMA.a384930_T0 _ _ hrow.2
  have hex : ∃ j', srsLegTail n (j' + 1) < n - t := ⟨srsRowLen n, by omega⟩
  have hT1 := OMA.a384930_T1 n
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
  have c1 := OMA.a384930_cum n j
  have c2 := OMA.a384930_cum n (j + 1)
  exact OMA.a384930_fget (fun j => srsLegTail n j - srsLegTail n (j + 1))
    (fun j => srsLegWidth n j) (srsRowLen n) j t (by omega) (by omega) (by omega)

theorem OMA.a384930_Hlen (n : ℕ) : (srsWidthsHalf n).length = n := by
  have hrow := OMA.a384930_row n
  have h0 : srsLegTail n (srsRowLen n + 1) = 0 := OMA.a384930_T0 _ _ hrow.2
  have c := OMA.a384930_cum n (srsRowLen n)
  have hT1 := OMA.a384930_T1 n
  have := OMA.a384930_flen (fun j => srsLegTail n j - srsLegTail n (j + 1))
    (fun j => srsLegWidth n j) (srsRowLen n)
  show (((List.range (srsRowLen n)).map fun idx => List.replicate
    (srsLegTail n (idx + 1) - srsLegTail n (idx + 1 + 1)) (srsLegWidth n (idx + 1))).flatten).length = n
  rw [this]
  omega

/-- Number of divisors of the odd part that are "active" at distance `x` from the centre. -/
def OMA.a384930_w (s m x : ℕ) : ℕ :=
  (m.divisors.filter (fun d => srsLegTail (2 ^ s * m) (2 ^ (s + 1) * d) < x ∧
    x ≤ srsLegTail (2 ^ s * m) d)).card

theorem OMA.a384930_Hval (s m t : ℕ) (hm : m % 2 = 1) (ht : t < 2 ^ s * m) :
    (srsWidthsHalf (2 ^ s * m)).getD t 0 = (OMA.a384930_w s m (2 ^ s * m - t) : ℤ) := by
  obtain ⟨j, hj1, hjr, h1, h2, hv⟩ := OMA.a384930_Hget (2 ^ s * m) t ht
  have hjn : j ≤ 2 ^ s * m := by
    have h := (OMA.a384930_le (2 ^ s * m) j).mp hjr
    by_contra hc
    have := Nat.mul_le_mul (show 2 ^ s * m + 1 ≤ j by omega) (show 2 ≤ j + 1 by omega)
    omega
  rw [hv, OMA.a384930_width s m j hm hjn]
  unfold OMA.a384930_w
  have hcongr : ∀ d ∈ m.divisors, (d ≤ j ∧ j < 2 ^ (s + 1) * d) ↔
      (srsLegTail (2 ^ s * m) (2 ^ (s + 1) * d) < 2 ^ s * m - t ∧
        2 ^ s * m - t ≤ srsLegTail (2 ^ s * m) d) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hMd1 : 1 ≤ 2 ^ (s + 1) * d := Nat.mul_pos (by positivity) hd1
    constructor
    · rintro ⟨a1, a2⟩
      have b1 := OMA.a384930_anti' (2 ^ s * m) d hd1 j a1
      have b2 := OMA.a384930_anti' (2 ^ s * m) (j + 1) (by omega) (2 ^ (s + 1) * d) (by omega)
      exact ⟨by omega, by omega⟩
    · rintro ⟨a1, a2⟩
      constructor
      · by_contra hc
        have := OMA.a384930_anti' (2 ^ s * m) (j + 1) (by omega) d (by omega)
        omega
      · by_contra hc
        have := OMA.a384930_anti' (2 ^ s * m) (2 ^ (s + 1) * d) hMd1 j (by omega)
        omega
  rw [Finset.filter_congr hcongr]

theorem OMA.a384930_tget (l : List ℤ) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by
  cases l <;> simp

theorem OMA.a384930_wle (s m x : ℕ) (h : 0 < OMA.a384930_w s m x) : x ≤ 2 ^ s * m := by
  unfold OMA.a384930_w at h
  rw [Finset.card_pos] at h
  obtain ⟨d, hd⟩ := h
  rw [Finset.mem_filter] at hd
  have := OMA.a384930_anti' (2 ^ s * m) 1 le_rfl d (Nat.pos_of_mem_divisors hd.1)
  rw [OMA.a384930_T1] at this
  omega

/-- Every entry of the full list, in terms of its distance from the centre. -/
theorem OMA.a384930_Fval (s m t : ℕ) (hm : m % 2 = 1) :
    (srsWidthsFull (2 ^ s * m)).getD t 0 =
      (OMA.a384930_w s m (if t < 2 ^ s * m then 2 ^ s * m - t else t + 2 - 2 ^ s * m) : ℤ) := by
  have hlen := OMA.a384930_Hlen (2 ^ s * m)
  show (srsWidthsHalf (2 ^ s * m) ++ (srsWidthsHalf (2 ^ s * m)).reverse.tail).getD t 0 = _
  by_cases ht : t < 2 ^ s * m
  · rw [if_pos ht, List.getD_append _ _ _ _ (by rw [hlen]; exact ht)]
    exact OMA.a384930_Hval s m t hm ht
  · rw [if_neg ht, List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, OMA.a384930_tget]
    by_cases h2 : t - 2 ^ s * m + 1 < 2 ^ s * m
    · rw [List.getD_reverse _ (by rw [hlen]; exact h2), hlen,
        OMA.a384930_Hval s m _ hm (by omega)]
      rw [show 2 ^ s * m - (2 ^ s * m - 1 - (t - 2 ^ s * m + 1)) = t + 2 - 2 ^ s * m from by omega]
    · rw [List.getD_eq_default _ _ (by rw [List.length_reverse, hlen]; omega)]
      have hz : OMA.a384930_w s m (t + 2 - 2 ^ s * m) = 0 := by
        by_contra hne
        have := OMA.a384930_wle s m _ (Nat.pos_of_ne_zero hne)
        omega
      rw [hz]
      rfl

theorem OMA.a384930_sdmem (n d : ℕ) (hn : 1 ≤ n) : d ∈ sortedDivisors n ↔ 1 ≤ d ∧ d ∣ n := by
  unfold sortedDivisors
  rw [List.mem_filter, List.mem_range]
  simp only [decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) h.2), h⟩

theorem OMA.a384930_sdpw (n : ℕ) : (sortedDivisors n).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem OMA.a384930_sdnd (n : ℕ) : (sortedDivisors n).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem OMA.a384930_sdhead (n : ℕ) (hn : 1 ≤ n) : ∃ tl, sortedDivisors n = 1 :: tl := by
  have h1 : 1 ∈ sortedDivisors n := (OMA.a384930_sdmem n 1 hn).mpr ⟨le_rfl, one_dvd n⟩
  have hpw := OMA.a384930_sdpw n
  have hmem := fun x => OMA.a384930_sdmem n x hn
  generalize sortedDivisors n = D at h1 hpw hmem
  cases D with
  | nil => simp at h1
  | cons x tl =>
    have hx1 := ((hmem x).mp List.mem_cons_self).1
    rcases List.mem_cons.mp h1 with h | h
    · exact ⟨tl, by rw [← h]⟩
    · have := (List.pairwise_cons.mp hpw).1 1 h
      omega

theorem OMA.a384930_sdfin (n : ℕ) (hn : 1 ≤ n) : (sortedDivisors n).toFinset = n.divisors := by
  ext d
  rw [List.mem_toFinset, OMA.a384930_sdmem n d hn, Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.2, by omega⟩
  · exact fun h => ⟨Nat.pos_of_dvd_of_pos h.1 (by omega), h.1⟩

theorem OMA.a384930_covmap (iv : ℕ → ℤ × ℤ) (z : ℤ) : ∀ ds : List ℕ, ds.Nodup →
    OMA.a384930_cov (ds.map iv) z =
      ((ds.toFinset.filter (fun d => (iv d).1 < z ∧ z ≤ (iv d).2)).card : ℤ)
  | [], _ => by simp [OMA.a384930_cov]
  | d :: ds, h => by
    rw [List.nodup_cons] at h
    show (if (iv d).1 < z ∧ z ≤ (iv d).2 then 1 else 0) + OMA.a384930_cov (ds.map iv) z = _
    rw [OMA.a384930_covmap iv z ds h.2, List.toFinset_cons, Finset.filter_insert]
    by_cases hc : (iv d).1 < z ∧ z ≤ (iv d).2
    · rw [if_pos hc, if_pos hc, Finset.card_insert_of_notMem (fun hm =>
        h.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1))]
      push_cast
      ring
    · rw [if_neg hc, if_neg hc]
      ring

/-- Right end of the interval of the divisor `d` (signed distance from the centre). -/
def OMA.a384930_Az (s m d : ℕ) : ℤ := (((2 ^ (s + 1) * (m / d) : ℕ) : ℤ) + 1 - (d : ℤ)) / 2

/-- Left end (exclusive) of the interval of the divisor `d`. -/
def OMA.a384930_Bz (s m d : ℕ) : ℤ := (((m / d : ℕ) : ℤ) + 1 - ((2 ^ (s + 1) * d : ℕ) : ℤ)) / 2

theorem OMA.a384930_par (d c : ℕ) (h : (d * c) % 2 = 1) : d % 2 = 1 ∧ c % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one d with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one c with h2 | h2 <;>
    simp [Nat.mul_mod, h1, h2] at h ⊢

theorem OMA.a384930_ev (s x : ℕ) : (2 ^ (s + 1) * x) % 2 = 0 := by
  rw [pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ s), Nat.mul_assoc]
  omega

/-- Arithmetic of the intervals of two divisors `d < d'` of the odd number `m`. -/
theorem OMA.a384930_J (s d c d' c' : ℕ) (hm : (d * c) % 2 = 1) (he : d * c = d' * c') (h : d < d')
    (hd1 : 1 ≤ d) :
    OMA.a384930_Az s (d * c) d' < OMA.a384930_Az s (d * c) d ∧
      OMA.a384930_Bz s (d * c) d' < OMA.a384930_Bz s (d * c) d ∧
      (OMA.a384930_Az s (d * c) d' < OMA.a384930_Bz s (d * c) d ↔ 2 ^ (s + 1) * d < d') := by
  have hp := OMA.a384930_par d c hm
  have hp' := OMA.a384930_par d' c' (by rw [← he]; exact hm)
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
  have v1 := OMA.a384930_ev s c
  have v2 := OMA.a384930_ev s c'
  have v3 := OMA.a384930_ev s d
  have v4 := OMA.a384930_ev s d'
  unfold OMA.a384930_Az OMA.a384930_Bz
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

theorem OMA.a384930_Jpos (s d c : ℕ) (hm : (d * c) % 2 = 1) (hd1 : 1 ≤ d) :
    OMA.a384930_Bz s (d * c) d < OMA.a384930_Az s (d * c) d ∧
      2 * (OMA.a384930_Az s (d * c) d - OMA.a384930_Bz s (d * c) d) =
        ((2 : ℤ) ^ (s + 1) - 1) * ((d : ℤ) + ((d * c / d : ℕ) : ℤ)) := by
  have hp := OMA.a384930_par d c hm
  have hc1 : 1 ≤ c := by omega
  have hM : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  have e1 : (d * c) / d = c := Nat.mul_div_cancel_left c hd1
  have m1 : 2 * c ≤ 2 ^ (s + 1) * c := Nat.mul_le_mul_right c hM
  have m2 : 2 * d ≤ 2 ^ (s + 1) * d := Nat.mul_le_mul_right d hM
  have v1 := OMA.a384930_ev s c
  have v3 := OMA.a384930_ev s d
  unfold OMA.a384930_Az OMA.a384930_Bz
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
def OMA.a384930_ivJ (s m d : ℕ) : ℤ × ℤ := (OMA.a384930_Bz s m d, OMA.a384930_Az s m d)

theorem OMA.a384930_dir (s d c x : ℕ) (hd1 : 1 ≤ d) (hx : 1 ≤ x) (z : ℤ) (hz : z = x) :
    (srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) < x ∧ x ≤ srsLegTail (2 ^ s * (d * c)) d) ↔
      (OMA.a384930_Bz s (d * c) d < z ∧ z ≤ OMA.a384930_Az s (d * c) d) := by
  rw [OMA.a384930_TMd s d c hd1, OMA.a384930_Td s d c hd1]
  unfold OMA.a384930_Az OMA.a384930_Bz
  rw [Nat.mul_div_cancel_left c hd1]
  omega

theorem OMA.a384930_mir (s d c x : ℕ) (hm : (d * c) % 2 = 1) (hx : 1 ≤ x) (z : ℤ) (hz : z = 2 - x) :
    (srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) < x ∧ x ≤ srsLegTail (2 ^ s * (d * c)) d) ↔
      (OMA.a384930_Bz s (d * c) c < z ∧ z ≤ OMA.a384930_Az s (d * c) c) := by
  have hp := OMA.a384930_par d c hm
  have hd1 : 1 ≤ d := by omega
  have hc1 : 1 ≤ c := by omega
  have v1 := OMA.a384930_ev s c
  have v3 := OMA.a384930_ev s d
  rw [OMA.a384930_TMd s d c hd1, OMA.a384930_Td s d c hd1]
  unfold OMA.a384930_Az OMA.a384930_Bz
  rw [Nat.mul_div_cancel d hc1]
  omega

/-- Every entry of the full list is the coverage of the intervals at its signed position. -/
theorem OMA.a384930_F1 (s m t : ℕ) (hm : m % 2 = 1) :
    (srsWidthsFull (2 ^ s * m)).getD t 0 =
      OMA.a384930_cov ((sortedDivisors m).map (OMA.a384930_ivJ s m)) (((2 ^ s * m : ℕ) : ℤ) - t) := by
  have hm1 : 1 ≤ m := by omega
  rw [OMA.a384930_Fval s m t hm, OMA.a384930_covmap _ _ _ (OMA.a384930_sdnd m),
    OMA.a384930_sdfin m hm1]
  unfold OMA.a384930_w
  congr 1
  by_cases ht : t < 2 ^ s * m
  · rw [if_pos ht]
    congr 1
    apply Finset.filter_congr
    intro d hd
    obtain ⟨c, rfl⟩ := (Nat.mem_divisors.mp hd).1
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    exact OMA.a384930_dir s d c _ hd1 (by omega) _ (by push_cast [Nat.cast_sub ht.le]; ring)
  · rw [if_neg ht]
    apply Finset.card_nbij' (fun d => m / d) (fun d => m / d)
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd ⊢
      obtain ⟨c, rfl⟩ := (Nat.mem_divisors.mp hd.1).1
      have hp := OMA.a384930_par d c hm
      beta_reduce
      rw [Nat.mul_div_cancel_left c (by omega)]
      exact ⟨Nat.mem_divisors.mpr ⟨Dvd.intro_left d rfl, by omega⟩,
        (OMA.a384930_mir s d c _ hm (by omega) _ (by omega)).mp hd.2⟩
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
      obtain ⟨f, hf⟩ := (Nat.mem_divisors.mp he.1).1
      rw [Nat.mul_comm] at hf
      subst hf
      have hp := OMA.a384930_par f e hm
      beta_reduce
      rw [Nat.mul_div_cancel f (by omega)]
      exact ⟨Nat.mem_divisors.mpr ⟨Dvd.intro e rfl, by omega⟩,
        (OMA.a384930_mir s f e _ hm (by omega) _ (by omega)).mpr he.2⟩
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd
      exact Nat.div_div_self (Nat.mem_divisors.mp hd.1).1 (by omega)
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd
      exact Nat.div_div_self (Nat.mem_divisors.mp hd.1).1 (by omega)

theorem OMA.a384930_full (s m : ℕ) (hm : m % 2 = 1) :
    srsWidthsFull (2 ^ s * m) = OMA.a384930_sw ((sortedDivisors m).map (OMA.a384930_ivJ s m))
      ((2 ^ s * m : ℕ) : ℤ) (2 * (2 ^ s * m) - 1) := by
  have hlen := OMA.a384930_Hlen (2 ^ s * m)
  have hk : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) (by omega)
  apply List.ext_getElem
  · show (srsWidthsHalf (2 ^ s * m) ++ (srsWidthsHalf (2 ^ s * m)).reverse.tail).length = _
    unfold OMA.a384930_sw
    rw [List.length_append, List.length_tail, List.length_reverse, hlen, List.length_map,
      List.length_range]
    omega
  · intro i h1 h2
    rw [← List.getD_eq_getElem _ 0 h1, OMA.a384930_F1 s m i hm]
    simp only [OMA.a384930_sw, List.getElem_map, List.getElem_range]

/-- Cluster sums of a list of naturals scanned with a gap relation. -/
def OMA.a384930_scan (R : ℕ → ℕ → Bool) (g : ℕ → ℤ) : ℤ → ℕ → List ℕ → List ℤ
  | acc, _, [] => [acc]
  | acc, last, y :: ys => if R last y then acc :: OMA.a384930_scan R g (g y) y ys
      else OMA.a384930_scan R g (acc + g y) y ys

theorem OMA.a384930_cls (iv : ℕ → ℤ × ℤ) (R : ℕ → ℕ → Bool) (P : ℕ → Prop)
    (H : ∀ x y, P x → P y → x < y → ((iv y).2 < (iv x).1 ↔ R x y = true)) :
    ∀ (ys : List ℕ) (acc : ℤ) (last : ℕ), (last :: ys).Pairwise (· < ·) →
      (∀ x ∈ last :: ys, P x) →
      OMA.a384930_clI acc (iv last).1 (ys.map iv) =
        OMA.a384930_scan R (fun y => (iv y).2 - (iv y).1) acc last ys := by
  intro ys
  induction ys with
  | nil => intro acc last _ _; rfl
  | cons y ys ih =>
    intro acc last hpw hP
    have hly : last < y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    have hpw' := (List.pairwise_cons.mp hpw).2
    have hP' : ∀ x ∈ y :: ys, P x := fun x hx => hP x (List.mem_cons_of_mem _ hx)
    have hiff := H last y (hP last List.mem_cons_self) (hP' y List.mem_cons_self) hly
    show (if (iv y).2 < (iv last).1 then acc :: OMA.a384930_clI ((iv y).2 - (iv y).1) (iv y).1 (ys.map iv)
        else OMA.a384930_clI (acc + ((iv y).2 - (iv y).1)) (iv y).1 (ys.map iv)) =
      (if R last y then acc :: OMA.a384930_scan R (fun y => (iv y).2 - (iv y).1) ((iv y).2 - (iv y).1) y ys
        else OMA.a384930_scan R (fun y => (iv y).2 - (iv y).1) (acc + ((iv y).2 - (iv y).1)) y ys)
    by_cases hr : R last y = true
    · rw [if_pos (hiff.mpr hr), if_pos hr, ih _ _ hpw' hP']
    · rw [if_neg (fun h => hr (hiff.mp h)), if_neg hr, ih _ _ hpw' hP']

theorem OMA.a384930_vmap (iv : ℕ → ℤ × ℤ) (P : ℕ → Prop)
    (Hm : ∀ x y, P x → P y → x < y → (iv y).2 < (iv x).2 ∧ (iv y).1 < (iv x).1)
    (Hp : ∀ x, P x → (iv x).1 < (iv x).2) :
    ∀ (ys : List ℕ) (last : ℕ), (last :: ys).Pairwise (· < ·) → (∀ x ∈ last :: ys, P x) →
      OMA.a384930_Val ((last :: ys).map iv) := by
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

theorem OMA.a384930_Jm (s m d d' : ℕ) (hm : m % 2 = 1) (hd : d ∣ m) (hd' : d' ∣ m) (h : d < d')
    (hd1 : 1 ≤ d) :
    OMA.a384930_Az s m d' < OMA.a384930_Az s m d ∧
      OMA.a384930_Bz s m d' < OMA.a384930_Bz s m d ∧
      (OMA.a384930_Az s m d' < OMA.a384930_Bz s m d ↔ 2 ^ (s + 1) * d < d') := by
  obtain ⟨c, rfl⟩ := hd
  obtain ⟨c', hc'⟩ := hd'
  exact OMA.a384930_J s d c d' c' hm hc' h hd1

theorem OMA.a384930_Jposm (s m d : ℕ) (hm : m % 2 = 1) (hd : d ∣ m) (hd1 : 1 ≤ d) :
    OMA.a384930_Bz s m d < OMA.a384930_Az s m d ∧
      2 * (OMA.a384930_Az s m d - OMA.a384930_Bz s m d) =
        ((2 : ℤ) ^ (s + 1) - 1) * ((d : ℤ) + ((m / d : ℕ) : ℤ)) := by
  obtain ⟨c, rfl⟩ := hd
  exact OMA.a384930_Jpos s d c hm hd1

/-- The parts of `SRS(2^s m)`: cluster sums over the sorted divisors of the odd part. -/
theorem OMA.a384930_parts (s m : ℕ) (hm : m % 2 = 1) (ds : List ℕ) (hD : sortedDivisors m = 1 :: ds) :
    srsPartsList (2 ^ s * m) = OMA.a384930_scan (fun x y => decide (2 ^ (s + 1) * x < y))
      (fun d => OMA.a384930_Az s m d - OMA.a384930_Bz s m d)
      (OMA.a384930_Az s m 1 - OMA.a384930_Bz s m 1) 1 ds := by
  have hm1 : 1 ≤ m := by omega
  have hpw := OMA.a384930_sdpw m
  have hmem : ∀ x ∈ (1 :: ds), 1 ≤ x ∧ x ∣ m := fun x hx => by
    rw [← hD] at hx
    exact (OMA.a384930_sdmem m x hm1).mp hx
  rw [hD] at hpw
  have hA1 : OMA.a384930_Az s m 1 = ((2 ^ s * m : ℕ) : ℤ) := by
    unfold OMA.a384930_Az
    have e : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
      rw [pow_succ]
      ring
    rw [Nat.div_one, e]
    omega
  have hval := OMA.a384930_vmap (OMA.a384930_ivJ s m) (fun x => 1 ≤ x ∧ x ∣ m)
    (fun x y hx hy hxy => by
      have := OMA.a384930_Jm s m x y hm hx.2 hy.2 hxy hx.1
      exact ⟨this.1, this.2.1⟩)
    (fun x hx => (OMA.a384930_Jposm s m x hm hx.2 hx.1).1) ds 1 hpw hmem
  have hcl := OMA.a384930_cls (OMA.a384930_ivJ s m) (fun x y => decide (2 ^ (s + 1) * x < y))
    (fun x => 1 ≤ x ∧ x ∣ m)
    (fun x y hx hy hxy => by
      have := (OMA.a384930_Jm s m x y hm hx.2 hy.2 hxy hx.1).2.2
      rw [decide_eq_true_eq]
      exact this) ds (OMA.a384930_Az s m 1 - OMA.a384930_Bz s m 1) 1 hpw hmem
  show posRunSumsAux 0 (srsWidthsFull (2 ^ s * m)) = _
  rw [OMA.a384930_full s m hm, hD, List.map_cons, ← hA1]
  have hat := OMA.a384930_AT (ds.map (OMA.a384930_ivJ s m)) (OMA.a384930_Bz s m 1)
    (OMA.a384930_Az s m 1) (2 * (2 ^ s * m) - 1) hval (fun q hq => by
      have hq' : q ∈ (1 :: ds).map (OMA.a384930_ivJ s m) := hq
      rw [List.mem_map] at hq'
      obtain ⟨d, hd, rfl⟩ := hq'
      have hdm := hmem d hd
      have hle : 2 ^ (s + 1) * d ≤ 2 ^ (s + 1) * m :=
        Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hdm.2)
      have e : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
        rw [pow_succ]
        ring
      rw [hA1]
      show ((2 ^ s * m : ℕ) : ℤ) - OMA.a384930_Bz s m d ≤ _
      unfold OMA.a384930_Bz
      have hk : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) (by omega)
      have hc1 : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdm.2) hdm.1
      omega)
  exact hat.trans hcl

/-- The interval `(-B e, -e]` attached to `e`. -/
def OMA.a384930_ivT (B e : ℕ) : ℤ × ℤ := (-((B * e : ℕ) : ℤ), -(e : ℤ))

/-- Sweeping the intervals `(-B e, -e]` of an increasing list gives its `B`-dense cluster sums. -/
theorem OMA.a384930_TS (B : ℕ) (hB : 2 ≤ B) (x : ℕ) (ys : List ℕ) (n : ℕ)
    (hpw : (x :: ys).Pairwise (· < ·)) (h1 : ∀ e ∈ x :: ys, 1 ≤ e)
    (hn : ∀ e ∈ x :: ys, ((B * e : ℕ) : ℤ) - x ≤ n) :
    posRunSumsAux 0 (OMA.a384930_sw ((x :: ys).map (OMA.a384930_ivT B)) (-(x : ℤ)) n) =
      OMA.a384930_scan (fun a b => decide (B * a < b)) (fun e => ((B * e : ℕ) : ℤ) - e)
        (((B * x : ℕ) : ℤ) - x) x ys := by
  have hval := OMA.a384930_vmap (OMA.a384930_ivT B) (fun e => 1 ≤ e)
    (fun a b ha hb hab => by
      have := Nat.mul_lt_mul_of_pos_left hab (by omega : 0 < B)
      show -(b : ℤ) < -(a : ℤ) ∧ -((B * b : ℕ) : ℤ) < -((B * a : ℕ) : ℤ)
      omega)
    (fun a ha => by
      have := Nat.mul_le_mul_right a hB
      show -((B * a : ℕ) : ℤ) < -(a : ℤ)
      omega) ys x hpw h1
  have hcl := OMA.a384930_cls (OMA.a384930_ivT B) (fun a b => decide (B * a < b)) (fun e => 1 ≤ e)
    (fun a b ha hb hab => by
      rw [decide_eq_true_eq]
      show -(b : ℤ) < -((B * a : ℕ) : ℤ) ↔ B * a < b
      omega) ys (((B * x : ℕ) : ℤ) - x) x hpw h1
  have hat := OMA.a384930_AT (ys.map (OMA.a384930_ivT B)) (-((B * x : ℕ) : ℤ)) (-(x : ℤ)) n hval
    (fun q hq => by
      have hq' : q ∈ (x :: ys).map (OMA.a384930_ivT B) := hq
      rw [List.mem_map] at hq'
      obtain ⟨e, he, rfl⟩ := hq'
      have := hn e he
      show -(x : ℤ) - -((B * e : ℕ) : ℤ) ≤ n
      omega)
  have hw : (fun y => (OMA.a384930_ivT B y).2 - (OMA.a384930_ivT B y).1) =
      (fun e : ℕ => ((B * e : ℕ) : ℤ) - e) := by
    funext y
    show -(y : ℤ) - -((B * y : ℕ) : ℤ) = ((B * y : ℕ) : ℤ) - y
    ring
  rw [hw] at hcl
  rw [← hcl]
  refine Eq.trans hat ?_
  show OMA.a384930_clI (-(x : ℤ) - -((B * x : ℕ) : ℤ)) _ _ = _
  rw [show -(x : ℤ) - -((B * x : ℕ) : ℤ) = ((B * x : ℕ) : ℤ) - x from by ring]
  rfl

theorem OMA.a384930_dvs (s m : ℕ) (hm : m % 2 = 1) :
    (2 ^ (s + 1) * m).divisors = (2 ^ s * m).divisors ∪
      m.divisors.image (fun d => 2 ^ (s + 1) * d) := by
  have hm0 : m ≠ 0 := by omega
  ext e
  simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨he, _⟩
    obtain ⟨y, z, hy, hz, rfl⟩ := (Nat.dvd_mul).mp he
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hy
    by_cases h : i ≤ s
    · left
      exact ⟨Nat.mul_dvd_mul (pow_dvd_pow 2 h) hz, Nat.mul_ne_zero (by positivity) hm0⟩
    · right
      have hi' : i = s + 1 := by omega
      subst hi'
      exact ⟨z, ⟨hz, hm0⟩, rfl⟩
  · rintro (⟨h, _⟩ | ⟨d, ⟨hd, _⟩, rfl⟩)
    · exact ⟨dvd_trans h (Nat.mul_dvd_mul_right (pow_dvd_pow 2 (Nat.le_succ s)) m),
        Nat.mul_ne_zero (by positivity) hm0⟩
    · exact ⟨Nat.mul_dvd_mul_left _ hd, Nat.mul_ne_zero (by positivity) hm0⟩

/-- Divisors `e` of `2^s m` with `e ≤ j < 2e` correspond to divisors `d` of `m` with
`d ≤ j < 2^(s+1) d` (stated for the intervals `(-B e, -e]`). -/
theorem OMA.a384930_CNT (m : ℕ) (hm : m % 2 = 1) (z : ℤ) : ∀ s : ℕ,
    ((2 ^ s * m).divisors.filter (fun e => (OMA.a384930_ivT 2 e).1 < z ∧
      z ≤ (OMA.a384930_ivT 2 e).2)).card =
    (m.divisors.filter (fun d => (OMA.a384930_ivT (2 ^ (s + 1)) d).1 < z ∧
      z ≤ (OMA.a384930_ivT (2 ^ (s + 1)) d).2)).card := by
  intro s
  induction s with
  | zero => rw [pow_zero, one_mul, zero_add, pow_one]
  | succ s ih =>
    have hdisj : Disjoint (2 ^ s * m).divisors (m.divisors.image (fun d => 2 ^ (s + 1) * d)) := by
      rw [Finset.disjoint_left]
      intro e he he'
      rw [Finset.mem_image] at he'
      obtain ⟨d, _, rfl⟩ := he'
      have h1 := (Nat.mem_divisors.mp he).1
      rw [pow_succ, Nat.mul_assoc] at h1
      have h2 : 2 * d ∣ m := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
      have h3 : 2 ∣ m := dvd_trans (Dvd.intro d rfl) h2
      omega
    have hinj : Function.Injective (fun d : ℕ => 2 ^ (s + 1) * d) := fun a b hab =>
      Nat.eq_of_mul_eq_mul_left (by positivity) hab
    rw [OMA.a384930_dvs s m hm, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih, Finset.filter_image,
      Finset.card_image_of_injective _ hinj]
    have hdj : Disjoint
        (m.divisors.filter (fun d => (OMA.a384930_ivT (2 ^ (s + 1)) d).1 < z ∧
          z ≤ (OMA.a384930_ivT (2 ^ (s + 1)) d).2))
        (m.divisors.filter (fun d => (OMA.a384930_ivT 2 (2 ^ (s + 1) * d)).1 < z ∧
          z ≤ (OMA.a384930_ivT 2 (2 ^ (s + 1) * d)).2)) := by
      rw [Finset.disjoint_filter]
      intro d _ h1 h2
      have a1 : z ≤ -((2 ^ (s + 1) * d : ℕ) : ℤ) := h2.2
      have a2 : -((2 ^ (s + 1) * d : ℕ) : ℤ) < z := h1.1
      omega
    rw [← Finset.card_union_of_disjoint hdj, ← Finset.filter_or]
    congr 1
    apply Finset.filter_congr
    intro d _
    have e : 2 ^ (s + 1 + 1) * d = 2 * (2 ^ (s + 1) * d) := by
      rw [pow_succ]
      ring
    show (-((2 ^ (s + 1) * d : ℕ) : ℤ) < z ∧ z ≤ -(d : ℤ) ∨
      -((2 * (2 ^ (s + 1) * d) : ℕ) : ℤ) < z ∧ z ≤ -((2 ^ (s + 1) * d : ℕ) : ℤ)) ↔
      (-((2 ^ (s + 1 + 1) * d : ℕ) : ℤ) < z ∧ z ≤ -(d : ℤ))
    rw [e]
    have : d ≤ 2 ^ (s + 1) * d := Nat.le_mul_of_pos_left d (by positivity)
    omega

/-- The 2-dense sublist sums of all divisors are the `2^(s+1)`-dense cluster sums of the odd
divisors, each multiplied by `2^(s+1) - 1`. -/
theorem OMA.a384930_T2 (s m : ℕ) (hm : m % 2 = 1) (es ds : List ℕ)
    (hK : sortedDivisors (2 ^ s * m) = 1 :: es) (hD : sortedDivisors m = 1 :: ds) :
    OMA.a384930_scan (fun a b => decide (2 * a < b)) (fun e => ((2 * e : ℕ) : ℤ) - e)
      (((2 * 1 : ℕ) : ℤ) - (1 : ℕ)) 1 es =
    OMA.a384930_scan (fun a b => decide (2 ^ (s + 1) * a < b))
      (fun d => ((2 ^ (s + 1) * d : ℕ) : ℤ) - d) (((2 ^ (s + 1) * 1 : ℕ) : ℤ) - (1 : ℕ)) 1 ds := by
  have hm1 : 1 ≤ m := by omega
  have hk1 : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) hm1
  have hM : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  have e2 : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
    rw [pow_succ]
    ring
  have hpwK := OMA.a384930_sdpw (2 ^ s * m)
  have hpwD := OMA.a384930_sdpw m
  have hmK : ∀ e ∈ (1 :: es), 1 ≤ e ∧ e ∣ 2 ^ s * m := fun e he => by
    rw [← hK] at he
    exact (OMA.a384930_sdmem _ e hk1).mp he
  have hmD : ∀ e ∈ (1 :: ds), 1 ≤ e ∧ e ∣ m := fun e he => by
    rw [← hD] at he
    exact (OMA.a384930_sdmem _ e hm1).mp he
  rw [hK] at hpwK
  rw [hD] at hpwD
  have t1 := OMA.a384930_TS 2 le_rfl 1 es (2 * (2 ^ s * m) - 1) hpwK (fun e he => (hmK e he).1)
    (fun e he => by
      have := Nat.le_of_dvd (by omega) (hmK e he).2
      omega)
  have t2 := OMA.a384930_TS (2 ^ (s + 1)) hM 1 ds (2 * (2 ^ s * m) - 1) hpwD
    (fun e he => (hmD e he).1)
    (fun e he => by
      have := Nat.mul_le_mul_left (2 ^ (s + 1)) (Nat.le_of_dvd (by omega) (hmD e he).2)
      omega)
  rw [← t1, ← t2]
  congr 1
  unfold OMA.a384930_sw
  apply List.map_congr_left
  intro t _
  rw [← hK, ← hD, OMA.a384930_covmap _ _ _ (OMA.a384930_sdnd _),
    OMA.a384930_covmap _ _ _ (OMA.a384930_sdnd _), OMA.a384930_sdfin _ hk1, OMA.a384930_sdfin _ hm1,
    OMA.a384930_CNT m hm _ s]

theorem OMA.a384930_scanb (R : ℕ → ℕ → Bool) (g : ℕ → ℤ) : ∀ (ys : List ℕ) (acc x : ℤ) (last : ℕ),
    OMA.a384930_scan R g (acc + x) last ys = OMA.a384930_bump x (OMA.a384930_scan R g acc last ys)
  | [], acc, x, last => rfl
  | y :: ys, acc, x, last => by
    show (if R last y then (acc + x) :: OMA.a384930_scan R g (g y) y ys
        else OMA.a384930_scan R g (acc + x + g y) y ys) =
      OMA.a384930_bump x (if R last y then acc :: OMA.a384930_scan R g (g y) y ys
        else OMA.a384930_scan R g (acc + g y) y ys)
    by_cases h : R last y = true
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h, show acc + x + g y = acc + g y + x from by ring]
      exact OMA.a384930_scanb R g ys _ x y

theorem OMA.a384930_scanne (R : ℕ → ℕ → Bool) (g : ℕ → ℤ) : ∀ (ys : List ℕ) (acc : ℤ) (last : ℕ),
    OMA.a384930_scan R g acc last ys ≠ []
  | [], acc, last => by
    show [acc] ≠ []
    simp
  | y :: ys, acc, last => by
    show (if R last y then acc :: OMA.a384930_scan R g (g y) y ys
        else OMA.a384930_scan R g (acc + g y) y ys) ≠ []
    by_cases h : R last y = true
    · rw [if_pos h]
      simp
    · rw [if_neg h]
      exact OMA.a384930_scanne R g ys _ y

/-- Add `x` to the last entry. -/
def OMA.a384930_bumpL (x : ℤ) : List ℤ → List ℤ
  | [] => []
  | [a] => [a + x]
  | a :: b :: l => a :: OMA.a384930_bumpL x (b :: l)

theorem OMA.a384930_bLs : ∀ (l : List ℤ) (a x : ℤ),
    OMA.a384930_bumpL x (l ++ [a]) = l ++ [a + x]
  | [], a, x => rfl
  | [b], a, x => rfl
  | b :: c :: l, a, x => by
    show b :: OMA.a384930_bumpL x ((c :: l) ++ [a]) = _
    rw [OMA.a384930_bLs (c :: l) a x]
    rfl

theorem OMA.a384930_brev (S : List ℤ) (x : ℤ) :
    (OMA.a384930_bump x S).reverse = OMA.a384930_bumpL x S.reverse := by
  cases S with
  | nil => rfl
  | cons y ys =>
    show ((y + x) :: ys).reverse = OMA.a384930_bumpL x ((y :: ys).reverse)
    rw [List.reverse_cons, List.reverse_cons, OMA.a384930_bLs]

theorem OMA.a384930_bLc (a x : ℤ) (l : List ℤ) (h : l ≠ []) :
    OMA.a384930_bumpL x (a :: l) = a :: OMA.a384930_bumpL x l := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l => rfl

theorem OMA.a384930_snoc (R : ℕ → ℕ → Bool) (g : ℕ → ℤ) (y : ℕ) :
    ∀ (ys : List ℕ) (acc : ℤ) (last : ℕ),
    OMA.a384930_scan R g acc last (ys ++ [y]) =
      if R (ys.getLastD last) y then OMA.a384930_scan R g acc last ys ++ [g y]
      else OMA.a384930_bumpL (g y) (OMA.a384930_scan R g acc last ys)
  | [], acc, last => by
    show (if R last y then acc :: OMA.a384930_scan R g (g y) y []
        else OMA.a384930_scan R g (acc + g y) y []) =
      (if R last y then [acc] ++ [g y] else OMA.a384930_bumpL (g y) [acc])
    by_cases h : R last y = true
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h]
      rfl
  | y1 :: ys, acc, last => by
    show (if R last y1 then acc :: OMA.a384930_scan R g (g y1) y1 (ys ++ [y])
        else OMA.a384930_scan R g (acc + g y1) y1 (ys ++ [y])) =
      (if R ((y1 :: ys).getLastD last) y then
        (if R last y1 then acc :: OMA.a384930_scan R g (g y1) y1 ys
          else OMA.a384930_scan R g (acc + g y1) y1 ys) ++ [g y]
      else OMA.a384930_bumpL (g y) (if R last y1 then acc :: OMA.a384930_scan R g (g y1) y1 ys
          else OMA.a384930_scan R g (acc + g y1) y1 ys))
    rw [List.getLastD_cons, OMA.a384930_snoc R g y ys, OMA.a384930_snoc R g y ys]
    have hb := OMA.a384930_bLc acc (g y) _ (OMA.a384930_scanne R g ys (g y1) y1)
    cases hA : R last y1 <;> cases hB : R (ys.getLastD y1) y <;>
      simp only [Bool.false_eq_true, if_true, if_false]
    · exact hb.symm
    · rfl

/-- Cluster sums of a whole list. -/
def OMA.a384930_scanL (R : ℕ → ℕ → Bool) (g : ℕ → ℤ) : List ℕ → List ℤ
  | [] => []
  | x :: xs => OMA.a384930_scan R g (g x) x xs

theorem OMA.a384930_glast : ∀ (l : List ℕ) (d a : ℕ), (l ++ [a]).getLastD d = a
  | [], d, a => rfl
  | b :: l, d, a => by
    rw [List.cons_append, List.getLastD_cons]
    exact OMA.a384930_glast l b a

/-- Scanning the reversed list gives the reversed cluster sums. -/
theorem OMA.a384930_srev (R : ℕ → ℕ → Bool) (g : ℕ → ℤ) : ∀ L : List ℕ,
    OMA.a384930_scanL (fun a b => R b a) g L.reverse = (OMA.a384930_scanL R g L).reverse
  | [] => rfl
  | [x] => rfl
  | x :: x2 :: xs => by
    have ih := OMA.a384930_srev R g (x2 :: xs)
    have hcons : (x :: x2 :: xs).reverse = (x2 :: xs).reverse ++ [x] := List.reverse_cons
    obtain ⟨y, ys, hy⟩ : ∃ y ys, (x2 :: xs).reverse = y :: ys := by
      cases h : (x2 :: xs).reverse with
      | nil => simp at h
      | cons y ys => exact ⟨y, ys, rfl⟩
    have hl : ys.getLastD y = x2 := by
      have h1 : (y :: ys).getLastD 0 = x2 := by
        rw [← hy, List.reverse_cons]
        exact OMA.a384930_glast _ _ _
      rwa [List.getLastD_cons] at h1
    have ih' : OMA.a384930_scan (fun a b => R b a) g (g y) y ys =
        (OMA.a384930_scan R g (g x2) x2 xs).reverse := by
      rw [hy] at ih
      exact ih
    rw [hcons, hy]
    show OMA.a384930_scan (fun a b => R b a) g (g y) y (ys ++ [x]) = _
    rw [OMA.a384930_snoc, hl, ih']
    show (if R x x2 then (OMA.a384930_scan R g (g x2) x2 xs).reverse ++ [g x]
        else OMA.a384930_bumpL (g x) (OMA.a384930_scan R g (g x2) x2 xs).reverse) =
      (if R x x2 then g x :: OMA.a384930_scan R g (g x2) x2 xs
        else OMA.a384930_scan R g (g x + g x2) x2 xs).reverse
    by_cases h : R x x2 = true
    · rw [if_pos h, if_pos h, List.reverse_cons]
    · rw [if_neg h, if_neg h, add_comm, OMA.a384930_scanb, OMA.a384930_brev]

theorem OMA.a384930_smap (R : ℕ → ℕ → Bool) (g : ℕ → ℤ) (σ : ℕ → ℕ) :
    ∀ (ys : List ℕ) (acc : ℤ) (last : ℕ),
    OMA.a384930_scan R g acc (σ last) (ys.map σ) =
      OMA.a384930_scan (fun a b => R (σ a) (σ b)) (fun y => g (σ y)) acc last ys
  | [], acc, last => rfl
  | y :: ys, acc, last => by
    show (if R (σ last) (σ y) then acc :: OMA.a384930_scan R g (g (σ y)) (σ y) (ys.map σ)
        else OMA.a384930_scan R g (acc + g (σ y)) (σ y) (ys.map σ)) =
      (if R (σ last) (σ y) then
        acc :: OMA.a384930_scan (fun a b => R (σ a) (σ b)) (fun y => g (σ y)) (g (σ y)) y ys
        else OMA.a384930_scan (fun a b => R (σ a) (σ b)) (fun y => g (σ y)) (acc + g (σ y)) y ys)
    rw [OMA.a384930_smap R g σ ys, OMA.a384930_smap R g σ ys]

theorem OMA.a384930_scong (R1 R2 : ℕ → ℕ → Bool) (g1 g2 : ℕ → ℤ) (P : ℕ → Prop)
    (HR : ∀ x y, P x → P y → x < y → R1 x y = R2 x y) (Hg : ∀ x, P x → g1 x = g2 x) :
    ∀ (ys : List ℕ) (acc : ℤ) (last : ℕ), (last :: ys).Pairwise (· < ·) →
      (∀ x ∈ last :: ys, P x) →
      OMA.a384930_scan R1 g1 acc last ys = OMA.a384930_scan R2 g2 acc last ys := by
  intro ys
  induction ys with
  | nil => intro acc last _ _; rfl
  | cons y ys ih =>
    intro acc last hpw hP
    have hly : last < y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    have hpw' := (List.pairwise_cons.mp hpw).2
    have hP' : ∀ x ∈ y :: ys, P x := fun x hx => hP x (List.mem_cons_of_mem _ hx)
    show (if R1 last y then acc :: OMA.a384930_scan R1 g1 (g1 y) y ys
        else OMA.a384930_scan R1 g1 (acc + g1 y) y ys) =
      (if R2 last y then acc :: OMA.a384930_scan R2 g2 (g2 y) y ys
        else OMA.a384930_scan R2 g2 (acc + g2 y) y ys)
    rw [HR last y (hP last List.mem_cons_self) (hP' y List.mem_cons_self) hly,
      Hg y (hP' y List.mem_cons_self), ih _ _ hpw' hP', ih _ _ hpw' hP']

theorem OMA.a384930_sadd (R : ℕ → ℕ → Bool) (g1 g2 : ℕ → ℤ) :
    ∀ (ys : List ℕ) (acc1 acc2 : ℤ) (last : ℕ),
    List.zipWith (· + ·) (OMA.a384930_scan R g1 acc1 last ys) (OMA.a384930_scan R g2 acc2 last ys) =
      OMA.a384930_scan R (fun y => g1 y + g2 y) (acc1 + acc2) last ys
  | [], acc1, acc2, last => rfl
  | y :: ys, acc1, acc2, last => by
    show List.zipWith (· + ·)
        (if R last y then acc1 :: OMA.a384930_scan R g1 (g1 y) y ys
          else OMA.a384930_scan R g1 (acc1 + g1 y) y ys)
        (if R last y then acc2 :: OMA.a384930_scan R g2 (g2 y) y ys
          else OMA.a384930_scan R g2 (acc2 + g2 y) y ys) =
      (if R last y then (acc1 + acc2) :: OMA.a384930_scan R (fun y => g1 y + g2 y) (g1 y + g2 y) y ys
        else OMA.a384930_scan R (fun y => g1 y + g2 y) (acc1 + acc2 + (g1 y + g2 y)) y ys)
    by_cases h : R last y = true
    · rw [if_pos h, if_pos h, if_pos h, List.zipWith_cons_cons, OMA.a384930_sadd R g1 g2 ys]
    · rw [if_neg h, if_neg h, if_neg h, OMA.a384930_sadd R g1 g2 ys,
        show acc1 + g1 y + (acc2 + g2 y) = acc1 + acc2 + (g1 y + g2 y) from by ring]

theorem OMA.a384930_smul (R : ℕ → ℕ → Bool) (g : ℕ → ℤ) (c : ℤ) :
    ∀ (ys : List ℕ) (acc : ℤ) (last : ℕ),
    (OMA.a384930_scan R g acc last ys).map (c * ·) =
      OMA.a384930_scan R (fun y => c * g y) (c * acc) last ys
  | [], acc, last => rfl
  | y :: ys, acc, last => by
    show (if R last y then acc :: OMA.a384930_scan R g (g y) y ys
        else OMA.a384930_scan R g (acc + g y) y ys).map (c * ·) =
      (if R last y then (c * acc) :: OMA.a384930_scan R (fun y => c * g y) (c * g y) y ys
        else OMA.a384930_scan R (fun y => c * g y) (c * acc + c * g y) y ys)
    by_cases h : R last y = true
    · rw [if_pos h, if_pos h, List.map_cons, OMA.a384930_smul R g c ys]
    · rw [if_neg h, if_neg h, OMA.a384930_smul R g c ys, mul_add]

theorem OMA.a384930_sd (B : ℕ) : ∀ (ys cur : List ℕ) (last : ℕ),
    (splitDenseAux B cur last ys).map (fun C => ((C.sum : ℕ) : ℤ)) =
      OMA.a384930_scan (fun a b => decide (B * a < b)) (fun e => (e : ℤ)) ((cur.sum : ℕ) : ℤ) last ys
  | [], cur, last => by
    show [((cur.reverse.sum : ℕ) : ℤ)] = [((cur.sum : ℕ) : ℤ)]
    rw [List.sum_reverse]
  | d :: ds, cur, last => by
    show ((if B * last < d then cur.reverse :: splitDenseAux B [d] d ds
        else splitDenseAux B (d :: cur) d ds).map (fun C => ((C.sum : ℕ) : ℤ))) =
      (if decide (B * last < d) = true then
        ((cur.sum : ℕ) : ℤ) :: OMA.a384930_scan (fun a b => decide (B * a < b)) (fun e => (e : ℤ)) (d : ℤ) d ds
        else OMA.a384930_scan (fun a b => decide (B * a < b)) (fun e => (e : ℤ))
          (((cur.sum : ℕ) : ℤ) + (d : ℤ)) d ds)
    by_cases h : B * last < d
    · rw [if_pos h, if_pos (decide_eq_true h), List.map_cons, OMA.a384930_sd B ds [d] d,
        List.sum_reverse]
      simp
    · rw [if_neg h, if_neg (by simpa using h), OMA.a384930_sd B ds (d :: cur) d, List.sum_cons]
      push_cast
      rw [add_comm]

theorem OMA.a384930_gapc (M x c y c' : ℕ) (he : x * c = y * c') (hx1 : 1 ≤ x) (hc'1 : 1 ≤ c') :
    M * c' < c ↔ M * x < y := by
  constructor
  · intro h
    by_contra hge
    have h3 : c * x ≤ (M * c') * x := by
      calc c * x = y * c' := by rw [← he]; ring
        _ ≤ (M * x) * c' := Nat.mul_le_mul_right c' (by omega)
        _ = M * c' * x := by ring
    have := Nat.le_of_mul_le_mul_right h3 hx1
    omega
  · intro h
    have h3 : M * c' * x < c * x := by
      calc M * c' * x = c' * (M * x) := by ring
        _ < c' * y := Nat.mul_lt_mul_of_pos_left h hc'1
        _ = c * x := by rw [Nat.mul_comm c x, he]; ring
    exact Nat.lt_of_mul_lt_mul_right h3

theorem OMA.a384930_cc (x c y c' : ℕ) (he : x * c = y * c') (hx1 : 1 ≤ x) (h : x < y) (hm : 1 ≤ x * c) :
    1 ≤ c' ∧ c' < c := by
  have hc'1 : 1 ≤ c' := by
    rcases Nat.eq_zero_or_pos c' with h0 | h0
    · rw [h0, Nat.mul_zero] at he
      omega
    · exact h0
  refine ⟨hc'1, ?_⟩
  by_contra hc
  have h1 : x * c ≤ x * c' := Nat.mul_le_mul_left x (by omega)
  have h2 : x * c' < y * c' := Nat.mul_lt_mul_of_pos_right h hc'1
  omega

theorem OMA.a384930_sdrev (m : ℕ) (hm1 : 1 ≤ m) :
    (sortedDivisors m).reverse = (sortedDivisors m).map (fun d => m / d) := by
  have hpw := OMA.a384930_sdpw m
  have hmem := fun x => OMA.a384930_sdmem m x hm1
  have pw2 : ((sortedDivisors m).map (fun d => m / d)).Pairwise (· > ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hpw
    obtain ⟨ha1, c, rfl⟩ := (hmem a).mp ha
    obtain ⟨hb1, c', hc'⟩ := (hmem b).mp hb
    have := OMA.a384930_cc a c b c' hc' ha1 hab hm1
    show a * c / b < a * c / a
    rw [Nat.mul_div_cancel_left c ha1, hc', Nat.mul_div_cancel_left c' hb1]
    exact this.2
  apply List.Perm.eq_of_pairwise (le := (· > ·))
  · intro a b _ _ h1 h2
    omega
  · rw [List.pairwise_reverse]
    exact hpw
  · exact pw2
  · rw [List.perm_ext_iff_of_nodup (List.nodup_reverse.mpr (OMA.a384930_sdnd m))
      (pw2.imp (fun h => Nat.ne_of_gt h))]
    intro x
    rw [List.mem_reverse, List.mem_map]
    constructor
    · intro hx
      have h := (hmem x).mp hx
      exact ⟨m / x, (hmem _).mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) h.2) h.1,
        Nat.div_dvd_of_dvd h.2⟩, Nat.div_div_self h.2 (by omega)⟩
    · rintro ⟨d, hd, rfl⟩
      have h := (hmem d).mp hd
      exact (hmem _).mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) h.2) h.1, Nat.div_dvd_of_dvd h.2⟩

/-- Reversing the cluster sums amounts to replacing each divisor by its conjugate. -/
theorem OMA.a384930_T3 (s m : ℕ) (hm : m % 2 = 1) (ds : List ℕ) (hD : sortedDivisors m = 1 :: ds)
    (w : ℕ → ℤ) :
    (OMA.a384930_scan (fun a b => decide (2 ^ (s + 1) * a < b)) w (w 1) 1 ds).reverse =
      OMA.a384930_scan (fun a b => decide (2 ^ (s + 1) * a < b)) (fun d => w (m / d)) (w (m / 1)) 1 ds := by
  have hm1 : 1 ≤ m := by omega
  have hpw := OMA.a384930_sdpw m
  have hmem : ∀ x ∈ (1 :: ds), 1 ≤ x ∧ x ∣ m := fun x hx => by
    rw [← hD] at hx
    exact (OMA.a384930_sdmem m x hm1).mp hx
  have h1 := OMA.a384930_srev (fun a b => decide (2 ^ (s + 1) * a < b)) w (sortedDivisors m)
  rw [OMA.a384930_sdrev m hm1, hD] at h1
  rw [hD] at hpw
  have h2 : OMA.a384930_scan (fun a b => decide (2 ^ (s + 1) * b < a)) w (w (m / 1)) (m / 1)
      (ds.map (fun d => m / d)) =
      (OMA.a384930_scan (fun a b => decide (2 ^ (s + 1) * a < b)) w (w 1) 1 ds).reverse := h1
  rw [OMA.a384930_smap] at h2
  rw [← h2]
  refine OMA.a384930_scong _ _ _ _ (fun x => 1 ≤ x ∧ x ∣ m) (fun x y hx hy hxy => ?_)
    (fun _ _ => rfl) ds _ 1 hpw hmem
  obtain ⟨hx1, c, rfl⟩ := hx
  obtain ⟨hy1, c', hc'⟩ := hy
  have hcc := OMA.a384930_cc x c y c' hc' hx1 hxy hm1
  show decide (2 ^ (s + 1) * (x * c / y) < x * c / x) = decide (2 ^ (s + 1) * x < y)
  rw [Nat.mul_div_cancel_left c hx1, hc', Nat.mul_div_cancel_left c' hy1]
  exact decide_eq_decide.mpr (OMA.a384930_gapc _ x c y c' hc' hx1 hcc.1)

theorem OMA.a384930_scomb (R : ℕ → ℕ → Bool) (g1 g2 : ℕ → ℤ) (c1 c2 : ℤ) :
    ∀ (ys : List ℕ) (acc1 acc2 : ℤ) (last : ℕ),
    List.zipWith (fun p z => c1 * p + c2 * z) (OMA.a384930_scan R g1 acc1 last ys)
        (OMA.a384930_scan R g2 acc2 last ys) =
      OMA.a384930_scan R (fun y => c1 * g1 y + c2 * g2 y) (c1 * acc1 + c2 * acc2) last ys
  | [], acc1, acc2, last => rfl
  | y :: ys, acc1, acc2, last => by
    show List.zipWith (fun p z => c1 * p + c2 * z)
        (if R last y then acc1 :: OMA.a384930_scan R g1 (g1 y) y ys
          else OMA.a384930_scan R g1 (acc1 + g1 y) y ys)
        (if R last y then acc2 :: OMA.a384930_scan R g2 (g2 y) y ys
          else OMA.a384930_scan R g2 (acc2 + g2 y) y ys) =
      (if R last y then (c1 * acc1 + c2 * acc2) ::
          OMA.a384930_scan R (fun y => c1 * g1 y + c2 * g2 y) (c1 * g1 y + c2 * g2 y) y ys
        else OMA.a384930_scan R (fun y => c1 * g1 y + c2 * g2 y)
          (c1 * acc1 + c2 * acc2 + (c1 * g1 y + c2 * g2 y)) y ys)
    by_cases h : R last y = true
    · rw [if_pos h, if_pos h, if_pos h, List.zipWith_cons_cons, OMA.a384930_scomb R g1 g2 c1 c2 ys]
    · rw [if_neg h, if_neg h, if_neg h, OMA.a384930_scomb R g1 g2 c1 c2 ys,
        show c1 * (acc1 + g1 y) + c2 * (acc2 + g2 y) =
          c1 * acc1 + c2 * acc2 + (c1 * g1 y + c2 * g2 y) from by ring]

theorem OMA.solution : type_of% @OMA.S_oeis_a384930.main := by
  intro n hn
  obtain ⟨s, m, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  have hm : m % 2 = 1 := Nat.odd_iff.mp hodd
  have hm1 : 1 ≤ m := by omega
  have hk1 : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) hm1
  obtain ⟨ds, hD⟩ := OMA.a384930_sdhead m hm1
  obtain ⟨es, hK⟩ := OMA.a384930_sdhead (2 ^ s * m) hk1
  have hpwD := OMA.a384930_sdpw m
  have hmD : ∀ x ∈ (1 :: ds), 1 ≤ x ∧ x ∣ m := fun x hx => by
    rw [← hD] at hx
    exact (OMA.a384930_sdmem m x hm1).mp hx
  rw [hD] at hpwD
  have hrow : (a384149Row (2 ^ s * m)).map (fun a : ℕ => (a : ℤ)) =
      OMA.a384930_scan (fun a b => decide (2 ^ (s + 1) * a < b))
        (fun d => ((2 ^ (s + 1) * d : ℕ) : ℤ) - d) (((2 ^ (s + 1) * 1 : ℕ) : ℤ) - (1 : ℕ)) 1 ds := by
    unfold a384149Row
    rw [hK]
    show ((splitDenseAux 2 [1] 1 es).map List.sum).map (fun a : ℕ => (a : ℤ)) = _
    rw [List.map_map]
    have h1 := OMA.a384930_sd 2 es [1] 1
    have hfun : (fun e : ℕ => (e : ℤ)) = (fun e : ℕ => ((2 * e : ℕ) : ℤ) - e) := by
      funext e
      push_cast
      ring
    have ha : (([1].sum : ℕ) : ℤ) = ((2 * 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) := by norm_num
    rw [hfun, ha] at h1
    exact h1.trans (OMA.a384930_T2 s m hm es ds hK hD)
  have hz : List.zipWith (fun (p : ℤ) (a : ℕ) => 2 * p - (a : ℤ)) (srsPartsList (2 ^ s * m))
      (a384149Row (2 ^ s * m)) =
      List.zipWith (fun p z => 2 * p + (-1) * z) (srsPartsList (2 ^ s * m))
        ((a384149Row (2 ^ s * m)).map (fun a : ℕ => (a : ℤ))) := by
    rw [List.zipWith_map_right]
    congr 1
    funext p a
    ring
  have key : ∀ x, 1 ≤ x ∧ x ∣ m →
      (((2 ^ (s + 1) * (m / x) : ℕ) : ℤ) - ((m / x : ℕ) : ℤ)) =
      2 * (OMA.a384930_Az s m x - OMA.a384930_Bz s m x) + (-1) * (((2 ^ (s + 1) * x : ℕ) : ℤ) - x) := by
    intro x hx
    rw [(OMA.a384930_Jposm s m x hm hx.2 hx.1).2]
    push_cast
    ring
  show ((a384149Row (2 ^ s * m)).reverse).map (fun x : ℕ => (x : ℤ)) = _
  rw [hz, List.map_reverse, hrow, OMA.a384930_T3 s m hm ds hD, OMA.a384930_parts s m hm ds hD,
    OMA.a384930_scomb, key 1 ⟨le_rfl, one_dvd m⟩]
  exact OMA.a384930_scong _ _ _ _ (fun x => 1 ≤ x ∧ x ∣ m) (fun _ _ _ _ _ => rfl) key ds _ 1 hpwD hmD
