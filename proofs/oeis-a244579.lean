import OMAStatements.S_oeis_a244579

open OMA.S_oeis_a244579

namespace Z

abbrev A5 := srsLegTail

/-- Sums of the maximal runs of positive entries. -/
def Y (A : ℤ) : List ℤ → List ℤ
  | [] => if 0 < A then [A] else []
  | x :: xs =>
      if 0 < x then Y (A + x) xs
      else (if 0 < A then [A] else []) ++ Y 0 xs

/-- Add `x` to the first entry. -/
def e0 (x : ℤ) : List ℤ → List ℤ
  | [] => []
  | y :: ys => (y + x) :: ys

theorem f0 : ∀ (R : List ℤ) (A x : ℤ), 0 < A → 0 ≤ x →
    Y (A + x) R = e0 x (Y A R)
  | [], A, x, h, X => by
    show (if 0 < A + x then [A + x] else []) = e0 x (if 0 < A then [A] else [])
    rw [if_pos (by omega), if_pos h]
    rfl
  | r :: R, A, x, h, X => by
    show (if 0 < r then Y (A + x + r) R
        else (if 0 < A + x then [A + x] else []) ++ Y 0 R) =
      e0 x (if 0 < r then Y (A + r) R
        else (if 0 < A then [A] else []) ++ Y 0 R)
    by_cases hr : 0 < r
    · rw [if_pos hr, if_pos hr, show A + x + r = A + r + x from by ring]
      exact f0 R (A + r) x (by omega) X
    · rw [if_neg hr, if_neg hr, if_pos (by omega), if_pos h]
      rfl

theorem g0 (f : ℕ → ℤ) (p r : ℕ) :
    (List.range (p + r)).map f = (List.range p).map f ++ (List.range r).map (fun t => f (p + t)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

/-- A positive prefix is absorbed into the accumulator. -/
theorem P : ∀ (p : ℕ) (f : ℕ → ℤ) (A : ℤ) (R : List ℤ), (∀ t, t < p → 0 < f t) →
    Y A ((List.range p).map f ++ R) =
      Y (A + ∑ t ∈ Finset.range p, f t) R := by
  intro p
  induction p with
  | zero => intro f A R _; simp
  | succ p ih =>
    intro f A R h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    show (if 0 < f 0 then Y (A + f 0) ((List.range p).map (f ∘ Nat.succ) ++ R)
      else _) = _
    rw [if_pos (h 0 (by omega)), ih (f ∘ Nat.succ) (A + f 0) R (fun t O => h (t + 1) (by omega)),
      Finset.sum_range_succ']
    congr 1
    simp only [Function.comp, Nat.succ_eq_add_one]
    ring

/-- A non-positive prefix is skipped. -/
theorem Z : ∀ (p : ℕ) (f : ℕ → ℤ) (R : List ℤ), (∀ t, t < p → f t ≤ 0) →
    Y 0 ((List.range p).map f ++ R) = Y 0 R := by
  intro p
  induction p with
  | zero => intro f R _; simp
  | succ p ih =>
    intro f R h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    show (if 0 < f 0 then _ else (if (0 : ℤ) < 0 then [0] else []) ++
      Y 0 ((List.range p).map (f ∘ Nat.succ) ++ R)) = _
    rw [if_neg (by have := h 0 (by omega); omega), if_neg (by norm_num), List.nil_append]
    exact ih (f ∘ Nat.succ) R (fun t O => h (t + 1) (by omega))

/-- A non-empty non-positive block closes the current part. -/
theorem i0 (p : ℕ) (f : ℕ → ℤ) (A : ℤ) (R : List ℤ) (G0 : 0 < A)
    (h : ∀ t, t < p + 1 → f t ≤ 0) :
    Y A ((List.range (p + 1)).map f ++ R) = A :: Y 0 R := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
  show (if 0 < f 0 then _ else (if 0 < A then [A] else []) ++
    Y 0 ((List.range p).map (f ∘ Nat.succ) ++ R)) = _
  rw [if_neg (by have := h 0 (by omega); omega), if_pos G0,
    Z p (f ∘ Nat.succ) R (fun t O => h (t + 1) (by omega))]
  rfl

theorem j0 (r : ℕ) (f : ℕ → ℤ) (A : ℤ) (G0 : 0 < A) (h : ∀ t, t < r → f t ≤ 0) :
    Y A ((List.range r).map f) = [A] := by
  cases r with
  | zero =>
    show (if 0 < A then [A] else []) = [A]
    rw [if_pos G0]
  | succ r =>
    have := i0 r f A [] G0 h
    rw [List.append_nil] at this
    rw [this]
    rfl

/-- Number of intervals `(b, a]` of the list containing `z`. -/
def V : List (ℤ × ℤ) → ℤ → ℤ
  | [], _ => 0
  | q :: J, z => (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + V J z

/-- Intervals listed with strictly decreasing end points. -/
def k0 : List (ℤ × ℤ) → Prop
  | [] => True
  | [q] => q.1 < q.2
  | q :: q' :: r => q.1 < q.2 ∧ q'.2 < q.2 ∧ q'.1 < q.1 ∧ k0 (q' :: r)

/-- Sums of the lengths of the clusters of intervals. -/
def l0 : ℤ → ℤ → List (ℤ × ℤ) → List ℤ
  | A, _, [] => [A]
  | A, bl, q :: r => if q.2 < bl then A :: l0 (q.2 - q.1) q.1 r
      else l0 (A + (q.2 - q.1)) q.1 r

theorem m0 : ∀ (r : List (ℤ × ℤ)) (A bl x : ℤ),
    l0 (A + x) bl r = e0 x (l0 A bl r)
  | [], A, bl, x => rfl
  | q :: r, A, bl, x => by
    show (if q.2 < bl then (A + x) :: l0 (q.2 - q.1) q.1 r
        else l0 (A + x + (q.2 - q.1)) q.1 r) =
      e0 x (if q.2 < bl then A :: l0 (q.2 - q.1) q.1 r
        else l0 (A + (q.2 - q.1)) q.1 r)
    by_cases h : q.2 < bl
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h, show A + x + (q.2 - q.1) = A + (q.2 - q.1) + x from by ring]
      exact m0 r _ _ x

theorem n0 : ∀ (J : List (ℤ × ℤ)) (q0 : ℤ × ℤ), k0 (q0 :: J) →
    ∀ q ∈ q0 :: J, q.2 ≤ q0.2 ∧ q.1 ≤ q0.1 ∧ q.1 < q.2
  | [], q0, h => by
    intro q S
    rw [List.mem_singleton] at S
    subst S
    exact ⟨le_rfl, le_rfl, h⟩
  | q1 :: J, q0, h => by
    obtain ⟨K, W, h3, h4⟩ := h
    intro q S
    rcases List.mem_cons.mp S with rfl | S
    · exact ⟨le_rfl, le_rfl, K⟩
    · have := n0 J q1 h4 q S
      exact ⟨by omega, by omega, this.2.2⟩

theorem o0 (J : List (ℤ × ℤ)) (z : ℤ) (h : ∀ q ∈ J, q.2 < z) :
    V J z = 0 := by
  induction J with
  | nil => rfl
  | cons q J ih =>
    show (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + V J z = 0
    rw [if_neg (by have := h q List.mem_cons_self; omega),
      ih (fun q' S' => h q' (List.mem_cons_of_mem _ S'))]
    rfl

theorem p0 (J : List (ℤ × ℤ)) (z : ℤ) : 0 ≤ V J z := by
  induction J with
  | nil => exact le_rfl
  | cons q J ih =>
    show 0 ≤ (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + V J z
    split_ifs <;> omega

/-- The sweep of an interval list: the coverage at `hi, hi - 1, ...`. -/
def sw (I : List (ℤ × ℤ)) (hi : ℤ) (n : ℕ) : List ℤ :=
  (List.range n).map (fun t : ℕ => V I (hi - (t : ℤ)))

theorem r0 (p : ℕ) (f : ℕ → ℤ) (h : ∀ t, t < p → f t = 1) :
    ∑ t ∈ Finset.range p, f t = p := by
  rw [Finset.sum_congr rfl (fun t O => h t (Finset.mem_range.mp O))]
  simp

/-- The Y1 of a sweep are the cluster sums. -/
theorem AT : ∀ (I : List (ℤ × ℤ)) (b a : ℤ) (n : ℕ), k0 ((b, a) :: I) →
    (∀ q ∈ (b, a) :: I, a - q.1 ≤ n) →
    Y 0 (sw ((b, a) :: I) a n) = l0 (a - b) b I := by
  intro I
  induction I with
  | nil =>
    intro b a n C0 hn
    have Z0 : b < a := C0
    have hn' := hn (b, a) List.mem_cons_self
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - b by omega)
    obtain ⟨r, rfl⟩ : ∃ r, n = p + r := ⟨n - p, by omega⟩
    unfold sw
    rw [g0, P p _ 0 _ (fun t O => by
        show 0 < (if b < a - (t : ℤ) ∧ a - (t : ℤ) ≤ a then (1 : ℤ) else 0) + 0
        rw [if_pos (by omega)]
        norm_num),
      r0 p _ (fun t O => by
        show (if b < a - (t : ℤ) ∧ a - (t : ℤ) ≤ a then (1 : ℤ) else 0) + 0 = 1
        rw [if_pos (by omega)]
        norm_num),
      j0 r _ _ (by omega) (fun t O => by
        show (if b < a - ((p + t : ℕ) : ℤ) ∧ a - ((p + t : ℕ) : ℤ) ≤ a then (1 : ℤ) else 0) + 0 ≤ 0
        rw [if_neg (by push_cast; omega)]
        norm_num)]
    show [(0 : ℤ) + p] = [a - b]
    rw [hp]
    simp
  | cons q2 I' ih =>
    intro b a n C0 hn
    obtain ⟨N, C⟩ := q2
    obtain ⟨Z0, a0, b0, H0⟩ := C0
    simp only at Z0 a0 b0
    have K0 := n0 I' (N, C) H0
    have hb2a2 : N < C := (K0 (N, C) List.mem_cons_self).2.2
    have hJ0 : ∀ z : ℤ, C < z → V ((N, C) :: I') z = 0 := fun z hz =>
      o0 _ z (fun q S => by have := (K0 q S).1; simp only at this; omega)
    have hJ1 : ∀ z : ℤ, N < z → z ≤ C → 0 < V ((N, C) :: I') z := by
      intro z K W
      show 0 < (if N < z ∧ z ≤ C then (1 : ℤ) else 0) + V I' z
      rw [if_pos ⟨K, W⟩]
      have := p0 I' z
      omega
    have M0 : ∀ z : ℤ, V ((b, a) :: (N, C) :: I') z =
        (if b < z ∧ z ≤ a then 1 else 0) + V ((N, C) :: I') z := fun z => rfl
    have U0 := hn (N, C) (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only at U0
    by_cases hgap : C < b
    · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - b by omega)
      obtain ⟨g, hg⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - C - 1 by omega)
      obtain ⟨n'', rfl⟩ : ∃ n'', n = p + ((g + 1) + n'') := ⟨n - p - (g + 1), by omega⟩
      have L0 := ih N C n'' H0 (fun q S => by
        have := hn q (List.mem_cons_of_mem _ S)
        push_cast at this
        omega)
      unfold sw at L0 ⊢
      rw [g0, g0, P p _ 0 _ (fun t O => by
          rw [M0, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        r0 p _ (fun t O => by
          rw [M0, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        i0 g _ _ _ (by omega) (fun t O => by
          show V ((b, a) :: (N, C) :: I') (a - ((p + t : ℕ) : ℤ)) ≤ 0
          rw [M0, if_neg (by push_cast; omega), hJ0 _ (by push_cast; omega)]
          norm_num)]
      have hcg : (List.range n'').map (fun t => V ((b, a) :: (N, C) :: I')
          (a - ((p + (g + 1 + t) : ℕ) : ℤ))) =
          (List.range n'').map (fun t : ℕ => V ((N, C) :: I') (C - (t : ℤ))) := by
        apply List.map_congr_left
        intro t _
        rw [M0, if_neg (by push_cast; omega), zero_add]
        congr 1
        push_cast
        omega
      rw [hcg, L0]
      show (0 + (p : ℤ)) :: _ = (if C < b then (a - b) :: l0 (C - N) N I'
        else l0 (a - b + (C - N)) N I')
      rw [if_pos hgap, hp, zero_add]
    · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - C by omega)
      obtain ⟨o, hk1⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ C - b by omega)
      obtain ⟨n'', rfl⟩ : ∃ n'', n = p + ((o + 1) + n'') := ⟨n - p - (o + 1), by omega⟩
      have L0 := ih N C ((o + 1) + n'') H0 (fun q S => by
        have := hn q (List.mem_cons_of_mem _ S)
        push_cast at this ⊢
        omega)
      unfold sw at L0 ⊢
      have I0 : ∀ t, t < o + 1 → 0 < V ((N, C) :: I') (C - (t : ℤ)) :=
        fun t O => hJ1 _ (by omega) (by omega)
      rw [g0, P (o + 1) _ 0 _ I0] at L0
      rw [g0, g0, P p _ 0 _ (fun t O => by
          rw [M0, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        r0 p _ (fun t O => by
          rw [M0, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        P (o + 1) _ _ _ (fun t O => by
          show 0 < V ((b, a) :: (N, C) :: I') (a - ((p + t : ℕ) : ℤ))
          rw [M0]
          have := hJ1 (a - ((p + t : ℕ) : ℤ)) (by push_cast; omega) (by push_cast; omega)
          split_ifs <;> omega)]
      have hcg : (List.range n'').map (fun t => V ((b, a) :: (N, C) :: I')
          (a - ((p + (o + 1 + t) : ℕ) : ℤ))) =
          (List.range n'').map (fun t => V ((N, C) :: I')
            (C - ((o + 1 + t : ℕ) : ℤ))) := by
        apply List.map_congr_left
        intro t _
        rw [M0, if_neg (by push_cast; omega), zero_add]
        congr 1
        push_cast
        omega
      have hsum : ∑ t ∈ Finset.range (o + 1), V ((b, a) :: (N, C) :: I')
          (a - ((p + t : ℕ) : ℤ)) =
          ∑ t ∈ Finset.range (o + 1), V ((N, C) :: I') (C - (t : ℤ)) + o := by
        have e : ∀ t ∈ Finset.range (o + 1), V ((b, a) :: (N, C) :: I')
            (a - ((p + t : ℕ) : ℤ)) =
            V ((N, C) :: I') (C - (t : ℤ)) + (if t < o then 1 else 0) := by
          intro t O
          rw [Finset.mem_range] at O
          rw [M0, show a - ((p + t : ℕ) : ℤ) = C - (t : ℤ) from by push_cast; omega]
          by_cases h : t < o
          · rw [if_pos (by omega), if_pos h]
            ring
          · rw [if_neg (by omega), if_neg h]
            ring
        have hind : ∑ x ∈ Finset.range (o + 1), (if x < o then (1 : ℤ) else 0) = o := by
          rw [Finset.sum_range_succ, if_neg (lt_irrefl o), add_zero,
            r0 o _ (fun t O => by rw [if_pos O])]
        rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, hind]
      have hpos : 0 < ∑ t ∈ Finset.range (o + 1),
          V ((N, C) :: I') (C - (t : ℤ)) :=
        Finset.sum_pos (fun t O => I0 t (Finset.mem_range.mp O)) ⟨0, by simp⟩
      rw [hcg, hsum, show (0 : ℤ) + (p : ℤ) + (∑ t ∈ Finset.range (o + 1),
          V ((N, C) :: I') (C - (t : ℤ)) + (o : ℤ)) =
          (0 + ∑ t ∈ Finset.range (o + 1), V ((N, C) :: I') (C - (t : ℤ))) +
            (a - b) from by omega,
        f0 _ _ _ (by omega) (by omega), L0, ← m0]
      show _ = (if C < b then (a - b) :: l0 (C - N) N I'
        else l0 (a - b + (C - N)) N I')
      rw [if_neg hgap, add_comm]

theorem s0 (j : ℕ) :
    srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧ 2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  have K := Nat.sqrt_le' (8 * j + 1)
  have W := Nat.lt_succ_sqrt' (8 * j + 1)
  generalize Nat.sqrt (8 * j + 1) = s at K W
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at W
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, r = (s - 1) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have a1 : 2 * r + 1 ≤ s := by omega
  have C : s + 1 ≤ 2 * r + 3 := by omega
  have b1 := Nat.mul_le_mul a1 a1
  have N := Nat.mul_le_mul C C
  simp only [Nat.succ_eq_add_one] at W
  constructor <;> nlinarith

theorem le (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨K, W⟩ := s0 j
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

/-- Position `q` (counted from the centre) lies in r0 of the legs `k, k+1, ...`. -/
theorem t0 (n k q : ℕ) (hk : 1 ≤ k) (S : 1 ≤ q) :
    q ≤ A5 n k ↔ k * (k + 2 * q - 1) ≤ 2 * n := by
  unfold A5 srsLegTail
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have e1 : c + 1 + 2 * (p + 1) - 1 = c + 2 * p + 2 := by omega
  rw [e1]
  obtain ⟨t, O⟩ := Nat.even_mul_succ_self (c + 1)
  have hL : (c + 1) * (c + 2 * p + 2) = (c + 1) * (c + 1 + 1) + 2 * (p * (c + 1)) := by ring
  by_cases h : 1 ≤ c + 1 ∧ (c + 1) * (c + 1 + 1) ≤ 2 * n
  · rw [if_pos h, Nat.le_div_iff_mul_le (by omega : 0 < 2 * (c + 1))]
    have hP : (p + 1) * (2 * (c + 1)) = 2 * (p * (c + 1)) + 2 * (c + 1) := by ring
    rw [hP, hL]
    have W := h.2
    generalize (c + 1) * (c + 1 + 1) = R at O W ⊢
    generalize p * (c + 1) = M
    omega
  · rw [if_neg h]
    constructor
    · intro U
      omega
    · intro U
      exfalso
      apply h
      refine ⟨by omega, ?_⟩
      rw [hL] at U
      omega

theorem u0 (n k : ℕ) (hk : 1 ≤ k) : A5 n (k + 1) ≤ A5 n k := by
  rcases Nat.eq_zero_or_pos (A5 n (k + 1)) with h | h
  · omega
  · have K := (t0 n (k + 1) _ (by omega) h).mp le_rfl
    apply (t0 n k _ hk h).mpr
    refine le_trans ?_ K
    exact Nat.mul_le_mul (by omega) (by omega)

theorem v0 (n lo : ℕ) (hlo : 1 ≤ lo) (m : ℕ) (h : lo ≤ m) :
    A5 n m ≤ A5 n lo := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m E ih => exact le_trans (u0 n m (by omega)) ih

theorem eq (x y : ℕ) (h : ∀ q, 1 ≤ q → (q ≤ x ↔ q ≤ y)) : x = y := by
  apply Nat.le_antisymm
  · rcases Nat.eq_zero_or_pos x with U | U
    · omega
    · exact (h x U).mp le_rfl
  · rcases Nat.eq_zero_or_pos y with U | U
    · omega
    · exact (h y U).mpr le_rfl

theorem T0 (n k : ℕ) (h : 2 * n < k * (k + 1)) : A5 n k = 0 := by
  unfold A5 srsLegTail
  rw [if_neg (by omega)]

/-- Every part is at least `B` as soon as every positive run of the list has at least `B` entries
(`c` entries of the current run, with sum `A`, have already been read). -/

theorem w0 (f : ℕ → ℕ) (g : ℕ → ℤ) (r : ℕ) :
    (((List.range r).map fun idx => List.replicate (f (idx + 1)) (g (idx + 1))).flatten).length =
      ∑ i ∈ Finset.range r, f (i + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
      Finset.sum_range_succ]
    simp

/-- Entry `t` of a list of blocks lies in block `j + 1` when `t` is between the partial sums. -/
theorem x0 (f : ℕ → ℕ) (g : ℕ → ℤ) : ∀ r j t : ℕ, j < r →
    ∑ i ∈ Finset.range j, f (i + 1) ≤ t → t < ∑ i ∈ Finset.range (j + 1), f (i + 1) →
    (((List.range r).map fun idx => List.replicate (f (idx + 1)) (g (idx + 1))).flatten).getD t 0 =
      g (j + 1) := by
  intro r
  induction r with
  | zero => intro j t hj; omega
  | succ r ih =>
    intro j t hj K W
    rw [List.range_succ, List.map_append, List.flatten_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    have N0 := w0 f g r
    by_cases hjr : j < r
    · have hmono : ∑ i ∈ Finset.range (j + 1), f (i + 1) ≤ ∑ i ∈ Finset.range r, f (i + 1) :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
      rw [List.getD_append _ _ _ _ (by rw [N0]; omega)]
      exact ih j t hjr K W
    · have hjr' : j = r := by omega
      subst hjr'
      rw [Finset.sum_range_succ] at W
      rw [List.getD_append_right _ _ _ _ (by rw [N0]; exact K), N0]
      exact List.getD_replicate _ (by omega)

/-- For `n = 2^s m` with `m` odd, the y0 of leg `j` is the number of divisors `d` of `m` with
`d ≤ j < 2^(s+1) d`. -/
theorem y0 (s m j : ℕ) (E : m % 2 = 1) (hj : j ≤ 2 ^ s * m) :
    srsLegWidth (2 ^ s * m) j =
      ((m.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (s + 1) * d)).card : ℤ) := by
  unfold srsLegWidth
  have h : ∀ i : ℕ, (if i % 2 = 1 then a237048 (2 ^ s * m) i else -a237048 (2 ^ s * m) i) =
      (if i % 2 = 1 ∧ i ∣ 2 ^ s * m then (1 : ℤ) else 0) -
        (if i % 2 = 0 ∧ i ∣ (2 ^ s * m - i / 2) then 1 else 0) := by
    intro i
    unfold a237048
    by_cases K : i % 2 = 1
    · have U : ¬ (i % 2 = 0) := by omega
      simp [K, U]
    · have U : i % 2 = 0 := by omega
      simp [K, U]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hp : 0 < 2 ^ s := by positivity
  have hM : 2 ^ (s + 1) = 2 * 2 ^ s := by
    rw [pow_succ]
    ring
  have hodd : ∀ i c : ℕ, m = i * c → i % 2 = 1 := by
    intro i c hc
    by_contra ho
    have U : i % 2 = 0 := by omega
    rw [hc, Nat.mul_mod, U] at E
    simp at E
  have c1 : (Finset.Icc 1 j).filter (fun i => i % 2 = 1 ∧ i ∣ 2 ^ s * m) =
      m.divisors.filter (fun d => d ≤ j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, W⟩, h3, h4⟩
      have hc : Nat.Coprime i 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      exact ⟨⟨(Nat.Coprime.pow_right s hc).dvd_of_dvd_mul_left h4, by omega⟩, W⟩
    · rintro ⟨⟨K, _⟩, h3⟩
      obtain ⟨c, hc⟩ := K
      refine ⟨⟨?_, h3⟩, hodd i c hc, Dvd.dvd.mul_left ⟨c, hc⟩ (2 ^ s)⟩
      rcases Nat.eq_zero_or_pos i with U | U
      · subst U
        omega
      · exact U
  have c2 : (Finset.Icc 1 j).filter (fun i => i % 2 = 0 ∧ i ∣ (2 ^ s * m - i / 2)) =
      (m.divisors.filter (fun d => 2 ^ (s + 1) * d ≤ j)).image (fun d => 2 ^ (s + 1) * d) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨K, W⟩, h3, h4⟩
      obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by omega⟩
      rw [show 2 * h / 2 = h from by omega] at h4
      obtain ⟨t, O⟩ := h4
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
      have v : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with U | U
        · subst U
          omega
        · exact U
      have e : 2 ^ (s + 1) * d = 2 * (2 ^ s * d) := by
        rw [hM]
        ring
      have hpd : 1 ≤ 2 ^ s * d := Nat.mul_pos hp v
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

theorem T1 (n : ℕ) : A5 n 1 = n := by
  apply eq
  intro q S
  rw [t0 _ _ _ le_rfl S]
  omega

/-- The t0 at a divisor `d` of the odd part. -/
theorem Td (s d c : ℕ) (T : 1 ≤ d) :
    A5 (2 ^ s * (d * c)) d = (2 ^ (s + 1) * c + 1 - d) / 2 := by
  apply eq
  intro q S
  rw [t0 _ _ _ T S, show 2 * (2 ^ s * (d * c)) = d * (2 ^ (s + 1) * c) from by
    rw [pow_succ]; ring, Nat.mul_le_mul_left_iff (by omega : 0 < d)]
  omega

/-- The t0 at `2^(s+1) d`. -/
theorem z0 (s d c : ℕ) (T : 1 ≤ d) :
    A5 (2 ^ s * (d * c)) (2 ^ (s + 1) * d) = (c + 1 - 2 ^ (s + 1) * d) / 2 := by
  have hpos : 1 ≤ 2 ^ (s + 1) * d := Nat.mul_pos (by positivity) T
  apply eq
  intro q S
  rw [t0 _ _ _ hpos S, show 2 * (2 ^ s * (d * c)) = 2 ^ (s + 1) * d * c from by
    rw [pow_succ]; ring, Nat.mul_le_mul_left_iff (by omega : 0 < 2 ^ (s + 1) * d)]
  omega

theorem A1 (n : ℕ) : ∀ i : ℕ,
    ∑ u ∈ Finset.range i, (A5 n (u + 1) - A5 n (u + 1 + 1)) + A5 n (i + 1) =
      A5 n 1 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have := u0 n (i + 1) (by omega)
    omega

/-- Every entry of the half list is the y0 of the leg containing it. -/
theorem B1 (n t : ℕ) (O : t < n) :
    ∃ j, 1 ≤ j ∧ j ≤ srsRowLen n ∧ A5 n (j + 1) < n - t ∧ n - t ≤ A5 n j ∧
      (srsWidthsHalf n).getD t 0 = srsLegWidth n j := by
  have J0 := s0 n
  have U : A5 n (srsRowLen n + 1) = 0 := T0 _ _ J0.2
  have hex : ∃ j', A5 n (j' + 1) < n - t := ⟨srsRowLen n, by omega⟩
  have hT1 := T1 n
  have hj0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, zero_add] at this
    omega
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have O0 := Nat.find_spec hex
  have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
  have K0 := Nat.find_le (h := hex) (show A5 n (srsRowLen n + 1) < n - t by omega)
  rw [hj] at O0 K0
  refine ⟨j + 1, by omega, K0, O0, by omega, ?_⟩
  have c1 := A1 n j
  have c2 := A1 n (j + 1)
  exact x0 (fun j => A5 n j - A5 n (j + 1))
    (fun j => srsLegWidth n j) (srsRowLen n) j t (by omega) (by omega) (by omega)

theorem C1 (n : ℕ) : (srsWidthsHalf n).length = n := by
  have J0 := s0 n
  have U : A5 n (srsRowLen n + 1) = 0 := T0 _ _ J0.2
  have c := A1 n (srsRowLen n)
  have hT1 := T1 n
  have := w0 (fun j => A5 n j - A5 n (j + 1))
    (fun j => srsLegWidth n j) (srsRowLen n)
  show (((List.range (srsRowLen n)).map fun idx => List.replicate
    (A5 n (idx + 1) - A5 n (idx + 1 + 1)) (srsLegWidth n (idx + 1))).flatten).length = n
  rw [this]
  omega

/-- Number of divisors of the odd part that are "active" at distance `x` from the centre. -/
def w (s m x : ℕ) : ℕ :=
  (m.divisors.filter (fun d => A5 (2 ^ s * m) (2 ^ (s + 1) * d) < x ∧
    x ≤ A5 (2 ^ s * m) d)).card

theorem D1 (s m t : ℕ) (E : m % 2 = 1) (O : t < 2 ^ s * m) :
    (srsWidthsHalf (2 ^ s * m)).getD t 0 = (w s m (2 ^ s * m - t) : ℤ) := by
  obtain ⟨j, hj1, hjr, K, W, hv⟩ := B1 (2 ^ s * m) t O
  have S0 : j ≤ 2 ^ s * m := by
    have h := (le (2 ^ s * m) j).mp hjr
    by_contra hc
    have := Nat.mul_le_mul (show 2 ^ s * m + 1 ≤ j by omega) (show 2 ≤ j + 1 by omega)
    omega
  rw [hv, y0 s m j E S0]
  unfold w
  have hcongr : ∀ d ∈ m.divisors, (d ≤ j ∧ j < 2 ^ (s + 1) * d) ↔
      (A5 (2 ^ s * m) (2 ^ (s + 1) * d) < 2 ^ s * m - t ∧
        2 ^ s * m - t ≤ A5 (2 ^ s * m) d) := by
    intro d T
    have v : 1 ≤ d := Nat.pos_of_mem_divisors T
    have hMd1 : 1 ≤ 2 ^ (s + 1) * d := Nat.mul_pos (by positivity) v
    constructor
    · rintro ⟨a1, C⟩
      have b1 := v0 (2 ^ s * m) d v j a1
      have N := v0 (2 ^ s * m) (j + 1) (by omega) (2 ^ (s + 1) * d) (by omega)
      exact ⟨by omega, by omega⟩
    · rintro ⟨a1, C⟩
      constructor
      · by_contra hc
        have := v0 (2 ^ s * m) (j + 1) (by omega) d (by omega)
        omega
      · by_contra hc
        have := v0 (2 ^ s * m) (2 ^ (s + 1) * d) hMd1 j (by omega)
        omega
  rw [Finset.filter_congr hcongr]

theorem E1 (l : List ℤ) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by
  cases l <;> simp

theorem G1 (s m x : ℕ) (h : 0 < w s m x) : x ≤ 2 ^ s * m := by
  unfold w at h
  rw [Finset.card_pos] at h
  obtain ⟨d, T⟩ := h
  rw [Finset.mem_filter] at T
  have := v0 (2 ^ s * m) 1 le_rfl d (Nat.pos_of_mem_divisors T.1)
  rw [T1] at this
  omega

/-- Every entry of the U1 list, in terms of its distance from the centre. -/
theorem H1 (s m t : ℕ) (E : m % 2 = 1) :
    (srsWidthsFull (2 ^ s * m)).getD t 0 =
      (w s m (if t < 2 ^ s * m then 2 ^ s * m - t else t + 2 - 2 ^ s * m) : ℤ) := by
  have N0 := C1 (2 ^ s * m)
  show (srsWidthsHalf (2 ^ s * m) ++ (srsWidthsHalf (2 ^ s * m)).reverse.tail).getD t 0 = _
  by_cases O : t < 2 ^ s * m
  · rw [if_pos O, List.getD_append _ _ _ _ (by rw [N0]; exact O)]
    exact D1 s m t E O
  · rw [if_neg O, List.getD_append_right _ _ _ _ (by rw [N0]; omega), N0, E1]
    by_cases W : t - 2 ^ s * m + 1 < 2 ^ s * m
    · rw [List.getD_reverse _ (by rw [N0]; exact W), N0,
        D1 s m _ E (by omega)]
      rw [show 2 ^ s * m - (2 ^ s * m - 1 - (t - 2 ^ s * m + 1)) = t + 2 - 2 ^ s * m from by omega]
    · rw [List.getD_eq_default _ _ (by rw [List.length_reverse, N0]; omega)]
      have hz : w s m (t + 2 - 2 ^ s * m) = 0 := by
        by_contra hne
        have := G1 s m _ (Nat.pos_of_ne_zero hne)
        omega
      rw [hz]
      rfl

theorem I1 (n d : ℕ) (hn : 1 ≤ n) : d ∈ sortedDivisors n ↔ 1 ≤ d ∧ d ∣ n := by
  unfold sortedDivisors
  rw [List.mem_filter, List.mem_range]
  simp only [decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) h.2), h⟩

theorem J1 (n : ℕ) : (sortedDivisors n).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem K1 (n : ℕ) : (sortedDivisors n).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem L1 (n : ℕ) (hn : 1 ≤ n) : ∃ tl, sortedDivisors n = 1 :: tl := by
  have K : 1 ∈ sortedDivisors n := (I1 n 1 hn).mpr ⟨le_rfl, one_dvd n⟩
  have B0 := J1 n
  have hmem := fun x => I1 n x hn
  generalize sortedDivisors n = D at K B0 hmem
  cases D with
  | nil => simp at K
  | cons x tl =>
    have hx1 := ((hmem x).mp List.mem_cons_self).1
    rcases List.mem_cons.mp K with h | h
    · exact ⟨tl, by rw [← h]⟩
    · have := (List.pairwise_cons.mp B0).1 1 h
      omega

theorem M1 (n : ℕ) (hn : 1 ≤ n) : (sortedDivisors n).toFinset = n.divisors := by
  ext d
  rw [List.mem_toFinset, I1 n d hn, Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.2, by omega⟩
  · exact fun h => ⟨Nat.pos_of_dvd_of_pos h.1 (by omega), h.1⟩

theorem N1 (F : ℕ → ℤ × ℤ) (z : ℤ) : ∀ ds : List ℕ, ds.Nodup →
    V (ds.map F) z =
      ((ds.toFinset.filter (fun d => (F d).1 < z ∧ z ≤ (F d).2)).card : ℤ)
  | [], _ => by simp [V]
  | d :: ds, h => by
    rw [List.nodup_cons] at h
    show (if (F d).1 < z ∧ z ≤ (F d).2 then 1 else 0) + V (ds.map F) z = _
    rw [N1 F z ds h.2, List.toFinset_cons, Finset.filter_insert]
    by_cases hc : (F d).1 < z ∧ z ≤ (F d).2
    · rw [if_pos hc, if_pos hc, Finset.card_insert_of_notMem (fun E =>
        h.1 (List.mem_toFinset.mp (Finset.mem_filter.mp E).1))]
      push_cast
      ring
    · rw [if_neg hc, if_neg hc]
      ring

/-- Right end of the interval of the divisor `d` (signed distance from the centre). -/
def Az (s m d : ℕ) : ℤ := (((2 ^ (s + 1) * (m / d) : ℕ) : ℤ) + 1 - (d : ℤ)) / 2

/-- Left end (exclusive) of the interval of the divisor `d`. -/
def Bz (s m d : ℕ) : ℤ := (((m / d : ℕ) : ℤ) + 1 - ((2 ^ (s + 1) * d : ℕ) : ℤ)) / 2

theorem O1 (d c : ℕ) (h : (d * c) % 2 = 1) : d % 2 = 1 ∧ c % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one d with K | K <;>
    rcases Nat.mod_two_eq_zero_or_one c with W | W <;>
    simp [Nat.mul_mod, K, W] at h ⊢

theorem ev (s x : ℕ) : (2 ^ (s + 1) * x) % 2 = 0 := by
  rw [pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ s), Nat.mul_assoc]
  omega

/-- Arithmetic of the intervals of two divisors `d < d'` of the odd number `m`. -/
theorem J (s d c d' c' : ℕ) (E : (d * c) % 2 = 1) (Q : d * c = d' * c') (h : d < d')
    (v : 1 ≤ d) :
    Az s (d * c) d' < Az s (d * c) d ∧
      Bz s (d * c) d' < Bz s (d * c) d ∧
      (Az s (d * c) d' < Bz s (d * c) d ↔ 2 ^ (s + 1) * d < d') := by
  have hp := O1 d c E
  have hp' := O1 d' c' (by rw [← Q]; exact E)
  have d0 : 1 ≤ c' := by
    rcases Nat.eq_zero_or_pos c' with U | U
    · rw [U] at hp'
      omega
    · exact U
  have Q0 : c' < c := by
    by_contra hc
    have K : d * c ≤ d * c' := Nat.mul_le_mul_left d (by omega)
    have W : d * c' < d' * c' := Nat.mul_lt_mul_of_pos_right h d0
    omega
  have hM : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  have e1 : (d * c) / d = c := Nat.mul_div_cancel_left c v
  have e2 : (d * c) / d' = c' := by rw [Q]; exact Nat.mul_div_cancel_left c' (by omega)
  have m1 : 2 ^ (s + 1) * (c' + 1) ≤ 2 ^ (s + 1) * c := Nat.mul_le_mul_left _ Q0
  have m2 : 2 ^ (s + 1) * (d + 1) ≤ 2 ^ (s + 1) * d' := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add, Nat.mul_one] at m1 m2
  have v1 := ev s c
  have v2 := ev s c'
  have v3 := ev s d
  have v4 := ev s d'
  unfold Az Bz
  rw [e1, e2]
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro hlt
    by_contra hge
    have h3 : c * d ≤ c' * (2 ^ (s + 1) * d) := by
      calc c * d = d' * c' := by rw [← Q]; ring
        _ ≤ (2 ^ (s + 1) * d) * c' := Nat.mul_le_mul_right c' (by omega)
        _ = c' * (2 ^ (s + 1) * d) := by ring
    have h4 : c ≤ 2 ^ (s + 1) * c' := by
      apply Nat.le_of_mul_le_mul_right (c := d) _ v
      calc c * d ≤ c' * (2 ^ (s + 1) * d) := h3
        _ = 2 ^ (s + 1) * c' * d := by ring
    omega
  · intro hlt
    have h3 : 2 ^ (s + 1) * c' * d < c * d := by
      calc 2 ^ (s + 1) * c' * d = c' * (2 ^ (s + 1) * d) := by ring
        _ < c' * d' := Nat.mul_lt_mul_of_pos_left hlt d0
        _ = c * d := by rw [Nat.mul_comm c d, Q]; ring
    have h4 : 2 ^ (s + 1) * c' < c := Nat.lt_of_mul_lt_mul_right h3
    omega

theorem P1 (s d c : ℕ) (E : (d * c) % 2 = 1) (v : 1 ≤ d) :
    Bz s (d * c) d < Az s (d * c) d ∧
      2 * (Az s (d * c) d - Bz s (d * c) d) =
        ((2 : ℤ) ^ (s + 1) - 1) * ((d : ℤ) + ((d * c / d : ℕ) : ℤ)) := by
  have hp := O1 d c E
  have hc1 : 1 ≤ c := by omega
  have hM : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  have e1 : (d * c) / d = c := Nat.mul_div_cancel_left c v
  have m1 : 2 * c ≤ 2 ^ (s + 1) * c := Nat.mul_le_mul_right c hM
  have m2 : 2 * d ≤ 2 ^ (s + 1) * d := Nat.mul_le_mul_right d hM
  have v1 := ev s c
  have v3 := ev s d
  unfold Az Bz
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
def Q1 (s m d : ℕ) : ℤ × ℤ := (Bz s m d, Az s m d)

theorem R1 (s d c x : ℕ) (v : 1 ≤ d) (X : 1 ≤ x) (z : ℤ) (hz : z = x) :
    (A5 (2 ^ s * (d * c)) (2 ^ (s + 1) * d) < x ∧ x ≤ A5 (2 ^ s * (d * c)) d) ↔
      (Bz s (d * c) d < z ∧ z ≤ Az s (d * c) d) := by
  rw [z0 s d c v, Td s d c v]
  unfold Az Bz
  rw [Nat.mul_div_cancel_left c v]
  omega

theorem S1 (s d c x : ℕ) (E : (d * c) % 2 = 1) (X : 1 ≤ x) (z : ℤ) (hz : z = 2 - x) :
    (A5 (2 ^ s * (d * c)) (2 ^ (s + 1) * d) < x ∧ x ≤ A5 (2 ^ s * (d * c)) d) ↔
      (Bz s (d * c) c < z ∧ z ≤ Az s (d * c) c) := by
  have hp := O1 d c E
  have v : 1 ≤ d := by omega
  have hc1 : 1 ≤ c := by omega
  have v1 := ev s c
  have v3 := ev s d
  rw [z0 s d c v, Td s d c v]
  unfold Az Bz
  rw [Nat.mul_div_cancel d hc1]
  omega

/-- Every entry of the U1 list is the coverage of the intervals at its signed position. -/
theorem F1 (s m t : ℕ) (E : m % 2 = 1) :
    (srsWidthsFull (2 ^ s * m)).getD t 0 =
      V ((sortedDivisors m).map (Q1 s m)) (((2 ^ s * m : ℕ) : ℤ) - t) := by
  have E0 : 1 ≤ m := by omega
  rw [H1 s m t E, N1 _ _ _ (K1 m),
    M1 m E0]
  unfold w
  congr 1
  by_cases O : t < 2 ^ s * m
  · rw [if_pos O]
    congr 1
    apply Finset.filter_congr
    intro d T
    obtain ⟨c, rfl⟩ := (Nat.mem_divisors.mp T).1
    have v : 1 ≤ d := Nat.pos_of_mem_divisors T
    exact R1 s d c _ v (by omega) _ (by push_cast [Nat.cast_sub O.le]; ring)
  · rw [if_neg O]
    apply Finset.card_nbij' (fun d => m / d) (fun d => m / d)
    · intro d T
      rw [Finset.mem_coe, Finset.mem_filter] at T ⊢
      obtain ⟨c, rfl⟩ := (Nat.mem_divisors.mp T.1).1
      have hp := O1 d c E
      beta_reduce
      rw [Nat.mul_div_cancel_left c (by omega)]
      exact ⟨Nat.mem_divisors.mpr ⟨Dvd.intro_left d rfl, by omega⟩,
        (S1 s d c _ E (by omega) _ (by omega)).mp T.2⟩
    · intro e Q
      rw [Finset.mem_coe, Finset.mem_filter] at Q ⊢
      obtain ⟨f, hf⟩ := (Nat.mem_divisors.mp Q.1).1
      rw [Nat.mul_comm] at hf
      subst hf
      have hp := O1 f e E
      beta_reduce
      rw [Nat.mul_div_cancel f (by omega)]
      exact ⟨Nat.mem_divisors.mpr ⟨Dvd.intro e rfl, by omega⟩,
        (S1 s f e _ E (by omega) _ (by omega)).mpr Q.2⟩
    · intro d T
      rw [Finset.mem_coe, Finset.mem_filter] at T
      exact Nat.div_div_self (Nat.mem_divisors.mp T.1).1 (by omega)
    · intro d T
      rw [Finset.mem_coe, Finset.mem_filter] at T
      exact Nat.div_div_self (Nat.mem_divisors.mp T.1).1 (by omega)

theorem U1 (s m : ℕ) (E : m % 2 = 1) :
    srsWidthsFull (2 ^ s * m) = sw ((sortedDivisors m).map (Q1 s m))
      ((2 ^ s * m : ℕ) : ℤ) (2 * (2 ^ s * m) - 1) := by
  have N0 := C1 (2 ^ s * m)
  have hk : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) (by omega)
  apply List.ext_getElem
  · show (srsWidthsHalf (2 ^ s * m) ++ (srsWidthsHalf (2 ^ s * m)).reverse.tail).length = _
    unfold sw
    rw [List.length_append, List.length_tail, List.length_reverse, N0, List.length_map,
      List.length_range]
    omega
  · intro i K W
    rw [← List.getD_eq_getElem _ 0 K, F1 s m i E]
    simp only [sw, List.getElem_map, List.getElem_range]

/-- Cluster sums of a list of naturals scanned with a gap relation. -/
def A0 (R : ℕ → ℕ → Bool) (g : ℕ → ℤ) : ℤ → ℕ → List ℕ → List ℤ
  | A, _, [] => [A]
  | A, G, y :: ys => if R G y then A :: A0 R g (g y) y ys
      else A0 R g (A + g y) y ys

theorem V1 (F : ℕ → ℤ × ℤ) (R : ℕ → ℕ → Bool) (P : ℕ → Prop)
    (H : ∀ x y, P x → P y → x < y → ((F y).2 < (F x).1 ↔ R x y = true)) :
    ∀ (ys : List ℕ) (A : ℤ) (G : ℕ), (G :: ys).Pairwise (· < ·) →
      (∀ x ∈ G :: ys, P x) →
      l0 A (F G).1 (ys.map F) =
        A0 R (fun y => (F y).2 - (F y).1) A G ys := by
  intro ys
  induction ys with
  | nil => intro A G _ _; rfl
  | cons y ys ih =>
    intro A G B0 hP
    have hly : G < y := (List.pairwise_cons.mp B0).1 y List.mem_cons_self
    have X0 := (List.pairwise_cons.mp B0).2
    have Y0 : ∀ x ∈ y :: ys, P x := fun x X => hP x (List.mem_cons_of_mem _ X)
    have hiff := H G y (hP G List.mem_cons_self) (Y0 y List.mem_cons_self) hly
    show (if (F y).2 < (F G).1 then A :: l0 ((F y).2 - (F y).1) (F y).1 (ys.map F)
        else l0 (A + ((F y).2 - (F y).1)) (F y).1 (ys.map F)) =
      (if R G y then A :: A0 R (fun y => (F y).2 - (F y).1) ((F y).2 - (F y).1) y ys
        else A0 R (fun y => (F y).2 - (F y).1) (A + ((F y).2 - (F y).1)) y ys)
    by_cases hr : R G y = true
    · rw [if_pos (hiff.mpr hr), if_pos hr, ih _ _ X0 Y0]
    · rw [if_neg (fun h => hr (hiff.mp h)), if_neg hr, ih _ _ X0 Y0]

theorem W1 (F : ℕ → ℤ × ℤ) (P : ℕ → Prop)
    (Hm : ∀ x y, P x → P y → x < y → (F y).2 < (F x).2 ∧ (F y).1 < (F x).1)
    (Hp : ∀ x, P x → (F x).1 < (F x).2) :
    ∀ (ys : List ℕ) (G : ℕ), (G :: ys).Pairwise (· < ·) → (∀ x ∈ G :: ys, P x) →
      k0 ((G :: ys).map F) := by
  intro ys
  induction ys with
  | nil =>
    intro G _ hP
    exact Hp G (hP G List.mem_cons_self)
  | cons y ys ih =>
    intro G B0 hP
    have hly : G < y := (List.pairwise_cons.mp B0).1 y List.mem_cons_self
    have Y0 : ∀ x ∈ y :: ys, P x := fun x X => hP x (List.mem_cons_of_mem _ X)
    have E := Hm G y (hP G List.mem_cons_self) (Y0 y List.mem_cons_self) hly
    exact ⟨Hp G (hP G List.mem_cons_self), E.1, E.2,
      ih y (List.pairwise_cons.mp B0).2 Y0⟩

theorem Jm (s m d d' : ℕ) (E : m % 2 = 1) (T : d ∣ m) (T' : d' ∣ m) (h : d < d')
    (v : 1 ≤ d) :
    Az s m d' < Az s m d ∧
      Bz s m d' < Bz s m d ∧
      (Az s m d' < Bz s m d ↔ 2 ^ (s + 1) * d < d') := by
  obtain ⟨c, rfl⟩ := T
  obtain ⟨c', hc'⟩ := T'
  exact J s d c d' c' E hc' h v

theorem X1 (s m d : ℕ) (E : m % 2 = 1) (T : d ∣ m) (v : 1 ≤ d) :
    Bz s m d < Az s m d ∧
      2 * (Az s m d - Bz s m d) =
        ((2 : ℤ) ^ (s + 1) - 1) * ((d : ℤ) + ((m / d : ℕ) : ℤ)) := by
  obtain ⟨c, rfl⟩ := T
  exact P1 s d c E v

/-- The Y1 of `SRS(2^s m)`: cluster sums over the sorted divisors of the odd part. -/
theorem Y1 (s m : ℕ) (E : m % 2 = 1) (ds : List ℕ) (hD : sortedDivisors m = 1 :: ds) :
    Y 0 (srsWidthsFull (2 ^ s * m)) = A0 (fun x y => decide (2 ^ (s + 1) * x < y))
      (fun d => Az s m d - Bz s m d)
      (Az s m 1 - Bz s m 1) 1 ds := by
  have E0 : 1 ≤ m := by omega
  have B0 := J1 m
  have hmem : ∀ x ∈ (1 :: ds), 1 ≤ x ∧ x ∣ m := fun x X => by
    rw [← hD] at X
    exact (I1 m x E0).mp X
  rw [hD] at B0
  have hA1 : Az s m 1 = ((2 ^ s * m : ℕ) : ℤ) := by
    unfold Az
    have e : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
      rw [pow_succ]
      ring
    rw [Nat.div_one, e]
    omega
  have C0 := W1 (Q1 s m) (fun x => 1 ≤ x ∧ x ∣ m)
    (fun x y X hy hxy => by
      have := Jm s m x y E X.2 hy.2 hxy X.1
      exact ⟨this.1, this.2.1⟩)
    (fun x X => (X1 s m x E X.2 X.1).1) ds 1 B0 hmem
  have hcl := V1 (Q1 s m) (fun x y => decide (2 ^ (s + 1) * x < y))
    (fun x => 1 ≤ x ∧ x ∣ m)
    (fun x y X hy hxy => by
      have := (Jm s m x y E X.2 hy.2 hxy X.1).2.2
      rw [decide_eq_true_eq]
      exact this) ds (Az s m 1 - Bz s m 1) 1 B0 hmem
  show Y 0 (srsWidthsFull (2 ^ s * m)) = _
  rw [U1 s m E, hD, List.map_cons, ← hA1]
  have hat := AT (ds.map (Q1 s m)) (Bz s m 1)
    (Az s m 1) (2 * (2 ^ s * m) - 1) C0 (fun q S => by
      have S' : q ∈ (1 :: ds).map (Q1 s m) := S
      rw [List.mem_map] at S'
      obtain ⟨d, T, rfl⟩ := S'
      have R0 := hmem d T
      have K0 : 2 ^ (s + 1) * d ≤ 2 ^ (s + 1) * m :=
        Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) R0.2)
      have e : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
        rw [pow_succ]
        ring
      rw [hA1]
      show ((2 ^ s * m : ℕ) : ℤ) - Bz s m d ≤ _
      unfold Bz
      have hk : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) (by omega)
      have hc1 : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) R0.2) R0.1
      omega)
  exact hat.trans hcl

/-- The interval `(-B e, -e]` attached to `e`. -/
def Z1 (B e : ℕ) : ℤ × ℤ := (-((B * e : ℕ) : ℤ), -(e : ℤ))

/-- Sweeping the intervals `(-B e, -e]` of an increasing list gives its `B`-dense cluster sums. -/
theorem TS (B : ℕ) (hB : 2 ≤ B) (x : ℕ) (ys : List ℕ) (n : ℕ)
    (B0 : (x :: ys).Pairwise (· < ·)) (K : ∀ e ∈ x :: ys, 1 ≤ e)
    (hn : ∀ e ∈ x :: ys, ((B * e : ℕ) : ℤ) - x ≤ n) :
    Y 0 (sw ((x :: ys).map (Z1 B)) (-(x : ℤ)) n) =
      A0 (fun a b => decide (B * a < b)) (fun e => ((B * e : ℕ) : ℤ) - e)
        (((B * x : ℕ) : ℤ) - x) x ys := by
  have C0 := W1 (Z1 B) (fun e => 1 ≤ e)
    (fun a b ha hb hab => by
      have := Nat.mul_lt_mul_of_pos_left hab (by omega : 0 < B)
      show -(b : ℤ) < -(a : ℤ) ∧ -((B * b : ℕ) : ℤ) < -((B * a : ℕ) : ℤ)
      omega)
    (fun a ha => by
      have := Nat.mul_le_mul_right a hB
      show -((B * a : ℕ) : ℤ) < -(a : ℤ)
      omega) ys x B0 K
  have hcl := V1 (Z1 B) (fun a b => decide (B * a < b)) (fun e => 1 ≤ e)
    (fun a b ha hb hab => by
      rw [decide_eq_true_eq]
      show -(b : ℤ) < -((B * a : ℕ) : ℤ) ↔ B * a < b
      omega) ys (((B * x : ℕ) : ℤ) - x) x B0 K
  have hat := AT (ys.map (Z1 B)) (-((B * x : ℕ) : ℤ)) (-(x : ℤ)) n C0
    (fun q S => by
      have S' : q ∈ (x :: ys).map (Z1 B) := S
      rw [List.mem_map] at S'
      obtain ⟨e, Q, rfl⟩ := S'
      have := hn e Q
      show -(x : ℤ) - -((B * e : ℕ) : ℤ) ≤ n
      omega)
  have hw : (fun y => (Z1 B y).2 - (Z1 B y).1) =
      (fun e : ℕ => ((B * e : ℕ) : ℤ) - e) := by
    funext y
    show -(y : ℤ) - -((B * y : ℕ) : ℤ) = ((B * y : ℕ) : ℤ) - y
    ring
  rw [hw] at hcl
  rw [← hcl]
  refine Eq.trans hat ?_
  show l0 (-(x : ℤ) - -((B * x : ℕ) : ℤ)) _ _ = _
  rw [show -(x : ℤ) - -((B * x : ℕ) : ℤ) = ((B * x : ℕ) : ℤ) - x from by ring]
  rfl

theorem d1 (s m : ℕ) (E : m % 2 = 1) :
    (2 ^ (s + 1) * m).divisors = (2 ^ s * m).divisors ∪
      m.divisors.image (fun d => 2 ^ (s + 1) * d) := by
  have hm0 : m ≠ 0 := by omega
  ext e
  simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨Q, _⟩
    obtain ⟨y, z, hy, hz, rfl⟩ := (Nat.dvd_mul).mp Q
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hy
    by_cases h : i ≤ s
    · left
      exact ⟨Nat.mul_dvd_mul (pow_dvd_pow 2 h) hz, Nat.mul_ne_zero (by positivity) hm0⟩
    · right
      have hi' : i = s + 1 := by omega
      subst hi'
      exact ⟨z, ⟨hz, hm0⟩, rfl⟩
  · rintro (⟨h, _⟩ | ⟨d, ⟨T, _⟩, rfl⟩)
    · exact ⟨dvd_trans h (Nat.mul_dvd_mul_right (pow_dvd_pow 2 (Nat.le_succ s)) m),
        Nat.mul_ne_zero (by positivity) hm0⟩
    · exact ⟨Nat.mul_dvd_mul_left _ T, Nat.mul_ne_zero (by positivity) hm0⟩

/-- Divisors `e` of `2^s m` with `e ≤ j < 2e` correspond to divisors `d` of `m` with
`d ≤ j < 2^(s+1) d` (stated for the intervals `(-B e, -e]`). -/
theorem f1 (m : ℕ) (E : m % 2 = 1) (z : ℤ) : ∀ s : ℕ,
    ((2 ^ s * m).divisors.filter (fun e => (Z1 2 e).1 < z ∧
      z ≤ (Z1 2 e).2)).card =
    (m.divisors.filter (fun d => (Z1 (2 ^ (s + 1)) d).1 < z ∧
      z ≤ (Z1 (2 ^ (s + 1)) d).2)).card := by
  intro s
  induction s with
  | zero => rw [pow_zero, one_mul, zero_add, pow_one]
  | succ s ih =>
    have hdisj : Disjoint (2 ^ s * m).divisors (m.divisors.image (fun d => 2 ^ (s + 1) * d)) := by
      rw [Finset.disjoint_left]
      intro e Q Q'
      rw [Finset.mem_image] at Q'
      obtain ⟨d, _, rfl⟩ := Q'
      have K := (Nat.mem_divisors.mp Q).1
      rw [pow_succ, Nat.mul_assoc] at K
      have W : 2 * d ∣ m := Nat.dvd_of_mul_dvd_mul_left (by positivity) K
      have h3 : 2 ∣ m := dvd_trans (Dvd.intro d rfl) W
      omega
    have hinj : Function.Injective (fun d : ℕ => 2 ^ (s + 1) * d) := fun a b hab =>
      Nat.eq_of_mul_eq_mul_left (by positivity) hab
    rw [d1 s m E, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih, Finset.filter_image,
      Finset.card_image_of_injective _ hinj]
    have hdj : Disjoint
        (m.divisors.filter (fun d => (Z1 (2 ^ (s + 1)) d).1 < z ∧
          z ≤ (Z1 (2 ^ (s + 1)) d).2))
        (m.divisors.filter (fun d => (Z1 2 (2 ^ (s + 1) * d)).1 < z ∧
          z ≤ (Z1 2 (2 ^ (s + 1) * d)).2)) := by
      rw [Finset.disjoint_filter]
      intro d _ K W
      have a1 : z ≤ -((2 ^ (s + 1) * d : ℕ) : ℤ) := W.2
      have C : -((2 ^ (s + 1) * d : ℕ) : ℤ) < z := K.1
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
theorem T2 (s m : ℕ) (E : m % 2 = 1) (es ds : List ℕ)
    (hK : sortedDivisors (2 ^ s * m) = 1 :: es) (hD : sortedDivisors m = 1 :: ds) :
    A0 (fun a b => decide (2 * a < b)) (fun e => ((2 * e : ℕ) : ℤ) - e)
      (((2 * 1 : ℕ) : ℤ) - (1 : ℕ)) 1 es =
    A0 (fun a b => decide (2 ^ (s + 1) * a < b))
      (fun d => ((2 ^ (s + 1) * d : ℕ) : ℤ) - d) (((2 ^ (s + 1) * 1 : ℕ) : ℤ) - (1 : ℕ)) 1 ds := by
  have E0 : 1 ≤ m := by omega
  have hk1 : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) E0
  have hM : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  have e2 : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
    rw [pow_succ]
    ring
  have hpwK := J1 (2 ^ s * m)
  have hpwD := J1 m
  have hmK : ∀ e ∈ (1 :: es), 1 ≤ e ∧ e ∣ 2 ^ s * m := fun e Q => by
    rw [← hK] at Q
    exact (I1 _ e hk1).mp Q
  have hmD : ∀ e ∈ (1 :: ds), 1 ≤ e ∧ e ∣ m := fun e Q => by
    rw [← hD] at Q
    exact (I1 _ e E0).mp Q
  rw [hK] at hpwK
  rw [hD] at hpwD
  have t1 := TS 2 le_rfl 1 es (2 * (2 ^ s * m) - 1) hpwK (fun e Q => (hmK e Q).1)
    (fun e Q => by
      have := Nat.le_of_dvd (by omega) (hmK e Q).2
      omega)
  have t2 := TS (2 ^ (s + 1)) hM 1 ds (2 * (2 ^ s * m) - 1) hpwD
    (fun e Q => (hmD e Q).1)
    (fun e Q => by
      have := Nat.mul_le_mul_left (2 ^ (s + 1)) (Nat.le_of_dvd (by omega) (hmD e Q).2)
      omega)
  rw [← t1, ← t2]
  congr 1
  unfold sw
  apply List.map_congr_left
  intro t _
  rw [← hK, ← hD, N1 _ _ _ (K1 _),
    N1 _ _ _ (K1 _), M1 _ hk1, M1 _ E0,
    f1 m E _ s]

theorem g1 (R : ℕ → ℕ → Bool) (g g' : ℕ → ℤ) : ∀ (ys : List ℕ) (A P0 : ℤ) (G : ℕ),
    (A0 R g A G ys).length = (A0 R g' P0 G ys).length
  | [], _, _, _ => rfl
  | y :: ys, A, P0, G => by
    show (if R G y then A :: A0 R g (g y) y ys
        else A0 R g (A + g y) y ys).length =
      (if R G y then P0 :: A0 R g' (g' y) y ys
        else A0 R g' (P0 + g' y) y ys).length
    by_cases h : R G y = true
    · rw [if_pos h, if_pos h, List.length_cons, List.length_cons,
        g1 R g g' ys (g y) (g' y) y]
    · rw [if_neg h, if_neg h]
      exact g1 R g g' ys _ _ y

theorem i1 (g : ℕ → ℤ) : ∀ (ys : List ℕ) (A : ℤ) (G : ℕ),
    1 + countDenseGaps (G :: ys) =
      (A0 (fun a b => decide (2 * a < b)) g A G ys).length
  | [], _, _ => rfl
  | y :: ys, A, G => by
    show 1 + ((if 2 * G < y then 1 else 0) + countDenseGaps (y :: ys)) =
      (if decide (2 * G < y) = true then
        A :: A0 (fun a b => decide (2 * a < b)) g (g y) y ys
        else A0 (fun a b => decide (2 * a < b)) g (A + g y) y ys).length
    by_cases h : 2 * G < y
    · rw [if_pos h, if_pos (decide_eq_true h), List.length_cons,
        ← i1 g ys (g y) y]
      omega
    · rw [if_neg h, if_neg (by simpa using h), ← i1 g ys (A + g y) y]
      omega

theorem j1 : ∀ (L : List ℤ) (A : ℤ) (D0 : Bool), 0 ≤ A →
    (D0 = true ↔ 0 < A) →
    (Y A L).length = countPosRunsAux D0 L + (if 0 < A then 1 else 0)
  | [], A, D0, _, _ => by
    show (if 0 < A then [A] else []).length = 0 + (if 0 < A then 1 else 0)
    by_cases h : 0 < A
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h]
      rfl
  | x :: xs, A, D0, U, hr => by
    show (if 0 < x then Y (A + x) xs
        else (if 0 < A then [A] else []) ++ Y 0 xs).length =
      (if 0 < x then (if D0 then 0 else 1) + countPosRunsAux true xs
        else countPosRunsAux false xs) + (if 0 < A then 1 else 0)
    by_cases X : 0 < x
    · rw [if_pos X, if_pos X, j1 xs (A + x) true (by omega)
        ⟨fun _ => by omega, fun _ => rfl⟩, if_pos (by omega : 0 < A + x)]
      by_cases ha : 0 < A
      · rw [if_pos ha, hr.mpr ha]
        simp <;> omega
      · have : D0 = false := by
          cases D0
          · rfl
          · exact absurd (hr.mp rfl) ha
        rw [if_neg ha, this]
        simp <;> omega
    · rw [if_neg X, if_neg X, List.length_append,
        j1 xs 0 false (le_refl _) ⟨fun h => by simp at h, fun h => by omega⟩]
      by_cases ha : 0 < A
      · rw [if_pos ha, if_pos ha]
        simp <;> omega
      · rw [if_neg ha, if_neg ha]
        simp

theorem npnd (j : ℕ) (hj : 1 ≤ j) : srsNumParts j = numTwoDenseSublists j := by
  obtain ⟨s, m, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show j ≠ 0 by omega)
  have E : m % 2 = 1 := Nat.odd_iff.mp hodd
  have E0 : 1 ≤ m := by omega
  obtain ⟨ds, hD⟩ := L1 m E0
  obtain ⟨es, hK⟩ := L1 (2 ^ s * m) hj
  have hNP : srsNumParts (2 ^ s * m) = (A0 (fun a b => decide (2 ^ (s + 1) * a < b))
      (fun d => ((2 ^ (s + 1) * d : ℕ) : ℤ) - d) (((2 ^ (s + 1) * 1 : ℕ) : ℤ) - (1 : ℕ)) 1 ds).length := by
    have K := j1 (srsWidthsFull (2 ^ s * m)) 0 false (le_refl _)
      ⟨fun h => by simp at h, fun h => by omega⟩
    rw [if_neg (lt_irrefl _), Nat.add_zero, Y1 s m E ds hD] at K
    unfold srsNumParts
    rw [← K]
    exact g1 _ _ _ ds _ _ 1
  have hND : numTwoDenseSublists (2 ^ s * m) = (A0 (fun a b => decide (2 ^ (s + 1) * a < b))
      (fun d => ((2 ^ (s + 1) * d : ℕ) : ℤ) - d) (((2 ^ (s + 1) * 1 : ℕ) : ℤ) - (1 : ℕ)) 1 ds).length := by
    unfold numTwoDenseSublists
    rw [if_neg (by omega), hK, i1 (fun e => ((2 * e : ℕ) : ℤ) - e)
      es (((2 * 1 : ℕ) : ℤ) - (1 : ℕ)) 1, T2 s m E es ds hK hD]
  rw [hNP, hND]

end Z

theorem OMA.solution : type_of% @OMA.S_oeis_a244579.main := fun k hk => by
  rw [Z.npnd k hk]
