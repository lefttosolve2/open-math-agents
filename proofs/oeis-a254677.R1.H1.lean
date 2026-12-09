import OMAReductions.R_oeis_a254677_R1

/-!
# Proof of step `oeis-a254677.R1.H1`

Claim: every `n` with `0 < n ≤ 100` equals `r m` for some `m > 0`, where `r m` counts the
triples `(x, y, z) ∈ [0, m]^3` with `x (x + 1) / 2 + (2 y)^2 + z (3 z - 1) / 2 = m`.

* `r_eq`: `r m = ∑ a ≤ m, ∑ b ≤ m, G m a b`, where `G m a b` counts the `c ≤ m` with
  `T a + Q b + P c = m` (`T`, `Q`, `P` are the three parts of the sum).
* `P` is strictly increasing (`P (c + 1) = P c + 3 c + 1`), so `G m a b` is `0` or `1`: it is
  `0` when `T a + Q b > m` (`G_gt`), and otherwise `1` exactly when `m - T a - Q b = P c` for some
  `c ≤ m` (`G_le`).
* `pb m (m + 1) 0` is a bitmask with bit `P z` set for every `z` with `P z ≤ m` (built with
  `Nat.lor`, `pb_spec`), so `G_le` reads `G m a b` off a bit of it (`bit_eq`).
* `cb` (over `b`) and `ca` (over `a`) add these bits with `Nat.rec` loops that stop as soon as
  `4 b^2` resp. `T a` exceeds what is left (`cb_spec`, `ca_spec`, using that `T` and `Q` are
  monotone); `cnt m = r m` (`cnt_eq`).
* `W` lists a witness `m` for each `n = 1, ..., 100` (the least one, found by a search outside
  Lean); `chkW` checks `0 < m` and `cnt m = n` along a piece of the list, and the theorems `cj`
  run it on the pieces by `decide +kernel`.
-/

namespace OMA.A254677H1

open OMA.S_oeis_a254677

/-- Triangular part. -/
def T (a : ℕ) : ℕ := a * (a + 1) / 2

/-- Square part. -/
def Q (b : ℕ) : ℕ := (2 * b) ^ 2

/-- Pentagonal part. -/
def P (c : ℕ) : ℕ := c * (3 * c - 1) / 2

/-- Number of `c ≤ m` with `T a + Q b + P c = m`. -/
def G (m a b : ℕ) : ℕ := ∑ c ∈ Finset.range (m + 1), if T a + Q b + P c = m then 1 else 0

theorem r_eq (m : ℕ) :
    r m = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), G m a b := by
  unfold r G T Q P
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_product]

theorem T_mono {a a' : ℕ} (h : a ≤ a') : T a ≤ T a' :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem Q_mono {b b' : ℕ} (h : b ≤ b') : Q b ≤ Q b' :=
  Nat.pow_le_pow_left (by omega) 2

theorem P_succ (c : ℕ) : P (c + 1) = P c + (3 * c + 1) := by
  unfold P
  cases c with
  | zero => norm_num
  | succ k =>
    have h1 : 3 * (k + 1 + 1) - 1 = 3 * k + 5 := by omega
    have h2 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
    rw [h1, h2]
    have h3 : (k + 1 + 1) * (3 * k + 5) = (k + 1) * (3 * k + 2) + 2 * (3 * (k + 1) + 1) := by
      ring
    rw [h3, Nat.add_mul_div_left _ _ (by norm_num)]

theorem P_strict {c c' : ℕ} (h : c < c') : P c < P c' := by
  induction c' with
  | zero => omega
  | succ k ih =>
    rw [P_succ]
    rcases (show c < k ∨ c = k by omega) with h1 | h1
    · have h2 := ih h1
      omega
    · rw [h1]
      omega

theorem P_mono {c c' : ℕ} (h : c ≤ c') : P c ≤ P c' := by
  rcases Nat.lt_or_eq_of_le h with h1 | h1
  · exact le_of_lt (P_strict h1)
  · rw [h1]

theorem P_inj {c c' : ℕ} (h : P c = P c') : c = c' := by
  rcases Nat.lt_trichotomy c c' with h1 | h1 | h1
  · have h2 := P_strict h1
    omega
  · exact h1
  · have h2 := P_strict h1
    omega

theorem ble_false {x y : ℕ} (h : ¬ x ≤ y) : Nat.ble x y = false := by
  cases hb : Nat.ble x y
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) h

/-- `P` with kernel-friendly operations. -/
noncomputable def pk (z : ℕ) : ℕ := Nat.div (Nat.mul z (Nat.sub (Nat.mul 3 z) 1)) 2

theorem pk_eq (z : ℕ) : pk z = P z := rfl

/-- Pentagonal bitmask: bit `P z` for `z = z0, z0 + 1, ...` while `P z ≤ m` (fuel `f`). -/
noncomputable def pb (m f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih z => bif Nat.ble (pk z) m then Nat.lor (Nat.pow 2 (pk z)) (ih (Nat.add z 1))
      else 0) f

theorem pb_spec (m f : ℕ) : ∀ z0 v, v ≤ m →
    (Nat.testBit (pb m f z0) v = true ↔ ∃ i, i < f ∧ P (z0 + i) = v) := by
  induction f with
  | zero =>
    intro z0 v _
    have h : pb m 0 z0 = 0 := rfl
    rw [h, Nat.zero_testBit]
    constructor
    · intro h1
      simp at h1
    · rintro ⟨i, hi, _⟩
      omega
  | succ f ih =>
    intro z0 v hv
    have h : pb m (f + 1) z0 = bif Nat.ble (pk z0) m then
        Nat.lor (Nat.pow 2 (pk z0)) (pb m f (Nat.add z0 1)) else 0 := rfl
    rw [h, pk_eq]
    by_cases hz : P z0 ≤ m
    · rw [Nat.ble_eq_true_of_le hz, cond_true]
      have h2 : Nat.lor (Nat.pow 2 (P z0)) (pb m f (Nat.add z0 1)) =
          2 ^ P z0 ||| pb m f (z0 + 1) := rfl
      rw [h2, Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true_iff, decide_eq_true_eq,
        ih (z0 + 1) v hv]
      constructor
      · rintro (h3 | ⟨i, hi, h3⟩)
        · refine ⟨0, by omega, ?_⟩
          rw [Nat.add_zero]
          exact h3
        · refine ⟨i + 1, by omega, ?_⟩
          rw [← h3]
          congr 1
          omega
      · rintro ⟨i, hi, h3⟩
        cases i with
        | zero =>
          left
          rw [Nat.add_zero] at h3
          exact h3
        | succ i =>
          right
          refine ⟨i, by omega, ?_⟩
          rw [← h3]
          congr 1
          omega
    · rw [ble_false hz, cond_false, Nat.zero_testBit]
      constructor
      · intro h1
        simp at h1
      · rintro ⟨i, _, h3⟩
        have h4 := P_mono (show z0 ≤ z0 + i by omega)
        omega

theorem bit_eq (B v : ℕ) :
    Nat.land 1 (Nat.shiftRight B v) = if Nat.testBit B v = true then 1 else 0 := by
  have h1 : Nat.land 1 (Nat.shiftRight B v) = (B >>> v) % 2 := Nat.one_and_eq_mod_two (B >>> v)
  have h2 : Nat.testBit B v = (1 &&& (B >>> v) != 0) := rfl
  rw [h1, h2, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (B >>> v) with h | h <;> rw [h] <;> decide

theorem G_le (m a b B : ℕ) (hB : ∀ v, v ≤ m → (Nat.testBit B v = true ↔ ∃ c, c < m + 1 ∧ P c = v))
    (h : T a + Q b ≤ m) : G m a b = Nat.land 1 (Nat.shiftRight B (m - T a - Q b)) := by
  rw [bit_eq]
  unfold G
  by_cases hex : ∃ c, c < m + 1 ∧ P c = m - T a - Q b
  · obtain ⟨c0, hc0, hpc0⟩ := hex
    rw [if_pos ((hB (m - T a - Q b) (by omega)).2 ⟨c0, hc0, hpc0⟩)]
    rw [Finset.sum_eq_single_of_mem c0 (Finset.mem_range.2 hc0)]
    · rw [if_pos (show T a + Q b + P c0 = m by omega)]
    · intro c _ hc
      rw [if_neg]
      intro h1
      exact hc (P_inj (by omega))
  · have hf : ¬ Nat.testBit B (m - T a - Q b) = true :=
      fun h1 => hex ((hB (m - T a - Q b) (by omega)).1 h1)
    rw [if_neg hf]
    apply Finset.sum_eq_zero
    intro c hc
    rw [if_neg]
    intro h1
    exact hex ⟨c, Finset.mem_range.1 hc, by omega⟩

theorem G_gt (m a b : ℕ) (h : m < T a + Q b) : G m a b = 0 := by
  unfold G
  apply Finset.sum_eq_zero
  intro c _
  rw [if_neg]
  omega

/-- Inner count: `b = b0, b0 + 1, ...` while `4 * (b * b) ≤ w`, adding bit `w - 4 * (b * b)`
of `B` (fuel `f`). -/
noncomputable def cb (B w f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih b => bif Nat.ble (Nat.mul 4 (Nat.mul b b)) w then
      Nat.add (Nat.land 1 (Nat.shiftRight B (Nat.sub w (Nat.mul 4 (Nat.mul b b)))))
        (ih (Nat.add b 1))
      else 0) f

theorem cb_spec (m a B : ℕ)
    (hB : ∀ v, v ≤ m → (Nat.testBit B v = true ↔ ∃ c, c < m + 1 ∧ P c = v))
    (ha : T a ≤ m) (f : ℕ) :
    ∀ b0, cb B (m - T a) f b0 = ∑ i ∈ Finset.range f, G m a (b0 + i) := by
  induction f with
  | zero =>
    intro b0
    rw [Finset.sum_range_zero]
    rfl
  | succ f ih =>
    intro b0
    have hq : Nat.mul 4 (Nat.mul b0 b0) = Q b0 := by
      show 4 * (b0 * b0) = (2 * b0) ^ 2
      ring
    have h : cb B (m - T a) (f + 1) b0 = bif Nat.ble (Nat.mul 4 (Nat.mul b0 b0)) (m - T a) then
        Nat.add (Nat.land 1 (Nat.shiftRight B (Nat.sub (m - T a) (Nat.mul 4 (Nat.mul b0 b0)))))
          (cb B (m - T a) f (Nat.add b0 1)) else 0 := rfl
    rw [h, hq, Finset.sum_range_succ', Nat.add_zero b0]
    by_cases hb : Q b0 ≤ m - T a
    · rw [Nat.ble_eq_true_of_le hb, cond_true]
      show Nat.land 1 (Nat.shiftRight B (m - T a - Q b0)) + cb B (m - T a) f (b0 + 1) =
        ∑ i ∈ Finset.range f, G m a (b0 + (i + 1)) + G m a b0
      rw [ih (b0 + 1), ← G_le m a b0 B hB (by omega), add_comm (G m a b0)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      omega
    · rw [ble_false hb, cond_false, G_gt m a b0 (by omega), Finset.sum_eq_zero]
      intro i _
      apply G_gt
      have h4 := Q_mono (show b0 ≤ b0 + (i + 1) by omega)
      omega

/-- Outer count: `a = a0, a0 + 1, ...` while `T a ≤ m`, adding the inner counts (fuel `f`). -/
noncomputable def ca (B m f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih a => bif Nat.ble (Nat.div (Nat.mul a (Nat.add a 1)) 2) m then
      Nat.add (cb B (Nat.sub m (Nat.div (Nat.mul a (Nat.add a 1)) 2)) (Nat.add m 1) 0)
        (ih (Nat.add a 1))
      else 0) f

theorem ca_spec (m B : ℕ)
    (hB : ∀ v, v ≤ m → (Nat.testBit B v = true ↔ ∃ c, c < m + 1 ∧ P c = v)) (f : ℕ) :
    ∀ a0, ca B m f a0 =
      ∑ i ∈ Finset.range f, ∑ b ∈ Finset.range (m + 1), G m (a0 + i) b := by
  induction f with
  | zero =>
    intro a0
    rw [Finset.sum_range_zero]
    rfl
  | succ f ih =>
    intro a0
    have h : ca B m (f + 1) a0 = bif Nat.ble (T a0) m then
        cb B (m - T a0) (m + 1) 0 + ca B m f (a0 + 1) else 0 := rfl
    rw [h, Finset.sum_range_succ', Nat.add_zero a0]
    by_cases ha : T a0 ≤ m
    · rw [Nat.ble_eq_true_of_le ha, cond_true, ih (a0 + 1), cb_spec m a0 B hB ha,
        add_comm (∑ i ∈ Finset.range (m + 1), G m a0 (0 + i))]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        rw [show a0 + 1 + i = a0 + (i + 1) by omega]
      · apply Finset.sum_congr rfl
        intro i _
        rw [Nat.zero_add]
    · rw [ble_false ha, cond_false]
      have hz : ∀ a, a0 ≤ a → ∑ b ∈ Finset.range (m + 1), G m a b = 0 := by
        intro a ha'
        apply Finset.sum_eq_zero
        intro b _
        apply G_gt
        have h4 := T_mono ha'
        omega
      rw [hz a0 le_rfl, Finset.sum_eq_zero (fun i _ => hz (a0 + (i + 1)) (by omega))]

/-- Fast evaluation of `r m`. -/
noncomputable def cnt (m : ℕ) : ℕ := ca (pb m (Nat.add m 1) 0) m (Nat.add m 1) 0

theorem cnt_eq (m : ℕ) : cnt m = r m := by
  have hB : ∀ v, v ≤ m →
      (Nat.testBit (pb m (m + 1) 0) v = true ↔ ∃ c, c < m + 1 ∧ P c = v) := by
    intro v hv
    rw [pb_spec m (m + 1) 0 v hv]
    simp only [Nat.zero_add]
  have h : cnt m = ca (pb m (m + 1) 0) m (m + 1) 0 := rfl
  rw [h, ca_spec m _ hB (m + 1) 0, r_eq]
  simp only [Nat.zero_add]

/-- `chkW W n` checks `0 < W[i]` and `cnt W[i] = n + i` along `W`. -/
noncomputable def chkW (W : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun m _ ih n => Nat.ble 1 m && (Nat.beq (cnt m) n && ih (Nat.add n 1))) W

theorem chkW_sound (W : List ℕ) : ∀ n, chkW W n = true →
    ∀ i, i < W.length → ∃ m, 0 < m ∧ r m = n + i := by
  induction W with
  | nil =>
    intro n _ i hi
    simp at hi
  | cons m W ih =>
    intro n h i hi
    have h' : (Nat.ble 1 m && (Nat.beq (cnt m) n && chkW W (n + 1))) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    cases i with
    | zero =>
      refine ⟨m, Nat.le_of_ble_eq_true h1, ?_⟩
      rw [← cnt_eq]
      exact Nat.eq_of_beq_eq_true h2
    | succ i =>
      have hi' : i < W.length := by
        rw [List.length_cons] at hi
        omega
      obtain ⟨m', hm', hr⟩ := ih (n + 1) h3 i hi'
      exact ⟨m', hm', by rw [hr]; omega⟩

theorem chunkW (W : List ℕ) (n0 c : ℕ) (h : (chkW W n0 && Nat.beq W.length c) = true) :
    ∀ n, n0 ≤ n → n < n0 + c → ∃ m, 0 < m ∧ r m = n := by
  intro n h1 h2
  rw [Bool.and_eq_true] at h
  have hc : W.length = c := Nat.eq_of_beq_eq_true h.2
  obtain ⟨m, hm, hr⟩ := chkW_sound W n0 h.1 (n - n0) (by omega)
  exact ⟨m, hm, by rw [hr]; omega⟩

/-- Witnesses for `n = 1, ..., 44`. -/
def W0 : List ℕ := [2, 1, 5, 19, 15, 22, 37, 92, 71, 156, 136, 222, 206, 211, 257, 292, 506, 402, 577, 521, 632, 789, 682, 796, 742, 1006, 1046, 1192, 1346, 1482, 1312, 1507, 2021, 1522, 2172, 1977, 1962, 2007, 2161, 2479, 2502, 3047, 2761, 2326]

/-- Witnesses for `n = 45, ..., 56`. -/
def W1 : List ℕ := [3097, 2876, 3316, 3216, 3421, 3386, 3902, 3652, 4406, 4356, 4587, 4492]

/-- Witnesses for `n = 57, ..., 65`. -/
def W2 : List ℕ := [4342, 4917, 4811, 5472, 5406, 5966, 5812, 5329, 5346]

/-- Witnesses for `n = 66, ..., 72`. -/
def W3 : List ℕ := [6212, 6947, 6681, 5757, 7946, 6792, 7177]

/-- Witnesses for `n = 73, ..., 78`. -/
def W4 : List ℕ := [6641, 7297, 8661, 8871, 8321, 8332]

/-- Witnesses for `n = 79, ..., 83`. -/
def W5 : List ℕ := [8937, 7607, 8507, 10146, 9336]

/-- Witnesses for `n = 84, ..., 87`. -/
def W6 : List ℕ := [9662, 11756, 9816, 10271]

/-- Witnesses for `n = 88, ..., 91`. -/
def W7 : List ℕ := [11027, 9376, 10687, 13162]

/-- Witnesses for `n = 92, ..., 95`. -/
def W8 : List ℕ := [13002, 11237, 10652, 10887]

/-- Witnesses for `n = 96, ..., 98`. -/
def W9 : List ℕ := [14117, 12512, 14691]

/-- Witnesses for `n = 99, ..., 100`. -/
def W10 : List ℕ := [13057, 11737]

theorem c0 : (chkW W0 1 && Nat.beq W0.length 44) = true := by
  decide +kernel

theorem c1 : (chkW W1 45 && Nat.beq W1.length 12) = true := by
  decide +kernel

theorem c2 : (chkW W2 57 && Nat.beq W2.length 9) = true := by
  decide +kernel

theorem c3 : (chkW W3 66 && Nat.beq W3.length 7) = true := by
  decide +kernel

theorem c4 : (chkW W4 73 && Nat.beq W4.length 6) = true := by
  decide +kernel

theorem c5 : (chkW W5 79 && Nat.beq W5.length 5) = true := by
  decide +kernel

theorem c6 : (chkW W6 84 && Nat.beq W6.length 4) = true := by
  decide +kernel

theorem c7 : (chkW W7 88 && Nat.beq W7.length 4) = true := by
  decide +kernel

theorem c8 : (chkW W8 92 && Nat.beq W8.length 4) = true := by
  decide +kernel

theorem c9 : (chkW W9 96 && Nat.beq W9.length 3) = true := by
  decide +kernel

theorem c10 : (chkW W10 99 && Nat.beq W10.length 2) = true := by
  decide +kernel

theorem witness (n : ℕ) (h1 : n ≤ 100) (h2 : 0 < n) : ∃ m, 0 < m ∧ r m = n := by
  have g0 := chunkW _ _ _ c0
  have g1 := chunkW _ _ _ c1
  have g2 := chunkW _ _ _ c2
  have g3 := chunkW _ _ _ c3
  have g4 := chunkW _ _ _ c4
  have g5 := chunkW _ _ _ c5
  have g6 := chunkW _ _ _ c6
  have g7 := chunkW _ _ _ c7
  have g8 := chunkW _ _ _ c8
  have g9 := chunkW _ _ _ c9
  have g10 := chunkW _ _ _ c10
  by_cases a0 : n < 1 + 44
  · exact g0 n (by omega) a0
  by_cases a1 : n < 45 + 12
  · exact g1 n (by omega) a1
  by_cases a2 : n < 57 + 9
  · exact g2 n (by omega) a2
  by_cases a3 : n < 66 + 7
  · exact g3 n (by omega) a3
  by_cases a4 : n < 73 + 6
  · exact g4 n (by omega) a4
  by_cases a5 : n < 79 + 5
  · exact g5 n (by omega) a5
  by_cases a6 : n < 84 + 4
  · exact g6 n (by omega) a6
  by_cases a7 : n < 88 + 4
  · exact g7 n (by omega) a7
  by_cases a8 : n < 92 + 4
  · exact g8 n (by omega) a8
  by_cases a9 : n < 96 + 3
  · exact g9 n (by omega) a9
  exact g10 n (by omega) (by omega)

end OMA.A254677H1

theorem OMA.solution : OMA.R_oeis_a254677_R1.H1 := by
  intro n h1 h2
  exact OMA.A254677H1.witness n h1 h2
