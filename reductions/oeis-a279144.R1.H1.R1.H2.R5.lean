import OMAReductions.R_oeis_a279144_R1_H1_R1

-- Reduction oeis-a279144.R1.H1.R1.H2.R5 of step oeis-a279144.R1.H1.R1.H2
-- Credit: @nodex0
-- Thanks to @thehalvo: the checkerboard invariant and the moving-front certificate are reused here.

/-!
# Rule 137: row 4 is quiet if it is quiet in the late cone

`main : H1 → H2 → OMA.R_oeis_a279144_R1_H1_R1.H2` with
  H1 : row 4 quiet (period two once the front is 15 cells past) on the columns x < 64,
  H2 : row 4 quiet at the points with 3x ≤ 2t + 24 (inner two thirds of the half-axis).
Proof: strong induction on time.  Points outside the late cone are copied from x - 2^(m+1) at
time t - 2^(m+1) by the static diamond walls |x|+|y| = 2^k - 2 (localised in time).  The walls need their gate whites (2^k-3, 0), (2^k-2, 1) dark up to time t+2; these are
axis cells, obtained from the front certificate of R1H1R1 (depth ≤ 21, residues 29/30 mod 32)
and from the period six of rows 0..3 (the `strip` argument of R1H1R1, localised in time: it only
needs row 4 at earlier times, which the induction provides).
Preambles from reductions oeis-a279144.R1.H1.R1 and oeis-a279144.R1.H1.R1.H1.R2.
-/

namespace OMA.R_oeis_a279144_R1_H1_R1_H2_R5

open OMA.S_oeis_a279144

private def update (c e w n s : Bool) : Bool :=
  (137 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

theorem reflectY (t : ℕ) (i j : ℤ) : cell 137 t i (-j) = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell, show -j + 1 = -(j - 1) by omega, show -j - 1 = -(j + 1) by omega, ih]
    congr 1
    omega

theorem reflectX (t : ℕ) (i j : ℤ) : cell 137 t (-i) j = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell, show -i + 1 = -(i - 1) by omega, show -i - 1 = -(i + 1) by omega, ih]
    congr 1
    omega

/-! ## Checkerboard invariant (thehalvo, notes 575663 / 575687) -/

private def uniform (t : ℕ) (i j : ℤ) (b : Bool) : Prop :=
  cell 137 t (i+1) j = b ∧ cell 137 t (i-1) j = b ∧
  cell 137 t i (j+1) = b ∧ cell 137 t i (j-1) = b

theorem live_birth (a b c d : Bool) : update false a b c d = true ↔
    a = false ∧ b = false ∧ c = false ∧ d = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private def WhiteSupported (t : ℕ) : Prop := ∀ i j : ℤ, (i+j)%2 = 1 →
  cell 137 t i j = true → uniform t i j true

theorem whiteBirth (t : ℕ) (h : WhiteSupported t) (i j : ℤ) (hw : (i+j)%2 = 1) :
    cell 137 (t+1) i j = true ↔ uniform t i j false := by
  change update (cell 137 t i j) _ _ _ _ = true ↔ _
  cases hc : cell 137 t i j with
  | false => exact live_birth _ _ _ _
  | true =>
    obtain ⟨he,hw',hn,hs⟩ := h i j hw hc
    simp only [uniform, he,hw',hn,hs]
    decide

theorem blackRebirth (t : ℕ) (h : WhiteSupported t) (i j : ℤ) (hb : (i+j)%2 = 0)
    (hc : cell 137 t i j = false) : cell 137 (t+1) i j = true := by
  have neigh (u v : ℤ) (odd : (u+v)%2 = 1) (back : uniform t u v true → cell 137 t i j = true) :
      cell 137 t u v = false := by
    cases he : cell 137 t u v with
    | false => rfl
    | true =>
      have h1 := back (h u v odd he)
      rw [hc] at h1
      exact absurd h1 (by decide)
  have east := neigh (i+1) j (by omega) (fun hh => by simpa [uniform] using hh.2.1)
  have west := neigh (i-1) j (by omega) (fun hh => by simpa [uniform] using hh.1)
  have north := neigh i (j+1) (by omega) (fun hh => by simpa [uniform] using hh.2.2.2)
  have south := neigh i (j-1) (by omega) (fun hh => by simpa [uniform] using hh.2.2.1)
  change update (cell 137 t i j) _ _ _ _ = true
  rw [hc,east,west,north,south]
  decide

theorem whiteSupported : ∀ t, WhiteSupported t := by
  intro t
  induction t with
  | zero =>
    intro i j hw h
    have hpair : i=0 ∧ j=0 := by simpa [cell] using h
    omega
  | succ t ih =>
    intro i j hw h
    obtain ⟨he,hw',hn,hs⟩ := (whiteBirth t ih i j hw).mp h
    exact ⟨blackRebirth t ih _ _ (by omega) he, blackRebirth t ih _ _ (by omega) hw',
      blackRebirth t ih _ _ (by omega) hn, blackRebirth t ih _ _ (by omega) hs⟩

theorem white_iff (t : ℕ) (i j : ℤ) (hw : (i+j)%2=1) :
    cell 137 (t+1) i j = true ↔ uniform t i j false := whiteBirth t (whiteSupported t) i j hw

theorem black_off_on (t : ℕ) (i j : ℤ) (hb : (i+j)%2=0)
    (hc : cell 137 t i j = false) : cell 137 (t+1) i j = true :=
  blackRebirth t (whiteSupported t) i j hb hc

private def blank (t : ℕ) (i j : ℤ) : Bool :=
  !(cell 137 t (i+1) j || cell 137 t (i-1) j || cell 137 t i (j+1) || cell 137 t i (j-1))

theorem white_next (t : ℕ) (i j : ℤ) (hw : (i+j)%2=1) : cell 137 (t+1) i j = blank t i j := by
  have h := white_iff t i j hw
  have agree : ∀ z a b c d : Bool,
      (z = true ↔ a = false ∧ b = false ∧ c = false ∧ d = false) → z = !(a || b || c || d) := by
    decide
  exact agree _ _ _ _ _ h

/-! ## Natural-number coordinates -/

private def C (t x y : ℕ) : Bool := cell 137 t (x : ℤ) (y : ℤ)

private def lft (x : ℕ) : ℕ := if x = 0 then 1 else x - 1

private def dnn (y : ℕ) : ℕ := if y = 0 then 1 else y - 1

theorem west (t x y : ℕ) : cell 137 t ((x : ℤ) - 1) (y : ℤ) = C t (lft x) y := by
  unfold C lft
  split
  · subst_vars
    simpa using reflectX t 1 (y : ℤ)
  · rw [show ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 by omega]

theorem south (t x y : ℕ) : cell 137 t (x : ℤ) ((y : ℤ) - 1) = C t x (dnn y) := by
  unfold C dnn
  split
  · subst_vars
    simpa using reflectY t (x : ℤ) 1
  · rw [show ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 by omega]

theorem stepC (t x y : ℕ) : C (t+1) x y =
    update (C t x y) (C t (x+1) y) (C t (lft x) y) (C t x (y+1)) (C t x (dnn y)) := by
  have h : C (t+1) x y = update (cell 137 t x y) (cell 137 t ((x:ℤ)+1) y)
      (cell 137 t ((x:ℤ)-1) y) (cell 137 t x ((y:ℤ)+1)) (cell 137 t x ((y:ℤ)-1)) := rfl
  rw [h, west, south]
  simp only [C, Nat.cast_add, Nat.cast_one]

theorem whiteN (t x y : ℕ) (hw : (x + y) % 2 = 1) :
    C (t+1) x y = !(C t (x+1) y || C t (lft x) y || C t x (y+1) || C t x (dnn y)) := by
  have h := white_next t (x : ℤ) (y : ℤ) (by omega)
  unfold blank at h
  rw [west, south] at h
  have e1 : cell 137 t ((x:ℤ)+1) (y:ℤ) = C t (x+1) y := by simp only [C, Nat.cast_add, Nat.cast_one]
  have e2 : cell 137 t (x:ℤ) ((y:ℤ)+1) = C t x (y+1) := by simp only [C, Nat.cast_add, Nat.cast_one]
  rw [e1, e2] at h
  exact h

theorem blackStep (t x y : ℕ) (hb : (x + y) % 2 = 0) :
    C (t+1) x y = (if C t x y then xor (xor (C t (x+1) y) (C t (lft x) y))
      (xor (C t x (y+1)) (C t x (dnn y))) else true) := by
  cases hc : C t x y with
  | false => exact black_off_on t (x : ℤ) (y : ℤ) (by omega) hc
  | true =>
    rw [stepC, hc]
    simp only [if_true]
    cases C t (x+1) y <;> cases C t (lft x) y <;> cases C t x (y+1) <;> cases C t x (dnn y) <;> rfl

theorem lightcone (t : ℕ) : ∀ x y : ℕ, t < x + y → C t x y = decide (t % 2 = 1) := by
  induction t with
  | zero =>
    intro x y h
    show decide (((x:ℤ) = 0) ∧ ((y:ℤ) = 0)) = decide (0 % 2 = 1)
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  | succ t ih =>
    intro x y h
    rw [stepC, ih x y (by omega), ih (x+1) y (by omega),
      ih (lft x) y (by unfold lft; split <;> omega),
      ih x (y+1) (by omega), ih x (dnn y) (by unfold dnn; split <;> omega)]
    by_cases h2 : t % 2 = 1
    · rw [decide_eq_true h2, decide_eq_false (show ¬ ((t+1) % 2 = 1) by omega)]; decide
    · rw [decide_eq_false h2, decide_eq_true (show (t+1) % 2 = 1 by omega)]; decide

/-! ## Swap symmetry -/

theorem swapXY (t : ℕ) (i j : ℤ) : cell 137 t j i = cell 137 t i j := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j+1), ih i (j-1), ih (i+1) j, ih (i-1) j]
    congr 1
    omega

theorem C_swap (t x y : ℕ) : C t y x = C t x y := swapXY t (x : ℤ) (y : ℤ)

/-! ## The front layer is Pascal's triangle mod 2 -/

/-- parity of a binomial coefficient -/
private def ch (n j : ℕ) : Bool := decide (n.choose j % 2 = 1)

theorem ch_zero (n : ℕ) : ch n 0 = true := by simp [ch]

theorem ch_self (n : ℕ) : ch n n = true := by simp [ch]

theorem ch_succ (n j : ℕ) : ch (n+1) (j+1) = xor (ch n j) (ch n (j+1)) := by
  unfold ch
  rw [Nat.choose_succ_succ]
  generalize n.choose j = a
  generalize n.choose (j+1) = b
  by_cases h1 : (a + b) % 2 = 1 <;> by_cases h2 : a % 2 = 1 <;> by_cases h3 : b % 2 = 1 <;>
    simp [h1, h2, h3] <;> omega

/-- value of the front layer `x + y = t` -/
private def frontVal (t y : ℕ) : Bool :=
  if t % 2 = 0 then (decide (y % 2 = 0) && ch (t / 2) (y / 2)) else !(ch (t / 2) (y / 2))

theorem fv_even (n y : ℕ) : frontVal (2 * n) y = (decide (y % 2 = 0) && ch n (y / 2)) := by
  unfold frontVal
  rw [if_pos (by omega), show 2 * n / 2 = n by omega]

theorem fv_odd (n y : ℕ) : frontVal (2 * n + 1) y = !(ch n (y / 2)) := by
  unfold frontVal
  rw [if_neg (by omega), show (2 * n + 1) / 2 = n by omega]

theorem upd_even (w s : Bool) : update false false w false s = !(w || s) := by
  cases w <;> cases s <;> decide

theorem upd_odd (w s : Bool) : update true true w true s = xor w s := by
  cases w <;> cases s <;> decide

theorem front : ∀ t x y : ℕ, x + y = t → C t x y = frontVal t y := by
  intro t
  induction t with
  | zero =>
    intro x y h
    rw [show x = 0 by omega, show y = 0 by omega]
    decide
  | succ t ih =>
    intro x y h
    rw [stepC, lightcone t x y (by omega), lightcone t (x+1) y (by omega),
      lightcone t x (y+1) (by omega)]
    have hw : C t (lft x) y = if x = 0 then decide (t % 2 = 1) else frontVal t y := by
      unfold lft
      by_cases hx : x = 0
      · rw [if_pos hx, if_pos hx]; exact lightcone t 1 y (by omega)
      · rw [if_neg hx, if_neg hx]; exact ih (x-1) y (by omega)
    have hs : C t x (dnn y) = if y = 0 then decide (t % 2 = 1) else frontVal t (y-1) := by
      unfold dnn
      by_cases hy : y = 0
      · rw [if_pos hy, if_pos hy]; exact lightcone t x 1 (by omega)
      · rw [if_neg hy, if_neg hy]; exact ih x (y-1) (by omega)
    rw [hw, hs]
    rcases Nat.even_or_odd' t with ⟨n, rfl | rfl⟩
    · -- t = 2n : new layer is white, odd
      rw [show decide (2 * n % 2 = 1) = false from decide_eq_false (by omega), upd_even, fv_odd]
      by_cases hx : x = 0
      · have hy : y = 2 * n + 1 := by omega
        rw [if_pos hx, if_neg (by omega), hy, show 2 * n + 1 - 1 = 2 * n by omega, fv_even,
          show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega, ch_self]
        simp
      · by_cases hy0 : y = 0
        · rw [if_neg hx, if_pos hy0, hy0, fv_even, ch_zero]
          simp
        · rw [if_neg hx, if_neg hy0, fv_even, fv_even]
          rcases Nat.even_or_odd' y with ⟨j, rfl | rfl⟩
          · have e1 : (2 * j - 1) % 2 = 1 := by omega
            have e2 : 2 * j / 2 = j := by omega
            simp [e1, e2]
          · have e1 : 2 * j + 1 - 1 = 2 * j := by omega
            have e2 : 2 * j / 2 = j := by omega
            have e3 : (2 * j + 1) / 2 = j := by omega
            simp [e1, e2, e3]
    · -- t = 2n+1 : new layer is black, even
      rw [show decide ((2 * n + 1) % 2 = 1) = true from decide_eq_true (by omega), upd_odd,
        show 2 * n + 1 + 1 = 2 * (n + 1) by ring, fv_even]
      by_cases hx : x = 0
      · have hy : y = 2 * (n + 1) := by omega
        rw [if_pos hx, if_neg (by omega), hy, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, fv_odd,
          show (2 * n + 1) / 2 = n by omega, show 2 * (n + 1) / 2 = n + 1 by omega, ch_self, ch_self]
        simp
      · by_cases hy0 : y = 0
        · rw [if_neg hx, if_pos hy0, hy0, fv_odd, ch_zero, ch_zero]
          simp
        · rw [if_neg hx, if_neg hy0, fv_odd, fv_odd]
          rcases Nat.even_or_odd' y with ⟨j, rfl | rfl⟩
          · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
            have e1 : (2 * (i + 1) - 1) / 2 = i := by omega
            have e2 : 2 * (i + 1) / 2 = i + 1 := by omega
            have e3 : 2 * (i + 1) % 2 = 0 := by omega
            rw [e1, e2, e3, ch_succ]
            cases ch n i <;> cases ch n (i + 1) <;> rfl
          · have e1 : 2 * j + 1 - 1 = 2 * j := by omega
            have e2 : 2 * j / 2 = j := by omega
            have e3 : (2 * j + 1) / 2 = j := by omega
            have e4 : (2 * j + 1) % 2 = 1 := by omega
            rw [e1, e2, e3, e4]
            cases ch n j <;> rfl

/-- Row `2^m - 1` of Pascal's triangle is odd (Lucas). -/
theorem choose_mersenne (m : ℕ) : ∀ j, j ≤ 2 ^ m - 1 → (2 ^ m - 1).choose j % 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction m with
  | zero =>
    intro j hj
    have : j = 0 := by simpa using hj
    subst this
    simp
  | succ m ih =>
    intro j hj
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have key := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2 ^ (m + 1) - 1) (k := j) (p := 2)
    have h1 : (2 ^ (m + 1) - 1) % 2 = 1 := by omega
    have h2 : (2 ^ (m + 1) - 1) / 2 = 2 ^ m - 1 := by omega
    rw [h1, h2] at key
    have h3 : Nat.choose 1 (j % 2) = 1 := by
      rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h] <;> rfl
    rw [h3, one_mul] at key
    have h4 := ih (j / 2) (by omega)
    unfold Nat.ModEq at key
    omega

/-- At time `2^(m+1) - 2` the front layer alternates. -/
theorem front_wall (m x y : ℕ) (h : x + y = 2 ^ (m + 1) - 2) :
    C (2 ^ (m + 1) - 2) x y = decide (y % 2 = 0) := by
  rw [front _ x y h]
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  unfold frontVal
  rw [if_pos (by omega), show (2 ^ (m + 1) - 2) / 2 = 2 ^ m - 1 by omega]
  have hc : ch (2 ^ m - 1) (y / 2) = true := by
    unfold ch
    rw [choose_mersenne m (y / 2) (by omega)]
    rfl
  rw [hc, Bool.and_true]


/-! ## Front certificate of R1H1R1 (depth ≤ 21, period 32) -/

private def phase (t : ℕ) : ℕ := if t < 25 then t else 25 + (t - 25) % 32

private def nextPhase (p : ℕ) : ℕ := if p = 56 then 25 else p + 1

lemma phase_lt (t : ℕ) : phase t < 57 := by unfold phase; split <;> omega

lemma phase_succ (t : ℕ) : phase (t + 1) = nextPhase (phase t) := by
  unfold phase nextPhase
  split <;> split <;> split <;> omega

lemma phase_shift (t k : ℕ) (hk : k ≤ 8) : phase (t + k) = phase (phase t + k) := by
  unfold phase
  split_ifs <;> omega

private def masks : Array ℕ := #[
  0x1,
  0xfffffdfffff3ffffc7ffff0ffffc1ffff03fffc07fff00fffc01fff003ffc007ff000ffc001ff0003fc0007f0000fc0001f00003c0000600000000000,
  0x10000000000500000000001,
  0xfffffdfffff3ffffc7ffff0ffffc1ffff03fffc07fff00fffc01fff003ffc007ff000ffc001ff0003fc0007e0000f00001a0000000000200000000000,
  0x100000000001000000000150000000000100000000001,
  0xfffffdfffff3ffffc7ffff0ffffc1ffff03fffc07fff00fffc01fff003ffc007fe000ff0001fe0003f00006a0000000000a0000300000600000000000,
  0x1000000000050000080001100002000055000020000110000080000500000000001,
  0xfffffdfffff3ffffc7ffff0ffffc1ffff03fffc07ffe00fff001ffa003fc0007e8000f10001a200000000022000010000080000000000200000000000,
  0x1000000000010000000000500000c000110000200015d0000200001100000c000050000000000100000000001,
  0xfffffdfffff3ffffc7fffe0ffff01fffe03fff007ffa00ffc401fea003f14006aa000050000aa0003140006a0000c40001a0000300000600000000000,
  0x100000000005000008000010000000000400000000110000200005410002000011000000000004000000000010000080000500000000001,
  0xfffff1ffffa3fffc07fff80ffff01fffa03ffc407eeb00f11c01a2e0000700022e00011c000eb0003c40007a0000f0000180000000000200000000000,
  0x1500000c000050000000010500000000151000200015d500020000151000000001050000000000500000c000150000000000100000000001,
  0xffff05fffea3fffc47fefa0ff1c01feaa03f01006aaa00050000aaa003010006aa0001c0000fa0003c40006a0000040000a0000300000600000000000,
  0x10400002000505000880011510020000541500200001151000880005050000200010400000000054000020000110000080000500000000001,
  0xfff1c5ffae23fc1407e88a0f10101a2aa000700022aa0010100088a000140002e20001c4000ab00000400022000010000080000000000200000000000,
  0x220005450008800115100220015d55002200011510008800054500022000115000088000550000200001100000c000050000000000100000000001,
  0xffc041fe88a3f10106aa2a0050000aa2a0310100688a00c04001a2200310000688000c00001a20003140006a0000c40001a0000300000600000000000,
  0x88011151020200541d502020011151000880005450002200011500008c000550000200001000000000004000000000010000080000500000000001,
  0xf11011a2eaa00750022eaa0110100e88a03c04007a2200f10401e8a003c04007a2000f1c001eb0003c40007a0000f0000180000000000200000000000,
  0x208015d4150208001555100088010545000220001140000800005400002800015000000000050000000000500000c000150000000000100000000001,
  0x50700aa8aa3000106a88a01c0400fa2203f10407e8b00fc0401fa0003f00007ea000fc0001fa0003c40006a0000040000a0000300000600000000000,
  0x200a011575108888050545000220101150000880005500003800015000000000050000200000400000000054000020000110000080000500000000001,
  0x10141088a8a0140402fa2201f1000fe8803fc1007faa00ff1001fea003fc0007e2000fc4001ab00000400022000010000080000000000200000000000,
  0x88080555450282201411500008c1005100000000011000000000150000a000055000088001550000200001100000c000050000000000100000000001,
  0xc00041a0a223071046be8a01fc140ffae03ff1007fea00ff0001f82003c0000688000000000a20003140006a0000c40001a0000300000600000000000,
  0x3a220141140800805005400002810015000080000150000e00007500008c005550002200011000000000004000000000010000080000500000000001,
  0xf151058be8b01fc042ffa001ff000ff8a03ff4007f8a00fd0401aaa0000040022200011c000eb0003c40007a0000f0000180000000000200000000000,
  0x82089500550200381405500028010045000080004140008000155400022800155000000001050000000000500000c000150000000000100000000001,
  0x1dc10a3faa307c106be0a01fc400fb8a03c704068ab00000400a20003000006aa0001c0000fa0003c40006a0000040000a0000300000600000000000,
  0x22220115051080b805044500008010455000a080555500223801155000880005050000200010400000000054000020000110000080000500000000001,
  0x1015108a8aa01c5402fb8a01c4000a8280000100222a0010100088a000140002e20001c4000ab00000400022000010000080000000000200000000000,
  0x8880050505022a8010555008a0c055d1002200011510008800054500022000115000088000550000200001100000c000050000000000100000000001,
  0xc14141a200a314004688aa0c05141a2ae0310100688a00c04001a2200310000688000c00001a20003140006a0000c40001a0000300000600000000000,
  0x23e80107540088000541400202801155000880005450002200011500008c000550000200001000000000004000000000010000080000500000000001,
  0xf14005e8aab3c07047a2a00f10001e88a03c04007a2200f10401e8a003c04007a2000f1c001eb0003c40007a0000f0000180000000000200000000000,
  0x8208055550022380115500088000545000220001140000800005400002800015000000000050000000000500000c000150000000000100000000001,
  0xfc0011fa22a3f10107e88a0fc0401fa2203f10407e8b00fc0401fa0003f00007ea000fc0001fa0003c40006a0000040000a0000300000600000000000,
  0x22000115100088000545000220001150000880005500003800015000000000050000200000400000000054000020000110000080000500000000001,
  0xff1011fe88a3fc0407fa220ff1001fe8803fc1007faa00ff1001fea003fc0007e2000fc4001ab00000400022000010000080000000000200000000000,
  0x880005450002200011500008c0005100000000011000000000150000a000055000088001550000200001100000c000050000000000100000000001,
  0xffc041ffa223ff1047fe8a0ffc141ffae03ff1007fea00ff0001f82003c0000688000000000a20003140006a0000c40001a0000300000600000000000,
  0x220001140000800005400002800015000080000150000e00007500008c005550002200011000000000004000000000010000080000500000000001,
  0xfff105ffe8b3ffc047ffa00fff001ff8a03ff4007f8a00fd0401aaa0000040022200011c000eb0003c40007a0000f0000180000000000200000000000,
  0x88000550000380005500028000045000080004140008000155400022800155000000001050000000000500000c000150000000000100000000001,
  0xfffc11fffaa3ffc107fe0a0ffc401fb8a03c704068ab00000400a20003000006aa0001c0000fa0003c40006a0000040000a0000300000600000000000,
  0x20000051000b800044500008000455000a080555500223801155000880005050000200010400000000054000020000110000080000500000000001,
  0xfff511ff8aa3fc5407fb8a0fc4001a8280000100222a0010100088a000140002e20001c4000ab00000400022000010000080000000000200000000000,
  0x80001505002a8004555008a0c155d1002200011510008800054500022000115000088000550000200001100000c000050000000000100000000001,
  0xff0141fa00a3c4004688aa0005140a2ae0310100688a00c04001a2200310000688000c00001a20003140006a0000c40001a0000300000600000000000,
  0x3e80047540088005541402202811155000880005450002200011500008c000550000200001000000000004000000000010000080000500000000001,
  0xfc4005a8aab000704222a00110000e88a03c04007a2200f10401e8a003c04007a2000f1c001eb0003c40007a0000f0000180000000000200000000000,
  0x88209555550222381515500088010545000220001140000800005400002800015000000000050000000000500000c000150000000000100000000001,
  0x10a222a3010106a88a01c0400fa2203f10407e8b00fc0401fa0003f00007ea000fc0001fa0003c40006a0000040000a0000300000600000000000,
  0x2222011515108888050545000220101150000880005500003800015000000000050000200000400000000054000020000110000080000500000000001,
  0x1010108888a0140402fa2201f1000fe8803fc1007faa00ff1001fea003fc0007e2000fc4001ab00000400022000010000080000000000200000000000,
  0x88880555450282201411500008c1005100000000011000000000150000a000055000088001550000200001100000c000050000000000100000000001]

private def entry (p : ℕ) (d j : ℤ) : Bool :=
  if d < (j.natAbs : ℤ) then decide (p % 2 = 1)
  else (masks[p]?.getD 0).testBit (22 * d.toNat + j.natAbs)

lemma tableInitial : ∀ d : Fin 22, ∀ j : Fin 22,
    entry 0 (d.val : ℤ) (j.val : ℤ) = decide (d.val = 0 ∧ j.val = 0) := by decide +kernel

lemma tableStep : ∀ q : Fin 57, ∀ d : Fin 22, ∀ j : Fin 22,
    entry (nextPhase q.val) (d.val : ℤ) (j.val : ℤ) =
      update (entry q.val (d.val-1 : ℤ) j.val) (entry q.val (d.val-2 : ℤ) j.val)
        (entry q.val d.val j.val) (entry q.val (d.val-1 : ℤ) (j.val+1 : ℤ))
        (entry q.val (d.val-1 : ℤ) (j.val-1 : ℤ)) := by decide +kernel

lemma entry_neg (q : ℕ) (d j : ℤ) : entry q d (-j) = entry q d j := by simp [entry]

private def LocalStep (q : ℕ) (d j : ℤ) : Prop :=
  entry (nextPhase q) d j = update (entry q (d-1) j) (entry q (d-2) j)
    (entry q d j) (entry q (d-1) (j+1)) (entry q (d-1) (j-1))

lemma flipStep (q : ℕ) (d j : ℤ) : LocalStep q d (-j) ↔ LocalStep q d j := by
  have swap (a b c e f : Bool) : update a b c e f = update a b c f e := by
    unfold update
    congr 1
    omega
  simp only [LocalStep, show -j+1 = -(j-1) by omega, show -j-1 = -(j+1) by omega, entry_neg]
  rw [swap _ _ _ (entry q (d-1) (j-1))]

lemma localStep (q : ℕ) (hq : q < 57) (d j : ℤ) (hd : d ≤ 21) : LocalStep q d j := by
  by_cases hout : d < (j.natAbs : ℤ)
  · have h1 : d-1 < (j.natAbs : ℤ) := by omega
    have h2 : d-2 < (j.natAbs : ℤ) := by omega
    have hp : d-1 < ((j+1).natAbs : ℤ) := by omega
    have hm : d-1 < ((j-1).natAbs : ℤ) := by omega
    have parity : nextPhase q % 2 = (q+1) % 2 := by unfold nextPhase; split <;> omega
    simp only [LocalStep, entry, if_pos hout, if_pos h1, if_pos h2, if_pos hp, if_pos hm, parity]
    by_cases h : q % 2 = 1
    · simp only [h, decide_true, show (q+1)%2 ≠ 1 by omega, decide_false]; decide
    · simp only [h, decide_false, show (q+1)%2 = 1 by omega, decide_true]; decide
  · have hpos (y : ℤ) (hy : 0 ≤ y) (hyd : y ≤ d) : LocalStep q d y := by
      have tab := tableStep ⟨q,hq⟩ ⟨d.toNat,by omega⟩ ⟨y.toNat,by omega⟩
      simpa only [LocalStep, show (d.toNat : ℤ) = d by omega, show (y.toNat : ℤ) = y by omega]
        using tab
    by_cases hy : 0 ≤ j
    · exact hpos j hy (by omega)
    · exact (flipStep q d j).mp (hpos (-j) (by omega) (by omega))

lemma entryZero (d j : ℤ) (hd : d ≤ 21) : entry 0 d j = decide (d = 0 ∧ j = 0) := by
  by_cases hout : d < (j.natAbs : ℤ)
  · have h : ¬ (d = 0 ∧ j = 0) := by omega
    simp only [entry, if_pos hout, h, decide_false]; rfl
  · have h0 := tableInitial ⟨d.toNat,by omega⟩ ⟨j.natAbs,by omega⟩
    have e : (d.toNat : ℤ) = d := by omega
    have hj : entry 0 d (j.natAbs : ℤ) = entry 0 d j := by simp only [entry, Int.natAbs_natCast]
    have he : (d.toNat = 0 ∧ j.natAbs = 0) ↔ (d=0 ∧ j=0) := by omega
    simpa only [e,hj,he] using h0

private def position (t : ℕ) (d j : ℤ) : Bool := cell 137 t ((t : ℤ)-d) j

lemma position_succ (t : ℕ) (d j : ℤ) :
    position (t+1) d j = update (position t (d-1) j) (position t (d-2) j)
      (position t d j) (position t (d-1) (j+1)) (position t (d-1) (j-1)) := by
  simp only [position, cell, update, Nat.cast_succ, show (t : ℤ)+1-d = t-(d-1) by omega,
    show (t : ℤ)-(d-1)+1 = t-(d-2) by omega, show (t : ℤ)-(d-1)-1 = t-d by omega]

/-- The half plane at depth at most 21 behind the right tip, read off the table. -/
theorem frontCert (t : ℕ) (d j : ℤ) (hd : d ≤ 21) :
    position t d j = entry (phase t) d j := by
  induction t generalizing d j with
  | zero =>
    rw [show phase 0 = 0 by decide, entryZero d j hd]
    simp [position, cell]
  | succ t ih =>
    rw [position_succ, ih (d-1) j (by omega), ih (d-2) j (by omega), ih d j hd,
      ih (d-1) (j+1) (by omega), ih (d-1) (j-1) (by omega), phase_succ]
    exact (localStep (phase t) (phase_lt t) d j hd).symm

/-- Period six near the front: depths 10 to 15 on the axis, depths 14 and 15 on rows 1 to 3. -/
lemma periodTable : ∀ q : Fin 57, ∀ d : Fin 16, ∀ y : Fin 4, 10 ≤ d.val →
    (y.val = 0 ∨ 14 ≤ d.val) → d.val ≤ q.val →
    entry (phase (q.val + 6)) ((d.val + 6 : ℕ) : ℤ) (y.val : ℤ) =
      entry q.val (d.val : ℤ) (y.val : ℤ) := by decide +kernel

theorem periodFront (t x y : ℕ) (hy : y ≤ 3) (h10 : x + 10 ≤ t) (h15 : t ≤ x + 15)
    (hc : y = 0 ∨ x + 14 ≤ t) :
    cell 137 (t+6) (x : ℤ) (y : ℤ) = cell 137 t (x : ℤ) (y : ℤ) := by
  have hdq : t - x ≤ phase t := by unfold phase; split <;> omega
  have tab := periodTable ⟨phase t, phase_lt t⟩ ⟨t - x, by omega⟩ ⟨y, by omega⟩
    (by dsimp only; omega) (by dsimp only; omega) hdq
  have h0 := frontCert t ((t - x : ℕ) : ℤ) (y : ℤ) (by omega)
  have h6 := frontCert (t+6) ((t - x + 6 : ℕ) : ℤ) (y : ℤ) (by omega)
  rw [phase_shift t 6 (by omega)] at h6
  have e0 : (t : ℤ) - ((t - x : ℕ) : ℤ) = x := by omega
  have e6 : ((t + 6 : ℕ) : ℤ) - ((t - x + 6 : ℕ) : ℤ) = x := by omega
  unfold position at h0 h6
  rw [e0] at h0
  rw [e6] at h6
  exact h6.trans (tab.trans h0.symm)

/-! ## Row 4 known up to time `T`; rows 0..3 then have period six up to time `T + 1` -/

private def Qle (T : ℕ) : Prop := ∀ t x : ℕ, x + 15 ≤ t → t + 2 ≤ T →
  cell 137 (t + 2) (x : ℤ) 4 = cell 137 t (x : ℤ) 4

theorem rowFourUpTo (T : ℕ) (hQ : Qle T) (t x : ℕ) (hx : x + 15 ≤ t) (hT : t + 6 ≤ T) :
    cell 137 (t + 6) (x : ℤ) 4 = cell 137 t (x : ℤ) 4 := by
  rw [show t + 6 = (t + 4) + 2 by omega, hQ (t+4) x (by omega) (by omega),
    show t + 4 = (t + 2) + 2 by omega, hQ (t+2) x (by omega) (by omega), hQ t x hx (by omega)]

theorem stripUpTo (T : ℕ) (hQ : Qle T) : ∀ t x y : ℕ, y ≤ 3 → x + 14 ≤ t → t + 5 ≤ T →
    cell 137 (t+6) (x : ℤ) (y : ℤ) = cell 137 t (x : ℤ) (y : ℤ) := by
  intro t
  induction t with
  | zero => intro x y _ h; omega
  | succ t ih =>
    intro x y hy hxt hT
    by_cases near : t + 1 ≤ x + 15
    · exact periodFront (t+1) x y hy (by omega) near (Or.inr hxt)
    · have hx : x + 15 ≤ t := by omega
      have self := ih x y hy (by omega) (by omega)
      have east : cell 137 (t+6) ((x : ℤ) + 1) (y : ℤ) = cell 137 t ((x : ℤ) + 1) (y : ℤ) := by
        have := ih (x+1) y hy (by omega) (by omega)
        simpa only [Nat.cast_add, Nat.cast_one] using this
      have west : cell 137 (t+6) ((x : ℤ) - 1) (y : ℤ) = cell 137 t ((x : ℤ) - 1) (y : ℤ) := by
        rcases Nat.eq_zero_or_pos x with h0 | hpos
        · subst h0
          have := ih 1 y hy (by omega) (by omega)
          rw [Nat.cast_zero, zero_sub, reflectX, reflectX]
          simpa only [Nat.cast_one] using this
        · have := ih (x-1) y hy (by omega) (by omega)
          rwa [show ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 by omega] at this
      have north : cell 137 (t+6) (x : ℤ) ((y : ℤ) + 1) = cell 137 t (x : ℤ) ((y : ℤ) + 1) := by
        by_cases h3 : y = 3
        · subst h3
          exact rowFourUpTo T hQ t x hx (by omega)
        · have := ih x (y+1) (by omega) (by omega) (by omega)
          simpa only [Nat.cast_add, Nat.cast_one] using this
      have south : cell 137 (t+6) (x : ℤ) ((y : ℤ) - 1) = cell 137 t (x : ℤ) ((y : ℤ) - 1) := by
        rcases Nat.eq_zero_or_pos y with h0 | hpos
        · subst h0
          have := ih x 1 (by omega) (by omega) (by omega)
          rw [Nat.cast_zero, zero_sub, reflectY, reflectY]
          simpa only [Nat.cast_one] using this
        · have := ih x (y-1) (by omega) (by omega) (by omega)
          rwa [show ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 by omega] at this
      have succ (u : ℕ) (i j : ℤ) : cell 137 (u + 1) i j = update (cell 137 u i j)
          (cell 137 u (i + 1) j) (cell 137 u (i - 1) j) (cell 137 u i (j + 1))
          (cell 137 u i (j - 1)) := rfl
      rw [show t + 1 + 6 = (t + 6) + 1 by omega, succ (t + 6), succ t, self, east, west, north,
        south]

/-! ## The gate whites are dark (front certificate + period six) -/

theorem gateTab0 : ∀ d : Fin 22, 1 ≤ d.val →
    entry (25 + (4 + d.val) % 32) (d.val : ℤ) ((0 : ℕ) : ℤ) = false := by decide +kernel

theorem gateTab1 : ∀ d : Fin 22,
    entry (25 + (5 + d.val) % 32) (d.val : ℤ) ((1 : ℕ) : ℤ) = false := by decide +kernel

theorem pow32 (k : ℕ) (hk : 5 ≤ k) : 2 ^ k = 32 * 2 ^ (k - 5) := by
  rw [show k = (k - 5) + 5 by omega, pow_add]
  rw [show k - 5 + 5 - 5 = k - 5 by omega]
  norm_num
  ring

/-- generic: an axis-band cell at column `x` whose front values (depth ≤ 21) are dark stays dark. -/
theorem dark_axis (T : ℕ) (hQ : Qle T) (x y d0 : ℕ) (hy : y ≤ 3) (hd0 : d0 ≤ 1)
    (hfr : ∀ u, x + d0 ≤ u → u ≤ x + 21 → C u x y = false) :
    ∀ u, x + d0 ≤ u → u ≤ T + 1 → C u x y = false := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro h1 h2
    by_cases hn : u ≤ x + 21
    · exact hfr u h1 hn
    · have hs := stripUpTo T hQ (u - 6) x y hy (by omega) (by omega)
      rw [show u - 6 + 6 = u by omega] at hs
      unfold C
      rw [hs]
      exact ih (u - 6) (by omega) (by omega) (by omega)

theorem gate0 (T k : ℕ) (hQ : Qle T) (hk : 5 ≤ k) :
    ∀ u, 2 ^ k - 2 ≤ u → u ≤ T + 1 → C u (2 ^ k - 3) 0 = false := by
  have hp := pow32 k hk
  have hpos : 1 ≤ 2 ^ (k - 5) := Nat.one_le_two_pow
  intro u h1 h2
  refine dark_axis T hQ (2 ^ k - 3) 0 1 (by omega) (by omega) ?_ u (by omega) h2
  intro v hv1 hv2
  have hf := frontCert v ((v - (2 ^ k - 3) : ℕ) : ℤ) ((0 : ℕ) : ℤ) (by omega)
  have hph : phase v = 25 + (4 + (v - (2 ^ k - 3))) % 32 := by unfold phase; split <;> omega
  rw [hph] at hf
  have tab := gateTab0 ⟨v - (2 ^ k - 3), by omega⟩ (by dsimp only; omega)
  unfold position at hf
  rw [show (v : ℤ) - ((v - (2 ^ k - 3) : ℕ) : ℤ) = ((2 ^ k - 3 : ℕ) : ℤ) by omega] at hf
  unfold C
  rw [hf]
  exact tab

theorem gate1 (T k : ℕ) (hQ : Qle T) (hk : 5 ≤ k) :
    ∀ u, 2 ^ k - 2 ≤ u → u ≤ T + 1 → C u (2 ^ k - 2) 1 = false := by
  have hp := pow32 k hk
  have hpos : 1 ≤ 2 ^ (k - 5) := Nat.one_le_two_pow
  intro u h1 h2
  refine dark_axis T hQ (2 ^ k - 2) 1 0 (by omega) (by omega) ?_ u (by omega) h2
  intro v hv1 hv2
  have hf := frontCert v ((v - (2 ^ k - 2) : ℕ) : ℤ) ((1 : ℕ) : ℤ) (by omega)
  have hph : phase v = 25 + (5 + (v - (2 ^ k - 2))) % 32 := by unfold phase; split <;> omega
  rw [hph] at hf
  have tab := gateTab1 ⟨v - (2 ^ k - 2), by omega⟩
  unfold position at hf
  rw [show (v : ℤ) - ((v - (2 ^ k - 2) : ℕ) : ℤ) = ((2 ^ k - 2 : ℕ) : ℤ) by omega] at hf
  unfold C
  rw [hf]
  exact tab

/-! ## Static diamond walls, localised in time -/

private def GateUpTo (c T : ℕ) : Prop := ∀ t, c ≤ t → t ≤ T → C t (c - 1) 0 = false ∧ C t c 1 = false

theorem gate_upto (T k : ℕ) (hQ : Qle T) (hk : 5 ≤ k) : GateUpTo (2 ^ k - 2) (T + 1) := by
  have hp := pow32 k hk
  have hpos : 1 ≤ 2 ^ (k - 5) := Nat.one_le_two_pow
  intro u h1 h2
  rw [show 2 ^ k - 2 - 1 = 2 ^ k - 3 by omega]
  exact ⟨gate0 T k hQ hk u h1 h2, gate1 T k hQ hk u h1 h2⟩

private def WallInv (c t : ℕ) : Prop :=
  (∀ x y, x + y = c → 1 ≤ x → 1 ≤ y →
      C t x y = xor (decide (y % 2 = 0)) (decide ((t - c) % 2 = 1))) ∧
  (∀ a b, a + b = c + 1 → 1 ≤ a → 1 ≤ b → C t a b = false) ∧
  (∀ a b, a + b + 1 = c → C t a b = false)

theorem wall (c T : ℕ) (hc2 : 2 ≤ c) (hce : c % 2 = 0)
    (hfront : ∀ x y, x + y = c → C c x y = decide (y % 2 = 0)) (hg : GateUpTo c T) :
    ∀ t, c ≤ t → t ≤ T → WallInv c t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro _
    refine ⟨?_, ?_, ?_⟩
    · intro x y h _ _
      rw [hfront x y h, Nat.sub_self]
      cases decide (y % 2 = 0) <;> rfl
    · intro a b h _ _
      rw [lightcone c a b (by omega)]
      exact decide_eq_false (by omega)
    · intro a b h
      have hw := whiteN (c - 1) a b (by omega)
      rw [show c - 1 + 1 = c by omega] at hw
      rw [hw, lightcone (c - 1) (a + 1) b (by omega),
        show decide ((c - 1) % 2 = 1) = true from decide_eq_true (by omega)]
      rfl
  | succ t ht ih =>
    intro hT
    obtain ⟨hW, hO, hI⟩ := ih (by omega)
    have key : decide ((t + 1 - c) % 2 = 1) = !decide ((t - c) % 2 = 1) := by
      by_cases hB : (t - c) % 2 = 1
      · rw [decide_eq_true hB, decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false hB, decide_eq_true (by omega)]; rfl
    refine ⟨?_, ?_, ?_⟩
    · intro x y h hx hy
      rw [blackStep t x y (by omega)]
      have e1 : lft x = x - 1 := by unfold lft; rw [if_neg (by omega)]
      have e2 : dnn y = y - 1 := by unfold dnn; rw [if_neg (by omega)]
      rw [e1, e2, hO (x + 1) y (by omega) (by omega) hy, hI (x - 1) y (by omega),
        hO x (y + 1) (by omega) hx (by omega), hI x (y - 1) (by omega), hW x y h hx hy, key]
      generalize decide (y % 2 = 0) = A
      generalize decide ((t - c) % 2 = 1) = B
      cases A <;> cases B <;> rfl
    · intro a b h ha hb
      by_cases ha1 : a = 1
      · rw [ha1, show b = c by omega, C_swap]
        exact (hg (t + 1) (by omega) hT).2
      by_cases hb1 : b = 1
      · rw [hb1, show a = c by omega]
        exact (hg (t + 1) (by omega) hT).2
      rw [whiteN t a b (by omega)]
      have e1 : lft a = a - 1 := by unfold lft; rw [if_neg (by omega)]
      have e2 : dnn b = b - 1 := by unfold dnn; rw [if_neg (by omega)]
      rw [e1, e2, hW (a - 1) b (by omega) (by omega) (by omega),
        hW a (b - 1) (by omega) (by omega) (by omega)]
      have hAA : decide ((b - 1) % 2 = 0) = !decide (b % 2 = 0) := by
        by_cases hb2 : b % 2 = 0
        · rw [decide_eq_true hb2, decide_eq_false (by omega)]; rfl
        · rw [decide_eq_false hb2, decide_eq_true (by omega)]; rfl
      rw [hAA]
      generalize C t (a + 1) b = u
      generalize C t a (b + 1) = v
      generalize decide (b % 2 = 0) = A
      generalize decide ((t - c) % 2 = 1) = B
      cases u <;> cases v <;> cases A <;> cases B <;> rfl
    · intro a b h
      by_cases hb0 : b = 0
      · rw [hb0, show a = c - 1 by omega]
        exact (hg (t + 1) (by omega) hT).1
      by_cases ha0 : a = 0
      · rw [ha0, show b = c - 1 by omega, C_swap]
        exact (hg (t + 1) (by omega) hT).1
      rw [whiteN t a b (by omega), hW (a + 1) b (by omega) (by omega) (by omega),
        hW a (b + 1) (by omega) (by omega) (by omega)]
      have hAA : decide ((b + 1) % 2 = 0) = !decide (b % 2 = 0) := by
        by_cases hb2 : b % 2 = 0
        · rw [decide_eq_true hb2, decide_eq_false (by omega)]; rfl
        · rw [decide_eq_false hb2, decide_eq_true (by omega)]; rfl
      rw [hAA]
      generalize C t (lft a) b = u
      generalize C t a (dnn b) = v
      generalize decide (b % 2 = 0) = A
      generalize decide ((t - c) % 2 = 1) = B
      cases u <;> cases v <;> cases A <;> cases B <;> rfl

theorem assemble (a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : Bool) (h1 : a1 = b1) (h2 : a2 = b2)
    (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5) :
    update a1 a2 a3 a4 a5 = update b1 b2 b3 b4 b5 := by
  rw [h1, h2, h3, h4, h5]

theorem copy (c P T : ℕ) (hc2 : 2 ≤ c) (hce : c % 2 = 0) (hPe : P % 2 = 0)
    (hf1 : ∀ x y, x + y = c → C c x y = decide (y % 2 = 0))
    (hf2 : ∀ x y, x + y = c + P → C (c + P) x y = decide (y % 2 = 0))
    (hg1 : GateUpTo c (T - P)) (hg2 : GateUpTo (c + P) T) :
    ∀ τ x y, (c + 1 ≤ x + y ∨ (x = c ∧ y = 0)) → y + τ + 2 ≤ x + c → c + P + τ ≤ T →
      C (c + P + τ) (x + P) y = C (c + τ) x y := by
  have W1 := wall c (T - P) hc2 hce hf1 hg1
  have W2 := wall (c + P) T (by omega) (by omega) hf2 hg2
  have wallEq : ∀ τ x y, x + y = c → 1 ≤ x → 1 ≤ y → c + P + τ ≤ T →
      C (c + P + τ) (x + P) y = C (c + τ) x y := by
    intro τ x y h hx hy hτ
    rw [(W1 (c + τ) (by omega) (by omega)).1 x y h hx hy,
      (W2 (c + P + τ) (by omega) hτ).1 (x + P) y (by omega) (by omega) hy,
      show c + P + τ - (c + P) = τ by omega, show c + τ - c = τ by omega]
  intro τ
  induction τ with
  | zero =>
    intro x y hR _ _
    rcases hR with h | ⟨hx, hy⟩
    · rw [show c + P + 0 = c + P by omega, show c + 0 = c by omega,
        lightcone (c + P) (x + P) y (by omega), lightcone c x y (by omega),
        show (c + P) % 2 = c % 2 by omega]
    · rw [hx, hy, show c + P + 0 = c + P by omega, show c + 0 = c by omega,
        hf2 (c + P) 0 (by omega), hf1 c 0 (by omega)]
  | succ τ ih =>
    intro x y hR hD hτ
    have hτ' : c + P + τ ≤ T := by omega
    rw [show c + P + (τ + 1) = (c + P + τ) + 1 by omega, show c + (τ + 1) = (c + τ) + 1 by omega,
      stepC, stepC]
    rcases hR with hR | ⟨hx, hy⟩
    · have el : lft x = x - 1 := by unfold lft; rw [if_neg (by omega)]
      have eL : lft (x + P) = x - 1 + P := by unfold lft; rw [if_neg (by omega)]; omega
      apply assemble
      · exact ih x y (Or.inl hR) (by omega) hτ'
      · rw [show x + P + 1 = x + 1 + P by omega]
        exact ih (x + 1) y (Or.inl (by omega)) (by omega) hτ'
      · rw [el, eL]
        by_cases h1 : c + 1 ≤ x - 1 + y
        · exact ih (x - 1) y (Or.inl h1) (by omega) hτ'
        · by_cases hy0 : y = 0
          · rw [hy0, show x - 1 = c by omega]
            exact ih c 0 (Or.inr ⟨rfl, rfl⟩) (by omega) hτ'
          · exact wallEq τ (x - 1) y (by omega) (by omega) (by omega) hτ'
      · exact ih x (y + 1) (Or.inl (by omega)) (by omega) hτ'
      · unfold dnn
        by_cases hy0 : y = 0
        · rw [if_pos hy0]
          exact ih x 1 (Or.inl (by omega)) (by omega) hτ'
        · rw [if_neg hy0]
          by_cases h1 : c + 1 ≤ x + (y - 1)
          · exact ih x (y - 1) (Or.inl h1) (by omega) hτ'
          · by_cases hy1 : y = 1
            · rw [hy1, show x = c by omega]
              exact ih c 0 (Or.inr ⟨rfl, rfl⟩) (by omega) hτ'
            · exact wallEq τ x (y - 1) (by omega) (by omega) (by omega) hτ'
    · rw [hx, hy]
      have el : lft c = c - 1 := by unfold lft; rw [if_neg (by omega)]
      have eL : lft (c + P) = c + P - 1 := by unfold lft; rw [if_neg (by omega)]
      apply assemble
      · exact ih c 0 (Or.inr ⟨rfl, rfl⟩) (by omega) hτ'
      · rw [show c + P + 1 = c + 1 + P by omega]
        exact ih (c + 1) 0 (Or.inl (by omega)) (by omega) hτ'
      · rw [el, eL, (hg1 (c + τ) (by omega) (by omega)).1, (hg2 (c + P + τ) (by omega) hτ').1]
      · exact ih c (0 + 1) (Or.inl (by omega)) (by omega) hτ'
      · unfold dnn
        rw [if_pos rfl]
        exact ih c 1 (Or.inl (by omega)) (by omega) hτ'

theorem copy_pow (m T : ℕ) (hm : 1 ≤ m) (g1 : GateUpTo (2 ^ (m + 1) - 2) (T - 2 ^ (m + 1)))
    (g2 : GateUpTo (2 ^ (m + 2) - 2) T) :
    ∀ t x y : ℕ, 2 ^ (m + 1) - 2 ≤ t → 2 ^ (m + 1) - 1 ≤ x + y → t + y + 6 ≤ x + 2 ^ (m + 2) →
      t + 2 ^ (m + 1) ≤ T → C (t + 2 ^ (m + 1)) (x + 2 ^ (m + 1)) y = C t x y := by
  intro t x y ht hxy hd hT
  have hp1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hp2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
  have hpos : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hcP : 2 ^ (m + 1) - 2 + 2 ^ (m + 1) = 2 ^ (m + 2) - 2 := by omega
  have hf2 : ∀ x y, x + y = 2 ^ (m + 1) - 2 + 2 ^ (m + 1) →
      C (2 ^ (m + 1) - 2 + 2 ^ (m + 1)) x y = decide (y % 2 = 0) := by
    intro x y h
    rw [hcP] at h ⊢
    exact front_wall (m + 1) x y h
  have g2' : GateUpTo (2 ^ (m + 1) - 2 + 2 ^ (m + 1)) T := by rw [hcP]; exact g2
  have := copy (2 ^ (m + 1) - 2) (2 ^ (m + 1)) T (by omega) (by omega) (by omega)
    (front_wall m) hf2 g1 g2' (t - (2 ^ (m + 1) - 2)) x y (Or.inl (by omega)) (by omega) (by omega)
  rw [show 2 ^ (m + 1) - 2 + 2 ^ (m + 1) + (t - (2 ^ (m + 1) - 2)) = t + 2 ^ (m + 1) by omega,
    show 2 ^ (m + 1) - 2 + (t - (2 ^ (m + 1) - 2)) = t by omega] at this
  exact this

/-! ## Main theorem -/

/-- Late cone, part a: the columns `x < 64`. -/
def H1 : Prop := ∀ t x : ℕ, x < 64 → x + 15 ≤ t →
  cell 137 (t + 2) (x : ℤ) 4 = cell 137 t (x : ℤ) 4

/-- Late cone, part b: the inner two thirds `3x ≤ 2t + 24`. -/
def H2 : Prop := ∀ t x : ℕ, 3 * x ≤ 2 * t + 24 → x + 15 ≤ t →
  cell 137 (t + 2) (x : ℤ) 4 = cell 137 t (x : ℤ) 4

theorem scale_exists : ∀ n : ℕ, 64 ≤ n → ∃ m : ℕ, 4 ≤ m ∧ 2 ^ (m + 2) ≤ n ∧ n < 2 ^ (m + 3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n < 128
    · exact ⟨4, le_refl _, by norm_num; omega, by norm_num; omega⟩
    · obtain ⟨m, hm4, hm1, hm2⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨m + 1, by omega, ?_, ?_⟩
      · have : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by ring
        omega
      · have : 2 ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) := by ring
        omega

theorem quiet (hA : H1) (hB : H2) : ∀ t x : ℕ, x + 15 ≤ t → C (t + 2) x 4 = C t x 4 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro x ht
    by_cases ha : x < 64
    · exact hA t x ha ht
    by_cases hb : 3 * x ≤ 2 * t + 24
    · exact hB t x hb ht
    have hQ : Qle (t + 1) := fun t' x' h1 h2 => ih t' (by omega) x' h1
    obtain ⟨m, hm4, hm1, hm2⟩ := scale_exists x (by omega)
    have hp2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    have hp3 : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by ring
    have G1 := gate_upto (t + 1) (m + 1) hQ (by omega)
    have g1 : GateUpTo (2 ^ (m + 1) - 2) (t + 2 - 2 ^ (m + 1)) :=
      fun u h1 h2 => G1 u h1 (by omega)
    have g2 : GateUpTo (2 ^ (m + 2) - 2) (t + 2) := gate_upto (t + 1) (m + 2) hQ (by omega)
    have c1 := copy_pow m (t + 2) (by omega) g1 g2 (t - 2 ^ (m + 1)) (x - 2 ^ (m + 1)) 4
      (by omega) (by omega) (by omega) (by omega)
    have c2 := copy_pow m (t + 2) (by omega) g1 g2 (t + 2 - 2 ^ (m + 1)) (x - 2 ^ (m + 1)) 4
      (by omega) (by omega) (by omega) (by omega)
    have i1 := ih (t - 2 ^ (m + 1)) (by omega) (x - 2 ^ (m + 1)) (by omega)
    rw [show t - 2 ^ (m + 1) + 2 ^ (m + 1) = t by omega,
      show x - 2 ^ (m + 1) + 2 ^ (m + 1) = x by omega] at c1
    rw [show t + 2 - 2 ^ (m + 1) + 2 ^ (m + 1) = t + 2 by omega,
      show x - 2 ^ (m + 1) + 2 ^ (m + 1) = x by omega] at c2
    rw [show t - 2 ^ (m + 1) + 2 = t + 2 - 2 ^ (m + 1) by omega] at i1
    rw [c1, c2, i1]

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1_H1_R1.H2 :=
  fun hA hB t x _ ht => quiet hA hB t x ht

end OMA.R_oeis_a279144_R1_H1_R1_H2_R5

