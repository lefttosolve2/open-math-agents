import OMAReductions.R_OeisA262880_conjecture_1_R2
import Mathlib

/-! Verify a finite interval for all eighteen weighted-cube pairs. -/

namespace OMA.R_OeisA262880_conjecture_1_R2_H2_R1

/-- A set bit in a clipped shifted union has a predecessor bit in one of the summands. -/
private theorem union_bit_sound (s mask n : ℕ) (f : ℕ → ℕ) (xs : List ℕ) (a : ℕ)
    (h : (xs.foldl (fun v k => v ||| ((s <<< f k) &&& mask)) a).testBit n = true) :
    a.testBit n = true ∨ ∃ k ∈ xs, ∃ m, n = f k + m ∧ s.testBit m = true := by
  induction xs generalizing a with
  | nil => exact Or.inl h
  | cons k ks ih =>
    rw [List.foldl_cons] at h
    rcases ih _ h with ha | ⟨j,hj,m,hm,hs⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at ha
      rcases ha with ha | hk
      · exact Or.inl ha
      · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true] at hk
        have hle : f k ≤ n := of_decide_eq_true hk.1.1
        exact Or.inr ⟨k, List.mem_cons_self, n-f k, by omega, hk.1.2⟩
    · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, m, hm, hs⟩

private theorem zero_union_bit_sound (s mask n : ℕ) (f : ℕ → ℕ) (xs : List ℕ)
    (h : (xs.foldl (fun v k => v ||| ((s <<< f k) &&& mask)) 0).testBit n = true) :
    ∃ k ∈ xs, ∃ m, n = f k + m ∧ s.testBit m = true := by
  rcases union_bit_sound s mask n f xs 0 h with hfalse | htrue
  · simp at hfalse
  · exact htrue

/-- A complete bit window certifies the triangular-plus-cubes representations. -/
private theorem certificate (p : ℕ × ℕ) (U W X Y Z : ℕ)
    (cover :
      let cap := 2^(U+1)-1
      let add := fun (s xs : ℕ) (f : ℕ → ℕ) => (List.range xs).foldl (fun a k => a ||| ((s <<< f k) &&& cap)) 0
      let tri := add 1 W (fun k => Nat.triangular (k+1))
      let sumX := add tri X (fun x => x^3)
      let sumY := add sumX Y (fun y => p.1*y^3)
      let sumZ := add sumY Z (fun z => p.2*z^3)
      ((sumZ >>> 1) &&& (2^U-1)) = 2^U-1) :
    ∀ n : ℕ, 0 < n → n ≤ U →
      ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w+x^3+p.1*y^3+p.2*z^3 := by
  intro n hn hU
  let cap : ℕ := 2^(U+1)-1
  let add := fun (s xs : ℕ) (f : ℕ → ℕ) => (List.range xs).foldl (fun a k => a ||| ((s <<< f k) &&& cap)) 0
  let tri := add 1 W (fun k => Nat.triangular (k+1))
  let sumX := add tri X (fun x => x^3)
  let sumY := add sumX Y (fun y => p.1*y^3)
  let sumZ := add sumY Z (fun z => p.2*z^3)
  change ((sumZ >>> 1) &&& (2^U-1)) = 2^U-1 at cover
  have hbit := congrArg (fun a : ℕ => a.testBit (n-1)) cover
  have hindex : n-1 < U := by omega
  have hindex' : 1+(n-1) = n := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    hindex, hindex', decide_true, Bool.and_true] at hbit
  obtain ⟨z,_,nz,hz,hybit⟩ :=
    zero_union_bit_sound sumY cap n (fun z => p.2*z^3) (List.range Z) hbit
  obtain ⟨y,_,ny,hy,hxbit⟩ :=
    zero_union_bit_sound sumX cap nz (fun y => p.1*y^3) (List.range Y) hybit
  obtain ⟨x,_,nx,hx,hwbit⟩ :=
    zero_union_bit_sound tri cap ny (fun x => x^3) (List.range X) hxbit
  obtain ⟨w,_,nw,hw,hunit⟩ :=
    zero_union_bit_sound 1 cap nx (fun k => Nat.triangular (k+1)) (List.range W) hwbit
  have hz0 : nw = 0 := by
    have h := Nat.testBit_two_pow (n := 0) (m := nw)
    simp only [pow_zero, hunit] at h
    exact (of_decide_eq_true h.symm).symm
  exact ⟨w+1,x,y,z,by omega,by omega⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem initial_range (p : ℕ × ℕ) (hp : p ∈ OeisA262880.pairs1)
    (n : ℕ) (hn : 0 < n) (hU : n ≤ 10000000) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x^3 + p.1*y^3 + p.2*z^3 := by
  simp [OeisA262880.pairs1] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certificate (1, 2) 10000000 4471 216 216 171 (by decide +kernel) n hn hU
  · exact certificate (1, 3) 10000000 4471 216 216 150 (by decide +kernel) n hn hU
  · exact certificate (1, 4) 10000000 4471 216 216 136 (by decide +kernel) n hn hU
  · exact certificate (1, 6) 10000000 4471 216 216 119 (by decide +kernel) n hn hU
  · exact certificate (2, 2) 10000000 4471 216 171 171 (by decide +kernel) n hn hU
  · exact certificate (2, 3) 10000000 4471 216 171 150 (by decide +kernel) n hn hU
  · exact certificate (2, 4) 10000000 4471 216 171 136 (by decide +kernel) n hn hU
  · exact certificate (2, 5) 10000000 4471 216 171 126 (by decide +kernel) n hn hU
  · exact certificate (2, 6) 10000000 4471 216 171 119 (by decide +kernel) n hn hU
  · exact certificate (2, 7) 10000000 4471 216 171 113 (by decide +kernel) n hn hU
  · exact certificate (2, 20) 10000000 4471 216 171 80 (by decide +kernel) n hn hU
  · exact certificate (2, 21) 10000000 4471 216 171 79 (by decide +kernel) n hn hU
  · exact certificate (2, 34) 10000000 4471 216 171 67 (by decide +kernel) n hn hU
  · exact certificate (3, 3) 10000000 4471 216 150 150 (by decide +kernel) n hn hU
  · exact certificate (3, 4) 10000000 4471 216 150 136 (by decide +kernel) n hn hU
  · exact certificate (3, 5) 10000000 4471 216 150 126 (by decide +kernel) n hn hU
  · exact certificate (3, 6) 10000000 4471 216 150 119 (by decide +kernel) n hn hU
  · exact certificate (4, 10) 10000000 4471 216 136 101 (by decide +kernel) n hn hU

private theorem triangular_monotone {a b : ℕ} (h : a ≤ b) :
    Nat.triangular a ≤ Nat.triangular b := by
  unfold Nat.triangular
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- Shift the triangular positions so that the bitset fits in one window. -/
private theorem window_certificate (p : ℕ × ℕ) (L U W0 W X Y Z : ℕ)
    (hW0 : 0 < W0) (hbase : Nat.triangular W0 ≤ L)
    (cover :
      let base := Nat.triangular W0
      let cap := 2^(U-base+1)-1
      let add := fun (s xs : ℕ) (f : ℕ → ℕ) =>
        (List.range xs).foldl (fun a k => a ||| ((s <<< f k) &&& cap)) 0
      let tri := add 1 W (fun k => Nat.triangular (W0+k)-base)
      let sumX := add tri X (fun x => x^3)
      let sumY := add sumX Y (fun y => p.1*y^3)
      let sumZ := add sumY Z (fun z => p.2*z^3)
      ((sumZ >>> (L-base)) &&& (2^(U-L+1)-1)) = 2^(U-L+1)-1) :
    ∀ n : ℕ, L ≤ n → n ≤ U →
      ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w+x^3+p.1*y^3+p.2*z^3 := by
  intro n hn hU
  let base := Nat.triangular W0
  let cap : ℕ := 2^(U-base+1)-1
  let add := fun (s xs : ℕ) (f : ℕ → ℕ) =>
    (List.range xs).foldl (fun a k => a ||| ((s <<< f k) &&& cap)) 0
  let tri := add 1 W (fun k => Nat.triangular (W0+k)-base)
  let sumX := add tri X (fun x => x^3)
  let sumY := add sumX Y (fun y => p.1*y^3)
  let sumZ := add sumY Z (fun z => p.2*z^3)
  change base ≤ L at hbase
  change ((sumZ >>> (L-base)) &&& (2^(U-L+1)-1)) = 2^(U-L+1)-1 at cover
  have hbit := congrArg (fun a : ℕ => a.testBit (n-L)) cover
  have hindex : n-L < U-L+1 := by omega
  have hindex' : (L-base)+(n-L) = n-base := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    hindex, hindex', decide_true, Bool.and_true] at hbit
  obtain ⟨z,_,nz,hz,hybit⟩ :=
    zero_union_bit_sound sumY cap (n-base) (fun z => p.2*z^3) (List.range Z) hbit
  obtain ⟨y,_,ny,hy,hxbit⟩ :=
    zero_union_bit_sound sumX cap nz (fun y => p.1*y^3) (List.range Y) hybit
  obtain ⟨x,_,nx,hx,hwbit⟩ :=
    zero_union_bit_sound tri cap ny (fun x => x^3) (List.range X) hxbit
  obtain ⟨w,_,nw,hw,hunit⟩ :=
    zero_union_bit_sound 1 cap nx (fun k => Nat.triangular (W0+k)-base) (List.range W) hwbit
  have hz0 : nw = 0 := by
    have h := Nat.testBit_two_pow (n := 0) (m := nw)
    simp only [pow_zero, hunit] at h
    exact (of_decide_eq_true h.symm).symm
  have hT : base ≤ Nat.triangular (W0+w) := triangular_monotone (by omega)
  exact ⟨W0+w,x,y,z,by omega,by omega⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window_0 (p : ℕ × ℕ) (hp : p ∈ OeisA262880.pairs1)
    (n : ℕ) (hn : 10000001 ≤ n) (hU : n ≤ 18000000) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x^3 + p.1*y^3 + p.2*z^3 := by
  simp [OeisA262880.pairs1] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window_certificate (1, 2) 10000001 18000000 4242 1758 209 209 166
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (1, 3) 10000001 18000000 4242 1758 209 209 145
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (1, 4) 10000001 18000000 4242 1758 209 209 132
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (1, 6) 10000001 18000000 4242 1758 209 209 115
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 2) 10000001 18000000 4242 1758 209 166 166
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 3) 10000001 18000000 4242 1758 209 166 145
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 4) 10000001 18000000 4242 1758 209 166 132
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 5) 10000001 18000000 4242 1758 209 166 122
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 6) 10000001 18000000 4242 1758 209 166 115
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 7) 10000001 18000000 4242 1758 209 166 109
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 20) 10000001 18000000 4242 1758 209 166 77
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 21) 10000001 18000000 4242 1758 209 166 76
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 34) 10000001 18000000 4242 1758 209 166 65
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 3) 10000001 18000000 4242 1758 209 145 145
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 4) 10000001 18000000 4242 1758 209 145 132
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 5) 10000001 18000000 4242 1758 209 145 122
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 6) 10000001 18000000 4242 1758 209 145 115
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (4, 10) 10000001 18000000 4242 1758 209 132 97
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window_1 (p : ℕ × ℕ) (hp : p ∈ OeisA262880.pairs1)
    (n : ℕ) (hn : 18000001 ≤ n) (hU : n ≤ 26000000) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x^3 + p.1*y^3 + p.2*z^3 := by
  simp [OeisA262880.pairs1] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window_certificate (1, 2) 18000001 26000000 5830 1381 209 209 166
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (1, 3) 18000001 26000000 5830 1381 209 209 145
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (1, 4) 18000001 26000000 5830 1381 209 209 132
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (1, 6) 18000001 26000000 5830 1381 209 209 115
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 2) 18000001 26000000 5830 1381 209 166 166
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 3) 18000001 26000000 5830 1381 209 166 145
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 4) 18000001 26000000 5830 1381 209 166 132
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 5) 18000001 26000000 5830 1381 209 166 122
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 6) 18000001 26000000 5830 1381 209 166 115
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 7) 18000001 26000000 5830 1381 209 166 109
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 20) 18000001 26000000 5830 1381 209 166 77
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 21) 18000001 26000000 5830 1381 209 166 76
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 34) 18000001 26000000 5830 1381 209 166 65
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 3) 18000001 26000000 5830 1381 209 145 145
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 4) 18000001 26000000 5830 1381 209 145 132
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 5) 18000001 26000000 5830 1381 209 145 122
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 6) 18000001 26000000 5830 1381 209 145 115
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (4, 10) 18000001 26000000 5830 1381 209 132 97
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window_2 (p : ℕ × ℕ) (hp : p ∈ OeisA262880.pairs1)
    (n : ℕ) (hn : 26000001 ≤ n) (hU : n ≤ 34000000) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x^3 + p.1*y^3 + p.2*z^3 := by
  simp [OeisA262880.pairs1] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window_certificate (1, 2) 26000001 34000000 7070 1176 209 209 166
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (1, 3) 26000001 34000000 7070 1176 209 209 145
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (1, 4) 26000001 34000000 7070 1176 209 209 132
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (1, 6) 26000001 34000000 7070 1176 209 209 115
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 2) 26000001 34000000 7070 1176 209 166 166
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 3) 26000001 34000000 7070 1176 209 166 145
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 4) 26000001 34000000 7070 1176 209 166 132
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 5) 26000001 34000000 7070 1176 209 166 122
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 6) 26000001 34000000 7070 1176 209 166 115
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 7) 26000001 34000000 7070 1176 209 166 109
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 20) 26000001 34000000 7070 1176 209 166 77
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 21) 26000001 34000000 7070 1176 209 166 76
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 34) 26000001 34000000 7070 1176 209 166 65
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 3) 26000001 34000000 7070 1176 209 145 145
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 4) 26000001 34000000 7070 1176 209 145 132
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 5) 26000001 34000000 7070 1176 209 145 122
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 6) 26000001 34000000 7070 1176 209 145 115
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (4, 10) 26000001 34000000 7070 1176 209 132 97
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window_3 (p : ℕ × ℕ) (hp : p ∈ OeisA262880.pairs1)
    (n : ℕ) (hn : 34000001 ≤ n) (hU : n ≤ 42000000) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x^3 + p.1*y^3 + p.2*z^3 := by
  simp [OeisA262880.pairs1] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window_certificate (1, 2) 34000001 42000000 8123 1042 209 209 166
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (1, 3) 34000001 42000000 8123 1042 209 209 145
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (1, 4) 34000001 42000000 8123 1042 209 209 132
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (1, 6) 34000001 42000000 8123 1042 209 209 115
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 2) 34000001 42000000 8123 1042 209 166 166
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 3) 34000001 42000000 8123 1042 209 166 145
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 4) 34000001 42000000 8123 1042 209 166 132
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 5) 34000001 42000000 8123 1042 209 166 122
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 6) 34000001 42000000 8123 1042 209 166 115
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 7) 34000001 42000000 8123 1042 209 166 109
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 20) 34000001 42000000 8123 1042 209 166 77
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 21) 34000001 42000000 8123 1042 209 166 76
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 34) 34000001 42000000 8123 1042 209 166 65
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 3) 34000001 42000000 8123 1042 209 145 145
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 4) 34000001 42000000 8123 1042 209 145 132
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 5) 34000001 42000000 8123 1042 209 145 122
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 6) 34000001 42000000 8123 1042 209 145 115
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (4, 10) 34000001 42000000 8123 1042 209 132 97
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem window_4 (p : ℕ × ℕ) (hp : p ∈ OeisA262880.pairs1)
    (n : ℕ) (hn : 42000001 ≤ n) (hU : n ≤ 50000000) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x^3 + p.1*y^3 + p.2*z^3 := by
  simp [OeisA262880.pairs1] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window_certificate (1, 2) 42000001 50000000 9054 946 209 209 166
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (1, 3) 42000001 50000000 9054 946 209 209 145
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (1, 4) 42000001 50000000 9054 946 209 209 132
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (1, 6) 42000001 50000000 9054 946 209 209 115
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 2) 42000001 50000000 9054 946 209 166 166
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 3) 42000001 50000000 9054 946 209 166 145
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 4) 42000001 50000000 9054 946 209 166 132
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 5) 42000001 50000000 9054 946 209 166 122
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 6) 42000001 50000000 9054 946 209 166 115
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 7) 42000001 50000000 9054 946 209 166 109
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 20) 42000001 50000000 9054 946 209 166 77
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 21) 42000001 50000000 9054 946 209 166 76
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (2, 34) 42000001 50000000 9054 946 209 166 65
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 3) 42000001 50000000 9054 946 209 145 145
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 4) 42000001 50000000 9054 946 209 145 132
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 5) 42000001 50000000 9054 946 209 145 122
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (3, 6) 42000001 50000000 9054 946 209 145 115
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU
  · exact window_certificate (4, 10) 42000001 50000000 9054 946 209 132 97
      (by decide) (by decide +kernel) (by decide +kernel) n hn hU

theorem finite_range (p : ℕ × ℕ) (hp : p ∈ OeisA262880.pairs1)
    (n : ℕ) (hn : 0 < n) (hU : n ≤ 50000000) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x^3 + p.1*y^3 + p.2*z^3 := by
  by_cases h0 : n ≤ 10000000
  · exact initial_range p hp n hn h0
  by_cases h1 : n ≤ 18000000
  · exact window_0 p hp n (by omega) h1
  by_cases h2 : n ≤ 26000000
  · exact window_1 p hp n (by omega) h2
  by_cases h3 : n ≤ 34000000
  · exact window_2 p hp n (by omega) h3
  by_cases h4 : n ≤ 42000000
  · exact window_3 p hp n (by omega) h4
  exact window_4 p hp n (by omega) hU

/-- Completing the square converts a triangular term into an odd square. -/
theorem triangular_odd_square (w : ℕ) :
    8 * Nat.triangular w+1 = (2*w+1)^2 := by
  have hdiv : 2 ∣ w*(w+1) := by
    rcases Nat.even_or_odd w with he | ho
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
    · obtain ⟨t,ht⟩ := ho
      exact dvd_mul_of_dvd_right (by omega : 2 ∣ w+1) _
  have hmul := Nat.div_mul_cancel hdiv
  unfold Nat.triangular
  nlinarith only [hmul]

private theorem odd_of_dvd_eight_add_one {d n : ℕ} (h : d ∣ 8*n+1) : Odd d := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have hd := (even_iff_two_dvd.mp he).trans h
  omega

/-- A positive square value of 8n+1 gives a positive triangular representation. -/
theorem represented_of_square {n : ℕ} (hn : 0 < n) (h : IsSquare (8*n+1)) :
    ∃ w : ℕ, 0 < w ∧ n = Nat.triangular w := by
  obtain ⟨a,ha⟩ := h
  have haOdd : Odd a := odd_of_dvd_eight_add_one ⟨a,ha⟩
  obtain ⟨w,hw⟩ := haOdd
  have htri := triangular_odd_square w
  rw [hw, ← pow_two] at ha
  have hEq : n = Nat.triangular w := by omega
  have hwpos : 0 < w := by
    by_contra! hzero
    have : w = 0 := by omega
    simp [this] at hEq
    omega
  exact ⟨w,hwpos,hEq⟩

/-- The odd-square and cube variables scale compatibly under an odd sixth power. -/
theorem scale_representation {p : ℕ × ℕ} {m t n w x y z : ℕ}
    (hm : 1 < m) (ho : Odd m) (hscale : 8*n+1 = m^6*(8*t+1))
    (hrep : t = Nat.triangular w+x^3+p.1*y^3+p.2*z^3) :
    ∃ W X Y Z : ℕ, 0 < W ∧ n = Nat.triangular W+X^3+p.1*Y^3+p.2*Z^3 := by
  have ho' : Odd (m^3*(2*w+1)) := ho.pow.mul ⟨w,rfl⟩
  obtain ⟨W,hW⟩ := ho'
  have hm3 : m ≤ m^3 := Nat.le_self_pow (by decide) _
  have hprod : m^3 ≤ m^3*(2*w+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hWpos : 0 < W := by omega
  have hbase : 8*t+1 = (2*w+1)^2 + 8*(x^3+p.1*y^3+p.2*z^3) := by
    rw [hrep]
    nlinarith only [triangular_odd_square w]
  have hfinal : 8*n+1 =
      8*(Nat.triangular W+(m^2*x)^3+p.1*(m^2*y)^3+p.2*(m^2*z)^3)+1 := by
    calc
      8*n+1 = m^6*(8*t+1) := hscale
      _ = m^6*((2*w+1)^2 + 8*(x^3+p.1*y^3+p.2*z^3)) := by rw [hbase]
      _ = (m^3*(2*w+1))^2 + 8*((m^2*x)^3+p.1*(m^2*y)^3+p.2*(m^2*z)^3) := by ring
      _ = _ := by rw [hW]; nlinarith only [triangular_odd_square W]
  exact ⟨W,m^2*x,m^2*y,m^2*z,hWpos,by omega⟩

/-- An odd sixth-power divisor gives a smaller parameter of the same form 8t+1. -/
theorem sixth_power_descent {m n : ℕ} (hm : 1 < m) (hd : m^6 ∣ 8*n+1) :
    Odd m ∧ ∃ t : ℕ, t < n ∧ 8*n+1 = m^6*(8*t+1) := by
  have hmdiv : m ∣ 8*n+1 := (dvd_pow_self m (by decide : (6 : ℕ) ≠ 0)).trans hd
  have hmo := odd_of_dvd_eight_add_one hmdiv
  obtain ⟨r,hr⟩ := hd
  have hz : (m : ZMod 8)^6 = 1 := by
    have hv : (m : ZMod 8).val % 2 = 1 := by
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd m (by decide : 2 ∣ 8)]
      exact Nat.odd_iff.mp hmo
    exact (by decide : ∀ a : ZMod 8, a.val%2=1 → a^6=1) _ hv
  have hr8 : (r : ZMod 8) = 1 := by
    have hc := congrArg (fun k : ℕ => (k : ZMod 8)) hr
    push_cast at hc
    rw [show (8 : ZMod 8) = 0 by decide, zero_mul, zero_add, hz, one_mul] at hc
    exact hc.symm
  have hrmod : r%8 = 1 := (ZMod.natCast_eq_natCast_iff' r 1 8).mp hr8
  let t := r/8
  have hrt : r = 8*t+1 := by
    have h := Nat.mod_add_div r 8
    change r%8 + 8*t = r at h
    omega
  have hr' : 8*n+1 = m^6*(8*t+1) := hr.trans (congrArg (m^6*·) hrt)
  have hm6 : 2 ≤ m^6 := (by omega : 2 ≤ m).trans (Nat.le_self_pow (by decide) _)
  have hh := Nat.mul_le_mul_right (8*t+1) hm6
  rw [← hr'] at hh
  exact ⟨hmo,t,by omega,hr'⟩

/-- The residual cases with second coefficient at most seven. -/
def H1 : Prop := ∀ p : ℕ × ℕ, p ∈ OeisA262880.pairs1 → p.2 ≤ 7 → ∀ n : ℕ,
    50000000 < n → ¬ IsSquare (8*n+1) → (∀ m : ℕ, 1 < m → ¬ m^6 ∣ 8*n+1) →
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w+x^3+p.1*y^3+p.2*z^3

/-- The residual cases with larger second coefficient. -/
def H2 : Prop := ∀ p : ℕ × ℕ, p ∈ OeisA262880.pairs1 → 7 < p.2 → ∀ n : ℕ,
    50000000 < n → ¬ IsSquare (8*n+1) → (∀ m : ℕ, 1 < m → ¬ m^6 ∣ 8*n+1) →
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w+x^3+p.1*y^3+p.2*z^3

theorem main : H1 → H2 → OMA.R_OeisA262880_conjecture_1_R2.H2 := by
  intro hsmall hlarge p hp n hn
  have hAll : ∀ n : ℕ, 0 < n →
      ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w+x^3+p.1*y^3+p.2*z^3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hfinite : n ≤ 50000000
      · exact finite_range p hp n hn hfinite
      by_cases hs : IsSquare (8*n+1)
      · obtain ⟨w,hw,heq⟩ := represented_of_square hn hs
        exact ⟨w,0,0,0,hw,by simpa using heq⟩
      by_cases hdiv : ∃ m : ℕ, 1 < m ∧ m^6 ∣ 8*n+1
      · obtain ⟨m,hm,hd⟩ := hdiv
        obtain ⟨ho,t,ht,hscale⟩ := sixth_power_descent hm hd
        by_cases ht0 : t = 0
        · subst t
          exact scale_representation (p := p) (w := 0) (x := 0) (y := 0) (z := 0)
            hm ho hscale (by simp)
        · obtain ⟨w,x,y,z,_,hrep⟩ := ih t ht (by omega)
          exact scale_representation hm ho hscale hrep
      · have hfree : ∀ m : ℕ, 1 < m → ¬ m^6 ∣ 8*n+1 :=
          fun m hm hd => hdiv ⟨m,hm,hd⟩
        by_cases hc : p.2 ≤ 7
        · exact hsmall p hp hc n (by omega) hs hfree
        · exact hlarge p hp (by omega) n (by omega) hs hfree
  exact hAll n (by omega)

end OMA.R_OeisA262880_conjecture_1_R2_H2_R1
