import OMAReductions.R_oeis_a370662_R1

-- Credit: @Hamster2022
/-!
The kernel checks 9 through 4104. For all larger exponents the
five low ternary digits leave 16 classes of this parity modulo 162.
The two leading digits leave intervals [3, 3.5) and [4, 4.5) after
scaling by a power of three. It suffices to find a low-digit block
of intermediate length whose value lies in its upper half.
-/
namespace OMA.R_oeis_a370662_R1_H2_R1

def H1 : Prop := ∀ r j : ℕ, 4105 ≤ r →
  r % 162 ∈ ([1,5,17,23,37,53,67,71,103,109,113,121,131,145,157,161] : List ℕ) →
  let n := 2 ^ r - 1
  3 * 3 ^ j ≤ n → 2 * n < 7 * 3 ^ j →
  ∃ q : ℕ, 6 ≤ q ∧ q ≤ j ∧ 3 ^ q ≤ 2 * (n % 3 ^ q)

def H2 : Prop := ∀ r j : ℕ, 4105 ≤ r →
  r % 162 ∈ ([1,5,17,23,37,53,67,71,103,109,113,121,131,145,157,161] : List ℕ) →
  let n := 2 ^ r - 1
  4 * 3 ^ j ≤ n → 2 * n < 9 * 3 ^ j →
  ∃ q : ℕ, 6 ≤ q ∧ q ≤ j ∧ 3 ^ q ≤ 2 * (n % 3 ^ q)

private lemma strip (n : ℕ) (hn : ∀ d ∈ Nat.digits 3 n, d < 2) :
    n % 3 < 2 ∧ ∀ d ∈ Nat.digits 3 (n / 3), d < 2 := by
  by_cases z : n = 0
  · simp [z]
  rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero z)] at hn
  exact ⟨hn _ (by simp), fun d hd => hn d (List.mem_cons_of_mem _ hd)⟩

private lemma periodic (r : ℕ) :
    (2 ^ r - 1) % 243 = (2 ^ (r % 162) - 1) % 243 := by
  have h : 2 ^ r ≡ 2 ^ (r % 162) [MOD 243] := by
    calc
      2 ^ r = 2 ^ (r % 162) * (2 ^ 162) ^ (r / 162) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 2 ^ (r % 162) * 1 ^ (r / 162) [MOD 243] :=
        Nat.ModEq.mul_left _ ((show 2 ^ 162 ≡ 1 [MOD 243] by decide).pow _)
      _ = _ := by simp
  exact h.sub (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
    (Nat.ModEq.refl 1)

set_option maxHeartbeats 1200000 in
private lemma sieve : ∀ i : Fin 162, i.val % 2 = 1 →
    let x := (2 ^ i.val - 1) % 243
    x % 3 < 2 → x / 3 % 3 < 2 → x / 9 % 3 < 2 → x / 27 % 3 < 2 →
    x / 81 % 3 < 2 →
    i.val ∈ ([1,5,17,23,37,53,67,71] : List ℕ) ∨
    i.val ∈ ([103,109,113,121,131,145,157,161] : List ℕ) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma checked :
    ∀ i j : Fin 64, ∃ k : Fin 24,
      (2 ^ (9 + i.val * 64 + j.val) - 1) / 3 ^ k.val % 3 = 2 := by
  decide +kernel

private lemma tailDigits (n : ℕ) (hn : ∀ d ∈ Nat.digits 3 n, d < 2) (k : ℕ) :
    ∀ d ∈ Nat.digits 3 (n / 3 ^ k), d < 2 := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact (strip _ ih).2

private lemma lowerHalf (k n : ℕ) (hn : ∀ d ∈ Nat.digits 3 n, d < 2) :
    2 * (n % 3 ^ k) < 3 ^ k := by
  induction k generalizing n with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    obtain ⟨head,tail⟩ := strip n hn
    have h := ih (n/3) tail
    rw [pow_succ', Nat.mod_mul]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a370662_R1.H2 := by
  intro ha hb r hr he
  obtain ⟨k, hk⟩ := he
  by_contra hx
  have hn : ∀ d ∈ Nat.digits 3 (2 ^ r - 1), d < 2 :=
    fun d hd => Nat.lt_of_not_ge (fun h => hx ⟨d, hd, h⟩)
  have large : 4105 ≤ r := by
    by_contra! h
    obtain ⟨q,hq⟩ := checked ⟨(r-9)/64, by omega⟩ ⟨(r-9)%64, by omega⟩
    dsimp only at hq
    rw [show 9+(r-9)/64*64+(r-9)%64 = r by omega] at hq
    have hh := (strip _ (tailDigits _ hn q.val)).1
    omega
  obtain ⟨a, h1⟩ := strip _ hn
  obtain ⟨b, h2⟩ := strip _ h1
  obtain ⟨c, h3⟩ := strip _ h2
  obtain ⟨d, h4⟩ := strip _ h3
  obtain ⟨e, h5⟩ := strip _ h4
  have hs := sieve ⟨r % 162, Nat.mod_lt _ (by decide)⟩ (by change r % 162 % 2 = 1; omega)
  dsimp only at hs
  rw [← periodic] at hs
  have rem := hs (by omega) (by omega) (by omega) (by omega) (by omega)
  have survive : r % 162 ∈ ([1,5,17,23,37,53,67,71,103,109,113,121,131,145,157,161] : List ℕ) := by
    rcases rem with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right [1,5,17,23,37,53,67,71] h
  let n := 2 ^ r - 1
  have hbig : 3 ≤ n := by
    have : 2 ^ 2 ≤ (2:ℕ) ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [n]
    omega
  let j := Nat.log 3 n - 1
  have hj : Nat.log 3 n = j+1 := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 3) n
    have hne : Nat.log 3 n ≠ 0 := by
      intro heq
      rw [heq] at h
      exact (by decide : 3 ^ Nat.succ 0 ≤ 3).not_gt (lt_of_le_of_lt hbig h)
    dsimp [j]
    omega
  have hl := Nat.pow_log_le_self 3 (show n ≠ 0 by omega)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 3) n
  rw [hj, pow_succ] at hl
  rw [hj, pow_succ, pow_succ] at hu
  have hbound := lowerHalf (j+2) n hn
  rw [pow_succ, pow_succ, Nat.mod_eq_of_lt hu] at hbound
  have hp : 0 < (3:ℕ)^j := Nat.pow_pos (by decide)
  have cases : 2*n < 7*3^j ∨ 4*3^j ≤ n := by
    by_cases hc : 4*3^j ≤ n
    · exact Or.inr hc
    have hfloor : n / 3^j = 3 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · simpa [Nat.mul_comm] using hc
    have hh := lowerHalf j n hn
    have hd := Nat.mod_add_div n (3^j)
    rw [hfloor] at hd
    omega
  have high : ∃ q : ℕ, 6 ≤ q ∧ q ≤ j ∧ 3 ^ q ≤ 2 * (n % 3 ^ q) := by
    rcases cases with left | right
    · exact ha r j large survive (by change 3*3^j ≤ n; omega) left
    · exact hb r j large survive right (by change 2*n < 9*3^j; omega)
  obtain ⟨q,_,_,hq⟩ := high
  exact (lowerHalf q n hn).not_ge hq

end OMA.R_oeis_a370662_R1_H2_R1
