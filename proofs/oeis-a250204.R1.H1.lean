import OMAReductions.R_oeis_a250204_R1

-- Step oeis-a250204.R1.H1: hypothesis H1 of reduction oeis-a250204.R1
-- Credit: @58trgrgy2s-oss
-- For each n <= 116 with n % 5 != 4, an explicit k with n*6^k+1 prime, certified by Lucas (Pratt) certificates.


namespace OMA.P_oeis_a250204_R1_H1

/-- `powMod v f b e = b ^ e % v` when `e < 256 ^ f`. -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem zpow_one_iff (p a e : ℕ) (hp : 1 < p) :
    ((a : ZMod p) ^ e = 1) ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

/-- trial division for `q < 1024`. -/
def smallP (q : ℕ) : Bool :=
  decide (2 ≤ q) && decide (q < 1024) && (List.range 32).all (fun d => decide (d < 2) || d == q || q % d != 0)

theorem smallP_sound (q : ℕ) (h : smallP q = true) : q.Prime := by
  simp only [smallP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, h1024⟩, hall⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hmp : (Nat.minFac q).Prime := Nat.minFac_prime (by omega)
  have hm2 := hmp.two_le
  have hlt : Nat.minFac q < 32 := by
    by_contra hc
    push Not at hc
    have : 32 * 32 ≤ Nat.minFac q ^ 2 := by rw [sq]; exact Nat.mul_le_mul hc hc
    omega
  have hne : Nat.minFac q ≠ q := by
    intro he
    rw [he] at hsq
    nlinarith
  rcases hall _ hlt with (h | h) | h
  · omega
  · exact hne h
  · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q))

/-- Lucas certificate check with all prime factors of `p - 1` below `1024`. -/
def chk (p a : ℕ) (L : List ℕ) : Bool :=
  decide (1 < p) && decide (p - 1 < 256 ^ 4) && L.all smallP && L.prod == p - 1 &&
    powMod p 4 a (p - 1) == 1 && L.all (fun q => powMod p 4 a ((p - 1) / q) != 1)

theorem chk_sound (p a : ℕ) (L : List ℕ) (h : chk p a L = true) : p.Prime := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hf⟩, hL⟩, hfac⟩, ha⟩, hd⟩ := h
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [zpow_one_iff p a _ hp, ← powMod_eq p 4 a _ hf, ha]
  · intro q hq hdvd
    rw [← hfac] at hdvd
    obtain ⟨b, hb, hqb⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    have hqb' : q = b := (Nat.prime_dvd_prime_iff_eq hq (smallP_sound b (hL b hb))).mp hqb
    subst hqb'
    rw [ne_eq, zpow_one_iff p a _ hp, ← powMod_eq p 4 a _
      (lt_of_le_of_lt (Nat.div_le_self _ _) hf)]
    exact hd q hb

def d0 : ℕ × ℕ × List ℕ := (0, 0, [])

def R : List (ℕ × ℕ × List ℕ) := [(0, 0, []), (1, 3, [2, 3]), (1, 2, [2, 2, 3]), (1, 2, [2, 3, 3]), (0, 0, []), (1, 3, [2, 3, 5]), (1, 2, [2, 2, 3, 3]), (1, 3, [2, 3, 7]), (4, 13, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]), (0, 0, []), (1, 2, [2, 2, 3, 5]), (1, 2, [2, 3, 11]), (1, 5, [2, 2, 2, 3, 3]), (1, 3, [2, 3, 13]), (0, 0, []), (2, 2, [2, 2, 3, 3, 3, 5]), (1, 5, [2, 2, 2, 2, 2, 3]), (1, 5, [2, 3, 17]), (1, 6, [2, 2, 3, 3, 3]), (0, 0, []), (5, 34, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5]), (1, 3, [2, 3, 3, 7]), (4, 5, [2, 2, 2, 2, 2, 3, 3, 3, 3, 11]), (1, 2, [2, 3, 23]), (0, 0, []), (1, 6, [2, 3, 5, 5]), (1, 5, [2, 2, 3, 13]), (1, 2, [2, 3, 3, 3, 3]), (2, 11, [2, 2, 2, 2, 3, 3, 7]), (0, 0, []), (1, 2, [2, 2, 3, 3, 5]), (2, 2, [2, 2, 3, 3, 31]), (1, 5, [2, 2, 2, 2, 2, 2, 3]), (1, 3, [2, 3, 3, 11]), (0, 0, []), (1, 2, [2, 3, 5, 7]), (2, 10, [2, 2, 2, 2, 3, 3, 3, 3]), (1, 3, [2, 3, 37]), (1, 6, [2, 2, 3, 19]), (0, 0, []), (1, 7, [2, 2, 2, 2, 3, 5]), (5, 5, [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 41]), (5, 5, [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 7]), (2, 2, [2, 2, 3, 3, 43]), (0, 0, []), (1, 6, [2, 3, 3, 3, 5]), (1, 5, [2, 2, 3, 23]), (1, 3, [2, 3, 47]), (3, 13, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]), (0, 0, []), (2, 11, [2, 2, 2, 3, 3, 5, 5]), (1, 5, [2, 3, 3, 17]), (1, 10, [2, 2, 2, 3, 13]), (7, 11, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 53]), (0, 0, []), (1, 3, [2, 3, 5, 11]), (1, 10, [2, 2, 2, 2, 3, 7]), (2, 2, [2, 2, 3, 3, 3, 19]), (1, 2, [2, 2, 3, 29]), (0, 0, []), (2, 23, [2, 2, 2, 2, 3, 3, 3, 5]), (1, 6, [2, 3, 61]), (1, 2, [2, 2, 3, 31]), (1, 2, [2, 3, 3, 3, 7]), (0, 0, []), (2, 7, [2, 2, 3, 3, 5, 13]), (1, 5, [2, 2, 3, 3, 11]), (8, 13, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 67]), (1, 21, [2, 2, 2, 3, 17]), (0, 0, []), (1, 2, [2, 2, 3, 5, 7]), (2, 2, [2, 2, 3, 3, 71]), (1, 5, [2, 2, 2, 2, 3, 3, 3]), (1, 15, [2, 3, 73]), (0, 0, []), (7, 13, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5]), (1, 13, [2, 2, 2, 3, 19]), (1, 3, [2, 3, 7, 11]), (4, 31, [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 13]), (0, 0, []), (4, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5]), (1, 3, [2, 3, 3, 3, 3, 3]), (2, 13, [2, 2, 2, 3, 3, 41]), (1, 7, [2, 3, 83]), (0, 0, []), (2, 6, [2, 2, 3, 3, 5, 17]), (5, 5, [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 43]), (1, 2, [2, 3, 3, 29]), (2, 7, [2, 2, 2, 2, 2, 3, 3, 11]), (0, 0, []), (1, 2, [2, 2, 3, 3, 3, 5]), (1, 2, [2, 3, 7, 13]), (2, 10, [2, 2, 2, 2, 3, 3, 23]), (3, 7, [2, 2, 2, 3, 3, 3, 3, 31]), (0, 0, []), (1, 3, [2, 3, 5, 19]), (1, 5, [2, 2, 2, 2, 2, 2, 3, 3]), (9, 5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 97]), (2, 17, [2, 2, 2, 3, 3, 7, 7]), (0, 0, []), (1, 7, [2, 2, 2, 3, 5, 5]), (1, 3, [2, 3, 101]), (1, 2, [2, 2, 3, 3, 17]), (1, 2, [2, 3, 103]), (0, 0, []), (1, 3, [2, 3, 3, 5, 7]), (6, 10, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 53]), (1, 11, [2, 3, 107]), (2, 11, [2, 2, 2, 2, 3, 3, 3, 3, 3]), (0, 0, []), (1, 2, [2, 2, 3, 5, 11]), (3, 5, [2, 2, 2, 3, 3, 3, 3, 37]), (1, 5, [2, 2, 2, 2, 2, 3, 7]), (4, 11, [2, 2, 2, 2, 3, 3, 3, 3, 113]), (0, 0, []), (1, 3, [2, 3, 5, 23]), (2, 5, [2, 2, 2, 2, 3, 3, 29])]

theorem R_ok : ∀ n < 117, 1 ≤ n → n % 5 ≠ 4 → 0 < (R.getD n d0).1 ∧
    chk (n * 6 ^ (R.getD n d0).1 + 1) (R.getD n d0).2.1 (R.getD n d0).2.2 = true := by
  decide +kernel

end OMA.P_oeis_a250204_R1_H1

open OMA.P_oeis_a250204_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a250204_R1.H1 := by
  intro n h1 _ h5 h116
  obtain ⟨hk, hc⟩ := R_ok n (by omega) h1 h5
  exact ⟨_, hk, chk_sound _ _ _ hc⟩

