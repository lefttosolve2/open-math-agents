import OMAReductions.R_oeis_a122707_R1

open OMA.S_oeis_a122707

/-- A local certificate for consecutive primes, checking only the intervening integers. -/
private def Adjacent (a b : ℕ) : Prop :=
  a < b ∧ b.Prime ∧ ∀ t : Fin (b - a - 1), ¬ (a + 1 + t.val).Prime

private theorem nextEntry {k a b : ℕ} (ha : Nat.nth Nat.Prime k = a)
    (hab : Adjacent a b) : Nat.nth Nat.Prime (k + 1) = b := by
  obtain ⟨hlt, hb, hgap⟩ := hab
  have hlow : a < Nat.nth Nat.Prime (k + 1) := by
    rw [← ha]
    exact Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self k)
  have high : Nat.nth Nat.Prime (k + 1) ≤ b := by
    by_contra! h
    have he := Nat.le_nth_of_lt_nth_succ h hb
    omega
  by_contra h
  let t : Fin (b - a - 1) := ⟨Nat.nth Nat.Prime (k + 1) - a - 1, by omega⟩
  apply hgap t
  have ht : a + 1 + t.val = Nat.nth Nat.Prime (k + 1) := by dsimp [t]; omega
  rw [ht]
  exact Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _

private theorem fromBlock (n a b c d e f g h p : ℕ) (ha : a.Prime)
    (hab : Adjacent a b) (hbc : Adjacent b c) (hcd : Adjacent c d)
    (hde : Adjacent d e) (hef : Adjacent e f) (hfg : Adjacent f g) (hgh : Adjacent g h)
    (hp : p.Prime) (hs : a^2 + b^2 + c^2 + d^2 + e^2 + f^2 + g^2 + h^2 = 2^n * p) :
    ∃ k q : ℕ, q.Prime ∧ blockSum k = 2^n * q := by
  let k := Nat.count Nat.Prime a
  have h0 : Nat.nth Nat.Prime k = a := Nat.nth_count ha
  have h1 : Nat.nth Nat.Prime (k+1) = b := nextEntry h0 hab
  have h2 : Nat.nth Nat.Prime (k+2) = c := nextEntry h1 hbc
  have h3 : Nat.nth Nat.Prime (k+3) = d := nextEntry h2 hcd
  have h4 : Nat.nth Nat.Prime (k+4) = e := nextEntry h3 hde
  have h5 : Nat.nth Nat.Prime (k+5) = f := nextEntry h4 hef
  have h6 : Nat.nth Nat.Prime (k+6) = g := nextEntry h5 hfg
  have h7 : Nat.nth Nat.Prime (k+7) = h := nextEntry h6 hgh
  refine ⟨k, p, hp, ?_⟩
  simpa only [blockSum, Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero,
    Nat.zero_add, h0, h1, h2, h3, h4, h5, h6, h7] using hs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a122707_R1.H1 := by
  intro n hn hmax
  interval_cases n
  all_goals first
    | apply fromBlock 3 23 29 31 37 41 43 47 53 1531
    | apply fromBlock 4 3 5 7 11 13 17 19 23 97
    | apply fromBlock 5 163 167 173 179 181 191 193 197 8179
    | apply fromBlock 6 263 269 271 277 281 283 293 307 9857
    | apply fromBlock 7 293 307 311 313 317 331 337 347 6397
    | apply fromBlock 8 43 47 53 59 61 67 71 73 113
    | apply fromBlock 9 3079 3083 3089 3109 3119 3121 3137 3163 151381
    | apply fromBlock 10 31751 31769 31771 31793 31799 31817 31847 31849 7900073
    | apply fromBlock 11 9029 9041 9043 9049 9059 9067 9091 9103 320659
    | apply fromBlock 12 114649 114659 114661 114671 114679 114689 114691 114713 25684961
    | apply fromBlock 13 78101 78121 78137 78139 78157 78163 78167 78173 5963479
    | apply fromBlock 14 83591 83597 83609 83617 83621 83639 83641 83653 3414293
    | apply fromBlock 15 720257 720281 720283 720289 720299 720301 720311 720319 126665353
    | apply fromBlock 16 273551 273569 273601 273613 273617 273629 273641 273643 9138347
  all_goals first
    | (unfold Adjacent; refine ⟨by decide, by norm_num, ?_⟩
       intro t; fin_cases t <;> norm_num)
    | norm_num
