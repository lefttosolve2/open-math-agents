import OMAReductions.R_oeis_a281189_R1

/-! Let `P = 1 + b^l x` and `m = P q`. From `q x = x + b^k`, `m = q + b^l (x + b^k)`.
Block lemma: if `n < b^j` then the nonzero base-`b` digits of `n + b^j m` are those of `n` plus
those of `m` (the digit list is `digits n ++ zeros ++ digits m`). With `q < b^l`, `x < b^k`, and
`1 < b^l` this gives `nz m = nz q + nz x + nz 1` and `nz P = nz 1 + nz x`. Since `P` and `q` are
prime, the prime factor list of `m` is a permutation of `[P, q]`, so the right-hand side of
`SameDigits` is `nz P + nz q`, which matches. -/

namespace OMA.Sol_oeis_a281189
open OMA.S_oeis_a281189

theorem nz_add_mul {b n m j : ℕ} (hb : 1 < b) (hn : n < b ^ j) :
    nz b (n + b ^ j * m) = nz b n + nz b m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [nz]
  · have hlen : (Nat.digits b n).length ≤ j := (Nat.digits_length_le_iff hb n).mpr hn
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hlen
    unfold nz
    rw [ht, ← Nat.digits_append_zeroes_append_digits hb hm]
    simp [List.filter_append]

end OMA.Sol_oeis_a281189

open OMA.S_oeis_a281189 OMA.Sol_oeis_a281189 in
theorem OMA.solution : OMA.R_oeis_a281189_R1.H1 := by
  unfold OMA.R_oeis_a281189_R1.H1
  intro b q x k l hb hq hP hql hxk hqx
  have h1 : 1 < b ^ l := by have := hq.two_le; omega
  have hprod : (1 + b ^ l * x) * q = q + b ^ l * (x + b ^ k * 1) := by
    have e : (1 + b ^ l * x) * q = q + b ^ l * (q * x) := by ring
    rw [e, hqx, mul_one]
  have hnzP : nz b (1 + b ^ l * x) = nz b 1 + nz b x := nz_add_mul hb h1
  have hnzX : nz b (x + b ^ k * 1) = nz b x + nz b 1 := nz_add_mul hb hxk
  have hnzM : nz b ((1 + b ^ l * x) * q) = nz b q + (nz b x + nz b 1) := by
    rw [hprod, nz_add_mul hb hql, hnzX]
  unfold SameDigits
  have hperm := Nat.perm_primeFactorsList_mul hP.ne_zero hq.ne_zero
  rw [(hperm.map (nz b)).sum_eq, List.map_append, List.sum_append,
    Nat.primeFactorsList_prime hP, Nat.primeFactorsList_prime hq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hnzM, hnzP]
  abel
