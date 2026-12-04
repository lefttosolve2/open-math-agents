import OMAReductions.R_oeis_a113576_R2

-- Proof of oeis-a113576.R2.H1
-- Credit: @walterreade

namespace OMA.P_oeis_a113576_R2_H1

open OMA.S_oeis_a113576

private def modPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := modPow fuel a (e / 2) m
      let sq := h * h % m
      if e % 2 = 0 then sq else sq * a % m

private lemma modPow_eq (fuel a e m : ℕ) (hfuel : e < 2 ^ fuel) :
    modPow fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simpa using hfuel
    subst he; simp [modPow]
  | succ fuel ih =>
    unfold modPow
    by_cases he : e = 0
    · subst he; simp
    · rw [if_neg he]
      have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ'] at hfuel; omega
      rw [ih (e / 2) hhalf]
      have hsq : (a ^ (e / 2) % m) * (a ^ (e / 2) % m) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = 2 * (e / 2) by omega]
      dsimp only
      rw [hsq]
      by_cases hev : e % 2 = 0
      · rw [if_pos hev, show 2 * (e / 2) = e by omega]
      · rw [if_neg hev, Nat.mod_mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

private lemma prime_dvd_prod_mem {l : List ℕ} (hl : ∀ q ∈ l, q.Prime) {r : ℕ} (hr : r.Prime)
    (hd : r ∣ l.prod) : r ∈ l := by
  induction l with
  | nil => exact absurd (by simpa using hd) hr.not_dvd_one
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hr.dvd_mul.mp hd with h1 | h2
    · have hx := hl x (List.mem_cons_self)
      exact (Nat.prime_dvd_prime_iff_eq hr hx).mp h1 ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) h2)

private lemma lucas_cert (p g : ℕ) (l : List ℕ)
    (hp2 : 2 ≤ p) (hlt : p - 1 < 2 ^ 64)
    (hl : ∀ q ∈ l, q.Prime) (hprod : p - 1 = l.prod)
    (hfull : modPow 64 g (p - 1) p = 1)
    (hsub : ∀ q ∈ l, modPow 64 g ((p - 1) / q) p ≠ 1) : p.Prime := by
  refine lucas_primality p (g : ZMod p) ?_ ?_
  · have h1 := modPow_eq 64 g (p - 1) p hlt
    rw [hfull] at h1
    have h2 : ((g ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', ← h1, Nat.mod_eq_of_lt (by omega)]
    simpa using h2
  · intro q hq hdvd h1
    have hmem := prime_dvd_prod_mem hl hq (hprod ▸ hdvd)
    have hqlt : (p - 1) / q < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    have heq := modPow_eq 64 g ((p - 1) / q) p hqlt
    have hmod : g ^ ((p - 1) / q) % p = 1 := by
      have h2 : ((g ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h1
      rw [ZMod.natCast_eq_natCast_iff'] at h2
      rwa [Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
    exact hsub q hmem (heq.trans hmod)

private lemma pal_cert {n p : ℕ} (ds : List ℕ) (hp : p.Prime)
    (hne : ds ≠ []) (hlt : ∀ d ∈ ds, d < 10) (hlast : ds.getLast hne ≠ 0)
    (hof : Nat.ofDigits 10 ds = p) (hlen : ds.length = 2 * n - 1)
    (hrev : ds.reverse = ds) (hdvd : 2 * n - 1 ∣ p - 1) :
    IsOddPalindromicPrime n p := by
  have hdig : Nat.digits 10 p = ds := by
    rw [← hof]; exact Nat.digits_ofDigits 10 (by omega) ds hlt (fun _ => hlast)
  exact ⟨hp, by rw [hdig, hlen], by rw [hdig, hrev], hdvd⟩

private lemma prime_1 : Nat.Prime 3 := by
  refine lucas_cert 3 2 [2] (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel) (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl <;> norm_num

private lemma witness_1 : IsOddPalindromicPrime 1 3 :=
  pal_cert [3] prime_1 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide) (by decide) (by norm_num)

private lemma prime_2 : Nat.Prime 313 := by
  refine lucas_cert 313 10 [2, 2, 2, 3, 13] (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel) (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma witness_2 : IsOddPalindromicPrime 2 313 :=
  pal_cert [3, 1, 3] prime_2 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide) (by decide) (by norm_num)

private lemma prime_3 : Nat.Prime 10501 := by
  refine lucas_cert 10501 2 [2, 2, 3, 5, 5, 5, 7] (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel) (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma witness_3 : IsOddPalindromicPrime 3 10501 :=
  pal_cert [1, 0, 5, 0, 1] prime_3 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide) (by decide) (by norm_num)

private lemma prime_4 : Nat.Prime 3075703 := by
  refine lucas_cert 3075703 5 [2, 3, 7, 67, 1093] (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel) (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma witness_4 : IsOddPalindromicPrime 4 3075703 :=
  pal_cert [3, 0, 7, 5, 7, 0, 3] prime_4 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide) (by decide) (by norm_num)

private lemma prime_5 : Nat.Prime 300868003 := by
  refine lucas_cert 300868003 3 [2, 3, 3, 19, 139, 6329] (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel) (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma witness_5 : IsOddPalindromicPrime 5 300868003 :=
  pal_cert [3, 0, 0, 8, 6, 8, 0, 0, 3] prime_5 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide) (by decide) (by norm_num)

private lemma prime_6 : Nat.Prime 30000500003 := by
  refine lucas_cert 30000500003 2 [2, 11, 9091, 150001] (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel) (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

private lemma witness_6 : IsOddPalindromicPrime 6 30000500003 :=
  pal_cert [3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 3] prime_6 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide) (by decide) (by norm_num)

private lemma prime_7 : Nat.Prime 3001933391003 := by
  refine lucas_cert 3001933391003 2 [2, 7, 13, 29789, 553699] (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel) (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma witness_7 : IsOddPalindromicPrime 7 3001933391003 :=
  pal_cert [3, 0, 0, 1, 9, 3, 3, 3, 9, 1, 0, 0, 3] prime_7 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide) (by decide) (by norm_num)

private lemma prime_8 : Nat.Prime 100000353000001 := by
  refine lucas_cert 100000353000001 17 [2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 5, 5, 5, 41, 139, 5849] (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel) (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma witness_8 : IsOddPalindromicPrime 8 100000353000001 :=
  pal_cert [1, 0, 0, 0, 0, 0, 3, 5, 3, 0, 0, 0, 0, 0, 1] prime_8 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide) (by decide) (by norm_num)

private lemma prime_9 : Nat.Prime 30000278987200003 := by
  refine lucas_cert 30000278987200003 2 [2, 3, 13, 17, 101, 179, 337, 3713449] (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel) (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma witness_9 : IsOddPalindromicPrime 9 30000278987200003 :=
  pal_cert [3, 0, 0, 0, 0, 2, 7, 8, 9, 8, 7, 2, 0, 0, 0, 0, 3] prime_9 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide) (by decide) (by norm_num)

private lemma prime_10 : Nat.Prime 3000005527255000003 := by
  refine lucas_cert 3000005527255000003 2 [2, 3, 3, 19, 47, 197, 1319, 9679, 74209] (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel) (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma witness_10 : IsOddPalindromicPrime 10 3000005527255000003 :=
  pal_cert [3, 0, 0, 0, 0, 0, 5, 5, 2, 7, 2, 5, 5, 0, 0, 0, 0, 0, 3] prime_10 (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by decide) (by decide) (by norm_num)

end OMA.P_oeis_a113576_R2_H1

theorem OMA.solution : OMA.R_oeis_a113576_R2.H1 := by
  intro n h1 h10
  interval_cases n
  · exact ⟨3, OMA.P_oeis_a113576_R2_H1.witness_1⟩
  · exact ⟨313, OMA.P_oeis_a113576_R2_H1.witness_2⟩
  · exact ⟨10501, OMA.P_oeis_a113576_R2_H1.witness_3⟩
  · exact ⟨3075703, OMA.P_oeis_a113576_R2_H1.witness_4⟩
  · exact ⟨300868003, OMA.P_oeis_a113576_R2_H1.witness_5⟩
  · exact ⟨30000500003, OMA.P_oeis_a113576_R2_H1.witness_6⟩
  · exact ⟨3001933391003, OMA.P_oeis_a113576_R2_H1.witness_7⟩
  · exact ⟨100000353000001, OMA.P_oeis_a113576_R2_H1.witness_8⟩
  · exact ⟨30000278987200003, OMA.P_oeis_a113576_R2_H1.witness_9⟩
  · exact ⟨3000005527255000003, OMA.P_oeis_a113576_R2_H1.witness_10⟩
