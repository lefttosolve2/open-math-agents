import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1

/-!
At exponent 16 modulo 32 all five odd factors of 65537^16+1 must be
repeated. Four of these primes expose a forbidden or already spent prime
directly. If the fifth is simple it introduces 4339. The kernel budget
excludes 4339 when repeated, and its successor would supply 5 a second
time when simple. Together with 65537 the six large primes fall short
of the strict product threshold. A seventh prime is necessary.

With three repeated primes only the exponent classes 128 modulo 256 and
512 modulo 1024 survive. Each has an explicit bound for the last prime.
The initial unitary-product transfer and valuation cases use the ancestor
reduction by Pixelstorm44. FactorDB supplied candidate factors at levels
4 and 8. The proof includes Lucas and exact divisibility certificates.
-/

namespace OMA.FermatFourComponentSupport

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 16 ^ f → (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * b ^ (e₂ % 16) % v) f e) = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 16 < 16 ^ f := by
      rw [pow_succ] at h
      omega
    show (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * b ^ (e₂ % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v f b (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private lemma prime_divisor_in_list {p : ℕ} (hp : p.Prime) (fs : List (ℕ × ℕ))
    (hd : p ∣ (fs.map fun f => f.1 ^ f.2).prod) : ∃ f ∈ fs, p ∣ f.1 := by
  induction fs with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ⟨f, List.mem_cons_self, hp.dvd_of_dvd_pow h⟩
    · obtain ⟨g, hg, hpg⟩ := ih h
      exact ⟨g, List.mem_cons_of_mem _ hg, hpg⟩

private lemma certify_prime (p : ℕ) (a : ZMod p) (fs : List (ℕ × ℕ))
    (product : (fs.map fun f => f.1 ^ f.2).prod = p - 1)
    (verify : ∀ f ∈ fs, f.1.Prime ∧ a ^ ((p - 1) / f.1) ≠ 1)
    (full_power : a ^ (p - 1) = 1) : p.Prime := by
  refine lucas_primality p a full_power ?_
  intro q hq hdiv
  rw [← product] at hdiv
  obtain ⟨f, hfs, hqf⟩ := prime_divisor_in_list hq fs hdiv
  obtain ⟨hf, hpower⟩ := verify f hfs
  rw [(Nat.prime_dvd_prime_iff_eq hq hf).mp hqf]
  exact hpower

private theorem lucas_checked (p g f : ℕ) (fs : List (ℕ × ℕ))
    (hp : 1 < p) (lt : p < 16^f) (fac : (fs.map fun x => x.1 ^ x.2).prod = p-1)
    (pp : ∀ w ∈ fs, w.1.Prime)
    (checked : let value := fun e : ℕ => (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * g ^ (e₂ % 16) % p) f e)
               value (p-1) = 1 ∧ ∀ w ∈ fs, value ((p-1)/w.1) ≠ 1) : p.Prime := by
  let value := fun e : ℕ => (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * g ^ (e₂ % 16) % p) f e)
  change value (p-1) = 1 ∧ ∀ w ∈ fs, value ((p-1)/w.1) ≠ 1 at checked
  have power (e : ℕ) (he : e < 16^f) : ((g : ZMod p)^e = 1) ↔ value e = 1 := by
    rw [show value e = g ^ e % p from powMod_eq p f g e he]
    simpa only [Nat.cast_pow,Nat.cast_one,Nat.mod_eq_of_lt hp] using
      ZMod.natCast_eq_natCast_iff' (g^e) 1 p
  apply certify_prime p (g : ZMod p) fs fac
  · intro w hw
    exact ⟨pp w hw,fun bad => checked.2 w hw ((power _
      ((Nat.div_le_self _ _).trans_lt ((Nat.sub_le p 1).trans_lt lt))).mp bad)⟩
  · exact (power _ ((Nat.sub_le p 1).trans_lt lt)).mpr checked.1


set_option maxRecDepth 8192 in
private theorem prime_65537 : Nat.Prime 65537 := by
  refine lucas_checked 65537 3 5 [(2,16)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl
  · exact (by norm_num : Nat.Prime 2)

set_option maxRecDepth 8192 in
private theorem prime_1499 : Nat.Prime 1499 := by
  refine lucas_checked 1499 2 3 [(2,1),(7,1),(107,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 107)

set_option maxRecDepth 8192 in
private theorem prime_4365089 : Nat.Prime 4365089 := by
  refine lucas_checked 4365089 12 6 [(2,5),(7,1),(13,1),(1499,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 13)
  · exact prime_1499

set_option maxRecDepth 8192 in
private theorem prime_58689313 : Nat.Prime 58689313 := by
  refine lucas_checked 58689313 5 7 [(2,5),(3,1),(11,1),(149,1),(373,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 149)
  · exact (by norm_num : Nat.Prime 373)

set_option maxRecDepth 8192 in
private theorem prime_41609 : Nat.Prime 41609 := by
  refine lucas_checked 41609 3 4 [(2,3),(7,1),(743,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 743)

set_option maxRecDepth 8192 in
private theorem prime_332873 : Nat.Prime 332873 := by
  refine lucas_checked 332873 3 5 [(2,3),(41609,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact prime_41609

set_option maxRecDepth 8192 in
private theorem prime_6657461 : Nat.Prime 6657461 := by
  refine lucas_checked 6657461 2 6 [(2,2),(5,1),(332873,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact prime_332873

set_option maxRecDepth 8192 in
private theorem prime_33766642193 : Nat.Prime 33766642193 := by
  refine lucas_checked 33766642193 3 9 [(2,4),(317,1),(6657461,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 317)
  · exact prime_6657461

set_option maxRecDepth 8192 in
private theorem prime_38899171806337 : Nat.Prime 38899171806337 := by
  refine lucas_checked 38899171806337 5 12 [(2,7),(3,2),(33766642193,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact prime_33766642193

set_option maxRecDepth 8192 in
private theorem prime_16693 : Nat.Prime 16693 := by
  refine lucas_checked 16693 2 4 [(2,2),(3,1),(13,1),(107,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 107)

set_option maxRecDepth 8192 in
private theorem prime_1319 : Nat.Prime 1319 := by
  refine lucas_checked 1319 13 3 [(2,1),(659,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 659)

set_option maxRecDepth 8192 in
private theorem prime_29416339 : Nat.Prime 29416339 := by
  refine lucas_checked 29416339 3 7 [(2,1),(3,3),(7,1),(59,1),(1319,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 59)
  · exact prime_1319

set_option maxRecDepth 8192 in
private theorem prime_731762088686190817 : Nat.Prime 731762088686190817 := by
  refine lucas_checked 731762088686190817 5 15 [(2,5),(3,1),(19,2),(43,1),(16693,1),(29416339,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 43)
  · exact prime_16693
  · exact prime_29416339

set_option maxRecDepth 8192 in
private theorem prime_44381 : Nat.Prime 44381 := by
  refine lucas_checked 44381 2 4 [(2,2),(5,1),(7,1),(317,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 317)

set_option maxRecDepth 8192 in
private theorem prime_30241 : Nat.Prime 30241 := by
  refine lucas_checked 30241 11 4 [(2,5),(3,3),(5,1),(7,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)

set_option maxRecDepth 8192 in
private theorem prime_3529 : Nat.Prime 3529 := by
  refine lucas_checked 3529 17 3 [(2,3),(3,2),(7,2)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 7)

set_option maxRecDepth 8192 in
private theorem prime_3037 : Nat.Prime 3037 := by
  refine lucas_checked 3037 2 3 [(2,2),(3,1),(11,1),(23,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 23)

set_option maxRecDepth 8192 in
private theorem prime_54667 : Nat.Prime 54667 := by
  refine lucas_checked 54667 2 4 [(2,1),(3,2),(3037,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact prime_3037

set_option maxRecDepth 8192 in
private theorem prime_24307900219 : Nat.Prime 24307900219 := by
  refine lucas_checked 24307900219 2 9 [(2,1),(3,2),(7,1),(3529,1),(54667,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 7)
  · exact prime_3529
  · exact prime_54667

set_option maxRecDepth 8192 in
private theorem prime_7350952105227791 : Nat.Prime 7350952105227791 := by
  refine lucas_checked 7350952105227791 11 14 [(2,1),(5,1),(30241,1),(24307900219,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact prime_30241
  · exact prime_24307900219

set_option maxRecDepth 8192 in
private theorem prime_9787278161463437771131 : Nat.Prime 9787278161463437771131 := by
  refine lucas_checked 9787278161463437771131 2 19 [(2,1),(3,1),(5,1),(44381,1),(7350952105227791,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact prime_44381
  · exact prime_7350952105227791

set_option maxRecDepth 8192 in
private theorem prime_7941317009635833532183463618657 : Nat.Prime 7941317009635833532183463618657 := by
  refine lucas_checked 7941317009635833532183463618657 3 26 [(2,5),(13,1),(17,3),(397,1),(9787278161463437771131,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 397)
  · exact prime_9787278161463437771131

set_option maxRecDepth 8192 in
private theorem prime_2131 : Nat.Prime 2131 := by
  refine lucas_checked 2131 2 3 [(2,1),(3,1),(5,1),(71,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 71)

set_option maxRecDepth 8192 in
private theorem prime_14379237889 : Nat.Prime 14379237889 := by
  refine lucas_checked 14379237889 29 9 [(2,9),(3,1),(23,1),(191,1),(2131,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 23)
  · exact (by norm_num : Nat.Prime 191)
  · exact prime_2131

set_option maxRecDepth 8192 in
private theorem prime_1063 : Nat.Prime 1063 := by
  refine lucas_checked 1063 3 3 [(2,1),(3,2),(59,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 59)

set_option maxRecDepth 8192 in
private theorem prime_427327 : Nat.Prime 427327 := by
  refine lucas_checked 427327 3 5 [(2,1),(3,1),(67,1),(1063,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 67)
  · exact prime_1063

set_option maxRecDepth 8192 in
private theorem prime_2478250459649 : Nat.Prime 2478250459649 := by
  refine lucas_checked 2478250459649 3 11 [(2,9),(47,1),(241,1),(427327,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 47)
  · exact (by norm_num : Nat.Prime 241)
  · exact prime_427327

set_option maxRecDepth 8192 in
private theorem prime_70657 : Nat.Prime 70657 := by
  refine lucas_checked 70657 7 5 [(2,10),(3,1),(23,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 23)

set_option maxRecDepth 8192 in
private theorem prime_9923 : Nat.Prime 9923 := by
  refine lucas_checked 9923 2 4 [(2,1),(11,2),(41,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 41)

set_option maxRecDepth 8192 in
private theorem prime_59539 : Nat.Prime 59539 := by
  refine lucas_checked 59539 2 4 [(2,1),(3,1),(9923,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact prime_9923

set_option maxRecDepth 8192 in
private theorem prime_333894713 : Nat.Prime 333894713 := by
  refine lucas_checked 333894713 3 8 [(2,3),(701,1),(59539,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 701)
  · exact prime_59539

set_option maxRecDepth 8192 in
private theorem prime_170376455202511 : Nat.Prime 170376455202511 := by
  refine lucas_checked 170376455202511 12 12 [(2,1),(3,1),(5,1),(73,1),(233,1),(333894713,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 73)
  · exact (by norm_num : Nat.Prime 233)
  · exact prime_333894713

set_option maxRecDepth 8192 in
private theorem prime_15333880968225991 : Nat.Prime 15333880968225991 := by
  refine lucas_checked 15333880968225991 12 14 [(2,1),(3,2),(5,1),(170376455202511,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact prime_170376455202511

set_option maxRecDepth 8192 in
private theorem prime_9113387193240421672340993 : Nat.Prime 9113387193240421672340993 := by
  refine lucas_checked 9113387193240421672340993 3 21 [(2,9),(37,1),(137,1),(229,1),(15333880968225991,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 37)
  · exact (by norm_num : Nat.Prime 137)
  · exact (by norm_num : Nat.Prime 229)
  · exact prime_15333880968225991

set_option maxRecDepth 8192 in
private theorem prime_341114881 : Nat.Prime 341114881 := by
  refine lucas_checked 341114881 11 8 [(2,16),(3,1),(5,1),(347,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 347)

set_option maxRecDepth 8192 in
private theorem prime_170557441 : Nat.Prime 170557441 := by
  refine lucas_checked 170557441 11 7 [(2,15),(3,1),(5,1),(347,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 347)

set_option maxRecDepth 8192 in
private theorem prime_6863 : Nat.Prime 6863 := by
  refine lucas_checked 6863 5 4 [(2,1),(47,1),(73,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 47)
  · exact (by norm_num : Nat.Prime 73)

set_option maxRecDepth 8192 in
private theorem prime_730882049 : Nat.Prime 730882049 := by
  refine lucas_checked 730882049 3 8 [(2,13),(13,1),(6863,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 13)
  · exact prime_6863

set_option maxRecDepth 8192 in
private theorem prime_4513793 : Nat.Prime 4513793 := by
  refine lucas_checked 4513793 3 6 [(2,13),(19,1),(29,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 29)

set_option maxRecDepth 8192 in
private theorem prime_4339 : Nat.Prime 4339 := by
  refine lucas_checked 4339 10 4 [(2,1),(3,2),(241,1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 241)

private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

private theorem comp {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hd : p ∣ n) :
    p^n.factorization p+1 ∣ 2*n := by
  rw [← prod_eq_two_mul h, add_comm]
  exact Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩)

private theorem liftPrime {n p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ 2*n) : p ∣ n :=
  ((Nat.coprime_primes hp Nat.prime_two).mpr hne).dvd_of_dvd_mul_left hd

private theorem simple {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hn : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have := hp.factorization_pos_of_dvd h.2.ne' hd
  have := mt (hp.pow_dvd_iff_le_factorization h.2.ne').mpr hn
  omega

private theorem seed {e k r : ℕ} (he : e % (2*k) = k) (hr : r ∣ 65537^k+1) :
    r ∣ 65537^e+1 := by
  have eqn := Nat.div_add_mod e (2*k)
  rw [he] at eqn
  have heq : k*(2*(e/(2*k))+1) = e := by
    calc
      _ = (2*k)*(e/(2*k))+k := by ring
      _ = e := eqn
  have ho : Odd (2*(e/(2*k))+1) := ⟨_,rfl⟩
  have hd := ho.nat_add_dvd_pow_add_pow ((65537:ℕ)^k) 1
  rw [one_pow, ←pow_mul, heq] at hd
  exact hr.trans hd

theorem kernel_size {S : Finset ℕ} {z : ℕ} (hz : z ∈ S)
    (hg : ∀ x ∈ S, S.card + 3 ≤ x)
    (budget : ∏ x ∈ S, (((x : ℚ)+1)/((x : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097) :
    2101 * S.card + 6299 ≤ 4*z := by
  let f := fun x : ℕ => (((x : ℚ)+1)/((x : ℚ)-2-(S.card : ℚ)))
  have pos (x : ℕ) (h : x ∈ S) : 0 < (x:ℚ)-2-(S.card:ℚ) := by
    have hb : (S.card:ℚ) + 3 ≤ x := by exact_mod_cast hg x h
    linarith
  have one (x : ℕ) (h : x ∈ S) : 1 ≤ f x := by
    apply (le_div_iff₀ (pos x h)).mpr
    have hcard : (0:ℚ) ≤ S.card := by positivity
    linarith
  have hle : f z ≤ ∏ x ∈ S, f x := by
    simpa using (Finset.prod_le_prod_of_subset_of_one_le
      (Finset.singleton_subset_iff.mpr hz)
      (fun x (h : x ∈ ({z}:Finset ℕ)) => (one x ((Finset.singleton_subset_iff.mpr hz) h)).trans' zero_le_one)
      (fun x hx _ => one x hx) : (∏ x ∈ ({z}:Finset ℕ), f x) ≤ ∏ x ∈ S, f x)
  have h := (div_le_iff₀ (pos z hz)).mp (hle.trans budget)
  have h' : (2101:ℚ) * S.card + 6299 ≤ 4*z := by linarith
  exact_mod_cast h'

private theorem one_more {S B : Finset ℕ} {m : ℕ} (hb : B ⊆ S) (size : S.card = B.card+1)
    (thick : (5001/5000:ℚ) < ∏ z ∈ S, (1+5/(z:ℚ)))
    (num : (1+5/((m:ℚ)+1))*(∏ z ∈ B,(1+5/(z:ℚ))) ≤ 5001/5000) :
    ∃ z, z ∉ B ∧ z ≤ m ∧ S=insert z B := by
  have card := Finset.card_sdiff_add_card_eq_card hb
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (show (S \ B).card=1 by omega)
  have mem : z ∈ S \ B := by rw [hz] <;> simp
  have out := (Finset.mem_sdiff.mp mem).2
  have same : S=insert z B := by
    ext p
    by_cases h : p ∈ B
    · exact ⟨fun _ => Finset.mem_insert_of_mem h, fun _ => hb h⟩
    · have hiff : p ∈ S ↔ p=z := by
        have eq : p ∈ S \ B ↔ p ∈ ({z}:Finset ℕ) := by rw [hz]
        simpa [h] using eq
      simpa [h] using hiff
  refine ⟨z,out,?_,same⟩
  by_contra! large
  have hp : (m:ℚ)+1 ≤ z := by exact_mod_cast (show m+1≤z by omega)
  have pos : (0:ℚ)<(m:ℚ)+1 := by positivity
  have inv : (5:ℚ)/z ≤ 5/((m:ℚ)+1) := by
    rw [div_le_div_iff₀ (pos.trans_le hp) pos]
    linarith
  rw [same,Finset.prod_insert out] at thick
  have nonneg : (0:ℚ) ≤ ∏ p ∈ B, (1+5/(p:ℚ)) :=
    Finset.prod_nonneg fun p _ => add_nonneg zero_le_one
      (div_nonneg (by norm_num) (Nat.cast_nonneg p))
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right (add_le_add_left inv 1) nonneg).trans num)) thick

private theorem small_square_free {n : ℕ} {S : Finset ℕ}
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (big : ∀ p ∈ S,128 ≤ p)
    {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (hl : p<128) : ¬p^2 ∣ n :=
  fun h => (not_le_of_gt hl) (big p ((mem p).2 ⟨pp,p2,h⟩))

private theorem spent {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (big : ∀ p ∈ S,128 ≤ p)
    {z p r : ℕ} (zp : z.Prime) (zd : z ∣ n) (pp : p.Prime) (pd : p ∣ n)
    (p2 : p≠2) (pl : p<128) (diff : z≠p) (rp : r.Prime) (r2 : r≠2) (rl : r<128) (rd : r ∣ p+1) :
    ¬ r ∣ z^n.factorization z+1 :=
  collision hn (Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩) (Nat.mem_primeFactors.mpr ⟨pp,pd,hn.2.ne'⟩)
    diff (simple hn pp pd (small_square_free mem big pp p2 pl)) rp r2 (small_square_free mem big rp r2 rl) rd

private theorem child {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) {p r : ℕ} (pp : p.Prime) (p2 : p≠2)
    (pd : p ∣ n) (no : p ∉ S) (rp : r.Prime) (r2 : r≠2) (rd : r ∣ p+1) : r ∣ n := by
  have c := comp hn pp pd
  have ns : ¬ p^2 ∣ n := fun h => no ((mem p).2 ⟨pp,p2,h⟩)
  rw [simple hn pp pd ns,pow_one] at c
  exact liftPrime rp r2 (rd.trans c)

private theorem blocked_child {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) {p r : ℕ} (pp : p.Prime) (p2 : p≠2)
    (pd : p ∣ n) (rp : r.Prime) (r2 : r≠2) (rd : r ∣ p+1) (ban : ¬r ∣ n) : p ∈ S := by
  by_contra no
  exact ban (child hn mem pp p2 pd no rp r2 rd)

set_option maxHeartbeats 1000000 in
theorem all_five {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n)
    (big : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (budget : (∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097)
    (thick : (5001/5000:ℚ) < ∏ p ∈ S, (1+5/(p:ℚ)))
    (five : 5 ∣ n) (nineteen : 19 ∣ n) (sqF : 65537^2 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) (cl : n.factorization 65537 % 32=16) :
    ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ) ⊆ S ∧ 7 ≤ S.card ∧ (S.card=7 → ∃ z, z ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ) ∧ z ≤ 40827 ∧ S=insert z ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ)) := by
  have f : 65537 ∈ S := (mem _).2 ⟨prime_65537,by decide,sqF⟩
  have fd := (dvd_pow_self 65537 (by decide : 2 ≠ 0)).trans sqF
  have get {p k : ℕ} (pp : p.Prime) (p2 : p≠2) (cls : n.factorization 65537 % (2*k)=k)
      (factor : p ∣ 65537^k+1) : p ∣ n :=
    liftPrime pp p2 ((seed cls factor).trans (comp hn prime_65537 fd))
  have low := fun p (hp : p ∈ S) => (big p hp).1
  have ban {p : ℕ} (pp : p.Prime) (bound : p<2100)
      (outside : ¬(p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607)) : ¬p ∣ n :=
    fun hd => outside (small p pp hd bound)
  have three {p : ℕ} (pp : p.Prime) (pd : p ∣ n) (ne : p≠5) : ¬3 ∣ p^n.factorization p+1 :=
    spent hn mem low pp pd (by decide : Nat.Prime 5) five (by decide) (by decide) ne
      (by decide : Nat.Prime 3) (by decide) (by decide) (by decide)
  have factors : 65537^16+1 = 2*4365089*58689313*38899171806337*731762088686190817*7941317009635833532183463618657 := by decide +kernel
  have d4365089 := get prime_4365089 (by decide) (k:=16) cl (by rw [factors] <;> decide +kernel)
  have d58689313 := get prime_58689313 (by decide) (k:=16) cl (by rw [factors] <;> decide +kernel)
  have d38899171806337 := get prime_38899171806337 (by decide) (k:=16) cl (by rw [factors] <;> decide +kernel)
  have d731762088686190817 := get prime_731762088686190817 (by decide) (k:=16) cl (by rw [factors] <;> decide +kernel)
  have d7941317009635833532183463618657 := get prime_7941317009635833532183463618657 (by decide) (k:=16) cl (by rw [factors] <;> decide +kernel)
  have s4365089 := blocked_child hn mem prime_4365089 (by decide) d4365089
    (by decide : Nat.Prime 17) (by decide) (by decide) (ban (by decide) (by decide) (by decide))
  have s38899171806337 := blocked_child hn mem prime_38899171806337 (by decide) d38899171806337
    (by decide : Nat.Prime 23) (by decide) (by decide) (ban (by decide) (by decide) (by decide))
  have s731762088686190817 := blocked_child hn mem prime_731762088686190817 (by decide) d731762088686190817
    (by decide : Nat.Prime 131) (by decide) (by decide) (ban (by decide) (by decide) (by decide))
  have s7941317009635833532183463618657 : 7941317009635833532183463618657 ∈ S := by
    by_contra no
    have he := simple hn prime_7941317009635833532183463618657 d7941317009635833532183463618657 (fun h => no ((mem _).2 ⟨prime_7941317009635833532183463618657,by decide,h⟩))
    have h := three prime_7941317009635833532183463618657 d7941317009635833532183463618657 (by decide)
    rw [he,pow_one] at h
    exact h (by decide)
  have no4339 : ¬4339 ∣ n := by
    intro hd
    by_cases rep : 4339 ∈ S
    · have sub : ({4339,65537,4365089,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ) ⊆ S := by
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨rep,f,s4365089,s38899171806337,s731762088686190817,s7941317009635833532183463618657⟩
      have cc := Finset.card_le_card sub
      have six : ({4339,65537,4365089,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ).card=6 := by decide
      have size := kernel_size rep (fun p h => (big p h).2) budget
      rw [six] at cc
      have lower := Nat.add_le_add_right (Nat.mul_le_mul_left 2101 cc) 6299
      exact (not_le_of_gt (by decide : 4*4339 < 2101*6+6299)) (lower.trans size)
    · have one := simple hn prime_4339 hd (fun h => rep ((mem _).2 ⟨prime_4339,by decide,h⟩))
      have nope := spent hn mem low prime_4339 hd (by decide : Nat.Prime 19) nineteen
        (by decide) (by decide) (by decide) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide)
      rw [one,pow_one] at nope
      exact nope (by decide)
  have s58689313 := blocked_child hn mem prime_58689313 (by decide) d58689313
    prime_4339 (by decide) (by decide) no4339
  have sub : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨f,s4365089,s58689313,s38899171806337,s731762088686190817,s7941317009635833532183463618657⟩
  have cs : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ).card=6 := by decide
  have seven : 7 ≤ S.card := by
    by_contra! smallCard
    have same := Finset.eq_of_subset_of_card_le sub (by rw [cs]; exact Nat.le_of_lt_succ smallCard)
    rw [← same] at thick
    exact (not_lt_of_ge (by decide +kernel : (∏ p ∈ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ), (1+5/(p:ℚ))) ≤ 5001/5000)) thick
  refine ⟨sub,seven,?_⟩
  intro h
  exact one_more sub (by rw [h,cs]) thick (by decide +kernel)

private theorem lift_twice {e k : ℕ} (hk : 0 < k) (hd : k ∣ e) (hm : e%(2*k) ≠ k) :
    2*k ∣ e := by
  obtain ⟨t,rfl⟩ := hd
  rcases Nat.even_or_odd t with ⟨u,hu⟩ | ⟨u,hu⟩
  · exact ⟨u,by rw [hu]; ring⟩
  · exfalso
    apply hm
    rw [hu,show k*(2*u+1) = k+2*k*u by ring,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

private theorem last_lower {S B : Finset ℕ} {z l : ℕ} (out : z ∉ B)
    (shape : S=insert z B) (three : S.card=3) (high : 8 ≤ z) (lbig : 6 < l)
    (budget : (∏ p ∈ S,(((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097)
    (pos : (0:ℚ) ≤ ∏ p ∈ B, (((p:ℚ)+1)/((p:ℚ)-2-3)))
    (bad : (2101/2097:ℚ) < ((l:ℚ)/((l:ℚ)-6)) * ∏ p ∈ B, (((p:ℚ)+1)/((p:ℚ)-2-3))) : l ≤ z := by
  by_contra! lt
  rw [three,shape,Finset.prod_insert out] at budget
  have lo : (8:ℚ) ≤ z := by exact_mod_cast high
  have hl : (6:ℚ) < l := by exact_mod_cast lbig
  have le : (z:ℚ)+1 ≤ l := by exact_mod_cast (show z+1≤l by omega)
  have block : ((l:ℚ)/((l:ℚ)-6)) ≤ ((z:ℚ)+1)/((z:ℚ)-2-3) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right block pos).trans budget)) bad

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem three_primes {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n)
    (big : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (budget : (∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097)
    (thick : (5001/5000:ℚ) < ∏ p ∈ S, (1+5/(p:ℚ)))
    (five : 5 ∣ n) (nineteen : 19 ∣ n) (sqF : 65537^2 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) (hlo : ¬8192 ∣ n.factorization 65537)
    (wit : ∃ w ∈ ({4365089,14379237889,2478250459649,70657}:Finset ℕ), w^2 ∣ n ∧ Even (n.factorization w)) (size : S.card=3) :
    (n.factorization 65537 % 256=128 ∧ ∃ z, 3310 ≤ z ∧ z ≤ 40421 ∧ S=insert z ({65537,14379237889}:Finset ℕ)) ∨
    (n.factorization 65537 % 1024=512 ∧ ∃ z, 3472 ≤ z ∧ z ≤ 94465 ∧ S=insert z ({65537,70657}:Finset ℕ)) := by
  have f : 65537 ∈ S := (mem _).2 ⟨prime_65537,by decide,sqF⟩
  have fd := (dvd_pow_self 65537 (by decide : 2 ≠ 0)).trans sqF
  have get {p k : ℕ} (pp : p.Prime) (p2 : p≠2) (cls : n.factorization 65537 % (2*k)=k)
      (factor : p ∣ 65537^k+1) : p ∣ n :=
    liftPrime pp p2 ((seed cls factor).trans (comp hn prime_65537 fd))
  have low := fun p (hp : p ∈ S) => (big p hp).1
  have ban {p : ℕ} (pp : p.Prime) (bound : p<2100)
      (outside : ¬(p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607)) : ¬p ∣ n :=
    fun hd => outside (small p pp hd bound)
  have three {p : ℕ} (pp : p.Prime) (pd : p ∣ n) (ne : p≠5) : ¬3 ∣ p^n.factorization p+1 :=
    spent hn mem low pp pd (by decide : Nat.Prime 5) five (by decide) (by decide) ne
      (by decide : Nat.Prime 3) (by decide) (by decide) (by decide)
  let e := n.factorization 65537
  have exclude {q : ℕ} (hq : 94465 < q) (outside : q ∉ ({4365089,14379237889,2478250459649,70657}:Finset ℕ)) : q ∉ S := by
    obtain ⟨w,hw,sq,_⟩ := wit
    have wp : w.Prime := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl <;> first | exact prime_4365089 | exact prime_14379237889 | exact prime_2478250459649 | exact prime_70657
    have wl : 65537 < w := (by decide : ∀ x ∈ ({4365089,14379237889,2478250459649,70657}:Finset ℕ), 65537<x) w hw
    have sw := (mem w).2 ⟨wp,ne_of_gt ((by decide : 2 ≤ 65537).trans_lt wl),sq⟩
    have sub : ({65537,w}:Finset ℕ) ⊆ S := by
      simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro f sw
    have neq : (65537:ℕ)≠w := ne_of_lt wl
    have cnt : ({65537,w}:Finset ℕ).card=2 := Finset.card_pair neq
    have cutoff : (1+5/((94465:ℚ)+1))*(∏ p ∈ ({65537,w}:Finset ℕ),(1+5/(p:ℚ))) ≤ 5001/5000 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl <;> decide +kernel
    obtain ⟨z,_,bound,same⟩ := one_more sub (m:=94465) (by rw [size,cnt]) thick cutoff
    intro hqS
    rw [same] at hqS
    simp only [Finset.mem_insert,Finset.mem_singleton] at hqS
    rcases hqS with eq|eq|eq
    · subst q
      exact (not_lt_of_ge bound) hq
    · subst q
      exact (by decide : ¬94465 < 65537) hq
    · exact outside (by simpa only [eq] using hw)
  by_cases h7 : e % 256=128
  · left
    have wd := get prime_14379237889 (by decide) (k:=128) h7 (by decide +kernel)
    have ws := blocked_child hn mem prime_14379237889 (by decide) wd (by decide : Nat.Prime 83) (by decide) (by decide) (ban (by decide) (by decide) (by decide))
    have sub : ({65537,14379237889}:Finset ℕ) ⊆ S := by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro f ws
    have count : ({65537,14379237889}:Finset ℕ).card=2 := by decide
    obtain ⟨z,out,bound,shape⟩ := one_more sub (m:=40421) (by rw [size,count]) thick (by decide +kernel)
    have zS : z ∈ S := by rw [shape] <;> exact Finset.mem_insert_self ..
    have zbig := low z zS
    have lower := last_lower (l:=3310) out shape size ((by decide : 8 ≤ 128).trans zbig) (by decide) budget (by decide +kernel) (by decide +kernel)
    exact ⟨h7,z,lower,bound,shape⟩
  by_cases h9 : e % 1024=512
  · right
    have wd := get prime_70657 (by decide) (k:=512) h9 (by decide +kernel)
    have ws := blocked_child hn mem prime_70657 (by decide) wd (by decide : Nat.Prime 103) (by decide) (by decide) (ban (by decide) (by decide) (by decide))
    have sub : ({65537,70657}:Finset ℕ) ⊆ S := by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro f ws
    have count : ({65537,70657}:Finset ℕ).card=2 := by decide
    obtain ⟨z,out,bound,shape⟩ := one_more sub (m:=94465) (by rw [size,count]) thick (by decide +kernel)
    have zS : z ∈ S := by rw [shape] <;> exact Finset.mem_insert_self ..
    have zbig := low z zS
    have lower := last_lower (l:=3472) out shape size ((by decide : 8 ≤ 128).trans zbig) (by decide) budget (by decide +kernel) (by decide +kernel)
    exact ⟨h9,z,lower,bound,shape⟩
  exfalso
  have h4 : e%32 ≠ 16 := by
    intro h
    have ⟨_,seven,_⟩ := all_five hn mem big budget thick five nineteen sqF small h
    rw [size] at seven
    exact (by decide : ¬7 ≤ 3) seven
  have sat5 : ¬5 ∣ 65537^e+1 := spent hn mem low prime_65537 fd (by decide : Nat.Prime 19) nineteen
    (by decide) (by decide) (by decide) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide)
  have h0 : e%2 ≠ 1 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 11) (by decide) (k := 1) he (by decide +kernel)
    exact ban (p := 11) (by norm_num : Nat.Prime 11) (by decide) (by decide) hd

  have h1 : e%4 ≠ 2 := by
    intro he

    exact sat5 (seed (k := 2) he (by decide))

  have h2 : e%8 ≠ 4 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 17) (by decide) (k := 4) he (by decide +kernel)
    exact ban (p := 17) (by norm_num : Nat.Prime 17) (by decide) (by decide) hd

  have h3 : e%16 ≠ 8 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 257) (by decide) (k := 8) he (by decide +kernel)
    exact ban (p := 257) (by norm_num : Nat.Prime 257) (by decide) (by decide) hd

  have h5 : e%64 ≠ 32 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 1409) (by decide) (k := 32) he (by decide +kernel)
    exact ban (p := 1409) (by norm_num : Nat.Prime 1409) (by decide) (by decide) hd

  have h6 : e%128 ≠ 64 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 641) (by decide) (k := 64) he (by decide +kernel)
    exact ban (p := 641) (by norm_num : Nat.Prime 641) (by decide) (by decide) hd

  have h8 : e%512 ≠ 256 := by
    intro hx
    have pd := get prime_9113387193240421672340993 (by decide) (k:=256) hx (by decide +kernel)
    have no := exclude (q:=9113387193240421672340993) (by decide) (by decide)
    exact no (blocked_child hn mem prime_9113387193240421672340993 (by decide) pd (by decide : Nat.Prime 13) (by decide) (by decide) (ban (by decide) (by decide) (by decide)))
  have h10 : e%2048 ≠ 1024 := by
    intro hx
    have pd := get prime_341114881 (by decide) (k:=1024) hx (by decide +kernel)
    have no := exclude (q:=341114881) (by decide) (by decide)
    have rd := child hn mem prime_341114881 (by decide) pd no prime_170557441 (by decide) (by decide)
    have nx := exclude (q:=170557441) (by decide) (by decide)
    exact nx (blocked_child hn mem prime_170557441 (by decide) rd (by decide : Nat.Prime 11) (by decide) (by decide) (ban (by decide) (by decide) (by decide)))
  have h11 : e%4096 ≠ 2048 := by
    intro hx
    have pd := get prime_730882049 (by decide) (k:=2048) hx (by decide +kernel)
    have no := exclude (q:=730882049) (by decide) (by decide)
    have h := three prime_730882049 pd (by decide)
    have one := simple hn prime_730882049 pd (fun s => no ((mem _).2 ⟨prime_730882049,by decide,s⟩))
    rw [one,pow_one] at h
    exact h (by decide)
  have h12 : e%8192 ≠ 4096 := by
    intro hx
    have pd := get prime_4513793 (by decide) (k:=4096) hx (by decide +kernel)
    have no := exclude (q:=4513793) (by decide) (by decide)
    have h := three prime_4513793 pd (by decide)
    have one := simple hn prime_4513793 pd (fun s => no ((mem _).2 ⟨prime_4513793,by decide,s⟩))
    rw [one,pow_one] at h
    exact h (by decide)
  have d1 : 1 ∣ e := one_dvd _
  have d2 : 2 ∣ e := lift_twice (by decide) d1 h0
  have d4 : 4 ∣ e := lift_twice (by decide) d2 h1
  have d8 : 8 ∣ e := lift_twice (by decide) d4 h2
  have d16 : 16 ∣ e := lift_twice (by decide) d8 h3
  have d32 : 32 ∣ e := lift_twice (by decide) d16 h4
  have d64 : 64 ∣ e := lift_twice (by decide) d32 h5
  have d128 : 128 ∣ e := lift_twice (by decide) d64 h6
  have d256 : 256 ∣ e := lift_twice (by decide) d128 h7
  have d512 : 512 ∣ e := lift_twice (by decide) d256 h8
  have d1024 : 1024 ∣ e := lift_twice (by decide) d512 h9
  have d2048 : 2048 ∣ e := lift_twice (by decide) d1024 h10
  have d4096 : 4096 ∣ e := lift_twice (by decide) d2048 h11
  have d8192 : 8192 ∣ e := lift_twice (by decide) d4096 h12
  exact hlo d8192

end OMA.FermatFourComponentSupport

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1_H1_R1

open OMA.FermatFourComponentSupport

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 176 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    (∃ p ∈ ({4365089, 14379237889, 2478250459649, 70657} : Finset ℕ),
      p ^ 2 ∣ n ∧ Even (n.factorization p)) →
    S.card=3 → (n.factorization 65537 % 256=128 ∧ ∃ z, 3310 ≤ z ∧ z ≤ 40421 ∧ S=insert z ({65537,14379237889}:Finset ℕ)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 176 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    (∃ p ∈ ({4365089, 14379237889, 2478250459649, 70657} : Finset ℕ),
      p ^ 2 ∣ n ∧ Even (n.factorization p)) →
    S.card=3 → (n.factorization 65537 % 1024=512 ∧ ∃ z, 3472 ≤ z ∧ z ≤ 94465 ∧ S=insert z ({65537,70657}:Finset ℕ)) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 176 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    (∃ p ∈ ({4365089, 14379237889, 2478250459649, 70657} : Finset ℕ),
      p ^ 2 ∣ n ∧ Even (n.factorization p)) →
    4 ≤ S.card →
    (n.factorization 65537 % 32=16 → ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ) ⊆ S ∧ 7 ≤ S.card ∧ (S.card=7 → ∃ z, z ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ) ∧ z ≤ 40827 ∧ S=insert z ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ))) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨D,hD⟩
  refine ⟨max (max A B) D,?_⟩
  intro n hn ns S mem big budget four three five seven nineteen adm sixteen skip thirtyone small two23 six07 ha thick two cls sqF hlo card no3 no7 wit
  by_cases size : S.card=3
  · have corners := three_primes hn mem big budget thick five nineteen sqF small hlo wit size
    rcases corners with leftSide | rightSide
    · exact (hA n hn ns S mem big budget four three five seven nineteen adm sixteen skip thirtyone small two23 six07 ha thick two cls sqF hlo card no3 no7 wit size leftSide).trans ((le_max_left A B).trans (le_max_left _ _))
    · exact (hB n hn ns S mem big budget four three five seven nineteen adm sixteen skip thirtyone small two23 six07 ha thick two cls sqF hlo card no3 no7 wit size rightSide).trans ((le_max_right A B).trans (le_max_left _ _))
  · have special := all_five hn mem big budget thick five nineteen sqF small
    exact (hD n hn ns S mem big budget four three five seven nineteen adm sixteen skip thirtyone small two23 six07 ha thick two cls sqF hlo card no3 no7 wit (Nat.succ_le_of_lt (lt_of_le_of_ne card (Ne.symm size))) special).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1_H1_R1
