import OMAStatements.S_oeis_a332088

namespace OMA.A332088

open OMA.S_oeis_a332088

def powMod (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => (powMod m a f (e / 16)) ^ 16 * a ^ (e % 16) % m

theorem powMod_eq (m a : ℕ) : ∀ (f e : ℕ), e < 16 ^ f → powMod m a f e = a ^ e % m
  | 0, e, he => by
    have : e = 0 := by omega
    subst this; rfl
  | f + 1, e, he => by
    have hlt : e / 16 < 16 ^ f := by rw [pow_succ] at he; omega
    unfold powMod
    rw [powMod_eq m a f (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, mul_comm 16, pow_mul]
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem zmod_pow_eq_one_iff {p a e : ℕ} (hp : 2 ≤ p) (he : e < 16 ^ 15) :
    ((a : ZMod p) ^ e = 1) ↔ powMod p a 15 e = 1 := by
  have : Fact (1 < p) := ⟨by omega⟩
  rw [powMod_eq p a 15 e he]
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at hval
    exact hval
  · intro h
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, h]
    simp

theorem prime_of_lucas {p a : ℕ} (hp : 2 ≤ p) (hlt : p - 1 < 16 ^ 15) (qs : List ℕ)
    (hdvd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ qs)
    (ha : powMod p a 15 (p - 1) = 1)
    (hq : ∀ q ∈ qs, powMod p a 15 ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · exact (zmod_pow_eq_one_iff hp hlt).mpr ha
  · intro q hqp hqd
    have hmem := hdvd q hqp hqd
    have hlt' : (p - 1) / q < 16 ^ 15 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    exact mt (zmod_pow_eq_one_iff hp hlt').mp (hq q hmem)

theorem prime_dvd_factors_of_eq {n : ℕ} {fs : List (ℕ × ℕ)}
    (heq : n = (fs.map (fun x => x.1 ^ x.2)).prod)
    (hpr : ∀ x ∈ fs, x.1.Prime) :
    ∀ q : ℕ, q.Prime → q ∣ n → q ∈ fs.map Prod.fst := by
  intro q hq hqn
  rw [heq] at hqn
  clear heq n
  induction fs with
  | nil =>
    simp at hqn
    exact absurd hqn hq.ne_one
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.mem_cons] at hqn ⊢
    rcases hq.dvd_mul.mp hqn with h1 | h2
    · left
      have hx : x.1.Prime := hpr x List.mem_cons_self
      exact (Nat.prime_dvd_prime_iff_eq hq hx).mp (hq.dvd_of_dvd_pow h1)
    · right
      exact ih (fun y hy => hpr y (List.mem_cons_of_mem _ hy)) h2

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem pr109101901 : Nat.Prime 109101901 :=
  prime_of_lucas (p := 109101901) (a := 6) (by omega) (by omega) [2, 3, 5, 37, 9829]
    (prime_dvd_factors_of_eq (fs := [(2, 2), (3, 1), (5, 2), (37, 1), (9829, 1)]) (by norm_num [List.map_cons, List.prod_cons])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | norm_num)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem pr113111311 : Nat.Prime 113111311 :=
  prime_of_lucas (p := 113111311) (a := 6) (by omega) (by omega) [2, 3, 5, 13, 29, 73, 137]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (3, 1), (5, 1), (13, 1), (29, 1), (73, 1), (137, 1)]) (by norm_num [List.map_cons, List.prod_cons])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem pr139131931 : Nat.Prime 139131931 :=
  prime_of_lucas (p := 139131931) (a := 2) (by omega) (by omega) [2, 3, 5, 7, 223, 2971]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (3, 1), (5, 1), (7, 1), (223, 1), (2971, 1)]) (by norm_num [List.map_cons, List.prod_cons])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem pr193191391 : Nat.Prime 193191391 :=
  prime_of_lucas (p := 193191391) (a := 6) (by omega) (by omega) [2, 3, 5, 7, 306653]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (3, 2), (5, 1), (7, 1), (306653, 1)]) (by norm_num [List.map_cons, List.prod_cons])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | norm_num)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem pr19832107 : Nat.Prime 19832107 :=
  prime_of_lucas (p := 19832107) (a := 2) (by omega) (by omega) [2, 3, 7, 472193]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (3, 1), (7, 1), (472193, 1)]) (by norm_num [List.map_cons, List.prod_cons])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | norm_num)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem pr317313713 : Nat.Prime 317313713 :=
  prime_of_lucas (p := 317313713) (a := 3) (by omega) (by omega) [2, 19832107]
    (prime_dvd_factors_of_eq (fs := [(2, 4), (19832107, 1)]) (by norm_num [List.map_cons, List.prod_cons])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact pr19832107 | norm_num)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem pr6371791 : Nat.Prime 6371791 :=
  prime_of_lucas (p := 6371791) (a := 3) (by omega) (by omega) [2, 3, 5, 47, 4519]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (3, 1), (5, 1), (47, 1), (4519, 1)]) (by norm_num [List.map_cons, List.prod_cons])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | norm_num)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem pr331333133 : Nat.Prime 331333133 :=
  prime_of_lucas (p := 331333133) (a := 2) (by omega) (by omega) [2, 13, 6371791]
    (prime_dvd_factors_of_eq (fs := [(2, 2), (13, 1), (6371791, 1)]) (by norm_num [List.map_cons, List.prod_cons])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr6371791 | norm_num)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem pr1151413 : Nat.Prime 1151413 :=
  prime_of_lucas (p := 1151413) (a := 2) (by omega) (by omega) [2, 3, 229, 419]
    (prime_dvd_factors_of_eq (fs := [(2, 2), (3, 1), (229, 1), (419, 1)]) (by norm_num [List.map_cons, List.prod_cons])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | norm_num)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem pr41450869 : Nat.Prime 41450869 :=
  prime_of_lucas (p := 41450869) (a := 6) (by omega) (by omega) [2, 3, 1151413]
    (prime_dvd_factors_of_eq (fs := [(2, 2), (3, 2), (1151413, 1)]) (by norm_num [List.map_cons, List.prod_cons])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr1151413 | norm_num)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem pr911919119 : Nat.Prime 911919119 :=
  prime_of_lucas (p := 911919119) (a := 13) (by omega) (by omega) [2, 11, 41450869]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (11, 1), (41450869, 1)]) (by norm_num [List.map_cons, List.prod_cons])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact pr41450869 | norm_num)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem pr991999199 : Nat.Prime 991999199 :=
  prime_of_lucas (p := 991999199) (a := 7) (by omega) (by omega) [2, 17, 53, 211, 2609]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (17, 1), (53, 1), (211, 1), (2609, 1)]) (by norm_num [List.map_cons, List.prod_cons])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | norm_num)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem result : type_of% @OMA.S_oeis_a332088.main := by
  intro p hp
  constructor
  · rintro ⟨h1, h2⟩
    interval_cases p <;> norm_num at h1
    all_goals first | decide | (exfalso; norm_num [T] at h2)
  · intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals constructor
    all_goals first | exact pr109101901 | exact pr113111311 | exact pr139131931 | exact pr193191391 | exact pr317313713 | exact pr331333133 | exact pr911919119 | exact pr991999199 | norm_num [T]

end OMA.A332088

theorem OMA.solution : type_of% @OMA.S_oeis_a332088.main := OMA.A332088.result
