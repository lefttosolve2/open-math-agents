import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R3

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H2.R3.H1

A prime `q ∣ 2^(2^t)+1` with `t ≥ 20` has the form `k * 2^(t+2) + 1` (Mathlib's
`Nat.fermat_primeFactors_one_lt`). If `q ≤ 2^38`, then `q = K * 2^22 + 1` with `K < 2^16`, and
`q % 3 = 2` forces `K % 3 = 1`. A kernel computation over these `K` (repeated squaring modulo `q`)
shows that the only such `q` dividing some `2^(2^t)+1` with `20 ≤ t` is `q = 167772161 = 5 * 2^25 + 1`
(a factor of `F_23`). That one is excluded by the ledger: the odd prime factors of the `p+1` must
lie in `P` (other than 3 and 547) and each can be used once, but the forced chain
`167772161 → 27962027 → 103, 7541 → 13, 419` gives two members `13` and `419` with `7 ∣ 13+1` and `7 ∣ 419+1`.
-/

namespace OMA.P_Erdos1052_fermat38

def sqI (q : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => sqI q n (x * x % q)

def tailC (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f+1, x, d => if (q-1) % d = 0 then (x != q-1) && tailC q f (x*x%q) (2*d) else true

def okK (k : ℕ) : Bool :=
  k % 3 != 1 || k * 4194304 + 1 == 167772161 ||
    tailC (k * 4194304 + 1) 16 (sqI (k * 4194304 + 1) 20 2) 4194304

def blk (i : ℕ) : Bool := (List.range 1024).all (fun j => okK (1024*i+j))

set_option maxRecDepth 100000 in
theorem b0 : blk 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b1 : blk 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b2 : blk 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b3 : blk 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b4 : blk 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b5 : blk 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6 : blk 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b7 : blk 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8 : blk 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b9 : blk 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b10 : blk 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b11 : blk 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12 : blk 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b13 : blk 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14 : blk 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b15 : blk 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b16 : blk 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17 : blk 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b18 : blk 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b19 : blk 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b20 : blk 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b21 : blk 21 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b22 : blk 22 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b23 : blk 23 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b24 : blk 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b25 : blk 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b26 : blk 26 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b27 : blk 27 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b28 : blk 28 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b29 : blk 29 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b30 : blk 30 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b31 : blk 31 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b32 : blk 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b33 : blk 33 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b34 : blk 34 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b35 : blk 35 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b36 : blk 36 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b37 : blk 37 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b38 : blk 38 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b39 : blk 39 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b40 : blk 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b41 : blk 41 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b42 : blk 42 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b43 : blk 43 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b44 : blk 44 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b45 : blk 45 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b46 : blk 46 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b47 : blk 47 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b48 : blk 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b49 : blk 49 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b50 : blk 50 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b51 : blk 51 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b52 : blk 52 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b53 : blk 53 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b54 : blk 54 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b55 : blk 55 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b56 : blk 56 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b57 : blk 57 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b58 : blk 58 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b59 : blk 59 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b60 : blk 60 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b61 : blk 61 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b62 : blk 62 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b63 : blk 63 = true := by decide +kernel

theorem allBlk (i : ℕ) (h : i < 64) : blk i = true := by
  interval_cases i
  exacts [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63]

theorem sqI_spec (q : ℕ) : ∀ n x, sqI q n (x % q) = x ^ (2 ^ n) % q
  | 0, x => by simp [sqI]
  | n+1, x => by
    simp only [sqI]
    rw [← Nat.mul_mod, sqI_spec q n (x * x)]
    rw [show x ^ (2 ^ (n+1)) = (x * x) ^ (2 ^ n) by rw [← sq, ← pow_mul, pow_succ, mul_comm]]

theorem tail_spec (q : ℕ) : ∀ f x t, x = 2 ^ (2 ^ t) % q → tailC q f x (2 ^ (t+2)) = true →
    ∀ t', t ≤ t' → t' < t + f → 2 ^ (t'+2) ∣ q - 1 → 2 ^ (2 ^ t') % q ≠ q - 1
  | 0 => by intros; omega
  | f+1 => by
    intro x t hx hc t' h1 h2 hd
    simp only [tailC] at hc
    split_ifs at hc with hmod
    · rw [Bool.and_eq_true] at hc
      obtain ⟨hne, hrest⟩ := hc
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · rw [← hx]; simpa using hne
      · refine tail_spec q f (x * x % q) (t+1) ?_ ?_ t' (by omega) (by omega) hd
        · rw [hx, ← Nat.mul_mod, ← sq, ← pow_mul, pow_succ 2 t]
        · rw [show 2 ^ (t+1+2) = 2 * 2 ^ (t+2) by ring]; exact hrest
    · exact absurd (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (by omega)).trans hd)) hmod

theorem forced {P : Finset ℕ} {a : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (ledger : (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p) {r p : ℕ} (hr : r.Prime)
    (r2 : r ≠ 2) (r3 : r ≠ 3) (r547 : r ≠ 547) (hp : p ∈ P) (hd : r ∣ p+1) : r ∈ P := by
  have h1 : r ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p := (hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) hp)).trans ledger
  rcases (Nat.Prime.dvd_mul hr).mp h1 with h2 | h2
  · rcases (Nat.Prime.dvd_mul hr).mp h2 with h3 | h3
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h3)) r2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h3)) r3
  · obtain ⟨p', hp', hd'⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp h2
    have := (Nat.prime_dvd_prime_iff_eq hr (hP p' (Finset.mem_of_mem_erase hp'))).mp hd'
    rw [this]; exact Finset.mem_of_mem_erase hp'

theorem not_sq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {r : ℕ} (hr : r.Prime) :
    ¬ r * r ∣ ∏ p ∈ S, p := by
  intro h
  by_cases hm : r ∈ S
  · rw [← Finset.mul_prod_erase S (fun p => p) hm] at h
    have h' := Nat.dvd_of_mul_dvd_mul_left hr.pos h
    obtain ⟨p', hp', hd'⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp h'
    have := (Nat.prime_dvd_prime_iff_eq hr (hS p' (Finset.mem_of_mem_erase hp'))).mp hd'
    exact (Finset.ne_of_mem_erase hp') this.symm
  · obtain ⟨p', hp', hd'⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp (dvd_trans (dvd_mul_right r r) h)
    have := (Nat.prime_dvd_prime_iff_eq hr (hS p' hp')).mp hd'
    exact hm (this ▸ hp')

theorem collide {P : Finset ℕ} {a : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (ledger : (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p)
    (h13 : 13 ∈ P) (h419 : 419 ∈ P) : False := by
  have hsub : (13+1)*(419+1) ∣ ∏ p ∈ P, (p+1) := by
    rw [← Finset.mul_prod_erase P (fun p => p+1) h13,
      ← Finset.mul_prod_erase (P.erase 13) (fun p => p+1) (Finset.mem_erase.mpr ⟨by norm_num, h419⟩)]
    exact ⟨_, by ring⟩
  have h49 : 7*7 ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p := (dvd_trans ⟨120, by norm_num⟩ hsub).trans ledger
  have hcop : Nat.Coprime (7*7) (2^a*3^7) := by
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ (by norm_num)
    · exact Nat.Coprime.pow_right _ (by norm_num)
  exact not_sq (P.erase 547) (fun p hp => hP p (Finset.mem_of_mem_erase hp)) (by norm_num : Nat.Prime 7)
    (hcop.dvd_of_dvd_mul_left h49)

theorem exclude {P : Finset ℕ} {a : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (ledger : (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p) (hq : 167772161 ∈ P) : False := by
  have e1 := forced hP ledger (r := 27962027) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq (by norm_num)
  have e2 := forced hP ledger (r := 103) (by norm_num) (by norm_num) (by norm_num) (by norm_num) e1 (by norm_num)
  have e3 := forced hP ledger (r := 7541) (by norm_num) (by norm_num) (by norm_num) (by norm_num) e1 (by norm_num)
  have e4 := forced hP ledger (r := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) e2 (by norm_num)
  have e5 := forced hP ledger (r := 419) (by norm_num) (by norm_num) (by norm_num) (by norm_num) e3 (by norm_num)
  exact collide hP ledger e4 e5


theorem kq (K : ℕ) (hK : K < 65536) : okK K = true := by
  have hb := allBlk (K/1024) (by omega)
  unfold blk at hb
  have := List.all_eq_true.mp hb (K%1024) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rwa [show 1024*(K/1024)+K%1024 = K by omega] at this

theorem fermat_mod (q y : ℕ) (hq : 2 < q) (hdiv : q ∣ y + 1) : y % q = q - 1 := by
  have hr : q ∣ y % q + 1 := by
    have e := Nat.div_add_mod y q
    have : y + 1 = q * (y / q) + (y % q + 1) := by omega
    rw [this] at hdiv
    exact (Nat.dvd_add_right (dvd_mul_right q _)).mp hdiv
  have := Nat.le_of_dvd (by omega) hr
  have := Nat.mod_lt y (show 0 < q by omega)
  omega

theorem core (q t k : ℕ) (ht : 20 ≤ t) (hk : q = k * 2 ^ (t+2) + 1) (hle : q ≤ 274877906944)
    (h3 : q % 3 = 2) (q2 : 2 < q) : 2 ^ (2 ^ t) % q = q - 1 → q = 167772161 := by
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hk; simp at hk; omega
    · exact h0
  have hpow : 2 ^ (t+2) < 2 ^ 38 := by
    have h1 : 2 ^ (t+2) ≤ k * 2 ^ (t+2) := Nat.le_mul_of_pos_left _ hk1
    have h2 : (2:ℕ) ^ 38 = 274877906944 := by norm_num
    rw [h2]
    generalize 2 ^ (t+2) = X at h1 hk ⊢
    generalize k * X = Y at h1 hk
    omega
  have t36 : t + 2 < 38 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hpow
  have hdvd : 2 ^ (t+2) ∣ q - 1 := ⟨k, by rw [hk]; simp [mul_comm]⟩
  have h22 : 2 ^ (t+2) = 2 ^ (t-20) * 4194304 := by
    rw [show (4194304:ℕ) = 2^22 by norm_num, ← pow_add]; congr 1; omega
  obtain ⟨K, hKdef⟩ : ∃ K, K = k * 2 ^ (t-20) := ⟨_, rfl⟩
  have hqK : q = K * 4194304 + 1 := by rw [hk, h22, hKdef]; ring
  clear hKdef h22 hk hpow
  have hK : K < 65536 := by clear * - hle hqK; omega
  have hK3 : K % 3 = 1 := by clear * - h3 hqK; omega
  have ok := kq K hK
  simp only [okK, Bool.or_eq_true] at ok
  rcases ok with (h | h) | h
  · intro _; simp at h; clear * - h hK3; omega
  · intro _; simp at h; clear * - h hqK; omega
  · intro hdiv
    rw [← hqK] at h
    have hx : sqI q 20 2 = 2 ^ (2 ^ 20) % q := by
      rw [← sqI_spec q 20 2, Nat.mod_eq_of_lt q2]
    exact absurd hdiv (tail_spec q 16 (sqI q 20 2) 20 hx h t ht (by clear * - t36; omega) hdvd)

end OMA.P_Erdos1052_fermat38

open OMA.P_Erdos1052_fermat38 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R3.H1 := by
  intro P a q t hP h137 ledger hq h3 hphase ht hdiv
  rcases Nat.lt_or_ge (2^38) q with hgt | hle
  · exact hgt
  exfalso
  have hle' : q ≤ 274877906944 := by
    have : (2:ℕ)^38 = 274877906944 := by norm_num
    rw [this] at hle; exact hle
  have qp := hP q hq
  have q2 : 2 < q := by
    have := qp.two_le
    clear * - this hphase
    omega
  have hf : q ∣ Nat.fermatNumber t := hdiv
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t q (by clear * - ht; omega) qp hf
  have h167 := core q t k ht hk hle' h3 q2 (fermat_mod q _ q2 hdiv)
  rw [h167] at hq
  exact exclude hP ledger hq
