import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R3
import Mathlib

-- Credit: @romius
/-!
Write the binary exponent as 8m with m odd. For each divisor d of m the factor
1 + 2^(8d) divides the binary unitary factor. Adjoin the unitary factors
1 + q of primes q other than 2 and 257 up to 2^(8d) + 4111.
Every prime factor other than 2 and 257 belongs to the same finite set
and occurs only once.
Indeed, no odd prime divisor of 1 + q exceeds q for odd prime q.

The two remaining questions involve only this finite test on odd prime
powers. The first bounds the primes that pass. The second asks for one
failing power for each fixed prime. Every divisor of m passes the test.
We exclude the squares of 24 primes directly.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R3_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/- Each row gives an odd divisor of 1 + 2^(8p²) that is 2 modulo 3 and
coprime to 5 and 257. No primality test on the divisor is required. -/
set_option maxHeartbeats 800000 in
private theorem square_witness (p : ℕ) (hp : p ∈ ({5, 11, 13, 17, 19, 23, 31, 73, 79, 89, 101, 107,
        137, 197, 199, 257, 269, 281, 347, 349, 353, 367, 449, 491} : Finset ℕ)) :
    ∃ b : ℕ, b ∣ 1 + 2 ^ (8 * p ^ 2) ∧ b % 3 = 2 ∧ ¬ 2 ∣ b ∧ ¬ 5 ∣ b ∧ ¬ 257 ∣ b := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1601, by decide +kernel⟩
  · exact ⟨30977, by decide +kernel⟩
  · exact ⟨3060929, by decide +kernel⟩
  · exact ⟨2265761, by decide +kernel⟩
  · exact ⟨577601, by decide +kernel⟩
  · exact ⟨33857, by decide +kernel⟩
  · exact ⟨3013697, by decide +kernel⟩
  · exact ⟨341057, by decide +kernel⟩
  · exact ⟨998561, by decide +kernel⟩
  · exact ⟨43090241, by decide +kernel⟩
  · exact ⟨2611457, by decide +kernel⟩
  · exact ⟨32606753, by decide +kernel⟩
  · exact ⟨1201217, by decide +kernel⟩
  · exact ⟨2483777, by decide +kernel⟩
  · exact ⟨10137857, by decide +kernel⟩
  · exact ⟨4227137, by decide +kernel⟩
  · exact ⟨87990977, by decide +kernel⟩
  · exact ⟨20214017, by decide +kernel⟩
  · exact ⟨7706177, by decide +kernel⟩
  · exact ⟨31181057, by decide +kernel⟩
  · exact ⟨7974977, by decide +kernel⟩
  · exact ⟨124991393, by decide +kernel⟩
  · exact ⟨70963553, by decide +kernel⟩
  · exact ⟨4852478369, by decide +kernel⟩

/-- A second ordinary prime congruent to 2 mod 3 would duplicate the
factor 3 already contributed by 1 + 5. -/
private theorem reject_square (p : ℕ) (hp : p ∈ ({5, 11, 13, 17, 19, 23, 31, 73, 79, 89, 101, 107,
        137, 197, 199, 257, 269, 281, 347, 349, 353, 367, 449, 491} : Finset ℕ))
    (T : Finset ℕ) (five : 5 ∈ T)
    (ok : let M := (1 + 2 ^ (8 * p ^ 2)) * ∏ q ∈ T, (1 + q)
          ∀ r ∈ M.primeFactors, r = 2 ∨ r = 257 ∨ (r ∈ T ∧ ¬ r ^ 2 ∣ M)) : False := by
  let M := (1 + 2 ^ (8 * p ^ 2)) * ∏ q ∈ T, (1 + q)
  have pos : 0 < M := by
    unfold M
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q _ => by omega)
  obtain ⟨b, hb, hb3, hb2, hb5, hb257⟩ := square_witness p hp
  obtain ⟨r, hr, hdiv, hr3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 b hb3
  have simple {s : ℕ} (hs : s.Prime) (hd : s ∣ M) (h2 : s ≠ 2) (hz : s ≠ 257) :
      s ∈ T ∧ ¬ s ^ 2 ∣ M :=
    ((ok s (Nat.mem_primeFactors.mpr ⟨hs, hd, pos.ne'⟩)).resolve_left h2).resolve_left hz
  have rd : r ∣ M := (hdiv.trans hb).trans (dvd_mul_right _ _)
  have rt := (simple hr rd (fun h => hb2 (h ▸ hdiv)) (fun h => hb257 (h ▸ hdiv))).1
  have ne : 5 ≠ r := fun h => hb5 (h.symm ▸ hdiv)
  have sub : ({5, r} : Finset ℕ) ⊆ T := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact five
    · exact (Finset.mem_singleton.mp hq).symm ▸ rt
  have pair := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q) sub
  rw [Finset.prod_pair ne] at pair
  have h9 : 3 ^ 2 ∣ M :=
    (Nat.mul_dvd_mul (by decide : 3 ∣ 1 + 5) (show 3 ∣ 1 + r by omega)).trans
      (pair.trans (dvd_mul_left _ _))
  exact (simple (by decide : Nat.Prime 3) ((by decide : 3 ∣ 3 ^ 2).trans h9)
    (by decide) (by decide)).2 h9

private theorem bounded_odd_part (test : ℕ → Prop)
    (primes : ∃ B : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → test p → p ≤ B)
    (powers : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ k : ℕ, ¬ test (p ^ (k + 1))) :
    ∃ C : ℕ, ∀ m : ℕ, 0 < m → ¬ 2 ∣ m → (∀ d : ℕ, d ∣ m → test d) → m ≤ C := by
  classical
  obtain ⟨B, hB⟩ := primes
  choose! k hk using powers
  refine ⟨∏ p ∈ Finset.range (B + 1), (p + 1) ^ k p, ?_⟩
  intro m hm ho passes
  have oddp {p : ℕ} (hp : p ∈ m.primeFactors) : p ≠ 2 := by
    rintro rfl
    exact ho (Nat.dvd_of_mem_primeFactors hp)
  have sub : m.primeFactors ⊆ Finset.range (B + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (hB p (Nat.prime_of_mem_primeFactors hp) (oddp hp) (passes p (Nat.dvd_of_mem_primeFactors hp))))
  have exp {p : ℕ} (hp : p ∈ m.primeFactors) : m.factorization p ≤ k p := by
    have pr := Nat.prime_of_mem_primeFactors hp
    by_contra! h
    exact hk p pr (oddp hp) (passes _ ((pr.pow_dvd_iff_le_factorization hm.ne').mpr h))
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      Nat.prod_primeFactors_pow_factorization hm.ne'
    _ ≤ ∏ p ∈ m.primeFactors, (p + 1) ^ k p := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      exact (Nat.pow_le_pow_left (Nat.le_succ p) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos p) (exp hp))
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le sub (fun _ _ => Nat.zero_le _)
      (fun p _ _ => Nat.one_le_iff_ne_zero.mpr (by positivity))

private theorem test_of_divisor {n m d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (ha : padicValNat 2 n = 8 * m) (hm : 0 < m) (ho : ¬ 2 ∣ m) (hd : d ∣ m)
    (forced : ∀ q ∈ ({5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ), q ∣ n)
    (gap : ∀ q : ℕ, q.Prime → q ∣ n →
      q ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) ∨ 3529 ≤ q) :
    ∃ T : Finset ℕ,
      ({5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) ⊆ T ∧
      (∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ≠ 257 ∧ q ≤ 2 ^ (8 * d) + 4111 ∧
        (q ∈ ({3, 5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) ∨ 3529 ≤ q)) ∧
      (let M := (1 + 2 ^ (8 * d)) * ∏ q ∈ T, (1 + q)
       ∀ r ∈ M.primeFactors, r = 2 ∨ r = 257 ∨ (r ∈ T ∧ ¬ r ^ 2 ∣ M)) := by
  let T := (n.primeFactors.erase 2).filter (fun q => q ≠ 257 ∧ q ≤ 2 ^ (8 * d) + 4111)
  have hT {q : ℕ} (hq : q ∈ T) :
      q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 257 ∧ q ≤ 2 ^ (8 * d) + 4111 := by
    obtain ⟨h, hz, hl⟩ := Finset.mem_filter.mp hq
    exact ⟨Finset.mem_of_mem_erase h, (Finset.mem_erase.mp h).1, hz, hl⟩
  have info {q : ℕ} (hq : q ∈ T) := Nat.prime_of_mem_primeFactors (hT hq).1
  refine ⟨T, ?_, ?_, ?_⟩
  · intro q hq
    have props : q.Prime ∧ q ≠ 2 ∧ q ≠ 257 ∧ q ≤ 4111 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨props.2.1,
      Nat.mem_primeFactors.mpr ⟨props.1, forced q hq, hn.2.ne'⟩⟩, props.2.2.1,
      props.2.2.2.trans (Nat.le_add_left _ _)⟩
  · intro q hq
    obtain ⟨hmem, h2, hz, hl⟩ := hT hq
    refine ⟨info hq, h2, hz, hl, ?_⟩
    simpa only [Finset.mem_insert, h2, hz, false_or] using
      gap q (info hq) (Nat.dvd_of_mem_primeFactors hmem)
  · intro M
    have hseed : 1 + 2 ^ (8 * d) ∣ 1 + 2 ^ n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two, ha]
      obtain ⟨u, hu⟩ := hd
      have hou : Odd u := by
        apply Nat.odd_iff.mpr
        have hud : u ∣ m := by rw [hu]; exact dvd_mul_left _ _
        have hnu : ¬ 2 ∣ u := fun h => ho (h.trans hud)
        omega
      have hv := Odd.nat_add_dvd_pow_add_pow (2 ^ (8 * d)) 1 hou
      rw [one_pow, ← pow_mul, Nat.mul_assoc, ← hu] at hv
      simpa only [Nat.add_comm 1] using hv
    have hmprod : M ∣ 2 * n := by
      have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hn.2.ne'⟩
      have simple := (simple_of_unique_repeated hn.2.ne' hs).2
      rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase _ _ htwo]
      refine Nat.mul_dvd_mul hseed ?_
      have heq : (∏ q ∈ T, (1 + q)) = ∏ q ∈ T, (1 + q ^ n.factorization q) := by
        apply Finset.prod_congr rfl
        intro q hq
        obtain ⟨h, h2, hz, _⟩ := hT hq
        rw [simple q h h2 hz, pow_one]
      rw [heq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    intro r hr
    have rp := Nat.prime_of_mem_primeFactors hr
    have rd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
    by_cases r2 : r = 2
    · exact Or.inl r2
    by_cases rz : r = 257
    · exact Or.inr (Or.inl rz)
    have co := (Nat.coprime_primes rp Nat.prime_two).mpr r2
    have rn : r ∣ n := co.dvd_of_dvd_mul_left (rd.trans hmprod)
    have rb : r ≤ 2 ^ (8 * d) + 4111 := by
      rcases rp.dvd_mul.mp rd with rseed | rt
      · have := Nat.le_of_dvd (by positivity : 0 < 1 + 2 ^ (8 * d)) rseed
        omega
      obtain ⟨q, hq, rq⟩ := rp.prime.exists_mem_finset_dvd rt
      have le := Nat.le_of_dvd (by omega : 0 < 1 + q) rq
      have ne : r ≠ 1 + q := by
        have oq := (info hq).odd_of_ne_two (hT hq).2.1
        have or' := rp.odd_of_ne_two r2
        rw [Nat.odd_iff] at oq or'
        omega
      have := (hT hq).2.2.2
      omega
    refine Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨r2, Nat.mem_primeFactors.mpr ⟨rp, rn, hn.2.ne'⟩⟩, rz, rb⟩, ?_⟩)
    intro sq
    exact rz ((hs r).mp ⟨rp, r2, (co.pow_left 2).dvd_of_dvd_mul_left (sq.trans hmprod)⟩)

private theorem odd_quotient {a : ℕ} (lo : 24 ≤ a) (res : a % 32 = 8) :
    ∃ m : ℕ, a = 8 * m ∧ 0 < m ∧ ¬ 2 ∣ m := by
  exact ⟨a / 8, by omega, by omega, by omega⟩

/-- Are the passing odd primes bounded? -/
def H1 : Prop :=
  let test := fun d : ℕ => ∃ T : Finset ℕ,
      ({5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) ⊆ T ∧
      (∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ≠ 257 ∧ q ≤ 2 ^ (8 * d) + 4111 ∧
        (q ∈ ({3, 5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) ∨ 3529 ≤ q)) ∧
      (let M := (1 + 2 ^ (8 * d)) * ∏ q ∈ T, (1 + q)
       ∀ r ∈ M.primeFactors, r = 2 ∨ r = 257 ∨ (r ∈ T ∧ ¬ r ^ 2 ∣ M))
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → test p → p ≤ B

/-- For each remaining odd prime, does some positive power fail the test? -/
def H2 : Prop :=
  let test := fun d : ℕ => ∃ T : Finset ℕ,
      ({5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) ⊆ T ∧
      (∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ≠ 257 ∧ q ≤ 2 ^ (8 * d) + 4111 ∧
        (q ∈ ({3, 5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) ∨ 3529 ≤ q)) ∧
      (let M := (1 + 2 ^ (8 * d)) * ∏ q ∈ T, (1 + q)
       ∀ r ∈ M.primeFactors, r = 2 ∨ r = 257 ∨ (r ∈ T ∧ ¬ r ^ 2 ∣ M))
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ∉ ({5, 11, 13, 17, 19, 23, 31, 73, 79, 89, 101, 107,
        137, 197, 199, 257, 269, 281, 347, 349, 353, 367, 449, 491} : Finset ℕ) →
    ∃ k : ℕ, ¬ test (p ^ (k + 1))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R3.H1 := by
  intro h₁ h₂
  let test := fun d : ℕ => ∃ T : Finset ℕ,
      ({5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) ⊆ T ∧
      (∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ≠ 257 ∧ q ≤ 2 ^ (8 * d) + 4111 ∧
        (q ∈ ({3, 5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) ∨ 3529 ≤ q)) ∧
      (let M := (1 + 2 ^ (8 * d)) * ∏ q ∈ T, (1 + q)
       ∀ r ∈ M.primeFactors, r = 2 ∨ r = 257 ∨ (r ∈ T ∧ ¬ r ^ 2 ∣ M))
  have powers : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ k : ℕ, ¬ test (p ^ (k + 1)) := by
    intro p hp h2
    by_cases small : p ∈ ({5, 11, 13, 17, 19, 23, 31, 73, 79, 89, 101, 107,
        137, 197, 199, 257, 269, 281, 347, 349, 353, 367, 449, 491} : Finset ℕ)
    · refine ⟨1, ?_⟩
      rintro ⟨T, base, _, ok⟩
      exact reject_square p small T (base (by simp)) ok
    exact h₂ p hp h2 small
  obtain ⟨C, hC⟩ := bounded_odd_part test h₁ powers
  refine ⟨8 * C, ?_⟩
  intro n hn hs _ _ hlo h5 h19 h7 h31 h223 _ h991 h1783 h4111 gap _ h32
  obtain ⟨m, ha, hm, ho⟩ := odd_quotient hlo h32
  have forced : ∀ q ∈ ({5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ), q ∣ n := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  rw [ha]
  exact Nat.mul_le_mul_left 8 (hC m hm ho fun _ hd =>
    test_of_divisor hn hs ha hm ho hd forced gap)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R3_H1_R2
