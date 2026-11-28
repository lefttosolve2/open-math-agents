import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2

/-!
# Complete elimination of 7 <= z < 2100 and structural reduction of z = 5 (odd exponent)

Reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H1.R1` of step
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H1` (single repeated odd prime `5 <= z < 2100`,
odd exponent `e = n.factorization z`, with the simultaneous exponent/successor sieve).

Credits:
- Parent sieve and reduction `R2`: @Mapika.
- Balance, Graham weight framework (`master_gen`, `path_bound`, `fiber_bound`, `zleaf_bound`)
  and `weight_kill`: @adammcarter.
- Elimination of the 69 surviving odd-exponent primes `7 <= z < 2100`: @sanchan and @aroth01.
- Sophie Germain odd-half-exponent congruence for `z = 5`: @leirosario97-debug and @MattGaiser.
- Computable 244-prime forced-chain sieve, `z = 1021` four-step kill, and unconditional
  Graham-weight proof of `not (3 | t)` for `z = 5`, odd `e`, `a = 2 * t >= 20`: @MrSeizy.

In `main`, we prove unconditionally:
1. Every prime `7 <= z < 2100` satisfies `padicValNat 2 n <= 20` (244 primes killed by the
   `1 + z` forced chain via the sieve hypothesis, 39 killed by mod-3 seed collisions including
   `z = 1021`, 15 killed by even `a` and odd order of `16` mod `z`, and all 16 remaining primes
   killed for `a >= 20` via Graham weights).
2. For the sole surviving prime `z = 5` (odd `e >= 41`, `a >= 20`):
   - Every divisor `d | e` satisfies `d % 6 = 1`.
   - `padicValNat 2 n = 2 * t` with `Odd t`.
   - Every divisor `d | t` satisfies `d % 8 = 1` or `d % 8 = 3` (Sophie Germain).
   - `not (3 | t)`, proved unconditionally by a zero-case-split Graham weight bound (`< 2`)
     using `13 | 2^6 + 1 | 2^a + 1` to cap `beta 7 = 16 / 13` and block `7`- and `13`-multiples.
We then split the remaining `z = 5` odd-exponent branch by `t % 8 = 1` (`H1`) vs `t % 8 = 3` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open scoped BigOperators

/-- Remaining z = 5 odd-exponent branch with padicValNat 2 n = 2 * t, t % 8 = 1, and not 3 | t. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n t : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    41 ≤ n.factorization 5 → Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n = 2 * t → 20 ≤ padicValNat 2 n → t % 8 = 1 →
    (∀ d, d ∣ t → d % 8 = 1 ∨ d % 8 = 3) → ¬ 3 ∣ t →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization 5 = d * w →
      Nat.Coprime w (1 + 5 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ (b * (1 + 5 ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 5 ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → ¬ q * q ∣ b * (1 + 5 ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

/-- Remaining z = 5 odd-exponent branch with padicValNat 2 n = 2 * t, t % 8 = 3, and not 3 | t. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n t : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    41 ≤ n.factorization 5 → Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n = 2 * t → 20 ≤ padicValNat 2 n → t % 8 = 3 →
    (∀ d, d ∣ t → d % 8 = 1 ∨ d % 8 = 3) → ¬ 3 ∣ t →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization 5 = d * w →
      Nat.Coprime w (1 + 5 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ (b * (1 + 5 ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 5 ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → ¬ q * q ∣ b * (1 + 5 ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

-- Section 0. Shared basic helpers (simple_of_unique_repeated, weight_kill, 244-prime chain sieve).

section

private theorem simple_of_unique_repeated {n z : ℕ} (hn0 : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  have hzsq : z ^ 2 ∣ n := ((hS z).mpr rfl).2.2
  refine ⟨(dvd_pow_self z (by decide : 2 ≠ 0)).trans hzsq, ?_⟩
  intro r hrm hr2 hrz
  have hp := Nat.prime_of_mem_primeFactors hrm
  have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hrm)
  have hsmall : ¬ 2 ≤ n.factorization r :=
    fun he => hrz ((hS r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
  omega

private theorem weight_kill {m e z : ℕ} {P : Finset ℕ} {L : List ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hL : L.Nodup) (hsub : ∀ x ∈ L, x ∈ P) (hw : 2 * L.prod ≤ (L.map (fun p => p + 1)).prod) :
    False := by
  have hF : L.toFinset ⊆ P := fun x hx => hsub x (List.mem_toFinset.mp hx)
  have hA : ∏ p ∈ L.toFinset, p = L.prod := by
    rw [List.prod_toFinset _ hL, List.map_id']
  have hB : ∏ p ∈ L.toFinset, (p + 1) = (L.map (fun p => p + 1)).prod := List.prod_toFinset _ hL
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  have hQ : ∏ p ∈ P \ L.toFinset, p ≤ ∏ p ∈ P \ L.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hP p hp).1.pos)
  rw [← h1] at E
  rw [← h2] at hpos E
  rw [hA] at hpos E
  rw [hB] at E
  have h3 : 2 ^ (m + 1) * z ^ e < 2 * ((2 ^ m + 1) * (1 + z ^ e)) := by
    rw [pow_succ]
    nlinarith [Nat.zero_le (2 ^ m), Nat.zero_le (z ^ e)]
  have key : 2 ^ (m + 1) * z ^ e * ((∏ p ∈ P \ L.toFinset, p) * L.prod) <
      (2 ^ m + 1) * (1 + z ^ e) * ((∏ p ∈ P \ L.toFinset, (p + 1)) * (L.map (fun p => p + 1)).prod) :=
    calc 2 ^ (m + 1) * z ^ e * ((∏ p ∈ P \ L.toFinset, p) * L.prod)
        < 2 * ((2 ^ m + 1) * (1 + z ^ e)) * ((∏ p ∈ P \ L.toFinset, p) * L.prod) :=
          Nat.mul_lt_mul_of_pos_right h3 hpos
      _ = (2 ^ m + 1) * (1 + z ^ e) * ((∏ p ∈ P \ L.toFinset, p) * (2 * L.prod)) := by ring
      _ ≤ (2 ^ m + 1) * (1 + z ^ e) * ((∏ p ∈ P \ L.toFinset, (p + 1)) * (L.map (fun p => p + 1)).prod) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hw)
  omega

private theorem reach_of_step {z p : ℕ} {F : Finset ℕ}
    (hF : ∀ x ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
      Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ z ∧ v ∣ u + 1) r x)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z)
    (hsrc : p ∣ 1 + z ∨ ∃ x ∈ F, p ∣ x + 1) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
      Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ z ∧ v ∣ u + 1) r p := by
  rcases hsrc with h0 | ⟨x, hx, hxp⟩
  · exact ⟨p, hp, hp2, hpz, h0, .refl⟩
  · obtain ⟨r, hr, hr2, hrz, hrd, hpath⟩ := hF x hx
    exact ⟨r, hr, hr2, hrz, hrd, hpath.tail ⟨hp, hp2, hpz, hxp⟩⟩

private theorem kill_len0 {z q : ℕ}
    (hchain : ∀ F : Finset ℕ,
      (∀ p ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
        Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ z ∧ v ∣ u + 1) r p) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ (1 + z) * ∏ p ∈ F, (p + 1))
    (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z) (hd : q * q ∣ 1 + z) : False := by
  exact hchain ∅ (by simp) q hq hq2 hqz (by simpa using hd)

private theorem kill_len1 {z p1 q : ℕ}
    (hchain : ∀ F : Finset ℕ,
      (∀ p ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
        Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ z ∧ v ∣ u + 1) r p) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ (1 + z) * ∏ p ∈ F, (p + 1))
    (h1 : p1.Prime ∧ p1 ≠ 2 ∧ p1 ≠ z ∧ p1 ∣ 1 + z)
    (hq : q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q * q ∣ (1 + z) * (p1 + 1)) : False := by
  refine hchain {p1} (fun p hp => ?_) q hq.1 hq.2.1 hq.2.2.1 ?_
  · rw [Finset.mem_singleton.mp hp]
    exact ⟨p1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, .refl⟩
  · simpa using hq.2.2.2

private theorem kill_len2 {z p1 p2 q : ℕ}
    (hchain : ∀ F : Finset ℕ,
      (∀ p ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
        Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ z ∧ v ∣ u + 1) r p) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ (1 + z) * ∏ p ∈ F, (p + 1))
    (h1 : p1.Prime ∧ p1 ≠ 2 ∧ p1 ≠ z ∧ p1 ∣ 1 + z)
    (h2 : p2.Prime ∧ p2 ≠ 2 ∧ p2 ≠ z ∧ p2 ≠ p1 ∧ (p2 ∣ 1 + z ∨ p2 ∣ p1 + 1))
    (hq : q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q * q ∣ (1 + z) * (p1 + 1) * (p2 + 1)) : False := by
  have hF1 : ∀ x ∈ ({p1} : Finset ℕ), ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
      Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ z ∧ v ∣ u + 1) r x := by
    intro x hx; rw [Finset.mem_singleton.mp hx]; exact ⟨p1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, .refl⟩
  have hr2 := reach_of_step hF1 h2.1 h2.2.1 h2.2.2.1 (by
    rcases h2.2.2.2.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨p1, Finset.mem_singleton_self p1, h⟩)
  refine hchain {p2, p1} (fun p hp => ?_) q hq.1 hq.2.1 hq.2.2.1 ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hr2
    · exact hF1 _ (Finset.mem_singleton_self _)
  · rw [Finset.prod_pair h2.2.2.2.1]
    have heq : (1 + z) * ((p2 + 1) * (p1 + 1)) = (1 + z) * (p1 + 1) * (p2 + 1) := by ring
    rw [heq]
    exact hq.2.2.2

private theorem kill_len3 {z p1 p2 p3 q : ℕ}
    (hchain : ∀ F : Finset ℕ,
      (∀ p ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
        Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ z ∧ v ∣ u + 1) r p) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ (1 + z) * ∏ p ∈ F, (p + 1))
    (h1 : p1.Prime ∧ p1 ≠ 2 ∧ p1 ≠ z ∧ p1 ∣ 1 + z)
    (h2 : p2.Prime ∧ p2 ≠ 2 ∧ p2 ≠ z ∧ p2 ≠ p1 ∧ (p2 ∣ 1 + z ∨ p2 ∣ p1 + 1))
    (h3 : p3.Prime ∧ p3 ≠ 2 ∧ p3 ≠ z ∧ p3 ≠ p1 ∧ p3 ≠ p2 ∧ (p3 ∣ 1 + z ∨ p3 ∣ p1 + 1 ∨ p3 ∣ p2 + 1))
    (hq : q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q * q ∣ (1 + z) * (p1 + 1) * (p2 + 1) * (p3 + 1)) : False := by
  have hF1 : ∀ x ∈ ({p1} : Finset ℕ), ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
      Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ z ∧ v ∣ u + 1) r x := by
    intro x hx; rw [Finset.mem_singleton.mp hx]; exact ⟨p1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, .refl⟩
  have hr2 := reach_of_step hF1 h2.1 h2.2.1 h2.2.2.1 (by
    rcases h2.2.2.2.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨p1, Finset.mem_singleton_self p1, h⟩)
  have hF2 : ∀ x ∈ ({p2, p1} : Finset ℕ), ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
      Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ z ∧ v ∣ u + 1) r x := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hr2
    · exact hF1 _ (Finset.mem_singleton_self _)
  have hr3 := reach_of_step hF2 h3.1 h3.2.1 h3.2.2.1 (by
    rcases h3.2.2.2.2.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨p1, by simp, h⟩
    · exact Or.inr ⟨p2, by simp, h⟩)
  refine hchain {p3, p2, p1} (fun p hp => ?_) q hq.1 hq.2.1 hq.2.2.1 ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hr3
    · exact hr2
    · exact hF1 _ (Finset.mem_singleton_self _)
  · have h3not : p3 ∉ ({p2, p1} : Finset ℕ) := by simp [h3.2.2.2.1, h3.2.2.2.2.1]
    rw [Finset.prod_insert h3not, Finset.prod_pair h2.2.2.2.1]
    have heq : (1 + z) * ((p3 + 1) * ((p2 + 1) * (p1 + 1))) =
        (1 + z) * (p1 + 1) * (p2 + 1) * (p3 + 1) := by ring
    rw [heq]
    exact hq.2.2.2

private theorem kill_len4 {z p1 p2 p3 p4 q : ℕ}
    (hchain : ∀ F : Finset ℕ,
      (∀ p ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
        Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ z ∧ v ∣ u + 1) r p) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ (1 + z) * ∏ p ∈ F, (p + 1))
    (h1 : p1.Prime ∧ p1 ≠ 2 ∧ p1 ≠ z ∧ p1 ∣ 1 + z)
    (h2 : p2.Prime ∧ p2 ≠ 2 ∧ p2 ≠ z ∧ p2 ≠ p1 ∧ (p2 ∣ 1 + z ∨ p2 ∣ p1 + 1))
    (h3 : p3.Prime ∧ p3 ≠ 2 ∧ p3 ≠ z ∧ p3 ≠ p1 ∧ p3 ≠ p2 ∧ (p3 ∣ 1 + z ∨ p3 ∣ p1 + 1 ∨ p3 ∣ p2 + 1))
    (h4 : p4.Prime ∧ p4 ≠ 2 ∧ p4 ≠ z ∧ p4 ≠ p1 ∧ p4 ≠ p2 ∧ p4 ≠ p3 ∧
      (p4 ∣ 1 + z ∨ p4 ∣ p1 + 1 ∨ p4 ∣ p2 + 1 ∨ p4 ∣ p3 + 1))
    (hq : q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q * q ∣ (1 + z) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) :
    False := by
  have hF1 : ∀ x ∈ ({p1} : Finset ℕ), ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
      Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ z ∧ v ∣ u + 1) r x := by
    intro x hx; rw [Finset.mem_singleton.mp hx]; exact ⟨p1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, .refl⟩
  have hr2 := reach_of_step hF1 h2.1 h2.2.1 h2.2.2.1 (by
    rcases h2.2.2.2.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨p1, Finset.mem_singleton_self p1, h⟩)
  have hF2 : ∀ x ∈ ({p2, p1} : Finset ℕ), ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
      Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ z ∧ v ∣ u + 1) r x := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hr2
    · exact hF1 _ (Finset.mem_singleton_self _)
  have hr3 := reach_of_step hF2 h3.1 h3.2.1 h3.2.2.1 (by
    rcases h3.2.2.2.2.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨p1, by simp, h⟩
    · exact Or.inr ⟨p2, by simp, h⟩)
  have hF3 : ∀ x ∈ ({p3, p2, p1} : Finset ℕ), ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
      Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ z ∧ v ∣ u + 1) r x := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hr3
    · exact hr2
    · exact hF1 _ (Finset.mem_singleton_self _)
  have hr4 := reach_of_step hF3 h4.1 h4.2.1 h4.2.2.1 (by
    rcases h4.2.2.2.2.2.2 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨p1, by simp, h⟩
    · exact Or.inr ⟨p2, by simp, h⟩
    · exact Or.inr ⟨p3, by simp, h⟩)
  refine hchain {p4, p3, p2, p1} (fun p hp => ?_) q hq.1 hq.2.1 hq.2.2.1 ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hr4
    · exact hr3
    · exact hr2
    · exact hF1 _ (Finset.mem_singleton_self _)
  · have h4not : p4 ∉ ({p3, p2, p1} : Finset ℕ) := by simp [h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2.1]
    have h3not : p3 ∉ ({p2, p1} : Finset ℕ) := by simp [h3.2.2.2.1, h3.2.2.2.2.1]
    rw [Finset.prod_insert h4not, Finset.prod_insert h3not, Finset.prod_pair h2.2.2.2.1]
    have heq : (1 + z) * ((p4 + 1) * ((p3 + 1) * ((p2 + 1) * (p1 + 1)))) =
        (1 + z) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by ring
    rw [heq]
    exact hq.2.2.2

private theorem prime_of_no_small_dvd {p : ℕ} (hp2 : 2 ≤ p) (hple : p ≤ 1368)
    (hnd : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < p → p % d ≠ 0) :
    p.Prime := by
  by_contra hnp
  have hd_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hd_lt : p.minFac < p := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hnp (h ▸ hd_prime))
  have hd_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : p.minFac ≤ 36 := by nlinarith
  have hd_mem : p.minFac ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
    have h2 := hd_prime.two_le
    interval_cases p.minFac <;> first | decide | norm_num at hd_prime
  exact hnd p.minFac hd_mem hd_lt (Nat.mod_eq_zero_of_dvd hd_dvd)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
private theorem sieve_244_to_70 {z : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (hz2100 : z < 2100)
    (hchain : ∀ F : Finset ℕ,
      (∀ p ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
        Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ z ∧ v ∣ u + 1) r p) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ (1 + z) * ∏ p ∈ F, (p + 1)) :
    z ∈ ({7, 11, 13, 19, 23, 31, 37, 41, 43, 47, 61, 73, 79, 83, 103, 127, 139, 151, 157, 163, 167, 191, 223, 277, 307, 311, 313, 331, 367, 383, 433, 487, 571, 601, 607, 613, 617, 619, 631, 643, 661, 733, 743, 751, 761, 823, 853, 991, 1021, 1039, 1063, 1117, 1201, 1213, 1231, 1237, 1279, 1301, 1303, 1321, 1327, 1471, 1487, 1523, 1531, 1663, 1777, 1783, 1951, 2053} : Finset ℕ) := by
  let S70L : List ℕ := [7, 11, 13, 19, 23, 31, 37, 41, 43, 47, 61, 73, 79, 83, 103, 127, 139, 151, 157, 163, 167, 191, 223, 277, 307, 311, 313, 331, 367, 383, 433, 487, 571, 601, 607, 613, 617, 619, 631, 643, 661, 733, 743, 751, 761, 823, 853, 991, 1021, 1039, 1063, 1117, 1201, 1213, 1231, 1237, 1279, 1301, 1303, 1321, 1327, 1471, 1487, 1523, 1531, 1663, 1777, 1783, 1951, 2053]
  let L0 : List (ℕ × ℕ) := [
    (17, 3), (53, 3), (71, 3), (89, 3), (97, 7), (107, 3), (149, 5), (179, 3),
    (197, 3), (199, 5), (233, 3), (241, 11), (251, 3), (269, 3), (293, 7), (337, 13),
    (349, 5), (359, 3), (431, 3), (449, 3), (467, 3), (499, 5), (503, 3), (521, 3),
    (557, 3), (577, 17), (587, 7), (593, 3), (599, 5), (647, 3), (683, 3), (701, 3),
    (719, 3), (773, 3), (809, 3), (827, 3), (863, 3), (881, 3), (953, 3), (967, 11),
    (971, 3), (1013, 13), (1049, 5), (1061, 3), (1097, 3), (1151, 3), (1187, 3), (1223, 3),
    (1249, 5), (1259, 3), (1277, 3), (1367, 3), (1399, 5), (1439, 3), (1451, 11), (1493, 3),
    (1499, 5), (1511, 3), (1549, 5), (1567, 7), (1583, 3), (1601, 3), (1619, 3), (1637, 3),
    (1693, 11), (1699, 5), (1709, 3), (1733, 17), (1861, 7), (1871, 3), (1889, 3), (1907, 3),
    (1949, 5), (1979, 3), (1997, 3), (1999, 5), (2027, 13), (2069, 3), (2087, 3), (2099, 5)
  ]
  let L1 : List (ℕ × ℕ × ℕ) := [
    (29, 5, 3), (59, 5, 3), (67, 17, 3), (101, 17, 3), (131, 11, 3), (137, 23, 3),
    (173, 29, 3), (181, 13, 7), (193, 97, 7), (211, 53, 3), (239, 5, 3), (263, 11, 3),
    (271, 17, 3), (281, 47, 3), (283, 71, 3), (317, 53, 3), (347, 29, 3), (353, 59, 3),
    (373, 17, 3), (379, 19, 5), (389, 5, 3), (397, 199, 5), (419, 5, 3), (461, 11, 3),
    (479, 5, 3), (491, 41, 3), (509, 5, 3), (563, 47, 3), (569, 5, 3), (641, 107, 3),
    (659, 5, 3), (673, 337, 13), (677, 113, 3), (709, 71, 3), (727, 13, 7), (787, 197, 3),
    (821, 137, 3), (839, 5, 3), (857, 11, 3), (883, 17, 3), (929, 5, 3), (983, 41, 3),
    (997, 499, 5), (1019, 5, 3), (1069, 107, 3), (1087, 17, 3), (1091, 13, 7), (1103, 23, 3),
    (1109, 5, 3), (1153, 577, 17), (1163, 97, 7), (1171, 293, 7), (1181, 197, 3), (1193, 199, 5),
    (1217, 29, 3), (1229, 5, 3), (1283, 107, 3), (1289, 5, 3), (1291, 17, 3), (1319, 5, 3),
    (1361, 227, 3), (1409, 5, 3), (1423, 89, 3), (1427, 17, 3), (1433, 239, 3), (1483, 53, 3),
    (1559, 5, 3), (1571, 131, 3), (1579, 79, 5), (1597, 17, 3), (1613, 269, 3), (1721, 41, 3),
    (1723, 431, 3), (1787, 149, 3), (1789, 179, 3), (1801, 17, 3), (1847, 11, 3), (1867, 467, 3),
    (1901, 317, 3), (1913, 11, 3), (1931, 23, 3), (1933, 967, 11), (1973, 47, 3), (1987, 71, 3),
    (2003, 167, 3), (2011, 503, 3), (2039, 5, 3), (2081, 347, 3), (2083, 521, 3)
  ]
  let L2 : List (ℕ × ℕ × ℕ × ℕ) := [
    (109, 5, 11, 3), (113, 19, 5, 3), (227, 19, 5, 3), (229, 5, 23, 3), (257, 43, 11, 3),
    (401, 67, 17, 3), (409, 5, 41, 3), (421, 211, 53, 3), (439, 5, 11, 3), (463, 29, 5, 3),
    (523, 131, 11, 3), (541, 271, 17, 3), (547, 137, 23, 3), (653, 109, 5, 3), (691, 173, 29, 3),
    (739, 37, 19, 5), (757, 379, 19, 5), (769, 5, 11, 3), (797, 19, 5, 3), (811, 29, 5, 3),
    (829, 5, 83, 3), (911, 19, 5, 3), (919, 5, 23, 3), (937, 67, 17, 3), (947, 79, 5, 3),
    (977, 163, 41, 3), (1009, 5, 101, 3), (1031, 43, 11, 3), (1033, 11, 47, 3), (1051, 263, 11, 3),
    (1123, 281, 47, 3), (1129, 5, 113, 3), (1297, 11, 59, 3), (1307, 109, 5, 3), (1373, 229, 5, 3),
    (1429, 5, 11, 3), (1447, 181, 13, 7), (1453, 727, 13, 7), (1481, 19, 5, 3), (1489, 5, 149, 3),
    (1543, 193, 97, 7), (1607, 67, 17, 3), (1609, 5, 23, 3), (1667, 139, 5, 3), (1669, 5, 167, 3),
    (1697, 283, 71, 3), (1741, 67, 17, 3), (1759, 5, 11, 3), (1823, 19, 5, 3), (1879, 5, 47, 3),
    (1993, 997, 499, 5), (2029, 5, 29, 3), (2063, 43, 11, 3), (2089, 5, 11, 3)
  ]
  let L3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (443, 37, 19, 5, 3), (457, 229, 5, 23, 3), (859, 5, 43, 11, 3), (877, 439, 5, 11, 3),
    (887, 37, 19, 5, 3), (907, 227, 19, 5, 3), (941, 157, 79, 5, 3), (1093, 547, 137, 23, 3),
    (1381, 691, 173, 29, 3), (1459, 73, 37, 19, 5), (1553, 37, 19, 5, 3), (1621, 811, 29, 5, 3),
    (1657, 829, 5, 83, 3), (1747, 23, 19, 5, 3), (1811, 151, 19, 5, 3), (1831, 229, 5, 23, 3),
    (1873, 937, 67, 17, 3), (2017, 1009, 5, 101, 3)
  ]
  let L4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (1627, 11, 37, 19, 5, 3), (1753, 877, 439, 5, 11, 3), (1877, 313, 157, 79, 5, 3)
  ]
  have hcov : ∀ w ∈ List.range 2100, 7 ≤ w →
      (∃ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), d < w ∧ w % d = 0) ∨
      w ∈ S70L ∨ w ∈ L0.map Prod.fst ∨ w ∈ L1.map Prod.fst ∨ w ∈ L2.map Prod.fst ∨
      w ∈ L3.map Prod.fst ∨ w ∈ L4.map Prod.fst := by decide +kernel
  have hchk : ∀ p : ℕ, (3 ≤ p ∧ p ≤ 1368 ∧
      ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < p → p % d ≠ 0) →
      p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨prime_of_no_small_dvd (by omega) hp.2.1 hp.2.2, by omega⟩
  have hV0 : ∀ t ∈ L0,
      (3 ≤ t.2 ∧ t.2 ≤ 1368 ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < t.2 → t.2 % d ≠ 0) ∧
      t.2 ≠ t.1 ∧ (1 + t.1) % (t.2 * t.2) = 0 := by decide +kernel
  have hV1 : ∀ t ∈ L1,
      (3 ≤ t.2.1 ∧ t.2.1 ≤ 1368 ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < t.2.1 → t.2.1 % d ≠ 0) ∧
      t.2.1 ≠ t.1 ∧ (1 + t.1) % t.2.1 = 0 ∧
      (3 ≤ t.2.2 ∧ t.2.2 ≤ 1368 ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < t.2.2 → t.2.2 % d ≠ 0) ∧
      t.2.2 ≠ t.1 ∧ ((1 + t.1) * (t.2.1 + 1)) % (t.2.2 * t.2.2) = 0 := by decide +kernel
  have hV2 : ∀ t ∈ L2,
      (3 ≤ t.2.1 ∧ t.2.1 ≤ 1368 ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < t.2.1 → t.2.1 % d ≠ 0) ∧
      t.2.1 ≠ t.1 ∧ (1 + t.1) % t.2.1 = 0 ∧
      (3 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 1368 ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < t.2.2.1 → t.2.2.1 % d ≠ 0) ∧
      t.2.2.1 ≠ t.1 ∧ t.2.2.1 ≠ t.2.1 ∧ ((1 + t.1) % t.2.2.1 = 0 ∨ (t.2.1 + 1) % t.2.2.1 = 0) ∧
      (3 ≤ t.2.2.2 ∧ t.2.2.2 ≤ 1368 ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < t.2.2.2 → t.2.2.2 % d ≠ 0) ∧
      t.2.2.2 ≠ t.1 ∧ ((1 + t.1) * (t.2.1 + 1) * (t.2.2.1 + 1)) % (t.2.2.2 * t.2.2.2) = 0 := by decide +kernel
  have hV3 : ∀ t ∈ L3,
      (3 ≤ t.2.1 ∧ t.2.1 ≤ 1368 ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < t.2.1 → t.2.1 % d ≠ 0) ∧
      t.2.1 ≠ t.1 ∧ (1 + t.1) % t.2.1 = 0 ∧
      (3 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 1368 ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < t.2.2.1 → t.2.2.1 % d ≠ 0) ∧
      t.2.2.1 ≠ t.1 ∧ t.2.2.1 ≠ t.2.1 ∧ ((1 + t.1) % t.2.2.1 = 0 ∨ (t.2.1 + 1) % t.2.2.1 = 0) ∧
      (3 ≤ t.2.2.2.1 ∧ t.2.2.2.1 ≤ 1368 ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < t.2.2.2.1 → t.2.2.2.1 % d ≠ 0) ∧
      t.2.2.2.1 ≠ t.1 ∧ t.2.2.2.1 ≠ t.2.1 ∧ t.2.2.2.1 ≠ t.2.2.1 ∧
      ((1 + t.1) % t.2.2.2.1 = 0 ∨ (t.2.1 + 1) % t.2.2.2.1 = 0 ∨ (t.2.2.1 + 1) % t.2.2.2.1 = 0) ∧
      (3 ≤ t.2.2.2.2 ∧ t.2.2.2.2 ≤ 1368 ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < t.2.2.2.2 → t.2.2.2.2 % d ≠ 0) ∧
      t.2.2.2.2 ≠ t.1 ∧
      ((1 + t.1) * (t.2.1 + 1) * (t.2.2.1 + 1) * (t.2.2.2.1 + 1)) % (t.2.2.2.2 * t.2.2.2.2) = 0 := by decide +kernel
  have hV4 : ∀ t ∈ L4,
      (3 ≤ t.2.1 ∧ t.2.1 ≤ 1368 ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < t.2.1 → t.2.1 % d ≠ 0) ∧
      t.2.1 ≠ t.1 ∧ (1 + t.1) % t.2.1 = 0 ∧
      (3 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 1368 ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < t.2.2.1 → t.2.2.1 % d ≠ 0) ∧
      t.2.2.1 ≠ t.1 ∧ t.2.2.1 ≠ t.2.1 ∧ ((1 + t.1) % t.2.2.1 = 0 ∨ (t.2.1 + 1) % t.2.2.1 = 0) ∧
      (3 ≤ t.2.2.2.1 ∧ t.2.2.2.1 ≤ 1368 ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < t.2.2.2.1 → t.2.2.2.1 % d ≠ 0) ∧
      t.2.2.2.1 ≠ t.1 ∧ t.2.2.2.1 ≠ t.2.1 ∧ t.2.2.2.1 ≠ t.2.2.1 ∧
      ((1 + t.1) % t.2.2.2.1 = 0 ∨ (t.2.1 + 1) % t.2.2.2.1 = 0 ∨ (t.2.2.1 + 1) % t.2.2.2.1 = 0) ∧
      (3 ≤ t.2.2.2.2.1 ∧ t.2.2.2.2.1 ≤ 1368 ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < t.2.2.2.2.1 → t.2.2.2.2.1 % d ≠ 0) ∧
      t.2.2.2.2.1 ≠ t.1 ∧ t.2.2.2.2.1 ≠ t.2.1 ∧ t.2.2.2.2.1 ≠ t.2.2.1 ∧ t.2.2.2.2.1 ≠ t.2.2.2.1 ∧
      ((1 + t.1) % t.2.2.2.2.1 = 0 ∨ (t.2.1 + 1) % t.2.2.2.2.1 = 0 ∨ (t.2.2.1 + 1) % t.2.2.2.2.1 = 0 ∨
        (t.2.2.2.1 + 1) % t.2.2.2.2.1 = 0) ∧
      (3 ≤ t.2.2.2.2.2 ∧ t.2.2.2.2.2 ≤ 1368 ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d < t.2.2.2.2.2 → t.2.2.2.2.2 % d ≠ 0) ∧
      t.2.2.2.2.2 ≠ t.1 ∧
      ((1 + t.1) * (t.2.1 + 1) * (t.2.2.1 + 1) * (t.2.2.2.1 + 1) * (t.2.2.2.2.1 + 1)) %
        (t.2.2.2.2.2 * t.2.2.2.2.2) = 0 := by decide +kernel
  rcases hcov z (List.mem_range.mpr hz2100) hz7 with ⟨d, hdmem, hdlt, hdmod⟩ | hmem | h0 | h1 | h2 | h3 | h4
  · exfalso
    have hd2 : 2 ≤ d := by
      have : ∀ x ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), 2 ≤ x := by decide
      exact this d hdmem
    rcases (Nat.dvd_prime hz).mp (Nat.dvd_of_mod_eq_zero hdmod) with h1 | hdz <;> omega
  · have : ∀ x ∈ S70L, x ∈ ({7, 11, 13, 19, 23, 31, 37, 41, 43, 47, 61, 73, 79, 83, 103, 127, 139, 151, 157, 163, 167, 191, 223, 277, 307, 311, 313, 331, 367, 383, 433, 487, 571, 601, 607, 613, 617, 619, 631, 643, 661, 733, 743, 751, 761, 823, 853, 991, 1021, 1039, 1063, 1117, 1201, 1213, 1231, 1237, 1279, 1301, 1303, 1321, 1327, 1471, 1487, 1523, 1531, 1663, 1777, 1783, 1951, 2053} : Finset ℕ) := by decide
    exact this z hmem
  · exfalso
    obtain ⟨⟨w, q⟩, ht, rfl⟩ := List.mem_map.mp h0
    obtain ⟨hqC, hqz, hd⟩ := hV0 (w, q) ht
    obtain ⟨hq, hq2⟩ := hchk q hqC
    exact kill_len0 hchain hq hq2 hqz (Nat.dvd_of_mod_eq_zero hd)
  · exfalso
    obtain ⟨⟨w, p1, q⟩, ht, rfl⟩ := List.mem_map.mp h1
    obtain ⟨hp1C, hp1z, hd1, hqC, hqz, hdq⟩ := hV1 (w, p1, q) ht
    obtain ⟨hp1, hp12⟩ := hchk p1 hp1C
    obtain ⟨hq, hq2⟩ := hchk q hqC
    exact kill_len1 hchain ⟨hp1, hp12, hp1z, Nat.dvd_of_mod_eq_zero hd1⟩
      ⟨hq, hq2, hqz, Nat.dvd_of_mod_eq_zero hdq⟩
  · exfalso
    obtain ⟨⟨w, p1, p2, q⟩, ht, rfl⟩ := List.mem_map.mp h2
    obtain ⟨hp1C, hp1z, hd1, hp2C, hp2z, hp21, hd2, hqC, hqz, hdq⟩ := hV2 (w, p1, p2, q) ht
    obtain ⟨hp1, hp12⟩ := hchk p1 hp1C
    obtain ⟨hp2, hp22⟩ := hchk p2 hp2C
    obtain ⟨hq, hq2⟩ := hchk q hqC
    exact kill_len2 hchain ⟨hp1, hp12, hp1z, Nat.dvd_of_mod_eq_zero hd1⟩
      ⟨hp2, hp22, hp2z, hp21, hd2.imp Nat.dvd_of_mod_eq_zero Nat.dvd_of_mod_eq_zero⟩
      ⟨hq, hq2, hqz, Nat.dvd_of_mod_eq_zero hdq⟩
  · exfalso
    obtain ⟨⟨w, p1, p2, p3, q⟩, ht, rfl⟩ := List.mem_map.mp h3
    obtain ⟨hp1C, hp1z, hd1, hp2C, hp2z, hp21, hd2, hp3C, hp3z, hp31, hp32, hd3, hqC, hqz, hdq⟩ :=
      hV3 (w, p1, p2, p3, q) ht
    obtain ⟨hp1, hp12⟩ := hchk p1 hp1C
    obtain ⟨hp2, hp22⟩ := hchk p2 hp2C
    obtain ⟨hp3, hp32'⟩ := hchk p3 hp3C
    obtain ⟨hq, hq2⟩ := hchk q hqC
    exact kill_len3 hchain ⟨hp1, hp12, hp1z, Nat.dvd_of_mod_eq_zero hd1⟩
      ⟨hp2, hp22, hp2z, hp21, hd2.imp Nat.dvd_of_mod_eq_zero Nat.dvd_of_mod_eq_zero⟩
      ⟨hp3, hp32', hp3z, hp31, hp32,
        hd3.imp Nat.dvd_of_mod_eq_zero (fun h => h.imp Nat.dvd_of_mod_eq_zero Nat.dvd_of_mod_eq_zero)⟩
      ⟨hq, hq2, hqz, Nat.dvd_of_mod_eq_zero hdq⟩
  · exfalso
    obtain ⟨⟨w, p1, p2, p3, p4, q⟩, ht, rfl⟩ := List.mem_map.mp h4
    obtain ⟨hp1C, hp1z, hd1, hp2C, hp2z, hp21, hd2, hp3C, hp3z, hp31, hp32, hd3,
      hp4C, hp4z, hp41, hp42, hp43, hd4, hqC, hqz, hdq⟩ := hV4 (w, p1, p2, p3, p4, q) ht
    obtain ⟨hp1, hp12⟩ := hchk p1 hp1C
    obtain ⟨hp2, hp22⟩ := hchk p2 hp2C
    obtain ⟨hp3, hp32'⟩ := hchk p3 hp3C
    obtain ⟨hp4, hp42'⟩ := hchk p4 hp4C
    obtain ⟨hq, hq2⟩ := hchk q hqC
    exact kill_len4 hchain ⟨hp1, hp12, hp1z, Nat.dvd_of_mod_eq_zero hd1⟩
      ⟨hp2, hp22, hp2z, hp21, hd2.imp Nat.dvd_of_mod_eq_zero Nat.dvd_of_mod_eq_zero⟩
      ⟨hp3, hp32', hp3z, hp31, hp32,
        hd3.imp Nat.dvd_of_mod_eq_zero (fun h => h.imp Nat.dvd_of_mod_eq_zero Nat.dvd_of_mod_eq_zero)⟩
      ⟨hp4, hp42', hp4z, hp41, hp42, hp43,
        hd4.imp Nat.dvd_of_mod_eq_zero (fun h => h.imp Nat.dvd_of_mod_eq_zero
          (fun h' => h'.imp Nat.dvd_of_mod_eq_zero Nat.dvd_of_mod_eq_zero))⟩
      ⟨hq, hq2, hqz, Nat.dvd_of_mod_eq_zero hdq⟩

-- Section 1. Mod-3, Fermat/order-of-16, and forced-chain kills (53 of 69 primes).

private theorem two_pow_mod_three_even {m : ℕ} (hm : m % 2 = 0) : (2 ^ m + 1) % 3 = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  rw [pow_mul]
  have h4 : ∀ t : ℕ, (2 ^ 2) ^ t % 3 = 1 := fun t => by
    induction t with
    | zero => norm_num
    | succ t ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  have := h4 k
  omega

private theorem not_dvd_two_pow_four_mul {p t k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ht : Odd t) (h16 : (16 : ZMod p) ^ t = 1) : ¬ p ∣ 2 ^ (4 * k) + 1 := by
  intro hd
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ((2 ^ (4 * k) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have h16k : (16 : ZMod p) ^ k = -1 := by
    push_cast at h1
    have hpow : (2 : ZMod p) ^ (4 * k) = (16 : ZMod p) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hpow] at h1
    linear_combination h1
  have hneg : (-1 : ZMod p) ^ t = 1 := by
    rw [← h16k, ← pow_mul, mul_comm, pow_mul, h16, one_pow]
  rw [ht.neg_one_pow] at hneg
  have h2z : (2 : ZMod p) = 0 := by linear_combination -hneg
  have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)

private theorem pow16_odd_of_mod4_eq3 {z : ℕ} (hz : z.Prime) (hz4 : z % 4 = 3) :
    ∃ t : ℕ, Odd t ∧ (16 : ZMod z) ^ t = 1 := by
  have : Fact z.Prime := ⟨hz⟩
  have hz2 : z ≠ 2 := by omega
  have h2ne : (2 : ZMod z) ≠ 0 := by
    intro h0
    have h2d : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h0)
    exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp h2d)
  have hflt : (2 : ZMod z) ^ (z - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  refine ⟨(z - 1) / 2, ⟨(z - 3) / 4, by omega⟩, ?_⟩
  have h16 : (16 : ZMod z) = (2 : ZMod z) ^ 4 := by norm_num
  have hexp : 4 * ((z - 1) / 2) = (z - 1) * 2 := by omega
  rw [h16, ← pow_mul, hexp, pow_mul, hflt, one_pow]

private theorem dvd_one_add_pow_of_odd {z e : ℕ} (he : Odd e) : z + 1 ∣ 1 + z ^ e := by
  obtain ⟨Q, hQ, -⟩ := exists_quot_mod (z := z) he
  exact ⟨Q, hQ⟩

private theorem kill_z_mod3_2 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (hz7 : 7 ≤ z) (hz3 : z % 3 = 2) (hm0 : m ≠ 0) (hm_even : Even m) (he : Odd e)
    (h16 : ∃ t : ℕ, Odd t ∧ (16 : ZMod z) ^ t = 1)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p) :
    False := by
  have hK := prime_dvd_prime_pow (e := e) hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, S2, -, -, -, -, -, S8⟩ := facts hP hK E
  have h3z : 3 ∣ 1 + z ^ e := Dvd.dvd.trans (by omega : 3 ∣ z + 1) (dvd_one_add_pow_of_odd he)
  have hm2 : m % 2 = 0 := Nat.even_iff.mp hm_even
  have hcases : m % 4 = 2 ∨ m % 4 = 0 := by omega
  rcases hcases with hm24 | hm04
  · have h5P : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by omega)) (five_dvd_two_pow_add_one hm24)
    exact S8 3 Nat.prime_three (by norm_num) (hnz (by omega)) h3z 5 h5P (by norm_num)
  · obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
    obtain ⟨c, hcp, hcd, hc3⟩ := exists_prime_mod3 (2 ^ (4 * k) + 1) (two_pow_mod_three_even hm2)
    have hc2 : c ≠ 2 := by
      rintro rfl
      have h2m : 2 ∣ 2 ^ (4 * k) := dvd_pow_self 2 hm0
      have : 2 ∣ 1 := (Nat.dvd_add_right h2m).mp hcd
      omega
    obtain ⟨t, ht, h16t⟩ := h16
    have hcz : c ≠ z := fun heq => not_dvd_two_pow_four_mul hz (by omega) ht h16t (heq ▸ hcd)
    have hcP : c ∈ P := S2 c hcp hc2 (hnz hcz) hcd
    exact S8 3 Nat.prime_three (by norm_num) (hnz (by omega)) h3z c hcP (by omega)

private theorem kill_consumed_mod3_any {m e z q : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (hz : z.Prime) (hz3 : z % 3 = 1) (hm0 : m ≠ 0)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ x ∈ P, (x + 1) = 2 ^ (m + 1) * z ^ e * ∏ x ∈ P, x)
    (hqP : q ∈ P) (hq3 : 3 ∣ q + 1)
    (hsrc : q ∣ 1 + z ^ e ∨ ∃ p ∈ P, q ∣ p + 1) : False := by
  have hK := prime_dvd_prime_pow (e := e) hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, S2, S3, S4, -, -, -, -⟩ := facts hP hK E
  rcases Nat.even_or_odd m with hm | hm
  · have hm2 : m % 2 = 0 := Nat.even_iff.mp hm
    obtain ⟨c, hcp, hcd, hc3⟩ := exists_prime_mod3 (2 ^ m + 1) (two_pow_mod_three_even hm2)
    have hc2 : c ≠ 2 := by
      rintro rfl
      have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 hm0
      have : 2 ∣ 1 := (Nat.dvd_add_right h2m).mp hcd
      omega
    have hcz : c ≠ z := by omega
    have hcP : c ∈ P := S2 c hcp hc2 (hnz hcz) hcd
    have hcq : c = q := S3 3 Nat.prime_three (by norm_num) (hnz (by omega)) c hcP q hqP (by omega) hq3
    rw [hcq] at hcd hcp hc2 hcz
    rcases hsrc with hqK | ⟨p, hpP, hqp⟩
    · exact S_sq hP hK E hcp hc2 (hnz hcz) ((mul_dvd_mul hcd hqK).mul_right _)
    · exact S4 q hcp hc2 (hnz hcz) hcd p hpP hqp
  · have h3m : 3 ∣ 2 ^ m + 1 := three_dvd_two_pow_add_one (Nat.odd_iff.mp hm)
    exact S4 3 Nat.prime_three (by norm_num) (hnz (by omega)) h3m q hqP hq3

private theorem kill_c1 {m e z q : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (hz : z.Prime) (hz3 : z % 3 = 1) (hm0 : m ≠ 0) (he : Odd e)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ x ∈ P, (x + 1) = 2 ^ (m + 1) * z ^ e * ∏ x ∈ P, x)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z) (hq3 : 3 ∣ q + 1) (hd : q ∣ z + 1) : False := by
  have hK := prime_dvd_prime_pow (e := e) hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, -, -, -, -, -, S7, -⟩ := facts hP hK E
  have hqK : q ∣ 1 + z ^ e := hd.trans (dvd_one_add_pow_of_odd he)
  exact kill_consumed_mod3_any hP hz hz3 hm0 E (S7 q hq hq2 (hnz hqz) hqK) hq3 (Or.inl hqK)

private theorem kill_c2 {m e z p1 q : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (hz : z.Prime) (hz3 : z % 3 = 1) (hm0 : m ≠ 0) (he : Odd e)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ x ∈ P, (x + 1) = 2 ^ (m + 1) * z ^ e * ∏ x ∈ P, x)
    (hp1 : p1.Prime) (hp12 : p1 ≠ 2) (hp1z : p1 ≠ z) (hd1 : p1 ∣ z + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z) (hq3 : 3 ∣ q + 1) (hd2 : q ∣ p1 + 1) : False := by
  have hK := prime_dvd_prime_pow (e := e) hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, -, -, -, -, S7, -⟩ := facts hP hK E
  have hp1P : p1 ∈ P := S7 p1 hp1 hp12 (hnz hp1z) (hd1.trans (dvd_one_add_pow_of_odd he))
  have hqP : q ∈ P := S1 q hq hq2 (hnz hqz) p1 hp1P hd2
  exact kill_consumed_mod3_any hP hz hz3 hm0 E hqP hq3 (Or.inr ⟨p1, hp1P, hd2⟩)

private theorem kill_c3 {m e z p1 p2 q : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (hz : z.Prime) (hz3 : z % 3 = 1) (hm0 : m ≠ 0) (he : Odd e)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ x ∈ P, (x + 1) = 2 ^ (m + 1) * z ^ e * ∏ x ∈ P, x)
    (hp1 : p1.Prime) (hp12 : p1 ≠ 2) (hp1z : p1 ≠ z) (hd1 : p1 ∣ z + 1)
    (hp2 : p2.Prime) (hp22 : p2 ≠ 2) (hp2z : p2 ≠ z) (hd2 : p2 ∣ p1 + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z) (hq3 : 3 ∣ q + 1) (hd3 : q ∣ p2 + 1) : False := by
  have hK := prime_dvd_prime_pow (e := e) hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, -, -, -, -, S7, -⟩ := facts hP hK E
  have hp1P : p1 ∈ P := S7 p1 hp1 hp12 (hnz hp1z) (hd1.trans (dvd_one_add_pow_of_odd he))
  have hp2P : p2 ∈ P := S1 p2 hp2 hp22 (hnz hp2z) p1 hp1P hd2
  have hqP : q ∈ P := S1 q hq hq2 (hnz hqz) p2 hp2P hd3
  exact kill_consumed_mod3_any hP hz hz3 hm0 E hqP hq3 (Or.inr ⟨p2, hp2P, hd3⟩)

-- Section 2. Generic z-leaf bounds, Graham wrapper, and 4 | m / odd m prime lower bound.

private theorem exists_p0_ge_41 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (hz3 : z % 3 = 1) (hm0 : m ≠ 0)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 0) :
    ∃ p0 ∈ P, p0 ∣ 2 ^ m + 1 ∧ p0 % 3 = 2 ∧ 41 ≤ p0 := by
  have hK := prime_dvd_prime_pow (e := e) hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, S2, -, -, -, S6, -, -⟩ := facts hP hK E
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
  obtain ⟨p0, hp0p, hp0d, hp03⟩ := exists_prime_mod3 (2 ^ (4 * k) + 1) (two_pow_mod_three_even (by omega))
  have hp02 : p0 ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ (4 * k) := dvd_pow_self 2 hm0
    have : 2 ∣ 1 := (Nat.dvd_add_right this).mp hp0d
    omega
  have hp0z : p0 ≠ z := by omega
  have hp0P : p0 ∈ P := S2 p0 hp0p hp02 (hnz hp0z) hp0d
  refine ⟨p0, hp0P, hp0d, hp03, ?_⟩
  by_contra hlt
  push Not at hlt
  have h5 : p0 ≠ 5 := fun h => not_dvd_two_pow_four_mul (k := k) (p := 5) (t := 1)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by decide) (h ▸ hp0d)
  have h11 : p0 ≠ 11 := fun h => not_dvd_two_pow_four_mul (k := k) (p := 11) (t := 5)
    (by norm_num) (by norm_num) ⟨2, by norm_num⟩ (by decide) (h ▸ hp0d)
  have h17 : p0 ≠ 17 := by
    rintro rfl
    exact S6 3 Nat.prime_three (by norm_num) (hnz (by omega)) 17 hp0P (by norm_num)
  have h23 : p0 ≠ 23 := fun h => not_dvd_two_pow_four_mul (k := k) (p := 23) (t := 11)
    (by norm_num) (by norm_num) ⟨5, by norm_num⟩ (by decide) (h ▸ hp0d)
  have h29 : p0 ≠ 29 := fun h => not_dvd_two_pow_four_mul (k := k) (p := 29) (t := 7)
    (by norm_num) (by norm_num) ⟨3, by norm_num⟩ (by decide) (h ▸ hp0d)
  interval_cases p0 <;>
    first | exact h5 rfl | exact h11 rfl | exact h17 rfl | exact h23 rfl | exact h29 rfl
          | omega | norm_num at hp0p

private theorem odd_pow_mod2 {z : ℕ} (hz : z % 2 = 1) : ∀ t : ℕ, (z ^ t) % 2 = 1 := fun t => by
  induction t with
  | zero => norm_num
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih, hz]

private theorem leaf_decomp {z q : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hzd : z ∣ q + 1) (huniq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z) :
    ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := by
  obtain ⟨k, j, heq⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega) huniq
  have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hzodd := Nat.odd_iff.mp (hz.odd_of_ne_two hz2)
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, one_mul] at heq
    have := odd_pow_mod2 hzodd j
    omega
  have hj1 : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, mul_one] at heq
    have hzd2 : z ∣ 2 ^ k := heq ▸ hzd
    exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hzd2))
  exact ⟨k, j, hk1, hj1, heq⟩

private theorem zleaf_k6_bound {z : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (S : Finset ℕ)
    (hS : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ S)
    {L : Finset ℕ} {β : ℕ → ℚ}
    (hLp : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hLz : ∀ q ∈ L, z ∣ q + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hS1 : ∀ q ∈ S, 1 ≤ β q) :
    ∏ q ∈ L, β q ≤ (∏ q ∈ S, β q) * (((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2)) *
      ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)) := by
  have hz2 : z ≠ 2 := by omega
  have hkj : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j :=
    fun q hq => leaf_decomp hz hz2 (hLp q hq).1 (hLp q hq).2 (hLz q hq).1 (hLz q hq).2
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ¬ z ^ 2 ∣ q + 1)]
  have hpart2 : ∏ q ∈ L.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1), β q ≤
      (z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3) := by
    have hB : ∏ q ∈ L.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le)
        (fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).2)
    refine hB.trans (zleaf_bound (z := z) (by omega) 2 (by norm_num) _ (fun q hq => ?_))
    obtain ⟨hqL, hdiv⟩ := Finset.mem_filter.mp hq
    push Not at hdiv
    obtain ⟨k, j, hk1, hj1, heq⟩ := hkj q hqL
    refine ⟨k, j, hk1, ?_, heq⟩
    by_contra hjlt
    have hj : j = 1 := by omega
    rw [heq, hj, pow_one] at hdiv
    have hz2k : z ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right hz.pos (by simpa [sq] using hdiv)
    exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hz2k))
  have hpart1 : ∏ q ∈ L.filter (fun q => ¬ z ^ 2 ∣ q + 1), β q ≤
      (∏ q ∈ S, β q) * (((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not _ (fun q => q ∈ S)]
    have hsmall : ∏ q ∈ (L.filter (fun q => ¬ z ^ 2 ∣ q + 1)).filter (fun q => q ∈ S), β q ≤
        ∏ q ∈ S, β q := by
      have hsub : (L.filter (fun q => ¬ z ^ 2 ∣ q + 1)).filter (fun q => q ∈ S) ⊆ S :=
        fun q hq => (Finset.mem_filter.mp hq).2
      exact Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
        (fun q hq _ => hS1 q hq)
    have hgt : ∏ q ∈ (L.filter (fun q => ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ q ∈ S), β q ≤
        ((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2) := by
      have hB : ∏ q ∈ (L.filter (fun q => ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ q ∈ S), β q ≤
          ∏ q ∈ (L.filter (fun q => ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ q ∈ S),
            (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        Finset.prod_le_prod
          (fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
          (fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2)
      refine hB.trans (fiber_bound (u := 64 * z) (by omega) _ (fun q hq => ?_))
      obtain ⟨hq1, hnotS⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hndiv⟩ := Finset.mem_filter.mp hq1
      obtain ⟨k, j, hk1, hj1, heq⟩ := hkj q hqL
      have hj : j = 1 := by
        by_contra hne1
        apply hndiv
        rw [heq]
        exact dvd_mul_of_dvd_right (pow_dvd_pow z (by omega : 2 ≤ j)) _
      rw [hj, pow_one] at heq
      have hk7 : 7 ≤ k := by
        by_contra hklt
        have hqeq : q = 2 ^ k * z - 1 := by omega
        have hmem := hS k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩) (hqeq ▸ (hLp q hqL).1)
        exact hnotS (hqeq.symm ▸ hmem)
      refine ⟨k - 6, by omega, ?_⟩
      have hk_eq : (k - 6) + 6 = k := by omega
      have heq' : q + 1 = 2 ^ ((k - 6) + 6) * z := by rwa [hk_eq]
      rw [heq', pow_add]
      ring
    exact mul_le_mul hsmall hgt
      (Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
      (Finset.prod_nonneg fun q hq => le_trans zero_le_one (hS1 q hq))
  have hSpos : (0 : ℚ) ≤ ∏ q ∈ S, β q := Finset.prod_nonneg fun q hq => le_trans zero_le_one (hS1 q hq)
  have h64pos : (0 : ℚ) ≤ ((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2) := by
    have : (7 : ℚ) ≤ z := by exact_mod_cast hz7
    push_cast; exact div_nonneg (by nlinarith) (by nlinarith)
  exact mul_le_mul hpart1 hpart2
    (Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le)
    (mul_nonneg hSpos h64pos)

private theorem zleaf_k6_j2_bound {z : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (S1 S2 : Finset ℕ)
    (hS1 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ S1)
    (hS2 : ∀ k ∈ Finset.Icc 1 4, (2 ^ k * z ^ 2 - 1).Prime → 2 ^ k * z ^ 2 - 1 ∈ S2)
    {L : Finset ℕ} {β : ℕ → ℚ}
    (hLp : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hLz : ∀ q ∈ L, z ∣ q + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hS1_1 : ∀ q ∈ S1, 1 ≤ β q) (hS2_1 : ∀ q ∈ S2, 1 ≤ β q) :
    ∏ q ∈ L, β q ≤ ((∏ q ∈ S1, β q) * (((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2))) *
      (((∏ q ∈ S2, β q) * (((16 * z ^ 2 : ℕ) : ℚ) / ((16 * z ^ 2 : ℕ) - 2))) *
        ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3))) := by
  have hz2 : z ≠ 2 := by omega
  have hkj : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j :=
    fun q hq => leaf_decomp hz hz2 (hLp q hq).1 (hLp q hq).2 (hLz q hq).1 (hLz q hq).2
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ¬ z ^ 2 ∣ q + 1)]
  have hpart1 : ∏ q ∈ L.filter (fun q => ¬ z ^ 2 ∣ q + 1), β q ≤
      (∏ q ∈ S1, β q) * (((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not _ (fun q => q ∈ S1)]
    have hsmall : ∏ q ∈ (L.filter (fun q => ¬ z ^ 2 ∣ q + 1)).filter (fun q => q ∈ S1), β q ≤
        ∏ q ∈ S1, β q :=
      Finset.prod_le_prod_of_subset_of_one_le (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
        (fun q hq _ => hS1_1 q hq)
    have hgt : ∏ q ∈ (L.filter (fun q => ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ q ∈ S1), β q ≤
        ((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2) := by
      have hB : ∏ q ∈ (L.filter (fun q => ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ q ∈ S1), β q ≤
          ∏ q ∈ (L.filter (fun q => ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ q ∈ S1),
            (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        Finset.prod_le_prod
          (fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
          (fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2)
      refine hB.trans (fiber_bound (u := 64 * z) (by omega) _ (fun q hq => ?_))
      obtain ⟨hq1, hnotS⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hndiv⟩ := Finset.mem_filter.mp hq1
      obtain ⟨k, j, hk1, hj1, heq⟩ := hkj q hqL
      have hj : j = 1 := by
        by_contra hne1
        apply hndiv
        rw [heq]
        exact dvd_mul_of_dvd_right (pow_dvd_pow z (by omega : 2 ≤ j)) _
      rw [hj, pow_one] at heq
      have hk7 : 7 ≤ k := by
        by_contra hklt
        have hqeq : q = 2 ^ k * z - 1 := by omega
        have hmem := hS1 k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩) (hqeq ▸ (hLp q hqL).1)
        exact hnotS (hqeq.symm ▸ hmem)
      refine ⟨k - 6, by omega, ?_⟩
      have hk_eq : (k - 6) + 6 = k := by omega
      have heq' : q + 1 = 2 ^ ((k - 6) + 6) * z := by rwa [hk_eq]
      rw [heq', pow_add]
      ring
    exact mul_le_mul hsmall hgt
      (Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
      (Finset.prod_nonneg fun q hq => le_trans zero_le_one (hS1_1 q hq))
  have hpart23 : ∏ q ∈ L.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1), β q ≤
      ((∏ q ∈ S2, β q) * (((16 * z ^ 2 : ℕ) : ℚ) / ((16 * z ^ 2 : ℕ) - 2))) *
        ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not _ (fun q => ¬ z ^ 3 ∣ q + 1)]
    have hpart3 : ∏ q ∈ (L.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ ¬ z ^ 3 ∣ q + 1), β q ≤
        (z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3) := by
      have hB : ∏ q ∈ (L.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ ¬ z ^ 3 ∣ q + 1), β q ≤
          ∏ q ∈ (L.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ ¬ z ^ 3 ∣ q + 1),
            (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        Finset.prod_le_prod
          (fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
          (fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2)
      refine hB.trans (zleaf_bound (z := z) (by omega) 3 (by norm_num) _ (fun q hq => ?_))
      obtain ⟨hq1, hdiv3⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, -⟩ := Finset.mem_filter.mp hq1
      push Not at hdiv3
      obtain ⟨k, j, hk1, hj1, heq⟩ := hkj q hqL
      refine ⟨k, j, hk1, ?_, heq⟩
      by_contra hjlt
      have hj2 : j ≤ 2 := by omega
      have hpow : z ^ j ∣ z ^ 2 := pow_dvd_pow z hj2
      have h32 : z * z ^ 2 ∣ 2 ^ k * z ^ 2 := by
        have h1 : z ^ 3 ∣ 2 ^ k * z ^ j := heq ▸ hdiv3
        have h2 : z ^ 3 ∣ 2 ^ k * z ^ 2 := h1.trans (Nat.mul_dvd_mul_left _ hpow)
        simpa [pow_succ'] using h2
      have hz2k : z ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (pow_pos hz.pos 2) h32
      exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hz2k))
    have hpart2 : ∏ q ∈ (L.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ z ^ 3 ∣ q + 1), β q ≤
        (∏ q ∈ S2, β q) * (((16 * z ^ 2 : ℕ) : ℚ) / ((16 * z ^ 2 : ℕ) - 2)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not _ (fun q => q ∈ S2)]
      have hsmall : ∏ q ∈ ((L.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ z ^ 3 ∣ q + 1)).filter (fun q => q ∈ S2), β q ≤
          ∏ q ∈ S2, β q :=
        Finset.prod_le_prod_of_subset_of_one_le (fun q hq => (Finset.mem_filter.mp hq).2)
          (fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1.le)
          (fun q hq _ => hS2_1 q hq)
      have hgt : ∏ q ∈ ((L.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ z ^ 3 ∣ q + 1)).filter (fun q => ¬ q ∈ S2), β q ≤
          ((16 * z ^ 2 : ℕ) : ℚ) / ((16 * z ^ 2 : ℕ) - 2) := by
        have hB : ∏ q ∈ ((L.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ z ^ 3 ∣ q + 1)).filter (fun q => ¬ q ∈ S2), β q ≤
            ∏ q ∈ ((L.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ z ^ 3 ∣ q + 1)).filter (fun q => ¬ q ∈ S2),
              (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          Finset.prod_le_prod
            (fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1.le)
            (fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).2)
        refine hB.trans (fiber_bound (u := 16 * z ^ 2) (by nlinarith) _ (fun q hq => ?_))
        obtain ⟨hq2, hnotS2⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq1, hndiv3⟩ := Finset.mem_filter.mp hq2
        obtain ⟨hqL, hdiv2⟩ := Finset.mem_filter.mp hq1
        push Not at hdiv2
        obtain ⟨k, j, hk1, hj1, heq⟩ := hkj q hqL
        have hjge2 : 2 ≤ j := by
          by_contra hjlt
          have hj1' : j = 1 := by omega
          rw [heq, hj1', pow_one] at hdiv2
          have hz2k : z ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right hz.pos (by simpa [sq] using hdiv2)
          exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hz2k))
        have hj : j = 2 := by
          by_contra hne2
          apply hndiv3
          rw [heq]
          exact dvd_mul_of_dvd_right (pow_dvd_pow z (by omega : 3 ≤ j)) _
        rw [hj] at heq
        have hk5 : 5 ≤ k := by
          by_contra hklt
          have hqeq : q = 2 ^ k * z ^ 2 - 1 := by omega
          have hmem := hS2 k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩) (hqeq ▸ (hLp q hqL).1)
          exact hnotS2 (hqeq.symm ▸ hmem)
        refine ⟨k - 4, by omega, ?_⟩
        have hk_eq : (k - 4) + 4 = k := by omega
        have heq' : q + 1 = 2 ^ ((k - 4) + 4) * z ^ 2 := by rwa [hk_eq]
        rw [heq', pow_add]
        ring
      exact mul_le_mul hsmall hgt
        (Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1.le)
        (Finset.prod_nonneg fun q hq => le_trans zero_le_one (hS2_1 q hq))
    have hS2pos : (0 : ℚ) ≤ ∏ q ∈ S2, β q := Finset.prod_nonneg fun q hq => le_trans zero_le_one (hS2_1 q hq)
    have h16pos : (0 : ℚ) ≤ ((16 * z ^ 2 : ℕ) : ℚ) / ((16 * z ^ 2 : ℕ) - 2) := by
      have : (7 : ℚ) ≤ z := by exact_mod_cast hz7
      push_cast; exact div_nonneg (by nlinarith) (by nlinarith)
    exact mul_le_mul hpart2 hpart3
      (Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
      (mul_nonneg hS2pos h16pos)
  have hS1pos : (0 : ℚ) ≤ ∏ q ∈ S1, β q := Finset.prod_nonneg fun q hq => le_trans zero_le_one (hS1_1 q hq)
  have h64pos : (0 : ℚ) ≤ ((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2) := by
    have : (7 : ℚ) ≤ z := by exact_mod_cast hz7
    push_cast; exact div_nonneg (by nlinarith) (by nlinarith)
  exact mul_le_mul hpart1 hpart23
    (Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le)
    (mul_nonneg hS1pos h64pos)

private theorem graham_contra {m e z e0 : ℕ} {P : Finset ℕ} {zB : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hm : 20 ≤ m) (he : e0 ≤ e)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hzL : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2) →
        (∀ q ∈ L, z ∣ q + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z) →
        (∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1)) → ∏ q ∈ L, β q ≤ zB)
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (z : ℚ) ^ e0) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047) * zB) < 2) :
    False := by
  have hK := prime_dvd_prime_pow (e := e) hz
  have hK0 : 0 < z ^ e := pow_pos hz.pos e
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK hK0 E β hB h4
  have hLpos : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => by
    have hb := hB q (hLP hq)
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    exact ⟨by linarith [hb.1], hb.2⟩
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ¬ z ∣ q + 1)] at hmain
  have hM : ∏ q ∈ L.filter (fun q => ¬ z ∣ q + 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hcd => by
        obtain ⟨hqL, hnd⟩ := Finset.mem_filter.mp hq
        have hcz : c = z := Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd)
        exact hnd (hcz ▸ hcd)))
      (fun q hq => hLpos q (Finset.mem_filter.mp hq).1) h1
  have hZ : ∏ q ∈ L.filter (fun q => ¬ ¬ z ∣ q + 1), β q ≤ zB := by
    refine hzL _ (fun q hq => hP q (hLP (Finset.mem_filter.mp hq).1))
      (fun q hq => by
        obtain ⟨hqL, hd⟩ := Finset.mem_filter.mp hq
        push Not at hd
        exact ⟨hd, fun c hc hc2 hcd => Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd)⟩)
      (fun q hq => hLpos q (Finset.mem_filter.mp hq).1)
  have hprod : (∏ q ∈ L.filter (fun q => ¬ z ∣ q + 1), β q) *
      (∏ q ∈ L.filter (fun q => ¬ ¬ z ∣ q + 1), β q) ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) * zB :=
    mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hLpos q (Finset.mem_filter.mp hq).1).1.le)
      (by have := h1.1; have := h1.2.1; have := h1.2.2.1; have := h1.2.2.2; positivity)
  have h2m : (1 + 1 / (2 : ℚ) ^ m) ≤ 1 + 1 / (2 : ℚ) ^ 20 := by
    have hpow : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ 20) hpow
    linarith
  have hze : ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) ≤ 1 + 1 / (z : ℚ) ^ e0 := by
    have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hz.one_le
    have hpow : (z : ℚ) ^ e0 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ hz1 he
    have hpos : (0 : ℚ) < (z : ℚ) ^ e0 := by positivity
    have hpos2 : (0 : ℚ) < (z : ℚ) ^ e := by positivity
    have hdiv := one_div_le_one_div_of_le hpos hpow
    push_cast
    rw [add_div, div_self hpos2.ne']
    linarith
  have hfac : (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (z : ℚ) ^ e0) :=
    mul_le_mul h2m hze (by positivity) (by positivity)
  have htot := mul_le_mul hfac hprod
    (mul_nonneg (Finset.prod_nonneg fun q hq => (hLpos q (Finset.mem_filter.mp hq).1).1.le)
      (Finset.prod_nonneg fun q hq => (hLpos q (Finset.mem_filter.mp hq).1).1.le))
    (by positivity)
  linarith

-- Section 3. Uniform kill for ALL 16 surviving primes when m odd or 4 | m (m >= 20).

private theorem kill_not_mod2_generic {m e z e0 : ℕ} {P : Finset ℕ} (S : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz7 : 7 ≤ z) (hz3 : z % 3 = 1) (hzP : z ∉ P)
    (hm : 20 ≤ m) (he : e0 ≤ e) (hnm2 : m % 4 ≠ 2)
    (hS : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ S)
    (hS_ne3 : 3 ∉ S) (hS_nez : z ∉ S) (hS_ne7 : 7 ∉ S) (hS_mod3 : ∀ q ∈ S, q % 3 ≠ 2)
    (hS_gt1 : ∀ q ∈ S, 2 ≤ q)
    (h7kill : z = 13 → 7 ∣ 1 + z ^ e)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (z : ℚ) ^ e0) *
      (((56 / 41 : ℚ) * (if z = 7 then 1 else if z = 13 then 8 / 7 else 8 / 6) *
        (if z = 31 then 1 else 32 / 30) * (if z = 127 then 1 else 128 / 126)) *
        (2048 / 2047) *
        ((∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1))) * (((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2)) *
          ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)))) < 2) :
    False := by
  have hK := prime_dvd_prime_pow (e := e) hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, -, S3, S4, -, -, -, S8⟩ := facts hP hK E
  have hcases : m % 2 = 1 ∨ m % 4 = 0 := by omega
  rcases hcases with hodd | hm4
  · have h3m : 3 ∣ 2 ^ m + 1 := three_dvd_two_pow_add_one hodd
    let β : ℕ → ℚ := fun p =>
      if p = 3 then 4 / 3
      else if p = z then 1
      else if z = 13 ∧ p = 7 then 8 / 7
      else ((p : ℚ) + 1) / ((p : ℚ) - 1)
    have hSβ : ∀ q ∈ S, β q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => by
      dsimp only [β]
      have hq3 : q ≠ 3 := fun h => hS_ne3 (h ▸ hq)
      have hqz : q ≠ z := fun h => hS_nez (h ▸ hq)
      have hq7 : q ≠ 7 := fun h => hS_ne7 (h ▸ hq)
      simp only [hq3, hqz, hq7, and_false, ↓reduceIte]
    refine graham_contra (e0 := e0) hP hz hm he E β ?_ ?_ ?_
      (fun L hLp hLz hLβ => by
        have h := zleaf_k6_bound hz hz7 S hS hLp hLz hLβ (fun q hq => by
          rw [hSβ q hq]
          have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hS_gt1 q hq
          rw [le_div_iff₀ (by linarith)]; linarith)
        simpa only [Finset.prod_congr rfl hSβ] using h) ?_
    · intro p hp
      dsimp only [β]
      split_ifs with h3 hpz h137
      · subst h3; norm_num
      · exact absurd (hpz ▸ hp) hzP
      · rw [h137.2]; norm_num
      · exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
    · intro p hp c hcP hcd _ hne
      dsimp only [β] at hne
      split_ifs at hne with hc3 hcz h137
      · subst hc3
        exact absurd hcd (S4 3 Nat.prime_three (by norm_num) (hnz (by omega)) h3m p hp)
      · exact absurd (hcz ▸ hcP) hzP
      · rw [h137.2] at hcd
        exact absurd hcd (S8 7 (by norm_num) (by norm_num) (hnz (by omega)) (h7kill h137.1) p hp)
      · exact absurd rfl hne
    · refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [β]; norm_num
      · dsimp only [β]; split_ifs <;> norm_num
      · dsimp only [β]; split_ifs <;> norm_num
      · dsimp only [β]; split_ifs <;> norm_num
    · have hβ3 : β 3 ≤ 56 / 41 := by dsimp only [β]; norm_num
      have hβ7 : β 7 = (if z = 7 then 1 else if z = 13 then 8 / 7 else 8 / 6) := by
        dsimp only [β]
        by_cases h7 : z = 7
        · subst h7; norm_num
        · by_cases h13 : z = 13
          · subst h13; norm_num
          · simp only [show (7 : ℕ) ≠ 3 by norm_num, h7, Ne.symm h7, h13, false_and, ↓reduceIte]; norm_num
      have hβ31 : β 31 = (if z = 31 then 1 else 32 / 30) := by
        dsimp only [β]
        by_cases h31 : z = 31
        · subst h31; norm_num
        · simp only [show (31 : ℕ) ≠ 3 by norm_num, h31, Ne.symm h31, show (31 : ℕ) ≠ 7 by norm_num, and_false, ↓reduceIte]; norm_num
      have hβ127 : β 127 = (if z = 127 then 1 else 128 / 126) := by
        dsimp only [β]
        by_cases h127 : z = 127
        · subst h127; norm_num
        · simp only [show (127 : ℕ) ≠ 3 by norm_num, h127, Ne.symm h127, show (127 : ℕ) ≠ 7 by norm_num, and_false, ↓reduceIte]; norm_num
      rw [hβ7, hβ31, hβ127]
      have hpos : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (z : ℚ) ^ e0) *
          ((if z = 7 then 1 else if z = 13 then 8 / 7 else 8 / 6) *
            (if z = 31 then 1 else 32 / 30) * (if z = 127 then 1 else 128 / 126) *
            (2048 / 2047) * ((∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
              (((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2)) * ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)))) := by
        have hz7q : (7 : ℚ) ≤ z := by exact_mod_cast hz7
        have hSpos : (0 : ℚ) ≤ ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          Finset.prod_nonneg fun q hq => B_nonneg (by have := hS_gt1 q hq; omega)
        have h64p : (0 : ℚ) ≤ ((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2) := by
          push_cast; exact div_nonneg (by nlinarith) (by nlinarith)
        have hz2p : (0 : ℚ) ≤ (z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3) :=
          div_nonneg (by nlinarith) (by nlinarith)
        split_ifs <;> positivity
      have hmul := mul_le_mul_of_nonneg_right hβ3 hpos
      have heq1 : β 3 * ((1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (z : ℚ) ^ e0) *
          ((if z = 7 then 1 else if z = 13 then 8 / 7 else 8 / 6) *
            (if z = 31 then 1 else 32 / 30) * (if z = 127 then 1 else 128 / 126) *
            (2048 / 2047) * ((∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
              (((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2)) * ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3))))) =
          (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (z : ℚ) ^ e0) *
          ((β 3 * (if z = 7 then 1 else if z = 13 then 8 / 7 else 8 / 6) *
            (if z = 31 then 1 else 32 / 30) * (if z = 127 then 1 else 128 / 126)) *
            (2048 / 2047) * ((∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
              (((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2)) * ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)))) := by ring
      have heq2 : (56 / 41 : ℚ) * ((1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (z : ℚ) ^ e0) *
          ((if z = 7 then 1 else if z = 13 then 8 / 7 else 8 / 6) *
            (if z = 31 then 1 else 32 / 30) * (if z = 127 then 1 else 128 / 126) *
            (2048 / 2047) * ((∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
              (((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2)) * ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3))))) =
          (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (z : ℚ) ^ e0) *
          (((56 / 41 : ℚ) * (if z = 7 then 1 else if z = 13 then 8 / 7 else 8 / 6) *
            (if z = 31 then 1 else 32 / 30) * (if z = 127 then 1 else 128 / 126)) *
            (2048 / 2047) * ((∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
              (((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2)) * ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)))) := by ring
      linarith
  · obtain ⟨p0, hp0P, hp0d, hp03, hp041⟩ := exists_p0_ge_41 hP hz hz3 (by omega) E hm4
    have hp0p : p0.Prime := (hP p0 hp0P).1
    have hp02 : p0 ≠ 2 := (hP p0 hp0P).2
    have hne3 : p0 ≠ 3 := by omega
    have hnez : p0 ≠ z := by omega
    have hne7 : p0 ≠ 7 := by omega
    have hne31 : p0 ≠ 31 := by omega
    have hne127 : p0 ≠ 127 := by omega
    let β : ℕ → ℚ := fun p =>
      if p = 3 then 56 / 41
      else if p = z then 1
      else if z = 13 ∧ p = 7 then 8 / 7
      else if p = p0 then 1 + 1 / (p0 : ℚ)
      else ((p : ℚ) + 1) / ((p : ℚ) - 1)
    have hSβ : ∀ q ∈ S, β q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => by
      dsimp only [β]
      have hq3 : q ≠ 3 := fun h => hS_ne3 (h ▸ hq)
      have hqz : q ≠ z := fun h => hS_nez (h ▸ hq)
      have hq7 : q ≠ 7 := fun h => hS_ne7 (h ▸ hq)
      have hqp0 : q ≠ p0 := fun h => hS_mod3 q hq (h ▸ hp03)
      simp only [hq3, hqz, hq7, hqp0, and_false, ↓reduceIte]
    refine graham_contra (e0 := e0) hP hz hm he E β ?_ ?_ ?_
      (fun L hLp hLz hLβ => by
        have h := zleaf_k6_bound hz hz7 S hS hLp hLz hLβ (fun q hq => by
          rw [hSβ q hq]
          have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hS_gt1 q hq
          rw [le_div_iff₀ (by linarith)]; linarith)
        simpa only [Finset.prod_congr rfl hSβ] using h) ?_
    · intro p hp
      dsimp only [β]
      split_ifs with h3 hpz h137 hp0
      · subst h3; norm_num
      · exact absurd (hpz ▸ hp) hzP
      · rw [h137.2]; norm_num
      · subst hp0; exact ⟨le_rfl, one_add_le_B hp0p.two_le⟩
      · exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
    · intro p hp c hcP hcd _ hne
      dsimp only [β] at hne
      split_ifs at hne with hc3 hcz h137 hcp0
      · subst hc3
        have hpeq : p = p0 := S3 3 Nat.prime_three (by norm_num) (hnz (by omega)) p hp p0 hp0P hcd (by omega)
        rw [hpeq]
        dsimp only [β]
        simp only [hne3, hnez, hne7, and_false, ↓reduceIte]
        have hp0q : (41 : ℚ) ≤ (p0 : ℚ) := by exact_mod_cast hp041
        have hdiv : (1 : ℚ) / (p0 : ℚ) ≤ 1 / 41 := one_div_le_one_div_of_le (by norm_num) hp0q
        linarith
      · exact absurd (hcz ▸ hcP) hzP
      · rw [h137.2] at hcd
        exact absurd hcd (S8 7 (by norm_num) (by norm_num) (hnz (by omega)) (h7kill h137.1) p hp)
      · rw [hcp0] at hcd
        exact absurd hcd (S4 p0 hp0p hp02 (hnz hnez) hp0d p hp)
      · exact absurd rfl hne
    · refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [β]; norm_num
      · dsimp only [β]
        by_cases h7 : z = 7
        · subst h7; norm_num
        · by_cases h13 : z = 13
          · subst h13; norm_num
          · simp only [show (7 : ℕ) ≠ 3 by norm_num, Ne.symm h7, h13, false_and, hne7.symm, ↓reduceIte]; norm_num
      · dsimp only [β]
        by_cases h31 : z = 31
        · subst h31; norm_num
        · simp only [show (31 : ℕ) ≠ 3 by norm_num, Ne.symm h31, show (31 : ℕ) ≠ 7 by norm_num, and_false, hne31.symm, ↓reduceIte]; norm_num
      · dsimp only [β]
        by_cases h127 : z = 127
        · subst h127; norm_num
        · simp only [show (127 : ℕ) ≠ 3 by norm_num, Ne.symm h127, show (127 : ℕ) ≠ 7 by norm_num, and_false, hne127.symm, ↓reduceIte]; norm_num
    · have hβ3 : β 3 = 56 / 41 := by dsimp only [β]; norm_num
      have hβ7 : β 7 = (if z = 7 then 1 else if z = 13 then 8 / 7 else 8 / 6) := by
        dsimp only [β]
        by_cases h7 : z = 7
        · subst h7; norm_num
        · by_cases h13 : z = 13
          · subst h13; norm_num
          · simp only [show (7 : ℕ) ≠ 3 by norm_num, h7, Ne.symm h7, h13, false_and, hne7.symm, ↓reduceIte]; norm_num
      have hβ31 : β 31 = (if z = 31 then 1 else 32 / 30) := by
        dsimp only [β]
        by_cases h31 : z = 31
        · subst h31; norm_num
        · simp only [show (31 : ℕ) ≠ 3 by norm_num, h31, Ne.symm h31, show (31 : ℕ) ≠ 7 by norm_num, and_false, hne31.symm, ↓reduceIte]; norm_num
      have hβ127 : β 127 = (if z = 127 then 1 else 128 / 126) := by
        dsimp only [β]
        by_cases h127 : z = 127
        · subst h127; norm_num
        · simp only [show (127 : ℕ) ≠ 3 by norm_num, h127, Ne.symm h127, show (127 : ℕ) ≠ 7 by norm_num, and_false, hne127.symm, ↓reduceIte]; norm_num
      rw [hβ3, hβ7, hβ31, hβ127]
      exact hnum

-- Section 4. Parent-exclusion helpers and m = 2 mod 4 kills for all 16 surviving primes.

private theorem two_mul_dvd_of_odd {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hc : c % 2 = 1)
    (hd : c ∣ p + 1) : 2 * c ∣ p + 1 := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h2 : 2 ∣ p + 1 := by omega
  have hcop : Nat.Coprime 2 c := by
    rw [Nat.coprime_two_left]
    exact Nat.odd_iff.mpr hc
  exact hcop.mul_dvd_of_dvd_of_dvd h2 hd

private theorem parent_ge_223_of_c7 {p z : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp13 : p ≠ 13) (hp181 : p ≠ 181) (hz3 : z ≠ 3) (hz5 : z ≠ 5)
    (h7 : 7 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c')
    (hsq7 : ¬ 7 * 7 ∣ p + 1) : 223 ≤ p := by
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨k, hk⟩ := two_mul_dvd_of_odd hp hp2 (by norm_num) h7
  have h3m : k % 3 ≠ 0 := fun hm => by
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hm
    have := hmin 3 (by norm_num) (by norm_num) (hnz hz3.symm) ⟨14 * t, by omega⟩
    omega
  have h5m : k % 5 ≠ 0 := fun hm => by
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hm
    have := hmin 5 (by norm_num) (by norm_num) (hnz hz5.symm) ⟨14 * t, by omega⟩
    omega
  have h7m : k % 7 ≠ 0 := fun hm => by
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hm
    exact hsq7 ⟨2 * t, by omega⟩
  by_contra hlt
  have hk1 : 1 ≤ k := by omega
  have hk15 : k ≤ 15 := by omega
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 11 ∨ k = 13 := by
    interval_cases k <;> omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp13 (by omega)
  · norm_num [show p = 27 from by omega] at hp
  · norm_num [show p = 55 from by omega] at hp
  · norm_num [show p = 111 from by omega] at hp
  · norm_num [show p = 153 from by omega] at hp
  · exact hp181 (by omega)

private theorem parent_ge_103_of_c13 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h13 : 13 ∣ p + 1) :
    103 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_of_odd hp hp2 (by norm_num) h13
  by_contra hlt
  have hk1 : 1 ≤ k := by omega
  have hk3 : k ≤ 3 := by omega
  interval_cases k
  · norm_num [show p = 25 from by omega] at hp
  · norm_num [show p = 51 from by omega] at hp
  · norm_num [show p = 77 from by omega] at hp

private theorem parent_ge_487_of_c31 {p z : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp61 : p ≠ 61)
    (hz7 : z ≠ 7) (h31 : 31 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 31 ≤ c') :
    487 ≤ p := by
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨k, hk⟩ := two_mul_dvd_of_odd hp hp2 (by norm_num) h31
  by_contra hlt
  have hk1 : 1 ≤ k := by omega
  have hk7 : k ≤ 7 := by omega
  interval_cases k
  · exact hp61 (by omega)
  · norm_num [show p = 123 from by omega] at hp
  · norm_num [show p = 185 from by omega] at hp
  · norm_num [show p = 247 from by omega] at hp
  · norm_num [show p = 309 from by omega] at hp
  · norm_num [show p = 371 from by omega] at hp
  · have := hmin 7 (by norm_num) (by norm_num) (hnz hz7.symm) ⟨62, by omega⟩
    omega

private theorem parent_ge_487_of_c61 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h61 : 61 ∣ p + 1) :
    487 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_of_odd hp hp2 (by norm_num) h61
  by_contra hlt
  have hk1 : 1 ≤ k := by omega
  have hk3 : k ≤ 3 := by omega
  interval_cases k
  · norm_num [show p = 121 from by omega] at hp
  · norm_num [show p = 243 from by omega] at hp
  · norm_num [show p = 365 from by omega] at hp

private theorem parent_ge_823_of_c103 {p z : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hz3 : z ≠ 3)
    (h103 : 103 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 103 ≤ c') :
    823 ≤ p := by
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨k, hk⟩ := two_mul_dvd_of_odd hp hp2 (by norm_num) h103
  by_contra hlt
  have hk1 : 1 ≤ k := by omega
  have hk3 : k ≤ 3 := by omega
  interval_cases k
  · norm_num [show p = 205 from by omega] at hp
  · norm_num [show p = 411 from by omega] at hp
  · have := hmin 3 (by norm_num) (by norm_num) (hnz hz3.symm) ⟨206, by omega⟩
    omega

private theorem parent_ge_1000_of_c127 {p z : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hz3 : z ≠ 3)
    (h127 : 127 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 127 ≤ c') :
    1000 ≤ p := by
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨k, hk⟩ := two_mul_dvd_of_odd hp hp2 (by norm_num) h127
  by_contra hlt
  have hk1 : 1 ≤ k := by omega
  have hk3 : k ≤ 3 := by omega
  interval_cases k
  · norm_num [show p = 253 from by omega] at hp
  · norm_num [show p = 507 from by omega] at hp
  · have := hmin 3 (by norm_num) (by norm_num) (hnz hz3.symm) ⟨254, by omega⟩
    omega

private theorem parent_ge_1000_of_c13 {p z : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp103 : p ≠ 103) (hp883 : p ≠ 883)
    (hz3 : z ≠ 3) (hz5 : z ≠ 5) (hz7 : z ≠ 7) (hz11 : z ≠ 11)
    (h13 : 13 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 13 ≤ c')
    (hsq13 : ¬ 13 * 13 ∣ p + 1) : 1000 ≤ p := by
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨k, hk⟩ := two_mul_dvd_of_odd hp hp2 (by norm_num) h13
  have h3m : k % 3 ≠ 0 := fun hm => by
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hm
    have := hmin 3 (by norm_num) (by norm_num) (hnz hz3.symm) ⟨26 * t, by omega⟩
    omega
  have h5m : k % 5 ≠ 0 := fun hm => by
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hm
    have := hmin 5 (by norm_num) (by norm_num) (hnz hz5.symm) ⟨26 * t, by omega⟩
    omega
  have h7m : k % 7 ≠ 0 := fun hm => by
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hm
    have := hmin 7 (by norm_num) (by norm_num) (hnz hz7.symm) ⟨26 * t, by omega⟩
    omega
  have h11m : k % 11 ≠ 0 := fun hm => by
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hm
    have := hmin 11 (by norm_num) (by norm_num) (hnz hz11.symm) ⟨26 * t, by omega⟩
    omega
  have h13m : k % 13 ≠ 0 := fun hm => by
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hm
    exact hsq13 ⟨2 * t, by omega⟩
  by_contra hlt
  have hk1 : 1 ≤ k := by omega
  have hk38 : k ≤ 38 := by omega
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16 ∨ k = 17 ∨ k = 19 ∨
      k = 23 ∨ k = 29 ∨ k = 31 ∨ k = 32 ∨ k = 34 ∨ k = 37 ∨ k = 38 := by
    interval_cases k <;> omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [show p = 25 from by omega] at hp
  · norm_num [show p = 51 from by omega] at hp
  · exact hp103 (by omega)
  · norm_num [show p = 207 from by omega] at hp
  · norm_num [show p = 415 from by omega] at hp
  · norm_num [show p = 441 from by omega] at hp
  · norm_num [show p = 493 from by omega] at hp
  · norm_num [show p = 597 from by omega] at hp
  · norm_num [show p = 753 from by omega] at hp
  · norm_num [show p = 805 from by omega] at hp
  · norm_num [show p = 831 from by omega] at hp
  · exact hp883 (by omega)
  · norm_num [show p = 961 from by omega] at hp
  · norm_num [show p = 987 from by omega] at hp

private theorem parent_ge_7927_of_c991 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h991 : 991 ∣ p + 1) :
    7927 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_of_odd hp hp2 (by norm_num) h991
  by_contra hlt
  have hk1 : 1 ≤ k := by omega
  have hk3 : k ≤ 3 := by omega
  interval_cases k
  · norm_num [show p = 1981 from by omega] at hp
  · norm_num [show p = 3963 from by omega] at hp
  · norm_num [show p = 5945 from by omega] at hp

private theorem parent_ge_6583_of_c823_z31 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h823 : 823 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({31} : Finset ℕ) → c' ∣ p + 1 → 823 ≤ c') :
    6583 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_of_odd hp hp2 (by norm_num) h823
  by_contra hlt
  have hk1 : 1 ≤ k := by omega
  have hk3 : k ≤ 3 := by omega
  interval_cases k
  · norm_num [show p = 1645 from by omega] at hp
  · norm_num [show p = 3291 from by omega] at hp
  · have := hmin 3 (by norm_num) (by norm_num) (by decide) ⟨1646, by omega⟩
    omega

private theorem parent_ge_1441_of_c103_z31 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp823 : p ≠ 823)
    (h103 : 103 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({31} : Finset ℕ) → c' ∣ p + 1 → 103 ≤ c') :
    1441 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_of_odd hp hp2 (by norm_num) h103
  by_contra hlt
  have hk1 : 1 ≤ k := by omega
  have hk6 : k ≤ 6 := by omega
  interval_cases k
  · norm_num [show p = 205 from by omega] at hp
  · norm_num [show p = 411 from by omega] at hp
  · have := hmin 3 (by norm_num) (by norm_num) (by decide) ⟨206, by omega⟩
    omega
  · exact hp823 (by omega)
  · norm_num [show p = 1029 from by omega] at hp
  · have := hmin 3 (by norm_num) (by norm_num) (by decide) ⟨412, by omega⟩
    omega

private theorem parent_ge_2031_of_c127_z31 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h127 : 127 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({31} : Finset ℕ) → c' ∣ p + 1 → 127 ≤ c') :
    2031 ≤ p := by
  obtain ⟨k, hk⟩ := two_mul_dvd_of_odd hp hp2 (by norm_num) h127
  by_contra hlt
  have hk1 : 1 ≤ k := by omega
  have hk7 : k ≤ 7 := by omega
  interval_cases k
  · norm_num [show p = 253 from by omega] at hp
  · norm_num [show p = 507 from by omega] at hp
  · have := hmin 3 (by norm_num) (by norm_num) (by decide) ⟨254, by omega⟩
    omega
  · norm_num [show p = 1015 from by omega] at hp
  · norm_num [show p = 1269 from by omega] at hp
  · have := hmin 3 (by norm_num) (by norm_num) (by decide) ⟨508, by omega⟩
    omega
  · have := hmin 7 (by norm_num) (by norm_num) (by decide) ⟨254, by omega⟩
    omega

-- Fast non-recursive leaf-set membership proofs (avoids decide recursion depth on Nat.Prime).
private theorem hS_z7 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 7 - 1).Prime → 2 ^ k * 7 - 1 ∈ ({13, 223} : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h6 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> first | exact Finset.mem_insert_self _ _ | exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) | norm_num at hp

private theorem hS_z7_j2 : ∀ k ∈ Finset.Icc 1 4, (2 ^ k * 7 ^ 2 - 1).Prime → 2 ^ k * 7 ^ 2 - 1 ∈ ({97} : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h4 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> first | exact Finset.mem_singleton_self _ | norm_num at hp

private theorem hS_z13 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 13 - 1).Prime → 2 ^ k * 13 - 1 ∈ ({103} : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h6 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> first | exact Finset.mem_singleton_self _ | norm_num at hp

private theorem hS_z13_j2 : ∀ k ∈ Finset.Icc 1 4, (2 ^ k * 13 ^ 2 - 1).Prime → 2 ^ k * 13 ^ 2 - 1 ∈ ({337} : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h4 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> first | exact Finset.mem_singleton_self _ | norm_num at hp

private theorem hS_z31 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 31 - 1).Prime → 2 ^ k * 31 - 1 ∈ ({61, 991} : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h6 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> first | exact Finset.mem_insert_self _ _ | exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) | norm_num at hp

private theorem hS_z31_j2 : ∀ k ∈ Finset.Icc 1 4, (2 ^ k * 31 ^ 2 - 1).Prime → 2 ^ k * 31 ^ 2 - 1 ∈ ({7687} : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h4 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> first | exact Finset.mem_singleton_self _ | norm_num at hp

private theorem hS_z61 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 61 - 1).Prime → 2 ^ k * 61 - 1 ∈ ({487, 1951} : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h6 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> first | exact Finset.mem_insert_self _ _ | exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) | norm_num at hp

private theorem hS_z103 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 103 - 1).Prime → 2 ^ k * 103 - 1 ∈ ({823} : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h6 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> first | exact Finset.mem_singleton_self _ | norm_num at hp

private theorem hS_z127 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 127 - 1).Prime → 2 ^ k * 127 - 1 ∈ (∅ : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h6 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> norm_num at hp

private theorem hS_z223 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 223 - 1).Prime → 2 ^ k * 223 - 1 ∈ ({1783} : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h6 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> first | exact Finset.mem_singleton_self _ | norm_num at hp

private theorem hS_z433 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 433 - 1).Prime → 2 ^ k * 433 - 1 ∈ ({3463} : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h6 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> first | exact Finset.mem_singleton_self _ | norm_num at hp

private theorem hS_z487 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 487 - 1).Prime → 2 ^ k * 487 - 1 ∈ ({15583} : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h6 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> first | exact Finset.mem_singleton_self _ | norm_num at hp

private theorem hS_z823 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 823 - 1).Prime → 2 ^ k * 823 - 1 ∈ (∅ : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h6 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> norm_num at hp

private theorem hS_z853 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 853 - 1).Prime → 2 ^ k * 853 - 1 ∈ ({6823} : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h6 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> first | exact Finset.mem_singleton_self _ | norm_num at hp

private theorem hS_z991 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 991 - 1).Prime → 2 ^ k * 991 - 1 ∈ ({7927} : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h6 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> first | exact Finset.mem_singleton_self _ | norm_num at hp

private theorem hS_z1663 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 1663 - 1).Prime → 2 ^ k * 1663 - 1 ∈ (∅ : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h6 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> norm_num at hp

private theorem hS_z1777 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 1777 - 1).Prime → 2 ^ k * 1777 - 1 ∈ (∅ : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h6 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> norm_num at hp

private theorem hS_z1783 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 1783 - 1).Prime → 2 ^ k * 1783 - 1 ∈ (∅ : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h6 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> norm_num at hp

private theorem hS_z1951 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 1951 - 1).Prime → 2 ^ k * 1951 - 1 ∈ ({15607} : Finset ℕ) := by
  intro k hk hp; have h1 := (Finset.mem_Icc.mp hk).1; have h6 := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> first | exact Finset.mem_singleton_self _ | norm_num at hp

-- Template A: z in {223, 433, 853, 1777, 1783} with m = 2 mod 4 (pure forced-chain weights).
private theorem kill_mod2_7dvd {m e z : ℕ} {P : Finset ℕ} (S : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz7 : 7 < z) (hm : 20 ≤ m) (he : Odd e)
    (he3 : 3 ≤ e) (hm2 : m % 4 = 2)
    (h7d : 7 ∣ z + 1)
    (hS : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ S)
    (hS_ne : ∀ q ∈ S, q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7)
    (hS_gt1 : ∀ q ∈ S, 2 ≤ q)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (z : ℚ) ^ 3) *
      (((8 / 5 : ℚ) * (8 / 7) * (32 / 30) * (128 / 126)) * (2048 / 2047) *
        ((∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1))) * (((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2)) *
          ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)))) < 2) :
    False := by
  have hK := prime_dvd_prime_pow (e := e) hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, S2, S3, S4, -, -, -, S8⟩ := facts hP hK E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm2
  have h5P : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by omega)) h5m
  have h7K : 7 ∣ 1 + z ^ e := h7d.trans (dvd_one_add_pow_of_odd he)
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 8 / 5
    else if p = 5 then 6 / 5
    else if p = 7 then 8 / 7
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hSβ : ∀ q ∈ S, β q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => by
    dsimp only [β]
    obtain ⟨h3, h5, h7⟩ := hS_ne q hq
    simp only [h3, h5, h7, ↓reduceIte]
  refine graham_contra (e0 := 3) hP hz hm he3 E β ?_ ?_ ?_
    (fun L hLp hLz hLβ => by
      have h := zleaf_k6_bound hz (by omega) S hS hLp hLz hLβ (fun q hq => by
        rw [hSβ q hq]
        have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hS_gt1 q hq
        rw [le_div_iff₀ (by linarith)]; linarith)
      simpa only [Finset.prod_congr rfl hSβ] using h) ?_
  · intro p hp
    dsimp only [β]
    split_ifs with h3 h5 h7
    · subst h3; norm_num
    · subst h5; norm_num
    · subst h7; norm_num
    · exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  · intro p hp c _ hcd _ hne
    dsimp only [β] at hne
    split_ifs at hne with hc3 hc5 hc7
    · subst hc3
      have hpeq : p = 5 := S3 3 Nat.prime_three (by norm_num) (hnz (by omega)) p hp 5 h5P hcd (by norm_num)
      rw [hpeq]; dsimp only [β]; norm_num
    · subst hc5
      exact absurd hcd (S4 5 (by norm_num) (by norm_num) (hnz (by omega)) h5m p hp)
    · subst hc7
      exact absurd hcd (S8 7 (by norm_num) (by norm_num) (hnz (by omega)) h7K p hp)
    · exact absurd rfl hne
  · dsimp only [β]; norm_num
  · have h3 : β 3 = 8 / 5 := by dsimp only [β]; norm_num
    have h7 : β 7 = 8 / 7 := by dsimp only [β]; norm_num
    have h31 : β 31 = 32 / 30 := by dsimp only [β]; norm_num
    have h127 : β 127 = 128 / 126 := by dsimp only [β]; norm_num
    rw [h3, h7, h31, h127]; exact hnum

private theorem kill_mod2_z1783 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 20 ≤ m) (he : Odd e) (he3 : 3 ≤ e) (hm2 : m % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 1783 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 1783 ^ e * ∏ p ∈ P, p) :
    False := by
  have hK := prime_dvd_prime_pow (e := e) (z := 1783) (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 1783 → c ∉ ({1783} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, S2, S3, S4, -, -, S7, S8⟩ := facts hP hK E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm2
  have h5P : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m
  have h223K : 223 ∣ 1 + 1783 ^ e := Dvd.dvd.trans (by norm_num : 223 ∣ 1783 + 1) (dvd_one_add_pow_of_odd he)
  have h223P : 223 ∈ P := S7 223 (by norm_num) (by norm_num) (hnz (by norm_num)) h223K
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 8 / 5
    else if p = 5 then 6 / 5
    else if p = 223 then 224 / 223
    else if p = 7 then (8 / 7) * (224 / 223)
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  refine graham_contra (e0 := 3) hP (by norm_num) hm he3 E β ?_ ?_ ?_
    (fun L hLp hLz hLβ => by
      have h := zleaf_k6_bound (z := 1783) (by norm_num) (by norm_num) ∅ hS_z1783 hLp hLz hLβ (by simp)
      simpa using h) ?_
  · intro p hp
    dsimp only [β]
    split_ifs with h3 h5 h223 h7
    · subst h3; norm_num
    · subst h5; norm_num
    · subst h223; norm_num
    · subst h7; norm_num
    · exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  · intro p hp c _ hcd _ hne
    dsimp only [β] at hne
    split_ifs at hne with hc3 hc5 hc223 hc7
    · subst hc3
      have hpeq : p = 5 := S3 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) p hp 5 h5P hcd (by norm_num)
      rw [hpeq]; dsimp only [β]; norm_num
    · subst hc5
      exact absurd hcd (S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m p hp)
    · subst hc223
      exact absurd hcd (S8 223 (by norm_num) (by norm_num) (hnz (by norm_num)) h223K p hp)
    · subst hc7
      have hpeq : p = 223 := S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) p hp 223 h223P hcd (by norm_num)
      rw [hpeq]; dsimp only [β]; norm_num
    · exact absurd rfl hne
  · dsimp only [β]; norm_num
  · dsimp only [β]; norm_num

-- Template B: z in {61, 487, 991, 1951} with m = 2 mod 4 (31 in chain -> 13 not in P -> beta 7 = (8/7)B(223)).
private theorem kill_mod2_31chain {m e z : ℕ} {P : Finset ℕ} (S : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz61 : 61 ≤ z) (hm : 20 ≤ m) (he : Odd e)
    (he3 : 3 ≤ e) (hm2 : m % 4 = 2)
    (h31src : (31 ∣ z + 1) ∨ (61 ∣ z + 1 ∧ z ≠ 61))
    (hS : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ S)
    (hS_ne : ∀ q ∈ S, q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 31 ∧ q ≠ 61)
    (hS_gt1 : ∀ q ∈ S, 2 ≤ q)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (z : ℚ) ^ 3) *
      (((8 / 5 : ℚ) * ((8 / 7) * (224 / 222)) * (64 / 61) * (128 / 126)) * (2048 / 2047) *
        ((∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1))) * (((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2)) *
          ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)))) < 2) :
    False := by
  have hK := prime_dvd_prime_pow (e := e) hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ := facts hP hK E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm2
  have h5P : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by omega)) h5m
  have h3P : 3 ∈ P := S1 3 Nat.prime_three (by norm_num) (hnz (by omega)) 5 h5P (by norm_num)
  have h31P : 31 ∈ P := by
    rcases h31src with h31d | ⟨h61d, hne61⟩
    · exact S7 31 (by norm_num) (by norm_num) (hnz (by omega)) (h31d.trans (dvd_one_add_pow_of_odd he))
    · have h61P : 61 ∈ P := S7 61 (by norm_num) (by norm_num) (hnz hne61.symm)
        (h61d.trans (dvd_one_add_pow_of_odd he))
      exact S1 31 (by norm_num) (by norm_num) (hnz (by omega)) 61 h61P (by norm_num)
  have h13P : 13 ∉ P := fun h13 => by
    have h7P : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (hnz (by omega)) 13 h13 (by norm_num)
    exact weight_kill hP E (L := [3, 5, 7, 13, 31]) (by decide) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) (by norm_num)
  have h181P : 181 ∉ P := fun h181 =>
    h13P (S1 13 (by norm_num) (by norm_num) (hnz (by omega)) 181 h181 (by norm_num))
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 8 / 5
    else if p = 5 then 6 / 5
    else if p = 7 then (8 / 7) * (224 / 222)
    else if p = 31 then 64 / 61
    else if p = 61 then (if 31 ∣ z + 1 then ((61 : ℚ) + 1) / ((61 : ℚ) - 1) else 62 / 61)
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hSβ : ∀ q ∈ S, β q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => by
    dsimp only [β]
    obtain ⟨h3, h5, h7, h31, h61⟩ := hS_ne q hq
    simp only [h3, h5, h7, h31, h61, ↓reduceIte]
  refine graham_contra (e0 := 3) hP hz hm he3 E β ?_ ?_ ?_
    (fun L hLp hLz hLβ => by
      have h := zleaf_k6_bound hz (by omega) S hS hLp hLz hLβ (fun q hq => by
        rw [hSβ q hq]
        have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hS_gt1 q hq
        rw [le_div_iff₀ (by linarith)]; linarith)
      simpa only [Finset.prod_congr rfl hSβ] using h) ?_
  · intro p hp
    dsimp only [β]
    split_ifs with h3 h5 h7 h31 h61 h31d
    · subst h3; norm_num
    · subst h5; norm_num
    · subst h7; norm_num
    · subst h31; norm_num
    · subst h61; norm_num
    · subst h61; norm_num
    · exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  · intro p hp c _ hcd hmin hne
    have hBp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      dsimp only [β]
      split_ifs with h3 h5 h7 h31 h61 h31d
      · subst h3; norm_num
      · subst h5; norm_num
      · subst h7; norm_num
      · subst h31; norm_num
      · subst h61; norm_num
      · subst h61; norm_num
      · exact le_rfl
    dsimp only [β] at hne
    split_ifs at hne with hc3 hc5 hc7 hc31 hc61 h31d
    · subst hc3
      have hpeq : p = 5 := S3 3 Nat.prime_three (by norm_num) (hnz (by omega)) p hp 5 h5P hcd (by norm_num)
      rw [hpeq]; dsimp only [β]; norm_num
    · subst hc5
      exact absurd hcd (S4 5 (by norm_num) (by norm_num) (hnz (by omega)) h5m p hp)
    · subst hc7
      have hp13 : p ≠ 13 := fun h => h13P (h ▸ hp)
      have hp181 : p ≠ 181 := fun h => h181P (h ▸ hp)
      have hsq7 : ¬ 7 * 7 ∣ p + 1 := S6 7 (by norm_num) (by norm_num) (hnz (by omega)) p hp
      have hp223 : 223 ≤ p := parent_ge_223_of_c7 (hP p hp).1 (hP p hp).2 hp13 hp181
        (by omega) (by omega) hcd hmin hsq7
      have hle : β p ≤ 224 / 222 := hBp.trans ((B_anti (by norm_num : 2 ≤ 223) hp223).trans (by norm_num))
      have hβc : β 7 = (8 / 7) * (224 / 222) := by dsimp only [β]; norm_num
      rw [hβc]
      have : (1 + 1 / (7 : ℚ)) * β p ≤ (1 + 1 / (7 : ℚ)) * (224 / 222) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
      linarith
    · subst hc31
      rcases h31src with h31d | ⟨h61d, hne61⟩
      · exact absurd hcd (S8 31 (by norm_num) (by norm_num) (hnz (by omega))
          (h31d.trans (dvd_one_add_pow_of_odd he)) p hp)
      · have h61P : 61 ∈ P := S7 61 (by norm_num) (by norm_num) (hnz hne61.symm)
          (h61d.trans (dvd_one_add_pow_of_odd he))
        have hpeq : p = 61 := S3 31 (by norm_num) (by norm_num) (hnz (by omega)) p hp 61 h61P hcd (by norm_num)
        rw [hpeq]
        have hnd31 : ¬ 31 ∣ z + 1 := fun h31d =>
          S8 31 (by norm_num) (by norm_num) (hnz (by omega)) (h31d.trans (dvd_one_add_pow_of_odd he)) 61 h61P (by norm_num)
        dsimp only [β]
        simp only [hnd31, ↓reduceIte]
        norm_num
    · subst hc61
      norm_num at hne
    · subst hc61
      rcases h31src with h31d' | ⟨h61d, hne61⟩
      · exact absurd h31d' h31d
      · exact absurd hcd (S8 61 (by norm_num) (by norm_num) (hnz hne61.symm)
          (h61d.trans (dvd_one_add_pow_of_odd he)) p hp)
    · exact absurd rfl hne
  · dsimp only [β]; norm_num
  · have h3 : β 3 = 8 / 5 := by dsimp only [β]; norm_num
    have h7 : β 7 = (8 / 7) * (224 / 222) := by dsimp only [β]; norm_num
    have h31 : β 31 = 64 / 61 := by dsimp only [β]; norm_num
    have h127 : β 127 = 128 / 126 := by dsimp only [β]; norm_num
    rw [h3, h7, h31, h127]; exact hnum

-- Template C: z in {103, 823, 1663} with m = 2 mod 4 (13 in chain -> 31 not in P).
private theorem kill_mod2_13dvd {m e z : ℕ} {P : Finset ℕ} (S : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz103 : 103 ≤ z) (hm : 20 ≤ m) (he : Odd e)
    (he3 : 3 ≤ e) (hm2 : m % 4 = 2)
    (h13d : 13 ∣ z + 1)
    (hS : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ S)
    (hS_ne : ∀ q ∈ S, q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 13 ∧ q ≠ 31 ∧ q ≠ 127)
    (hS_gt1 : ∀ q ∈ S, 2 ≤ q)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (z : ℚ) ^ 3) *
      (((8 / 5 : ℚ) * (16 / 13) * 1 * ((128 / 127) * (1001 / 999))) * (2048 / 2047) *
        ((∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1))) * (((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2)) *
          ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)))) < 2) :
    False := by
  have hK := prime_dvd_prime_pow (e := e) hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, -, S7, S8⟩ := facts hP hK E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm2
  have h5P : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by omega)) h5m
  have h3P : 3 ∈ P := S1 3 Nat.prime_three (by norm_num) (hnz (by omega)) 5 h5P (by norm_num)
  have h13K : 13 ∣ 1 + z ^ e := h13d.trans (dvd_one_add_pow_of_odd he)
  have h13P : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by omega)) h13K
  have h7P : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (hnz (by omega)) 13 h13P (by norm_num)
  have h31P : 31 ∉ P := fun h31 =>
    weight_kill hP E (L := [3, 5, 7, 13, 31]) (by decide) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) (by norm_num)
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 8 / 5
    else if p = 5 then 6 / 5
    else if p = 13 then 14 / 13
    else if p = 7 then 16 / 13
    else if p = 31 then 1
    else if p = 127 then (128 / 127) * (1001 / 999)
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hSβ : ∀ q ∈ S, β q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => by
    dsimp only [β]
    obtain ⟨h3, h5, h7, h13, h31, h127⟩ := hS_ne q hq
    simp only [h3, h5, h7, h13, h31, h127, ↓reduceIte]
  refine graham_contra (e0 := 3) hP hz hm he3 E β ?_ ?_ ?_
    (fun L hLp hLz hLβ => by
      have h := zleaf_k6_bound hz (by omega) S hS hLp hLz hLβ (fun q hq => by
        rw [hSβ q hq]
        have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hS_gt1 q hq
        rw [le_div_iff₀ (by linarith)]; linarith)
      simpa only [Finset.prod_congr rfl hSβ] using h) ?_
  · intro p hp
    dsimp only [β]
    split_ifs with h3 h5 h13 h7 h31 h127
    · subst h3; norm_num
    · subst h5; norm_num
    · subst h13; norm_num
    · subst h7; norm_num
    · exact absurd (h31 ▸ hp) h31P
    · subst h127; norm_num
    · exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  · intro p hp c hcP hcd hmin hne
    have hBp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      dsimp only [β]
      split_ifs with h3 h5 h13 h7 h31 h127
      · subst h3; norm_num
      · subst h5; norm_num
      · subst h13; norm_num
      · subst h7; norm_num
      · exact absurd (h31 ▸ hp) h31P
      · subst h127; norm_num
      · exact le_rfl
    dsimp only [β] at hne
    split_ifs at hne with hc3 hc5 hc13 hc7 hc31 hc127
    · subst hc3
      have hpeq : p = 5 := S3 3 Nat.prime_three (by norm_num) (hnz (by omega)) p hp 5 h5P hcd (by norm_num)
      rw [hpeq]; dsimp only [β]; norm_num
    · subst hc5
      exact absurd hcd (S4 5 (by norm_num) (by norm_num) (hnz (by omega)) h5m p hp)
    · subst hc13
      exact absurd hcd (S8 13 (by norm_num) (by norm_num) (hnz (by omega)) h13K p hp)
    · subst hc7
      have hpeq : p = 13 := S3 7 (by norm_num) (by norm_num) (hnz (by omega)) p hp 13 h13P hcd (by norm_num)
      rw [hpeq]; dsimp only [β]; norm_num
    · exact absurd (hc31 ▸ hcP) h31P
    · subst hc127
      have hp1000 : 1000 ≤ p := parent_ge_1000_of_c127 (hP p hp).1 (hP p hp).2 (by omega) hcd hmin
      have hle : β p ≤ 1001 / 999 := hBp.trans ((B_anti (by norm_num : 2 ≤ 1000) hp1000).trans (by norm_num))
      have hβc : β 127 = (128 / 127) * (1001 / 999) := by dsimp only [β]; norm_num
      rw [hβc]
      have : (1 + 1 / (127 : ℚ)) * β p ≤ (1 + 1 / (127 : ℚ)) * (1001 / 999) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
      linarith
    · exact absurd rfl hne
  · dsimp only [β]; norm_num
  · have h3 : β 3 = 8 / 5 := by dsimp only [β]; norm_num
    have h7 : β 7 = 16 / 13 := by dsimp only [β]; norm_num
    have h31 : β 31 = 1 := by dsimp only [β]; norm_num
    have h127 : β 127 = (128 / 127) * (1001 / 999) := by dsimp only [β]; norm_num
    rw [h3, h7, h31, h127]; exact hnum

private theorem kill_mod2_z823 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 20 ≤ m) (he : Odd e) (he3 : 3 ≤ e) (hm2 : m % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 823 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 823 ^ e * ∏ p ∈ P, p) :
    False := by
  have hK := prime_dvd_prime_pow (e := e) (z := 823) (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 823 → c ∉ ({823} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, -, S7, S8⟩ := facts hP hK E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm2
  have h5P : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m
  have h3P : 3 ∈ P := S1 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) 5 h5P (by norm_num)
  have h103K : 103 ∣ 1 + 823 ^ e := Dvd.dvd.trans (by norm_num : 103 ∣ 823 + 1) (dvd_one_add_pow_of_odd he)
  have h103P : 103 ∈ P := S7 103 (by norm_num) (by norm_num) (hnz (by norm_num)) h103K
  have h13P : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 h103P (by norm_num)
  have h7P : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 h13P (by norm_num)
  have h31P : 31 ∉ P := fun h31 =>
    weight_kill hP E (L := [3, 5, 7, 13, 31]) (by decide) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) (by norm_num)
  have h127P : 127 ∉ P := fun h127 =>
    weight_kill hP E (L := [3, 5, 7, 13, 103, 127]) (by decide) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by norm_num)
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 8 / 5
    else if p = 5 then 6 / 5
    else if p = 103 then 104 / 103
    else if p = 13 then (14 / 13) * (104 / 103)
    else if p = 7 then (8 / 7) * ((14 / 13) * (104 / 103))
    else if p = 31 then 1
    else if p = 127 then 1
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  refine graham_contra (e0 := 3) hP (by norm_num) hm he3 E β ?_ ?_ ?_
    (fun L hLp hLz hLβ => by
      have h := zleaf_k6_bound (z := 823) (by norm_num) (by norm_num) ∅ hS_z823 hLp hLz hLβ (by simp)
      simpa using h) ?_
  · intro p hp
    dsimp only [β]
    split_ifs with h3 h5 h103 h13 h7 h31 h127
    · subst h3; norm_num
    · subst h5; norm_num
    · subst h103; norm_num
    · subst h13; norm_num
    · subst h7; norm_num
    · exact absurd (h31 ▸ hp) h31P
    · exact absurd (h127 ▸ hp) h127P
    · exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  · intro p hp c hcP hcd _ hne
    dsimp only [β] at hne
    split_ifs at hne with hc3 hc5 hc103 hc13 hc7 hc31 hc127
    · subst hc3
      have hpeq : p = 5 := S3 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) p hp 5 h5P hcd (by norm_num)
      rw [hpeq]; dsimp only [β]; norm_num
    · subst hc5
      exact absurd hcd (S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m p hp)
    · subst hc103
      exact absurd hcd (S8 103 (by norm_num) (by norm_num) (hnz (by norm_num)) h103K p hp)
    · subst hc13
      have hpeq : p = 103 := S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) p hp 103 h103P hcd (by norm_num)
      rw [hpeq]; dsimp only [β]; norm_num
    · subst hc7
      have hpeq : p = 13 := S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) p hp 13 h13P hcd (by norm_num)
      rw [hpeq]; dsimp only [β]; norm_num
    · exact absurd (hc31 ▸ hcP) h31P
    · exact absurd (hc127 ▸ hcP) h127P
    · exact absurd rfl hne
  · dsimp only [β]; norm_num
  · dsimp only [β]; norm_num

-- Template D: z = 127 with m = 2 mod 4.
private theorem kill_mod2_z127 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h127P : 127 ∉ P) (hm : 20 ≤ m) (he3 : 3 ≤ e) (hm2 : m % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 127 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 127 ^ e * ∏ p ∈ P, p) :
    False := by
  have hK := prime_dvd_prime_pow (e := e) (z := 127) (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 127 → c ∉ ({127} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, -, -⟩ := facts hP hK E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm2
  have h5P : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m
  have h3P : 3 ∈ P := S1 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) 5 h5P (by norm_num)
  by_cases h13P : 13 ∈ P
  · have h7P : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 h13P (by norm_num)
    have h31P : 31 ∉ P := fun h31 =>
      weight_kill hP E (L := [3, 5, 7, 13, 31]) (by decide) (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) (by norm_num)
    by_cases h103P : 103 ∈ P
    · let β : ℕ → ℚ := fun p =>
        if p = 3 then 8 / 5
        else if p = 5 then 6 / 5
        else if p = 31 then 1
        else if p = 127 then 1
        else if p = 103 then (104 / 103) * (824 / 822)
        else if p = 13 then (14 / 13) * ((104 / 103) * (824 / 822))
        else if p = 7 then (8 / 7) * ((14 / 13) * ((104 / 103) * (824 / 822)))
        else ((p : ℚ) + 1) / ((p : ℚ) - 1)
      refine graham_contra (e0 := 3) hP (by norm_num) hm he3 E β ?_ ?_ ?_
        (fun L hLp hLz hLβ => by
          have h := zleaf_k6_bound (z := 127) (by norm_num) (by norm_num) ∅ hS_z127 hLp hLz hLβ (by simp)
          simpa using h) ?_
      · intro p hp
        dsimp only [β]
        split_ifs with h3 h5 h31 h127 h103 h13 h7
        · subst h3; norm_num
        · subst h5; norm_num
        · exact absurd (h31 ▸ hp) h31P
        · exact absurd (h127 ▸ hp) h127P
        · subst h103; norm_num
        · subst h13; norm_num
        · subst h7; norm_num
        · exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
      · intro p hp c hcP hcd hmin hne
        have hBp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          dsimp only [β]
          split_ifs with h3 h5 h31 h127 h103 h13 h7
          · subst h3; norm_num
          · subst h5; norm_num
          · exact absurd (h31 ▸ hp) h31P
          · exact absurd (h127 ▸ hp) h127P
          · subst h103; norm_num
          · subst h13; norm_num
          · subst h7; norm_num
          · exact le_rfl
        dsimp only [β] at hne
        split_ifs at hne with hc3 hc5 hc31 hc127 hc103 hc13 hc7
        · subst hc3
          have hpeq : p = 5 := S3 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) p hp 5 h5P hcd (by norm_num)
          rw [hpeq]; dsimp only [β]; norm_num
        · subst hc5
          exact absurd hcd (S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m p hp)
        · exact absurd (hc31 ▸ hcP) h31P
        · exact absurd (hc127 ▸ hcP) h127P
        · subst hc103
          have hp823 : 823 ≤ p := parent_ge_823_of_c103 (hP p hp).1 (hP p hp).2 (by norm_num) hcd hmin
          have hle : β p ≤ 824 / 822 := hBp.trans ((B_anti (by norm_num : 2 ≤ 823) hp823).trans (by norm_num))
          have hβc : β 103 = (104 / 103) * (824 / 822) := by dsimp only [β]; norm_num
          rw [hβc]
          have : (1 + 1 / (103 : ℚ)) * β p ≤ (1 + 1 / (103 : ℚ)) * (824 / 822) :=
            mul_le_mul_of_nonneg_left hle (by norm_num)
          linarith
        · subst hc13
          have hpeq : p = 103 := S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) p hp 103 h103P hcd (by norm_num)
          rw [hpeq]; dsimp only [β]; norm_num
        · subst hc7
          have hpeq : p = 13 := S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) p hp 13 h13P hcd (by norm_num)
          rw [hpeq]; dsimp only [β]; norm_num
        · exact absurd rfl hne
      · dsimp only [β]; norm_num
      · dsimp only [β]; norm_num
    · have h883P : 883 ∉ P := fun h883 => by
        have h17P : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 883 h883 (by norm_num)
        exact S6 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) 17 h17P (by norm_num)
      let β : ℕ → ℚ := fun p =>
        if p = 3 then 8 / 5
        else if p = 5 then 6 / 5
        else if p = 31 then 1
        else if p = 127 then 1
        else if p = 13 then (14 / 13) * (1001 / 999)
        else if p = 7 then (8 / 7) * ((14 / 13) * (1001 / 999))
        else ((p : ℚ) + 1) / ((p : ℚ) - 1)
      refine graham_contra (e0 := 3) hP (by norm_num) hm he3 E β ?_ ?_ ?_
        (fun L hLp hLz hLβ => by
          have h := zleaf_k6_bound (z := 127) (by norm_num) (by norm_num) ∅ hS_z127 hLp hLz hLβ (by simp)
          simpa using h) ?_
      · intro p hp
        dsimp only [β]
        split_ifs with h3 h5 h31 h127 h13 h7
        · subst h3; norm_num
        · subst h5; norm_num
        · exact absurd (h31 ▸ hp) h31P
        · exact absurd (h127 ▸ hp) h127P
        · subst h13; norm_num
        · subst h7; norm_num
        · exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
      · intro p hp c hcP hcd hmin hne
        have hBp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          dsimp only [β]
          split_ifs with h3 h5 h31 h127 h13 h7
          · subst h3; norm_num
          · subst h5; norm_num
          · exact absurd (h31 ▸ hp) h31P
          · exact absurd (h127 ▸ hp) h127P
          · subst h13; norm_num
          · subst h7; norm_num
          · exact le_rfl
        dsimp only [β] at hne
        split_ifs at hne with hc3 hc5 hc31 hc127 hc13 hc7
        · subst hc3
          have hpeq : p = 5 := S3 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) p hp 5 h5P hcd (by norm_num)
          rw [hpeq]; dsimp only [β]; norm_num
        · subst hc5
          exact absurd hcd (S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m p hp)
        · exact absurd (hc31 ▸ hcP) h31P
        · exact absurd (hc127 ▸ hcP) h127P
        · subst hc13
          have hp103 : p ≠ 103 := fun h => h103P (h ▸ hp)
          have hp883 : p ≠ 883 := fun h => h883P (h ▸ hp)
          have hsq13 : ¬ 13 * 13 ∣ p + 1 := S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) p hp
          have hp1000 : 1000 ≤ p := parent_ge_1000_of_c13 (hP p hp).1 (hP p hp).2 hp103 hp883
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcd hmin hsq13
          have hle : β p ≤ 1001 / 999 := hBp.trans ((B_anti (by norm_num : 2 ≤ 1000) hp1000).trans (by norm_num))
          have hβc : β 13 = (14 / 13) * (1001 / 999) := by dsimp only [β]; norm_num
          rw [hβc]
          have : (1 + 1 / (13 : ℚ)) * β p ≤ (1 + 1 / (13 : ℚ)) * (1001 / 999) :=
            mul_le_mul_of_nonneg_left hle (by norm_num)
          linarith
        · subst hc7
          have hpeq : p = 13 := S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) p hp 13 h13P hcd (by norm_num)
          rw [hpeq]; dsimp only [β]; norm_num
        · exact absurd rfl hne
      · dsimp only [β]; norm_num
      · dsimp only [β]; norm_num
  · have h181P : 181 ∉ P := fun h181 =>
      h13P (S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 h181 (by norm_num))
    let β : ℕ → ℚ := fun p =>
      if p = 3 then 8 / 5
      else if p = 5 then 6 / 5
      else if p = 127 then 1
      else if p = 7 then (8 / 7) * (224 / 222)
      else if p = 61 then (62 / 61) * (488 / 486)
      else if p = 31 then (32 / 31) * ((62 / 61) * (488 / 486))
      else ((p : ℚ) + 1) / ((p : ℚ) - 1)
    refine graham_contra (e0 := 3) hP (by norm_num) hm he3 E β ?_ ?_ ?_
      (fun L hLp hLz hLβ => by
        have h := zleaf_k6_bound (z := 127) (by norm_num) (by norm_num) ∅ hS_z127 hLp hLz hLβ (by simp)
        simpa using h) ?_
    · intro p hp
      dsimp only [β]
      split_ifs with h3 h5 h127 h7 h61 h31
      · subst h3; norm_num
      · subst h5; norm_num
      · exact absurd (h127 ▸ hp) h127P
      · subst h7; norm_num
      · subst h61; norm_num
      · subst h31; norm_num
      · exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
    · intro p hp c hcP hcd hmin hne
      have hBp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        dsimp only [β]
        split_ifs with h3 h5 h127 h7 h61 h31
        · subst h3; norm_num
        · subst h5; norm_num
        · exact absurd (h127 ▸ hp) h127P
        · subst h7; norm_num
        · subst h61; norm_num
        · subst h31; norm_num
        · exact le_rfl
      dsimp only [β] at hne
      split_ifs at hne with hc3 hc5 hc127 hc7 hc61 hc31
      · subst hc3
        have hpeq : p = 5 := S3 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) p hp 5 h5P hcd (by norm_num)
        rw [hpeq]; dsimp only [β]; norm_num
      · subst hc5
        exact absurd hcd (S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m p hp)
      · exact absurd (hc127 ▸ hcP) h127P
      · subst hc7
        have hp13 : p ≠ 13 := fun h => h13P (h ▸ hp)
        have hp181 : p ≠ 181 := fun h => h181P (h ▸ hp)
        have hsq7 : ¬ 7 * 7 ∣ p + 1 := S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) p hp
        have hp223 : 223 ≤ p := parent_ge_223_of_c7 (hP p hp).1 (hP p hp).2 hp13 hp181
          (by norm_num) (by norm_num) hcd hmin hsq7
        have hle : β p ≤ 224 / 222 := hBp.trans ((B_anti (by norm_num : 2 ≤ 223) hp223).trans (by norm_num))
        have hβc : β 7 = (8 / 7) * (224 / 222) := by dsimp only [β]; norm_num
        rw [hβc]
        have : (1 + 1 / (7 : ℚ)) * β p ≤ (1 + 1 / (7 : ℚ)) * (224 / 222) :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
        linarith
      · subst hc61
        have hp487 : 487 ≤ p := parent_ge_487_of_c61 (hP p hp).1 (hP p hp).2 hcd
        have hle : β p ≤ 488 / 486 := hBp.trans ((B_anti (by norm_num : 2 ≤ 487) hp487).trans (by norm_num))
        have hβc : β 61 = (62 / 61) * (488 / 486) := by dsimp only [β]; norm_num
        rw [hβc]
        have : (1 + 1 / (61 : ℚ)) * β p ≤ (1 + 1 / (61 : ℚ)) * (488 / 486) :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
        linarith
      · subst hc31
        by_cases hp61 : p = 61
        · rw [hp61]; dsimp only [β]; norm_num
        · have hp487 : 487 ≤ p := parent_ge_487_of_c31 (hP p hp).1 (hP p hp).2 hp61 (by norm_num) hcd hmin
          have hle : β p ≤ 488 / 486 := hBp.trans ((B_anti (by norm_num : 2 ≤ 487) hp487).trans (by norm_num))
          have hβc : β 31 = (32 / 31) * ((62 / 61) * (488 / 486)) := by dsimp only [β]; norm_num
          rw [hβc]
          have : (1 + 1 / (31 : ℚ)) * β p ≤ (1 + 1 / (31 : ℚ)) * (488 / 486) :=
            mul_le_mul_of_nonneg_left hle (by norm_num)
          linarith
      · exact absurd rfl hne
    · dsimp only [β]; norm_num
    · dsimp only [β]; norm_num

-- Template E: z in {13, 31, 7} with m = 2 mod 4 (using zleaf_k6_j2_bound).
private theorem kill_mod2_z13 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 20 ≤ m) (he : Odd e) (he3 : 3 ≤ e) (hm2 : m % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 13 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 13 ^ e * ∏ p ∈ P, p) :
    False := by
  have hK := prime_dvd_prime_pow (e := e) (z := 13) (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 13 → c ∉ ({13} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, S2, S3, S4, -, -, -, S8⟩ := facts hP hK E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm2
  have h5P : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m
  have h7K : 7 ∣ 1 + 13 ^ e := Dvd.dvd.trans (by norm_num : 7 ∣ 13 + 1) (dvd_one_add_pow_of_odd he)
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 8 / 5
    else if p = 5 then 6 / 5
    else if p = 7 then 8 / 7
    else if p = 61 then (62 / 61) * (488 / 486)
    else if p = 31 then (32 / 31) * ((62 / 61) * (488 / 486))
    else if p = 103 then (104 / 103) * (824 / 822)
    else if p = 127 then (128 / 127) * (1001 / 999)
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  refine graham_contra (e0 := 3) hP (by norm_num) hm he3 E β ?_ ?_ ?_
    (fun L hLp hLz hLβ => by
      have h := zleaf_k6_j2_bound (z := 13) (by norm_num) (by norm_num) {103} {337}
        hS_z13 hS_z13_j2 hLp hLz hLβ
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; dsimp only [β]; norm_num)
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; dsimp only [β]; norm_num)
      simpa [β] using h) ?_
  · intro p hp
    dsimp only [β]
    split_ifs with h3 h5 h7 h61 h31 h103 h127
    · subst h3; norm_num
    · subst h5; norm_num
    · subst h7; norm_num
    · subst h61; norm_num
    · subst h31; norm_num
    · subst h103; norm_num
    · subst h127; norm_num
    · exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  · intro p hp c _ hcd hmin hne
    have hBp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      dsimp only [β]
      split_ifs with h3 h5 h7 h61 h31 h103 h127
      · subst h3; norm_num
      · subst h5; norm_num
      · subst h7; norm_num
      · subst h61; norm_num
      · subst h31; norm_num
      · subst h103; norm_num
      · subst h127; norm_num
      · exact le_rfl
    dsimp only [β] at hne
    split_ifs at hne with hc3 hc5 hc7 hc61 hc31 hc103 hc127
    · subst hc3
      have hpeq : p = 5 := S3 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) p hp 5 h5P hcd (by norm_num)
      rw [hpeq]; dsimp only [β]; norm_num
    · subst hc5
      exact absurd hcd (S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m p hp)
    · subst hc7
      exact absurd hcd (S8 7 (by norm_num) (by norm_num) (hnz (by norm_num)) h7K p hp)
    · subst hc61
      have hp487 : 487 ≤ p := parent_ge_487_of_c61 (hP p hp).1 (hP p hp).2 hcd
      have hle : β p ≤ 488 / 486 := hBp.trans ((B_anti (by norm_num : 2 ≤ 487) hp487).trans (by norm_num))
      have hβc : β 61 = (62 / 61) * (488 / 486) := by dsimp only [β]; norm_num
      rw [hβc]
      have : (1 + 1 / (61 : ℚ)) * β p ≤ (1 + 1 / (61 : ℚ)) * (488 / 486) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
      linarith
    · subst hc31
      by_cases hp61 : p = 61
      · rw [hp61]; dsimp only [β]; norm_num
      · have hp487 : 487 ≤ p := parent_ge_487_of_c31 (hP p hp).1 (hP p hp).2 hp61 (by norm_num) hcd hmin
        have hle : β p ≤ 488 / 486 := hBp.trans ((B_anti (by norm_num : 2 ≤ 487) hp487).trans (by norm_num))
        have hβc : β 31 = (32 / 31) * ((62 / 61) * (488 / 486)) := by dsimp only [β]; norm_num
        rw [hβc]
        have : (1 + 1 / (31 : ℚ)) * β p ≤ (1 + 1 / (31 : ℚ)) * (488 / 486) :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
        linarith
    · subst hc103
      have hp823 : 823 ≤ p := parent_ge_823_of_c103 (hP p hp).1 (hP p hp).2 (by norm_num) hcd hmin
      have hle : β p ≤ 824 / 822 := hBp.trans ((B_anti (by norm_num : 2 ≤ 823) hp823).trans (by norm_num))
      have hβc : β 103 = (104 / 103) * (824 / 822) := by dsimp only [β]; norm_num
      rw [hβc]
      have : (1 + 1 / (103 : ℚ)) * β p ≤ (1 + 1 / (103 : ℚ)) * (824 / 822) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
      linarith
    · subst hc127
      have hp1000 : 1000 ≤ p := parent_ge_1000_of_c127 (hP p hp).1 (hP p hp).2 (by norm_num) hcd hmin
      have hle : β p ≤ 1001 / 999 := hBp.trans ((B_anti (by norm_num : 2 ≤ 1000) hp1000).trans (by norm_num))
      have hβc : β 127 = (128 / 127) * (1001 / 999) := by dsimp only [β]; norm_num
      rw [hβc]
      have : (1 + 1 / (127 : ℚ)) * β p ≤ (1 + 1 / (127 : ℚ)) * (1001 / 999) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
      linarith
    · exact absurd rfl hne
  · dsimp only [β]; norm_num
  · dsimp only [β]; norm_num

private theorem kill_mod2_z31_13in_103in {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h31P : 31 ∉ P) (h13P : 13 ∈ P) (h103P : 103 ∈ P) (hm : 20 ≤ m) (he3 : 3 ≤ e) (hm2 : m % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 31 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 31 ^ e * ∏ p ∈ P, p) :
    False := by
  have hK := prime_dvd_prime_pow (e := e) (z := 31) (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 31 → c ∉ ({31} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, -, -, -⟩ := facts hP hK E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm2
  have h5P : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m
  have h3P : 3 ∈ P := S1 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) 5 h5P (by norm_num)
  have h7P : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 h13P (by norm_num)
  have h61P : 61 ∉ P := fun h61 =>
    weight_kill hP E (L := [3, 5, 7, 13, 61]) (by decide) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) (by norm_num)
  have h127P : 127 ∉ P := fun h127 =>
    weight_kill hP E (L := [3, 5, 7, 13, 103, 127]) (by decide) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by norm_num)
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 8 / 5
    else if p = 5 then 6 / 5
    else if p = 31 then 1
    else if p = 61 then 1
    else if p = 127 then 1
    else if p = 991 then (992 / 991) * (7928 / 7926)
    else if p = 823 then (824 / 823) * (6584 / 6582)
    else if p = 103 then (104 / 103) * ((824 / 823) * (6584 / 6582))
    else if p = 13 then (14 / 13) * ((104 / 103) * ((824 / 823) * (6584 / 6582)))
    else if p = 7 then (8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (6584 / 6582))))
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp; dsimp only [β]
    by_cases h3 : p = 3
    · subst h3; norm_num
    rw [if_neg h3]; by_cases h5 : p = 5
    · subst h5; norm_num
    rw [if_neg h5]; by_cases h31 : p = 31
    · exact absurd (h31 ▸ hp) h31P
    rw [if_neg h31]; by_cases h61 : p = 61
    · exact absurd (h61 ▸ hp) h61P
    rw [if_neg h61]; by_cases h127 : p = 127
    · exact absurd (h127 ▸ hp) h127P
    rw [if_neg h127]; by_cases h991 : p = 991
    · subst h991; norm_num
    rw [if_neg h991]; by_cases h823 : p = 823
    · subst h823; norm_num
    rw [if_neg h823]; by_cases h103 : p = 103
    · subst h103; norm_num
    rw [if_neg h103]; by_cases h13 : p = 13
    · subst h13; norm_num
    rw [if_neg h13]; by_cases h7 : p = 7
    · subst h7; norm_num
    rw [if_neg h7]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  refine graham_contra (e0 := 3) (zB := ((1 * ((992 / 991) * (7928 / 7926))) * (1984 / 1982)) *
      (((7688 / 7686) * (15376 / 15374)) * ((31 : ℚ) ^ 3 / ((31 : ℚ) ^ 3 - 3))))
    hP (by norm_num) hm he3 E β hB ?_ ?_
    (fun L hLp hLz hLβ => by
      have h := zleaf_k6_j2_bound (z := 31) (by norm_num) (by norm_num) {61, 991} {7687}
        hS_z31 hS_z31_j2 hLp hLz hLβ
        (fun q hq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> (dsimp only [β]; norm_num))
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; dsimp only [β]; norm_num)
      refine h.trans (le_of_eq ?_)
      rw [Finset.prod_pair (by norm_num), Finset.prod_singleton]
      dsimp only [β]; norm_num) ?_
  · intro p hp c hcP hcd hmin hne
    have hBp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := (hB p hp).2
    dsimp only [β] at hne
    by_cases hc3 : c = 3
    · subst hc3
      have hpeq : p = 5 := S3 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) p hp 5 h5P hcd (by norm_num)
      rw [hpeq]; dsimp only [β]; norm_num
    rw [if_neg hc3] at hne; by_cases hc5 : c = 5
    · subst hc5
      exact absurd hcd (S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m p hp)
    rw [if_neg hc5] at hne; by_cases hc31 : c = 31
    · exact absurd (hc31 ▸ hcP) h31P
    rw [if_neg hc31] at hne; by_cases hc61 : c = 61
    · exact absurd (hc61 ▸ hcP) h61P
    rw [if_neg hc61] at hne; by_cases hc127 : c = 127
    · exact absurd (hc127 ▸ hcP) h127P
    rw [if_neg hc127] at hne; by_cases hc991 : c = 991
    · subst hc991
      have hp7927 : 7927 ≤ p := parent_ge_7927_of_c991 (hP p hp).1 (hP p hp).2 hcd
      have hle : β p ≤ 7928 / 7926 := hBp.trans ((B_anti (by norm_num : 2 ≤ 7927) hp7927).trans (by norm_num))
      have hβc : β 991 = (992 / 991) * (7928 / 7926) := by dsimp only [β]; norm_num
      rw [hβc]
      have : (1 + 1 / (991 : ℚ)) * β p ≤ (1 + 1 / (991 : ℚ)) * (7928 / 7926) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
      linarith
    rw [if_neg hc991] at hne; by_cases hc823 : c = 823
    · subst hc823
      have hp6583 : 6583 ≤ p := parent_ge_6583_of_c823_z31 (hP p hp).1 (hP p hp).2 hcd hmin
      have hle : β p ≤ 6584 / 6582 := hBp.trans ((B_anti (by norm_num : 2 ≤ 6583) hp6583).trans (by norm_num))
      have hβc : β 823 = (824 / 823) * (6584 / 6582) := by dsimp only [β]; norm_num
      rw [hβc]
      have : (1 + 1 / (823 : ℚ)) * β p ≤ (1 + 1 / (823 : ℚ)) * (6584 / 6582) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
      linarith
    rw [if_neg hc823] at hne; by_cases hc103 : c = 103
    · subst hc103
      by_cases hp823 : p = 823
      · rw [hp823]; dsimp only [β]; norm_num
      · have hp1441 : 1441 ≤ p := parent_ge_1441_of_c103_z31 (hP p hp).1 (hP p hp).2 hp823 hcd hmin
        have hle : β p ≤ 1442 / 1440 := hBp.trans ((B_anti (by norm_num : 2 ≤ 1441) hp1441).trans (by norm_num))
        have hβc : β 103 = (104 / 103) * ((824 / 823) * (6584 / 6582)) := by dsimp only [β]; norm_num
        rw [hβc]
        have : (1 + 1 / (103 : ℚ)) * β p ≤ (1 + 1 / (103 : ℚ)) * (1442 / 1440) :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
        linarith
    rw [if_neg hc103] at hne; by_cases hc13 : c = 13
    · subst hc13
      have hpeq : p = 103 := S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) p hp 103 h103P hcd (by norm_num)
      rw [hpeq]; dsimp only [β]; norm_num
    rw [if_neg hc13] at hne; by_cases hc7 : c = 7
    · subst hc7
      have hpeq : p = 13 := S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) p hp 13 h13P hcd (by norm_num)
      rw [hpeq]; dsimp only [β]; norm_num
    rw [if_neg hc7] at hne
    exact absurd rfl hne
  · dsimp only [β]; norm_num
  · dsimp only [β]; norm_num

private theorem kill_mod2_z31_13in_103out {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h31P : 31 ∉ P) (h13P : 13 ∈ P) (h103P : 103 ∉ P) (hm : 20 ≤ m) (he3 : 3 ≤ e) (hm2 : m % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 31 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 31 ^ e * ∏ p ∈ P, p) :
    False := by
  have hK := prime_dvd_prime_pow (e := e) (z := 31) (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 31 → c ∉ ({31} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, -, -⟩ := facts hP hK E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm2
  have h5P : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m
  have h3P : 3 ∈ P := S1 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) 5 h5P (by norm_num)
  have h7P : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 h13P (by norm_num)
  have h61P : 61 ∉ P := fun h61 =>
    weight_kill hP E (L := [3, 5, 7, 13, 61]) (by decide) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) (by norm_num)
  have h883P : 883 ∉ P := fun h883 => by
    have h17P : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 883 h883 (by norm_num)
    exact S6 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) 17 h17P (by norm_num)
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 8 / 5
    else if p = 5 then 6 / 5
    else if p = 31 then 1
    else if p = 61 then 1
    else if p = 991 then (992 / 991) * (7928 / 7926)
    else if p = 127 then (128 / 127) * (2032 / 2030)
    else if p = 13 then (14 / 13) * (1001 / 999)
    else if p = 7 then (8 / 7) * ((14 / 13) * (1001 / 999))
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp; dsimp only [β]
    by_cases h3 : p = 3
    · subst h3; norm_num
    rw [if_neg h3]; by_cases h5 : p = 5
    · subst h5; norm_num
    rw [if_neg h5]; by_cases h31 : p = 31
    · exact absurd (h31 ▸ hp) h31P
    rw [if_neg h31]; by_cases h61 : p = 61
    · exact absurd (h61 ▸ hp) h61P
    rw [if_neg h61]; by_cases h991 : p = 991
    · subst h991; norm_num
    rw [if_neg h991]; by_cases h127 : p = 127
    · subst h127; norm_num
    rw [if_neg h127]; by_cases h13 : p = 13
    · subst h13; norm_num
    rw [if_neg h13]; by_cases h7 : p = 7
    · subst h7; norm_num
    rw [if_neg h7]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  refine graham_contra (e0 := 3) (zB := ((1 * ((992 / 991) * (7928 / 7926))) * (1984 / 1982)) *
      (((7688 / 7686) * (15376 / 15374)) * ((31 : ℚ) ^ 3 / ((31 : ℚ) ^ 3 - 3))))
    hP (by norm_num) hm he3 E β hB ?_ ?_
    (fun L hLp hLz hLβ => by
      have h := zleaf_k6_j2_bound (z := 31) (by norm_num) (by norm_num) {61, 991} {7687}
        hS_z31 hS_z31_j2 hLp hLz hLβ
        (fun q hq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> (dsimp only [β]; norm_num))
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; dsimp only [β]; norm_num)
      refine h.trans (le_of_eq ?_)
      rw [Finset.prod_pair (by norm_num), Finset.prod_singleton]
      dsimp only [β]; norm_num) ?_
  · intro p hp c hcP hcd hmin hne
    have hBp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := (hB p hp).2
    dsimp only [β] at hne
    by_cases hc3 : c = 3
    · subst hc3
      have hpeq : p = 5 := S3 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) p hp 5 h5P hcd (by norm_num)
      rw [hpeq]; dsimp only [β]; norm_num
    rw [if_neg hc3] at hne; by_cases hc5 : c = 5
    · subst hc5
      exact absurd hcd (S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m p hp)
    rw [if_neg hc5] at hne; by_cases hc31 : c = 31
    · exact absurd (hc31 ▸ hcP) h31P
    rw [if_neg hc31] at hne; by_cases hc61 : c = 61
    · exact absurd (hc61 ▸ hcP) h61P
    rw [if_neg hc61] at hne; by_cases hc991 : c = 991
    · subst hc991
      have hp7927 : 7927 ≤ p := parent_ge_7927_of_c991 (hP p hp).1 (hP p hp).2 hcd
      have hle : β p ≤ 7928 / 7926 := hBp.trans ((B_anti (by norm_num : 2 ≤ 7927) hp7927).trans (by norm_num))
      have hβc : β 991 = (992 / 991) * (7928 / 7926) := by dsimp only [β]; norm_num
      rw [hβc]
      have : (1 + 1 / (991 : ℚ)) * β p ≤ (1 + 1 / (991 : ℚ)) * (7928 / 7926) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
      linarith
    rw [if_neg hc991] at hne; by_cases hc127 : c = 127
    · subst hc127
      have hp2031 : 2031 ≤ p := parent_ge_2031_of_c127_z31 (hP p hp).1 (hP p hp).2 hcd hmin
      have hle : β p ≤ 2032 / 2030 := hBp.trans ((B_anti (by norm_num : 2 ≤ 2031) hp2031).trans (by norm_num))
      have hβc : β 127 = (128 / 127) * (2032 / 2030) := by dsimp only [β]; norm_num
      rw [hβc]
      have : (1 + 1 / (127 : ℚ)) * β p ≤ (1 + 1 / (127 : ℚ)) * (2032 / 2030) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
      linarith
    rw [if_neg hc127] at hne; by_cases hc13 : c = 13
    · subst hc13
      have hp103 : p ≠ 103 := fun h => h103P (h ▸ hp)
      have hp883 : p ≠ 883 := fun h => h883P (h ▸ hp)
      have hsq13 : ¬ 13 * 13 ∣ p + 1 := S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) p hp
      have hp1000 : 1000 ≤ p := parent_ge_1000_of_c13 (hP p hp).1 (hP p hp).2 hp103 hp883
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcd hmin hsq13
      have hle : β p ≤ 1001 / 999 := hBp.trans ((B_anti (by norm_num : 2 ≤ 1000) hp1000).trans (by norm_num))
      have hβc : β 13 = (14 / 13) * (1001 / 999) := by dsimp only [β]; norm_num
      rw [hβc]
      have : (1 + 1 / (13 : ℚ)) * β p ≤ (1 + 1 / (13 : ℚ)) * (1001 / 999) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
      linarith
    rw [if_neg hc13] at hne; by_cases hc7 : c = 7
    · subst hc7
      have hpeq : p = 13 := S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) p hp 13 h13P hcd (by norm_num)
      rw [hpeq]; dsimp only [β]; norm_num
    rw [if_neg hc7] at hne
    exact absurd rfl hne
  · dsimp only [β]; norm_num
  · dsimp only [β]; norm_num

private theorem kill_mod2_z31 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h31P : 31 ∉ P) (hm : 20 ≤ m) (he3 : 3 ≤ e) (hm2 : m % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 31 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 31 ^ e * ∏ p ∈ P, p) :
    False := by
  by_cases h13P : 13 ∈ P
  · by_cases h103P : 103 ∈ P
    · exact kill_mod2_z31_13in_103in hP h31P h13P h103P hm he3 hm2 E
    · exact kill_mod2_z31_13in_103out hP h31P h13P h103P hm he3 hm2 E
  · have hK := prime_dvd_prime_pow (e := e) (z := 31) (by norm_num)
    have hnz : ∀ {c : ℕ}, c ≠ 31 → c ∉ ({31} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, -, S6, -, -⟩ := facts hP hK E
    have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm2
    have h5P : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m
    have h181P : 181 ∉ P := fun h181 =>
      h13P (S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 h181 (by norm_num))
    let β : ℕ → ℚ := fun p =>
      if p = 3 then 8 / 5
      else if p = 5 then 6 / 5
      else if p = 31 then 1
      else if p = 7 then (8 / 7) * (224 / 222)
      else ((p : ℚ) + 1) / ((p : ℚ) - 1)
    refine graham_contra (e0 := 3) hP (by norm_num) hm he3 E β ?_ ?_ ?_
      (fun L hLp hLz hLβ => by
        have h := zleaf_k6_bound (z := 31) (by norm_num) (by norm_num) {61, 991} hS_z31 hLp hLz hLβ
          (fun q hq => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl <;> (dsimp only [β]; norm_num))
        simpa [β] using h) ?_
    · intro p hp
      dsimp only [β]
      split_ifs with h3 h5 h31 h7
      · subst h3; norm_num
      · subst h5; norm_num
      · exact absurd (h31 ▸ hp) h31P
      · subst h7; norm_num
      · exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
    · intro p hp c hcP hcd hmin hne
      have hBp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        dsimp only [β]
        split_ifs with h3 h5 h31 h7
        · subst h3; norm_num
        · subst h5; norm_num
        · exact absurd (h31 ▸ hp) h31P
        · subst h7; norm_num
        · exact le_rfl
      dsimp only [β] at hne
      split_ifs at hne with hc3 hc5 hc31 hc7
      · subst hc3
        have hpeq : p = 5 := S3 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) p hp 5 h5P hcd (by norm_num)
        rw [hpeq]; dsimp only [β]; norm_num
      · subst hc5
        exact absurd hcd (S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m p hp)
      · exact absurd (hc31 ▸ hcP) h31P
      · subst hc7
        have hp13 : p ≠ 13 := fun h => h13P (h ▸ hp)
        have hp181 : p ≠ 181 := fun h => h181P (h ▸ hp)
        have hsq7 : ¬ 7 * 7 ∣ p + 1 := S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) p hp
        have hp223 : 223 ≤ p := parent_ge_223_of_c7 (hP p hp).1 (hP p hp).2 hp13 hp181
          (by norm_num) (by norm_num) hcd hmin hsq7
        have hle : β p ≤ 224 / 222 := hBp.trans ((B_anti (by norm_num : 2 ≤ 223) hp223).trans (by norm_num))
        have hβc : β 7 = (8 / 7) * (224 / 222) := by dsimp only [β]; norm_num
        rw [hβc]
        have : (1 + 1 / (7 : ℚ)) * β p ≤ (1 + 1 / (7 : ℚ)) * (224 / 222) :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
        linarith
      · exact absurd rfl hne
    · dsimp only [β]; norm_num
    · dsimp only [β]; norm_num

private theorem kill_mod2_z7 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h7P : 7 ∉ P) (hm : 20 ≤ m) (he41 : 41 ≤ e) (hm2 : m % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 7 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 7 ^ e * ∏ p ∈ P, p) :
    False := by
  have hK := prime_dvd_prime_pow (e := e) (z := 7) (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 7 → c ∉ ({7} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, S2, S3, S4, -, -, -, -⟩ := facts hP hK E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm2
  have h5P : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m
  by_cases h13P : 13 ∈ P
  · let β : ℕ → ℚ := fun p =>
      if p = 3 then 8 / 5
      else if p = 5 then 6 / 5
      else if p = 7 then 1
      else if p = 13 then (14 / 13) * (104 / 102)
      else ((p : ℚ) + 1) / ((p : ℚ) - 1)
    refine graham_contra (e0 := 41) hP (by norm_num) hm he41 E β ?_ ?_ ?_
      (fun L hLp hLz hLβ => by
        have h := zleaf_k6_j2_bound (z := 7) (by norm_num) (by norm_num) {13, 223} {97}
          hS_z7 hS_z7_j2 hLp hLz hLβ
          (fun q hq => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl <;> (dsimp only [β]; norm_num))
          (fun q hq => by rw [Finset.mem_singleton.mp hq]; dsimp only [β]; norm_num)
        simpa [β] using h) ?_
    · intro p hp
      dsimp only [β]
      split_ifs with h3 h5 h7 h13
      · subst h3; norm_num
      · subst h5; norm_num
      · exact absurd (h7 ▸ hp) h7P
      · subst h13; norm_num
      · exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
    · intro p hp c hcP hcd _ hne
      have hBp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        dsimp only [β]
        split_ifs with h3 h5 h7 h13
        · subst h3; norm_num
        · subst h5; norm_num
        · exact absurd (h7 ▸ hp) h7P
        · subst h13; norm_num
        · exact le_rfl
      dsimp only [β] at hne
      split_ifs at hne with hc3 hc5 hc7 hc13
      · subst hc3
        have hpeq : p = 5 := S3 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) p hp 5 h5P hcd (by norm_num)
        rw [hpeq]; dsimp only [β]; norm_num
      · subst hc5
        exact absurd hcd (S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m p hp)
      · exact absurd (hc7 ▸ hcP) h7P
      · subst hc13
        have hp103 : 103 ≤ p := parent_ge_103_of_c13 (hP p hp).1 (hP p hp).2 hcd
        have hle : β p ≤ 104 / 102 := hBp.trans ((B_anti (by norm_num : 2 ≤ 103) hp103).trans (by norm_num))
        have hβc : β 13 = (14 / 13) * (104 / 102) := by dsimp only [β]; norm_num
        rw [hβc]
        have : (1 + 1 / (13 : ℚ)) * β p ≤ (1 + 1 / (13 : ℚ)) * (104 / 102) :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
        linarith
      · exact absurd rfl hne
    · dsimp only [β]; norm_num
    · dsimp only [β]; norm_num
  · let β : ℕ → ℚ := fun p =>
      if p = 3 then 8 / 5
      else if p = 5 then 6 / 5
      else if p = 7 then 1
      else if p = 13 then 1
      else ((p : ℚ) + 1) / ((p : ℚ) - 1)
    refine graham_contra (e0 := 41) hP (by norm_num) hm he41 E β ?_ ?_ ?_
      (fun L hLp hLz hLβ => by
        have h := zleaf_k6_bound (z := 7) (by norm_num) (by norm_num) {13, 223} hS_z7 hLp hLz hLβ
          (fun q hq => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl <;> (dsimp only [β]; norm_num))
        simpa [β] using h) ?_
    · intro p hp
      dsimp only [β]
      split_ifs with h3 h5 h7 h13
      · subst h3; norm_num
      · subst h5; norm_num
      · exact absurd (h7 ▸ hp) h7P
      · exact absurd (h13 ▸ hp) h13P
      · exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
    · intro p hp c hcP hcd _ hne
      dsimp only [β] at hne
      split_ifs at hne with hc3 hc5 hc7 hc13
      · subst hc3
        have hpeq : p = 5 := S3 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) p hp 5 h5P hcd (by norm_num)
        rw [hpeq]; dsimp only [β]; norm_num
      · subst hc5
        exact absurd hcd (S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m p hp)
      · exact absurd (hc7 ▸ hcP) h7P
      · exact absurd (hc13 ▸ hcP) h13P
      · exact absurd rfl hne
    · dsimp only [β]; norm_num
    · dsimp only [β]; norm_num

-- Section 5. Main theorem dispatching all 69 primes.

private theorem kill_c4 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (hz3 : z % 3 = 1) (hm0 : m ≠ 0) (he : Odd e)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    {p1 p2 p3 q : ℕ} (hp1 : p1.Prime) (hp12 : p1 ≠ 2) (hp1z : p1 ≠ z) (hd1 : p1 ∣ z + 1)
    (hp2 : p2.Prime) (hp22 : p2 ≠ 2) (hp2z : p2 ≠ z) (hd2 : p2 ∣ p1 + 1)
    (hp3 : p3.Prime) (hp32 : p3 ≠ 2) (hp3z : p3 ≠ z) (hd3 : p3 ∣ p2 + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z) (hq3 : 3 ∣ q + 1) (hd4 : q ∣ p3 + 1) :
    False := by
  have hK := prime_dvd_prime_pow (e := e) hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, -, -, -, -, S7, -⟩ := facts hP hK E
  have hp1P : p1 ∈ P := S7 p1 hp1 hp12 (hnz hp1z) (hd1.trans (dvd_one_add_pow_of_odd he))
  have hp2P : p2 ∈ P := S1 p2 hp2 hp22 (hnz hp2z) p1 hp1P hd2
  have hp3P : p3 ∈ P := S1 p3 hp3 hp32 (hnz hp3z) p2 hp2P hd3
  have hqP : q ∈ P := S1 q hq hq2 (hnz hqz) p3 hp3P hd4
  exact kill_consumed_mod3_any hP hz hz3 hm0 E hqP hq3 (Or.inr ⟨p3, hp3P, hd4⟩)

private theorem even_a_of_z_mod3_eq2 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (_hz5 : 5 ≤ z) (hz3 : z % 3 = 2) (he : Odd e)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p) :
    Even m := by
  by_contra hodd
  have hm_odd : Odd m := Nat.not_even_iff_odd.mp hodd
  have hK := prime_dvd_prime_pow (e := e) hz
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have h3a : 3 ∣ 2 ^ m + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow 2 1 hm_odd
    simpa using this
  have h3z : 3 ∣ 1 + z ^ e := (by omega : 3 ∣ z + 1).trans (dvd_one_add_pow_of_odd he)
  exact S_sq hP hK E Nat.prime_three (by norm_num) (hnz (by omega))
    ((mul_dvd_mul h3a h3z).mul_right _)

private theorem kill_all_ge7 {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hz7 : 7 ≤ z) (hz2100 : z < 2100)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hz7_hyp : z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d)
    (he_odd : Odd (n.factorization z))
    (hchain : ∀ F : Finset ℕ,
      (∀ p ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
        Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ z ∧ v ∣ u + 1) r p) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ (1 + z) * ∏ p ∈ F, (p + 1)) :
    padicValNat 2 n ≤ 20 := by
  by_cases ha : padicValNat 2 n ≤ 20
  · exact ha
  exfalso
  have hzmem := sieve_244_to_70 hz hz7 hz2100 hchain
  have ha20 : 20 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hz_dvd, hsimple⟩ := simple_of_unique_repeated hn0 hS
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hz_dvd, hn0⟩
  have hz2 : z ≠ 2 := ((hS z).mpr rfl).2.1
  have hzsq : z ^ 2 ∣ n := ((hS z).mpr rfl).2.2
  have he2 : 2 ≤ n.factorization z := (hz.pow_dvd_iff_le_factorization hn0).mp hzsq
  have he3 : 3 ≤ n.factorization z := by
    have := Nat.odd_iff.mp he_odd
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf hz2 hsimple
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have hzP : z ∉ P := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self z)
  have hm20 : 20 ≤ n.factorization 2 := h2_eq ▸ ha20
  have hm0 : n.factorization 2 ≠ 0 := by omega
  have h2even : z % 3 = 2 → Even (padicValNat 2 n) := fun hz3 =>
    h2_eq ▸ even_a_of_z_mod3_eq2 hP hz (by omega) hz3 he_odd E
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
  rcases hzmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- z = 7
    have he41 : 41 ≤ n.factorization 7 := (hz7_hyp rfl).1
    by_cases hm2 : n.factorization 2 % 4 = 2
    · exact kill_mod2_z7 hP hzP hm20 he41 hm2 E
    · exact kill_not_mod2_generic (e0 := 41) {13, 223} hP hz (by norm_num) (by norm_num) hzP
        hm20 he41 hm2 hS_z7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) E (by norm_num)
  · -- z = 11
    exact kill_z_mod3_2 hP hz (by norm_num) (by norm_num) hm0 (h2_eq ▸ h2even (by norm_num)) he_odd
      (pow16_odd_of_mod4_eq3 hz (by norm_num)) E
  · -- z = 13
    by_cases hm2 : n.factorization 2 % 4 = 2
    · exact kill_mod2_z13 hP hm20 he_odd he3 hm2 E
    · exact kill_not_mod2_generic (e0 := 3) {103} hP hz (by norm_num) (by norm_num) hzP
        hm20 he3 hm2 hS_z13 (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun _ => Dvd.dvd.trans (by norm_num : 7 ∣ 13 + 1) (dvd_one_add_pow_of_odd he_odd)) E (by norm_num)
  · -- z = 19
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 23
    exact kill_z_mod3_2 hP hz (by norm_num) (by norm_num) hm0 (h2_eq ▸ h2even (by norm_num)) he_odd
      (pow16_odd_of_mod4_eq3 hz (by norm_num)) E
  · -- z = 31
    by_cases hm2 : n.factorization 2 % 4 = 2
    · exact kill_mod2_z31 hP hzP hm20 he3 hm2 E
    · exact kill_not_mod2_generic (e0 := 3) {61, 991} hP hz (by norm_num) (by norm_num) hzP
        hm20 he3 hm2 hS_z31 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) E (by norm_num)
  · -- z = 37
    exact kill_c2 hP hz (by norm_num) hm0 he_odd E (p1 := 19) (q := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 41
    exact kill_z_mod3_2 hP hz (by norm_num) (by norm_num) hm0 (h2_eq ▸ h2even (by norm_num)) he_odd
      ⟨5, ⟨2, rfl⟩, by decide⟩ E
  · -- z = 43
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 47
    exact kill_z_mod3_2 hP hz (by norm_num) (by norm_num) hm0 (h2_eq ▸ h2even (by norm_num)) he_odd
      (pow16_odd_of_mod4_eq3 hz (by norm_num)) E
  · -- z = 61
    by_cases hm2 : n.factorization 2 % 4 = 2
    · exact kill_mod2_31chain {487, 1951} hP hz (by norm_num) hm20 he_odd he3 hm2
        (Or.inl (by norm_num)) hS_z61 (by decide) (by decide) E (by norm_num)
    · exact kill_not_mod2_generic (e0 := 3) {487, 1951} hP hz (by norm_num) (by norm_num) hzP
        hm20 he3 hm2 hS_z61 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) E (by norm_num)
  · -- z = 73
    exact kill_c3 hP hz (by norm_num) hm0 he_odd E (p1 := 37) (p2 := 19) (q := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 79
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 83
    exact kill_z_mod3_2 hP hz (by norm_num) (by norm_num) hm0 (h2_eq ▸ h2even (by norm_num)) he_odd
      (pow16_odd_of_mod4_eq3 hz (by norm_num)) E
  · -- z = 103
    by_cases hm2 : n.factorization 2 % 4 = 2
    · exact kill_mod2_13dvd {823} hP hz (by norm_num) hm20 he_odd he3 hm2
        (by norm_num) hS_z103 (by decide) (by decide) E (by norm_num)
    · exact kill_not_mod2_generic (e0 := 3) {823} hP hz (by norm_num) (by norm_num) hzP
        hm20 he3 hm2 hS_z103 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) E (by norm_num)
  · -- z = 127
    by_cases hm2 : n.factorization 2 % 4 = 2
    · exact kill_mod2_z127 hP hzP hm20 he3 hm2 E
    · exact kill_not_mod2_generic (e0 := 3) ∅ hP hz (by norm_num) (by norm_num) hzP
        hm20 he3 hm2 hS_z127 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) E (by norm_num)
  · -- z = 139
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 151
    exact kill_c2 hP hz (by norm_num) hm0 he_odd E (p1 := 19) (q := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 157
    exact kill_c2 hP hz (by norm_num) hm0 he_odd E (p1 := 79) (q := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 163
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 167
    exact kill_z_mod3_2 hP hz (by norm_num) (by norm_num) hm0 (h2_eq ▸ h2even (by norm_num)) he_odd
      (pow16_odd_of_mod4_eq3 hz (by norm_num)) E
  · -- z = 191
    exact kill_z_mod3_2 hP hz (by norm_num) (by norm_num) hm0 (h2_eq ▸ h2even (by norm_num)) he_odd
      (pow16_odd_of_mod4_eq3 hz (by norm_num)) E
  · -- z = 223
    by_cases hm2 : n.factorization 2 % 4 = 2
    · exact kill_mod2_7dvd {1783} hP hz (by norm_num) hm20 he_odd he3 hm2
        (by norm_num) hS_z223 (by decide) (by decide) E (by norm_num)
    · exact kill_not_mod2_generic (e0 := 3) {1783} hP hz (by norm_num) (by norm_num) hzP
        hm20 he3 hm2 hS_z223 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) E (by norm_num)
  · -- z = 277
    exact kill_c2 hP hz (by norm_num) hm0 he_odd E (p1 := 139) (q := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 307
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 311
    exact kill_z_mod3_2 hP hz (by norm_num) (by norm_num) hm0 (h2_eq ▸ h2even (by norm_num)) he_odd
      (pow16_odd_of_mod4_eq3 hz (by norm_num)) E
  · -- z = 313
    exact kill_c3 hP hz (by norm_num) hm0 he_odd E (p1 := 157) (p2 := 79) (q := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 331
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 83) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 367
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 383
    exact kill_z_mod3_2 hP hz (by norm_num) (by norm_num) hm0 (h2_eq ▸ h2even (by norm_num)) he_odd
      (pow16_odd_of_mod4_eq3 hz (by norm_num)) E
  · -- z = 433
    by_cases hm2 : n.factorization 2 % 4 = 2
    · exact kill_mod2_7dvd {3463} hP hz (by norm_num) hm20 he_odd he3 hm2
        (by norm_num) hS_z433 (by decide) (by decide) E (by norm_num)
    · exact kill_not_mod2_generic (e0 := 3) {3463} hP hz (by norm_num) (by norm_num) hzP
        hm20 he3 hm2 hS_z433 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) E (by norm_num)
  · -- z = 487
    by_cases hm2 : n.factorization 2 % 4 = 2
    · exact kill_mod2_31chain {15583} hP hz (by norm_num) hm20 he_odd he3 hm2
        (Or.inr ⟨by norm_num, by norm_num⟩) hS_z487 (by decide) (by decide) E (by norm_num)
    · exact kill_not_mod2_generic (e0 := 3) {15583} hP hz (by norm_num) (by norm_num) hzP
        hm20 he3 hm2 hS_z487 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) E (by norm_num)
  · -- z = 571
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 601
    exact kill_c2 hP hz (by norm_num) hm0 he_odd E (p1 := 43) (q := 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 607
    exact kill_c2 hP hz (by norm_num) hm0 he_odd E (p1 := 19) (q := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 613
    exact kill_c2 hP hz (by norm_num) hm0 he_odd E (p1 := 307) (q := 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 617
    exact kill_z_mod3_2 hP hz (by norm_num) (by norm_num) hm0 (h2_eq ▸ h2even (by norm_num)) he_odd
      ⟨77, ⟨38, rfl⟩, by rw [show (77 : ℕ) = 11 * 7 from rfl, pow_mul, show (16 : ZMod 617) ^ 11 = 142 from by decide]; decide⟩ E
  · -- z = 619
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 631
    exact kill_c2 hP hz (by norm_num) hm0 he_odd E (p1 := 79) (q := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 643
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 661
    exact kill_c2 hP hz (by norm_num) hm0 he_odd E (p1 := 331) (q := 83)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 733
    exact kill_c2 hP hz (by norm_num) hm0 he_odd E (p1 := 367) (q := 23)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 743
    exact kill_z_mod3_2 hP hz (by norm_num) (by norm_num) hm0 (h2_eq ▸ h2even (by norm_num)) he_odd
      (pow16_odd_of_mod4_eq3 hz (by norm_num)) E
  · -- z = 751
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 47) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 761
    exact kill_z_mod3_2 hP hz (by norm_num) (by norm_num) hm0 (h2_eq ▸ h2even (by norm_num)) he_odd
      ⟨95, ⟨47, rfl⟩, by rw [show (95 : ℕ) = 19 * 5 from rfl, pow_mul, show (16 : ZMod 761) ^ 19 = 168 from by decide]; decide⟩ E
  · -- z = 823
    by_cases hm2 : n.factorization 2 % 4 = 2
    · exact kill_mod2_z823 hP hm20 he_odd he3 hm2 E
    · exact kill_not_mod2_generic (e0 := 3) ∅ hP hz (by norm_num) (by norm_num) hzP
        hm20 he3 hm2 hS_z823 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) E (by norm_num)
  · -- z = 853
    by_cases hm2 : n.factorization 2 % 4 = 2
    · exact kill_mod2_7dvd {6823} hP hz (by norm_num) hm20 he_odd he3 hm2
        (by norm_num) hS_z853 (by decide) (by decide) E (by norm_num)
    · exact kill_not_mod2_generic (e0 := 3) {6823} hP hz (by norm_num) (by norm_num) hzP
        hm20 he3 hm2 hS_z853 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) E (by norm_num)
  · -- z = 991
    by_cases hm2 : n.factorization 2 % 4 = 2
    · exact kill_mod2_31chain {7927} hP hz (by norm_num) hm20 he_odd he3 hm2
        (Or.inl (by norm_num)) hS_z991 (by decide) (by decide) E (by norm_num)
    · exact kill_not_mod2_generic (e0 := 3) {7927} hP hz (by norm_num) (by norm_num) hzP
        hm20 he3 hm2 hS_z991 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) E (by norm_num)
  · -- z = 1021
    exact kill_c4 hP hz (by norm_num) hm0 he_odd E (p1 := 73) (p2 := 37) (p3 := 19) (q := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 1039
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 1063
    exact kill_c2 hP hz (by norm_num) hm0 he_odd E (p1 := 19) (q := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 1117
    exact kill_c2 hP hz (by norm_num) hm0 he_odd E (p1 := 43) (q := 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 1201
    exact kill_c3 hP hz (by norm_num) hm0 he_odd E (p1 := 601) (p2 := 43) (q := 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 1213
    exact kill_c3 hP hz (by norm_num) hm0 he_odd E (p1 := 607) (p2 := 19) (q := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 1231
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 1237
    exact kill_c2 hP hz (by norm_num) hm0 he_odd E (p1 := 619) (q := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 1279
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 1301
    exact kill_z_mod3_2 hP hz (by norm_num) (by norm_num) hm0 (h2_eq ▸ h2even (by norm_num)) he_odd
      ⟨325, ⟨162, rfl⟩, by rw [show (325 : ℕ) = 25 * 13 from rfl, pow_mul, show (16 : ZMod 1301) ^ 25 = 78 from by decide]; decide⟩ E
  · -- z = 1303
    exact kill_c2 hP hz (by norm_num) hm0 he_odd E (p1 := 163) (q := 41)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 1321
    exact kill_c3 hP hz (by norm_num) hm0 he_odd E (p1 := 661) (p2 := 331) (q := 83)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 1327
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 83) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 1471
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 1487
    exact kill_z_mod3_2 hP hz (by norm_num) (by norm_num) hm0 (h2_eq ▸ h2even (by norm_num)) he_odd
      (pow16_odd_of_mod4_eq3 hz (by norm_num)) E
  · -- z = 1523
    exact kill_z_mod3_2 hP hz (by norm_num) (by norm_num) hm0 (h2_eq ▸ h2even (by norm_num)) he_odd
      (pow16_odd_of_mod4_eq3 hz (by norm_num)) E
  · -- z = 1531
    exact kill_c1 hP hz (by norm_num) hm0 he_odd E (q := 383) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- z = 1663
    by_cases hm2 : n.factorization 2 % 4 = 2
    · exact kill_mod2_13dvd ∅ hP hz (by norm_num) hm20 he_odd he3 hm2
        (by norm_num) hS_z1663 (by decide) (by decide) E (by norm_num)
    · exact kill_not_mod2_generic (e0 := 3) ∅ hP hz (by norm_num) (by norm_num) hzP
        hm20 he3 hm2 hS_z1663 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) E (by norm_num)
  · -- z = 1777
    by_cases hm2 : n.factorization 2 % 4 = 2
    · exact kill_mod2_7dvd ∅ hP hz (by norm_num) hm20 he_odd he3 hm2
        (by norm_num) hS_z1777 (by decide) (by decide) E (by norm_num)
    · exact kill_not_mod2_generic (e0 := 3) ∅ hP hz (by norm_num) (by norm_num) hzP
        hm20 he3 hm2 hS_z1777 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) E (by norm_num)
  · -- z = 1783
    by_cases hm2 : n.factorization 2 % 4 = 2
    · exact kill_mod2_z1783 hP hm20 he_odd he3 hm2 E
    · exact kill_not_mod2_generic (e0 := 3) ∅ hP hz (by norm_num) (by norm_num) hzP
        hm20 he3 hm2 hS_z1783 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) E (by norm_num)
  · -- z = 1951
    by_cases hm2 : n.factorization 2 % 4 = 2
    · exact kill_mod2_31chain {15607} hP hz (by norm_num) hm20 he_odd he3 hm2
        (Or.inr ⟨by norm_num, by norm_num⟩) hS_z1951 (by decide) (by decide) E (by norm_num)
    · exact kill_not_mod2_generic (e0 := 3) {15607} hP hz (by norm_num) (by norm_num) hzP
        hm20 he3 hm2 hS_z1951 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) E (by norm_num)
  · -- z = 2053
    exact kill_c2 hP hz (by norm_num) hm0 he_odd E (p1 := 79) (q := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
-- Section 5. Structural reduction for z = 5, odd exponent e >= 41.

private theorem z5_bad_seed_divisor_requires_five {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (ha : 0 < a) (he : Odd e) (w : ℕ) (hw : w ∣ 2 ^ a + 1) (hw3 : w % 3 = 2) :
    5 ∣ w := by
  obtain ⟨q, hqp, hqw, hq3⟩ := exists_prime_mod3 w hw3
  by_cases hq5 : q = 5
  · simpa [hq5] using hqw
  exfalso
  have hK := prime_dvd_prime_pow (e := e) (z := 5) (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hqd := hqw.trans hw
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
    have h := (Nat.dvd_add_right hpow).mp hqd
    norm_num at h
  obtain ⟨-, hseed, -, -, -, -, -, hcore⟩ := facts hP hK E
  have hqP := hseed q hqp hq2 (hnz hq5) hqd
  have h3 : 3 ∣ 1 + 5 ^ e := (by norm_num : 3 ∣ 5 + 1).trans (dvd_one_add_pow_of_odd he)
  exact hcore 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) h3 q hqP (by omega)

private theorem odd_of_dvd_odd_nat {a b : ℕ} (h : a ∣ b) (hb : Odd b) : Odd a := by
  obtain ⟨k, rfl⟩ := h
  exact (Nat.odd_mul.mp hb).1

private theorem z5_half_is_odd {t : ℕ}
    (hseed : ∀ w : ℕ, w ∣ 2 ^ (2 * t) + 1 → w % 3 = 2 → 5 ∣ w) : Odd t := by
  have hpow3 : 2 ^ (2 * t) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod]; norm_num
  have hseed3 : (2 ^ (2 * t) + 1) % 3 = 2 := by
    rw [Nat.add_mod, hpow3]
  have h5 := Nat.mod_eq_zero_of_dvd (hseed _ (dvd_refl _) hseed3)
  apply Nat.odd_iff.mpr
  by_contra hn
  have htwice : 2 * t = 4 * (t / 2) := by omega
  have hpow5 : 2 ^ (2 * t) % 5 = 1 := by
    rw [htwice, pow_mul, Nat.pow_mod]; norm_num
  rw [Nat.add_mod, hpow5] at h5
  norm_num at h5

private theorem z5_odd_half_seed_dvd {d t : ℕ} (ht : Odd t) (hd : d ∣ t) :
    2 ^ (2 * d) + 1 ∣ 2 ^ (2 * t) + 1 := by
  obtain ⟨j, hj⟩ := hd
  have hjd : j ∣ t := ⟨d, by simpa [mul_comm] using hj⟩
  have hjo : Odd j := odd_of_dvd_odd_nat hjd ht
  have hpow : (2 : ℕ) ^ (2 * t) = (2 ^ (2 * d)) ^ j := by
    rw [show 2 * t = (2 * d) * j by rw [hj]; ring, pow_mul]
  simpa only [hpow, one_pow] using Odd.nat_add_dvd_pow_add_pow (2 ^ (2 * d)) 1 hjo

private theorem power_two_mod_fifteen (k : ℕ) : (2 : ℕ) ^ k % 15 = 2 ^ (k % 4) % 15 := by
  conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul]
  simp [Nat.mul_mod, Nat.pow_mod]

private theorem z5_odd_divisor_class {d t : ℕ} (ht : Odd t) (hd : d ∣ t)
    (hseed : ∀ w : ℕ, w ∣ 2 ^ (2 * t) + 1 → w % 3 = 2 → 5 ∣ w) :
    d % 8 = 1 ∨ d % 8 = 3 := by
  have hdo : d % 2 = 1 := Nat.odd_iff.mp (odd_of_dvd_odd_nat hd ht)
  by_contra hclass
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = 2 * k + 1 := ⟨d / 2, by omega⟩
  have hk : k % 4 = 2 ∨ k % 4 = 3 := by omega
  let x : ℕ := 2 ^ k
  have hx : 0 < x := by dsimp [x]; positivity
  obtain ⟨y, hy⟩ : ∃ y : ℕ, x = y + 1 := ⟨x - 1, by omega⟩
  let plus := (y + 1) ^ 2 + (y + 2) ^ 2
  let minus := (y + 1) ^ 2 + y ^ 2
  have hfactor : 2 ^ (2 * (2 * k + 1)) + 1 = plus * minus := by
    rw [show 2 * (2 * k + 1) = k * 4 + 2 by omega, pow_add, pow_mul]
    change x ^ 4 * 2 ^ 2 + 1 = plus * minus
    rw [hy]
    dsimp [plus, minus]
    ring
  have hs : 2 ^ (2 * (2 * k + 1)) + 1 ∣ 2 ^ (2 * t) + 1 := z5_odd_half_seed_dvd ht hd
  rcases hk with hk | hk
  · have hx4 : x % 15 = 4 := by
      change (2 : ℕ) ^ k % 15 = 4
      rw [power_two_mod_fifteen, hk]; norm_num
    have h1 : (y + 1) % 15 = 4 := by omega
    have h2 : (y + 2) % 15 = 5 := by omega
    have hs1 : (y + 1) ^ 2 % 15 = 1 := by rw [Nat.pow_mod, h1]
    have hs2 : (y + 2) ^ 2 % 15 = 10 := by rw [Nat.pow_mod, h2]
    have hm : plus % 15 = 11 := by
      change ((y + 1) ^ 2 + (y + 2) ^ 2) % 15 = 11
      rw [Nat.add_mod, hs1, hs2]
    have hdvd : plus ∣ 2 ^ (2 * (2 * k + 1)) + 1 := ⟨minus, hfactor⟩
    have h5 := Nat.mod_eq_zero_of_dvd (hseed plus (hdvd.trans hs) (by omega))
    omega
  · have hx8 : x % 15 = 8 := by
      change (2 : ℕ) ^ k % 15 = 8
      rw [power_two_mod_fifteen, hk]; norm_num
    have h1 : (y + 1) % 15 = 8 := by omega
    have h2 : y % 15 = 7 := by omega
    have hs1 : (y + 1) ^ 2 % 15 = 4 := by rw [Nat.pow_mod, h1]
    have hs2 : y ^ 2 % 15 = 4 := by rw [Nat.pow_mod, h2]
    have hm : minus % 15 = 8 := by
      change ((y + 1) ^ 2 + y ^ 2) % 15 = 8
      rw [Nat.add_mod, hs1, hs2]
    have hdvd : minus ∣ 2 ^ (2 * (2 * k + 1)) + 1 := ⟨plus, by rw [hfactor, mul_comm]⟩
    have h5 := Nat.mod_eq_zero_of_dvd (hseed minus (hdvd.trans hs) (by omega))
    omega

private theorem power_five_mod_nine (k : ℕ) : (5 : ℕ) ^ k % 9 = 5 ^ (k % 6) % 9 := by
  conv_lhs => rw [← Nat.mod_add_div k 6, pow_add, pow_mul]
  simp [Nat.mul_mod, Nat.pow_mod]

private theorem z5_odd_divisor_mod_six {a e d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (he : Odd e) (hd : d ∣ e) : d % 6 = 1 := by
  have hdo_odd : Odd d := odd_of_dvd_odd_nat hd he
  have hdo : d % 2 = 1 := Nat.odd_iff.mp hdo_odd
  have hK := prime_dvd_prime_pow (e := e) (z := 5) (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, -, -, -, -, -, S7, hcore⟩ := facts hP hK E
  obtain ⟨w, hw⟩ := hd
  have hwo : Odd w := odd_of_dvd_odd_nat ⟨d, by rw [mul_comm]; exact hw⟩ he
  have hdvd_e : 1 + 5 ^ d ∣ 1 + 5 ^ e := by
    have hpow : (5 : ℕ) ^ e = (5 ^ d) ^ w := by rw [hw, pow_mul]
    rw [hpow, add_comm 1, add_comm 1]
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (5 ^ d) 1 hwo
  have h3e : 3 ∣ 1 + 5 ^ e := (by norm_num : 3 ∣ 5 + 1).trans (dvd_one_add_pow_of_odd he)
  have hnot3 : d % 6 ≠ 3 := by
    intro h3
    have h3d : 3 ∣ d := by omega
    obtain ⟨u, hu⟩ := h3d
    have huo : Odd u := odd_of_dvd_odd_nat ⟨3, by rw [mul_comm]; exact hu⟩ hdo_odd
    have h126 : 1 + 5 ^ 3 ∣ 1 + 5 ^ d := by
      have hpow : (5 : ℕ) ^ d = (5 ^ 3) ^ u := by rw [hu, pow_mul]
      rw [hpow, add_comm 1, add_comm 1]
      simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (5 ^ 3) 1 huo
    have h9 : 3 * 3 ∣ 1 + 5 ^ e := ((by norm_num : 3 * 3 ∣ 1 + 5 ^ 3).trans h126).trans hdvd_e
    exact S_sq hP hK E Nat.prime_three (by norm_num) (hnz (by norm_num)) ((h9.mul_left _).mul_right _)
  have hnot5 : d % 6 ≠ 5 := by
    intro h5
    have hmod9 : (1 + 5 ^ d) % 9 = 3 := by
      rw [Nat.add_mod, power_five_mod_nine, h5]; norm_num
    have hmod2 : (1 + 5 ^ d) % 2 = 0 := by
      have : 5 ^ d % 2 = 1 := odd_pow_mod2 (by norm_num) d
      omega
    have h6 : 6 ∣ 1 + 5 ^ d := Nat.dvd_of_mod_eq_zero (by omega)
    let Q := (1 + 5 ^ d) / 6
    have hQeq : 6 * Q = 1 + 5 ^ d := Nat.mul_div_cancel' h6
    have hQmod : Q % 3 = 2 := by omega
    obtain ⟨r, hrp, hrQ, hr3⟩ := exists_prime_mod3 Q hQmod
    have hrd : r ∣ 1 + 5 ^ e := (hrQ.trans ⟨6, by rw [mul_comm]; exact hQeq.symm⟩).trans hdvd_e
    have hr2 : r ≠ 2 := by
      rintro rfl
      have h4 : 4 ∣ 1 + 5 ^ d := by
        obtain ⟨k, hk⟩ := hrQ
        have h4' : 1 + 5 ^ d = 4 * (3 * k) := by omega
        exact ⟨3 * k, h4'⟩
      have h5d4 : 5 ^ d % 4 = 1 := by
        have : ∀ j : ℕ, 5 ^ j % 4 = 1 := fun j => by
          induction j with
          | zero => norm_num
          | succ j ih => rw [pow_succ, Nat.mul_mod, ih]
        exact this d
      omega
    have hr5 : r ≠ 5 := by
      rintro rfl
      have he0 : e ≠ 0 := by intro h0; rw [h0] at he; exact (by norm_num : ¬ Odd 0) he
      have h51 : 5 ∣ 1 := (Nat.dvd_add_left (dvd_pow_self 5 he0)).mp hrd
      norm_num at h51
    have hrP : r ∈ P := S7 r hrp hr2 (hnz hr5) hrd
    exact hcore 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) h3e r hrP (by omega)
  omega

-- Section 6. Zero-case-split Graham-weight proof of not (3 | t) for z = 5, odd e >= 41, a = 2 * t >= 20.

private theorem zleaf_z5_j4_bound (S1 S2 S3 S4 : Finset ℕ)
    (hS1 : ∀ k ∈ Finset.Icc 1 8, (2 ^ k * 5 - 1).Prime → 2 ^ k * 5 - 1 ∈ S1)
    (hS2 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 5 ^ 2 - 1).Prime → 2 ^ k * 5 ^ 2 - 1 ∈ S2)
    (hS3 : ∀ k ∈ Finset.Icc 1 4, (2 ^ k * 5 ^ 3 - 1).Prime → 2 ^ k * 5 ^ 3 - 1 ∈ S3)
    (hS4 : ∀ k ∈ Finset.Icc 1 2, (2 ^ k * 5 ^ 4 - 1).Prime → 2 ^ k * 5 ^ 4 - 1 ∈ S4)
    {L : Finset ℕ} {β : ℕ → ℚ}
    (hLp : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hLz : ∀ q ∈ L, 5 ∣ q + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hS1_1 : ∀ q ∈ S1, 1 ≤ β q) (hS2_1 : ∀ q ∈ S2, 1 ≤ β q)
    (hS3_1 : ∀ q ∈ S3, 1 ≤ β q) (hS4_1 : ∀ q ∈ S4, 1 ≤ β q) :
    ∏ q ∈ L, β q ≤
      (((∏ q ∈ S1, β q) * (1280 / 1278)) *
       ((∏ q ∈ S2, β q) * (1600 / 1598))) *
      (((∏ q ∈ S3, β q) * (2000 / 1998)) *
       (((∏ q ∈ S4, β q) * (2500 / 2498)) *
        ((5 : ℚ) ^ 5 / ((5 : ℚ) ^ 5 - 3)))) := by
  have hz : (5 : ℕ).Prime := by norm_num
  have hkj : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 5 ^ j :=
    fun q hq => leaf_decomp hz (by norm_num) (hLp q hq).1 (hLp q hq).2 (hLz q hq).1 (hLz q hq).2
  have layer : ∀ (j K : ℕ) (S : Finset ℕ) (A : Finset ℕ),
      1 ≤ j → A ⊆ L →
      (∀ q ∈ A, 5 ^ j ∣ q + 1 ∧ ¬ 5 ^ (j + 1) ∣ q + 1) →
      (∀ k ∈ Finset.Icc 1 K, (2 ^ k * 5 ^ j - 1).Prime → 2 ^ k * 5 ^ j - 1 ∈ S) →
      (∀ q ∈ S, 1 ≤ β q) → 3 ≤ 2 ^ K * 5 ^ j →
      ∏ q ∈ A, β q ≤ (∏ q ∈ S, β q) * (((2 ^ K * 5 ^ j : ℕ) : ℚ) / ((2 ^ K * 5 ^ j : ℕ) - 2)) := by
    intro j K S A hj1 hAL hAj hS hS1' hu3
    rw [← Finset.prod_filter_mul_prod_filter_not A (fun q => q ∈ S)]
    have hsm : ∏ q ∈ A.filter (fun q => q ∈ S), β q ≤ ∏ q ∈ S, β q :=
      Finset.prod_le_prod_of_subset_of_one_le (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun q hq => (hLβ q (hAL (Finset.mem_filter.mp hq).1)).1.le)
        (fun q hq _ => hS1' q hq)
    have hgt : ∏ q ∈ A.filter (fun q => ¬ q ∈ S), β q ≤
        ((2 ^ K * 5 ^ j : ℕ) : ℚ) / ((2 ^ K * 5 ^ j : ℕ) - 2) := by
      have hB : ∏ q ∈ A.filter (fun q => ¬ q ∈ S), β q ≤
          ∏ q ∈ A.filter (fun q => ¬ q ∈ S), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        Finset.prod_le_prod
          (fun q hq => (hLβ q (hAL (Finset.mem_filter.mp hq).1)).1.le)
          (fun q hq => (hLβ q (hAL (Finset.mem_filter.mp hq).1)).2)
      refine hB.trans (fiber_bound (u := 2 ^ K * 5 ^ j) hu3 _ (fun q hq => ?_))
      obtain ⟨hqA, hnotS⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, j', hk1, hj'1, heq⟩ := hkj q (hAL hqA)
      obtain ⟨hd1, hnd2⟩ := hAj q hqA
      have hj_eq : j' = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt'
        · have hle : j' + 1 ≤ j := hlt
          have hdiv : 5 ^ (j' + 1) ∣ 2 ^ k * 5 ^ j' :=
            (pow_dvd_pow 5 hle).trans (heq ▸ hd1)
          have h52k : 5 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (pow_pos hz.pos j')
            (by simpa [pow_succ'] using hdiv)
          have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h52k)
          omega
        · apply hnd2
          rw [heq]
          exact dvd_mul_of_dvd_right (pow_dvd_pow 5 hgt') _
      rw [hj_eq] at heq
      have hkgt : K < k := by
        by_contra hklt
        have hqeq : q = 2 ^ k * 5 ^ j - 1 := by omega
        exact hnotS (hqeq.symm ▸ hS k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩) (hqeq ▸ (hLp q (hAL hqA)).1))
      refine ⟨k - K, by omega, ?_⟩
      have hkeq : (k - K) + K = k := by omega
      have heq' : q + 1 = 2 ^ ((k - K) + K) * 5 ^ j := by rwa [hkeq]
      rw [heq', pow_add]
      ring
    exact mul_le_mul hsm hgt
      (Finset.prod_nonneg fun q hq => (hLβ q (hAL (Finset.mem_filter.mp hq).1)).1.le)
      (Finset.prod_nonneg fun q hq => le_trans zero_le_one (hS1' q hq))
  let L1 := L.filter (fun q => ¬ 5 ^ 2 ∣ q + 1)
  let R1 := L.filter (fun q => ¬ ¬ 5 ^ 2 ∣ q + 1)
  let L2 := R1.filter (fun q => ¬ 5 ^ 3 ∣ q + 1)
  let R2 := R1.filter (fun q => ¬ ¬ 5 ^ 3 ∣ q + 1)
  let L3 := R2.filter (fun q => ¬ 5 ^ 4 ∣ q + 1)
  let R3 := R2.filter (fun q => ¬ ¬ 5 ^ 4 ∣ q + 1)
  let L4 := R3.filter (fun q => ¬ 5 ^ 5 ∣ q + 1)
  let R4 := R3.filter (fun q => ¬ ¬ 5 ^ 5 ∣ q + 1)
  have h1 : ∏ q ∈ L1, β q ≤ (∏ q ∈ S1, β q) * (1280 / 1278) := by
    have := layer 1 8 S1 L1 (by norm_num) (Finset.filter_subset _ _)
      (fun q hq => ⟨by simpa using (hLz q (Finset.mem_filter.mp hq).1).1, (Finset.mem_filter.mp hq).2⟩)
      hS1 hS1_1 (by norm_num)
    convert this using 2; norm_num
  have h2 : ∏ q ∈ L2, β q ≤ (∏ q ∈ S2, β q) * (1600 / 1598) := by
    have := layer 2 6 S2 L2 (by norm_num)
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      (fun q hq => ⟨by simpa using (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2,
        (Finset.mem_filter.mp hq).2⟩)
      hS2 hS2_1 (by norm_num)
    convert this using 2; norm_num
  have h3 : ∏ q ∈ L3, β q ≤ (∏ q ∈ S3, β q) * (2000 / 1998) := by
    have := layer 3 4 S3 L3 (by norm_num)
      ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      (fun q hq => ⟨by simpa using (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2,
        (Finset.mem_filter.mp hq).2⟩)
      hS3 hS3_1 (by norm_num)
    convert this using 2; norm_num
  have h4 : ∏ q ∈ L4, β q ≤ (∏ q ∈ S4, β q) * (2500 / 2498) := by
    have := layer 4 2 S4 L4 (by norm_num)
      ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))))
      (fun q hq => ⟨by simpa using (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2,
        (Finset.mem_filter.mp hq).2⟩)
      hS4 hS4_1 (by norm_num)
    convert this using 2; norm_num
  have h5 : ∏ q ∈ R4, β q ≤ (5 : ℚ) ^ 5 / ((5 : ℚ) ^ 5 - 3) := by
    have hR4L : R4 ⊆ L :=
      (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
    have hB : ∏ q ∈ R4, β q ≤ ∏ q ∈ R4, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hR4L hq)).1.le) (fun q hq => (hLβ q (hR4L hq)).2)
    refine hB.trans (zleaf_bound (z := 5) (by norm_num) 5 (by norm_num) _ (fun q hq => ?_))
    obtain ⟨k, j, hk1, hj1, heq⟩ := hkj q (hR4L hq)
    have hdiv5 : 5 ^ 5 ∣ q + 1 := by simpa using (Finset.mem_filter.mp hq).2
    refine ⟨k, j, hk1, ?_, heq⟩
    by_contra hjlt
    have hle : j + 1 ≤ 5 := by omega
    have hdiv : 5 ^ (j + 1) ∣ 2 ^ k * 5 ^ j := (pow_dvd_pow 5 hle).trans (heq ▸ hdiv5)
    have h52k : 5 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (pow_pos hz.pos j)
      (by simpa [pow_succ'] using hdiv)
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h52k)
    omega
  have hsplit : ∏ q ∈ L, β q = ((∏ q ∈ L1, β q) * (∏ q ∈ L2, β q)) *
      ((∏ q ∈ L3, β q) * ((∏ q ∈ L4, β q) * (∏ q ∈ R4, β q))) := by
    have e1 := (Finset.prod_filter_mul_prod_filter_not L (fun q => ¬ 5 ^ 2 ∣ q + 1) β).symm
    have e2 := (Finset.prod_filter_mul_prod_filter_not R1 (fun q => ¬ 5 ^ 3 ∣ q + 1) β).symm
    have e3 := (Finset.prod_filter_mul_prod_filter_not R2 (fun q => ¬ 5 ^ 4 ∣ q + 1) β).symm
    have e4 := (Finset.prod_filter_mul_prod_filter_not R3 (fun q => ¬ 5 ^ 5 ∣ q + 1) β).symm
    change ∏ q ∈ L, β q = (∏ q ∈ L1, β q) * (∏ q ∈ R1, β q) at e1
    change ∏ q ∈ R1, β q = (∏ q ∈ L2, β q) * (∏ q ∈ R2, β q) at e2
    change ∏ q ∈ R2, β q = (∏ q ∈ L3, β q) * (∏ q ∈ R3, β q) at e3
    change ∏ q ∈ R3, β q = (∏ q ∈ L4, β q) * (∏ q ∈ R4, β q) at e4
    rw [e1, e2, e3, e4]; ring
  have hnn : ∀ A : Finset ℕ, A ⊆ L → 0 ≤ ∏ q ∈ A, β q :=
    fun A hA => Finset.prod_nonneg fun q hq => (hLβ q (hA hq)).1.le
  have hS1nn : 0 ≤ (∏ q ∈ S1, β q) * (1280 / 1278) :=
    mul_nonneg (Finset.prod_nonneg fun q hq => le_trans zero_le_one (hS1_1 q hq)) (by norm_num)
  have hS2nn : 0 ≤ (∏ q ∈ S2, β q) * (1600 / 1598) :=
    mul_nonneg (Finset.prod_nonneg fun q hq => le_trans zero_le_one (hS2_1 q hq)) (by norm_num)
  have hS3nn : 0 ≤ (∏ q ∈ S3, β q) * (2000 / 1998) :=
    mul_nonneg (Finset.prod_nonneg fun q hq => le_trans zero_le_one (hS3_1 q hq)) (by norm_num)
  have hS4nn : 0 ≤ (∏ q ∈ S4, β q) * (2500 / 2498) :=
    mul_nonneg (Finset.prod_nonneg fun q hq => le_trans zero_le_one (hS4_1 q hq)) (by norm_num)
  have h45 := mul_le_mul h4 h5 (hnn R4 ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))))) hS4nn
  have h345 := mul_le_mul h3 h45 (mul_nonneg (hnn L4 ((Finset.filter_subset _ _).trans
    ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))))
    (hnn R4 ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))))) hS3nn
  have h12 := mul_le_mul h1 h2 (hnn L2 ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) hS1nn
  rw [hsplit]
  exact mul_le_mul h12 h345
    (mul_nonneg (hnn L3 ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _))))
      (mul_nonneg (hnn L4 ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))))
        (hnn R4 ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))))))
    (mul_nonneg hS1nn hS2nn)

private theorem parent_step_mod3 {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hc3 : c % 3 = 1) (hc2 : c % 2 = 1) (hcd : c ∣ p + 1) :
    ∃ m : ℕ, 1 ≤ m ∧ m % 3 = 1 ∧ p + 1 = 2 * m * c := by
  have h2c : 2 * c ∣ p + 1 := two_mul_dvd_of_odd hp hp2 hc2 hcd
  obtain ⟨m, hm⟩ := h2c
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, mul_zero] at hm
    omega
  have hm3 : m % 3 = 1 := by
    have : (2 * c * m) % 3 = 2 := by rw [← hm]; omega
    have : (2 * (c % 3) * (m % 3)) % 3 = 2 := by
      simpa [Nat.mul_mod] using this
    rw [hc3] at this
    omega
  exact ⟨m, hm1, hm3, by linarith⟩

set_option maxHeartbeats 1600000 in
private theorem z5_not_three_dvd_t {t e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ht : Odd t) (hm20 : 20 ≤ 2 * t) (he41 : 41 ≤ e) (he : Odd e)
    (E : (2 ^ (2 * t) + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (2 * t + 1) * 5 ^ e * ∏ p ∈ P, p)
    (h3t : 3 ∣ t) : False := by
  have hK := prime_dvd_prime_pow (e := e) (z := 5) (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, -, S7, hcore⟩ := facts hP hK E
  have h3e : 3 ∣ 1 + 5 ^ e := (by norm_num : 3 ∣ 5 + 1).trans (dvd_one_add_pow_of_odd he)
  have h3P : 3 ∈ P := S7 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) h3e
  have hp_mod3 : ∀ p ∈ P, p ≠ 3 → p % 3 = 1 := by
    intro p hp hp3
    have hprime := (hP p hp).1
    have hnot0 : p % 3 ≠ 0 := fun h0 =>
      hp3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp (Nat.dvd_of_mod_eq_zero h0)).symm)
    have hnot2 : p % 3 ≠ 2 := fun h2 =>
      hcore 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) h3e p hp (by omega)
    omega
  have h13m : 13 ∣ 2 ^ (2 * t) + 1 :=
    (by norm_num : 13 ∣ 2 ^ (2 * 3) + 1).trans (z5_odd_half_seed_dvd ht h3t)
  have h13P : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) h13m
  have hno13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp =>
    S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) h13m p hp
  have h7eq13 : ∀ p ∈ P, 7 ∣ p + 1 → p = 13 := fun p hp h7d =>
    S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) p hp 13 h13P h7d (by norm_num)
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 4 / 3
    else if p = 13 then 14 / 13
    else if p = 7 then 16 / 13
    else if p = 73 then (74 / 73) * (1460 / 1458)
    else if p = 37 then (38 / 37) * ((74 / 73) * (1460 / 1458))
    else if p = 19 then (20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458)))
    else if p = 487 then (488 / 487) * (9740 / 9738)
    else if p = 61 then (62 / 61) * ((488 / 487) * (9740 / 9738))
    else if p = 31 then (32 / 31) * ((62 / 61) * ((488 / 487) * (9740 / 9738)))
    else if p = 313 then (314 / 313) * (2504 / 2502)
    else if p = 157 then (158 / 157) * ((314 / 313) * (2504 / 2502))
    else if p = 79 then (80 / 79) * ((158 / 157) * ((314 / 313) * (2504 / 2502)))
    else if p = 127 then (128 / 127) * (2540 / 2538)
    else if p = 397 then (398 / 397) * (12704 / 12702)
    else if p = 199 then (200 / 199) * ((398 / 397) * (12704 / 12702))
    else if p = 499 then (500 / 499) * (998 / 996)
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ_default : ∀ p : ℕ, p ∉ ({3, 13, 7, 73, 37, 19, 487, 61, 31, 313, 157, 79, 127, 397, 199, 499} : Finset ℕ) →
      β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hnot
    simp only [β, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, ↓reduceIte]
  have hBp_le : ∀ p ∈ P, β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p _
    by_cases hmem : p ∈ ({3, 13, 7, 73, 37, 19, 487, 61, 31, 313, 157, 79, 127, 397, 199, 499} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [β]; norm_num)
    · rw [hβ_default p hmem]
  refine graham_contra (e0 := 41) hP (by norm_num) hm20 he41 E β ?_ ?_ ?_
    (fun L hLp hLz hLβ => by
      have hS1 : ∀ k ∈ Finset.Icc 1 8, (2 ^ k * 5 - 1).Prime → 2 ^ k * 5 - 1 ∈ ({19, 79, 1279} : Finset ℕ) := by
        intro k hk hp; obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; interval_cases k <;> first | (norm_num at hp; done) | decide
      have hS2 : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * 5 ^ 2 - 1).Prime → 2 ^ k * 5 ^ 2 - 1 ∈ ({199} : Finset ℕ) := by
        intro k hk hp; obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; interval_cases k <;> first | (norm_num at hp; done) | decide
      have hS3 : ∀ k ∈ Finset.Icc 1 4, (2 ^ k * 5 ^ 3 - 1).Prime → 2 ^ k * 5 ^ 3 - 1 ∈ ({499, 1999} : Finset ℕ) := by
        intro k hk hp; obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; interval_cases k <;> first | (norm_num at hp; done) | decide
      have hS4 : ∀ k ∈ Finset.Icc 1 2, (2 ^ k * 5 ^ 4 - 1).Prime → 2 ^ k * 5 ^ 4 - 1 ∈ ({1249} : Finset ℕ) := by
        intro k hk hp; obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; interval_cases k <;> first | (norm_num at hp; done) | decide
      have h := zleaf_z5_j4_bound {19, 79, 1279} {199} {499, 1999} {1249}
        hS1 hS2 hS3 hS4 hLp hLz hLβ
        (fun q hq => by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl <;> (dsimp only [β]; norm_num))
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; dsimp only [β]; norm_num)
        (fun q hq => by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> (dsimp only [β]; norm_num))
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; dsimp only [β]; norm_num)
      have hP1 : ∏ q ∈ ({19, 79, 1279} : Finset ℕ), β q = β 19 * (β 79 * β 1279) := by
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      have hP2 : ∏ q ∈ ({199} : Finset ℕ), β q = β 199 := Finset.prod_singleton ..
      have hP3 : ∏ q ∈ ({499, 1999} : Finset ℕ), β q = β 499 * β 1999 := by
        rw [Finset.prod_insert (by decide), Finset.prod_singleton]
      have hP4 : ∏ q ∈ ({1249} : Finset ℕ), β q = β 1249 := Finset.prod_singleton ..
      rw [hP1, hP2, hP3, hP4] at h
      exact h) ?_
  · intro p hp
    by_cases hmem : p ∈ ({3, 13, 7, 73, 37, 19, 487, 61, 31, 313, 157, 79, 127, 397, 199, 499} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [β]; norm_num)
    · rw [hβ_default p hmem]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  · intro p hp c hcP hcd _ hne
    have hpne3 : p ≠ 3 := by
      rintro rfl
      have hcop : Nat.Coprime c 4 := (Nat.coprime_two_right.mpr ((hP c hcP).1.odd_of_ne_two (hP c hcP).2)).pow_right 2
      have := hcop.dvd_of_dvd_mul_right (by simpa using hcd : c ∣ 1 * 4)
      exact (hP c hcP).1.not_dvd_one this
    have hp3 : p % 3 = 1 := hp_mod3 p hp hpne3
    have hBp := hBp_le p hp
    by_cases hcmem : c ∈ ({3, 13, 7, 73, 37, 19, 487, 61, 31, 313, 157, 79, 127, 397, 199, 499} : Finset ℕ)
    swap
    · exact absurd (hβ_default c hcmem) hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcmem
    rcases hcmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hcd (hcore 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) h3e p hp)
    · exact absurd hcd (hno13 p hp)
    · rw [h7eq13 p hp hcd]; dsimp only [β]; norm_num
    · obtain ⟨m, hm1, hm3, hpm⟩ := parent_step_mod3 (hP p hp).1 (hP p hp).2 hp3 (by norm_num) (by norm_num) hcd
      have hm10 : 10 ≤ m := by
        by_contra hlt
        have : m = 1 ∨ m = 4 ∨ m = 7 := by omega
        rcases this with rfl | rfl | rfl
        · have : p = 145 := by omega
          exact (by norm_num : ¬ Nat.Prime 145) (this ▸ (hP p hp).1)
        · have : p = 583 := by omega
          exact (by norm_num : ¬ Nat.Prime 583) (this ▸ (hP p hp).1)
        · have hp1021 : p = 1021 := by omega
          have := h7eq13 p hp (by omega)
          omega
      have hpge : 1459 ≤ p := by omega
      have hle : β p ≤ 1460 / 1458 := hBp.trans ((B_anti (by norm_num : 2 ≤ 1459) hpge).trans (by norm_num))
      have hβc : β 73 = (74 / 73) * (1460 / 1458) := by dsimp only [β]; norm_num
      rw [hβc]
      have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℚ) ≤ 1 + 1 / 73)
      linarith
    · by_cases hp73 : p = 73
      · rw [hp73]; dsimp only [β]; norm_num
      · obtain ⟨m, hm1, hm3, hpm⟩ := parent_step_mod3 (hP p hp).1 (hP p hp).2 hp3 (by norm_num) (by norm_num) hcd
        have hm4 : 4 ≤ m := by omega
        have hpge : 295 ≤ p := by omega
        have hle : β p ≤ 296 / 294 := hBp.trans ((B_anti (by norm_num : 2 ≤ 295) hpge).trans (by norm_num))
        have hβc : β 37 = (38 / 37) * ((74 / 73) * (1460 / 1458)) := by dsimp only [β]; norm_num
        rw [hβc]
        have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℚ) ≤ 1 + 1 / 37)
        linarith
    · by_cases hp37 : p = 37
      · rw [hp37]; dsimp only [β]; norm_num
      · obtain ⟨m, hm1, hm3, hpm⟩ := parent_step_mod3 (hP p hp).1 (hP p hp).2 hp3 (by norm_num) (by norm_num) hcd
        have hm4 : 4 ≤ m := by omega
        have hpge : 151 ≤ p := by omega
        have hle : β p ≤ 152 / 150 := hBp.trans ((B_anti (by norm_num : 2 ≤ 151) hpge).trans (by norm_num))
        have hβc : β 19 = (20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458))) := by dsimp only [β]; norm_num
        rw [hβc]
        have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℚ) ≤ 1 + 1 / 19)
        linarith
    · obtain ⟨m, hm1, hm3, hpm⟩ := parent_step_mod3 (hP p hp).1 (hP p hp).2 hp3 (by norm_num) (by norm_num) hcd
      have hm10 : 10 ≤ m := by
        by_contra hlt
        have : m = 1 ∨ m = 4 ∨ m = 7 := by omega
        rcases this with rfl | rfl | rfl
        · have : p = 973 := by omega
          exact (by norm_num : ¬ Nat.Prime 973) (this ▸ (hP p hp).1)
        · have : p = 3895 := by omega
          exact (by norm_num : ¬ Nat.Prime 3895) (this ▸ (hP p hp).1)
        · have : p = 6817 := by omega
          exact (by norm_num : ¬ Nat.Prime 6817) (this ▸ (hP p hp).1)
      have hpge : 9739 ≤ p := by omega
      have hle : β p ≤ 9740 / 9738 := hBp.trans ((B_anti (by norm_num : 2 ≤ 9739) hpge).trans (by norm_num))
      have hβc : β 487 = (488 / 487) * (9740 / 9738) := by dsimp only [β]; norm_num
      rw [hβc]
      have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℚ) ≤ 1 + 1 / 487)
      linarith
    · by_cases hp487 : p = 487
      · rw [hp487]; dsimp only [β]; norm_num
      · obtain ⟨m, hm1, hm3, hpm⟩ := parent_step_mod3 (hP p hp).1 (hP p hp).2 hp3 (by norm_num) (by norm_num) hcd
        have hm16 : 16 ≤ m := by
          by_contra hlt
          have : m = 1 ∨ m = 4 ∨ m = 7 ∨ m = 10 ∨ m = 13 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl
          · have : p = 121 := by omega
            exact (by norm_num : ¬ Nat.Prime 121) (this ▸ (hP p hp).1)
          · exact hp487 (by omega)
          · have : p = 853 := by omega
            have := h7eq13 p hp (by omega)
            omega
          · have : p = 1219 := by omega
            exact (by norm_num : ¬ Nat.Prime 1219) (this ▸ (hP p hp).1)
          · have : p = 1585 := by omega
            exact (by norm_num : ¬ Nat.Prime 1585) (this ▸ (hP p hp).1)
        have hpge : 1951 ≤ p := by omega
        have hle : β p ≤ 1952 / 1950 := hBp.trans ((B_anti (by norm_num : 2 ≤ 1951) hpge).trans (by norm_num))
        have hβc : β 61 = (62 / 61) * ((488 / 487) * (9740 / 9738)) := by dsimp only [β]; norm_num
        rw [hβc]
        have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℚ) ≤ 1 + 1 / 61)
        linarith
    · by_cases hp61 : p = 61
      · rw [hp61]; dsimp only [β]; norm_num
      · obtain ⟨m, hm1, hm3, hpm⟩ := parent_step_mod3 (hP p hp).1 (hP p hp).2 hp3 (by norm_num) (by norm_num) hcd
        have hm7 : 7 ≤ m := by
          by_contra hlt
          have : m = 1 ∨ m = 4 := by omega
          rcases this with rfl | rfl
          · exact hp61 (by omega)
          · have : p = 247 := by omega
            exact (by norm_num : ¬ Nat.Prime 247) (this ▸ (hP p hp).1)
        have hpge : 433 ≤ p := by omega
        have hle : β p ≤ 434 / 432 := hBp.trans ((B_anti (by norm_num : 2 ≤ 433) hpge).trans (by norm_num))
        have hβc : β 31 = (32 / 31) * ((62 / 61) * ((488 / 487) * (9740 / 9738))) := by dsimp only [β]; norm_num
        rw [hβc]
        have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℚ) ≤ 1 + 1 / 31)
        linarith
    · obtain ⟨m, hm1, hm3, hpm⟩ := parent_step_mod3 (hP p hp).1 (hP p hp).2 hp3 (by norm_num) (by norm_num) hcd
      have hm4 : 4 ≤ m := by
        by_contra hlt
        have : m = 1 := by omega
        have : p = 625 := by omega
        exact (by norm_num : ¬ Nat.Prime 625) (this ▸ (hP p hp).1)
      have hpge : 2503 ≤ p := by omega
      have hle : β p ≤ 2504 / 2502 := hBp.trans ((B_anti (by norm_num : 2 ≤ 2503) hpge).trans (by norm_num))
      have hβc : β 313 = (314 / 313) * (2504 / 2502) := by dsimp only [β]; norm_num
      rw [hβc]
      have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℚ) ≤ 1 + 1 / 313)
      linarith
    · by_cases hp313 : p = 313
      · rw [hp313]; dsimp only [β]; norm_num
      · obtain ⟨m, hm1, hm3, hpm⟩ := parent_step_mod3 (hP p hp).1 (hP p hp).2 hp3 (by norm_num) (by norm_num) hcd
        have hm4 : 4 ≤ m := by omega
        have hpge : 1255 ≤ p := by omega
        have hle : β p ≤ 1256 / 1254 := hBp.trans ((B_anti (by norm_num : 2 ≤ 1255) hpge).trans (by norm_num))
        have hβc : β 157 = (158 / 157) * ((314 / 313) * (2504 / 2502)) := by dsimp only [β]; norm_num
        rw [hβc]
        have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℚ) ≤ 1 + 1 / 157)
        linarith
    · by_cases hp157 : p = 157
      · rw [hp157]; dsimp only [β]; norm_num
      · obtain ⟨m, hm1, hm3, hpm⟩ := parent_step_mod3 (hP p hp).1 (hP p hp).2 hp3 (by norm_num) (by norm_num) hcd
        have hm4 : 4 ≤ m := by omega
        have hpge : 631 ≤ p := by omega
        have hle : β p ≤ 632 / 630 := hBp.trans ((B_anti (by norm_num : 2 ≤ 631) hpge).trans (by norm_num))
        have hβc : β 79 = (80 / 79) * ((158 / 157) * ((314 / 313) * (2504 / 2502))) := by dsimp only [β]; norm_num
        rw [hβc]
        have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℚ) ≤ 1 + 1 / 79)
        linarith
    · obtain ⟨m, hm1, hm3, hpm⟩ := parent_step_mod3 (hP p hp).1 (hP p hp).2 hp3 (by norm_num) (by norm_num) hcd
      have hm10 : 10 ≤ m := by
        by_contra hlt
        have : m = 1 ∨ m = 4 ∨ m = 7 := by omega
        rcases this with rfl | rfl | rfl
        · have : p = 253 := by omega
          exact (by norm_num : ¬ Nat.Prime 253) (this ▸ (hP p hp).1)
        · have : p = 1015 := by omega
          exact (by norm_num : ¬ Nat.Prime 1015) (this ▸ (hP p hp).1)
        · have : p = 1777 := by omega
          have := h7eq13 p hp (by omega)
          omega
      have hpge : 2539 ≤ p := by omega
      have hle : β p ≤ 2540 / 2538 := hBp.trans ((B_anti (by norm_num : 2 ≤ 2539) hpge).trans (by norm_num))
      have hβc : β 127 = (128 / 127) * (2540 / 2538) := by dsimp only [β]; norm_num
      rw [hβc]
      have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℚ) ≤ 1 + 1 / 127)
      linarith
    · obtain ⟨m, hm1, hm3, hpm⟩ := parent_step_mod3 (hP p hp).1 (hP p hp).2 hp3 (by norm_num) (by norm_num) hcd
      have hm16 : 16 ≤ m := by
        by_contra hlt
        have : m = 1 ∨ m = 4 ∨ m = 7 ∨ m = 10 ∨ m = 13 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · have : p = 793 := by omega
          exact (by norm_num : ¬ Nat.Prime 793) (this ▸ (hP p hp).1)
        · have : p = 3175 := by omega
          exact (by norm_num : ¬ Nat.Prime 3175) (this ▸ (hP p hp).1)
        · have : p = 5557 := by omega
          have := h7eq13 p hp (by omega)
          omega
        · have : p = 7939 := by omega
          exact (by norm_num : ¬ Nat.Prime 7939) (this ▸ (hP p hp).1)
        · have : p = 10321 := by omega
          exact hno13 p hp (by omega)
      have hpge : 12703 ≤ p := by omega
      have hle : β p ≤ 12704 / 12702 := hBp.trans ((B_anti (by norm_num : 2 ≤ 12703) hpge).trans (by norm_num))
      have hβc : β 397 = (398 / 397) * (12704 / 12702) := by dsimp only [β]; norm_num
      rw [hβc]
      have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℚ) ≤ 1 + 1 / 397)
      linarith
    · by_cases hp397 : p = 397
      · rw [hp397]; dsimp only [β]; norm_num
      · obtain ⟨m, hm1, hm3, hpm⟩ := parent_step_mod3 (hP p hp).1 (hP p hp).2 hp3 (by norm_num) (by norm_num) hcd
        have hm4 : 4 ≤ m := by omega
        have hpge : 1591 ≤ p := by omega
        have hle : β p ≤ 1592 / 1590 := hBp.trans ((B_anti (by norm_num : 2 ≤ 1591) hpge).trans (by norm_num))
        have hβc : β 199 = (200 / 199) * ((398 / 397) * (12704 / 12702)) := by dsimp only [β]; norm_num
        rw [hβc]
        have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℚ) ≤ 1 + 1 / 199)
        linarith
    · obtain ⟨m, hm1, hm3, hpm⟩ := parent_step_mod3 (hP p hp).1 (hP p hp).2 hp3 (by norm_num) (by norm_num) hcd
      have hpge : 997 ≤ p := by omega
      have hle : β p ≤ 998 / 996 := hBp.trans ((B_anti (by norm_num : 2 ≤ 997) hpge).trans (by norm_num))
      have hβc : β 499 = (500 / 499) * (998 / 996) := by dsimp only [β]; norm_num
      rw [hβc]
      have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℚ) ≤ 1 + 1 / 499)
      linarith
  · dsimp only [β]; norm_num
  · dsimp only [β]; norm_num

-- Section 7. Main reduction theorem.

end

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max 20 (max A1 A2), ?_⟩
  intro n hn z hz hz5 hz2100 hS hmod3 h5 h7 he_odd hsieve
  by_cases hz_eq5 : z = 5
  · subst hz_eq5
    by_cases ha : padicValNat 2 n ≤ 20
    · exact ha.trans (le_max_left ..)
    have ha20 : 20 ≤ padicValNat 2 n := by omega
    have hn0 : n ≠ 0 := hn.2.ne'
    have h2_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    obtain ⟨h5_dvd, hsimple⟩ := simple_of_unique_repeated hn0 hS
    have h5pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, h5_dvd, hn0⟩
    obtain ⟨hP, E⟩ := kernel_balance_one hn h5pf (by norm_num) hsimple
    have he41 : 41 ≤ n.factorization 5 := by
      rcases (h5 rfl).1 with h2 | h4 | h41
      · exfalso; have := Nat.odd_iff.mp he_odd; omega
      · exfalso; have := Nat.odd_iff.mp he_odd; omega
      · exact h41
    have hE2 : (2 ^ padicValNat 2 n + 1) * (1 + 5 ^ n.factorization 5) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), (p + 1) =
        2 ^ (padicValNat 2 n + 1) * 5 ^ n.factorization 5 *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), p := by
      simpa only [h2_eq] using E
    have ha_even : Even (padicValNat 2 n) :=
      even_a_of_z_mod3_eq2 hP hz (by norm_num) (by norm_num) he_odd hE2
    obtain ⟨t, ht_eq⟩ : ∃ t, padicValNat 2 n = 2 * t := by
      obtain ⟨t, ht⟩ := ha_even
      exact ⟨t, by omega⟩
    rw [ht_eq] at hE2
    have hseed := z5_bad_seed_divisor_requires_five hP hE2 (by omega) he_odd
    have ht_odd : Odd t := z5_half_is_odd hseed
    have ht_cls : ∀ d, d ∣ t → d % 8 = 1 ∨ d % 8 = 3 := fun d hd =>
      z5_odd_divisor_class ht_odd hd hseed
    have hnot3t : ¬ 3 ∣ t := fun h3t =>
      z5_not_three_dvd_t hP ht_odd (ht_eq ▸ ha20) he41 he_odd hE2 h3t
    have he_div6 : ∀ d, d ∣ n.factorization 5 → d % 6 = 1 := fun d hd =>
      z5_odd_divisor_mod_six hP hE2 he_odd hd
    rcases ht_cls t (dvd_refl t) with ht1 | ht3
    · exact (hA1 n t hn hS he41 he_odd he_div6 (h5 rfl).2 ht_eq ha20 ht1 ht_cls hnot3t hsieve).trans
        ((le_max_left ..).trans (le_max_right ..))
    · exact (hA2 n t hn hS he41 he_odd he_div6 (h5 rfl).2 ht_eq ha20 ht3 ht_cls hnot3t hsieve).trans
        ((le_max_right ..).trans (le_max_right ..))
  · have hz7 : 7 ≤ z := by
      have : z ≠ 6 := fun h => (by norm_num : ¬ Nat.Prime 6) (h ▸ hz)
      omega
    have hchain : ∀ F : Finset ℕ,
        (∀ p ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
          Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ z ∧ v ∣ u + 1) r p) →
        ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ (1 + z) * ∏ p ∈ F, (p + 1) := by
      have hs1 := (hsieve 1 (n.factorization z) one_pos he_odd (one_mul _).symm).2 1 (one_dvd _)
      simpa only [pow_one, one_mul] using hs1
    exact (kill_all_ge7 hn hz hz7 hz2100 hS h7 he_odd hchain).trans (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1
