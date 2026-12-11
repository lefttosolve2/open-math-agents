import OMAStatements.S_oeis_a354073

-- Reduction oeis-a354073.R1
-- Credit: @sunidhiashtekar
namespace OMA.R_oeis_a354073_R1

open ArithmeticFunction

/-- The previously registered perfect-number problem, OEIS A354072. -/
def H1 : Prop :=
  {n : ℕ | n.Perfect ∧ ¬ ∃ t : ℕ, 1 ≤ t ∧ sigma 1 t = n} = {8128}

/-- The residual proper multiply-perfect numbers. A local replacement may remove
one or two entire prime powers of m and insert any factor coprime to what remains. -/
def H2 : Prop :=
  ∀ m k : ℕ, 0 < m → 2 < k → sigma 1 m = k * m →
    (∀ a b t : ℕ, m = a * b → a.primeFactors.card ≤ 2 → a.Coprime b →
      0 < t → t.Coprime b → sigma 1 a ≠ k * sigma 1 t) →
    ∃ n : ℕ, 0 < n ∧ sigma 1 n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354073.main := by
  intro hperfect hproper m hm hdiv
  have hset (n : ℕ) :
      (n.Perfect ∧ ¬ ∃ t : ℕ, 1 ≤ t ∧ sigma 1 t = n) ↔ n = 8128 := by
    change n ∈ {v : ℕ | v.Perfect ∧ ¬ ∃ t : ℕ, 1 ≤ t ∧ sigma 1 t = v} ↔ _
    rw [show {v : ℕ | v.Perfect ∧ ¬ ∃ t : ℕ, 1 ≤ t ∧ sigma 1 t = v} = {8128} from hperfect]
    rfl
  constructor
  · intro himage heq
    exact ((hset m).2 heq).2 himage
  · intro hne
    by_cases hperf : m.Perfect
    · by_contra h
      exact hne ((hset m).1 ⟨hperf, h⟩)
    by_cases hm1 : m = 1
    · subst m
      exact ⟨1, by decide, by simp⟩
    obtain ⟨k, hk⟩ := hdiv
    rw [Nat.mul_comm m k] at hk
    have hlarge : m < sigma 1 m := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      have hone : 1 ≤ ∑ i ∈ m.properDivisors, i :=
        Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i)
          (Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega))
      omega
    have hk2 : k ≠ 2 := by
      intro he
      apply hperf
      rw [Nat.perfect_iff_sum_divisors_eq_two_mul hm, ← sigma_one_apply, hk, he]
    have hkm : 2 < k := by
      by_contra! hle
      have hle' : k ≤ 1 := by omega
      have := Nat.mul_le_mul_right m hle'
      simp only [one_mul] at this
      omega
    classical
    by_cases hlocal : ∃ a b t : ℕ, m = a * b ∧ a.primeFactors.card ≤ 2 ∧
        a.Coprime b ∧ 0 < t ∧ t.Coprime b ∧ sigma 1 a = k * sigma 1 t
    · obtain ⟨a, b, t, hab, _, hcop, ht, htb, hreplace⟩ := hlocal
      have hb : 0 < b := by
        by_contra! hz
        have : b = 0 := by omega
        simp [this] at hab
        omega
      refine ⟨t * b, Nat.mul_pos ht hb, ?_⟩
      rw [isMultiplicative_sigma.map_mul_of_coprime htb]
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < k)
      calc
        k * (sigma 1 t * sigma 1 b) = sigma 1 a * sigma 1 b := by rw [hreplace, Nat.mul_assoc]
        _ = sigma 1 (a * b) := (isMultiplicative_sigma.map_mul_of_coprime hcop).symm
        _ = k * m := by rw [← hab, hk]
    · apply hproper m k hm hkm hk
      intro a b t hab hcard hcop ht htb he
      exact hlocal ⟨a, b, t, hab, hcard, hcop, ht, htb, he⟩

end OMA.R_oeis_a354073_R1
