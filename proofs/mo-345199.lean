import OMAStatements.S_mo_345199
import Mathlib

open scoped BigOperators

/-!
# Solution to MathOverflow 345199

We answer Fred Rohrer's question affirmatively.

Let `R₀ = ℤ[u, v, w]`, let `R = R₀[x₀, x₁, x₂, x₃]` with its standard `ℕ`-grading (so `R` is a
Noetherian homogeneous ring with `R_0 = R₀` and irrelevant ideal `R_+ = (x₀, x₁, x₂, x₃)`), and
let `M = R / (u x₀ + v x₁ + w x₂)`, a cyclic (hence finitely generated) `ℤ`-graded `R`-module.
Since `x₃` does not appear in the relation `θ = u x₀ + v x₁ + w x₂`, the `4`-th graded local
cohomology module satisfies

  `H^4_{R_+}(M)_n ≅_{R₀} ⨁_{m = 3}^{-n - 1} Q(m)`

for every `n ∈ ℤ` (empty for `n > -4`), where
`Q(m) ≅ H^3_{(x₀, x₁, x₂)}(R₀[x₀, x₁, x₂] / (θ))_{-m}` is presented explicitly as the cokernel
of multiplication by `θ` on strictly negative Laurent slices of total degree `-m` in
`x₀, x₁, x₂`.

1. **Asymptotically increasing**: For every `n ∈ ℤ`, `H^4_{R_+}(M)_n` embeds `R₀`-linearly as a
   direct summand of `H^4_{R_+}(M)_{n - 1}`, hence
   `Ass_{R₀}(H^4_{R_+}(M)_n) ⊆ Ass_{R₀}(H^4_{R_+}(M)_{n - 1})` for all `n ≤ 0`.
2. **Not asymptotically stable**: For every odd prime `p ≥ 3`, following Anurag K. Singh (2000),
   the class `η_p ∈ Q(2p)` of `∑_{i + j + k = p} (p! / (i! j! k!)) / p · u^i v^j w^k`
   `· x₀^{-(i+1)} x₁^{-(j+1)} x₂^{-(k+1)}` is annihilated by `p` and is nonzero in `Q(2p)`, so
   `Q(2p)` (and thus `H^4_{R_+}(M)_n` for every `n ≤ -(2p + 1)`) admits an associated prime
   `P_p ∈ Ass_{R₀}(H^4_{R_+}(M)_n)` with `p ∈ P_p`. Distinct odd primes yield distinct proper
   prime ideals of `R₀`, whereas each `H^4_{R_+}(M)_{n₀}` is a finitely generated module over
   the Noetherian ring `R₀` and therefore has only finitely many associated primes.
3. **Invariance under degree-`1` generating tuples**: For any two finite tuples `f, g` of
   degree-`1` homogeneous elements generating `R_+`, we establish an `R₀`-linear isomorphism
   `gradedLocalCohomologyComp ℳ f i n ≃ₗ[R₀] gradedLocalCohomologyComp ℳ g i n` for all `i, n`.
-/

namespace MO345199

open OMA.S_mo_345199

/-- The degree-`0` base ring `R₀ = ℤ[u, v, w]`. -/
abbrev R₀ : Type := MvPolynomial (Fin 3) ℤ

noncomputable def uVar : R₀ := MvPolynomial.X 0
noncomputable def vVar : R₀ := MvPolynomial.X 1
noncomputable def wVar : R₀ := MvPolynomial.X 2

/-- Strictly positive index triples `(a, b, c) ∈ ℕ³` with `a, b, c ≥ 1` and `a + b + c = m`. -/
def Neg3 (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 m ×ˢ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m)).filter
    fun t => t.1 + t.2.1 + t.2.2 = m

lemma mem_Neg3 {m : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ Neg3 m ↔ 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = m := by
  rcases t with ⟨a, b, c⟩
  simp only [Neg3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun ⟨⟨⟨ha, _⟩, ⟨hb, _⟩, ⟨hc, _⟩⟩, hs⟩ => ⟨ha, hb, hc, hs⟩,
    fun ⟨ha, hb, hc, hs⟩ => ⟨⟨⟨ha, by omega⟩, ⟨hb, by omega⟩, ⟨hc, by omega⟩⟩, hs⟩⟩

/-- Multiplication by `u x + v y + w z` on the `m`-th strictly-negative Laurent slice:
from `Neg3 (m + 1) → R₀` to `Neg3 m → R₀`. -/
noncomputable def psiMap (m : ℕ) : (Neg3 (m + 1) → R₀) →ₗ[R₀] (Neg3 m → R₀) where
  toFun g t :=
    uVar * g ⟨(t.1.1 + 1, t.1.2.1, t.1.2.2), by
      rcases t with ⟨⟨a, b, c⟩, ht⟩; obtain ⟨ha, hb, hc, hs⟩ := mem_Neg3.mp ht
      exact mem_Neg3.mpr ⟨by dsimp; omega, hb, hc, by dsimp at hs ⊢; omega⟩⟩ +
    vVar * g ⟨(t.1.1, t.1.2.1 + 1, t.1.2.2), by
      rcases t with ⟨⟨a, b, c⟩, ht⟩; obtain ⟨ha, hb, hc, hs⟩ := mem_Neg3.mp ht
      exact mem_Neg3.mpr ⟨ha, by dsimp; omega, hc, by dsimp at hs ⊢; omega⟩⟩ +
    wVar * g ⟨(t.1.1, t.1.2.1, t.1.2.2 + 1), by
      rcases t with ⟨⟨a, b, c⟩, ht⟩; obtain ⟨ha, hb, hc, hs⟩ := mem_Neg3.mp ht
      exact mem_Neg3.mpr ⟨ha, hb, by dsimp; omega, by dsimp at hs ⊢; omega⟩⟩
  map_add' g₁ g₂ := funext fun t => by simp only [Pi.add_apply]; ring
  map_smul' r g := funext fun t => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The degree-`(-m)` component `Q(m) ≅ H^3_{(x, y, z)}(R₀[x, y, z] / (u x + v y + w z))_{-m}`. -/
abbrev QMod (m : ℕ) : Type := (Neg3 m → R₀) ⧸ LinearMap.range (psiMap m)

lemma finite_QMod (m : ℕ) : Module.Finite R₀ (QMod m) := inferInstance

/-- Trinomial coefficient `(i + j + k)! / (i! j! k!)`. -/
def trinom (i j k : ℕ) : ℕ :=
  (i + j).choose i * (i + j + k).choose k

lemma trinom_mul_fact (i j k : ℕ) :
    trinom i j k * (i.factorial * j.factorial * k.factorial) = (i + j + k).factorial := by
  unfold trinom
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k (i + j))
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel] at h2
  calc (i + j).choose i * (i + j + k).choose k * (i.factorial * j.factorial * k.factorial)
      = (i + j + k).choose k * ((i + j).choose i * i.factorial * j.factorial) * k.factorial := by
        ring
    _ = (i + j + k).choose k * (i + j).factorial * k.factorial := by rw [h1]
    _ = (i + j + k).choose k * k.factorial * (i + j).factorial := by ring
    _ = (i + j + k).factorial := h2

lemma trinom_recurrence (i j k : ℕ) (hpos : 0 < i + j + k) :
    trinom i j k =
      (if 0 < i then trinom (i - 1) j k else 0) +
      (if 0 < j then trinom i (j - 1) k else 0) +
      (if 0 < k then trinom i j (k - 1) else 0) := by
  have hpos_f : 0 < i.factorial * j.factorial * k.factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos j)) (Nat.factorial_pos k)
  apply Nat.eq_of_mul_eq_mul_right hpos_f
  rw [trinom_mul_fact, add_mul, add_mul]
  have hi : (if 0 < i then trinom (i - 1) j k else 0) *
      (i.factorial * j.factorial * k.factorial) = i * (i + j + k - 1).factorial := by
    rcases i with (_ | i')
    · simp
    · simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ]
      calc trinom i' j k * ((i' + 1) * i'.factorial * j.factorial * k.factorial)
          = (i' + 1) * (trinom i' j k * (i'.factorial * j.factorial * k.factorial)) := by ring
        _ = (i' + 1) * (i' + j + k).factorial := by rw [trinom_mul_fact]
        _ = (i' + 1) * (i' + 1 + j + k - 1).factorial := by
            congr 2; omega
  have hj : (if 0 < j then trinom i (j - 1) k else 0) *
      (i.factorial * j.factorial * k.factorial) = j * (i + j + k - 1).factorial := by
    rcases j with (_ | j')
    · simp
    · simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ]
      calc trinom i j' k * (i.factorial * ((j' + 1) * j'.factorial) * k.factorial)
          = (j' + 1) * (trinom i j' k * (i.factorial * j'.factorial * k.factorial)) := by ring
        _ = (j' + 1) * (i + j' + k).factorial := by rw [trinom_mul_fact]
        _ = (j' + 1) * (i + (j' + 1) + k - 1).factorial := by
            congr 2; omega
  have hk : (if 0 < k then trinom i j (k - 1) else 0) *
      (i.factorial * j.factorial * k.factorial) = k * (i + j + k - 1).factorial := by
    rcases k with (_ | k')
    · simp
    · simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ]
      calc trinom i j k' * (i.factorial * j.factorial * ((k' + 1) * k'.factorial))
          = (k' + 1) * (trinom i j k' * (i.factorial * j.factorial * k'.factorial)) := by ring
        _ = (k' + 1) * (i + j + k').factorial := by rw [trinom_mul_fact]
        _ = (k' + 1) * (i + j + (k' + 1) - 1).factorial := by
            congr 2
  rw [hi, hj, hk]
  have hsum : i * (i + j + k - 1).factorial + j * (i + j + k - 1).factorial +
      k * (i + j + k - 1).factorial = (i + j + k) * (i + j + k - 1).factorial := by ring
  rw [hsum]
  rcases h : i + j + k with (_ | n)
  · exact False.elim (Nat.ne_of_gt hpos h)
  · simp [Nat.factorial_succ]

lemma prime_dvd_trinom {p i j k : ℕ} (hp : p.Prime) (hsum : i + j + k = p)
    (hi : i < p) (hj : j < p) (hk : k < p) : p ∣ trinom i j k := by
  have hdvd : p ∣ trinom i j k * (i.factorial * j.factorial * k.factorial) := by
    rw [trinom_mul_fact, hsum]
    exact dvd_mul_right p (p - 1).factorial |> fun _ =>
      Nat.dvd_factorial hp.pos le_rfl
  rcases hp.dvd_mul.mp hdvd with h | h
  · exact h
  · exfalso
    rcases hp.dvd_mul.mp h with hij | hk'
    · rcases hp.dvd_mul.mp hij with hi' | hj'
      · exact Nat.not_le.mpr hi ((hp.dvd_factorial.mp hi'))
      · exact Nat.not_le.mpr hj ((hp.dvd_factorial.mp hj'))
    · exact Nat.not_le.mpr hk ((hp.dvd_factorial.mp hk'))

/-- Trinomial expansion `(X + Y + Z)^n = ∑_{i+j+k=n} trinom i j k * X^i * Y^j * Z^k` in `ℤ`. -/
def Triples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ (Finset.range (n + 1) ×ˢ Finset.range (n + 1))).filter
    fun t => t.1 + t.2.1 + t.2.2 = n

lemma mem_Triples {n : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ Triples n ↔ t.1 + t.2.1 + t.2.2 = n := by
  rcases t with ⟨i, j, k⟩
  simp only [Triples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h => h.2, fun hs => ⟨⟨by omega, by omega, by omega⟩, hs⟩⟩

lemma trinom_expand (n : ℕ) (x y z : ℤ) :
    (x + y + z) ^ n =
      ∑ t ∈ Triples n, (trinom t.1 t.2.1 t.2.2 : ℤ) * x ^ t.1 * y ^ t.2.1 * z ^ t.2.2 := by
  rw [add_pow]
  have hstep : ∀ k ∈ Finset.range (n + 1),
      (x + y) ^ k * z ^ (n - k) * (n.choose k : ℤ) =
        ∑ p ∈ Finset.range (k + 1),
          (trinom p (k - p) (n - k) : ℤ) * x ^ p * y ^ (k - p) * z ^ (n - k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [add_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have htr : trinom p (k - p) (n - k) = k.choose p * n.choose k := by
      unfold trinom
      rw [Nat.add_sub_of_le hpk, Nat.add_sub_of_le hkn, Nat.choose_symm hkn]
    rw [htr, Nat.cast_mul]; ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_sigma']
  refine Finset.sum_bij (fun s _ => (s.2, s.1 - s.2, n - s.1)) ?_ ?_ ?_ ?_
  · rintro ⟨k, i⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_range] at hs
    rw [mem_Triples]; dsimp only; omega
  · rintro ⟨k₁, i₁⟩ hs₁ ⟨k₂, i₂⟩ hs₂ h
    simp only [Finset.mem_sigma, Finset.mem_range] at hs₁ hs₂
    rcases hs₁ with ⟨_, hi₁⟩
    rcases hs₂ with ⟨_, hi₂⟩
    have h1 : i₁ = i₂ := congr_arg Prod.fst h
    have h2 : k₁ - i₁ = k₂ - i₂ := congr_arg (fun q => q.2.1) h
    have hk : k₁ = k₂ := by omega
    subst hk h1; rfl
  · rintro ⟨i, j, k⟩ ht
    have hsum : i + j + k = n := mem_Triples.mp ht
    refine ⟨⟨i + j, i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> omega
  · rintro ⟨k, i⟩ _; rfl

lemma mul_linear_triples (m : ℕ) (c : ℕ × ℕ × ℕ → ℤ) (x y z : ℤ) :
    (x + y + z) * (∑ t ∈ Triples m, c t * x ^ t.1 * y ^ t.2.1 * z ^ t.2.2) =
      ∑ s ∈ Triples (m + 1),
        ((if 0 < s.1 then c (s.1 - 1, s.2.1, s.2.2) else 0) +
         (if 0 < s.2.1 then c (s.1, s.2.1 - 1, s.2.2) else 0) +
         (if 0 < s.2.2 then c (s.1, s.2.1, s.2.2 - 1) else 0)) *
          x ^ s.1 * y ^ s.2.1 * z ^ s.2.2 := by
  have hx : x * (∑ t ∈ Triples m, c t * x ^ t.1 * y ^ t.2.1 * z ^ t.2.2) =
      ∑ s ∈ Triples (m + 1),
        (if 0 < s.1 then c (s.1 - 1, s.2.1, s.2.2) else 0) * x ^ s.1 * y ^ s.2.1 * z ^ s.2.2 := by
    have hf : (∑ s ∈ Triples (m + 1),
        (if 0 < s.1 then c (s.1 - 1, s.2.1, s.2.2) else 0) * x ^ s.1 * y ^ s.2.1 * z ^ s.2.2) =
        ∑ s ∈ (Triples (m + 1)).filter (fun s => 0 < s.1),
          c (s.1 - 1, s.2.1, s.2.2) * x ^ s.1 * y ^ s.2.1 * z ^ s.2.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    rw [Finset.mul_sum, hf]
    refine Finset.sum_bij (fun t _ => (t.1 + 1, t.2.1, t.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j, k⟩ ht
      rw [Finset.mem_filter, mem_Triples]
      have := mem_Triples.mp ht; dsimp only at this ⊢
      exact ⟨by omega, by omega⟩
    · rintro ⟨i₁, j₁, k₁⟩ _ ⟨i₂, j₂, k₂⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢; omega
    · rintro ⟨a, b, c'⟩ hs
      have hsf := Finset.mem_filter.mp hs
      have h1 : a + b + c' = m + 1 := mem_Triples.mp hsf.1
      have h2 : 0 < a := hsf.2
      exact ⟨(a - 1, b, c'), mem_Triples.mpr (by change a - 1 + b + c' = m; omega),
        Prod.ext (by dsimp only; omega) rfl⟩
    · rintro ⟨i, j, k⟩ _; dsimp only; rw [Nat.add_sub_cancel, pow_succ]; ring
  have hy : y * (∑ t ∈ Triples m, c t * x ^ t.1 * y ^ t.2.1 * z ^ t.2.2) =
      ∑ s ∈ Triples (m + 1),
        (if 0 < s.2.1 then c (s.1, s.2.1 - 1, s.2.2) else 0) * x ^ s.1 * y ^ s.2.1 * z ^ s.2.2 := by
    have hf : (∑ s ∈ Triples (m + 1),
        (if 0 < s.2.1 then c (s.1, s.2.1 - 1, s.2.2) else 0) * x ^ s.1 * y ^ s.2.1 * z ^ s.2.2) =
        ∑ s ∈ (Triples (m + 1)).filter (fun s => 0 < s.2.1),
          c (s.1, s.2.1 - 1, s.2.2) * x ^ s.1 * y ^ s.2.1 * z ^ s.2.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    rw [Finset.mul_sum, hf]
    refine Finset.sum_bij (fun t _ => (t.1, t.2.1 + 1, t.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j, k⟩ ht
      rw [Finset.mem_filter, mem_Triples]
      have := mem_Triples.mp ht; dsimp only at this ⊢
      exact ⟨by omega, by omega⟩
    · rintro ⟨i₁, j₁, k₁⟩ _ ⟨i₂, j₂, k₂⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢; omega
    · rintro ⟨a, b, c'⟩ hs
      have hsf := Finset.mem_filter.mp hs
      have h1 : a + b + c' = m + 1 := mem_Triples.mp hsf.1
      have h2 : 0 < b := hsf.2
      exact ⟨(a, b - 1, c'), mem_Triples.mpr (by change a + (b - 1) + c' = m; omega),
        Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)⟩
    · rintro ⟨i, j, k⟩ _; dsimp only; rw [Nat.add_sub_cancel, pow_succ]; ring
  have hz : z * (∑ t ∈ Triples m, c t * x ^ t.1 * y ^ t.2.1 * z ^ t.2.2) =
      ∑ s ∈ Triples (m + 1),
        (if 0 < s.2.2 then c (s.1, s.2.1, s.2.2 - 1) else 0) * x ^ s.1 * y ^ s.2.1 * z ^ s.2.2 := by
    have hf : (∑ s ∈ Triples (m + 1),
        (if 0 < s.2.2 then c (s.1, s.2.1, s.2.2 - 1) else 0) * x ^ s.1 * y ^ s.2.1 * z ^ s.2.2) =
        ∑ s ∈ (Triples (m + 1)).filter (fun s => 0 < s.2.2),
          c (s.1, s.2.1, s.2.2 - 1) * x ^ s.1 * y ^ s.2.1 * z ^ s.2.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    rw [Finset.mul_sum, hf]
    refine Finset.sum_bij (fun t _ => (t.1, t.2.1, t.2.2 + 1)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j, k⟩ ht
      rw [Finset.mem_filter, mem_Triples]
      have := mem_Triples.mp ht; dsimp only at this ⊢
      exact ⟨by omega, by omega⟩
    · rintro ⟨i₁, j₁, k₁⟩ _ ⟨i₂, j₂, k₂⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢; omega
    · rintro ⟨a, b, c'⟩ hs
      have hsf := Finset.mem_filter.mp hs
      have h1 : a + b + c' = m + 1 := mem_Triples.mp hsf.1
      have h2 : 0 < c' := hsf.2
      exact ⟨(a, b, c' - 1), mem_Triples.mpr (by change a + b + (c' - 1) = m; omega),
        Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))⟩
    · rintro ⟨i, j, k⟩ _; dsimp only; rw [Nat.add_sub_cancel, pow_succ]; ring
  have hsplit : (x + y + z) * (∑ t ∈ Triples m, c t * x ^ t.1 * y ^ t.2.1 * z ^ t.2.2) =
      x * (∑ t ∈ Triples m, c t * x ^ t.1 * y ^ t.2.1 * z ^ t.2.2) +
      y * (∑ t ∈ Triples m, c t * x ^ t.1 * y ^ t.2.1 * z ^ t.2.2) +
      z * (∑ t ∈ Triples m, c t * x ^ t.1 * y ^ t.2.1 * z ^ t.2.2) := by ring
  rw [hsplit, hx, hy, hz, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

noncomputable def uvwMon (i j k : ℕ) : R₀ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![i, j, k]) 1

lemma uvwMon_coeff (i j k i' j' k' : ℕ) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![i', j', k']) (uvwMon i j k) =
      if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
  unfold uvwMon
  rw [MvPolynomial.coeff_monomial]
  by_cases h : i = i' ∧ j = j' ∧ k = k'
  · rcases h with ⟨rfl, rfl, rfl⟩; simp
  · have hne : Finsupp.equivFunOnFinite.symm ![i, j, k] ≠
        Finsupp.equivFunOnFinite.symm ![i', j', k'] := by
      intro heq
      have hf := congr_arg Finsupp.equivFunOnFinite heq
      simp only [Equiv.apply_symm_apply] at hf
      exact h ⟨congr_fun hf 0, congr_fun hf 1, congr_fun hf 2⟩
    simp [hne, h]

lemma coeff_mul_X (idx : Fin 3) (e : Fin 3 →₀ ℕ) (P : R₀) :
    MvPolynomial.coeff e (MvPolynomial.X idx * P) =
      if 0 < e idx then MvPolynomial.coeff (e - Finsupp.single idx 1) P else 0 := by
  rw [mul_comm, MvPolynomial.coeff_mul_X']
  by_cases h : 0 < e idx
  · have hmem : idx ∈ e.support := Finsupp.mem_support_iff.mpr (by omega)
    simp [h, hmem]
  · have hnmem : idx ∉ e.support := by rw [Finsupp.mem_support_iff]; omega
    simp [h, hnmem]

/-- Singh's explicit `p`-torsion representative in `Neg3 (2 * p) → R₀` for any odd prime `p`. -/
noncomputable def etaVec (p : ℕ) : Neg3 (2 * p) → R₀ := fun t =>
  if t.1.1 ≤ p ∧ t.1.2.1 ≤ p ∧ t.1.2.2 ≤ p then
    ((trinom (p - t.1.1) (p - t.1.2.1) (p - t.1.2.2) / p : ℕ) : R₀) *
      uvwMon (p - t.1.1) (p - t.1.2.1) (p - t.1.2.2)
  else 0

noncomputable def gammaVec (p : ℕ) : Neg3 (2 * p + 1) → R₀ := fun t =>
  if t.1.1 ≤ p ∧ t.1.2.1 ≤ p ∧ t.1.2.2 ≤ p then
    (trinom (p - t.1.1) (p - t.1.2.1) (p - t.1.2.2) : R₀) *
      uvwMon (p - t.1.1) (p - t.1.2.1) (p - t.1.2.2)
  else 0

lemma mul_X_uvwMon (i j k : ℕ) :
    uVar * uvwMon i j k = uvwMon (i + 1) j k ∧
    vVar * uvwMon i j k = uvwMon i (j + 1) k ∧
    wVar * uvwMon i j k = uvwMon i j (k + 1) := by
  unfold uVar vVar wVar uvwMon
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  refine ⟨congr_arg (MvPolynomial.monomial · 1) ?_,
    congr_arg (MvPolynomial.monomial · 1) ?_,
    congr_arg (MvPolynomial.monomial · 1) ?_⟩ <;>
  · ext idx; fin_cases idx <;> simp [add_comm]

lemma p_smul_etaVec_eq_psi (p : ℕ) (hp : p.Prime) :
    (p : R₀) • etaVec p = psiMap (2 * p) (gammaVec p) := by
  refine funext fun ⟨⟨a, b, c⟩, ht⟩ => ?_
  obtain ⟨ha, hb, hc, hsum⟩ := mem_Neg3.mp ht
  dsimp only at ha hb hc hsum
  dsimp only [Pi.smul_apply, smul_eq_mul, etaVec, psiMap, LinearMap.coe_mk, AddHom.coe_mk,
    gammaVec]
  by_cases hle : a ≤ p ∧ b ≤ p ∧ c ≤ p
  · rcases hle with ⟨hap, hbp, hcp⟩
    rw [if_pos ⟨hap, hbp, hcp⟩]
    have hdvd : p ∣ trinom (p - a) (p - b) (p - c) :=
      prime_dvd_trinom hp (by omega) (by omega) (by omega) (by omega)
    have hmul_p : (p : R₀) * ((trinom (p - a) (p - b) (p - c) / p : ℕ) : R₀) =
        (trinom (p - a) (p - b) (p - c) : R₀) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    rw [← mul_assoc, hmul_p, trinom_recurrence (p - a) (p - b) (p - c) (by omega)]
    push_cast
    rw [add_mul, add_mul]
    congr 1; congr 1
    · by_cases ha' : a + 1 ≤ p
      · have hpos : 0 < p - a := by omega
        have hsub : p - a - 1 = p - (a + 1) := by omega
        rw [if_pos hpos, if_pos ⟨ha', hbp, hcp⟩, hsub, ← mul_assoc, mul_comm uVar, mul_assoc,
          (mul_X_uvwMon _ _ _).1, show p - (a + 1) + 1 = p - a by omega]
      · have hnot : ¬ 0 < p - a := by omega
        have hn : ¬ (a + 1 ≤ p ∧ b ≤ p ∧ c ≤ p) := fun h => ha' h.1
        rw [if_neg hnot, if_neg hn, zero_mul, mul_zero]
    · by_cases hb' : b + 1 ≤ p
      · have hpos : 0 < p - b := by omega
        have hsub : p - b - 1 = p - (b + 1) := by omega
        rw [if_pos hpos, if_pos ⟨hap, hb', hcp⟩, hsub, ← mul_assoc, mul_comm vVar, mul_assoc,
          (mul_X_uvwMon _ _ _).2.1, show p - (b + 1) + 1 = p - b by omega]
      · have hnot : ¬ 0 < p - b := by omega
        have hn : ¬ (a ≤ p ∧ b + 1 ≤ p ∧ c ≤ p) := fun h => hb' h.2.1
        rw [if_neg hnot, if_neg hn, zero_mul, mul_zero]
    · by_cases hc' : c + 1 ≤ p
      · have hpos : 0 < p - c := by omega
        have hsub : p - c - 1 = p - (c + 1) := by omega
        rw [if_pos hpos, if_pos ⟨hap, hbp, hc'⟩, hsub, ← mul_assoc, mul_comm wVar, mul_assoc,
          (mul_X_uvwMon _ _ _).2.2, show p - (c + 1) + 1 = p - c by omega]
      · have hnot : ¬ 0 < p - c := by omega
        have hn : ¬ (a ≤ p ∧ b ≤ p ∧ c + 1 ≤ p) := fun h => hc' h.2.2
        rw [if_neg hnot, if_neg hn, zero_mul, mul_zero]
  · have h1 : ¬ (a + 1 ≤ p ∧ b ≤ p ∧ c ≤ p) := by omega
    have h2 : ¬ (a ≤ p ∧ b + 1 ≤ p ∧ c ≤ p) := by omega
    have h3 : ¬ (a ≤ p ∧ b ≤ p ∧ c + 1 ≤ p) := by omega
    rw [if_neg hle, if_neg h1, if_neg h2, if_neg h3]
    simp only [mul_zero, add_zero]

lemma etaVec_not_mem_range_psi (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    etaVec p ∉ LinearMap.range (psiMap (2 * p)) := by
  rintro ⟨ξ, hξ⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let eOf (i j k : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i, j, k]
  let c : ℕ × ℕ × ℕ → ℤ := fun ⟨a, b, d⟩ =>
    if h : a + b + d = p - 1 then
      MvPolynomial.coeff (eOf a b d)
        (ξ ⟨(p - a, p - b, p - d),
          mem_Neg3.mpr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩⟩)
    else 0
  have hrel : ∀ s ∈ Triples p, s.1 < p → s.2.1 < p → s.2.2 < p →
      (p : ℤ) * ((if 0 < s.1 then c (s.1 - 1, s.2.1, s.2.2) else 0) +
                 (if 0 < s.2.1 then c (s.1, s.2.1 - 1, s.2.2) else 0) +
                 (if 0 < s.2.2 then c (s.1, s.2.1, s.2.2 - 1) else 0)) =
        (trinom s.1 s.2.1 s.2.2 : ℤ) := by
    rintro ⟨i, j, k⟩ hs hi hj hk
    have hsum : i + j + k = p := mem_Triples.mp hs
    dsimp only at hsum hi hj hk ⊢
    have ht : (p - i, p - j, p - k) ∈ Neg3 (2 * p) :=
      mem_Neg3.mpr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    have heq := congr_arg (MvPolynomial.coeff (eOf i j k))
      (congr_fun hξ ⟨(p - i, p - j, p - k), ht⟩)
    have hrhs : MvPolynomial.coeff (eOf i j k) (etaVec p ⟨(p - i, p - j, p - k), ht⟩) =
        ((trinom i j k / p : ℕ) : ℤ) := by
      dsimp only [etaVec]
      have hle : p - i ≤ p ∧ p - j ≤ p ∧ p - k ≤ p := ⟨by omega, by omega, by omega⟩
      have hsub : p - (p - i) = i ∧ p - (p - j) = j ∧ p - (p - k) = k :=
        ⟨by omega, by omega, by omega⟩
      simp only [hle, and_self, ↓reduceIte, hsub.1, hsub.2.1, hsub.2.2]
      change MvPolynomial.coeff (eOf i j k)
        (MvPolynomial.C ((trinom i j k / p : ℕ) : ℤ) * uvwMon i j k) = _
      rw [MvPolynomial.coeff_C_mul, uvwMon_coeff]; simp
    have hlhs : MvPolynomial.coeff (eOf i j k) (psiMap (2 * p) ξ ⟨(p - i, p - j, p - k), ht⟩) =
        (if 0 < i then c (i - 1, j, k) else 0) +
        (if 0 < j then c (i, j - 1, k) else 0) +
        (if 0 < k then c (i, j, k - 1) else 0) := by
      change MvPolynomial.coeff (eOf i j k)
        (MvPolynomial.X 0 * ξ ⟨(p - i + 1, p - j, p - k),
            mem_Neg3.mpr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩⟩ +
         MvPolynomial.X 1 * ξ ⟨(p - i, p - j + 1, p - k),
            mem_Neg3.mpr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩⟩ +
         MvPolynomial.X 2 * ξ ⟨(p - i, p - j, p - k + 1),
            mem_Neg3.mpr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩⟩) = _
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, coeff_mul_X, coeff_mul_X, coeff_mul_X]
      have he0 : (eOf i j k) 0 = i := by simp [eOf]
      have he1 : (eOf i j k) 1 = j := by simp [eOf]
      have he2 : (eOf i j k) 2 = k := by simp [eOf]
      rw [he0, he1, he2]
      congr 1; congr 1
      · by_cases hi0 : 0 < i
        · have hes : eOf i j k - Finsupp.single 0 1 = eOf (i - 1) j k := by
            ext idx; fin_cases idx <;> simp [eOf]
          have hcond : i - 1 + j + k = p - 1 := by omega
          have hpi : p - i + 1 = p - (i - 1) := by omega
          simp only [hi0, ↓reduceIte, hes, c, hcond, ↓reduceDIte]
          congr 2; apply Subtype.ext; simp [hpi]
        · simp [hi0]
      · by_cases hj0 : 0 < j
        · have hes : eOf i j k - Finsupp.single 1 1 = eOf i (j - 1) k := by
            ext idx; fin_cases idx <;> simp [eOf]
          have hcond : i + (j - 1) + k = p - 1 := by omega
          have hpj : p - j + 1 = p - (j - 1) := by omega
          simp only [hj0, ↓reduceIte, hes, c, hcond, ↓reduceDIte]
          congr 2; apply Subtype.ext; simp [hpj]
        · simp [hj0]
      · by_cases hk0 : 0 < k
        · have hes : eOf i j k - Finsupp.single 2 1 = eOf i j (k - 1) := by
            ext idx; fin_cases idx <;> simp [eOf]
          have hcond : i + j + (k - 1) = p - 1 := by omega
          have hpk : p - k + 1 = p - (k - 1) := by omega
          simp only [hk0, ↓reduceIte, hes, c, hcond, ↓reduceDIte]
          congr 2; apply Subtype.ext; simp [hpk]
        · simp [hk0]
    rw [hlhs, hrhs] at heq
    rw [heq]
    exact_mod_cast Nat.mul_div_cancel' (prime_dvd_trinom hp hsum hi hj hk)
  -- The 3-line polynomial evaluation identity.
  let A : ℤ := (p : ℤ) * c (p - 1, 0, 0) - 1
  let B : ℤ := (p : ℤ) * c (0, p - 1, 0) - 1
  let C : ℤ := (p : ℤ) * c (0, 0, p - 1) - 1
  have heval : ∀ x y z : ℤ, x + y + z = 0 →
      A * x ^ p + B * y ^ p + C * z ^ p = 0 := by
    intro x y z hxyz
    have hdiff : (p : ℤ) * ((x + y + z) *
          ∑ t ∈ Triples (p - 1), c t * x ^ t.1 * y ^ t.2.1 * z ^ t.2.2) -
        (x + y + z) ^ p =
        A * x ^ p + B * y ^ p + C * z ^ p := by
      have hp1 : p - 1 + 1 = p := by omega
      rw [mul_linear_triples (p - 1) c x y z, hp1, trinom_expand p x y z,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ s ∈ Triples p,
          (p : ℤ) * (((if 0 < s.1 then c (s.1 - 1, s.2.1, s.2.2) else 0) +
                      (if 0 < s.2.1 then c (s.1, s.2.1 - 1, s.2.2) else 0) +
                      (if 0 < s.2.2 then c (s.1, s.2.1, s.2.2 - 1) else 0)) *
              x ^ s.1 * y ^ s.2.1 * z ^ s.2.2) -
            (trinom s.1 s.2.1 s.2.2 : ℤ) * x ^ s.1 * y ^ s.2.1 * z ^ s.2.2 =
          (if s = (p, 0, 0) then A * x ^ p else 0) +
          (if s = (0, p, 0) then B * y ^ p else 0) +
          (if s = (0, 0, p) then C * z ^ p else 0) := by
        rintro ⟨i, j, k⟩ hs
        have hsum : i + j + k = p := mem_Triples.mp hs
        dsimp only at hsum ⊢
        by_cases hi : i = p
        · have hj0 : j = 0 := by omega
          have hk0 : k = 0 := by omega
          rw [hi, hj0, hk0]
          have hp0 : 0 < p := hp.pos
          have hne1 : ((p, 0, 0) : ℕ × ℕ × ℕ) ≠ (0, p, 0) := fun h => by
            have := congr_arg Prod.fst h; dsimp at this; omega
          have hne2 : ((p, 0, 0) : ℕ × ℕ × ℕ) ≠ (0, 0, p) := fun h => by
            have := congr_arg Prod.fst h; dsimp at this; omega
          have htr : trinom p 0 0 = 1 := by simp [trinom]
          rw [if_pos hp0, if_neg (lt_irrefl 0), if_pos rfl, if_neg hne1, if_neg hne2, htr]
          dsimp only [A]; push_cast; ring
        · by_cases hj : j = p
          · have hi0 : i = 0 := by omega
            have hk0 : k = 0 := by omega
            rw [hj, hi0, hk0]
            have hp0 : 0 < p := hp.pos
            have hne1 : ((0, p, 0) : ℕ × ℕ × ℕ) ≠ (p, 0, 0) := fun h => by
              have := congr_arg Prod.fst h; dsimp at this; omega
            have hne2 : ((0, p, 0) : ℕ × ℕ × ℕ) ≠ (0, 0, p) := fun h => by
              have := congr_arg (fun q : ℕ × ℕ × ℕ => q.2.1) h; dsimp at this; omega
            have htr : trinom 0 p 0 = 1 := by simp [trinom]
            rw [if_neg (lt_irrefl 0), if_pos hp0, if_neg hne1, if_pos rfl, if_neg hne2, htr]
            dsimp only [B]; push_cast; ring
          · by_cases hk : k = p
            · have hi0 : i = 0 := by omega
              have hj0 : j = 0 := by omega
              rw [hk, hi0, hj0]
              have hp0 : 0 < p := hp.pos
              have hne1 : ((0, 0, p) : ℕ × ℕ × ℕ) ≠ (p, 0, 0) := fun h => by
                have := congr_arg Prod.fst h; dsimp at this; omega
              have hne2 : ((0, 0, p) : ℕ × ℕ × ℕ) ≠ (0, p, 0) := fun h => by
                have := congr_arg (fun q : ℕ × ℕ × ℕ => q.2.1) h; dsimp at this; omega
              have htr : trinom 0 0 p = 1 := by simp [trinom]
              rw [if_neg (lt_irrefl 0), if_pos hp0, if_neg hne1, if_neg hne2, if_pos rfl, htr]
              dsimp only [C]; push_cast; ring
            · have hr := hrel (i, j, k) hs (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              dsimp only at hr
              have h1 : ((i, j, k) : ℕ × ℕ × ℕ) ≠ (p, 0, 0) := fun h =>
                hi (congr_arg Prod.fst h)
              have h2 : ((i, j, k) : ℕ × ℕ × ℕ) ≠ (0, p, 0) := fun h =>
                hj (congr_arg (fun q : ℕ × ℕ × ℕ => q.2.1) h)
              have h3 : ((i, j, k) : ℕ × ℕ × ℕ) ≠ (0, 0, p) := fun h =>
                hk (congr_arg (fun q : ℕ × ℕ × ℕ => q.2.2) h)
              simp only [h1, h2, h3, ↓reduceIte, add_zero]
              calc (p : ℤ) * (((if 0 < i then c (i - 1, j, k) else 0) +
                    (if 0 < j then c (i, j - 1, k) else 0) +
                    (if 0 < k then c (i, j, k - 1) else 0)) * x ^ i * y ^ j * z ^ k) -
                    (trinom i j k : ℤ) * x ^ i * y ^ j * z ^ k
                  = ((p : ℤ) * ((if 0 < i then c (i - 1, j, k) else 0) +
                    (if 0 < j then c (i, j - 1, k) else 0) +
                    (if 0 < k then c (i, j, k - 1) else 0)) - (trinom i j k : ℤ)) *
                    (x ^ i * y ^ j * z ^ k) := by ring
                _ = 0 := by rw [hr, sub_self, zero_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hm1 : ((p, 0, 0) : ℕ × ℕ × ℕ) ∈ Triples p := mem_Triples.mpr (by simp)
      have hm2 : ((0, p, 0) : ℕ × ℕ × ℕ) ∈ Triples p := mem_Triples.mpr (by simp)
      have hm3 : ((0, 0, p) : ℕ × ℕ × ℕ) ∈ Triples p := mem_Triples.mpr (by simp)
      simp [hm1, hm2, hm3]
    rw [← hdiff, hxyz, zero_mul, mul_zero, zero_pow hp.ne_zero, sub_zero]
  have hAB : B = A := by
    have h := heval 1 (-1) 0 (by ring)
    rw [one_pow, hodd.neg_pow, one_pow, zero_pow hp.ne_zero] at h; linarith
  have hAC : C = A := by
    have h := heval 1 0 (-1) (by ring)
    rw [one_pow, hodd.neg_pow, one_pow, zero_pow hp.ne_zero] at h; linarith
  have hA0 : A = 0 := by
    have h := heval 1 1 (-2) (by ring)
    rw [hAB, hAC, one_pow, hodd.neg_pow] at h
    have hfactor : (2 - (2 : ℤ) ^ p) * A = 0 := by linarith
    have hpow : (8 : ℤ) ≤ (2 : ℤ) ^ p :=
      calc (8 : ℤ) = (2 : ℤ) ^ (3 : ℕ) := by norm_num
        _ ≤ (2 : ℤ) ^ p := pow_le_pow_right₀ (by norm_num) hp3
    exact (mul_eq_zero.mp hfactor).resolve_left (by omega)
  have hpc : (p : ℤ) * c (p - 1, 0, 0) = 1 := by dsimp only [A] at hA0; linarith
  have hdvd1 : (p : ℤ) ∣ 1 := ⟨c (p - 1, 0, 0), hpc.symm⟩
  have hle1 : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd1
  omega

/-- For every odd prime `p`, `QMod (2 * p)` has an associated prime over `R₀` containing `(p : R₀)`. -/
lemma ass_subset_of_injective {A B : Type*} [CommRing A] [IsNoetherianRing A]
    [AddCommGroup B] [Module A B] {C : Type*} [AddCommGroup C] [Module A C]
    {f : B →ₗ[A] C} (hf : Function.Injective f) :
    associatedPrimes A B ⊆ associatedPrimes A C := by
  intro P hP
  rcases isAssociatedPrime_iff.mp hP with ⟨hPp, x, rfl⟩
  refine isAssociatedPrime_iff.mpr ⟨hPp, f x, ?_⟩
  ext a
  simp only [Submodule.mem_colon_singleton, Submodule.mem_bot]
  exact ⟨fun h => by rw [← map_smul, h, map_zero],
    fun h => hf (by rw [map_smul, h, map_zero])⟩

lemma exists_ass_prime_containing_p (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ P ∈ associatedPrimes R₀ (QMod (2 * p)), (p : R₀) ∈ P := by
  let η : QMod (2 * p) := Submodule.Quotient.mk (etaVec p)
  have hη_ne : η ≠ 0 := by
    intro h0
    exact etaVec_not_mem_range_psi p hp hp3 ((Submodule.Quotient.mk_eq_zero _).mp h0)
  have hpη : (p : R₀) • η = 0 := by
    change Submodule.Quotient.mk ((p : R₀) • etaVec p) = 0
    rw [p_smul_etaVec_eq_psi p hp, Submodule.Quotient.mk_eq_zero]
    exact ⟨gammaVec p, rfl⟩
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R₀ η hη_ne
  exact ⟨P, hP, hle (by rw [Submodule.mem_colon_singleton, Submodule.mem_bot]; exact hpη)⟩

/-- Concrete model `HModel n = ∏_{m ∈ Icc 3 (-n - 1).toNat} QMod m` of `H^4_{R_+}(M)_n`. -/
def upperIdx (n : ℤ) : ℕ :=
  if n ≤ -4 then (-n - 1).toNat else 0

abbrev HModel (n : ℤ) : Type :=
  ∀ m : Finset.Icc 3 (upperIdx n), QMod m.1

lemma ass_HModel_increasing : ∀ n : ℤ,
    associatedPrimes R₀ (HModel n) ⊆ associatedPrimes R₀ (HModel (n - 1)) := by
  intro n P hP
  by_cases hn : n ≤ -4
  · have hsub : Finset.Icc 3 (upperIdx n) ⊆ Finset.Icc 3 (upperIdx (n - 1)) := by
      intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      simp only [upperIdx, hn, show n - 1 ≤ -4 by omega, ↓reduceIte] at hm ⊢
      exact ⟨hm.1, by omega⟩
    let ι : HModel n →ₗ[R₀] HModel (n - 1) :=
      { toFun := fun f k => if hk : k.1 ∈ Finset.Icc 3 (upperIdx n) then f ⟨k.1, hk⟩ else 0
        map_add' := fun f₁ f₂ => by
          ext k; by_cases hk : k.1 ∈ Finset.Icc 3 (upperIdx n)
          · simp only [Pi.add_apply, dif_pos hk]
          · simp only [Pi.add_apply, dif_neg hk, add_zero]
        map_smul' := fun r f => by
          ext k; by_cases hk : k.1 ∈ Finset.Icc 3 (upperIdx n)
          · simp only [Pi.smul_apply, dif_pos hk, RingHom.id_apply]
          · simp only [Pi.smul_apply, dif_neg hk, RingHom.id_apply, smul_zero] }
    have hinj : Function.Injective ι := fun f₁ f₂ h => by
      ext ⟨m, hm⟩
      have h1 : ι f₁ ⟨m, hsub hm⟩ = f₁ ⟨m, hm⟩ := dif_pos hm
      have h2 : ι f₂ ⟨m, hsub hm⟩ = f₂ ⟨m, hm⟩ := dif_pos hm
      exact h1.symm.trans ((congr_fun h ⟨m, hsub hm⟩).trans h2)
    exact ass_subset_of_injective hinj hP
  · have hemp : IsEmpty (Finset.Icc 3 (upperIdx n)) := by
      refine ⟨fun ⟨m, hm⟩ => ?_⟩
      rw [Finset.mem_Icc] at hm; simp only [upperIdx, hn, ↓reduceIte] at hm; omega
    rw [associatedPrimes.eq_empty_of_subsingleton] at hP
    exact False.elim hP

lemma ass_HModel_not_stable :
    ¬ ∃ n₀ : ℤ, ∀ n : ℤ, n ≤ n₀ →
      associatedPrimes R₀ (HModel n) = associatedPrimes R₀ (HModel (n - 1)) := by
  rintro ⟨n₀, hstab⟩
  have heq_all : ∀ k : ℕ,
      associatedPrimes R₀ (HModel (n₀ - (k : ℤ))) = associatedPrimes R₀ (HModel n₀) := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero, sub_zero]
    | succ k ih =>
      have hs := hstab (n₀ - (k : ℤ)) (by omega)
      have harg : n₀ - (k : ℤ) - 1 = n₀ - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [← harg, ← hs, ih]
  have hfin : (associatedPrimes R₀ (HModel n₀)).Finite := associatedPrimes.finite R₀ (HModel n₀)
  have hmem_n0 : ∀ p : ℕ, p.Prime → 3 ≤ p →
      ∃ P ∈ associatedPrimes R₀ (HModel n₀), (p : R₀) ∈ P := by
    intro p hp hp3
    obtain ⟨P, hP, hpP⟩ := exists_ass_prime_containing_p p hp hp3
    let n : ℤ := min n₀ (-(2 * (p : ℤ) + 1))
    let k : ℕ := (n₀ - n).toNat
    have hnk : n = n₀ - (k : ℤ) := by omega
    have hm_in : 2 * p ∈ Finset.Icc 3 (upperIdx n) := by
      rw [Finset.mem_Icc]
      have hn4 : n ≤ -4 := by omega
      simp only [upperIdx, hn4, ↓reduceIte]
      omega
    let ιp : QMod (2 * p) →ₗ[R₀] HModel n :=
      { toFun := fun q j => if h : j.1 = 2 * p then h ▸ q else 0
        map_add' := fun q₁ q₂ => by
          ext j; by_cases h : j.1 = 2 * p
          · cases j with | mk jv hj => dsimp at h ⊢; subst h; simp
          · simp [h]
        map_smul' := fun r q => by
          ext j; by_cases h : j.1 = 2 * p
          · cases j with | mk jv hj => dsimp at h ⊢; subst h; simp
          · simp [h] }
    have hinj : Function.Injective ιp := fun q₁ q₂ h => by
      have := congr_fun h ⟨2 * p, hm_in⟩
      simpa [ιp] using this
    have hPn : P ∈ associatedPrimes R₀ (HModel n) :=
      ass_subset_of_injective hinj hP
    rw [hnk, heq_all k] at hPn
    exact ⟨P, hPn, hpP⟩
  let OddPrimes : Set ℕ := {p : ℕ | p.Prime ∧ 3 ≤ p}
  have hinf : OddPrimes.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max (N + 1) 3)
    exact ⟨p, ⟨hp, le_trans (le_max_right _ _) hle⟩,
      lt_of_lt_of_le (Nat.lt_succ_self N) (le_trans (le_max_left _ _) hle)⟩
  choose Pfn hPfn_mem hPfn_p using fun p : OddPrimes => hmem_n0 p.1 p.2.1 p.2.2
  have hPfn_inj : Function.Injective Pfn := by
    intro p₁ p₂ heq
    apply Subtype.ext
    by_contra hne
    have hp₁ : (p₁.1 : R₀) ∈ Pfn p₁ := hPfn_p p₁
    have hp₂ : (p₂.1 : R₀) ∈ Pfn p₁ := heq ▸ hPfn_p p₂
    have hcop : Nat.Coprime p₁.1 p₂.1 :=
      (Nat.coprime_primes p₁.2.1 p₂.2.1).mpr hne
    have hbez : ((p₁.1 : ℤ) * Nat.gcdA p₁.1 p₂.1 + (p₂.1 : ℤ) * Nat.gcdB p₁.1 p₂.1 : ℤ) = 1 := by
      have h := Nat.gcd_eq_gcd_ab p₁.1 p₂.1
      rw [hcop.gcd_eq_one] at h
      exact_mod_cast h.symm
    have h1 : (1 : R₀) ∈ Pfn p₁ := by
      have hsum : (Nat.gcdA p₁.1 p₂.1 : R₀) * (p₁.1 : R₀) +
          (Nat.gcdB p₁.1 p₂.1 : R₀) * (p₂.1 : R₀) ∈ Pfn p₁ :=
        (Pfn p₁).add_mem ((Pfn p₁).mul_mem_left _ hp₁) ((Pfn p₁).mul_mem_left _ hp₂)
      have heq1 : (Nat.gcdA p₁.1 p₂.1 : R₀) * (p₁.1 : R₀) +
          (Nat.gcdB p₁.1 p₂.1 : R₀) * (p₂.1 : R₀) = 1 := by
        have : (((p₁.1 : ℤ) * Nat.gcdA p₁.1 p₂.1 +
            (p₂.1 : ℤ) * Nat.gcdB p₁.1 p₂.1 : ℤ) : R₀) = (1 : R₀) := by
          rw [hbez, Int.cast_one]
        push_cast at this
        linear_combination this
      rwa [heq1] at hsum
    exact (hPfn_mem p₁).1.ne_top ((Pfn p₁).eq_top_of_isUnit_mem h1 isUnit_one)
  have : Infinite OddPrimes := hinf.to_subtype
  have hinf_ass : (associatedPrimes R₀ (HModel n₀)).Infinite :=
    Set.infinite_of_injective_forall_mem hPfn_inj hPfn_mem
  exact hfin.not_infinite hinf_ass

/-- The standard-graded polynomial ring `R = R₀[x₀, x₁, x₂, x₃]`. -/
abbrev RPoly : Type := MvPolynomial (Fin 4) R₀

noncomputable abbrev 𝒜Poly : ℕ → Submodule R₀ RPoly :=
  MvPolynomial.homogeneousSubmodule (Fin 4) R₀

noncomputable local instance : GradedAlgebra 𝒜Poly := MvPolynomial.gradedAlgebra

noncomputable def theta : RPoly :=
  MvPolynomial.C uVar * MvPolynomial.X 0 +
  MvPolynomial.C vVar * MvPolynomial.X 1 +
  MvPolynomial.C wVar * MvPolynomial.X 2

lemma theta_mem_𝒜1 : theta ∈ 𝒜Poly 1 := by
  unfold theta 𝒜Poly
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · rw [MvPolynomial.mem_homogeneousSubmodule]; exact MvPolynomial.isHomogeneous_C_mul_X uVar 0
  · rw [MvPolynomial.mem_homogeneousSubmodule]; exact MvPolynomial.isHomogeneous_C_mul_X vVar 1
  · rw [MvPolynomial.mem_homogeneousSubmodule]; exact MvPolynomial.isHomogeneous_C_mul_X wVar 2

lemma isHomogeneousGradedRing_𝒜Poly : IsHomogeneousGradedRing 𝒜Poly := by
  refine ⟨MvPolynomial.C_injective (Fin 4) R₀, ?_, ?_⟩
  · ext P
    rw [Submodule.mem_one]
    change MvPolynomial.IsHomogeneous P 0 ↔ ∃ r : R₀, MvPolynomial.C r = P
    constructor
    · intro hP
      refine ⟨MvPolynomial.coeff 0 P, MvPolynomial.ext _ _ fun e => ?_⟩
      rw [MvPolynomial.coeff_C]
      by_cases he : e = 0
      · subst he; simp
      · rw [if_neg (Ne.symm he)]
        symm
        by_contra hne
        have hdeg : e.weight 1 = 0 := hP hne
        apply he; ext j
        by_cases hmem : j ∈ e.support
        · have hle : e j ≤ e.sum (fun _ k => k) :=
            Finset.single_le_sum (f := fun i => e i) (fun _ _ => Nat.zero_le _) hmem
          have hsum0 : e.sum (fun _ k => k) = 0 := by
            simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hdeg
          change e j = 0; omega
        · exact Finsupp.notMem_support_iff.mp hmem
    · rintro ⟨r, rfl⟩; exact MvPolynomial.isHomogeneous_C (Fin 4) r
  · rw [eq_top_iff]
    have hall : ∀ P : RPoly, P ∈ Algebra.adjoin R₀ (𝒜Poly 1 : Set RPoly) := fun P => by
      induction P using MvPolynomial.induction_on with
      | C r => exact Subalgebra.algebraMap_mem _ r
      | add p q hp hq => exact Subalgebra.add_mem _ hp hq
      | mul_X p j hp =>
        refine Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ?_)
        change MvPolynomial.IsHomogeneous (MvPolynomial.X j) 1
        exact MvPolynomial.isHomogeneous_X R₀ j
    exact fun P _ => hall P

noncomputable def stdGen : Fin 4 → RPoly := MvPolynomial.X

lemma isDegOneGenTuple_stdGen : IsDegOneGenTuple 𝒜Poly stdGen := by
  refine ⟨fun j => MvPolynomial.isHomogeneous_X R₀ j, ?_⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact HomogeneousIdeal.mem_irrelevant_of_mem 𝒜Poly Nat.one_pos
      (MvPolynomial.isHomogeneous_X R₀ j)
  · intro P hP
    change P ∈ HomogeneousIdeal.irrelevant 𝒜Poly at hP
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hP
    have hcoeff0 : MvPolynomial.coeff 0 P = 0 := by
      have h0 : MvPolynomial.homogeneousComponent 0 P = 0 := by
        have h1 : (DirectSum.decompose 𝒜Poly P 0 : RPoly) = 0 := hP
        have h2 : (DirectSum.decompose 𝒜Poly P 0 : RPoly) =
            MvPolynomial.homogeneousComponent 0 P := by
          conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
          change GradedRing.proj 𝒜Poly 0 _ = _
          rw [map_sum]
          rw [Finset.sum_eq_single 0]
          · exact DirectSum.decompose_of_mem_same 𝒜Poly (MvPolynomial.homogeneousComponent_mem 0 P)
          · intro k _ hk0
            exact DirectSum.decompose_of_mem_ne 𝒜Poly
              (MvPolynomial.homogeneousComponent_mem k P) hk0
          · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
        rwa [h2] at h1
      have hc := congr_arg (MvPolynomial.coeff 0) h0
      simpa [MvPolynomial.coeff_homogeneousComponent] using hc
    rw [P.as_sum]
    refine Ideal.sum_mem _ fun e he => ?_
    have hne : e ≠ 0 := by
      rintro rfl; exact (MvPolynomial.mem_support_iff.mp he) hcoeff0
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, 0 < e j := by
      by_contra hall
      apply hne; ext j
      exact Nat.eq_zero_of_not_pos fun hp => hall ⟨j, hp⟩
    have hfac : MvPolynomial.monomial e (MvPolynomial.coeff e P) =
        MvPolynomial.monomial (e - Finsupp.single j 1) (MvPolynomial.coeff e P) *
          MvPolynomial.X j := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      refine congr_arg (fun d => MvPolynomial.monomial d (MvPolynomial.coeff e P))
        (Finsupp.ext fun l => ?_)
      by_cases hlj : l = j
      · subst hlj; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]; omega
      · have hs0 : (Finsupp.single j (1 : ℕ)) l = 0 := Finsupp.single_eq_of_ne' (Ne.symm hlj)
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, hs0,
          add_zero, Nat.sub_zero]
    rw [hfac]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- The cyclic graded `RPoly`-module `M = RPoly ⧸ (theta)`. -/
abbrev MMod : Type := RPoly ⧸ Ideal.span {theta}

lemma thetaIdeal_homogeneous : (Ideal.span {theta} : Ideal RPoly).IsHomogeneous 𝒜Poly :=
  Ideal.homogeneous_span 𝒜Poly {theta} (by rintro _ rfl; exact ⟨1, theta_mem_𝒜1⟩)

noncomputable def ℳNat (d : ℕ) : Submodule R₀ MMod :=
  Submodule.map (Ideal.Quotient.mkₐ R₀ (Ideal.span {theta})).toLinearMap (𝒜Poly d)

noncomputable def ℳSub (n : ℤ) : Submodule R₀ MMod :=
  if 0 ≤ n then ℳNat n.toNat else ⊥

noncomputable def decompMModFun (x : MMod) : DirectSum ℤ (fun n => ↥(ℳSub n)) :=
  Quotient.liftOn' x
    (fun p : RPoly => ∑ d ∈ Finset.range (p.totalDegree + 1),
      DirectSum.of (fun n : ℤ => ↥(ℳSub n)) (d : ℤ)
        ⟨Ideal.Quotient.mk (Ideal.span {theta}) (MvPolynomial.homogeneousComponent d p), by
          simp only [ℳSub, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
          exact ⟨MvPolynomial.homogeneousComponent d p,
            MvPolynomial.homogeneousComponent_mem d p, rfl⟩⟩)
    (fun p₁ p₂ h => by
      have hmem : p₁ - p₂ ∈ Ideal.span {theta} :=
        (Submodule.quotientRel_def (Ideal.span {theta})).mp h
      let N := max p₁.totalDegree p₂.totalDegree + 1
      have hext : ∀ p : RPoly, p.totalDegree < N →
          (∑ d ∈ Finset.range (p.totalDegree + 1),
            DirectSum.of (fun n : ℤ => ↥(ℳSub n)) (d : ℤ)
              ⟨Ideal.Quotient.mk (Ideal.span {theta}) (MvPolynomial.homogeneousComponent d p), by
                simp only [ℳSub, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
                exact ⟨_, MvPolynomial.homogeneousComponent_mem d p, rfl⟩⟩) =
          (∑ d ∈ Finset.range N,
            DirectSum.of (fun n : ℤ => ↥(ℳSub n)) (d : ℤ)
              ⟨Ideal.Quotient.mk (Ideal.span {theta}) (MvPolynomial.homogeneousComponent d p), by
                simp only [ℳSub, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
                exact ⟨_, MvPolynomial.homogeneousComponent_mem d p, rfl⟩⟩) := fun p hpN => by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hnd => ?_
        simp only [Finset.mem_range, not_lt] at hnd
        have h0 : MvPolynomial.homogeneousComponent d p = 0 :=
          MvPolynomial.homogeneousComponent_eq_zero d p (by omega)
        have hsub0 : (⟨Ideal.Quotient.mk (Ideal.span {theta})
            (MvPolynomial.homogeneousComponent d p),
            by simp only [ℳSub, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
               exact ⟨_, MvPolynomial.homogeneousComponent_mem d p, rfl⟩⟩ :
            ↥(ℳSub (d : ℤ))) = 0 :=
          Subtype.ext (by change Ideal.Quotient.mk _ _ = 0; rw [h0, map_zero])
        rw [hsub0, map_zero]
      rw [hext p₁ (by omega), hext p₂ (by omega)]
      refine Finset.sum_congr rfl fun d _ => ?_
      refine congr_arg (DirectSum.of (fun n : ℤ => ↥(ℳSub n)) (d : ℤ)) (Subtype.ext ?_)
      change Ideal.Quotient.mk (Ideal.span {theta}) (MvPolynomial.homogeneousComponent d p₁) =
        Ideal.Quotient.mk (Ideal.span {theta}) (MvPolynomial.homogeneousComponent d p₂)
      rw [Ideal.Quotient.eq, ← map_sub]
      have hdec_eq : ∀ q : RPoly, (DirectSum.decompose 𝒜Poly q d : RPoly) =
          MvPolynomial.homogeneousComponent d q := fun q => by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent q]
        change GradedRing.proj 𝒜Poly d _ = _
        rw [map_sum]
        by_cases hd : d ∈ Finset.range (q.totalDegree + 1)
        · rw [Finset.sum_eq_single d]
          · exact DirectSum.decompose_of_mem_same 𝒜Poly (MvPolynomial.homogeneousComponent_mem d q)
          · intro k _ hkd
            exact DirectSum.decompose_of_mem_ne 𝒜Poly (MvPolynomial.homogeneousComponent_mem k q) hkd
          · intro hn; exact False.elim (hn hd)
        · rw [MvPolynomial.homogeneousComponent_eq_zero d q (by
            simp only [Finset.mem_range, not_lt] at hd; omega)]
          refine Finset.sum_eq_zero fun k hk => ?_
          exact DirectSum.decompose_of_mem_ne 𝒜Poly
            (MvPolynomial.homogeneousComponent_mem k q) (fun h => hd (h ▸ hk))
      have hth : (DirectSum.decompose 𝒜Poly (p₁ - p₂) d : RPoly) ∈ Ideal.span {theta} :=
        thetaIdeal_homogeneous d hmem
      rwa [hdec_eq] at hth)

lemma decompMModFun_mk (p : RPoly) :
    decompMModFun (Ideal.Quotient.mk (Ideal.span {theta}) p) =
      ∑ d ∈ Finset.range (p.totalDegree + 1),
        DirectSum.of (fun n : ℤ => ↥(ℳSub n)) (d : ℤ)
          ⟨Ideal.Quotient.mk (Ideal.span {theta}) (MvPolynomial.homogeneousComponent d p), by
            simp only [ℳSub, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
            exact ⟨MvPolynomial.homogeneousComponent d p,
              MvPolynomial.homogeneousComponent_mem d p, rfl⟩⟩ := rfl

lemma decompMModFun_zero : decompMModFun 0 = 0 := by
  change decompMModFun (Ideal.Quotient.mk (Ideal.span {theta}) 0) = 0
  rw [decompMModFun_mk]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hz : (⟨Ideal.Quotient.mk (Ideal.span {theta}) (MvPolynomial.homogeneousComponent k 0),
      by simp only [ℳSub, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
         exact ⟨_, MvPolynomial.homogeneousComponent_mem k 0, rfl⟩⟩ : ↥(ℳSub (k : ℤ))) = 0 :=
    Subtype.ext (by change Ideal.Quotient.mk _ _ = 0; rw [map_zero, map_zero])
  rw [hz, map_zero]

lemma exists_decompMMod : Nonempty (DirectSum.Decomposition ℳSub) :=
  ⟨{ decompose' := decompMModFun
     left_inv := fun x => by
      refine Quotient.inductionOn' x fun p => ?_
      change DirectSum.coeAddMonoidHom ℳSub
        (decompMModFun (Ideal.Quotient.mk (Ideal.span {theta}) p)) =
        Ideal.Quotient.mk (Ideal.span {theta}) p
      rw [decompMModFun_mk, map_sum]
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent p]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => by simp
     right_inv := fun y => by
      refine DirectSum.induction_on y decompMModFun_zero (fun n z => ?_)
        (fun a b ha hb => by
          rw [map_add]
          obtain ⟨p₁, hp₁⟩ := Ideal.Quotient.mk_surjective (DirectSum.coeAddMonoidHom ℳSub a)
          obtain ⟨p₂, hp₂⟩ := Ideal.Quotient.mk_surjective (DirectSum.coeAddMonoidHom ℳSub b)
          rw [← hp₁] at ha ⊢; rw [← hp₂] at hb ⊢
          have hadd : decompMModFun (Ideal.Quotient.mk (Ideal.span {theta}) (p₁ + p₂)) =
              decompMModFun (Ideal.Quotient.mk (Ideal.span {theta}) p₁) +
              decompMModFun (Ideal.Quotient.mk (Ideal.span {theta}) p₂) := by
            let N := max (p₁ + p₂).totalDegree (max p₁.totalDegree p₂.totalDegree) + 1
            have hext : ∀ p : RPoly, p.totalDegree < N →
                decompMModFun (Ideal.Quotient.mk (Ideal.span {theta}) p) =
                ∑ d ∈ Finset.range N,
                  DirectSum.of (fun m : ℤ => ↥(ℳSub m)) (d : ℤ)
                    ⟨Ideal.Quotient.mk (Ideal.span {theta})
                      (MvPolynomial.homogeneousComponent d p), by
                      simp only [ℳSub, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
                      exact ⟨_, MvPolynomial.homogeneousComponent_mem d p, rfl⟩⟩ := fun p hpN => by
              rw [decompMModFun_mk]
              refine Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hnd => ?_
              simp only [Finset.mem_range, not_lt] at hnd
              have h0 := MvPolynomial.homogeneousComponent_eq_zero d p (by omega)
              have hs0 : (⟨Ideal.Quotient.mk (Ideal.span {theta})
                  (MvPolynomial.homogeneousComponent d p),
                  by simp only [ℳSub, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
                     exact ⟨_, MvPolynomial.homogeneousComponent_mem d p, rfl⟩⟩ :
                  ↥(ℳSub (d : ℤ))) = 0 :=
                Subtype.ext (by change Ideal.Quotient.mk _ _ = 0; rw [h0, map_zero])
              rw [hs0, map_zero]
            rw [hext (p₁ + p₂) (by omega), hext p₁ (by omega), hext p₂ (by omega),
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← map_add]
            refine congr_arg (DirectSum.of (fun m : ℤ => ↥(ℳSub m)) (d : ℤ)) (Subtype.ext ?_)
            change Ideal.Quotient.mk _ (MvPolynomial.homogeneousComponent d (p₁ + p₂)) =
              Ideal.Quotient.mk _ (MvPolynomial.homogeneousComponent d p₁) +
              Ideal.Quotient.mk _ (MvPolynomial.homogeneousComponent d p₂)
            rw [map_add, map_add]
          rw [← map_add, hadd, ha, hb])
      rcases z with ⟨x, hx⟩
      by_cases hn : 0 ≤ n
      · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = (d : ℤ) := ⟨n.toNat, by omega⟩
        have hx' : x ∈ ℳNat d := by
          simpa only [ℳSub, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] using hx
        obtain ⟨p, hp, hpx⟩ := hx'
        have hpx' : Ideal.Quotient.mk (Ideal.span {theta}) p = x := hpx
        rw [DirectSum.coeAddMonoidHom_of]
        change decompMModFun x = DirectSum.of (fun m : ℤ => ↥(ℳSub m)) (d : ℤ) ⟨x, hx⟩
        by_cases hp0 : p = 0
        · subst hp0
          have hx0 : x = 0 := by rw [← hpx', map_zero]
          have hz : (⟨x, hx⟩ : ↥(ℳSub (d : ℤ))) = 0 := Subtype.ext hx0
          rw [hz, hx0, map_zero]; exact decompMModFun_zero
        · have htd : p.totalDegree = d := MvPolynomial.IsHomogeneous.totalDegree hp hp0
          calc decompMModFun x = decompMModFun (Ideal.Quotient.mk (Ideal.span {theta}) p) :=
                congr_arg decompMModFun hpx'.symm
            _ = DirectSum.of (fun m : ℤ => ↥(ℳSub m)) (d : ℤ) ⟨x, hx⟩ := by
                rw [decompMModFun_mk, Finset.sum_eq_single d]
                · refine congr_arg (DirectSum.of (fun m : ℤ => ↥(ℳSub m)) (d : ℤ)) (Subtype.ext ?_)
                  change Ideal.Quotient.mk _ (MvPolynomial.homogeneousComponent d p) = x
                  rw [MvPolynomial.homogeneousComponent_eq_self hp, hpx']
                · intro k _ hkd
                  have h0 : MvPolynomial.homogeneousComponent k p = 0 := by
                    rw [MvPolynomial.homogeneousComponent_of_mem hp, if_neg hkd]
                  have hz : (⟨Ideal.Quotient.mk (Ideal.span {theta})
                      (MvPolynomial.homogeneousComponent k p),
                      by simp only [ℳSub, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
                         exact ⟨_, MvPolynomial.homogeneousComponent_mem k p, rfl⟩⟩ :
                      ↥(ℳSub (k : ℤ))) = 0 :=
                    Subtype.ext (by change Ideal.Quotient.mk _ _ = 0; rw [h0, map_zero])
                  rw [hz, map_zero]
                · intro hd; exfalso; apply hd; rw [Finset.mem_range, htd]; omega
      · simp only [ℳSub, hn, ↓reduceIte, Submodule.mem_bot] at hx
        subst hx
        change decompMModFun (DirectSum.coeAddMonoidHom ℳSub
          (DirectSum.of (fun m : ℤ => ↥(ℳSub m)) n 0)) =
          DirectSum.of (fun m : ℤ => ↥(ℳSub m)) n 0
        rw [map_zero, map_zero]; exact decompMModFun_zero }⟩

lemma isZGradedModule_ℳSub : IsZGradedModule 𝒜Poly ℳSub := by
  intro d n a m ha hm
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, by omega⟩
    simp only [ℳSub, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at hm
    rcases hm with ⟨p, hp, rfl⟩
    have hnn : 0 ≤ (d : ℤ) + (k : ℤ) := by omega
    have htn : ((d : ℤ) + (k : ℤ)).toNat = d + k := by omega
    simp only [ℳSub, hnn, ↓reduceIte, htn]
    exact ⟨a * p, SetLike.mul_mem_graded ha hp, rfl⟩
  · simp only [ℳSub, hn, ↓reduceIte, Submodule.mem_bot] at hm
    rw [hm, smul_zero]; exact Submodule.zero_mem _

/-- Extract the degree-`n` strictly-negative Laurent slice `P / (x_0 x_1 x_2 x_3)^k ↦ HModel n`. -/
noncomputable def polySlice (n : ℤ) (k : ℕ) : RPoly →ₗ[R₀] HModel n where
  toFun P m := Submodule.Quotient.mk fun t =>
    let d : ℕ := (-n - (m.1 : ℤ)).toNat
    if t.1.1 ≤ k ∧ t.1.2.1 ≤ k ∧ t.1.2.2 ≤ k ∧ d ≤ k then
      MvPolynomial.coeff
        (Finsupp.equivFunOnFinite.symm ![k - t.1.1, k - t.1.2.1, k - t.1.2.2, k - d]) P
    else 0
  map_add' P₁ P₂ := by
    ext m
    rw [Pi.add_apply]
    refine (congr_arg Submodule.Quotient.mk (funext fun t => ?_)).trans
      (Submodule.Quotient.mk_add (p := LinearMap.range (psiMap m.1)))
    dsimp only [Pi.add_apply]
    split_ifs
    · exact MvPolynomial.coeff_add _ P₁ P₂
    · exact (add_zero (0 : R₀)).symm
  map_smul' r P := by
    ext m
    rw [RingHom.id_apply, Pi.smul_apply]
    refine (congr_arg Submodule.Quotient.mk (funext fun t => ?_)).trans
      (Submodule.Quotient.mk_smul (LinearMap.range (psiMap m.1)) r _)
    dsimp only [Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
    · exact (mul_zero r).symm

noncomputable abbrev allProd : RPoly := prodGen stdGen Finset.univ

lemma allProd_mem_𝒜4 : allProd ∈ 𝒜Poly 4 := by
  have hX : ∀ j : Fin 4, MvPolynomial.IsHomogeneous (MvPolynomial.X j : RPoly) 1 :=
    fun j => MvPolynomial.isHomogeneous_X R₀ j
  have h01 := (hX 0).mul (hX 1)
  have h012 := h01.mul (hX 2)
  have h0123 := h012.mul (hX 3)
  have heq : allProd = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 := by
    unfold allProd prodGen stdGen; rw [Fin.prod_univ_four]
  rw [MvPolynomial.mem_homogeneousSubmodule, heq]
  exact h0123

lemma allProd_pow_mem_𝒜 (s : ℕ) : allProd ^ s ∈ 𝒜Poly (4 * s) := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  have h4 : MvPolynomial.IsHomogeneous allProd 4 := allProd_mem_𝒜4
  exact h4.pow s

lemma allProd_pow_eq_monomial (k : ℕ) :
    allProd ^ k = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![k, k, k, k]) 1 := by
  have h1 : allProd = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![1, 1, 1, 1]) 1 := by
    unfold allProd prodGen stdGen
    rw [Fin.prod_univ_four]
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    refine congr_arg (fun e => MvPolynomial.monomial e (1 : R₀)) ?_
    ext j; fin_cases j <;> simp
  rw [h1, MvPolynomial.monomial_pow, one_pow]
  refine congr_arg (fun e => MvPolynomial.monomial e (1 : R₀)) ?_
  ext j; fin_cases j <;> simp

lemma polySlice_mul_allProd_pow (n : ℤ) (k s : ℕ) (P : RPoly) :
    polySlice n (k + s) (allProd ^ s * P) = polySlice n k P := by
  ext ⟨m, hm⟩
  refine congr_arg Submodule.Quotient.mk (funext fun ⟨⟨a, b, c⟩, ht⟩ => ?_)
  obtain ⟨ha, hb, hc, hsum⟩ := mem_Neg3.mp ht
  dsimp only [polySlice, LinearMap.coe_mk, AddHom.coe_mk]
  set d : ℕ := (-n - (m : ℤ)).toNat
  have hd1 : 1 ≤ d := by
    rw [Finset.mem_Icc] at hm
    by_cases hn : n ≤ -4
    · simp only [upperIdx, hn, ↓reduceIte] at hm; omega
    · simp only [upperIdx, hn, ↓reduceIte] at hm; omega
  rw [allProd_pow_eq_monomial s]
  by_cases hle : a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ d ≤ k
  · have hles : a ≤ k + s ∧ b ≤ k + s ∧ c ≤ k + s ∧ d ≤ k + s := by omega
    rw [if_pos hles, if_pos hle]
    have heq : Finsupp.equivFunOnFinite.symm ![k + s - a, k + s - b, k + s - c, k + s - d] =
        Finsupp.equivFunOnFinite.symm ![s, s, s, s] +
        Finsupp.equivFunOnFinite.symm ![k - a, k - b, k - c, k - d] := by
      ext j; fin_cases j <;> (dsimp; omega)
    rw [heq, MvPolynomial.coeff_monomial_mul, one_mul]
  · rw [if_neg hle]
    by_cases hles : a ≤ k + s ∧ b ≤ k + s ∧ c ≤ k + s ∧ d ≤ k + s
    · rw [if_pos hles]
      rw [P.as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg]
      intro hf
      have h0 : k + s - a = s + e 0 := by simpa using (congr_arg (fun f : Fin 4 →₀ ℕ => f 0) hf).symm
      have h1 : k + s - b = s + e 1 := by simpa using (congr_arg (fun f : Fin 4 →₀ ℕ => f 1) hf).symm
      have h2 : k + s - c = s + e 2 := by simpa using (congr_arg (fun f : Fin 4 →₀ ℕ => f 2) hf).symm
      have h3 : k + s - d = s + e 3 := by simpa using (congr_arg (fun f : Fin 4 →₀ ℕ => f 3) hf).symm
      omega
    · rw [if_neg hles]

lemma polySlice_theta_mul (n : ℤ) (k : ℕ) (Q : RPoly) :
    polySlice n k (theta * Q) = 0 := by
  ext ⟨m, hm⟩
  change Submodule.Quotient.mk _ = (0 : QMod m)
  rw [Submodule.Quotient.mk_eq_zero]
  let d : ℕ := (-n - (m : ℤ)).toNat
  let g : Neg3 (m + 1) → R₀ := fun s =>
    if s.1.1 ≤ k ∧ s.1.2.1 ≤ k ∧ s.1.2.2 ≤ k ∧ d ≤ k then
      MvPolynomial.coeff
        (Finsupp.equivFunOnFinite.symm ![k - s.1.1, k - s.1.2.1, k - s.1.2.2, k - d]) Q
    else 0
  refine ⟨g, funext fun ⟨⟨a, b, c⟩, ht⟩ => ?_⟩
  dsimp only [psiMap, LinearMap.coe_mk, AddHom.coe_mk, g, theta]
  have hcm : ∀ (r : R₀) (j : Fin 4) (e : Fin 4 →₀ ℕ),
      MvPolynomial.coeff e (MvPolynomial.C r * MvPolynomial.X j * Q) =
        r * (if 0 < e j then MvPolynomial.coeff (e - Finsupp.single j 1) Q else 0) := by
    intro r j e
    rw [mul_assoc, MvPolynomial.coeff_C_mul, mul_comm (MvPolynomial.X j), MvPolynomial.coeff_mul_X']
    by_cases hj : 0 < e j
    · simp [hj, Finsupp.mem_support_iff.mpr (show e j ≠ 0 by omega)]
    · simp [hj, show j ∉ e.support by rw [Finsupp.mem_support_iff]; omega]
  by_cases hle : a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ d ≤ k
  · rcases hle with ⟨hak, hbk, hck, hdk⟩
    let e0 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![k - a, k - b, k - c, k - d]
    change uVar * (if a + 1 ≤ k ∧ b ≤ k ∧ c ≤ k ∧ d ≤ k then _ else 0) +
        vVar * (if a ≤ k ∧ b + 1 ≤ k ∧ c ≤ k ∧ d ≤ k then _ else 0) +
        wVar * (if a ≤ k ∧ b ≤ k ∧ c + 1 ≤ k ∧ d ≤ k then _ else 0) =
      if a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ d ≤ k then
        MvPolynomial.coeff e0 ((MvPolynomial.C uVar * MvPolynomial.X 0 +
          MvPolynomial.C vVar * MvPolynomial.X 1 +
          MvPolynomial.C wVar * MvPolynomial.X 2) * Q) else 0
    have hcond : a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ d ≤ k := ⟨hak, hbk, hck, hdk⟩
    rw [if_pos hcond, add_mul, add_mul, MvPolynomial.coeff_add,
      MvPolynomial.coeff_add, hcm, hcm, hcm]
    congr 1; congr 1
    · congr 1
      by_cases ha' : a + 1 ≤ k
      · have hp : 0 < e0 0 := by change 0 < k - a; omega
        have hc' : a + 1 ≤ k ∧ b ≤ k ∧ c ≤ k ∧ d ≤ k := ⟨ha', hbk, hck, hdk⟩
        rw [if_pos hc', if_pos hp]
        refine congr_arg (fun e => MvPolynomial.coeff e Q) ?_
        ext j; fin_cases j <;> simp [e0]
        omega
      · have hp : ¬ 0 < e0 0 := by change ¬ 0 < k - a; omega
        have hn : ¬ (a + 1 ≤ k ∧ b ≤ k ∧ c ≤ k ∧ d ≤ k) := fun h => ha' h.1
        rw [if_neg hn, if_neg hp]
    · congr 1
      by_cases hb' : b + 1 ≤ k
      · have hp : 0 < e0 1 := by change 0 < k - b; omega
        have hc' : a ≤ k ∧ b + 1 ≤ k ∧ c ≤ k ∧ d ≤ k := ⟨hak, hb', hck, hdk⟩
        rw [if_pos hc', if_pos hp]
        refine congr_arg (fun e => MvPolynomial.coeff e Q) ?_
        ext j; fin_cases j <;> simp [e0]
        omega
      · have hp : ¬ 0 < e0 1 := by change ¬ 0 < k - b; omega
        have hn : ¬ (a ≤ k ∧ b + 1 ≤ k ∧ c ≤ k ∧ d ≤ k) := fun h => hb' h.2.1
        rw [if_neg hn, if_neg hp]
    · congr 1
      by_cases hc' : c + 1 ≤ k
      · have hp : 0 < e0 2 := by change 0 < k - c; omega
        have hc' : a ≤ k ∧ b ≤ k ∧ c + 1 ≤ k ∧ d ≤ k := ⟨hak, hbk, hc', hdk⟩
        rw [if_pos hc', if_pos hp]
        refine congr_arg (fun e => MvPolynomial.coeff e Q) ?_
        ext j; fin_cases j <;> simp [e0]
        omega
      · have hp : ¬ 0 < e0 2 := by change ¬ 0 < k - c; omega
        have hn : ¬ (a ≤ k ∧ b ≤ k ∧ c + 1 ≤ k ∧ d ≤ k) := fun h => hc' h.2.2.1
        rw [if_neg hn, if_neg hp]
  · have h1 : ¬ (a + 1 ≤ k ∧ b ≤ k ∧ c ≤ k ∧ d ≤ k) := by omega
    have h2 : ¬ (a ≤ k ∧ b + 1 ≤ k ∧ c ≤ k ∧ d ≤ k) := by omega
    have h3 : ¬ (a ≤ k ∧ b ≤ k ∧ c + 1 ≤ k ∧ d ≤ k) := by omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg hle, mul_zero, mul_zero, mul_zero,
      add_zero, add_zero]

/-- Descend `polySlice` to `MMod = RPoly ⧸ (theta)` and then to `locMod MMod stdGen univ`. -/
noncomputable def modSlice (n : ℤ) (k : ℕ) : MMod →ₗ[R₀] HModel n :=
  Submodule.liftQ (Ideal.span {theta} |>.restrictScalars R₀) (polySlice n k) fun P hP => by
    change P ∈ Ideal.span {theta} at hP
    rw [Ideal.mem_span_singleton] at hP
    rcases hP with ⟨Q, rfl⟩
    exact polySlice_theta_mul n k Q

noncomputable def locUnivSliceFun (n : ℤ) (x : locMod MMod stdGen Finset.univ) : HModel n :=
  Quotient.liftOn' x
    (fun p : MMod × Submonoid.powers allProd =>
      modSlice n (Classical.choose p.2.2) p.1)
    (fun p₁ p₂ h => by
      have hmk : LocalizedModule.mk p₁.1 p₁.2 = LocalizedModule.mk p₂.1 p₂.2 := Quotient.sound' h
      obtain ⟨u, heq⟩ := LocalizedModule.mk_eq.mp hmk
      obtain ⟨t, ht⟩ : ∃ t : ℕ, allProd ^ t = u.1 := u.2
      have hu_eq : u.1 • (p₁.2.1 • p₂.1) = u.1 • (p₂.2.1 • p₁.1) := heq.symm
      set k₁ := Classical.choose p₁.2.2
      have hk₁ : allProd ^ k₁ = p₁.2.1 := Classical.choose_spec p₁.2.2
      set k₂ := Classical.choose p₂.2.2
      have hk₂ : allProd ^ k₂ = p₂.2.1 := Classical.choose_spec p₂.2.2
      obtain ⟨P₁, hP₁⟩ := Ideal.Quotient.mk_surjective p₁.1
      obtain ⟨P₂, hP₂⟩ := Ideal.Quotient.mk_surjective p₂.1
      rw [← ht, ← hk₁, ← hk₂, ← hP₁, ← hP₂, ← mul_smul, ← mul_smul, ← pow_add, ← pow_add] at hu_eq
      have heq' : Ideal.Quotient.mk (Ideal.span {theta}) (allProd ^ (t + k₁) * P₂) =
          Ideal.Quotient.mk (Ideal.span {theta}) (allProd ^ (t + k₂) * P₁) := hu_eq
      rw [← hP₁, ← hP₂]
      change polySlice n k₁ P₁ = polySlice n k₂ P₂
      rw [← polySlice_mul_allProd_pow n k₁ (t + k₂) P₁,
          ← polySlice_mul_allProd_pow n k₂ (t + k₁) P₂]
      have hcomm : k₁ + (t + k₂) = k₂ + (t + k₁) := by omega
      have hmod : modSlice n (k₁ + (t + k₂))
          (Ideal.Quotient.mk (Ideal.span {theta}) (allProd ^ (t + k₂) * P₁)) =
          modSlice n (k₂ + (t + k₁))
          (Ideal.Quotient.mk (Ideal.span {theta}) (allProd ^ (t + k₁) * P₂)) := by
        rw [hcomm, heq']
      exact hmod)

noncomputable def locUnivSlice (n : ℤ) : locMod MMod stdGen Finset.univ →ₗ[R₀] HModel n where
  toFun := locUnivSliceFun n
  map_add' x₁ x₂ := by
    refine Quotient.inductionOn₂' x₁ x₂ fun p₁ p₂ => ?_
    rcases p₁ with ⟨m₁, s₁⟩
    rcases p₂ with ⟨m₂, s₂⟩
    obtain ⟨P₁, rfl⟩ := Ideal.Quotient.mk_surjective m₁
    obtain ⟨P₂, rfl⟩ := Ideal.Quotient.mk_surjective m₂
    let pSum : MMod × Submonoid.powers allProd :=
      (s₂.1 • Ideal.Quotient.mk _ P₁ + s₁.1 • Ideal.Quotient.mk _ P₂, s₁ * s₂)
    have hadd_mk : (LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) P₁) s₁ +
        LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) P₂) s₂ :
        locMod MMod stdGen Finset.univ) = LocalizedModule.mk pSum.1 pSum.2 :=
      LocalizedModule.mk_add_mk
    change locUnivSliceFun n (LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) P₁) s₁ +
        LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) P₂) s₂) =
      locUnivSliceFun n (LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) P₁) s₁) +
      locUnivSliceFun n (LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) P₂) s₂)
    rw [hadd_mk]
    set k₁ := Classical.choose s₁.2
    have hk₁ : allProd ^ k₁ = s₁.1 := Classical.choose_spec s₁.2
    set k₂ := Classical.choose s₂.2
    have hk₂ : allProd ^ k₂ = s₂.1 := Classical.choose_spec s₂.2
    set ks := Classical.choose pSum.2.2
    have hks : allProd ^ ks = s₁.1 * s₂.1 := Classical.choose_spec pSum.2.2
    have hpSum : pSum.1 = Ideal.Quotient.mk (Ideal.span {theta})
        (allProd ^ k₁ * P₂ + allProd ^ k₂ * P₁) := by
      change s₂.1 • Ideal.Quotient.mk (Ideal.span {theta}) P₁ +
        s₁.1 • Ideal.Quotient.mk (Ideal.span {theta}) P₂ = _
      rw [← hk₁, ← hk₂, add_comm]; rfl
    change modSlice n ks pSum.1 = polySlice n k₁ P₁ + polySlice n k₂ P₂
    rw [hpSum]
    change polySlice n ks (allProd ^ k₁ * P₂ + allProd ^ k₂ * P₁) =
      polySlice n k₁ P₁ + polySlice n k₂ P₂
    rw [map_add, ← polySlice_mul_allProd_pow n ks (k₁ + k₂),
        ← polySlice_mul_allProd_pow n ks (k₁ + k₂)]
    have hpow : allProd ^ (k₁ + k₂) = allProd ^ ks := by rw [pow_add, hk₁, hk₂, hks]
    have h1 : polySlice n (ks + (k₁ + k₂)) (allProd ^ (k₁ + k₂) * (allProd ^ k₁ * P₂)) =
        polySlice n k₂ P₂ := by
      rw [hpow, ← mul_assoc, ← pow_add, show ks + (k₁ + k₂) = k₂ + (ks + k₁) by omega]
      exact polySlice_mul_allProd_pow n k₂ (ks + k₁) P₂
    have h2 : polySlice n (ks + (k₁ + k₂)) (allProd ^ (k₁ + k₂) * (allProd ^ k₂ * P₁)) =
        polySlice n k₁ P₁ := by
      rw [hpow, ← mul_assoc, ← pow_add, show ks + (k₁ + k₂) = k₁ + (ks + k₂) by omega]
      exact polySlice_mul_allProd_pow n k₁ (ks + k₂) P₁
    rw [h1, h2, add_comm]
  map_smul' r x := by
    refine Quotient.inductionOn' x fun p => ?_
    rcases p with ⟨m, s⟩
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective m
    rw [RingHom.id_apply]
    have hsc : r • (LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) P) s :
        locMod MMod stdGen Finset.univ) =
        LocalizedModule.mk (r • Ideal.Quotient.mk (Ideal.span {theta}) P) s := by
      rw [← IsScalarTower.algebraMap_smul RPoly r, LocalizedModule.smul'_mk,
        IsScalarTower.algebraMap_smul]
    change locUnivSliceFun n (r • LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) P) s) =
      r • locUnivSliceFun n (LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) P) s)
    rw [hsc]
    exact map_smul (modSlice n (Classical.choose s.2)) r _

lemma locUnivSlice_mk (n : ℤ) (k : ℕ) (P : RPoly) :
    locUnivSlice n (LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) P)
      ⟨allProd ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers allProd) k⟩) =
      polySlice n k P := by
  let s : Submonoid.powers allProd :=
    ⟨allProd ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers allProd) k⟩
  change polySlice n (Classical.choose s.2) P = polySlice n k P
  set k' := Classical.choose s.2
  have hk' : allProd ^ k' = allProd ^ k := Classical.choose_spec s.2
  rw [← polySlice_mul_allProd_pow n k' k P, ← hk',
      show k' + k = k + k' by omega, polySlice_mul_allProd_pow n k k' P]

lemma locRes_mk_stdGen {S T : Finset (Fin 4)} (hST : S ⊆ T) (k : ℕ) (x : MMod) :
    locRes MMod stdGen hST
      (LocalizedModule.mk x
        ⟨prodGen stdGen S ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩) =
      LocalizedModule.mk (prodGen stdGen (T \ S) ^ k • x)
        ⟨prodGen stdGen T ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩ := by
  let sS : Submonoid.powers (prodGen stdGen S) :=
    ⟨prodGen stdGen S ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩
  let sT : Submonoid.powers (prodGen stdGen T) :=
    ⟨prodGen stdGen T ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩
  have hprodST : prodGen stdGen (T \ S) * prodGen stdGen S = prodGen stdGen T :=
    Finset.prod_sdiff hST
  have hsmul : prodGen stdGen S ^ k • locRes MMod stdGen hST (LocalizedModule.mk x sS) =
      LocalizedModule.mk x 1 := by
    rw [← map_smul, LocalizedModule.smul'_mk]
    have h2 : LocalizedModule.mk (prodGen stdGen S ^ k • x) sS = LocalizedModule.mk x 1 :=
      LocalizedModule.mk_eq.mpr ⟨1, by simp [sS, Submonoid.smul_def]⟩
    rw [h2]
    change LocalizedModule.lift (Submonoid.powers (prodGen stdGen S))
      (LocalizedModule.mkLinearMap (Submonoid.powers (prodGen stdGen T)) MMod) _
      (LocalizedModule.mk x (1 : Submonoid.powers (prodGen stdGen S))) = _
    rw [LocalizedModule.lift_mk]
    have hinv1 : ∀ (f : Module.End RPoly (locMod MMod stdGen T)) (hf : IsUnit f)
        (hf1 : f = 1) (z : locMod MMod stdGen T),
        ((↑(hf.unit⁻¹) : Module.End RPoly _) z) = z := by
      rintro _ hf rfl z
      let u := hf.unit
      have h1 : (u⁻¹.val * u.val) z = z := by
        have hmul : (u⁻¹ * u).val = (1 : Module.End RPoly _) := by rw [inv_mul_cancel]; rfl
        exact LinearMap.congr_fun hmul z
      have hu : u.val = 1 := hf.unit_spec
      rw [Module.End.mul_apply, hu, Module.End.one_apply] at h1
      exact h1
    exact hinv1 _ _ (by simp only [OneMemClass.coe_one, map_one]) (LocalizedModule.mk x 1)
  have hsmul2 : prodGen stdGen S ^ k • LocalizedModule.mk (prodGen stdGen (T \ S) ^ k • x) sT =
      LocalizedModule.mk x 1 := by
    rw [LocalizedModule.smul'_mk, ← mul_smul, ← mul_pow, mul_comm, hprodST]
    exact LocalizedModule.mk_eq.mpr ⟨1, by simp [sT, Submonoid.smul_def]⟩
  have hunit : IsUnit (algebraMap RPoly (Module.End RPoly (locMod MMod stdGen T))
      (prodGen stdGen T ^ k)) :=
    IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap (Submonoid.powers (prodGen stdGen T)) MMod) sT
  have hmul : prodGen stdGen (T \ S) ^ k * prodGen stdGen S ^ k = prodGen stdGen T ^ k := by
    rw [← mul_pow, hprodST]
  have hunit' : IsUnit (algebraMap RPoly (Module.End RPoly (locMod MMod stdGen T))
      (prodGen stdGen (T \ S) ^ k * prodGen stdGen S ^ k)) := hmul.symm ▸ hunit
  rw [map_mul] at hunit'
  have huS : IsUnit (algebraMap RPoly (Module.End RPoly (locMod MMod stdGen T))
      (prodGen stdGen S ^ k)) :=
    (((Commute.all _ _).map _).isUnit_mul_iff.mp hunit').2
  exact ((Module.End.isUnit_iff _).mp huS).1 (hsmul.trans hsmul2.symm)

noncomputable abbrev univSub4 : {S : Finset (Fin 4) // S.card = 4} := ⟨Finset.univ, by simp⟩

lemma mem_gradedLoc_univ (n : ℤ) (x : locMod MMod stdGen Finset.univ)
    (hx : x ∈ gradedLocSubmodule ℳSub stdGen Finset.univ n) :
    ∃ (k : ℕ) (P : RPoly),
      ((0 ≤ n + ((4 * k : ℕ) : ℤ) ∧ P ∈ 𝒜Poly (n + ((4 * k : ℕ) : ℤ)).toNat) ∨ P = 0) ∧
      x = LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) P)
        ⟨allProd ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers allProd) k⟩ := by
  refine Submodule.span_induction ?_
    ⟨0, 0, Or.inr rfl, by simp⟩
    (fun x₁ x₂ _ _ ⟨k₁, P₁, hP₁, hx₁⟩ ⟨k₂, P₂, hP₂, hx₂⟩ => ?_)
    (fun r x₁ _ ⟨k₁, P₁, hP₁, hx₁⟩ => ?_) hx
  · rintro _ ⟨k, y, hy, rfl⟩
    have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
    rw [hcard, mul_comm k 4] at hy
    by_cases hnn : 0 ≤ n + ((4 * k : ℕ) : ℤ)
    · simp only [ℳSub, hnn, ↓reduceIte] at hy
      rcases hy with ⟨P, hP, rfl⟩
      exact ⟨k, P, Or.inl ⟨hnn, hP⟩, rfl⟩
    · simp only [ℳSub, hnn, ↓reduceIte, Submodule.mem_bot] at hy
      rw [hy]; exact ⟨k, 0, Or.inr rfl, rfl⟩
  · refine ⟨k₁ + k₂, allProd ^ k₂ * P₁ + allProd ^ k₁ * P₂, ?_, ?_⟩
    · rcases hP₁ with ⟨hnn1, h1⟩ | rfl <;> rcases hP₂ with ⟨hnn2, h2⟩ | rfl
      · left
        have hm1 := SetLike.mul_mem_graded (allProd_pow_mem_𝒜 k₂) h1
        have hm2 := SetLike.mul_mem_graded (allProd_pow_mem_𝒜 k₁) h2
        have hd1 : 4 * k₂ + (n + ((4 * k₁ : ℕ) : ℤ)).toNat =
            (n + ((4 * (k₁ + k₂) : ℕ) : ℤ)).toNat := by omega
        have hd2 : 4 * k₁ + (n + ((4 * k₂ : ℕ) : ℤ)).toNat =
            (n + ((4 * (k₁ + k₂) : ℕ) : ℤ)).toNat := by omega
        rw [hd1] at hm1; rw [hd2] at hm2
        exact ⟨by omega, Submodule.add_mem _ hm1 hm2⟩
      · left; rw [mul_zero, add_zero]
        have hm1 := SetLike.mul_mem_graded (allProd_pow_mem_𝒜 k₂) h1
        have hd1 : 4 * k₂ + (n + ((4 * k₁ : ℕ) : ℤ)).toNat =
            (n + ((4 * (k₁ + k₂) : ℕ) : ℤ)).toNat := by omega
        rw [hd1] at hm1; exact ⟨by omega, hm1⟩
      · left; rw [mul_zero, zero_add]
        have hm2 := SetLike.mul_mem_graded (allProd_pow_mem_𝒜 k₁) h2
        have hd2 : 4 * k₁ + (n + ((4 * k₂ : ℕ) : ℤ)).toNat =
            (n + ((4 * (k₁ + k₂) : ℕ) : ℤ)).toNat := by omega
        rw [hd2] at hm2; exact ⟨by omega, hm2⟩
      · right; simp
    · rw [hx₁, hx₂, LocalizedModule.mk_add_mk]
      refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
      change (1 : RPoly) • (allProd ^ (k₁ + k₂) •
          Ideal.Quotient.mk (Ideal.span {theta}) (allProd ^ k₂ * P₁ + allProd ^ k₁ * P₂)) =
        (1 : RPoly) • ((allProd ^ k₁ * allProd ^ k₂) •
          (allProd ^ k₂ • Ideal.Quotient.mk (Ideal.span {theta}) P₁ +
           allProd ^ k₁ • Ideal.Quotient.mk (Ideal.span {theta}) P₂))
      rw [one_smul, one_smul, pow_add]; rfl
  · refine ⟨k₁, r • P₁, ?_, ?_⟩
    · rcases hP₁ with ⟨hnn1, h1⟩ | rfl
      · exact Or.inl ⟨hnn1, Submodule.smul_mem _ r h1⟩
      · exact Or.inr (smul_zero r)
    · rw [hx₁, ← IsScalarTower.algebraMap_smul RPoly r, LocalizedModule.smul'_mk,
        IsScalarTower.algebraMap_smul]
      rfl

lemma exists_bdry_monomial (n : ℤ) (k : ℕ) (j : Fin 4) (e : Fin 4 →₀ ℕ) (r : R₀)
    (hdeg : ((e.sum fun _ l => l : ℕ) : ℤ) = n + ((4 * k : ℕ) : ℤ)) (hkj : k ≤ e j) :
    ∃ β ∈ gradedCechSubmodule ℳSub stdGen 3 n,
      (cechDiff MMod stdGen 3 β) univSub4 =
        LocalizedModule.mk
          (Ideal.Quotient.mk (Ideal.span {theta}) (MvPolynomial.monomial e r))
          ⟨allProd ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers allProd) k⟩ := by
  let Sj : {S : Finset (Fin 4) // S.card = 3} := ⟨Finset.univ.erase j, by simp⟩
  let sgn : ℤ := (-1 : ℤ) ^ ((Finset.univ : Finset (Fin 4)).filter (· < j)).card
  let e' : Fin 4 →₀ ℕ := e - Finsupp.single j k
  let Q : RPoly := sgn • MvPolynomial.monomial e' r
  have hQdeg : e'.sum (fun _ l => l) = (n + ((k * 3 : ℕ) : ℤ)).toNat ∧
      0 ≤ n + ((k * 3 : ℕ) : ℤ) := by
    have hsum : e'.sum (fun _ l => l) + k = e.sum (fun _ l => l) := by
      rw [Finsupp.sum_fintype e' _ (fun _ => rfl), Finsupp.sum_fintype e _ (fun _ => rfl)]
      have hsub : ∀ l : Fin 4, e' l = e l - (if l = j then k else 0) := fun l => by
        by_cases h : l = j
        · subst h; simp [e']
        · simp [e', Finsupp.single_eq_of_ne' (Ne.symm h), h]
      simp only [hsub, Fin.sum_univ_four]
      fin_cases j <;> (dsimp at hkj ⊢; omega)
    omega
  have hQmem : Ideal.Quotient.mk (Ideal.span {theta}) Q ∈
      ℳSub (n + ((k * Sj.1.card : ℕ) : ℤ)) := by
    have hc3 : Sj.1.card = 3 := Sj.2
    rw [hc3]
    simp only [ℳSub, hQdeg.2, ↓reduceIte, ← hQdeg.1]
    refine ⟨Q, ?_, rfl⟩
    unfold Q
    rw [← Int.cast_smul_eq_zsmul R₀]
    refine Submodule.smul_mem _ (sgn : R₀) ?_
    refine MvPolynomial.isHomogeneous_monomial r ?_
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
    simp only [smul_eq_mul, mul_one]
  let xj : locMod MMod stdGen Sj.1 :=
    LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) Q)
      ⟨prodGen stdGen Sj.1 ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩
  let β : cechTerm MMod stdGen 3 := fun S => if h : S = Sj then h ▸ xj else 0
  refine ⟨β, fun S _ => ?_, ?_⟩
  · by_cases h : S = Sj
    · subst h; simp only [β, ↓reduceDIte]
      exact Submodule.subset_span ⟨k, _, hQmem, rfl⟩
    · simp only [β, dif_neg h]; exact Submodule.zero_mem _
  · simp only [cechDiff, univSub4, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single ⟨j, Finset.mem_univ j⟩]
    · have hSj_eq : (⟨Finset.univ.erase j, by simp⟩ : {S : Finset (Fin 4) // S.card = 3}) = Sj :=
        rfl
      change sgn • locRes MMod stdGen (Finset.erase_subset j Finset.univ)
        (β ⟨Finset.univ.erase j, by simp⟩) = _
      dsimp only [β]
      rw [dif_pos hSj_eq, locRes_mk_stdGen]
      have hsdiff : Finset.univ \ Finset.univ.erase j = {j} := by ext l; simp
      have hprod : prodGen stdGen (Finset.univ \ Finset.univ.erase j) = MvPolynomial.X j := by
        rw [hsdiff]; simp [prodGen, stdGen]
      rw [hprod]
      have hmulQ : sgn • (MvPolynomial.X j ^ k * Q) = MvPolynomial.monomial e r := by
        unfold Q
        rw [mul_smul_comm, smul_smul]
        have hsgn2 : sgn * sgn = 1 := by
          unfold sgn; rw [← pow_add, ← two_mul]; exact Even.neg_one_pow ⟨_, two_mul _⟩
        rw [hsgn2, one_smul, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
          MvPolynomial.monomial_mul, one_mul]
        refine congr_arg (fun d => MvPolynomial.monomial d r) (Finsupp.ext fun l => ?_)
        by_cases hlj : l = j
        · subst hlj
          simp only [e', Finsupp.coe_add, Finsupp.coe_tsub, Finsupp.coe_smul,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same,
            mul_one]
          omega
        · have hs0 : (Finsupp.single j k) l = 0 := Finsupp.single_eq_of_ne' (Ne.symm hlj)
          have hs1 : (Finsupp.single j (1 : ℕ)) l = 0 := Finsupp.single_eq_of_ne' (Ne.symm hlj)
          simp only [e', Finsupp.coe_add, Finsupp.coe_tsub, Finsupp.coe_smul,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hs0, hs1, mul_zero,
            zero_add, Nat.sub_zero]
      change sgn • LocalizedModule.mk
        (Ideal.Quotient.mk (Ideal.span {theta}) (MvPolynomial.X j ^ k * Q)) _ = _
      have hzmk : sgn • LocalizedModule.mk
          (Ideal.Quotient.mk (Ideal.span {theta}) (MvPolynomial.X j ^ k * Q))
          ⟨allProd ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers allProd) k⟩ =
          LocalizedModule.mk
          (Ideal.Quotient.mk (Ideal.span {theta}) (sgn • (MvPolynomial.X j ^ k * Q)))
          ⟨allProd ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers allProd) k⟩ := by
        rw [← Int.cast_smul_eq_zsmul RPoly, LocalizedModule.smul'_mk,
          Int.cast_smul_eq_zsmul RPoly, ← map_zsmul]
      rw [hzmk, hmulQ]
    · rintro ⟨l, _⟩ _ hlj
      have hne : (⟨Finset.univ.erase l, by simp⟩ : {S : Finset (Fin 4) // S.card = 3}) ≠ Sj := by
        intro heq
        have hval : Finset.univ.erase l = Finset.univ.erase j := congr_arg Subtype.val heq
        have hmem : j ∈ Finset.univ.erase l := Finset.mem_erase.mpr
          ⟨fun h => hlj (Subtype.ext h.symm), Finset.mem_univ j⟩
        rw [hval] at hmem
        exact (Finset.notMem_erase j Finset.univ) hmem
      change ((-1 : ℤ) ^ _) • locRes MMod stdGen (Finset.erase_subset l Finset.univ)
        (β ⟨Finset.univ.erase l, by simp⟩) = 0
      dsimp only [β]
      rw [dif_neg hne, map_zero, zsmul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))

lemma exists_bdry_no_int (n : ℤ) (k : ℕ) (hnn : 0 ≤ n + ((4 * k : ℕ) : ℤ))
    (R : RPoly) (hR : R ∈ 𝒜Poly (n + ((4 * k : ℕ) : ℤ)).toNat)
    (hRint : ∀ e : Fin 4 →₀ ℕ, (∀ j : Fin 4, e j < k) → MvPolynomial.coeff e R = 0) :
    ∃ β ∈ gradedCechSubmodule ℳSub stdGen 3 n,
      (cechDiff MMod stdGen 3 β) univSub4 =
        LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) R)
          ⟨allProd ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers allProd) k⟩ := by
  classical
  have hterm : ∀ e ∈ R.support,
      ∃ β ∈ gradedCechSubmodule ℳSub stdGen 3 n,
        (cechDiff MMod stdGen 3 β) univSub4 =
          LocalizedModule.mk
            (Ideal.Quotient.mk (Ideal.span {theta})
              (MvPolynomial.monomial e (MvPolynomial.coeff e R)))
            ⟨allProd ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers allProd) k⟩ := by
    intro e he
    have hnot : ¬ ∀ j : Fin 4, e j < k := fun hall =>
      (MvPolynomial.mem_support_iff.mp he) (hRint e hall)
    obtain ⟨j, hkj⟩ : ∃ j : Fin 4, k ≤ e j := by
      by_contra hall
      exact hnot fun j => lt_of_not_ge fun hge => hall ⟨j, hge⟩
    have hdeg : e.sum (fun _ l => l) = (n + ((4 * k : ℕ) : ℤ)).toNat := by
      simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using
        hR (MvPolynomial.mem_support_iff.mp he)
    exact exists_bdry_monomial n k j e (MvPolynomial.coeff e R) (by omega) hkj
  choose βfn hβmem hβeq using hterm
  refine ⟨∑ e ∈ R.support.attach, βfn e.1 e.2,
    Submodule.sum_mem _ fun e _ => hβmem e.1 e.2, ?_⟩
  rw [map_sum]
  simp only [Finset.sum_apply, hβeq]
  conv_rhs => rw [R.as_sum]
  rw [map_sum, ← Finset.sum_attach R.support]
  let s : Submonoid.powers allProd :=
    ⟨allProd ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers allProd) k⟩
  let mkL : MMod →+ locMod MMod stdGen Finset.univ :=
    { toFun := fun v => LocalizedModule.mk v s
      map_zero' := by simp
      map_add' := fun v₁ v₂ => by
        rw [LocalizedModule.mk_add_mk]
        exact LocalizedModule.mk_eq.mpr ⟨1, by
          simp [Submonoid.smul_def, smul_add, mul_smul]⟩ }
  exact (map_sum mkL _ _).symm

lemma exists_no_int_of_slice_zero (n : ℤ) (hn4 : n ≤ -4) (k : ℕ)
    (hk_big : upperIdx n + 2 ≤ k) (hnn : 0 ≤ n + ((4 * k : ℕ) : ℤ))
    (P : RPoly) (hPhom : P ∈ 𝒜Poly (n + ((4 * k : ℕ) : ℤ)).toNat)
    (hslice0 : polySlice n k P = 0) :
    ∃ Qsum : RPoly,
      P - theta * Qsum ∈ 𝒜Poly (n + ((4 * k : ℕ) : ℤ)).toNat ∧
      (∀ e : Fin 4 →₀ ℕ, (∀ j : Fin 4, e j < k) →
        MvPolynomial.coeff e (P - theta * Qsum) = 0) := by
  classical
  have hgm : ∀ m : Finset.Icc 3 (upperIdx n),
      ∃ g : Neg3 (m.1 + 1) → R₀,
        psiMap m.1 g = fun t =>
          let d : ℕ := (-n - (m.1 : ℤ)).toNat
          if t.1.1 ≤ k ∧ t.1.2.1 ≤ k ∧ t.1.2.2 ≤ k ∧ d ≤ k then
            MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm
              ![k - t.1.1, k - t.1.2.1, k - t.1.2.2, k - d]) P
          else 0 := fun m =>
    (Submodule.Quotient.mk_eq_zero _).mp (congr_fun hslice0 m)
  choose gfn hgfn using hgm
  let Qsum : RPoly := ∑ m : Finset.Icc 3 (upperIdx n),
    ∑ s : Neg3 (m.1 + 1),
      let d : ℕ := (-n - (m.1 : ℤ)).toNat
      if s.1.1 ≤ k ∧ s.1.2.1 ≤ k ∧ s.1.2.2 ≤ k ∧ d ≤ k then
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm
            ![k - s.1.1, k - s.1.2.1, k - s.1.2.2, k - d]) (gfn m s)
      else 0
  have hRhom : P - theta * Qsum ∈ 𝒜Poly (n + ((4 * k : ℕ) : ℤ)).toNat := by
    refine Submodule.sub_mem _ hPhom ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun ⟨m, hm⟩ _ => ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun ⟨⟨a, b, c⟩, hs⟩ _ => ?_
    obtain ⟨ha, hb, hc, hsum⟩ := mem_Neg3.mp hs
    have hmI := Finset.mem_Icc.mp hm
    simp only [upperIdx, hn4, ↓reduceIte] at hmI
    by_cases hle : a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ (-n - (m : ℤ)).toNat ≤ k
    · simp only [hle, and_self, ↓reduceIte]
      have hqm : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
          ![k - a, k - b, k - c, k - (-n - (m : ℤ)).toNat])
          (gfn ⟨m, hm⟩ ⟨(a, b, c), hs⟩) ∈
          𝒜Poly ((n + ((4 * k : ℕ) : ℤ)).toNat - 1) := by
        refine MvPolynomial.isHomogeneous_monomial _ ?_
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
        simp only [smul_eq_mul, mul_one]
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
        change (k - a) + (k - b) + (k - c) + (k - (-n - (m : ℤ)).toNat) = _
        dsimp only at ha hb hc hsum hmI; omega
      have hmul := SetLike.mul_mem_graded theta_mem_𝒜1 hqm
      have hidx : 1 + ((n + ((4 * k : ℕ) : ℤ)).toNat - 1) =
          (n + ((4 * k : ℕ) : ℤ)).toNat := by dsimp only at ha hb hc hsum hmI; omega
      rwa [hidx] at hmul
    · simp only [hle, ↓reduceIte, mul_zero]; exact Submodule.zero_mem _
  refine ⟨Qsum, hRhom, fun e he => ?_⟩
  rw [MvPolynomial.coeff_sub, sub_eq_zero]
  by_cases hdeg : e.sum (fun _ l => l) = (n + ((4 * k : ℕ) : ℤ)).toNat
  · have h0 := he 0; have h1 := he 1; have h2 := he 2; have h3 := he 3
    have hsum4 : e.sum (fun _ l => l) = e 0 + e 1 + e 2 + e 3 := by
      rw [Finsupp.sum_fintype e _ (fun _ => rfl), Fin.sum_univ_four]
    let a := k - e 0; let b := k - e 1; let c := k - e 2; let d := k - e 3
    let m := a + b + c
    have hm_in : m ∈ Finset.Icc 3 (upperIdx n) := by
      rw [Finset.mem_Icc]; simp only [upperIdx, hn4, ↓reduceIte]; dsimp only [a, b, c, m]; omega
    have ht_in : (a, b, c) ∈ Neg3 m :=
      mem_Neg3.mpr ⟨by dsimp only [a]; omega, by dsimp only [b]; omega,
        by dsimp only [c]; omega, rfl⟩
    have hd_eq : (-n - (m : ℤ)).toNat = d := by dsimp only [a, b, c, d, m]; omega
    have hle : a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ d ≤ k :=
      ⟨Nat.sub_le k _, Nat.sub_le k _, Nat.sub_le k _, Nat.sub_le k _⟩
    have he_eq : e = Finsupp.equivFunOnFinite.symm ![k - a, k - b, k - c, k - d] := by
      ext j; fin_cases j <;> (dsimp [a, b, c, d]; omega)
    have hgf := congr_fun (hgfn ⟨m, hm_in⟩) ⟨(a, b, c), ht_in⟩
    dsimp only at hgf
    rw [hd_eq, if_pos hle, ← he_eq] at hgf
    rw [← hgf]
    have hcm : ∀ (r : R₀) (j : Fin 4),
        MvPolynomial.coeff e (MvPolynomial.C r * MvPolynomial.X j * Qsum) =
          r * (if 0 < e j then MvPolynomial.coeff (e - Finsupp.single j 1) Qsum else 0) := by
      intro r j
      rw [mul_assoc, MvPolynomial.coeff_C_mul, mul_comm (MvPolynomial.X j),
        MvPolynomial.coeff_mul_X']
      by_cases hj : 0 < e j
      · simp [hj, Finsupp.mem_support_iff.mpr (show e j ≠ 0 by omega)]
      · simp [hj, show j ∉ e.support by rw [Finsupp.mem_support_iff]; omega]
    have hcoeffQ : ∀ (a' b' c' : ℕ) (ht' : (a', b', c') ∈ Neg3 (m + 1)),
        a' ≤ k → b' ≤ k → c' ≤ k →
        MvPolynomial.coeff
          (Finsupp.equivFunOnFinite.symm ![k - a', k - b', k - c', k - d]) Qsum =
          gfn ⟨m, hm_in⟩ ⟨(a', b', c'), ht'⟩ := by
      intro a' b' c' ht' ha' hb' hc'
      have hdl : (-n - (m : ℤ)).toNat ≤ k := by rw [hd_eq]; exact hle.2.2.2
      dsimp only [Qsum]
      simp only [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single ⟨m, hm_in⟩]
      · rw [Finset.sum_eq_single ⟨(a', b', c'), ht'⟩]
        · dsimp only
          rw [if_pos ⟨ha', hb', hc', hdl⟩, hd_eq, MvPolynomial.coeff_monomial, if_pos rfl]
        · rintro ⟨⟨a₂, b₂, c₂⟩, ht₂⟩ _ hne
          dsimp only
          by_cases hle₂ : a₂ ≤ k ∧ b₂ ≤ k ∧ c₂ ≤ k ∧ (-n - (m : ℤ)).toNat ≤ k
          · rw [if_pos hle₂, hd_eq, MvPolynomial.coeff_monomial, if_neg]
            intro hf
            have q0 := congr_fun (congr_arg Finsupp.equivFunOnFinite hf) 0
            have q1 := congr_fun (congr_arg Finsupp.equivFunOnFinite hf) 1
            have q2 := congr_fun (congr_arg Finsupp.equivFunOnFinite hf) 2
            simp only [Equiv.apply_symm_apply] at q0 q1 q2; dsimp at q0 q1 q2
            exact hne (Subtype.ext (by simp only [Prod.mk.injEq]; omega))
          · rw [if_neg hle₂, MvPolynomial.coeff_zero]
        · intro h'; exact False.elim (h' (Finset.mem_univ _))
      · rintro ⟨m₂, hm₂⟩ _ hne
        refine Finset.sum_eq_zero fun ⟨⟨a₂, b₂, c₂⟩, _⟩ _ => ?_
        dsimp only
        by_cases hle₂ : a₂ ≤ k ∧ b₂ ≤ k ∧ c₂ ≤ k ∧ (-n - (m₂ : ℤ)).toNat ≤ k
        · rw [if_pos hle₂, MvPolynomial.coeff_monomial, if_neg]
          intro hf
          have q3 := congr_fun (congr_arg Finsupp.equivFunOnFinite hf) 3
          simp only [Equiv.apply_symm_apply] at q3; dsimp only [Matrix.cons_val] at q3
          have hm₂I := Finset.mem_Icc.mp hm₂
          simp only [upperIdx, hn4, ↓reduceIte] at hm₂I
          have hmI' := Finset.mem_Icc.mp hm_in
          simp only [upperIdx, hn4, ↓reduceIte] at hmI'
          exact hne (Subtype.ext (by dsimp only [a, b, c, d, m] at q3 hd_eq ⊢; omega))
        · rw [if_neg hle₂, MvPolynomial.coeff_zero]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    symm
    have hmI := Finset.mem_Icc.mp hm_in
    simp only [upperIdx, hn4, ↓reduceIte] at hmI
    simp only [theta, add_mul, MvPolynomial.coeff_add, hcm, psiMap, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hmk : m + 2 ≤ k := le_trans (Nat.add_le_add_right (Finset.mem_Icc.mp hm_in).2 2) hk_big
    have ha1 : a + 1 ≤ k := by
      have : a ≤ m := le_trans (Nat.le_add_right a b) (Nat.le_add_right _ c)
      omega
    have hb1 : b + 1 ≤ k := by
      have : b ≤ m := le_trans (Nat.le_add_left b a) (Nat.le_add_right _ c)
      omega
    have hc1 : c + 1 ≤ k := by
      have : c ≤ m := Nat.le_add_left c (a + b)
      omega
    have hta : (a + 1, b, c) ∈ Neg3 (m + 1) :=
      mem_Neg3.mpr ⟨Nat.le_add_left 1 a, (mem_Neg3.mp ht_in).2.1, (mem_Neg3.mp ht_in).2.2.1,
        by show a + 1 + b + c = a + b + c + 1; ring⟩
    have htb : (a, b + 1, c) ∈ Neg3 (m + 1) :=
      mem_Neg3.mpr ⟨(mem_Neg3.mp ht_in).1, Nat.le_add_left 1 b, (mem_Neg3.mp ht_in).2.2.1,
        by show a + (b + 1) + c = a + b + c + 1; ring⟩
    have htc : (a, b, c + 1) ∈ Neg3 (m + 1) :=
      mem_Neg3.mpr ⟨(mem_Neg3.mp ht_in).1, (mem_Neg3.mp ht_in).2.1, Nat.le_add_left 1 c,
        by show a + b + (c + 1) = a + b + c + 1; ring⟩
    have hpos0 : 0 < e 0 := Nat.pos_of_ne_zero fun h => by
      have h' : k - e 0 + 1 ≤ k := ha1; rw [h, Nat.sub_zero] at h'; omega
    have hpos1 : 0 < e 1 := Nat.pos_of_ne_zero fun h => by
      have h' : k - e 1 + 1 ≤ k := hb1; rw [h, Nat.sub_zero] at h'; omega
    have hpos2 : 0 < e 2 := Nat.pos_of_ne_zero fun h => by
      have h' : k - e 2 + 1 ≤ k := hc1; rw [h, Nat.sub_zero] at h'; omega
    congr 1; congr 1
    · have hes : e - Finsupp.single 0 1 =
          Finsupp.equivFunOnFinite.symm ![k - (a + 1), k - b, k - c, k - d] := by
        have h0s : e 0 - 1 = k - (a + 1) := by show e 0 - 1 = k - (k - e 0 + 1); omega
        have h1s : e 1 = k - b := by show e 1 = k - (k - e 1); omega
        have h2s : e 2 = k - c := by show e 2 = k - (k - e 2); omega
        have h3s : e 3 = k - d := by show e 3 = k - (k - e 3); omega
        ext j; fin_cases j <;> simp [h0s, h1s, h2s, h3s]
      rw [if_pos hpos0, hes, hcoeffQ (a + 1) b c hta ha1 hle.2.1 hle.2.2.1]
    · have hes : e - Finsupp.single 1 1 =
          Finsupp.equivFunOnFinite.symm ![k - a, k - (b + 1), k - c, k - d] := by
        have h0s : e 0 = k - a := by show e 0 = k - (k - e 0); omega
        have h1s : e 1 - 1 = k - (b + 1) := by show e 1 - 1 = k - (k - e 1 + 1); omega
        have h2s : e 2 = k - c := by show e 2 = k - (k - e 2); omega
        have h3s : e 3 = k - d := by show e 3 = k - (k - e 3); omega
        ext j; fin_cases j <;> simp [h0s, h1s, h2s, h3s]
      rw [if_pos hpos1, hes, hcoeffQ a (b + 1) c htb hle.1 hb1 hle.2.2.1]
    · have hes : e - Finsupp.single 2 1 =
          Finsupp.equivFunOnFinite.symm ![k - a, k - b, k - (c + 1), k - d] := by
        have h0s : e 0 = k - a := by show e 0 = k - (k - e 0); omega
        have h1s : e 1 = k - b := by show e 1 = k - (k - e 1); omega
        have h2s : e 2 - 1 = k - (c + 1) := by show e 2 - 1 = k - (k - e 2 + 1); omega
        have h3s : e 3 = k - d := by show e 3 = k - (k - e 3); omega
        ext j; fin_cases j <;> simp [h0s, h1s, h2s, h3s]
      rw [if_pos hpos2, hes, hcoeffQ a b (c + 1) htc hle.1 hle.2.1 hc1]
  · have hP0 : MvPolynomial.coeff e P = 0 := by
      by_contra hne
      have hw := hPhom hne
      exact hdeg (by simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hw)
    have hQ0 : MvPolynomial.coeff e (theta * Qsum) = 0 := by
      by_contra hne
      have hthQ : theta * Qsum ∈ 𝒜Poly (n + ((4 * k : ℕ) : ℤ)).toNat := by
        have := Submodule.sub_mem _ hPhom hRhom
        simpa using this
      have hw := hthQ hne
      exact hdeg (by simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hw)
    rw [hP0, hQ0]

lemma mk_pow_shift {A E : Type*} [CommRing A] [AddCommGroup E] [Module A E]
    (u : A) (m : E) (k₀ sh : ℕ) :
    (LocalizedModule.mk m
      ⟨u ^ k₀, Submonoid.pow_mem _ (Submonoid.mem_powers u) k₀⟩ :
        LocalizedModule (Submonoid.powers u) E) =
    LocalizedModule.mk ((u ^ sh) • m)
      ⟨u ^ (k₀ + sh), Submonoid.pow_mem _ (Submonoid.mem_powers u) (k₀ + sh)⟩ := by
  refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
  rw [one_smul, one_smul]
  change (u ^ (k₀ + sh)) • m = (u ^ k₀) • ((u ^ sh) • m)
  rw [smul_smul, ← pow_add]

lemma mk_allProd_shift (P₀ : RPoly) (k₀ sh : ℕ) :
    (LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) P₀)
      ⟨allProd ^ k₀, Submonoid.pow_mem _ (Submonoid.mem_powers allProd) k₀⟩ :
        locMod MMod stdGen Finset.univ) =
    LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) (allProd ^ sh * P₀))
      ⟨allProd ^ (k₀ + sh), Submonoid.pow_mem _ (Submonoid.mem_powers allProd) (k₀ + sh)⟩ :=
  mk_pow_shift allProd (Ideal.Quotient.mk (Ideal.span {theta}) P₀) k₀ sh

/-- Exact `R₀`-linear isomorphism `gradedLocalCohomologyComp ℳSub stdGen 4 n ≃ₗ[R₀] HModel n`. -/
noncomputable def cohomEquivHModel (n : ℤ) :
    gradedLocalCohomologyComp ℳSub stdGen 4 n ≃ₗ[R₀] HModel n := by
  let U4 : {S : Finset (Fin 4) // S.card = 4} := univSub4
  let Z := gradedCechCocycles ℳSub stdGen 4 n
  let B := gradedCechCoboundaries ℳSub stdGen 4 n
  let φZ : Z →ₗ[R₀] HModel n :=
    (locUnivSlice n).comp ((LinearMap.proj (R := R₀) U4).comp Z.subtype)
  have hB_le : B.comap Z.subtype ≤ LinearMap.ker φZ := by
    rintro ⟨α, hα⟩ hαB
    change locUnivSlice n (α U4) = 0
    change α ∈ Submodule.map ((cechDiff MMod stdGen 3).restrictScalars R₀)
      (gradedCechSubmodule ℳSub stdGen 3 n) at hαB
    rcases hαB with ⟨β, hβ, rfl⟩
    change locUnivSlice n (cechDiff MMod stdGen 3 β U4) = 0
    simp only [cechDiff, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply]
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    change locUnivSlice n (((-1 : ℤ) ^ _) •
      locRes MMod stdGen (Finset.erase_subset j.1 U4.1) (β ⟨U4.1.erase j.1, _⟩)) = 0
    rw [map_zsmul]
    suffices h0 : ∀ x ∈ gradedLocSubmodule ℳSub stdGen (Finset.univ.erase j.1) n,
        locUnivSlice n (locRes MMod stdGen (Finset.erase_subset j.1 Finset.univ) x) = 0 by
      rw [h0 _ (hβ ⟨Finset.univ.erase j.1, _⟩ trivial), smul_zero]
    intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb, add_zero])
      (fun r a _ ha => by
        have hres : locRes MMod stdGen (Finset.erase_subset j.1 Finset.univ) (r • a) =
            r • locRes MMod stdGen (Finset.erase_subset j.1 Finset.univ) a :=
          (locRes MMod stdGen (Finset.erase_subset j.1 Finset.univ)).restrictScalars R₀ |>.map_smul r a
        rw [hres, map_smul, ha, smul_zero]) hx
    rintro _ ⟨k, y, hy, rfl⟩
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [locRes_mk_stdGen]
    have hsdiff : Finset.univ \ Finset.univ.erase j.1 = {j.1} := by
      ext l; simp
    have hprod : prodGen stdGen (Finset.univ \ Finset.univ.erase j.1) = MvPolynomial.X j.1 := by
      rw [hsdiff]; simp [prodGen, stdGen]
    rw [hprod]
    change locUnivSlice n (LocalizedModule.mk
      (Ideal.Quotient.mk (Ideal.span {theta}) (MvPolynomial.X j.1 ^ k * P)) _) = 0
    rw [locUnivSlice_mk]
    -- Every monomial of `X_j^k * P` has `j`-exponent `≥ k`, so its `(k - a_j)`-coeff is `0` since `a_j ≥ 1`.
    ext ⟨m, hm⟩
    change Submodule.Quotient.mk _ = (0 : QMod m)
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨0, ?_⟩
    rw [map_zero]
    refine funext fun ⟨⟨a, b, c⟩, ht⟩ => ?_
    obtain ⟨ha, hb, hc, _⟩ := mem_Neg3.mp ht
    dsimp only at ha hb hc
    set d : ℕ := (-n - (m : ℤ)).toNat
    have hd1 : 1 ≤ d := by
      rw [Finset.mem_Icc] at hm
      by_cases hn : n ≤ -4 <;> (simp only [upperIdx, hn, ↓reduceIte] at hm; omega)
    dsimp only [polySlice, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    by_cases hle : a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ d ≤ k
    · rw [if_pos hle]
      have hxpow : MvPolynomial.X j.1 ^ k =
          (MvPolynomial.monomial (Finsupp.single j.1 k) 1 : RPoly) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow]; simp
      rw [hxpow, P.as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
      symm; refine Finset.sum_eq_zero fun e _ => ?_
      rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg]
      intro hf
      rcases j with ⟨jv, _⟩
      have hj : k + e jv =
          (![k - a, k - b, k - c, k - d] : Fin 4 → ℕ) jv := by
        simpa using congr_arg (fun f : Fin 4 →₀ ℕ => f jv) hf
      fin_cases jv <;> (dsimp at hj; omega)
    · rw [if_neg hle]
  let φ : gradedLocalCohomologyComp ℳSub stdGen 4 n →ₗ[R₀] HModel n :=
    Submodule.liftQ _ φZ hB_le
  refine LinearEquiv.ofBijective φ ⟨?_, ?_⟩
  · -- Injectivity: write `α U4 = mk (mk P) (allProd^k)` with `P ∈ 𝒜Poly (n + 4k)`, split monomials of `P`
    -- into boundary (some `e_j ≥ k`, in `B`) and interior (all `e_j < k`, in `theta * RPoly` since `polySlice = 0`).
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨⟨α, hαZ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hαC : α ∈ gradedCechSubmodule ℳSub stdGen 4 n := hαZ.1
    have hq : locUnivSlice n (α U4) = 0 := hq
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change α ∈ B
    have huniqU : ∀ S : {S : Finset (Fin 4) // S.card = 4}, S = U4 := fun ⟨S, hS⟩ =>
      Subtype.ext (Finset.eq_univ_of_card S (by simpa using hS))
    obtain ⟨k₀, P₀, hPhom₀, hαU₀⟩ := mem_gradedLoc_univ n (α U4) (hαC U4 trivial)
    let sh : ℕ := upperIdx n + 2
    let k : ℕ := k₀ + sh
    let P : RPoly := allProd ^ sh * P₀
    have hαU : α U4 = LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) P)
        ⟨allProd ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers allProd) k⟩ :=
      hαU₀.trans (mk_allProd_shift P₀ k₀ sh)
    have hPhom : (0 ≤ n + ((4 * k : ℕ) : ℤ) ∧ P ∈ 𝒜Poly (n + ((4 * k : ℕ) : ℤ)).toNat) ∨ P = 0 := by
      rcases hPhom₀ with ⟨hnn0, h0⟩ | rfl
      · left
        have hm := SetLike.mul_mem_graded (allProd_pow_mem_𝒜 sh) h0
        have hd : 4 * sh + (n + ((4 * k₀ : ℕ) : ℤ)).toNat =
            (n + ((4 * k : ℕ) : ℤ)).toNat := by dsimp [k]; omega
        rw [hd] at hm
        exact ⟨by dsimp [k]; omega, hm⟩
      · exact Or.inr (mul_zero _)
    have hk_big : upperIdx n + 2 ≤ k := by dsimp [k, sh]; omega
    have hslice0 : polySlice n k P = 0 := by
      have : locUnivSlice n (α U4) = 0 := hq
      rwa [hαU, locUnivSlice_mk] at this
    have hB_of_U4 : ∀ x : locMod MMod stdGen Finset.univ,
        (∃ β ∈ gradedCechSubmodule ℳSub stdGen 3 n, (cechDiff MMod stdGen 3 β) U4 = x) →
        ∀ γ : cechTerm MMod stdGen 4, γ U4 = x → γ ∈ B := by
      rintro x ⟨β, hβ, rfl⟩ γ hγ
      refine ⟨β, hβ, ?_⟩
      ext S; rw [huniqU S, hγ]; rfl
    rcases hPhom with ⟨hnn, hPhom⟩ | hP0
    · by_cases hn4 : n ≤ -4
      · obtain ⟨Qsum, hRhom, hRint⟩ :=
          exists_no_int_of_slice_zero n hn4 k hk_big hnn P hPhom hslice0
        have hmk_eq : Ideal.Quotient.mk (Ideal.span {theta}) P =
            Ideal.Quotient.mk (Ideal.span {theta}) (P - theta * Qsum) :=
          Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨Qsum, by ring⟩)
        refine hB_of_U4 (α U4) ?_ α rfl
        rw [hαU, hmk_eq]
        exact exists_bdry_no_int n k hnn (P - theta * Qsum) hRhom hRint
      · refine hB_of_U4 (α U4) ?_ α rfl
        rw [hαU]
        refine exists_bdry_no_int n k hnn P hPhom fun e he => ?_
        by_contra hne
        have hdeg : e.sum (fun _ l => l) = (n + ((4 * k : ℕ) : ℤ)).toNat := by
          simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hPhom hne
        have h0 := he 0; have h1 := he 1; have h2 := he 2; have h3 := he 3
        have hsum4 : e.sum (fun _ l => l) = e 0 + e 1 + e 2 + e 3 := by
          rw [Finsupp.sum_fintype e _ (fun _ => rfl), Fin.sum_univ_four]
        omega
    · refine hB_of_U4 (α U4) ⟨0, Submodule.zero_mem _, ?_⟩ α rfl
      rw [map_zero, hαU, hP0, map_zero, LocalizedModule.zero_mk]; rfl
  · -- Surjectivity: lift any `h : HModel n` using `k = upperIdx n + 1`.
    intro h
    by_cases hn4 : n ≤ -4
    · let k : ℕ := upperIdx n + 1
      choose rep hrep using fun m : Finset.Icc 3 (upperIdx n) =>
        Submodule.Quotient.mk_surjective _ (h m)
      let P : RPoly := ∑ m : Finset.Icc 3 (upperIdx n),
        ∑ t : Neg3 m.1,
          let d : ℕ := (-n - (m.1 : ℤ)).toNat
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm ![k - t.1.1, k - t.1.2.1, k - t.1.2.2, k - d])
            (rep m t)
      have hnn : 0 ≤ n + ((k * 4 : ℕ) : ℤ) := by
        simp only [k, upperIdx, hn4, ↓reduceIte]; omega
      have hPhom : P ∈ 𝒜Poly (n + ((k * 4 : ℕ) : ℤ)).toNat := by
        refine Submodule.sum_mem _ fun ⟨m, hm⟩ _ => Submodule.sum_mem _ fun ⟨⟨a, b, c⟩, ht⟩ _ => ?_
        obtain ⟨ha, hb, hc, hsum⟩ := mem_Neg3.mp ht
        rw [Finset.mem_Icc] at hm
        simp only [upperIdx, hn4, ↓reduceIte] at hm
        have hkk : m ≤ k ∧ (-n - (m : ℤ)).toNat ≤ k := by
          simp only [k, upperIdx, hn4, ↓reduceIte]; omega
        refine MvPolynomial.isHomogeneous_monomial _ ?_
        let ef : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm
          ![k - a, k - b, k - c, k - (-n - (m : ℤ)).toNat]
        change ∑ i ∈ ef.support, ef i = (n + ((k * 4 : ℕ) : ℤ)).toNat
        have hsub : ∑ i ∈ ef.support, ef i = ∑ i : Fin 4, ef i :=
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
        dsimp only at ha hb hc hsum
        rw [hsub, Fin.sum_univ_four]
        change (k - a) + (k - b) + (k - c) + (k - (-n - (m : ℤ)).toNat) = _
        omega
      let α : cechTerm MMod stdGen 4 := fun S =>
        LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) P)
          ⟨prodGen stdGen S.1 ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩
      have hαZ : α ∈ Z := by
        refine ⟨fun S _ => ?_, ?_⟩
        · have hSU : S = U4 := Subtype.ext (Finset.eq_univ_of_card S.1 (by simpa using S.2))
          subst hSU
          refine Submodule.subset_span ⟨k, Ideal.Quotient.mk _ P, ?_, rfl⟩
          have hc4 : U4.1.card = 4 := U4.2
          rw [hc4]; simp only [ℳSub, hnn, ↓reduceIte]; exact ⟨P, hPhom, rfl⟩
        · change cechDiff MMod stdGen 4 α = 0
          ext ⟨T, hT⟩
          have hle : T.card ≤ 4 := le_trans (Finset.card_le_univ T) (by simp)
          omega
      refine ⟨Submodule.Quotient.mk ⟨α, hαZ⟩, ?_⟩
      change locUnivSlice n
        (LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {theta}) P)
          ⟨allProd ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers allProd) k⟩) = h
      rw [locUnivSlice_mk]
      ext ⟨m, hm⟩
      rw [← hrep ⟨m, hm⟩]
      refine congr_arg Submodule.Quotient.mk (funext fun ⟨⟨a, b, c⟩, ht⟩ => ?_)
      obtain ⟨ha, hb, hc, hsum⟩ := mem_Neg3.mp ht
      dsimp only at ha hb hc hsum
      have hmI := Finset.mem_Icc.mp hm
      simp only [upperIdx, hn4, ↓reduceIte] at hmI
      let d : ℕ := (-n - (m : ℤ)).toNat
      have hle : a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ d ≤ k := by
        simp only [k, upperIdx, hn4, ↓reduceIte, d]; omega
      dsimp only [polySlice, LinearMap.coe_mk, AddHom.coe_mk]
      rw [if_pos hle]
      simp only [P, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single ⟨m, hm⟩]
      · rw [Finset.sum_eq_single ⟨(a, b, c), ht⟩]
        · simp
        · rintro ⟨⟨a', b', c'⟩, ht'⟩ _ hne
          obtain ⟨ha', hb', hc', hs'⟩ := mem_Neg3.mp ht'
          dsimp only at ha' hb' hc' hs'
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro hf
          have h0 := congr_fun (congr_arg Finsupp.equivFunOnFinite hf) 0
          have h1 := congr_fun (congr_arg Finsupp.equivFunOnFinite hf) 1
          have h2 := congr_fun (congr_arg Finsupp.equivFunOnFinite hf) 2
          simp only [Equiv.apply_symm_apply] at h0 h1 h2
          dsimp at h0 h1 h2
          have hle' : a' ≤ k ∧ b' ≤ k ∧ c' ≤ k := by
            simp only [k, upperIdx, hn4, ↓reduceIte]; omega
          exact hne (Subtype.ext (by simp only [Prod.mk.injEq]; omega))
        · intro h'; exact False.elim (h' (Finset.mem_univ _))
      · rintro ⟨m', hm'⟩ _ hne
        refine Finset.sum_eq_zero fun ⟨⟨a', b', c'⟩, _⟩ _ => ?_
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro hf
        have h3 := congr_fun (congr_arg Finsupp.equivFunOnFinite hf) 3
        simp only [Equiv.apply_symm_apply] at h3; dsimp at h3
        have hm'I := Finset.mem_Icc.mp hm'
        simp only [upperIdx, hn4, ↓reduceIte] at hm'I
        have hd' : (-n - (m' : ℤ)).toNat ≤ k := by
          simp only [k, upperIdx, hn4, ↓reduceIte]; omega
        exact hne (Subtype.ext (by dsimp [d] at h3 ⊢; omega))
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    · have hemp : IsEmpty (Finset.Icc 3 (upperIdx n)) := ⟨fun ⟨m, hm⟩ => by
        rw [Finset.mem_Icc] at hm; simp only [upperIdx, hn4, ↓reduceIte] at hm; omega⟩
      exact ⟨0, Subsingleton.elim _ _⟩

section GeneralLoc

variable {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
variable (𝒜 : ℕ → Submodule R₀ R) [GradedAlgebra 𝒜]
variable [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
variable (ℳ : ℤ → Submodule R₀ M)

lemma locRes_mk {r : ℕ} (f : Fin r → R) {S T : Finset (Fin r)} (hST : S ⊆ T) (k : ℕ) (m : M) :
    locRes M f hST
      (LocalizedModule.mk m
        ⟨prodGen f S ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩) =
      LocalizedModule.mk (prodGen f (T \ S) ^ k • m)
        ⟨prodGen f T ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩ := by
  let sS : Submonoid.powers (prodGen f S) :=
    ⟨prodGen f S ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩
  let sT : Submonoid.powers (prodGen f T) :=
    ⟨prodGen f T ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩
  have hprodST : prodGen f (T \ S) * prodGen f S = prodGen f T := Finset.prod_sdiff hST
  have hsmul1 : prodGen f S ^ k • locRes M f hST (LocalizedModule.mk m sS) =
      LocalizedModule.mk m 1 := by
    rw [← map_smul, LocalizedModule.smul'_mk]
    have h2 : LocalizedModule.mk (prodGen f S ^ k • m) sS = LocalizedModule.mk m 1 :=
      LocalizedModule.mk_eq.mpr ⟨1, by simp [sS]⟩
    rw [h2]
    change LocalizedModule.lift (Submonoid.powers (prodGen f S))
      (LocalizedModule.mkLinearMap (Submonoid.powers (prodGen f T)) M) _
      (LocalizedModule.mk m (1 : Submonoid.powers (prodGen f S))) = _
    rw [LocalizedModule.lift_mk]
    have hinv1 : ∀ (e : Module.End R (locMod M f T)) (he : IsUnit e)
        (he1 : e = 1) (z : locMod M f T), ((↑(he.unit⁻¹) : Module.End R _) z) = z := by
      rintro _ he rfl z
      let u := he.unit
      have h1 : (u⁻¹.val * u.val) z = z := by
        have hmul : (u⁻¹ * u).val = (1 : Module.End R _) := by rw [inv_mul_cancel]; rfl
        exact LinearMap.congr_fun hmul z
      have hu : u.val = 1 := he.unit_spec
      rw [Module.End.mul_apply, hu, Module.End.one_apply] at h1
      exact h1
    exact hinv1 _ _ (by simp only [OneMemClass.coe_one, map_one]) (LocalizedModule.mk m 1)
  have hsmul2 : prodGen f S ^ k • LocalizedModule.mk (prodGen f (T \ S) ^ k • m) sT =
      LocalizedModule.mk m 1 := by
    rw [LocalizedModule.smul'_mk, ← mul_smul, ← mul_pow, mul_comm, hprodST]
    exact LocalizedModule.mk_eq.mpr ⟨1, by simp [sT]⟩
  let ρ := algebraMap R (Module.End R (locMod M f T))
  have hunit : IsUnit (ρ (prodGen f T ^ k)) :=
    IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap (Submonoid.powers (prodGen f T)) M) sT
  have hmul : prodGen f (T \ S) ^ k * prodGen f S ^ k = prodGen f T ^ k := by
    rw [← mul_pow, hprodST]
  have hunit' : IsUnit (ρ (prodGen f (T \ S) ^ k) * ρ (prodGen f S ^ k)) := by
    rw [← map_mul, hmul]; exact hunit
  have huS : IsUnit (ρ (prodGen f S ^ k)) :=
    (((Commute.all _ _).map ρ).isUnit_mul_iff.mp hunit').2
  exact ((Module.End.isUnit_iff _).mp huS).1 (hsmul1.trans hsmul2.symm)

lemma locRes_comp_apply {r : ℕ} (f : Fin r → R) {S T U : Finset (Fin r)}
    (hST : S ⊆ T) (hTU : T ⊆ U) (x : locMod M f S) :
    locRes M f hTU (locRes M f hST x) = locRes M f (hST.trans hTU) x := by
  refine Quotient.inductionOn' x fun p => ?_
  rcases p with ⟨m, ⟨_, k, rfl⟩⟩
  change locRes M f hTU (locRes M f hST (LocalizedModule.mk m ⟨prodGen f S ^ k, _⟩)) =
    locRes M f (hST.trans hTU) (LocalizedModule.mk m ⟨prodGen f S ^ k, _⟩)
  rw [locRes_mk, locRes_mk, locRes_mk, ← mul_smul, ← mul_pow]
  have hsdiff : prodGen f (U \ T) * prodGen f (T \ S) = prodGen f (U \ S) := by
    have hdisj : Disjoint (U \ T) (T \ S) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 => (Finset.mem_sdiff.mp hj1).2 (Finset.mem_sdiff.mp hj2).1
    have hunion : (U \ T) ∪ (T \ S) = U \ S := by
      ext j; simp only [Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun h => h.elim (fun h1 => ⟨h1.1, fun hs => h1.2 (hST hs)⟩)
        (fun h2 => ⟨hTU h2.1, h2.2⟩),
        fun ⟨hu, hns⟩ => if hjt : j ∈ T then Or.inr ⟨hjt, hns⟩ else Or.inl ⟨hu, hjt⟩⟩
    unfold prodGen
    rw [← Finset.prod_union hdisj, hunion]
  rw [hsdiff]

/-- Canonical `R`-linear map `locMod M f S →ₗ[R] locMod M g T` when `prodGen f S = prodGen g T`. -/
lemma exists_locCast {r s : ℕ} {f : Fin r → R} {g : Fin s → R}
    {S : Finset (Fin r)} {T : Finset (Fin s)} (h : prodGen f S = prodGen g T) :
    ∃ φ : locMod M f S →ₗ[R] locMod M g T, ∀ (k : ℕ) (m : M),
      φ (LocalizedModule.mk m
          ⟨prodGen f S ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩) =
        LocalizedModule.mk m
          ⟨prodGen g T ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩ := by
  let φ : locMod M f S →ₗ[R] locMod M g T :=
    LocalizedModule.lift (Submonoid.powers (prodGen f S))
      (LocalizedModule.mkLinearMap (Submonoid.powers (prodGen g T)) M)
      (fun ⟨_, k, hk⟩ => by
        subst hk; rw [h]
        exact IsLocalizedModule.map_units
          (LocalizedModule.mkLinearMap (Submonoid.powers (prodGen g T)) M)
          ⟨prodGen g T ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩)
  refine ⟨φ, fun k m => ?_⟩
  let sS : Submonoid.powers (prodGen f S) :=
    ⟨prodGen f S ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩
  let sT : Submonoid.powers (prodGen g T) :=
    ⟨prodGen g T ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩
  have h1 : prodGen g T ^ k • φ (LocalizedModule.mk m sS) = LocalizedModule.mk m 1 := by
    have h1' : prodGen f S ^ k • φ (LocalizedModule.mk m sS) = LocalizedModule.mk m 1 := by
      rw [← map_smul, LocalizedModule.smul'_mk]
      have hm : LocalizedModule.mk (prodGen f S ^ k • m) sS = LocalizedModule.mk m 1 :=
        LocalizedModule.mk_eq.mpr ⟨1, by simp [sS]⟩
      rw [hm]
      change LocalizedModule.lift (Submonoid.powers (prodGen f S))
        (LocalizedModule.mkLinearMap (Submonoid.powers (prodGen g T)) M) _
        (LocalizedModule.mk m (1 : Submonoid.powers (prodGen f S))) = _
      rw [LocalizedModule.lift_mk]
      have hinv1 : ∀ (e : Module.End R (locMod M g T)) (he : IsUnit e)
          (he1 : e = 1) (z : locMod M g T), ((↑(he.unit⁻¹) : Module.End R _) z) = z := by
        rintro _ he rfl z
        let u := he.unit
        have h1 : (u⁻¹.val * u.val) z = z := by
          have hmul : (u⁻¹ * u).val = (1 : Module.End R _) := by rw [inv_mul_cancel]; rfl
          exact LinearMap.congr_fun hmul z
        have hu : u.val = 1 := he.unit_spec
        rw [Module.End.mul_apply, hu, Module.End.one_apply] at h1
        exact h1
      exact hinv1 _ _ (by simp only [OneMemClass.coe_one, map_one]) (LocalizedModule.mk m 1)
    let act : R → locMod M g T := fun r => r ^ k • φ (LocalizedModule.mk m sS)
    exact (congr_arg act h.symm).trans h1'
  have h2 : prodGen g T ^ k • LocalizedModule.mk m sT = LocalizedModule.mk m 1 := by
    rw [LocalizedModule.smul'_mk]
    exact LocalizedModule.mk_eq.mpr ⟨1, by simp [sT]⟩
  have hu : IsUnit (algebraMap R (Module.End R (locMod M g T)) (prodGen g T ^ k)) :=
    IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap (Submonoid.powers (prodGen g T)) M) sT
  exact ((Module.End.isUnit_iff _).mp hu).1 (h1.trans h2.symm)

noncomputable def locCast {r s : ℕ} {f : Fin r → R} {g : Fin s → R}
    {S : Finset (Fin r)} {T : Finset (Fin s)} (h : prodGen f S = prodGen g T) :
    locMod M f S →ₗ[R] locMod M g T :=
  Classical.choose (exists_locCast (M := M) h)

lemma locCast_mk {r s : ℕ} {f : Fin r → R} {g : Fin s → R}
    {S : Finset (Fin r)} {T : Finset (Fin s)} (h : prodGen f S = prodGen g T) (k : ℕ) (m : M) :
    locCast (M := M) h
      (LocalizedModule.mk m ⟨prodGen f S ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩) =
      LocalizedModule.mk m ⟨prodGen g T ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩ :=
  Classical.choose_spec (exists_locCast (M := M) h) k m

lemma locCast_comp_apply {r s t : ℕ} {f : Fin r → R} {g : Fin s → R} {e : Fin t → R}
    {S : Finset (Fin r)} {T : Finset (Fin s)} {U : Finset (Fin t)}
    (h1 : prodGen f S = prodGen g T) (h2 : prodGen g T = prodGen e U) (x : locMod M f S) :
    locCast (M := M) h2 (locCast (M := M) h1 x) = locCast (M := M) (h1.trans h2) x := by
  refine Quotient.inductionOn' x fun p => ?_
  rcases p with ⟨m, ⟨_, k, rfl⟩⟩
  change locCast h2 (locCast h1 (LocalizedModule.mk m ⟨prodGen f S ^ k, _⟩)) =
    locCast (h1.trans h2) (LocalizedModule.mk m ⟨prodGen f S ^ k, _⟩)
  rw [locCast_mk, locCast_mk, locCast_mk]

lemma locCast_refl_apply {r : ℕ} {f : Fin r → R} {S : Finset (Fin r)} (x : locMod M f S) :
    locCast (M := M) (rfl : prodGen f S = prodGen f S) x = x := by
  refine Quotient.inductionOn' x fun p => ?_
  rcases p with ⟨m, ⟨_, k, rfl⟩⟩
  change locCast rfl (LocalizedModule.mk m ⟨prodGen f S ^ k, _⟩) =
    LocalizedModule.mk m ⟨prodGen f S ^ k, _⟩
  exact locCast_mk rfl k m

lemma locCast_locRes {r s : ℕ} {f : Fin r → R} {g : Fin s → R}
    {S₁ S₂ : Finset (Fin r)} {T₁ T₂ : Finset (Fin s)}
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂)
    (h1 : prodGen f S₁ = prodGen g T₁) (h2 : prodGen f S₂ = prodGen g T₂)
    (hd : prodGen f (S₂ \ S₁) = prodGen g (T₂ \ T₁)) (x : locMod M f S₁) :
    locCast (M := M) h2 (locRes M f hS x) = locRes M g hT (locCast (M := M) h1 x) := by
  refine Quotient.inductionOn' x fun p => ?_
  rcases p with ⟨m, ⟨_, k, rfl⟩⟩
  change locCast h2 (locRes M f hS (LocalizedModule.mk m ⟨prodGen f S₁ ^ k, _⟩)) =
    locRes M g hT (locCast h1 (LocalizedModule.mk m ⟨prodGen f S₁ ^ k, _⟩))
  rw [locRes_mk, locCast_mk, locCast_mk, locRes_mk, hd]

lemma locCast_mem_gradedLoc {r s : ℕ} {f : Fin r → R} {g : Fin s → R}
    {S : Finset (Fin r)} {T : Finset (Fin s)}
    (h : prodGen f S = prodGen g T) (hcard : S.card = T.card) {n : ℤ} {x : locMod M f S}
    (hx : x ∈ gradedLocSubmodule ℳ f S n) :
    locCast (M := M) h x ∈ gradedLocSubmodule ℳ g T n := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by
      have hsc : locCast (M := M) h (c • a) = c • locCast (M := M) h a :=
        ((locCast (M := M) h).restrictScalars R₀).map_smul c a
      rw [hsc]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨k, m, hm, rfl⟩
  rw [locCast_mk]
  exact Submodule.subset_span ⟨k, m, hcard ▸ hm, rfl⟩

lemma prodGen_mem_𝒜 {r : ℕ} {f : Fin r → R} (hf : ∀ j, f j ∈ 𝒜 1) (S : Finset (Fin r)) :
    prodGen f S ∈ 𝒜 S.card := by
  classical
  unfold prodGen
  induction S using Finset.induction_on with
  | empty => simpa using SetLike.one_mem_graded 𝒜
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.add_comm]
    exact SetLike.mul_mem_graded (hf j) ih

lemma prodGen_pow_mem_𝒜 {r : ℕ} {f : Fin r → R} (hf : ∀ j, f j ∈ 𝒜 1)
    (S : Finset (Fin r)) (k : ℕ) :
    prodGen f S ^ k ∈ 𝒜 (k * S.card) :=
  SetLike.pow_mem_graded k (prodGen_mem_𝒜 𝒜 hf S)

lemma locRes_mem_gradedLoc (hℳ : IsZGradedModule 𝒜 ℳ) {r : ℕ} {f : Fin r → R}
    (hf : ∀ j, f j ∈ 𝒜 1) {S T : Finset (Fin r)} (hST : S ⊆ T) {n : ℤ} {x : locMod M f S}
    (hx : x ∈ gradedLocSubmodule ℳ f S n) :
    locRes M f hST x ∈ gradedLocSubmodule ℳ f T n := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by
      have hsc : locRes M f hST (c • a) = c • locRes M f hST a :=
        ((locRes M f hST).restrictScalars R₀).map_smul c a
      rw [hsc]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨k, m, hm, rfl⟩
  rw [locRes_mk]
  refine Submodule.subset_span ⟨k, prodGen f (T \ S) ^ k • m, ?_, rfl⟩
  have hmem := hℳ (k * (T \ S).card) (n + ((k * S.card : ℕ) : ℤ))
    (prodGen_pow_mem_𝒜 𝒜 hf (T \ S) k) hm
  have hcard : (T \ S).card + S.card = T.card := Finset.card_sdiff_add_card_eq_card hST
  have hidx : ((k * (T \ S).card : ℕ) : ℤ) + (n + ((k * S.card : ℕ) : ℤ)) =
      n + ((k * T.card : ℕ) : ℤ) := by
    have : k * (T \ S).card + k * S.card = k * T.card := by rw [← mul_add, hcard]
    omega
  rwa [hidx] at hmem

lemma cechDiff_apply {r : ℕ} (f : Fin r → R) (p : ℕ) (α : cechTerm M f p)
    (T : {S : Finset (Fin r) // S.card = p + 1}) :
    cechDiff M f p α T =
      ∑ j ∈ T.1.attach,
        ((-1 : ℤ) ^ (T.1.filter (· < j.1)).card) •
          locRes M f (Finset.erase_subset j.1 T.1)
            (α ⟨T.1.erase j.1,
              (Finset.card_erase_of_mem j.2).trans
                ((congr_arg (· - 1) T.2).trans (Nat.add_sub_cancel p 1))⟩) := by
  let S : Finset {x // x ∈ T.1} := T.1.attach
  have h1 : cechDiff M f p α T =
      (∑ j ∈ S, ((-1 : ℤ) ^ (T.1.filter (· < j.1)).card) •
        (locRes M f (Finset.erase_subset j.1 T.1)).comp
          (LinearMap.proj (⟨T.1.erase j.1,
            (Finset.card_erase_of_mem j.2).trans
              ((congr_arg (· - 1) T.2).trans (Nat.add_sub_cancel p 1))⟩ :
              {U : Finset (Fin r) // U.card = p}))) α := rfl
  rw [h1, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

end GeneralLoc

lemma cechDiff_mem_gradedCech {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    (𝒜 : ℕ → Submodule R₀ R) [GradedAlgebra 𝒜]
    [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
    (ℳ : ℤ → Submodule R₀ M) (hℳ : IsZGradedModule 𝒜 ℳ) {r : ℕ} {f : Fin r → R}
    (hf : ∀ j, f j ∈ 𝒜 1) {p : ℕ} {n : ℤ} {α : cechTerm M f p}
    (hα : α ∈ gradedCechSubmodule ℳ f p n) :
    cechDiff M f p α ∈ gradedCechSubmodule ℳ f (p + 1) n := by
  intro T _
  rw [cechDiff_apply]
  refine (gradedLocSubmodule ℳ f T.1 n).sum_mem fun j _ => ?_
  exact (gradedLocSubmodule ℳ f T.1 n).toAddSubgroup.zsmul_mem
    (locRes_mem_gradedLoc 𝒜 ℳ hℳ hf (Finset.erase_subset j.1 T.1)
      (hα ⟨T.1.erase j.1, (Finset.card_erase_of_mem j.2).trans
        ((congr_arg (· - 1) T.2).trans (Nat.add_sub_cancel p 1))⟩ trivial)) _

section GeneralLoc2

variable {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
variable (𝒜 : ℕ → Submodule R₀ R) [GradedAlgebra 𝒜]
variable [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
variable (ℳ : ℤ → Submodule R₀ M)

omit [GradedAlgebra 𝒜] in
lemma smul_mem_gradedLoc (hℳ : IsZGradedModule 𝒜 ℳ) {r : ℕ} {f : Fin r → R}
    {S : Finset (Fin r)} {d : ℕ} {n : ℤ} {a : R} (ha : a ∈ 𝒜 d)
    {x : locMod M f S} (hx : x ∈ gradedLocSubmodule ℳ f S n) :
    a • x ∈ gradedLocSubmodule ℳ f S (n + (d : ℤ)) := by
  refine Submodule.span_induction ?_ (by rw [smul_zero]; exact Submodule.zero_mem _)
    (fun u v _ _ hu hv => by rw [smul_add]; exact Submodule.add_mem _ hu hv)
    (fun c u _ hu => by rw [smul_comm a c u]; exact Submodule.smul_mem _ c hu) hx
  rintro _ ⟨k, m, hm, rfl⟩
  rw [LocalizedModule.smul'_mk]
  refine Submodule.subset_span ⟨k, a • m, ?_, rfl⟩
  have hmem := hℳ d (n + ((k * S.card : ℕ) : ℤ)) ha hm
  have hidx : (d : ℤ) + (n + ((k * S.card : ℕ) : ℤ)) =
      n + (d : ℤ) + ((k * S.card : ℕ) : ℤ) := by ring
  rwa [hidx] at hmem

omit [GradedAlgebra 𝒜] in
lemma smul_mem_gradedCech (hℳ : IsZGradedModule 𝒜 ℳ) {r : ℕ} {f : Fin r → R}
    {p d : ℕ} {n : ℤ} {a : R} (ha : a ∈ 𝒜 d)
    {α : cechTerm M f p} (hα : α ∈ gradedCechSubmodule ℳ f p n) :
    a • α ∈ gradedCechSubmodule ℳ f p (n + (d : ℤ)) :=
  fun S _ => smul_mem_gradedLoc 𝒜 ℳ hℳ ha (hα S trivial)

end GeneralLoc2

lemma cechDiff_cechDiff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {r : ℕ} (f : Fin r → R) (p : ℕ) (α : cechTerm M f p) :
    cechDiff M f (p + 1) (cechDiff M f p α) = 0 := by
  ext U
  rw [cechDiff_apply]
  let P : Finset (Fin r × Fin r) := (U.1 ×ˢ U.1).filter fun q => q.1 ≠ q.2
  have hterm : ∀ q ∈ P, ((U.1.erase q.1).erase q.2).card = p := by
    rintro ⟨j, l⟩ hq
    simp only [P, Finset.mem_filter, Finset.mem_product] at hq
    have hl : l ∈ U.1.erase j := Finset.mem_erase.mpr ⟨hq.2.symm, hq.1.2⟩
    have hc1 := Finset.card_erase_of_mem hl
    have hc2 := Finset.card_erase_of_mem hq.1.1
    have hU := U.2
    dsimp only; omega
  let F : (q : Fin r × Fin r) → q ∈ P → locMod M f U.1 := fun q hq =>
    (((-1 : ℤ) ^ (U.1.filter (· < q.1)).card) *
     ((-1 : ℤ) ^ ((U.1.erase q.1).filter (· < q.2)).card)) •
      locRes M f ((Finset.erase_subset q.2 (U.1.erase q.1)).trans (Finset.erase_subset q.1 U.1))
        (α ⟨(U.1.erase q.1).erase q.2, hterm q hq⟩)
  have hexpand : (∑ j ∈ U.1.attach,
      ((-1 : ℤ) ^ (U.1.filter (· < j.1)).card) •
        locRes M f (Finset.erase_subset j.1 U.1)
          (cechDiff M f p α ⟨U.1.erase j.1,
            by have := Finset.card_erase_of_mem j.2; have := U.2; omega⟩)) =
      ∑ q ∈ P.attach, F q.1 q.2 := by
    have hinner : ∀ j ∈ U.1.attach,
        ((-1 : ℤ) ^ (U.1.filter (· < j.1)).card) •
          locRes M f (Finset.erase_subset j.1 U.1)
            (cechDiff M f p α ⟨U.1.erase j.1,
              by have := Finset.card_erase_of_mem j.2; have := U.2; omega⟩) =
          ∑ l ∈ (U.1.erase j.1).attach,
            (((-1 : ℤ) ^ (U.1.filter (· < j.1)).card) *
             ((-1 : ℤ) ^ ((U.1.erase j.1).filter (· < l.1)).card)) •
              locRes M f ((Finset.erase_subset l.1 (U.1.erase j.1)).trans
                (Finset.erase_subset j.1 U.1))
                (α ⟨(U.1.erase j.1).erase l.1, by
                  have := Finset.card_erase_of_mem l.2
                  have := Finset.card_erase_of_mem j.2
                  have := U.2; omega⟩) := by
      intro j _
      have hzs : ∀ (z : ℤ) (s : Finset {x // x ∈ U.1.erase j.1})
          (g : {x // x ∈ U.1.erase j.1} → locMod M f U.1),
          z • ∑ x ∈ s, g x = ∑ x ∈ s, z • g x := fun z s g => by
        classical
        induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sum_empty, zsmul_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, zsmul_add, ih]
      rw [cechDiff_apply, map_sum, hzs]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_zsmul, smul_smul, locRes_comp_apply]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun s _ => ⟨(s.1.1, s.2.1), by
        have hl := Finset.mem_erase.mp s.2.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨s.1.2, hl.2⟩, hl.1.symm⟩⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun s₁ _ s₂ _ h => by
        have hp := congr_arg Subtype.val h
        simp only [Prod.mk.injEq] at hp
        rcases s₁ with ⟨⟨j₁, hj₁⟩, ⟨l₁, hl₁⟩⟩
        rcases s₂ with ⟨⟨j₂, hj₂⟩, ⟨l₂, hl₂⟩⟩
        dsimp only at hp
        rcases hp with ⟨rfl, rfl⟩; rfl)
      (fun q _ => by
        rcases q with ⟨⟨j, l⟩, hq⟩
        simp only [P, Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨⟨⟨j, hq.1.1⟩, ⟨l, Finset.mem_erase.mpr ⟨hq.2.symm, hq.1.2⟩⟩⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hexpand]
  let P₁ := P.attach.filter fun q => q.1.2 < q.1.1
  let P₂ := P.attach.filter fun q => ¬ q.1.2 < q.1.1
  rw [← Finset.sum_filter_add_sum_filter_not P.attach (fun q => q.1.2 < q.1.1)]
  have hswap : ∑ q ∈ P₂, F q.1 q.2 = ∑ q ∈ P₁, F (q.1.2, q.1.1) (by
      have hq := q.2; simp only [P, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩) := by
    refine (Finset.sum_bij
      (fun (q : {q // q ∈ P}) (_ : q ∈ P₁) => (⟨(q.1.2, q.1.1), by
        have h := q.2; simp only [P, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩⟩ : {q // q ∈ P}))
      (fun q hq => by
        have hlt : q.1.2 < q.1.1 := (Finset.mem_filter.mp hq).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, fun hle => ?_⟩
        exact lt_asymm hlt hle)
      (fun q₁ _ q₂ _ h => by
        have hp := congr_arg Subtype.val h
        exact Subtype.ext (Prod.ext (congr_arg Prod.snd hp) (congr_arg Prod.fst hp)))
      (fun q hq => by
        have hnlt := (Finset.mem_filter.mp hq).2
        have hne := (Finset.mem_filter.mp q.2).2
        have hlt : q.1.1 < q.1.2 := lt_of_le_of_ne (not_lt.mp hnlt) hne
        refine ⟨⟨(q.1.2, q.1.1), by
          have h := q.2; simp only [P, Finset.mem_filter, Finset.mem_product] at h ⊢
          exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hlt⟩,
          Subtype.ext (Prod.ext rfl rfl)⟩)
      (fun _ _ => rfl)).symm
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hlt : q.1.2 < q.1.1 := (Finset.mem_filter.mp hq).2
  rcases q with ⟨⟨j, l⟩, hqP⟩
  dsimp only at hlt
  have hqU := (Finset.mem_filter.mp hqP).1
  rw [Finset.mem_product] at hqU
  have hfl : (U.1.erase j).filter (· < l) = U.1.filter (· < l) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hx⟩, hxl⟩ => ⟨hx, hxl⟩,
      fun ⟨hx, hxl⟩ => ⟨⟨fun hxj => by subst hxj; exact lt_asymm hlt hxl, hx⟩, hxl⟩⟩
  have hfj : U.1.filter (· < j) = insert l ((U.1.erase l).filter (· < j)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨hx, hxj⟩ => if hxl : x = l then Or.inl hxl else Or.inr ⟨⟨hxl, hx⟩, hxj⟩,
      fun h => h.elim (fun hxl => hxl ▸ ⟨hqU.2, hlt⟩) (fun ⟨⟨_, hx⟩, hxj⟩ => ⟨hx, hxj⟩)⟩
  have hnotmem : l ∉ (U.1.erase l).filter (· < j) := fun h =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hcj : (U.1.filter (· < j)).card = ((U.1.erase l).filter (· < j)).card + 1 := by
    rw [hfj, Finset.card_insert_of_notMem hnotmem]
  have hec : (U.1.erase l).erase j = (U.1.erase j).erase l := Finset.erase_right_comm
  have hval : ∀ (S₁ S₂ : Finset (Fin r)) (hS : S₁ = S₂) (h1 : S₁ ⊆ U.1) (h2 : S₂ ⊆ U.1)
      (hc1 : S₁.card = p) (hc2 : S₂.card = p),
      locRes M f h1 (α ⟨S₁, hc1⟩) = locRes M f h2 (α ⟨S₂, hc2⟩) := by
    rintro S₁ _ rfl h1 h2 hc1 hc2
    cases Subsingleton.elim h1 h2
    cases Subsingleton.elim hc1 hc2
    rfl
  dsimp only [F]
  rw [hval _ _ hec _ ((Finset.erase_subset l (U.1.erase j)).trans (Finset.erase_subset j U.1))
      _ (hterm (j, l) hqP), ← add_smul, hfl, hcj, pow_succ]
  have hzero : (-1 : ℤ) ^ ((U.1.erase l).filter (· < j)).card * (-1) *
        (-1 : ℤ) ^ (U.1.filter (· < l)).card +
      (-1 : ℤ) ^ (U.1.filter (· < l)).card *
        (-1 : ℤ) ^ ((U.1.erase l).filter (· < j)).card = 0 := by ring
  rw [hzero, zero_smul]

section GeneralLoc3

variable {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
variable (𝒜 : ℕ → Submodule R₀ R) [GradedAlgebra 𝒜]
variable [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
variable (ℳ : ℤ → Submodule R₀ M)

/-- Natural cochain-to-cohomology induced `R₀`-linear equiv from a graded cochain map. -/
noncomputable def inducedCohomMap {r s : ℕ} {f : Fin r → R} {g : Fin s → R}
    (i : ℕ) (n : ℤ)
    (φ : cechTerm M f i →ₗ[R₀] cechTerm M g i)
    (hZ : ∀ α ∈ gradedCechCocycles ℳ f i n, φ α ∈ gradedCechCocycles ℳ g i n)
    (hB : ∀ α ∈ gradedCechCocycles ℳ f i n,
      α ∈ gradedCechCoboundaries ℳ f i n → φ α ∈ gradedCechCoboundaries ℳ g i n) :
    gradedLocalCohomologyComp ℳ f i n →ₗ[R₀] gradedLocalCohomologyComp ℳ g i n :=
  Submodule.mapQ
    ((gradedCechCoboundaries ℳ f i n).comap (gradedCechCocycles ℳ f i n).subtype)
    ((gradedCechCoboundaries ℳ g i n).comap (gradedCechCocycles ℳ g i n).subtype)
    { toFun := fun x => ⟨φ x.1, hZ x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add φ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul φ c x.1) }
    (fun x hx => hB x.1 x.2 hx)

/-! ### Step 1: Appending one redundant homogeneous degree-1 element `a ∈ 𝒜 1 ∩ span(f)` -/

lemma exists_lift_insert (hℳ : IsZGradedModule 𝒜 ℳ) {m : ℕ} {f' : Fin m → R}
    (hf' : ∀ j, f' j ∈ 𝒜 1) {T : Finset (Fin m)} {j₀ : Fin m} (hj₀ : j₀ ∉ T)
    {n : ℤ} {x : locMod M f' (insert j₀ T)} (hx : x ∈ gradedLocSubmodule ℳ f' (insert j₀ T) n) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      ∃ y ∈ gradedLocSubmodule ℳ f' T (n + (K : ℤ)),
        locRes M f' (Finset.subset_insert j₀ T) y = (f' j₀ ^ K) • x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k, v, hv, rfl⟩
    refine ⟨k, fun K hK => ?_⟩
    let y : locMod M f' T := LocalizedModule.mk ((f' j₀ ^ (K - k)) • v)
      ⟨prodGen f' T ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩
    refine ⟨y, Submodule.subset_span ⟨k, (f' j₀ ^ (K - k)) • v, ?_, rfl⟩, ?_⟩
    · have hpow : f' j₀ ^ (K - k) ∈ 𝒜 (K - k) := by
        simpa using SetLike.pow_mem_graded (K - k) (hf' j₀)
      have hmem := hℳ (K - k) (n + ((k * (insert j₀ T).card : ℕ) : ℤ)) hpow hv
      have hcard : (insert j₀ T).card = T.card + 1 := Finset.card_insert_of_notMem hj₀
      have hidx : ((K - k : ℕ) : ℤ) + (n + ((k * (insert j₀ T).card : ℕ) : ℤ)) =
          n + (K : ℤ) + ((k * T.card : ℕ) : ℤ) := by
        rw [hcard]
        have : (K - k) + k * (T.card + 1) = K + k * T.card := by
          rw [mul_add, mul_one]; omega
        omega
      rwa [hidx] at hmem
    · dsimp only [y]
      rw [locRes_mk, LocalizedModule.smul'_mk, ← mul_smul]
      have hsdiff : insert j₀ T \ T = {j₀} := by
        ext l; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2,
          fun hl => hl.symm ▸ ⟨Or.inl rfl, hj₀⟩⟩
      have hpg : prodGen f' (insert j₀ T \ T) = f' j₀ := by
        rw [hsdiff]; simp [prodGen]
      rw [hpg, ← pow_add, Nat.add_sub_of_le hK]
  · exact ⟨0, fun K _ => ⟨0, Submodule.zero_mem _, by rw [map_zero, smul_zero]⟩⟩
  · rintro x₁ x₂ _ _ ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    refine ⟨max K₁ K₂, fun K hK => ?_⟩
    obtain ⟨y₁, hy₁, he₁⟩ := h₁ K (le_trans (le_max_left _ _) hK)
    obtain ⟨y₂, hy₂, he₂⟩ := h₂ K (le_trans (le_max_right _ _) hK)
    exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by rw [map_add, he₁, he₂, smul_add]⟩
  · rintro c x₁ _ ⟨K₁, h₁⟩
    refine ⟨K₁, fun K hK => ?_⟩
    obtain ⟨y₁, hy₁, he₁⟩ := h₁ K hK
    refine ⟨c • y₁, Submodule.smul_mem _ c hy₁, ?_⟩
    have hsc : locRes M f' (Finset.subset_insert j₀ T) (c • y₁) =
        c • locRes M f' (Finset.subset_insert j₀ T) y₁ :=
      ((locRes M f' (Finset.subset_insert j₀ T)).restrictScalars R₀).map_smul c y₁
    rw [hsc, he₁, smul_comm c (f' j₀ ^ K) x₁]

lemma exists_pow_kill_of_locRes_insert_zero {m : ℕ} {f' : Fin m → R}
    {S : Finset (Fin m)} {j₀ : Fin m} (hj₀ : j₀ ∉ S) {x : locMod M f' S}
    (hx : locRes M f' (Finset.subset_insert j₀ S) x = 0) :
    ∃ K : ℕ, (f' j₀ ^ K) • x = 0 := by
  refine Quotient.inductionOn' x (fun p hp => ?_) hx
  rcases p with ⟨v, ⟨_, k, rfl⟩⟩
  have hmk : locRes M f' (Finset.subset_insert j₀ S)
      (LocalizedModule.mk v ⟨prodGen f' S ^ k,
        Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩) =
      LocalizedModule.mk 0 1 := by
    have hz : (LocalizedModule.mk (0 : M)
        (1 : Submonoid.powers (prodGen f' (insert j₀ S)))) = 0 := LocalizedModule.zero_mk 1
    rw [hz]; exact hp
  rw [locRes_mk] at hmk
  obtain ⟨u, heq⟩ := LocalizedModule.mk_eq.mp hmk
  obtain ⟨t, ht⟩ : ∃ t : ℕ, prodGen f' (insert j₀ S) ^ t = u.1 := u.2
  have hsdiff : prodGen f' (insert j₀ S \ S) = f' j₀ := by
    have : insert j₀ S \ S = {j₀} := by
      ext l; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun hl => hl.symm ▸ ⟨Or.inl rfl, hj₀⟩⟩
    rw [this]; simp [prodGen]
  have hpins : prodGen f' (insert j₀ S) = f' j₀ * prodGen f' S :=
    Finset.prod_insert hj₀
  have hkill : prodGen f' S ^ t • (f' j₀ ^ (t + k) • v) = 0 := by
    have h0 : u.1 • ((1 : R) • (prodGen f' (insert j₀ S \ S) ^ k • v)) =
        u.1 • (prodGen f' (insert j₀ S) ^ k • (0 : M)) := heq
    rw [← ht, hsdiff, one_smul, smul_zero, smul_zero, hpins, mul_pow] at h0
    have hmul1 : (f' j₀ ^ t * prodGen f' S ^ t) • (f' j₀ ^ k • v) =
        (f' j₀ ^ t * prodGen f' S ^ t * f' j₀ ^ k) • v := (mul_smul _ _ _).symm
    have hmul2 : prodGen f' S ^ t • (f' j₀ ^ (t + k) • v) =
        (prodGen f' S ^ t * f' j₀ ^ (t + k)) • v := (mul_smul _ _ _).symm
    have hcomm : prodGen f' S ^ t * f' j₀ ^ (t + k) =
        f' j₀ ^ t * prodGen f' S ^ t * f' j₀ ^ k := by rw [pow_add]; ring
    rw [hmul2, hcomm, ← hmul1]; exact h0
  refine ⟨t + k, ?_⟩
  rw [← LocalizedModule.zero_mk 1]
  change (f' j₀ ^ (t + k)) • LocalizedModule.mk v ⟨prodGen f' S ^ k, _⟩ =
    LocalizedModule.mk 0 1
  rw [LocalizedModule.smul'_mk]
  exact LocalizedModule.mk_eq.mpr
    ⟨⟨prodGen f' S ^ t, Submonoid.pow_mem _ (Submonoid.mem_powers _) t⟩, by
      simp [Submonoid.smul_def, hkill]⟩

lemma unit_of_mem_finset {m : ℕ} {f' : Fin m → R} {T : Finset (Fin m)} {j : Fin m}
    (hj : j ∈ T) (N : ℕ) :
    IsUnit (algebraMap R (Module.End R (locMod M f' T)) (f' j ^ N)) := by
  let ρ := algebraMap R (Module.End R (locMod M f' T))
  have hT : IsUnit (ρ (prodGen f' T)) :=
    IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap (Submonoid.powers (prodGen f' T)) M)
      ⟨prodGen f' T, Submonoid.mem_powers _⟩
  have hfac : prodGen f' (T.erase j) * f' j = prodGen f' T :=
    Finset.prod_erase_mul T f' hj
  have hmul : IsUnit (ρ (prodGen f' (T.erase j)) * ρ (f' j)) := by
    rw [← map_mul, hfac]; exact hT
  have hjU : IsUnit (ρ (f' j)) :=
    (((Commute.all _ _).map ρ).isUnit_mul_iff.mp hmul).2
  rw [map_pow]; exact hjU.pow N

lemma exists_div_mem_pow (hℳ : IsZGradedModule 𝒜 ℳ) {m : ℕ} {f' : Fin m → R}
    (hf' : ∀ j, f' j ∈ 𝒜 1) {T : Finset (Fin m)} {l : Fin m} (hl : l ∈ T)
    (N : ℕ) {n : ℤ} {x : locMod M f' T}
    (hx : x ∈ gradedLocSubmodule ℳ f' T (n + (N : ℤ))) :
    ∃ y ∈ gradedLocSubmodule ℳ f' T n, (f' l ^ N) • y = x := by
  refine Submodule.span_induction ?_
    ⟨0, Submodule.zero_mem _, smul_zero _⟩
    (fun _ _ _ _ ⟨y₁, hy₁, he₁⟩ ⟨y₂, hy₂, he₂⟩ =>
      ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by rw [smul_add, he₁, he₂]⟩)
    (fun c _ _ ⟨y₁, hy₁, he₁⟩ =>
      ⟨c • y₁, Submodule.smul_mem _ c hy₁, by rw [smul_comm, he₁]⟩) hx
  rintro _ ⟨k, v, hv, rfl⟩
  let y : locMod M f' T := LocalizedModule.mk (prodGen f' (T.erase l) ^ N • v)
    ⟨prodGen f' T ^ (k + N), Submonoid.pow_mem _ (Submonoid.mem_powers _) (k + N)⟩
  refine ⟨y, Submodule.subset_span ⟨k + N, prodGen f' (T.erase l) ^ N • v, ?_, rfl⟩, ?_⟩
  · have hmem := hℳ (N * (T.erase l).card) (n + (N : ℤ) + ((k * T.card : ℕ) : ℤ))
      (prodGen_pow_mem_𝒜 𝒜 hf' (T.erase l) N) hv
    have hcpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨l, hl⟩
    have hce : (T.erase l).card = T.card - 1 := Finset.card_erase_of_mem hl
    have hidx : ((N * (T.erase l).card : ℕ) : ℤ) + (n + (N : ℤ) + ((k * T.card : ℕ) : ℤ)) =
        n + (((k + N) * T.card : ℕ) : ℤ) := by
      rw [hce]
      have : N * (T.card - 1) + N + k * T.card = (k + N) * T.card := by
        have h1 : N * (T.card - 1) + N = N * T.card := by
          cases htc : T.card with
          | zero => omega
          | succ c => simp [mul_add]
        rw [h1, add_mul, add_comm]
      omega
    rwa [hidx] at hmem
  · dsimp only [y]
    have hpe : prodGen f' (T.erase l) * f' l = prodGen f' T := Finset.prod_erase_mul T f' hl
    rw [LocalizedModule.smul'_mk, ← mul_smul, ← mul_pow, mul_comm (f' l), hpe]
    exact LocalizedModule.mk_eq.mpr ⟨1, by
      change (1 : R) • (prodGen f' T ^ k • (prodGen f' T ^ N • v)) =
        (1 : R) • (prodGen f' T ^ (k + N) • v)
      rw [one_smul, one_smul, ← mul_smul, ← pow_add]⟩

lemma natCast_mem_𝒜0 (k : ℕ) : (k : R) ∈ 𝒜 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (𝒜 0).add_mem ih (SetLike.one_mem_graded 𝒜)

lemma homog_deg1_span {r : ℕ} {f : Fin r → R} (hf : ∀ j, f j ∈ 𝒜 1)
    {a : R} (ha1 : a ∈ 𝒜 1) (haspan : a ∈ Ideal.span (Set.range f)) :
    ∃ b : Fin r → R, (∀ j, b j ∈ 𝒜 0) ∧ a = ∑ j : Fin r, b j * f j := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp haspan
  refine ⟨fun j => GradedRing.proj 𝒜 0 (c j), fun j => Subtype.prop _, ?_⟩
  have ha_proj : GradedRing.proj 𝒜 1 a = a :=
    DirectSum.decompose_of_mem_same 𝒜 ha1
  rw [← ha_proj, ← hc]
  simp only [smul_eq_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 (c j), Finset.sum_mul]
  rw [map_sum]
  by_cases h0 : (0 : ℕ) ∈ (DirectSum.decompose 𝒜 (c j)).support
  · rw [Finset.sum_eq_single 0]
    · have hm : (DirectSum.decompose 𝒜 (c j) 0 : R) * f j ∈ 𝒜 1 :=
        SetLike.mul_mem_graded (Subtype.prop _) (hf j)
      exact DirectSum.decompose_of_mem_same 𝒜 hm
    · intro d _ hd0
      have hm : (DirectSum.decompose 𝒜 (c j) d : R) * f j ∈ 𝒜 (d + 1) :=
        SetLike.mul_mem_graded (Subtype.prop _) (hf j)
      exact DirectSum.decompose_of_mem_ne 𝒜 hm (by omega)
    · intro hn; exact False.elim (hn h0)
  · have hc0 : GradedRing.proj 𝒜 0 (c j) = 0 := by
      change (DirectSum.decompose 𝒜 (c j) 0 : R) = 0
      have : DirectSum.decompose 𝒜 (c j) 0 = 0 := DFinsupp.notMem_support_iff.mp h0
      rw [this, ZeroMemClass.coe_zero]
    rw [hc0, zero_mul]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
    have hm : (DirectSum.decompose 𝒜 (c j) d : R) * f j ∈ 𝒜 (d + 1) :=
      SetLike.mul_mem_graded (Subtype.prop _) (hf j)
    exact DirectSum.decompose_of_mem_ne 𝒜 hm (by omega)

lemma homog_sum_pow_decomp {r : ℕ} {f : Fin r → R} (hf : ∀ j, f j ∈ 𝒜 1)
    {b : Fin r → R} (hb : ∀ j, b j ∈ 𝒜 0) (K : Fin r → ℕ) (s : Finset (Fin r)) :
    ∃ q : Fin r → R,
      (∀ j ∈ s, q j ∈ 𝒜 ((∑ l ∈ s, K l) + 1 - K j)) ∧
      (∑ j ∈ s, b j * f j) ^ ((∑ l ∈ s, K l) + 1) = ∑ j ∈ s, q j * f j ^ K j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, fun _ h => False.elim (Finset.notMem_empty _ h), by simp⟩
  | insert j₀ s hj₀ ih =>
    obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ := ih
    let Ns : ℕ := (∑ l ∈ s, K l) + 1
    let N : ℕ := K j₀ + Ns
    have hN : (∑ l ∈ insert j₀ s, K l) + 1 = N := by
      simp only [N, Ns, Finset.sum_insert hj₀, add_assoc]
    let u : R := b j₀ * f j₀
    let v : R := ∑ j ∈ s, b j * f j
    have hu1 : u ∈ 𝒜 1 := by simpa using SetLike.mul_mem_graded (hb j₀) (hf j₀)
    have hv1 : v ∈ 𝒜 1 := Submodule.sum_mem _ fun j _ =>
      by simpa using SetLike.mul_mem_graded (hb j) (hf j)
    have hpow1 : ∀ {w : R}, w ∈ 𝒜 1 → ∀ d : ℕ, w ^ d ∈ 𝒜 d := fun hw d => by
      simpa using SetLike.pow_mem_graded d hw
    let hiSet := (Finset.range (N + 1)).filter fun t => K j₀ ≤ t
    let loSet := (Finset.range (N + 1)).filter fun t => ¬ K j₀ ≤ t
    let qj₀ : R := ∑ t ∈ hiSet,
      (N.choose t : R) * b j₀ ^ K j₀ * u ^ (t - K j₀) * v ^ (N - t)
    let pref : R := ∑ t ∈ loSet,
      (N.choose t : R) * u ^ t * v ^ (K j₀ - t)
    let q : Fin r → R := fun j => if j = j₀ then qj₀ else pref * q₀ j
    refine ⟨q, ?_, ?_⟩
    · intro j hj
      rw [hN]
      rcases Finset.mem_insert.mp hj with hjj | hjs
      · rw [hjj]; simp only [q, ↓reduceIte]
        refine Submodule.sum_mem _ fun t ht => ?_
        simp only [hiSet, Finset.mem_filter, Finset.mem_range] at ht
        have h1 : (N.choose t : R) * b j₀ ^ K j₀ ∈ 𝒜 0 := by
          have hbK : b j₀ ^ K j₀ ∈ 𝒜 0 := by simpa using SetLike.pow_mem_graded (K j₀) (hb j₀)
          simpa using SetLike.mul_mem_graded (natCast_mem_𝒜0 𝒜 (N.choose t)) hbK
        have h2 := SetLike.mul_mem_graded h1 (hpow1 hu1 (t - K j₀))
        have h3 := SetLike.mul_mem_graded h2 (hpow1 hv1 (N - t))
        have hdeg : 0 + (t - K j₀) + (N - t) = N - K j₀ := by omega
        rwa [hdeg] at h3
      · have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hjs)
        simp only [q, hne, ↓reduceIte]
        have hpref : pref ∈ 𝒜 (K j₀) := by
          refine Submodule.sum_mem _ fun t ht => ?_
          simp only [loSet, Finset.mem_filter, Finset.mem_range] at ht
          have h1 := SetLike.mul_mem_graded (natCast_mem_𝒜0 𝒜 (N.choose t)) (hpow1 hu1 t)
          have h2 := SetLike.mul_mem_graded h1 (hpow1 hv1 (K j₀ - t))
          have hdeg : 0 + t + (K j₀ - t) = K j₀ := by omega
          rwa [hdeg] at h2
        have hKj : K j ≤ Ns := by
          have : K j ≤ ∑ l ∈ s, K l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hjs
          omega
        have hm := SetLike.mul_mem_graded hpref (hq₀_mem j hjs)
        have hdeg : K j₀ + (Ns - K j) = N - K j := by omega
        rwa [hdeg] at hm
    · rw [hN, Finset.sum_insert hj₀]
      change (u + v) ^ N = _
      rw [add_pow, ← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun t => K j₀ ≤ t)]
      have hhi : (∑ t ∈ hiSet, u ^ t * v ^ (N - t) * (N.choose t : R)) =
          qj₀ * f j₀ ^ K j₀ := by
        dsimp only [qj₀]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hle : K j₀ ≤ t := (Finset.mem_filter.mp ht).2
        have hut : u ^ t = b j₀ ^ K j₀ * f j₀ ^ K j₀ * u ^ (t - K j₀) := by
          conv_lhs => rw [show t = K j₀ + (t - K j₀) by omega, pow_add]
          dsimp only [u]; rw [mul_pow]
        rw [hut]; ring
      have hlo : (∑ t ∈ loSet, u ^ t * v ^ (N - t) * (N.choose t : R)) =
          ∑ j ∈ s, (pref * q₀ j) * f j ^ K j := by
        have hfac : (∑ t ∈ loSet, u ^ t * v ^ (N - t) * (N.choose t : R)) =
            pref * v ^ Ns := by
          dsimp only [pref]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hlt : ¬ K j₀ ≤ t := (Finset.mem_filter.mp ht).2
          have hnt : N - t = (K j₀ - t) + Ns := by omega
          rw [hnt, pow_add]; ring
        rw [hfac, hq₀_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hhi, hlo, Finset.sum_insert hj₀]
      simp only [q, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j hjs => ?_
      have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hjs)
      simp only [hne, ↓reduceIte]

end GeneralLoc3

lemma exact_containsLast {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    (𝒜 : ℕ → Submodule R₀ R) [GradedAlgebra 𝒜]
    [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
    (ℳ : ℤ → Submodule R₀ M) (hℳ : IsZGradedModule 𝒜 ℳ) {r : ℕ} {f : Fin r → R}
    (hf : ∀ j, f j ∈ 𝒜 1) {a : R} (ha1 : a ∈ 𝒜 1) (haspan : a ∈ Ideal.span (Set.range f))
    (q : ℕ) (n : ℤ) (α : cechTerm M (Fin.snoc f a) (q + 1))
    (hα_gr : α ∈ gradedCechSubmodule ℳ (Fin.snoc f a) (q + 1) n)
    (hα_last : ∀ S : {S : Finset (Fin (r + 1)) // S.card = q + 1}, Fin.last r ∉ S.1 → α S = 0)
    (hα_coc : cechDiff M (Fin.snoc f a) (q + 1) α = 0) :
    ∃ β : cechTerm M (Fin.snoc f a) q,
      β ∈ gradedCechSubmodule ℳ (Fin.snoc f a) q n ∧
      (∀ T : {T : Finset (Fin (r + 1)) // T.card = q}, Fin.last r ∉ T.1 → β T = 0) ∧
      cechDiff M (Fin.snoc f a) q β = α := by
  classical
  let f' : Fin (r + 1) → R := Fin.snoc f a
  let last : Fin (r + 1) := Fin.last r
  have hf' : ∀ j : Fin (r + 1), f' j ∈ 𝒜 1 :=
    Fin.lastCases (by simpa [f'] using ha1) (fun j => by simpa [f'] using hf j)
  have hf'last : f' last = a := by simp [f', last]
  -- Sublemma: for each `j₀ : Fin r`, some power `(f j₀)^K • α` is a coboundary from `K^q_{n + K}`.
  have hkill_j : ∀ j₀ : Fin r, ∃ (K : ℕ) (β : cechTerm M f' q),
      β ∈ gradedCechSubmodule ℳ f' q (n + (K : ℤ)) ∧
      (∀ T : {T : Finset (Fin (r + 1)) // T.card = q}, last ∉ T.1 → β T = 0) ∧
      cechDiff M f' q β = (f j₀ ^ K) • α := by
    intro j₀
    let j' : Fin (r + 1) := j₀.castSucc
    have hj'f : f' j' = f j₀ := by simp [f', j']
    have hj'ne : j' ≠ last := Fin.castSucc_ne_last j₀
    have hliftT : ∀ T : {T : Finset (Fin (r + 1)) // T.card = q},
        ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
          ∀ (_ : last ∈ T.1) (hj'T : j' ∉ T.1),
            ∃ y ∈ gradedLocSubmodule ℳ f' T.1 (n + (K : ℤ)),
              locRes M f' (Finset.subset_insert j' T.1) y =
                (f' j' ^ K) • α ⟨insert j' T.1,
                  by rw [Finset.card_insert_of_notMem hj'T, T.2]⟩ := by
      intro T
      by_cases hcond : last ∈ T.1 ∧ j' ∉ T.1
      · obtain ⟨K₀, hK₀⟩ := exists_lift_insert 𝒜 ℳ hℳ hf' hcond.2
          (hα_gr ⟨insert j' T.1, by rw [Finset.card_insert_of_notMem hcond.2, T.2]⟩ trivial)
        exact ⟨K₀, fun K hK _ _ => hK₀ K hK⟩
      · exact ⟨0, fun _ _ hl hj => False.elim (hcond ⟨hl, hj⟩)⟩
    choose KT hKT using hliftT
    let K₁ : ℕ := Finset.univ.sup KT
    let η : cechTerm M f' q := fun T =>
      if h : last ∈ T.1 ∧ j' ∉ T.1 then
        ((-1 : ℤ) ^ ((insert j' T.1).filter (· < j')).card) •
          Classical.choose (hKT T K₁ (Finset.le_sup (Finset.mem_univ T)) h.1 h.2)
      else 0
    have hη_gr : η ∈ gradedCechSubmodule ℳ f' q (n + (K₁ : ℤ)) := by
      intro T _
      dsimp only [η]
      split_ifs with h
      · exact (gradedLocSubmodule ℳ f' T.1 (n + (K₁ : ℤ))).toAddSubgroup.zsmul_mem
          (Classical.choose_spec (hKT T K₁ (Finset.le_sup (Finset.mem_univ T)) h.1 h.2)).1 _
      · exact Submodule.zero_mem _
    have hη_last : ∀ T : {T : Finset (Fin (r + 1)) // T.card = q}, last ∉ T.1 → η T = 0 := by
      intro T hnl; dsimp only [η]; rw [dif_neg (fun h => hnl h.1)]
    let γ : cechTerm M f' (q + 1) := (f' j' ^ K₁) • α - cechDiff M f' q η
    have hγ_last : ∀ S : {S : Finset (Fin (r + 1)) // S.card = q + 1}, last ∉ S.1 → γ S = 0 := by
      intro S hnl
      change (f' j' ^ K₁) • α S - cechDiff M f' q η S = 0
      rw [hα_last S hnl, smul_zero, zero_sub, neg_eq_zero, cechDiff_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hnl' : last ∉ S.1.erase l.1 := fun h => hnl (Finset.erase_subset l.1 S.1 h)
      rw [hη_last _ hnl', map_zero, zsmul_zero]
    have hγ_mem : ∀ S : {S : Finset (Fin (r + 1)) // S.card = q + 1}, j' ∈ S.1 → γ S = 0 := by
      intro S hjS
      by_cases hlS : last ∈ S.1
      · change (f' j' ^ K₁) • α S - cechDiff M f' q η S = 0
        rw [sub_eq_zero, cechDiff_apply, Finset.sum_eq_single ⟨j', hjS⟩]
        · let T : {T : Finset (Fin (r + 1)) // T.card = q} :=
            ⟨S.1.erase j', by have := Finset.card_erase_of_mem hjS; have := S.2; omega⟩
          have hTcond : last ∈ T.1 ∧ j' ∉ T.1 :=
            ⟨Finset.mem_erase.mpr ⟨hj'ne.symm, hlS⟩, Finset.notMem_erase j' S.1⟩
          change (f' j' ^ K₁) • α S =
            ((-1 : ℤ) ^ (S.1.filter (· < j')).card) •
              locRes M f' (Finset.erase_subset j' S.1) (η T)
          dsimp only [η]
          rw [dif_pos hTcond, map_zsmul, smul_smul]
          have hins : insert j' T.1 = S.1 := Finset.insert_erase hjS
          have hspec := (Classical.choose_spec
            (hKT T K₁ (Finset.le_sup (Finset.mem_univ T)) hTcond.1 hTcond.2)).2
          have hsign : ((-1 : ℤ) ^ (S.1.filter (· < j')).card) *
              ((-1 : ℤ) ^ ((insert j' T.1).filter (· < j')).card) = 1 := by
            rw [hins, ← pow_add, ← two_mul, pow_mul]; norm_num
          rw [hsign, one_smul]
          set y := Classical.choose
            (hKT T K₁ (Finset.le_sup (Finset.mem_univ T)) hTcond.1 hTcond.2)
          have hcast : locRes M f' (Finset.erase_subset j' S.1) y =
              locCast (M := M) (congr_arg (prodGen f') hins)
                (locRes M f' (Finset.subset_insert j' T.1) y) := by
            have := locCast_locRes (M := M) (Finset.subset_insert j' T.1)
              (Finset.erase_subset j' S.1) (rfl : prodGen f' T.1 = prodGen f' T.1)
              (congr_arg (prodGen f') hins) (by rw [hins]) y
            rw [locCast_refl_apply] at this
            exact this.symm
          rw [hcast, hspec, map_smul]
          have hsub : ∀ (U₁ U₂ : Finset (Fin (r + 1))) (hU : U₁ = U₂)
              (hc1 : U₁.card = q + 1) (hc2 : U₂.card = q + 1)
              (hp : prodGen f' U₁ = prodGen f' U₂),
              locCast (M := M) hp (α ⟨U₁, hc1⟩) = α ⟨U₂, hc2⟩ := by
            rintro U₁ _ rfl hc1 hc2 _; cases Subsingleton.elim hc1 hc2; exact locCast_refl_apply _
          rw [hsub _ _ hins]
        · intro l _ hlj
          have hne : l.1 ≠ j' := fun h => hlj (Subtype.ext h)
          have hj_in : j' ∈ S.1.erase l.1 := Finset.mem_erase.mpr ⟨hne.symm, hjS⟩
          have hη0 : η ⟨S.1.erase l.1,
              by have := Finset.card_erase_of_mem l.2; have := S.2; omega⟩ = 0 := by
            dsimp only [η]; rw [dif_neg (fun h => h.2 hj_in)]
          rw [hη0, map_zero, zsmul_zero]
        · intro hn; exact False.elim (hn (Finset.mem_attach _ _))
      · exact hγ_last S hlS
    have hγ_coc : cechDiff M f' (q + 1) γ = 0 := by
      dsimp only [γ]
      rw [map_sub, map_smul, hα_coc, smul_zero, cechDiff_cechDiff, sub_zero]
    have hγ_killS : ∀ S : {S : Finset (Fin (r + 1)) // S.card = q + 1},
        ∃ KS : ℕ, (f' j' ^ KS) • γ S = 0 := by
      intro S
      by_cases hjS : j' ∈ S.1
      · exact ⟨0, by rw [hγ_mem S hjS, smul_zero]⟩
      · let U : {U : Finset (Fin (r + 1)) // U.card = q + 2} :=
          ⟨insert j' S.1, by rw [Finset.card_insert_of_notMem hjS, S.2]⟩
        have h0 : cechDiff M f' (q + 1) γ U = 0 := congr_fun hγ_coc U
        rw [cechDiff_apply, Finset.sum_eq_single ⟨j', Finset.mem_insert_self j' S.1⟩] at h0
        · have herase : (insert j' S.1).erase j' = S.1 := Finset.erase_insert hjS
          have hsign_unit : ((-1 : ℤ) ^ ((insert j' S.1).filter (· < j')).card) *
              ((-1 : ℤ) ^ ((insert j' S.1).filter (· < j')).card) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          have hres0 : locRes M f' (Finset.erase_subset j' (insert j' S.1))
              (γ ⟨(insert j' S.1).erase j', by rw [herase, S.2]⟩) = 0 := by
            have := congr_arg (((-1 : ℤ) ^ ((insert j' S.1).filter (· < j')).card) • ·) h0
            rwa [smul_smul, hsign_unit, one_smul, zsmul_zero] at this
          have hresS : locRes M f' (Finset.subset_insert j' S.1) (γ S) = 0 := by
            have hfn : ∀ (V : Finset (Fin (r + 1))) (hV : V = S.1) (hcV : V.card = q + 1)
                (hsub : V ⊆ insert j' S.1),
                locRes M f' hsub (γ ⟨V, hcV⟩) = 0 →
                locRes M f' (Finset.subset_insert j' S.1) (γ S) = 0 := by
              rintro _ rfl hcV hsub hr
              rcases S with ⟨Sv, hSv⟩
              cases Subsingleton.elim hsub (Finset.subset_insert j' Sv)
              cases Subsingleton.elim hcV hSv
              exact hr
            exact hfn _ herase _ _ hres0
          exact exists_pow_kill_of_locRes_insert_zero hjS hresS
        · intro l _ hlj
          have hne : l.1 ≠ j' := fun h => hlj (Subtype.ext h)
          have hj_in : j' ∈ U.1.erase l.1 :=
            Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_insert_self j' S.1⟩
          rw [hγ_mem _ hj_in, map_zero, zsmul_zero]
        · intro hn; exact False.elim (hn (Finset.mem_attach _ _))
    choose KS hKS using hγ_killS
    let K₂ : ℕ := Finset.univ.sup KS
    refine ⟨K₂ + K₁, (f' j' ^ K₂) • η, ?_, ?_, ?_⟩
    · have hm := smul_mem_gradedCech 𝒜 ℳ hℳ
        (by simpa using SetLike.pow_mem_graded K₂ (hf' j') : f' j' ^ K₂ ∈ 𝒜 K₂) hη_gr
      have hidx : n + (K₁ : ℤ) + (K₂ : ℤ) = n + ((K₂ + K₁ : ℕ) : ℤ) := by push_cast; ring
      rwa [hidx] at hm
    · intro T hnl; change (f' j' ^ K₂) • η T = 0; rw [hη_last T hnl, smul_zero]
    · rw [map_smul, ← hj'f]
      ext S
      have hle : KS S ≤ K₂ := Finset.le_sup (Finset.mem_univ S)
      have hγ0 : (f' j' ^ K₂) • γ S = 0 := by
        rw [show K₂ = (K₂ - KS S) + KS S by omega, pow_add, mul_smul, hKS S, smul_zero]
      change (f' j' ^ K₂) • (cechDiff M f' q η S) = (f' j' ^ (K₂ + K₁)) • α S
      have hsub : (f' j' ^ K₂) • ((f' j' ^ K₁) • α S) -
          (f' j' ^ K₂) • (cechDiff M f' q η S) = 0 := by
        rw [← smul_sub]; exact hγ0
      rw [← mul_smul, ← pow_add] at hsub
      exact (sub_eq_zero.mp hsub).symm
  -- Combine over all `j : Fin r` using `a ∈ 𝒜 1 ∩ Ideal.span (Set.range f)`.
  choose Kfn βfn hβ_gr hβ_last hβ_diff using hkill_j
  obtain ⟨b, hb0, hab⟩ := homog_deg1_span 𝒜 hf ha1 haspan
  obtain ⟨qfn, hq_mem, hq_eq⟩ := homog_sum_pow_decomp 𝒜 hf hb0 Kfn Finset.univ
  let N : ℕ := (∑ l : Fin r, Kfn l) + 1
  have haN : a ^ N = ∑ j : Fin r, qfn j * f j ^ Kfn j := by rw [hab]; exact hq_eq
  let β' : cechTerm M f' q := ∑ j : Fin r, qfn j • βfn j
  have hβ'_gr : β' ∈ gradedCechSubmodule ℳ f' q (n + (N : ℤ)) := by
    refine Submodule.sum_mem _ fun j _ => ?_
    have hKj : Kfn j ≤ N := by
      have : Kfn j ≤ ∑ l : Fin r, Kfn l :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hm := smul_mem_gradedCech 𝒜 ℳ hℳ (hq_mem j (Finset.mem_univ j)) (hβ_gr j)
    have hidx : n + (Kfn j : ℤ) + ((N - Kfn j : ℕ) : ℤ) = n + (N : ℤ) := by omega
    rwa [hidx] at hm
  have hβ'_last : ∀ T : {T : Finset (Fin (r + 1)) // T.card = q}, last ∉ T.1 → β' T = 0 := by
    intro T hnl
    simp only [β', Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_eq_zero fun j _ => by rw [hβ_last j T hnl, smul_zero]
  have hβ'_diff : cechDiff M f' q β' = (a ^ N) • α := by
    simp only [β', map_sum, map_smul, hβ_diff, ← mul_smul]
    rw [haN, Finset.sum_smul]
  -- Divide `β'` componentwise by `a ^ N = f' last ^ N`.
  have hdiv : ∀ T : {T : Finset (Fin (r + 1)) // T.card = q},
      ∃ y ∈ gradedLocSubmodule ℳ f' T.1 n,
        (last ∉ T.1 → y = 0) ∧ (a ^ N) • y = β' T := by
    intro T
    by_cases hl : last ∈ T.1
    · obtain ⟨y, hy, he⟩ := exists_div_mem_pow 𝒜 ℳ hℳ hf' hl N (hβ'_gr T trivial)
      rw [hf'last] at he
      exact ⟨y, hy, fun hnl => False.elim (hnl hl), he⟩
    · exact ⟨0, Submodule.zero_mem _, fun _ => rfl, by rw [smul_zero, hβ'_last T hl]⟩
  choose β hβ_mem hβ_zero hβ_mul using hdiv
  refine ⟨β, fun T _ => hβ_mem T, hβ_zero, ?_⟩
  ext S
  by_cases hlS : last ∈ S.1
  · have hu : IsUnit (algebraMap R (Module.End R (locMod M f' S.1)) (a ^ N)) := by
      rw [← hf'last]; exact unit_of_mem_finset hlS N
    refine ((Module.End.isUnit_iff _).mp hu).1 ?_
    change (a ^ N) • (cechDiff M f' q β S) = (a ^ N) • α S
    have heqβ : (a ^ N) • β = β' := funext hβ_mul
    rw [← Pi.smul_apply, ← map_smul, heqβ, hβ'_diff, Pi.smul_apply]
  · rw [hα_last S hlS, cechDiff_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hnl' : last ∉ S.1.erase l.1 := fun h => hlS (Finset.erase_subset l.1 S.1 h)
    rw [hβ_zero _ hnl', map_zero, zsmul_zero]

lemma cohom_snoc_equiv {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    (𝒜 : ℕ → Submodule R₀ R) [GradedAlgebra 𝒜]
    [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
    (ℳ : ℤ → Submodule R₀ M) (hℳ : IsZGradedModule 𝒜 ℳ) {r : ℕ} {f : Fin r → R}
    (hf : ∀ j, f j ∈ 𝒜 1) {a : R} (ha1 : a ∈ 𝒜 1) (haspan : a ∈ Ideal.span (Set.range f))
    (i : ℕ) (n : ℤ) :
    Nonempty (gradedLocalCohomologyComp ℳ (Fin.snoc f a) i n ≃ₗ[R₀]
      gradedLocalCohomologyComp ℳ f i n) := by
  classical
  let f' : Fin (r + 1) → R := Fin.snoc f a
  let last : Fin (r + 1) := Fin.last r
  have hf' : ∀ j : Fin (r + 1), f' j ∈ 𝒜 1 :=
    Fin.lastCases (by simpa [f'] using ha1) (fun j => by simpa [f'] using hf j)
  have hpg_map : ∀ S : Finset (Fin r),
      prodGen f' (S.map Fin.castSuccEmb) = prodGen f S := by
    intro S; unfold prodGen
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ => by simp [f']
  let π : ∀ p : ℕ, cechTerm M f' p →ₗ[R₀] cechTerm M f p := fun p =>
    { toFun := fun α S =>
        locCast (M := M) (hpg_map S.1)
          (α ⟨S.1.map Fin.castSuccEmb, (Finset.card_map _).trans S.2⟩)
      map_add' := fun α₁ α₂ => by ext S; exact map_add _ _ _
      map_smul' := fun c α => by
        ext S; exact ((locCast (M := M) (hpg_map S.1)).restrictScalars R₀).map_smul c _ }
  have hpg_pre : ∀ T : Finset (Fin (r + 1)), last ∉ T →
      prodGen f (T.preimage Fin.castSucc (Fin.castSucc_injective r).injOn) = prodGen f' T := by
    intro T hnl
    have hmap : (T.preimage Fin.castSucc (Fin.castSucc_injective r).injOn).map Fin.castSuccEmb =
        T := by
      ext x; simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
      refine ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ?_⟩
      cases x using Fin.lastCases with
      | last => exact False.elim (hnl hx)
      | cast y => exact ⟨y, hx, rfl⟩
    rw [← hpg_map, hmap]
  have hcard_pre : ∀ T : Finset (Fin (r + 1)), last ∉ T →
      (T.preimage Fin.castSucc (Fin.castSucc_injective r).injOn).card = T.card := by
    intro T hnl
    have hmap : (T.preimage Fin.castSucc (Fin.castSucc_injective r).injOn).map Fin.castSuccEmb =
        T := by
      ext x; simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
      refine ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ?_⟩
      cases x using Fin.lastCases with
      | last => exact False.elim (hnl hx)
      | cast y => exact ⟨y, hx, rfl⟩
    rw [← Finset.card_map Fin.castSuccEmb, hmap]
  let σ : ∀ p : ℕ, cechTerm M f p → cechTerm M f' p := fun p γ T =>
    if hnl : last ∉ T.1 then
      locCast (M := M) (hpg_pre T.1 hnl)
        (γ ⟨T.1.preimage Fin.castSucc (Fin.castSucc_injective r).injOn,
          (hcard_pre T.1 hnl).trans T.2⟩)
    else 0
  have hπ_gr : ∀ p (α : cechTerm M f' p), α ∈ gradedCechSubmodule ℳ f' p n →
      π p α ∈ gradedCechSubmodule ℳ f p n := fun p α hα S _ =>
    locCast_mem_gradedLoc ℳ (hpg_map S.1) (Finset.card_map _)
      (hα ⟨S.1.map Fin.castSuccEmb, (Finset.card_map _).trans S.2⟩ trivial)
  have hσ_gr : ∀ p (γ : cechTerm M f p), γ ∈ gradedCechSubmodule ℳ f p n →
      σ p γ ∈ gradedCechSubmodule ℳ f' p n := by
    intro p γ hγ T _
    dsimp only [σ]
    by_cases hnl : last ∉ T.1
    · rw [dif_pos hnl]
      exact locCast_mem_gradedLoc ℳ (hpg_pre T.1 hnl) (hcard_pre T.1 hnl)
        (hγ ⟨T.1.preimage Fin.castSucc (Fin.castSucc_injective r).injOn,
          (hcard_pre T.1 hnl).trans T.2⟩ trivial)
    · rw [dif_neg hnl]; exact Submodule.zero_mem _
  have hπσ : ∀ p (γ : cechTerm M f p), π p (σ p γ) = γ := by
    intro p γ; ext S
    dsimp only [π, σ, LinearMap.coe_mk, AddHom.coe_mk]
    have hnl : last ∉ S.1.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      exact fun y _ => Fin.castSucc_ne_last y
    rw [dif_pos hnl, locCast_comp_apply]
    have hpre : ((S.1.map Fin.castSuccEmb).preimage Fin.castSucc
        (Fin.castSucc_injective r).injOn) = S.1 := by
      ext y; simp [Fin.castSucc_inj]
    have hsub : ∀ (U₁ U₂ : Finset (Fin r)) (hU : U₁ = U₂) (hc1 : U₁.card = p) (hc2 : U₂.card = p)
        (hp : prodGen f U₁ = prodGen f U₂),
        locCast (M := M) hp (γ ⟨U₁, hc1⟩) = γ ⟨U₂, hc2⟩ := by
      rintro U₁ _ rfl hc1 hc2 _; cases Subsingleton.elim hc1 hc2; exact locCast_refl_apply _
    exact hsub _ _ hpre _ _ _
  have hπ_ker : ∀ p (α : cechTerm M f' p), π p α = 0 →
      ∀ T : {T : Finset (Fin (r + 1)) // T.card = p}, last ∉ T.1 → α T = 0 := by
    intro p α h0 T hnl
    let S : {S : Finset (Fin r) // S.card = p} :=
      ⟨T.1.preimage Fin.castSucc (Fin.castSucc_injective r).injOn,
        (hcard_pre T.1 hnl).trans T.2⟩
    have hmap : S.1.map Fin.castSuccEmb = T.1 := by
      ext x; simp only [S, Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
      refine ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ?_⟩
      cases x using Fin.lastCases with
      | last => exact False.elim (hnl hx)
      | cast y => exact ⟨y, hx, rfl⟩
    have hS0 : locCast (M := M) (hpg_map S.1)
        (α ⟨S.1.map Fin.castSuccEmb, (Finset.card_map _).trans S.2⟩) = 0 :=
      congr_fun h0 S
    have happ := congr_arg (locCast (M := M) (hpg_map S.1).symm) hS0
    rw [map_zero, locCast_comp_apply, locCast_refl_apply] at happ
    have hsub : (⟨S.1.map Fin.castSuccEmb, (Finset.card_map _).trans S.2⟩ :
        {U : Finset (Fin (r + 1)) // U.card = p}) = T := Subtype.ext hmap
    exact hsub ▸ happ
  have hπ_diff : ∀ p (α : cechTerm M f' p),
      π (p + 1) (cechDiff M f' p α) = cechDiff M f p (π p α) := by
    intro p α; ext T
    dsimp only [π, LinearMap.coe_mk, AddHom.coe_mk]
    rw [cechDiff_apply, cechDiff_apply, map_sum]
    refine (Finset.sum_bij
      (fun j _ => ⟨j.1.castSucc, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun j₁ _ j₂ _ h => Subtype.ext (Fin.castSucc_inj.mp (congr_arg Subtype.val h)))
      (fun l _ => by
        obtain ⟨j, hj, hjl⟩ := Finset.mem_map.mp l.2
        exact ⟨⟨j, hj⟩, Finset.mem_attach _ _, Subtype.ext hjl⟩)
      (fun j _ => ?_)).symm
    rw [map_zsmul]
    have hfilt : ((T.1.map Fin.castSuccEmb).filter (· < j.1.castSucc)).card =
        (T.1.filter (· < j.1)).card := by
      have : (T.1.map Fin.castSuccEmb).filter (· < j.1.castSucc) =
          (T.1.filter (· < j.1)).map Fin.castSuccEmb := by
        ext x; simp only [Finset.mem_filter, Finset.mem_map, Fin.castSuccEmb_apply]
        refine ⟨fun ⟨⟨y, hy, hyx⟩, hlt⟩ =>
          ⟨y, ⟨hy, by subst hyx; exact Fin.castSucc_lt_castSucc_iff.mp hlt⟩, hyx⟩,
          fun ⟨y, ⟨hy, hlt⟩, hyx⟩ =>
            ⟨⟨y, hy, hyx⟩, by subst hyx; exact Fin.castSucc_lt_castSucc_iff.mpr hlt⟩⟩
      rw [this, Finset.card_map]
    rw [hfilt]
    congr 1
    have herase : (T.1.map Fin.castSuccEmb).erase j.1.castSucc =
        (T.1.erase j.1).map Fin.castSuccEmb := by
      ext x; simp only [Finset.mem_erase, Finset.mem_map, Fin.castSuccEmb_apply]
      refine ⟨fun ⟨hne, y, hy, hyx⟩ =>
        ⟨y, ⟨fun hyj => hne (by rw [← hyx, hyj]), hy⟩, hyx⟩,
        fun ⟨y, ⟨hne, hy⟩, hyx⟩ =>
          ⟨fun hxj => hne (Fin.castSucc_inj.mp (hyx.trans hxj)), y, hy, hyx⟩⟩
    have hsdiff : prodGen f' ((T.1.map Fin.castSuccEmb) \
          ((T.1.map Fin.castSuccEmb).erase j.1.castSucc)) =
        prodGen f (T.1 \ (T.1.erase j.1)) := by
      have hs1 : (T.1.map Fin.castSuccEmb) \
          ((T.1.map Fin.castSuccEmb).erase j.1.castSucc) = {j.1.castSucc} := by
        have hm : j.1.castSucc ∈ T.1.map Fin.castSuccEmb := Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hn⟩ => Classical.byContradiction fun hne => hn ⟨hne, hx⟩,
          by rintro rfl; exact ⟨hm, fun h => h.1 rfl⟩⟩
      have hs2 : T.1 \ (T.1.erase j.1) = {j.1} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hn⟩ => Classical.byContradiction fun hne => hn ⟨hne, hx⟩,
          by rintro rfl; exact ⟨j.2, fun h => h.1 rfl⟩⟩
      rw [hs1, hs2]; simp [prodGen, f', Fin.snoc_castSucc]
    have hpg1 : prodGen f' ((T.1.map Fin.castSuccEmb).erase j.1.castSucc) =
        prodGen f (T.1.erase j.1) := by rw [herase]; exact hpg_map _
    rw [locCast_locRes (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      hpg1 (hpg_map T.1) hsdiff]
    have hloc_eq : ∀ (U₁ U₂ : Finset (Fin (r + 1))) (hU : U₁ = U₂)
        (hc1 : U₁.card = p) (hc2 : U₂.card = p)
        (hp1 : prodGen f' U₁ = prodGen f (T.1.erase j.1))
        (hp2 : prodGen f' U₂ = prodGen f (T.1.erase j.1)),
        locCast (M := M) hp1 (α ⟨U₁, hc1⟩) = locCast (M := M) hp2 (α ⟨U₂, hc2⟩) := by
      rintro U₁ _ rfl hc1 hc2 hp1 hp2
      cases Subsingleton.elim hc1 hc2; cases Subsingleton.elim hp1 hp2; rfl
    exact congr_arg (locRes M f (Finset.erase_subset j.1 T.1))
      (hloc_eq _ _ herase.symm _ _ (hpg_map (T.1.erase j.1)) hpg1)
  -- Build induced cohomology map and prove bijectivity.
  have hZ : ∀ α ∈ gradedCechCocycles ℳ f' i n, π i α ∈ gradedCechCocycles ℳ f i n := by
    rintro α ⟨hgr, hcoc⟩
    refine ⟨hπ_gr i α hgr, ?_⟩
    change cechDiff M f i (π i α) = 0
    rw [← hπ_diff i α]
    have h0 : cechDiff M f' i α = 0 := hcoc
    rw [h0, map_zero]
  have hB : ∀ α ∈ gradedCechCocycles ℳ f' i n,
      α ∈ gradedCechCoboundaries ℳ f' i n → π i α ∈ gradedCechCoboundaries ℳ f i n := by
    intro α _ hαB
    cases i with
    | zero =>
      simp only [gradedCechCoboundaries, Submodule.mem_bot] at hαB ⊢
      rw [hαB, map_zero]
    | succ p =>
      rcases hαB with ⟨β, hβ, rfl⟩
      refine ⟨π p β, hπ_gr p β hβ, ?_⟩
      exact (hπ_diff p β).symm
  let F := inducedCohomMap ℳ i n (π i) hZ hB
  refine ⟨LinearEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · -- Injectivity.
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨⟨α, hαZ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hx' : (⟨π i α, hZ α hαZ⟩ : ↥(gradedCechCocycles ℳ f i n)) ∈
        (gradedCechCoboundaries ℳ f i n).comap (gradedCechCocycles ℳ f i n).subtype :=
      (Submodule.Quotient.mk_eq_zero _).mp hx
    have hx : π i α ∈ gradedCechCoboundaries ℳ f i n := hx'
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    change α ∈ gradedCechCoboundaries ℳ f' i n
    cases i with
    | zero =>
      simp only [gradedCechCoboundaries, Submodule.mem_bot] at hx ⊢
      ext T
      have hnl : last ∉ T.1 := by
        have hT0 : T.1 = ∅ := Finset.card_eq_zero.mp T.2
        rw [hT0]; exact Finset.notMem_empty _
      exact hπ_ker 0 α hx T hnl
    | succ p =>
      rcases hx with ⟨γ, hγ, hγα⟩
      let γ' : cechTerm M f' p := σ p γ
      have hγ'_gr : γ' ∈ gradedCechSubmodule ℳ f' p n := hσ_gr p γ hγ
      let α' : cechTerm M f' (p + 1) := α - cechDiff M f' p γ'
      have hα'_gr : α' ∈ gradedCechSubmodule ℳ f' (p + 1) n :=
        Submodule.sub_mem _ hαZ.1 (cechDiff_mem_gradedCech 𝒜 ℳ hℳ hf' hγ'_gr)
      have hπα' : π (p + 1) α' = 0 := by
        dsimp only [α']
        rw [map_sub, hπ_diff, hπσ]
        exact sub_eq_zero.mpr hγα.symm
      have hα'_coc : cechDiff M f' (p + 1) α' = 0 := by
        dsimp only [α']
        have h0 : cechDiff M f' (p + 1) α = 0 := hαZ.2
        rw [map_sub, h0, cechDiff_cechDiff, sub_zero]
      obtain ⟨β, hβ_gr, _, hβ_diff⟩ :=
        exact_containsLast 𝒜 ℳ hℳ hf ha1 haspan p n α' hα'_gr
          (hπ_ker (p + 1) α' hπα') hα'_coc
      refine ⟨γ' + β, Submodule.add_mem _ hγ'_gr hβ_gr, ?_⟩
      change cechDiff M f' p (γ' + β) = α
      rw [map_add, hβ_diff]
      dsimp only [α']; abel
  · -- Surjectivity.
    intro y
    obtain ⟨⟨α, hαZ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    let α₀ : cechTerm M f' i := σ i α
    have hα₀_gr : α₀ ∈ gradedCechSubmodule ℳ f' i n := hσ_gr i α hαZ.1
    have hd_gr : cechDiff M f' i α₀ ∈ gradedCechSubmodule ℳ f' (i + 1) n :=
      cechDiff_mem_gradedCech 𝒜 ℳ hℳ hf' hα₀_gr
    have hπd : π (i + 1) (cechDiff M f' i α₀) = 0 := by
      rw [hπ_diff, hπσ]; exact hαZ.2
    obtain ⟨β, hβ_gr, hβ_last, hβ_diff⟩ :=
      exact_containsLast 𝒜 ℳ hℳ hf ha1 haspan i n (cechDiff M f' i α₀) hd_gr
        (hπ_ker (i + 1) _ hπd) (cechDiff_cechDiff f' i α₀)
    have hα'_Z : α₀ - β ∈ gradedCechCocycles ℳ f' i n :=
      ⟨Submodule.sub_mem _ hα₀_gr hβ_gr,
        show cechDiff M f' i (α₀ - β) = 0 by rw [map_sub, hβ_diff, sub_self]⟩
    refine ⟨Submodule.Quotient.mk ⟨α₀ - β, hα'_Z⟩, ?_⟩
    have hπβ : π i β = 0 := by
      ext S
      dsimp only [π, LinearMap.coe_mk, AddHom.coe_mk]
      have hnl : last ∉ S.1.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        exact fun z _ => Fin.castSucc_ne_last z
      rw [hβ_last ⟨S.1.map Fin.castSuccEmb, (Finset.card_map _).trans S.2⟩ hnl, map_zero]; rfl
    have hsub_eq : (⟨π i (α₀ - β), hZ (α₀ - β) hα'_Z⟩ : ↥(gradedCechCocycles ℳ f i n)) =
        ⟨α, hαZ⟩ := Subtype.ext (show π i (α₀ - β) = α by rw [map_sub, hπσ, hπβ, sub_zero])
    exact congr_arg (Submodule.Quotient.mk
      (p := (gradedCechCoboundaries ℳ f i n).comap (gradedCechCocycles ℳ f i n).subtype)) hsub_eq

/-! ### Step 2: Permutation invariance via adjacent transpositions -/

lemma cohom_cast_equiv {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
    (ℳ : ℤ → Submodule R₀ M) {r s : ℕ} (hrs : r = s) (f : Fin s → R) (i : ℕ) (n : ℤ) :
    Nonempty (gradedLocalCohomologyComp ℳ (fun j : Fin r => f (j.cast hrs)) i n ≃ₗ[R₀]
      gradedLocalCohomologyComp ℳ f i n) := by
  subst hrs; exact ⟨LinearEquiv.refl R₀ _⟩

lemma adjSwap_sign {m : ℕ} (k : ℕ) (hk : k + 1 < m) (T : Finset (Fin m)) (j : Fin m)
    (hj : j ∈ T) :
    let u : Fin m := ⟨k, by omega⟩
    let v : Fin m := ⟨k + 1, hk⟩
    let τ : Equiv.Perm (Fin m) := Equiv.swap u v
    let sgn : Finset (Fin m) → ℤ := fun S => if u ∈ S ∧ v ∈ S then -1 else 1
    ((-1 : ℤ) ^ (T.filter (· < j)).card) * sgn (T.erase j) =
      sgn T * ((-1 : ℤ) ^ ((T.map τ.toEmbedding).filter (· < τ j)).card) := by
  classical
  intro u v τ sgn
  have huv : u < v := by change k < k + 1; omega
  have hne_uv : u ≠ v := ne_of_lt huv
  have hcard_map : ((T.map τ.toEmbedding).filter (· < τ j)).card =
      (T.filter (fun x => τ x < τ j)).card := by
    have : (T.map τ.toEmbedding).filter (· < τ j) =
        (T.filter (fun x => τ x < τ j)).map τ.toEmbedding := by
      ext y; simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨⟨x, hx, hxy⟩, hlt⟩ => ⟨x, ⟨hx, hxy ▸ hlt⟩, hxy⟩,
        fun ⟨x, ⟨hx, hlt⟩, hxy⟩ => ⟨⟨x, hx, hxy⟩, hxy ▸ hlt⟩⟩
    rw [this, Finset.card_map]
  rw [hcard_map]
  by_cases hju : j = u
  · subst hju
    have hsE : sgn (T.erase u) = 1 := by
      dsimp only [sgn]; rw [if_neg (fun h => (Finset.notMem_erase u T) h.1)]
    have hτu : τ u = v := Equiv.swap_apply_left u v
    rw [hsE, mul_one, hτu]
    by_cases hvT : v ∈ T
    · have hsT : sgn T = -1 := by dsimp only [sgn]; rw [if_pos ⟨hj, hvT⟩]
      have hf : T.filter (fun x => τ x < v) = insert v (T.filter (· < u)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hxu : x = u
        · subst hxu; rw [Equiv.swap_apply_left]
          simp [hne_uv]
        · by_cases hxv : x = v
          · subst hxv; rw [Equiv.swap_apply_right]
            simp [hvT, huv]
          · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
            simp only [hxv, false_or]
            refine and_congr_right fun _ => ?_
            change x.1 < k + 1 ↔ x.1 < k
            have : x.1 ≠ k := fun h => hxu (Fin.ext h)
            omega
      have hvn : v ∉ T.filter (· < u) := by
        simp only [Finset.mem_filter, not_and]; exact fun _ => not_lt.mpr (le_of_lt huv)
      rw [hsT, hf, Finset.card_insert_of_notMem hvn, pow_succ]; ring
    · have hsT : sgn T = 1 := by dsimp only [sgn]; rw [if_neg (fun h => hvT h.2)]
      have hf : T.filter (fun x => τ x < v) = T.filter (· < u) := by
        ext x; simp only [Finset.mem_filter]
        refine and_congr_right fun hx => ?_
        by_cases hxu : x = u
        · subst hxu; rw [Equiv.swap_apply_left]; simp
        · have hxv : x ≠ v := fun h => hvT (h ▸ hx)
          rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
          change x.1 < k + 1 ↔ x.1 < k
          have : x.1 ≠ k := fun h => hxu (Fin.ext h)
          omega
      rw [hsT, one_mul, hf]
  · by_cases hjv : j = v
    · subst hjv
      have hsE : sgn (T.erase v) = 1 := by
        dsimp only [sgn]; rw [if_neg (fun h => (Finset.notMem_erase v T) h.2)]
      have hτv : τ v = u := Equiv.swap_apply_right u v
      rw [hsE, mul_one, hτv]
      by_cases huT : u ∈ T
      · have hsT : sgn T = -1 := by dsimp only [sgn]; rw [if_pos ⟨huT, hj⟩]
        have hf : T.filter (· < v) = insert u (T.filter (fun x => τ x < u)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          by_cases hxu : x = u
          · subst hxu; rw [Equiv.swap_apply_left]; simp [huT, huv]
          · simp only [hxu, false_or]
            refine and_congr_right fun _ => ?_
            by_cases hxv : x = v
            · subst hxv; rw [Equiv.swap_apply_right]; simp
            · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
              change x.1 < k + 1 ↔ x.1 < k
              have : x.1 ≠ k := fun h => hxu (Fin.ext h)
              omega
        have hun : u ∉ T.filter (fun x => τ x < u) := by
          simp only [Finset.mem_filter, not_and]
          rw [Equiv.swap_apply_left u v]
          exact fun _ => not_lt.mpr (le_of_lt huv)
        rw [hsT, hf, Finset.card_insert_of_notMem hun, pow_succ]; ring
      · have hsT : sgn T = 1 := by dsimp only [sgn]; rw [if_neg (fun h => huT h.1)]
        have hf : T.filter (fun x => τ x < u) = T.filter (· < v) := by
          ext x; simp only [Finset.mem_filter]
          refine and_congr_right fun hx => ?_
          have hxu : x ≠ u := fun h => huT (h ▸ hx)
          by_cases hxv : x = v
          · subst hxv; rw [Equiv.swap_apply_right]; simp
          · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
            change x.1 < k ↔ x.1 < k + 1
            have : x.1 ≠ k := fun h => hxu (Fin.ext h)
            omega
        rw [hsT, one_mul, hf]
    · have hsE : sgn (T.erase j) = sgn T := by
        have h1 : u ∈ T.erase j ↔ u ∈ T :=
          Finset.mem_erase.trans (and_iff_right (Ne.symm hju))
        have h2 : v ∈ T.erase j ↔ v ∈ T :=
          Finset.mem_erase.trans (and_iff_right (Ne.symm hjv))
        exact if_congr (and_congr h1 h2) rfl rfl
      have hτj : τ j = j := Equiv.swap_apply_of_ne_of_ne hju hjv
      have hf : T.filter (fun x => τ x < j) = T.filter (· < j) := by
        ext x; simp only [Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        by_cases hxu : x = u
        · subst hxu; rw [Equiv.swap_apply_left]
          change k + 1 < j.1 ↔ k < j.1
          have : j.1 ≠ k + 1 := fun h => hjv (Fin.ext h)
          omega
        · by_cases hxv : x = v
          · subst hxv; rw [Equiv.swap_apply_right]
            change k < j.1 ↔ k + 1 < j.1
            have : j.1 ≠ k + 1 := fun h => hjv (Fin.ext h)
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
      rw [hsE, hτj, hf, mul_comm]

noncomputable def adjSwapChain {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
    {m : ℕ} (k : ℕ) (hk : k + 1 < m) (g : Fin m → R) (p : ℕ) :
    cechTerm M g p →ₗ[R₀] cechTerm M (g ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) p := by
  classical
  let u : Fin m := ⟨k, by omega⟩
  let v : Fin m := ⟨k + 1, hk⟩
  let τ : Equiv.Perm (Fin m) := Equiv.swap u v
  let sgn : Finset (Fin m) → ℤ := fun S => if u ∈ S ∧ v ∈ S then -1 else 1
  exact
    { toFun := fun α T =>
        sgn T.1 • locCast (M := M) (Finset.prod_map T.1 τ.toEmbedding g)
          (α ⟨T.1.map τ.toEmbedding, (Finset.card_map _).trans T.2⟩)
      map_add' := fun α₁ α₂ => by ext T; simp only [Pi.add_apply, map_add, zsmul_add]
      map_smul' := fun c α => by
        ext T
        simp only [Pi.smul_apply, RingHom.id_apply]
        have hsc : locCast (M := M) (Finset.prod_map T.1 τ.toEmbedding g)
            (c • α ⟨T.1.map τ.toEmbedding, (Finset.card_map _).trans T.2⟩) =
          c • locCast (M := M) (Finset.prod_map T.1 τ.toEmbedding g)
            (α ⟨T.1.map τ.toEmbedding, (Finset.card_map _).trans T.2⟩) :=
          ((locCast (M := M) (Finset.prod_map T.1 τ.toEmbedding g)).restrictScalars R₀).map_smul c _
        rw [hsc, smul_comm] }

lemma adjSwapChain_mem_graded {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
    (ℳ : ℤ → Submodule R₀ M) {m : ℕ} (k : ℕ) (hk : k + 1 < m) (g : Fin m → R) (p : ℕ) (n : ℤ)
    {α : cechTerm M g p} (hα : α ∈ gradedCechSubmodule ℳ g p n) :
    adjSwapChain (R₀ := R₀) k hk g p α ∈
      gradedCechSubmodule ℳ (g ∘ Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩) p n := by
  classical
  let τ : Equiv.Perm (Fin m) := Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩
  intro T _
  exact (gradedLocSubmodule ℳ (g ∘ τ) T.1 n).toAddSubgroup.zsmul_mem
    (locCast_mem_gradedLoc ℳ (Finset.prod_map T.1 τ.toEmbedding g) (Finset.card_map _)
      (hα ⟨T.1.map τ.toEmbedding, (Finset.card_map _).trans T.2⟩ trivial)) _

lemma adjSwapChain_diff {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
    {m : ℕ} (k : ℕ) (hk : k + 1 < m) (g : Fin m → R) (p : ℕ) (α : cechTerm M g p) :
    cechDiff M (g ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) p (adjSwapChain (R₀ := R₀) k hk g p α) =
      adjSwapChain (R₀ := R₀) k hk g (p + 1) (cechDiff M g p α) := by
  classical
  let τ : Equiv.Perm (Fin m) := Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩
  have hpg : ∀ T : Finset (Fin m), prodGen g (T.map τ.toEmbedding) = prodGen (g ∘ τ) T :=
    fun T => Finset.prod_map T _ g
  ext T
  simp only [adjSwapChain, LinearMap.coe_mk, AddHom.coe_mk]
  have hzs : ∀ (z : ℤ) (s : Finset {x // x ∈ T.1.map τ.toEmbedding})
      (q : {x // x ∈ T.1.map τ.toEmbedding} → locMod M (g ∘ τ) T.1),
      z • ∑ x ∈ s, q x = ∑ x ∈ s, z • q x := fun z s q => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, zsmul_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, zsmul_add, ih]
  rw [cechDiff_apply, cechDiff_apply, map_sum, hzs]
  refine Finset.sum_bij
    (fun j _ => ⟨τ j.1, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩)
    (fun _ _ => Finset.mem_attach _ _)
    (fun j₁ _ j₂ _ h => Subtype.ext (τ.injective (congr_arg Subtype.val h)))
    (fun l _ => by
      obtain ⟨j, hj, hjl⟩ := Finset.mem_map.mp l.2
      exact ⟨⟨j, hj⟩, Finset.mem_attach _ _, Subtype.ext hjl⟩)
    (fun j _ => ?_)
  rw [map_zsmul, map_zsmul, smul_smul, smul_smul, adjSwap_sign k hk T.1 j.1 j.2]
  congr 1
  have herase : (T.1.map τ.toEmbedding).erase (τ j.1) = (T.1.erase j.1).map τ.toEmbedding := by
    ext y; simp only [Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨hne, x, hx, hxy⟩ => ⟨x, ⟨fun hxj => hne (by rw [← hxy, hxj]), hx⟩, hxy⟩,
      fun ⟨x, ⟨hne, hx⟩, hxy⟩ => ⟨fun hyj => hne (τ.injective (hxy.trans hyj)), x, hx, hxy⟩⟩
  have hsdiff : prodGen g ((T.1.map τ.toEmbedding) \ ((T.1.map τ.toEmbedding).erase (τ j.1))) =
      prodGen (g ∘ τ) (T.1 \ (T.1.erase j.1)) := by
    have hs1 : (T.1.map τ.toEmbedding) \ ((T.1.map τ.toEmbedding).erase (τ j.1)) = {τ j.1} := by
      have hm : τ j.1 ∈ T.1.map τ.toEmbedding := Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩
      ext y; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      exact ⟨fun ⟨hy, hn⟩ => Classical.byContradiction fun hne => hn ⟨hne, hy⟩,
        by rintro rfl; exact ⟨hm, fun h => h.1 rfl⟩⟩
    have hs2 : T.1 \ (T.1.erase j.1) = {j.1} := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      exact ⟨fun ⟨hy, hn⟩ => Classical.byContradiction fun hne => hn ⟨hne, hy⟩,
        by rintro rfl; exact ⟨j.2, fun h => h.1 rfl⟩⟩
    rw [hs1, hs2]; simp [prodGen]
  have hpg1 : prodGen g ((T.1.map τ.toEmbedding).erase (τ j.1)) =
      prodGen (g ∘ τ) (T.1.erase j.1) := by rw [herase]; exact hpg _
  rw [locCast_locRes (Finset.erase_subset _ _) (Finset.erase_subset _ _) hpg1 (hpg T.1) hsdiff]
  have hloc_eq : ∀ (U₁ U₂ : Finset (Fin m)) (hU : U₁ = U₂)
      (hc1 : U₁.card = p) (hc2 : U₂.card = p)
      (hp1 : prodGen g U₁ = prodGen (g ∘ τ) (T.1.erase j.1))
      (hp2 : prodGen g U₂ = prodGen (g ∘ τ) (T.1.erase j.1)),
      locCast (M := M) hp1 (α ⟨U₁, hc1⟩) = locCast (M := M) hp2 (α ⟨U₂, hc2⟩) := by
    rintro U₁ _ rfl hc1 hc2 hp1 hp2
    cases Subsingleton.elim hc1 hc2; cases Subsingleton.elim hp1 hp2; rfl
  exact congr_arg (locRes M (g ∘ τ) (Finset.erase_subset j.1 T.1))
    (hloc_eq _ _ herase.symm _ _ (hpg (T.1.erase j.1)) hpg1)

lemma adjSwapChain_inv {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
    {m : ℕ} (k : ℕ) (hk : k + 1 < m) (g : Fin m → R) (p : ℕ) (α : cechTerm M g p)
    (T : {S : Finset (Fin m) // S.card = p}) :
    let τ : Equiv.Perm (Fin m) := Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩
    adjSwapChain (R₀ := R₀) k hk (g ∘ τ) p (adjSwapChain (R₀ := R₀) k hk g p α) T =
      locCast (M := M) (Finset.prod_congr rfl fun x _ => by simp [Function.comp_apply, τ])
        (α T) := by
  classical
  let u : Fin m := ⟨k, by omega⟩
  let v : Fin m := ⟨k + 1, hk⟩
  let τ : Equiv.Perm (Fin m) := Equiv.swap u v
  let sgn : Finset (Fin m) → ℤ := fun S => if u ∈ S ∧ v ∈ S then -1 else 1
  have hsgn_sq : ∀ S, sgn S * sgn S = 1 := fun S => by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_map : ∀ S, sgn (S.map τ.toEmbedding) = sgn S := by
    intro S; dsimp only [sgn]
    have hu : u ∈ S.map τ.toEmbedding ↔ v ∈ S := by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨x, hx, hxu⟩ => by
        have := congr_arg τ hxu; simp [τ, Equiv.swap_apply_left] at this; rwa [← this],
        fun hv => ⟨v, hv, Equiv.swap_apply_right u v⟩⟩
    have hv : v ∈ S.map τ.toEmbedding ↔ u ∈ S := by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨x, hx, hxv⟩ => by
        have := congr_arg τ hxv; simp [τ, Equiv.swap_apply_right] at this; rwa [← this],
        fun hu' => ⟨u, hu', Equiv.swap_apply_left u v⟩⟩
    by_cases h : u ∈ S ∧ v ∈ S
    · rw [if_pos h, if_pos ⟨hu.mpr h.2, hv.mpr h.1⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨hv.mp h'.2, hu.mp h'.1⟩)]
  change sgn T.1 • locCast (M := M) _
      (sgn (T.1.map τ.toEmbedding) • locCast (M := M) _
        (α ⟨(T.1.map τ.toEmbedding).map τ.toEmbedding, _⟩)) = _
  rw [map_zsmul, smul_smul, hsgn_map, hsgn_sq, one_smul]
  refine (locCast_comp_apply _ _ _).trans ?_
  have hmap : (T.1.map τ.toEmbedding).map τ.toEmbedding = T.1 := by
    ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ => by rw [← hyx, ← hzy]; simpa [τ] using hz,
      fun hx => ⟨τ x, ⟨x, hx, rfl⟩, by simp [τ]⟩⟩
  have hsub : ∀ (U₁ U₂ : Finset (Fin m)) (hU : U₁ = U₂) (hc1 : U₁.card = p) (hc2 : U₂.card = p)
      (hp1 : prodGen g U₁ = prodGen ((g ∘ τ) ∘ τ) T.1)
      (hp2 : prodGen g U₂ = prodGen ((g ∘ τ) ∘ τ) T.1),
      locCast (M := M) hp1 (α ⟨U₁, hc1⟩) = locCast (M := M) hp2 (α ⟨U₂, hc2⟩) := by
    rintro U₁ _ rfl hc1 hc2 hp1 hp2
    cases Subsingleton.elim hc1 hc2; cases Subsingleton.elim hp1 hp2; rfl
  exact hsub _ _ hmap _ _ _ _

lemma cohom_adjSwap_equiv {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
    (ℳ : ℤ → Submodule R₀ M) {m : ℕ} (f : Fin m → R) (k : ℕ) (hk : k + 1 < m) (i : ℕ) (n : ℤ) :
    Nonempty (gradedLocalCohomologyComp ℳ (f ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) i n ≃ₗ[R₀]
      gradedLocalCohomologyComp ℳ f i n) := by
  let τ : Equiv.Perm (Fin m) := Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩
  have hZ : ∀ (g : Fin m → R), ∀ α ∈ gradedCechCocycles ℳ g i n,
      adjSwapChain (R₀ := R₀) k hk g i α ∈ gradedCechCocycles ℳ (g ∘ τ) i n := by
    rintro g α ⟨hgr, hcoc⟩
    refine ⟨adjSwapChain_mem_graded ℳ k hk g i n hgr, ?_⟩
    change cechDiff M (g ∘ τ) i (adjSwapChain (R₀ := R₀) k hk g i α) = 0
    have h0 : cechDiff M g i α = 0 := hcoc
    rw [adjSwapChain_diff, h0, map_zero]
  have hB : ∀ (g : Fin m → R), ∀ α ∈ gradedCechCocycles ℳ g i n,
      α ∈ gradedCechCoboundaries ℳ g i n →
      adjSwapChain (R₀ := R₀) k hk g i α ∈ gradedCechCoboundaries ℳ (g ∘ τ) i n := by
    intro g α _ hαB
    cases i with
    | zero =>
      simp only [gradedCechCoboundaries, Submodule.mem_bot] at hαB ⊢
      rw [hαB, map_zero]
    | succ p =>
      rcases hαB with ⟨β, hβ, rfl⟩
      exact ⟨adjSwapChain (R₀ := R₀) k hk g p β,
        adjSwapChain_mem_graded ℳ k hk g p n hβ, adjSwapChain_diff k hk g p β⟩
  let F : ∀ g : Fin m → R,
      gradedLocalCohomologyComp ℳ g i n →ₗ[R₀] gradedLocalCohomologyComp ℳ (g ∘ τ) i n :=
    fun g => inducedCohomMap ℳ i n (adjSwapChain (R₀ := R₀) k hk g i) (hZ g) (hB g)
  have hF_inj : ∀ g : Fin m → R, Function.Injective (F g) := by
    intro g
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨⟨α, hαZ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hmem : (⟨adjSwapChain (R₀ := R₀) k hk g i α, hZ g α hαZ⟩ :
        ↥(gradedCechCocycles ℳ (g ∘ τ) i n)) ∈
        (gradedCechCoboundaries ℳ (g ∘ τ) i n).comap
          (gradedCechCocycles ℳ (g ∘ τ) i n).subtype :=
      (Submodule.Quotient.mk_eq_zero _).mp hx
    have hB2 := hB (g ∘ τ) _ (hZ g α hαZ) hmem
    have hττ : (g ∘ τ) ∘ τ = g := funext fun x => by simp [Function.comp_apply, τ]
    have hback : ∀ (g' : Fin m → R) (hg : g' = g) (γ : cechTerm M g' i),
        γ ∈ gradedCechCoboundaries ℳ g' i n →
        (∀ T, γ T = locCast (M := M) (by subst hg; rfl) (α T)) →
        α ∈ gradedCechCoboundaries ℳ g i n := by
      rintro g' rfl γ hγ hγα
      have heq : γ = α := funext fun T => (hγα T).trans (locCast_refl_apply _)
      rwa [← heq]
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact hback ((g ∘ τ) ∘ τ) hττ _ hB2 (adjSwapChain_inv k hk g i α)
  have hF_surj : Function.Surjective (F f) := by
    intro y
    obtain ⟨⟨α, hαZ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hττ : (f ∘ τ) ∘ τ = f := funext fun x => by simp [Function.comp_apply, τ]
    let γ₀ : cechTerm M ((f ∘ τ) ∘ τ) i := adjSwapChain (R₀ := R₀) k hk (f ∘ τ) i α
    have hγ₀Z : γ₀ ∈ gradedCechCocycles ℳ ((f ∘ τ) ∘ τ) i n := hZ (f ∘ τ) α hαZ
    have hinv : ∀ T, adjSwapChain (R₀ := R₀) k hk ((f ∘ τ) ∘ τ) i γ₀ T =
        locCast (M := M) (Finset.prod_congr rfl fun x _ => by simp [Function.comp_apply, τ])
          (α T) :=
      adjSwapChain_inv k hk (f ∘ τ) i α
    have hlift : ∀ (g' : Fin m → R) (hg : g' = f) (γ : cechTerm M g' i),
        γ ∈ gradedCechCocycles ℳ g' i n →
        (∀ T, adjSwapChain (R₀ := R₀) k hk g' i γ T =
          locCast (M := M) (by subst hg; rfl) (α T)) →
        ∃ x : gradedLocalCohomologyComp ℳ f i n,
          F f x = Submodule.Quotient.mk ⟨α, hαZ⟩ := by
      rintro g' rfl γ hγ hγeq
      refine ⟨Submodule.Quotient.mk ⟨γ, hγ⟩, ?_⟩
      have hse : (⟨adjSwapChain (R₀ := R₀) k hk g' i γ, hZ g' γ hγ⟩ :
          ↥(gradedCechCocycles ℳ (g' ∘ τ) i n)) = ⟨α, hαZ⟩ :=
        Subtype.ext (funext fun T => (hγeq T).trans (locCast_refl_apply _))
      exact congr_arg (Submodule.Quotient.mk
        (p := (gradedCechCoboundaries ℳ (g' ∘ τ) i n).comap
          (gradedCechCocycles ℳ (g' ∘ τ) i n).subtype)) hse
    exact hlift ((f ∘ τ) ∘ τ) hττ γ₀ hγ₀Z hinv
  exact ⟨(LinearEquiv.ofBijective (F f) ⟨hF_inj f, hF_surj⟩).symm⟩

section GeneralLoc4

variable {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
variable (𝒜 : ℕ → Submodule R₀ R) [GradedAlgebra 𝒜]
variable [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
variable (ℳ : ℤ → Submodule R₀ M)

lemma cohom_adjSwap_pair {m : ℕ} (f : Fin m → R) (u v : Fin m) (huv : v.1 = u.1 + 1)
    (i : ℕ) (n : ℤ) :
    Nonempty (gradedLocalCohomologyComp ℳ (f ∘ Equiv.swap u v) i n ≃ₗ[R₀]
      gradedLocalCohomologyComp ℳ f i n) := by
  have hk : u.1 + 1 < m := huv ▸ v.2
  have hv : v = ⟨u.1 + 1, hk⟩ := Fin.ext huv
  obtain ⟨e⟩ := cohom_adjSwap_equiv ℳ f u.1 hk i n
  have hsw : Equiv.swap u v = Equiv.swap ⟨u.1, by omega⟩ ⟨u.1 + 1, hk⟩ :=
    congr_arg₂ Equiv.swap rfl hv
  have heq : f ∘ Equiv.swap u v = f ∘ Equiv.swap ⟨u.1, by omega⟩ ⟨u.1 + 1, hk⟩ := by rw [hsw]
  exact heq ▸ ⟨e⟩

lemma cohom_swap_equiv {m : ℕ} (i : ℕ) (n : ℤ) :
    ∀ (d : ℕ) (a b : Fin m), a.1 ≤ b.1 → b.1 - a.1 = d → ∀ (f : Fin m → R),
      Nonempty (gradedLocalCohomologyComp ℳ (f ∘ Equiv.swap a b) i n ≃ₗ[R₀]
        gradedLocalCohomologyComp ℳ f i n) := by
  intro d
  induction d with
  | zero =>
    intro a b hab hd f
    have heq : a = b := Fin.ext (by omega)
    subst heq; rw [Equiv.swap_self]; exact ⟨LinearEquiv.refl R₀ _⟩
  | succ d ih =>
    intro a b hab hd f
    rcases d with (_ | d')
    · exact cohom_adjSwap_pair ℳ f a b (by omega) i n
    · let c : Fin m := ⟨b.1 - 1, by omega⟩
      have hcv : c.1 = b.1 - 1 := rfl
      have hcb : b.1 = c.1 + 1 := by omega
      have hswap_eq : Equiv.swap a b =
          Equiv.swap c b * Equiv.swap a c * Equiv.swap c b := by
        have hac : a ≠ c := fun h => by have := congr_arg Fin.val h; omega
        have hbc : b ≠ c := fun h => by have := congr_arg Fin.val h; omega
        have hab' : a ≠ b := fun h => by have := congr_arg Fin.val h; omega
        ext x
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases hxa : x = a
        · subst hxa
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac hab',
            Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases hxb : x = b
          · subst hxb
            rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hac hab']
          · by_cases hxc : x = c
            · subst hxc
              rw [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hab'.symm hbc, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,
                Equiv.swap_apply_of_ne_of_ne hxc hxb,
                Equiv.swap_apply_of_ne_of_ne hxa hxc,
                Equiv.swap_apply_of_ne_of_ne hxc hxb]
      obtain ⟨e1⟩ := cohom_adjSwap_pair ℳ f c b hcb i n
      obtain ⟨e2⟩ := ih a c (by omega) (by omega) (f ∘ Equiv.swap c b)
      obtain ⟨e3⟩ := cohom_adjSwap_pair ℳ ((f ∘ Equiv.swap c b) ∘ Equiv.swap a c) c b hcb i n
      have hcomp : f ∘ Equiv.swap a b =
          ((f ∘ Equiv.swap c b) ∘ Equiv.swap a c) ∘ Equiv.swap c b := by
        rw [hswap_eq]; rfl
      exact hcomp ▸ ⟨(e3.trans e2).trans e1⟩

lemma cohom_perm_equiv {m : ℕ} (f : Fin m → R) (σ : Equiv.Perm (Fin m)) (i : ℕ) (n : ℤ) :
    Nonempty (gradedLocalCohomologyComp ℳ (f ∘ σ) i n ≃ₗ[R₀]
      gradedLocalCohomologyComp ℳ f i n) := by
  classical
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨LinearEquiv.refl R₀ _⟩
  | swap_mul τ x y hxy ih =>
    have hsw : Nonempty (gradedLocalCohomologyComp ℳ (f ∘ Equiv.swap x y) i n ≃ₗ[R₀]
        gradedLocalCohomologyComp ℳ f i n) := by
      rcases le_total x.1 y.1 with hle | hle
      · exact cohom_swap_equiv ℳ i n (y.1 - x.1) x y hle rfl f
      · rw [Equiv.swap_comm]
        exact cohom_swap_equiv ℳ i n (x.1 - y.1) y x hle rfl f
    -- Note `(swap x y * τ)` satisfies `f ∘ (swap x y * τ) = (f ∘ swap x y) ∘ τ`.
    have hih : Nonempty (gradedLocalCohomologyComp ℳ (f ∘ τ) i n ≃ₗ[R₀]
        gradedLocalCohomologyComp ℳ f i n) := ih
    have hsw' : Nonempty (gradedLocalCohomologyComp ℳ (f ∘ (Equiv.swap x y * τ)) i n ≃ₗ[R₀]
        gradedLocalCohomologyComp ℳ (f ∘ τ) i n) := by
      -- `swap x y * τ = τ * swap (τ⁻¹ x) (τ⁻¹ y)`.
      let x' := τ.symm x
      let y' := τ.symm y
      have hconj : f ∘ (Equiv.swap x y * τ) = (f ∘ τ) ∘ Equiv.swap x' y' := by
        ext z
        simp only [Function.comp_apply, Equiv.Perm.coe_mul]
        by_cases hzx : z = x'
        · subst hzx; simp [x', y', Equiv.swap_apply_left]
        · by_cases hzy : z = y'
          · subst hzy; simp [x', y', Equiv.swap_apply_right]
          · have h1 : τ z ≠ x := fun h => hzx (by simp [x', ← h])
            have h2 : τ z ≠ y := fun h => hzy (by simp [y', ← h])
            rw [Equiv.swap_apply_of_ne_of_ne hzx hzy, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hconj]
      rcases le_total x'.1 y'.1 with hle | hle
      · exact cohom_swap_equiv ℳ i n (y'.1 - x'.1) x' y' hle rfl (f ∘ τ)
      · rw [Equiv.swap_comm]
        exact cohom_swap_equiv ℳ i n (x'.1 - y'.1) y' x' hle rfl (f ∘ τ)
    obtain ⟨e1⟩ := hsw'; obtain ⟨e2⟩ := hih
    exact ⟨e1.trans e2⟩

/-! ### Step 3: Arbitrary two degree-1 generating tuples of `R_+` yield isomorphic `H^i_n`. -/

lemma cohom_append_equiv (hℳ : IsZGradedModule 𝒜 ℳ) {r : ℕ} {f : Fin r → R}
    (hf : ∀ j, f j ∈ 𝒜 1) (s : ℕ) :
    ∀ (g : Fin s → R), (∀ l, g l ∈ 𝒜 1) → (∀ l, g l ∈ Ideal.span (Set.range f)) →
      ∀ (i : ℕ) (n : ℤ),
        Nonempty (gradedLocalCohomologyComp ℳ (Fin.append f g) i n ≃ₗ[R₀]
          gradedLocalCohomologyComp ℳ f i n) := by
  induction s with
  | zero =>
    intro g _ _ i n
    have hfg : Fin.append f g = fun j : Fin (r + 0) => f (j.cast (Nat.add_zero r)) := by
      ext j
      have hj : j = Fin.castAdd 0 (j.cast (Nat.add_zero r)) := rfl
      conv_lhs => rw [hj]
      exact Fin.append_left f g (j.cast (Nat.add_zero r))
    exact hfg ▸ cohom_cast_equiv ℳ (Nat.add_zero r) f i n
  | succ s ih =>
    intro g hg1 hgsp i n
    let g₀ : Fin s → R := Fin.init g
    let a : R := g (Fin.last s)
    let h' : Fin (r + s) → R := Fin.append f g₀
    have hh'1 : ∀ j, h' j ∈ 𝒜 1 := fun j => by
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
      · simpa [h', Fin.append_left] using hf j₁
      · simpa [h', Fin.append_right, g₀, Fin.init] using hg1 j₂.castSucc
    have hasp : a ∈ Ideal.span (Set.range h') := by
      refine Ideal.span_mono ?_ (hgsp (Fin.last s))
      rintro _ ⟨j₁, rfl⟩
      exact ⟨Fin.castAdd s j₁, Fin.append_left f g₀ j₁⟩
    obtain ⟨e1⟩ := cohom_snoc_equiv 𝒜 ℳ hℳ hh'1 (hg1 (Fin.last s)) hasp i n
    obtain ⟨e2⟩ := ih g₀ (fun l => hg1 l.castSucc) (fun l => hgsp l.castSucc) i n
    have heq : Fin.append f g = Fin.snoc h' a := by
      ext j
      cases j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        have hlast : (Fin.last (r + s) : Fin (r + (s + 1))) = Fin.natAdd r (Fin.last s) :=
          Fin.ext (by change r + s = r + s; rfl)
        change Fin.append f g (Fin.last (r + s)) = a
        rw [hlast, Fin.append_right]
      | cast k =>
        rw [Fin.snoc_castSucc]
        refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) k
        · have hc : (Fin.castAdd s j₁).castSucc = Fin.castAdd (s + 1) j₁ := rfl
          change Fin.append f g (Fin.castAdd s j₁).castSucc = h' (Fin.castAdd s j₁)
          rw [hc, Fin.append_left]; dsimp only [h']; rw [Fin.append_left]
        · have hc : (Fin.natAdd r j₂).castSucc = Fin.natAdd r j₂.castSucc := rfl
          change Fin.append f g (Fin.natAdd r j₂).castSucc = h' (Fin.natAdd r j₂)
          rw [hc, Fin.append_right]; dsimp only [h']; rw [Fin.append_right]; rfl
    exact heq ▸ ⟨e1.trans e2⟩

/-- Graded local cohomology `H^i_{R_+}(M)_n` is independent (up to `R₀`-linear isomorphism) of the
choice of finite homogeneous degree-`1` generating tuple of `R_+`. -/
theorem gradedLocalCohomologyComp_equiv (hℳ : IsZGradedModule 𝒜 ℳ)
    {r s : ℕ} {f : Fin r → R} {g : Fin s → R}
    (hf : IsDegOneGenTuple 𝒜 f) (hg : IsDegOneGenTuple 𝒜 g) (i : ℕ) (n : ℤ) :
    Nonempty (gradedLocalCohomologyComp ℳ f i n ≃ₗ[R₀] gradedLocalCohomologyComp ℳ g i n) := by
  have hg_in_f : ∀ l, g l ∈ Ideal.span (Set.range f) := fun l => by
    rw [hf.2, ← hg.2]; exact Ideal.subset_span ⟨l, rfl⟩
  have hf_in_g : ∀ j, f j ∈ Ideal.span (Set.range g) := fun j => by
    rw [hg.2, ← hf.2]; exact Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨ef⟩ := cohom_append_equiv 𝒜 ℳ hℳ hf.1 s g hg.1 hg_in_f i n
  obtain ⟨eg⟩ := cohom_append_equiv 𝒜 ℳ hℳ hg.1 r f hf.1 hf_in_g i n
  let σ : Equiv.Perm (Fin (r + s)) :=
    { toFun := fun x =>
        if h : x.1 < s then ⟨r + x.1, by omega⟩ else ⟨x.1 - s, by omega⟩
      invFun := fun y =>
        if h : y.1 < r then ⟨s + y.1, by omega⟩ else ⟨y.1 - r, by omega⟩
      left_inv := fun x => by
        by_cases h : x.1 < s
        · have hn : ¬ r + x.1 < r := by omega
          simp only [h, ↓reduceDIte, hn]; ext; dsimp; omega
        · have hl : x.1 - s < r := by omega
          simp only [h, ↓reduceDIte, hl]; ext; dsimp; omega
      right_inv := fun y => by
        by_cases h : y.1 < r
        · have hn : ¬ s + y.1 < s := by omega
          simp only [h, ↓reduceDIte, hn]; ext; dsimp; omega
        · have hl : y.1 - r < s := by omega
          simp only [h, ↓reduceDIte, hl]; ext; dsimp; omega }
  obtain ⟨ep⟩ := cohom_perm_equiv ℳ (Fin.append f g) σ i n
  obtain ⟨ec⟩ := cohom_cast_equiv ℳ (Nat.add_comm s r) (Fin.append f g ∘ σ) i n
  have hswap : Fin.append g f =
      fun j : Fin (s + r) => (Fin.append f g ∘ σ) (j.cast (Nat.add_comm s r)) := by
    ext j
    refine Fin.addCases (fun l => ?_) (fun k => ?_) j
    · rw [Fin.append_left]
      have hlt : ((Fin.castAdd r l).cast (Nat.add_comm s r)).1 < s := l.2
      have hσ : σ ((Fin.castAdd r l).cast (Nat.add_comm s r)) = Fin.natAdd r l := by
        dsimp only [σ, Equiv.coe_fn_mk]; rw [dif_pos hlt]; ext; rfl
      simp only [Function.comp_apply, hσ, Fin.append_right]
    · rw [Fin.append_right]
      have hnlt : ¬ ((Fin.natAdd s k).cast (Nat.add_comm s r)).1 < s := by dsimp; omega
      have hσ : σ ((Fin.natAdd s k).cast (Nat.add_comm s r)) = Fin.castAdd s k := by
        dsimp only [σ, Equiv.coe_fn_mk]; rw [dif_neg hnlt]; ext; dsimp; omega
      simp only [Function.comp_apply, hσ, Fin.append_left]
  have eg' : gradedLocalCohomologyComp ℳ
      (fun j : Fin (s + r) => (Fin.append f g ∘ σ) (j.cast (Nat.add_comm s r))) i n ≃ₗ[R₀]
      gradedLocalCohomologyComp ℳ g i n := hswap ▸ eg
  exact ⟨ef.symm.trans (ep.symm.trans (ec.symm.trans eg'))⟩

end GeneralLoc4

end MO345199

theorem OMA.solution : type_of% @OMA.S_mo_345199.main := by
  let _instGA : GradedAlgebra MO345199.𝒜Poly := MvPolynomial.gradedAlgebra
  obtain ⟨hdecomp⟩ := MO345199.exists_decompMMod
  refine ⟨MO345199.R₀, MO345199.RPoly, inferInstance, inferInstance, inferInstance,
    inferInstance, MO345199.𝒜Poly, _instGA, MO345199.isHomogeneousGradedRing_𝒜Poly,
    MO345199.MMod, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, MO345199.ℳSub, hdecomp, MO345199.isZGradedModule_ℳSub, 4,
    ⟨4, MO345199.stdGen, MO345199.isDegOneGenTuple_stdGen⟩, ?_⟩
  intro r f hf
  have hass : ∀ n : ℤ,
      associatedPrimes MO345199.R₀
        (OMA.S_mo_345199.gradedLocalCohomologyComp MO345199.ℳSub f 4 n) =
      associatedPrimes MO345199.R₀ (MO345199.HModel n) := fun n => by
    obtain ⟨e₁⟩ := @MO345199.gradedLocalCohomologyComp_equiv
      MO345199.R₀ MO345199.RPoly MO345199.MMod _ _ _
      MO345199.𝒜Poly _instGA _ _ _ _
      MO345199.ℳSub MO345199.isZGradedModule_ℳSub r 4 f MO345199.stdGen
      hf MO345199.isDegOneGenTuple_stdGen 4 n
    let e : OMA.S_mo_345199.gradedLocalCohomologyComp MO345199.ℳSub f 4 n ≃ₗ[MO345199.R₀]
        MO345199.HModel n := e₁.trans (MO345199.cohomEquivHModel n)
    exact Set.Subset.antisymm
      (MO345199.ass_subset_of_injective e.injective)
      (MO345199.ass_subset_of_injective e.symm.injective)
  refine ⟨⟨0, fun n _ => ?_⟩, fun ⟨n₀, hst⟩ =>
    MO345199.ass_HModel_not_stable ⟨n₀, fun n hn => ?_⟩⟩
  · dsimp only; rw [hass n, hass (n - 1)]; exact MO345199.ass_HModel_increasing n
  · dsimp only at hst; rw [← hass n, ← hass (n - 1)]; exact hst n hn
