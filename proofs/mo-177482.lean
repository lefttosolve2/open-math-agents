import OMAStatements.S_mo_177482
import Mathlib

/-!
The Pruefer 2-group `{z : ℂˣ | ∃ n, z ^ 2 ^ n = 1}` works. It is infinite since it contains
primitive `2 ^ n`-th roots of unity for every `n`. Its subgroups form a chain: if `h` has order
`2 ^ i`, `k` has order `2 ^ j` and `i ≤ j`, then `h` is a `2 ^ j`-th root of unity, hence a power
of the primitive root `k`, so any subgroup containing `k` contains `h`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_177482.main := by
  let G : Subgroup ℂˣ :=
    { carrier := {z | ∃ n : ℕ, z ^ (2 ^ n) = 1}
      one_mem' := ⟨0, one_pow _⟩
      mul_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have h1 : a ^ (2 ^ (n + m)) = 1 := by rw [pow_add, pow_mul, hn, one_pow]
        have h2 : b ^ (2 ^ (n + m)) = 1 := by
          rw [pow_add, Nat.mul_comm, pow_mul, hm, one_pow]
        rw [mul_pow, h1, h2, one_mul]
      inv_mem' := by
        rintro a ⟨n, hn⟩
        exact ⟨n, by rw [inv_pow, hn, inv_one]⟩ }
  have ord : ∀ z : G, ∃ i : ℕ, orderOf (z : ℂˣ) = 2 ^ i := by
    intro z
    obtain ⟨n, hn⟩ := z.2
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hn)
    exact ⟨i, hi⟩
  have sub : ∀ h k : G, ∀ i j : ℕ, orderOf (h : ℂˣ) = 2 ^ i → orderOf (k : ℂˣ) = 2 ^ j →
      i ≤ j → h ∈ Subgroup.zpowers k := by
    intro h k i j hi hj hij
    have hp : IsPrimitiveRoot (k : ℂˣ) (2 ^ j) := hj ▸ IsPrimitiveRoot.orderOf _
    have : NeZero (2 ^ j) := ⟨pow_ne_zero j two_ne_zero⟩
    have hmem : (h : ℂˣ) ∈ rootsOfUnity (2 ^ j) ℂ := by
      rw [mem_rootsOfUnity, ← orderOf_dvd_iff_pow_eq_one, hi]
      exact Nat.pow_dvd_pow 2 hij
    rw [← hp.zpowers_eq] at hmem
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hmem
    exact Subgroup.mem_zpowers_iff.2 ⟨m, Subtype.ext (by rw [Subgroup.coe_zpow]; exact hm)⟩
  refine ⟨G, ?_, ?_⟩
  · have h0 : ∀ n : ℕ, 2 ^ n ≠ 0 := fun n => pow_ne_zero n two_ne_zero
    have P : ∀ n : ℕ, IsPrimitiveRoot
        ((Complex.isPrimitiveRoot_exp (2 ^ n) (h0 n)).isUnit (h0 n)).unit (2 ^ n) :=
      fun n => IsPrimitiveRoot.isUnit_unit (h0 n) (Complex.isPrimitiveRoot_exp (2 ^ n) (h0 n))
    let f : ℕ → G := fun n => ⟨_, ⟨n, (P n).pow_eq_one⟩⟩
    apply Infinite.of_injective f
    intro a b hab
    have e : orderOf ((f a : G) : ℂˣ) = orderOf ((f b : G) : ℂˣ) := by rw [hab]
    rw [← (P a).eq_orderOf, ← (P b).eq_orderOf] at e
    exact Nat.pow_right_injective (le_refl 2) e
  · intro H K
    by_contra hc
    rw [not_or, SetLike.not_le_iff_exists, SetLike.not_le_iff_exists] at hc
    obtain ⟨⟨h, hH, hK⟩, ⟨k, hK', hH'⟩⟩ := hc
    obtain ⟨i, hi⟩ := ord h
    obtain ⟨j, hj⟩ := ord k
    rcases le_total i j with hij | hij
    · exact hK ((Subgroup.zpowers_le.2 hK') (sub h k i j hi hj hij))
    · exact hH' ((Subgroup.zpowers_le.2 hH) (sub k h j i hj hi hij))
