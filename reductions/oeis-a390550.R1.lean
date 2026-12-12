import OMAStatements.S_oeis_a390550

-- Reduction oeis-a390550.R1 of A390550: Smallest b >= 2 for which P{n}(b) = Sum{k=1..n} b^(prime(k)-2) is prime or 0 if such a number does not exist.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a390550_R1

open Polynomial
open OMA.S_oeis_a390550 (P)

private theorem exponent_strict {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    Nat.nth Nat.Prime (i - 1) - 2 < Nat.nth Nat.Prime (j - 1) - 2 := by
  have hs := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h₁ : Nat.nth Nat.Prime (i - 1) < Nat.nth Nat.Prime (j - 1) :=
    hs (by omega)
  have h₂ : 2 ≤ Nat.nth Nat.Prime (i - 1) := by
    simpa only [Nat.nth_prime_zero_eq_two] using hs.monotone (Nat.zero_le (i - 1))
  omega

private theorem coeff_at_exponent {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    (P n).coeff (Nat.nth Nat.Prime (k - 1) - 2) = 1 := by
  rw [P, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem k hk]
  · exact coeff_X_pow_self _
  · intro j hj hjk
    have hne : Nat.nth Nat.Prime (k - 1) - 2 ≠ Nat.nth Nat.Prime (j - 1) - 2 := by
      rcases lt_or_gt_of_ne hjk with h | h
      · exact (exponent_strict (Finset.mem_Icc.mp hj).1 h).ne'
      · exact (exponent_strict (Finset.mem_Icc.mp hk).1 h).ne
    rw [coeff_X_pow, if_neg hne]

private theorem coeff_zero_or_one (n i : ℕ) : (P n).coeff i = 0 ∨ (P n).coeff i = 1 := by
  by_cases h : ∃ k ∈ Finset.Icc 1 n, i = Nat.nth Nat.Prime (k - 1) - 2
  · obtain ⟨k, hk, rfl⟩ := h
    exact Or.inr (coeff_at_exponent hk)
  · left
    rw [P, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    rw [coeff_X_pow, if_neg (fun he => h ⟨k, hk, he⟩)]

private theorem degree_eq {n : ℕ} (hn : 1 ≤ n) :
    (P n).natDegree = Nat.nth Nat.Prime (n - 1) - 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [P]
    apply natDegree_sum_le_of_forall_le
    intro k hk
    rw [natDegree_X_pow]
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    rcases lt_or_eq_of_le hk₂ with h | rfl
    · exact (exponent_strict hk₁ h).le
    · rfl
  · rw [coeff_at_exponent (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)]
    exact one_ne_zero

private theorem monic_P {n : ℕ} (hn : 1 ≤ n) : (P n).Monic := by
  change (P n).coeff (P n).natDegree = 1
  rw [degree_eq hn]
  exact coeff_at_exponent (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)

private theorem roots_lt_two {n : ℕ} (hn : 1 ≤ n) :
    ∀ z ∈ ((P n).map (Int.castRingHom ℂ)).roots, ‖z‖ < 2 := by
  intro z hz
  let Q := (P n).map (Int.castRingHom ℂ)
  have hmon : Q.Monic := (monic_P hn).map _
  have hcoeff (i : ℕ) : ‖Q.coeff i‖₊ ≤ 1 := by
    rw [show Q.coeff i = (Int.castRingHom ℂ) ((P n).coeff i) from coeff_map _ _]
    rcases coeff_zero_or_one n i with h | h <;> simp [h]
  have hb : Q.cauchyBound ≤ 2 := by
    rw [cauchyBound, hmon.leadingCoeff, nnnorm_one, div_one]
    have hs : (Finset.range Q.natDegree).sup (fun i => ‖Q.coeff i‖₊) ≤ 1 :=
      Finset.sup_le fun i _ => hcoeff i
    calc
      _ ≤ (1 : NNReal) + 1 := add_le_add hs le_rfl
      _ = 2 := by norm_num
  exact_mod_cast ((isRoot_of_mem_roots hz).norm_lt_cauchyBound hmon.ne_zero).trans_le hb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d0403c82c5a7eda41b79e7a3bac2cdf52ad7c34a/reductions/oeis-a005117.R2.lean#L337-L388 (via LTS Wiki)
private theorem one_lt_root_product (s : Multiset ℂ) (hs : s ≠ 0) {b : ℕ} (hb : 3 ≤ b)
    (hr : ∀ z ∈ s, ‖z‖ < 2) : 1 < ‖(s.map ((b : ℂ) - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons a s ih =>
    have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
    have ha := hr a (Multiset.mem_cons_self a s)
    have hab : 1 < ‖(b : ℂ) - a‖ := by
      have hh := norm_sub_norm_le (b : ℂ) a
      rw [Complex.norm_natCast] at hh
      linarith
    by_cases he : s = 0
    · simpa [he] using hab
    · have ht := ih he (fun z hz => hr z (Multiset.mem_cons_of_mem hz))
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact one_lt_mul_of_lt_of_le hab ht.le

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d0403c82c5a7eda41b79e7a3bac2cdf52ad7c34a/reductions/oeis-a005117.R2.lean#L355-L388 (via LTS Wiki)
private theorem unit_of_unit_eval {p g : ℤ[X]} (hp : p ≠ 0)
    (hr : ∀ z ∈ (p.map (Int.castRingHom ℂ)).roots, ‖z‖ < 2)
    {b : ℕ} (hb : 3 ≤ b) (hd : g ∣ p) (hev : IsUnit (g.eval (b : ℤ))) : IsUnit g := by
  by_cases hdeg : g.natDegree = 0
  · have heq := eq_C_of_natDegree_eq_zero hdeg
    have hEval := congrArg (fun f : ℤ[X] => f.eval (b : ℤ)) heq
    rw [eval_C] at hEval
    rw [heq, isUnit_C, ← hEval]
    exact hev
  have hg : g ≠ 0 := by
    intro hh
    simp [hh] at hdeg
  let G := g.map (Int.castRingHom ℂ)
  have hdegree : G.natDegree = g.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective _
  have hrs : G.roots ≠ 0 := by
    intro he
    apply hdeg
    rw [← hdegree, ← IsAlgClosed.card_roots_eq_natDegree, he, Multiset.card_zero]
  have hrG : ∀ z ∈ G.roots, ‖z‖ < 2 := by
    intro z hz
    apply hr
    apply (mem_roots ((Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr hp)).2
    exact (isRoot_of_mem_roots hz).dvd (Polynomial.map_dvd _ hd)
  have hprod := one_lt_root_product _ hrs hb hrG
  have hlG : 1 ≤ ‖G.leadingCoeff‖ := by
    rw [show G.leadingCoeff = (g.leadingCoeff : ℂ) from
      leadingCoeff_map_of_injective (Int.cast_injective (α := ℂ)) _, Complex.norm_intCast,
      ← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hg)
  have hv : G.eval (b : ℂ) = (Int.castRingHom ℂ) (g.eval (b : ℤ)) := by
    simp [G, eval_map]
  have hunit : ‖G.eval (b : ℂ)‖ = 1 := by
    rw [hv]
    rcases Int.isUnit_iff.mp hev with h | h <;> simp [h]
  rw [(IsAlgClosed.splits G).eval_eq_prod_roots, norm_mul] at hunit
  exact ((one_lt_mul_of_le_of_lt hlG hprod).ne' hunit).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d0403c82c5a7eda41b79e7a3bac2cdf52ad7c34a/reductions/oeis-a005117.R2.lean#L390-L399 (via LTS Wiki)
private theorem irreducible_of_prime_eval {n b : ℕ} (hn : 2 ≤ n) (hb : 3 ≤ b)
    (he : Nat.Prime (∑ k ∈ Finset.Icc 1 n, b ^ (Nat.nth Nat.Prime (k - 1) - 2))) :
    Irreducible (P n) := by
  have hn' : 1 ≤ n := by omega
  have hpos : 0 < (P n).natDegree := by
    rw [degree_eq hn']
    have hs := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hh : 3 ≤ Nat.nth Nat.Prime (n - 1) := by
      simpa only [Nat.nth_prime_one_eq_three] using hs.monotone (show 1 ≤ n - 1 by omega)
    omega
  have hev : (P n).eval (b : ℤ) =
      ((∑ k ∈ Finset.Icc 1 n, b ^ (Nat.nth Nat.Prime (k - 1) - 2) : ℕ) : ℤ) := by
    simp [P, eval_finsetSum]
  have hprime : ((P n).eval (b : ℤ)).natAbs.Prime := by
    rwa [hev, Int.natAbs_natCast]
  refine ⟨not_isUnit_of_natDegree_pos (P n) hpos, ?_⟩
  intro f g hfg
  have heq : (P n).eval (b : ℤ) = f.eval (b : ℤ) * g.eval (b : ℤ) := by rw [hfg, eval_mul]
  have hp := (monic_P hn').ne_zero
  rcases (Int.prime_iff_natAbs_prime.mpr hprime).irreducible.isUnit_or_isUnit heq with hf | hg
  · exact Or.inl (unit_of_unit_eval hp (roots_lt_two hn') hb ⟨g, hfg⟩ hf)
  · exact Or.inr (unit_of_unit_eval hp (roots_lt_two hn') hb ⟨f, by rw [hfg, mul_comm]⟩ hg)

/-- Eventually every even-length sum has a prime value at an even base at least four. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ∃ b : ℕ, 4 ≤ b ∧ Even b ∧
      Nat.Prime (∑ k ∈ Finset.Icc 1 n, b ^ (Nat.nth Nat.Prime (k - 1) - 2))

/-- Eventually every odd-length sum has a prime value at an odd base at least three. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
    ∃ b : ℕ, 3 ≤ b ∧ Odd b ∧
      Nat.Prime (∑ k ∈ Finset.Icc 1 n, b ^ (Nat.nth Nat.Prime (k - 1) - 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390550.main := by
  rintro ⟨N, hN⟩ ⟨M, hM⟩
  refine (Set.finite_Iio (max (max N M) 2)).subset ?_
  intro n hn
  change ¬ Irreducible (P n) at hn
  change n < max (max N M) 2
  by_contra! h
  obtain ⟨hNM, h2⟩ := max_le_iff.mp h
  obtain ⟨hNn, hMn⟩ := max_le_iff.mp hNM
  apply hn
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨b, hb, _, hp⟩ := hN n hNn he
    exact irreducible_of_prime_eval h2 (by omega) hp
  · obtain ⟨b, hb, _, hp⟩ := hM n hMn ho
    exact irreducible_of_prime_eval h2 hb hp

end OMA.R_oeis_a390550_R1
