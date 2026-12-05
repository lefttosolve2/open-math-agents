import OMAStatements.S_arxiv_1907_10868
import Mathlib

/-- A rational sum of two squares equal to a natural number gives `N d² = a² + b²`. -/
theorem OMA.arxiv_1907_10868_clear (N : ℕ) (x y : ℚ) (h : x ^ 2 + y ^ 2 = (N : ℚ)) :
    ∃ a b d : ℕ, d ≠ 0 ∧ N * d ^ 2 = a ^ 2 + b ^ 2 := by
  refine ⟨(x.num * y.den).natAbs, (y.num * x.den).natAbs, x.den * y.den,
    Nat.mul_ne_zero x.den_nz y.den_nz, ?_⟩
  have hx : x * x.den = x.num := Rat.mul_den_eq_num x
  have hy : y * y.den = y.num := Rat.mul_den_eq_num y
  have hq : (N : ℚ) * ((x.den : ℚ) * y.den) ^ 2 =
      ((x.num : ℚ) * y.den) ^ 2 + ((y.num : ℚ) * x.den) ^ 2 := by
    rw [← hx, ← hy, ← h]
    ring
  have key : ((N * (x.den * y.den) ^ 2 : ℕ) : ℤ) =
      (((x.num * y.den).natAbs ^ 2 + (y.num * x.den).natAbs ^ 2 : ℕ) : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    exact_mod_cast hq
  exact_mod_cast key

/-- If `N d² = a² + b²` then every prime `≡ 3 (mod 4)` divides `N` to an even power. -/
theorem OMA.arxiv_1907_10868_even (N a b d : ℕ) (hN : N ≠ 0) (hd : d ≠ 0)
    (h : N * d ^ 2 = a ^ 2 + b ^ 2) :
    ∀ q ∈ N.primeFactors, q % 4 = 3 → Even (padicValNat q N) := by
  intro q hq h3
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  haveI := Fact.mk hqp
  have hall := (Nat.eq_sq_add_sq_iff (n := N * d ^ 2)).mp ⟨a, b, h⟩
  have hmem : q ∈ (N * d ^ 2).primeFactors := by
    rw [Nat.mem_primeFactors] at hq ⊢
    exact ⟨hqp, dvd_mul_of_dvd_left hq.2.1 _, by positivity⟩
  have he := hall q hmem h3
  rw [padicValNat.mul hN (pow_ne_zero 2 hd), padicValNat.pow d 2] at he
  exact (Nat.even_add.mp he).mpr (even_two_mul _)

theorem OMA.arxiv_1907_10868_sq_mod (x y : ℕ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have key : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ 3 := by decide
  intro h
  have := congrArg (Nat.cast : ℕ → ZMod 4) h
  rw [ZMod.natCast_mod] at this
  push_cast at this
  exact key _ _ this

theorem OMA.arxiv_1907_10868_odd (j : ℕ) : Odd (OMA.S_arxiv_1907_10868.m j) := by
  cases j with
  | zero =>
    rw [OMA.S_arxiv_1907_10868.m]
    exact odd_one
  | succ j =>
    rw [OMA.S_arxiv_1907_10868.m]
    exact Finset.prod_induction (fun l : Fin (j + 1) => 2 * OMA.S_arxiv_1907_10868.m l ^ 4 + 1)
      (fun n : ℕ => Odd n) (fun a b ha hb => ha.mul hb) odd_one
      (fun l _ => ⟨OMA.S_arxiv_1907_10868.m l ^ 4, rfl⟩)

theorem OMA.arxiv_1907_10868_mod4 (j : ℕ) :
    (2 * OMA.S_arxiv_1907_10868.m j ^ 4 + 1) % 4 = 3 := by
  obtain ⟨t, ht⟩ := (OMA.arxiv_1907_10868_odd j).pow (n := 4)
  rw [ht]
  omega

theorem OMA.arxiv_1907_10868_bad (j : ℕ) :
    ∃ q ∈ (2 * OMA.S_arxiv_1907_10868.m j ^ 4 + 1).primeFactors, q % 4 = 3 ∧
      ¬ Even (padicValNat q (2 * OMA.S_arxiv_1907_10868.m j ^ 4 + 1)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr hcon
  have := OMA.arxiv_1907_10868_mod4 j
  rw [hxy] at this
  exact OMA.arxiv_1907_10868_sq_mod x y this

theorem OMA.arxiv_1907_10868_dvd (l k : ℕ) (hlk : l < k) :
    2 * OMA.S_arxiv_1907_10868.m l ^ 4 + 1 ∣ OMA.S_arxiv_1907_10868.m k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [OMA.S_arxiv_1907_10868.m]
  exact Finset.dvd_prod_of_mem (fun i : Fin (k' + 1) => 2 * OMA.S_arxiv_1907_10868.m i ^ 4 + 1)
    (Finset.mem_univ (⟨l, hlk⟩ : Fin (k' + 1)))

theorem OMA.arxiv_1907_10868_coprime_lt (l k : ℕ) (hlk : l < k) :
    Nat.Coprime (2 * OMA.S_arxiv_1907_10868.m l ^ 4 + 1) (2 * OMA.S_arxiv_1907_10868.m k ^ 4 + 1) := by
  obtain ⟨t, ht⟩ := OMA.arxiv_1907_10868_dvd l k hlk
  set A := 2 * OMA.S_arxiv_1907_10868.m l ^ 4 + 1
  have : 2 * OMA.S_arxiv_1907_10868.m k ^ 4 + 1 = 1 + (2 * A ^ 3 * t ^ 4) * A := by
    rw [ht]; ring
  rw [this, Nat.coprime_add_mul_right_right]
  exact Nat.coprime_one_right _

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_10868.main := by
  constructor
  · rintro j ⟨x, y, -, hxy⟩
    obtain ⟨a, b, d, hd, h⟩ := OMA.arxiv_1907_10868_clear _ x y hxy
    obtain ⟨q, hq, h3, hodd⟩ := OMA.arxiv_1907_10868_bad j
    exact hodd (OMA.arxiv_1907_10868_even _ a b d (by positivity) hd h q hq h3)
  · rintro j k hjk ⟨x, y, -, hxy⟩
    set Nj := 2 * OMA.S_arxiv_1907_10868.m j ^ 4 + 1 with hNj
    set Nk := 2 * OMA.S_arxiv_1907_10868.m k ^ 4 + 1 with hNk
    have hNk0 : (Nk : ℚ) ≠ 0 := by positivity
    have hcop : Nat.Coprime Nj Nk := by
      rcases lt_or_gt_of_ne hjk with h | h
      · exact OMA.arxiv_1907_10868_coprime_lt j k h
      · exact (OMA.arxiv_1907_10868_coprime_lt k j h).symm
    have hprod : (x * Nk) ^ 2 + (y * Nk) ^ 2 = ((Nj * Nk : ℕ) : ℚ) := by
      have : x ^ 2 + y ^ 2 = (Nj : ℚ) / Nk := by rw [hxy]
      push_cast
      rw [mul_pow, mul_pow, ← add_mul, this]
      field_simp
    obtain ⟨a, b, d, hd, h⟩ := OMA.arxiv_1907_10868_clear _ _ _ hprod
    obtain ⟨q, hq, h3, hodd⟩ := OMA.arxiv_1907_10868_bad j
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    haveI := Fact.mk hqp
    have hqj : q ∣ Nj := Nat.dvd_of_mem_primeFactors hq
    have hqk : ¬ q ∣ Nk := by
      intro hk
      have := Nat.dvd_gcd hqj hk
      rw [hcop.gcd_eq_one] at this
      exact hqp.one_lt.ne' (Nat.dvd_one.mp this)
    have hNj0 : Nj ≠ 0 := by positivity
    have hNk0' : Nk ≠ 0 := by positivity
    have hmem : q ∈ (Nj * Nk).primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hqp, dvd_mul_of_dvd_left hqj _, Nat.mul_ne_zero hNj0 hNk0'⟩
    have he := OMA.arxiv_1907_10868_even _ a b d (Nat.mul_ne_zero hNj0 hNk0') hd h q hmem h3
    rw [padicValNat.mul hNj0 hNk0', padicValNat.eq_zero_of_not_dvd hqk, add_zero] at he
    exact hodd he
