import OMAStatements.S_oeis_a330718
import Mathlib

/-!
# Reduction oeis-a330718.R1

Target: for `n > 3`, if `n^2` divides `a(n)`, the numerator of `S(n) = ∑_{k=1}^n (2^k - 2)/k`,
then `n` is prime.

Proved here, unconditionally (new p-adic digit analysis of `S(n)`):
* `even_case`: for even `n ≥ 4`, `4 ∤ a(n)`. With `J = log_2 n`, `2^(J-1) S(n)` is an odd
  integer plus twice a rational with odd denominator (the term `k = 2^J` is the only one with
  `v_2(k) = J`).
* `caseA`: let `p` be an odd prime, `J = log_p n`, `c = ⌊n / p^J⌋` (the leading base-`p` digit).
  If `c ≥ 2` and `T(c) = ∑_{j ≤ c} (2^j - 2)/j ≢ 0 (mod p)`, then `v_p(S(n)) = -J`, so
  `p ∤ a(n)`.
* `glaisher`: `(2^(p^J) - 2)/p + ∑_{j=1}^{p-1} (2^j - 2)/j ≡ 0 (mod p)` (Glaisher 1900, with
  Wolstenholme-type `∑ 1/j ≡ 0`).
* `caseB`: if `c = 1`, `J ≥ 2`, the next digit `d = ⌊n / p^(J-1)⌋ - p` is `≥ 1` and
  `W(d) = ∑_{i ≤ d} (2^i - 1)/i ≢ 0 (mod p)`, then `v_p(S(n)) = 1 - J`, so `p ∤ a(n)`. The
  Fermat quotient terms of the level `J` and level `J - 1` sums cancel exactly (`glaisher`).
* `main`: every even `n ≥ 4`, and every odd composite `n` with a prime factor passing test A or
  test B, satisfies `n^2 ∤ a(n)`.

Open steps (what remains of the conjecture):
* `H1`: prime powers `p^k`, `p` odd, `k ≥ 2`: `p^(2k) ∤ a(p^k)`. Here `c = 1, d = 0` for `p`,
  so both tests are silent; the block sum `S(p^k)` needs its own valuation.
* `H2`: odd composite non-prime-powers for which every prime factor fails both tests (a sparse
  set: up to `30000` only `99, 3757, 10933, 19881`).

Tested: `H1` and `H2` hold for every relevant `n ≤ 150000` (108 prime powers and 11 residual
`n`; exact p-adic valuations of `S(n)`, script `verify_h.py` on the research branch); the full conjecture was checked to `16000` by
another agent. Each hypothesis is the conjecture on a sparse subclass that the proved tests do
not reach, so each is strictly easier than the target.
-/

namespace OMA.R_oeis_a330718_R1

open OMA.S_oeis_a330718




theorem ev_val (i : ℕ) (hi : 2 ≤ i) :
    padicValRat 2 (((2:ℚ) ^ i - 2) / i) = 1 - (padicValNat 2 i : ℤ) := by
  have hp : (1:ℕ) ≤ 2 ^ (i - 1) := Nat.one_le_two_pow
  have h2 : 2 ∣ 2 ^ (i - 1) := dvd_pow_self 2 (by omega)
  have hodd : ¬ 2 ∣ 2 ^ (i - 1) - 1 := by omega
  have hne : 2 ^ (i - 1) - 1 ≠ 0 := by omega
  have h : ((2:ℚ) ^ i - 2) = ((2 * (2 ^ (i - 1) - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub hp]
    have : i = (i - 1) + 1 := by omega
    conv_lhs => rw [this]
    push_cast; ring
  rw [h, padicValRat.div (by exact_mod_cast (by positivity : 2 * (2 ^ (i - 1) - 1) ≠ 0))
    (by exact_mod_cast (by omega : i ≠ 0)), padicValRat.of_nat, padicValRat.of_nat,
    padicValNat.mul (by norm_num) hne, padicValNat_self,
    padicValNat.eq_zero_of_not_dvd hodd]
  simp

theorem ev_lt (n i : ℕ) (hi : 2 ≤ i) (hin : i ≤ n) (hne : i ≠ 2 ^ Nat.log 2 n) :
    padicValNat 2 i < Nat.log 2 n := by
  have hle : padicValNat 2 i ≤ Nat.log 2 n := by
    have h1 : 2 ^ padicValNat 2 i ∣ i := pow_padicValNat_dvd
    have h2 : 2 ^ padicValNat 2 i ≤ n := le_trans (Nat.le_of_dvd (by omega) h1) hin
    exact Nat.le_log_of_pow_le (by norm_num) h2
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have h1 : 2 ^ Nat.log 2 n ∣ i := h ▸ pow_padicValNat_dvd
    obtain ⟨c, hc⟩ := h1
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hpos : 0 < 2 ^ Nat.log 2 n := by positivity
    rw [pow_succ] at hlt
    have : c < 2 := by
      by_contra hc2
      push Not at hc2
      have : 2 ^ Nat.log 2 n * 2 ≤ 2 ^ Nat.log 2 n * c := Nat.mul_le_mul_left _ hc2
      omega
    interval_cases c
    · omega
    · exact hne (by omega)

theorem even_case (n : ℕ) (hn : Even n) (h4 : 4 ≤ n) : ¬ (4 : ℤ) ∣ a n := by
  set J := Nat.log 2 n with hJ
  set m := 2 ^ J with hm
  have hJ1 : 1 ≤ J := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hm2 : 2 ≤ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hJ1
  have hmn : m ≤ n := Nat.pow_log_le_self 2 (by omega)
  set F : ℕ → ℚ := fun i => if 2 ≤ i then ((2:ℚ) ^ i - 2) / i else 1 with hF
  have hFpos : ∀ i, 0 < F i := by
    intro i
    simp only [hF]
    split_ifs with h
    · apply div_pos
      · have : (4:ℚ) ≤ 2 ^ i := by
          calc (4:ℚ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) h
        linarith
      · exact_mod_cast (by omega : 0 < i)
    · norm_num
  set T := (Finset.Icc 2 n).erase m with hT
  have hS : ∑ k ∈ Finset.Icc 1 n, ((2 : ℚ) ^ k - 2) / k = F m + ∑ i ∈ T, F i := by
    have e1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext x; simp; omega
    rw [e1, Finset.sum_insert (by simp)]
    have e2 : ∑ k ∈ Finset.Icc 2 n, ((2 : ℚ) ^ k - 2) / k = ∑ k ∈ Finset.Icc 2 n, F k := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [Finset.mem_Icc] at hx
      simp [hF, hx.1]
    rw [e2, ← Finset.add_sum_erase _ _ (by simp; omega : m ∈ Finset.Icc 2 n)]
    simp [hT]
  have hFm : padicValRat 2 (F m) = 1 - (J : ℤ) := by
    simp only [hF, if_pos hm2]
    rw [ev_val m hm2, hm, padicValNat.prime_pow]
  have hTne : T.Nonempty := by
    by_cases h : m = 2
    · exact ⟨3, by simp [hT]; omega⟩
    · exact ⟨2, by simp [hT]; omega⟩
  have hlt : padicValRat 2 (F m) < padicValRat 2 (∑ i ∈ T, F i) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply padicValRat.lt_sum_of_lt hTne _ hFpos
    intro i hi
    simp only [hT, Finset.mem_erase, Finset.mem_Icc] at hi
    have h2 : 2 ≤ i := hi.2.1
    have := ev_lt n i h2 hi.2.2 hi.1
    rw [hFm]
    simp only [hF, if_pos h2]
    rw [ev_val i h2]
    omega
  have hsum : padicValRat 2 (∑ k ∈ Finset.Icc 1 n, ((2 : ℚ) ^ k - 2) / k) = 1 - (J : ℤ) := by
    rw [hS, padicValRat.add_eq_of_lt _ (hFpos m).ne' _ hlt, hFm]
    · have := Finset.sum_pos (fun i _ => hFpos i) hTne
      linarith [hFpos m]
    · exact (Finset.sum_pos (fun i _ => hFpos i) hTne).ne'
  set q := ∑ k ∈ Finset.Icc 1 n, ((2 : ℚ) ^ k - 2) / k with hq
  have hneg : padicValRat 2 q < 0 := by
    rw [hsum]
    have hJ2 : 2 ≤ J := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have : (2:ℤ) ≤ (J:ℤ) := by exact_mod_cast hJ2
    linarith
  rw [padicValRat_def] at hneg
  have hden : 0 < padicValNat 2 q.den := by omega
  have h2den : 2 ∣ q.den := by
    by_contra hc
    rw [padicValNat.eq_zero_of_not_dvd hc] at hden
    omega
  intro h4d
  have h2num : (2:ℤ) ∣ q.num := dvd_trans (by norm_num) h4d
  have hcop := q.reduced
  have : 2 ∣ q.num.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h2num
    simpa using this
  have c1 : Nat.Coprime 2 q.den := Nat.Coprime.coprime_dvd_left this hcop
  have c2 : Nat.Coprime 2 2 := Nat.Coprime.coprime_dvd_right h2den c1
  norm_num at c2




theorem caseA (p n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ≤ n)
    (hc : 2 ≤ n / p ^ Nat.log p n)
    (hT : ∑ j ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
      ((2 : ZMod p) ^ j - 2) * (j : ZMod p)⁻¹ ≠ 0) :
    ¬ (p : ℤ) ∣ a n := by
  have := Fact.mk hp
  set J := Nat.log p n with hJ
  set c := n / p ^ J with hcdef
  have hp1 : 1 < p := hp.one_lt
  have hpJpos : 0 < p ^ J := pow_pos hp.pos J
  set M := ∏ k ∈ Finset.Icc 1 n, k / p ^ (k.factorization p) with hM
  have hMp : ¬ p ∣ M := by
    rw [hM, Prime.dvd_finsetProd_iff hp.prime]
    rintro ⟨k, hk, hdk⟩
    have hk0 : k ≠ 0 := by simp at hk; omega
    exact Nat.not_dvd_ordCompl hp hk0 hdk
  set D := p ^ J * M with hD
  have hMpos : 0 < M := Nat.pos_of_ne_zero (fun h => hMp (h ▸ dvd_zero p))
  have hDpos : 0 < D := Nat.mul_pos hpJpos hMpos
  have hkD : ∀ k ∈ Finset.Icc 1 n, k ∣ D := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hv : k.factorization p ≤ J := by
      apply Nat.le_log_of_pow_le hp1
      exact le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p)) hk'.2
    rw [← Nat.ordProj_mul_ordCompl_eq_self k p]
    exact mul_dvd_mul (pow_dvd_pow p hv) (Finset.dvd_prod_of_mem _ hk)
  set S : ℚ := ∑ k ∈ Finset.Icc 1 n, ((2 : ℚ) ^ k - 2) / k with hS
  set Z : ℤ := ∑ k ∈ Finset.Icc 1 n, ((2 : ℤ) ^ k - 2) * ((D / k : ℕ) : ℤ) with hZ
  have hSZ : S * (D : ℚ) = (Z : ℚ) := by
    rw [hS, hZ, Finset.sum_mul, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : (k : ℚ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      have : (0 : ℚ) < k := by exact_mod_cast this
      exact this.ne'
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_pow, Int.cast_ofNat,
      Nat.cast_div (hkD k hk) hk0]
    field_simp
  have hdvd : a n ∣ Z := by
    have hSd : S = Rat.divInt Z D := by
      rw [Rat.divInt_eq_div, ← hSZ]
      have : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
      push_cast
      field_simp
    have han : a n = S.num := rfl
    rw [han, hSd]
    exact Rat.num_dvd Z (by exact_mod_cast hDpos.ne')
  intro hpa
  have hpZ : (p : ℤ) ∣ Z := dvd_trans hpa hdvd
  have hZ0 : ((Z : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Z p).mpr hpZ
  have hterm : ∀ k ∈ Finset.Icc 1 n, ((D / k : ℕ) : ZMod p) =
      if p ^ J ∣ k then (M : ZMod p) * ((k / p ^ J : ℕ) : ZMod p)⁻¹ else 0 := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hDk : D / k * k = D := Nat.div_mul_cancel (hkD k hk)
    split_ifs with h
    · obtain ⟨j, rfl⟩ := h
      have hj : (p ^ J * j) / p ^ J = j := Nat.mul_div_cancel_left j hpJpos
      rw [hj]
      have hjle : j ≤ c := by rw [hcdef, ← hj]; exact Nat.div_le_div_right hk'.2
      have hcp : c < p := by
        rw [hcdef, Nat.div_lt_iff_lt_mul hpJpos]
        calc n < p ^ (J + 1) := Nat.lt_pow_succ_log_self hp1 n
          _ = p * p ^ J := by ring
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; simp at hk'
        · exact h0
      have hj0 : (j : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd
        exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
      have hMj : D / (p ^ J * j) * j = M := by
        apply Nat.eq_of_mul_eq_mul_left hpJpos
        calc p ^ J * (D / (p ^ J * j) * j) = D / (p ^ J * j) * (p ^ J * j) := by ring
          _ = D := hDk
          _ = p ^ J * M := rfl
      rw [eq_mul_inv_iff_mul_eq₀ hj0]
      rw [← Nat.cast_mul, hMj]
    · rw [ZMod.natCast_eq_zero_iff]
      by_contra hnd
      have hcop : Nat.Coprime (p ^ J) (D / k) :=
        Nat.Coprime.pow_left J ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
      apply h
      have : p ^ J ∣ D / k * k := by rw [hDk, hD]; exact dvd_mul_right _ _
      exact hcop.dvd_of_dvd_mul_left this
  have hZcast : ((Z : ℤ) : ZMod p) = (M : ZMod p) *
      ∑ j ∈ Finset.Icc 1 c, ((2 : ZMod p) ^ j - 2) * (j : ZMod p)⁻¹ := by
    calc ((Z : ℤ) : ZMod p) = ∑ k ∈ Finset.Icc 1 n, ((2 : ZMod p) ^ k - 2) *
          (if p ^ J ∣ k then (M : ZMod p) * ((k / p ^ J : ℕ) : ZMod p)⁻¹ else 0) := by
          rw [hZ, Int.cast_sum]
          apply Finset.sum_congr rfl
          intro k hk
          rw [← hterm k hk, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_pow,
            Int.cast_ofNat]
      _ = ∑ k ∈ (Finset.Icc 1 n).filter (fun k => p ^ J ∣ k), ((2 : ZMod p) ^ k - 2) *
          ((M : ZMod p) * ((k / p ^ J : ℕ) : ZMod p)⁻¹) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro k _
          split_ifs <;> simp
      _ = ∑ j ∈ Finset.Icc 1 c, ((2 : ZMod p) ^ j - 2) * ((M : ZMod p) * (j : ZMod p)⁻¹) := by
          apply Finset.sum_nbij' (fun k => k / p ^ J) (fun j => p ^ J * j)
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk
            obtain ⟨⟨hk1, hkn⟩, j, rfl⟩ := hk
            simp only [Finset.mem_Icc]
            rw [Nat.mul_div_cancel_left j hpJpos]
            refine ⟨?_, ?_⟩
            · rcases Nat.eq_zero_or_pos j with h0 | h0
              · subst h0; simp at hk1
              · exact h0
            · rw [hcdef, Nat.le_div_iff_mul_le hpJpos, mul_comm]; exact hkn
          · intro j hj
            simp only [Finset.mem_Icc] at hj
            simp only [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
            · exact le_trans hj.1 (Nat.le_mul_of_pos_left j hpJpos)
            · have := hj.2
              rw [hcdef, Nat.le_div_iff_mul_le hpJpos] at this
              rw [mul_comm]; exact this
          · intro k hk
            simp only [Finset.mem_filter] at hk
            exact Nat.mul_div_cancel' hk.2
          · intro j _
            exact Nat.mul_div_cancel_left j hpJpos
          · intro k hk
            simp only [Finset.mem_filter] at hk
            obtain ⟨_, j, rfl⟩ := hk
            simp only [Nat.mul_div_cancel_left j hpJpos]
            rw [pow_mul, ZMod.pow_card_pow]
      _ = (M : ZMod p) * ∑ j ∈ Finset.Icc 1 c, ((2 : ZMod p) ^ j - 2) * (j : ZMod p)⁻¹ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
  rw [hZcast] at hZ0
  rcases mul_eq_zero.mp hZ0 with h | h
  · exact hMp ((ZMod.natCast_eq_zero_iff M p).mp h)
  · exact hT h




theorem gl_Icc_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ k ∈ Finset.range n, f (k + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  exact Finset.sum_congr rfl (fun k _ => by rw [add_comm])

theorem gl_alt (n : ℕ) (hp : (n + 1).Prime) (k : ℕ) (hk : k ≤ n) :
    ((n.choose k : ℕ) : ZMod (n + 1)) = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := Nat.choose_succ_succ n k
    have hd : (n + 1) ∣ (n + 1).choose (k + 1) :=
      hp.dvd_choose_self (by omega) (by omega)
    have h0 : (((n + 1).choose (k + 1) : ℕ) : ZMod (n + 1)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [h1, Nat.cast_add, ih (by omega)] at h0
    rw [pow_succ]
    linear_combination h0

theorem gl_cj (n : ℕ) (hp : (n + 1).Prime) (k : ℕ) (hk : k < n) :
    (((n + 1).choose (k + 1) / (n + 1) : ℕ) : ZMod (n + 1)) =
      (-1) ^ k * (((k + 1 : ℕ) : ZMod (n + 1)))⁻¹ := by
  have : Fact (n + 1).Prime := ⟨hp⟩
  have hd : (n + 1) ∣ (n + 1).choose (k + 1) :=
    hp.dvd_choose_self (by omega) (by omega)
  have h1 := Nat.add_one_mul_choose_eq n k
  rw [← Nat.mul_div_cancel' hd, mul_assoc] at h1
  have h2 : n.choose k = ((n + 1).choose (k + 1) / (n + 1)) * (k + 1) :=
    Nat.eq_of_mul_eq_mul_left (by omega) h1
  have h3 := congrArg (fun x : ℕ => (x : ZMod (n + 1))) h2
  simp only [Nat.cast_mul] at h3
  rw [gl_alt n hp k hk.le] at h3
  have hne : ((k + 1 : ℕ) : ZMod (n + 1)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  rw [h3, mul_assoc, mul_inv_cancel₀ hne, mul_one]

theorem gl_binom (n : ℕ) (hodd : Odd (n + 1)) :
    ∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℤ) * (-2) ^ (k + 1) =
      2 ^ (n + 1) - 2 := by
  have h := add_pow (-2 : ℤ) 1 (n + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h
  norm_num at h
  rw [hodd.neg_one_pow, Odd.neg_pow hodd] at h
  have : ∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℤ) * (-2) ^ (k + 1) =
      ∑ x ∈ Finset.range n, (-2) ^ (x + 1) * ((n + 1).choose (x + 1) : ℤ) :=
    Finset.sum_congr rfl (fun k _ => by ring)
  rw [this]
  linear_combination -h

theorem gl_harm (n : ℕ) (hp : (n + 1).Prime) (h2 : (2 : ZMod (n + 1)) ≠ 0) :
    ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ZMod (n + 1)))⁻¹ = 0 := by
  have : Fact (n + 1).Prime := ⟨hp⟩
  have hr := Finset.sum_range_reflect (fun k => (((k + 1 : ℕ) : ZMod (n + 1)))⁻¹) n
  have hneg : ∑ j ∈ Finset.range n, (((n - 1 - j + 1 : ℕ) : ZMod (n + 1)))⁻¹ =
      -∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ZMod (n + 1)))⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.1 hj
    have : (n - 1 - j + 1 : ℕ) = (n + 1) - (j + 1) := by omega
    rw [this, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, inv_neg]
  rw [hneg] at hr
  have : (2 : ZMod (n + 1)) * ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ZMod (n + 1)))⁻¹ = 0 := by
    linear_combination -hr
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h h2
  · exact h

theorem glaisher (p J : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hJ : 1 ≤ J) :
    ((((2 : ℤ) ^ (p ^ J) - 2) / (p : ℤ) : ℤ) : ZMod p) +
      ∑ j ∈ Finset.Icc 1 (p - 1), ((2 : ZMod p) ^ j - 2) * (j : ZMod p)⁻¹ = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  obtain ⟨J, rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  have : Fact (n + 1).Prime := ⟨hp⟩
  have hodd : Odd (n + 1) := hp.odd_of_ne_two hp2
  have h2 : (2 : ZMod (n + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (n + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    have := hp.two_le
    omega
  simp only [Nat.add_sub_cancel]
  rw [gl_Icc_range]
  set S : ℤ := ∑ k ∈ Finset.range n, (((n + 1).choose (k + 1) / (n + 1) : ℕ) : ℤ) * (-2) ^ (k + 1)
    with hS
  have hSp : (2 : ℤ) ^ (n + 1) - 2 = ((n + 1 : ℕ) : ℤ) * S := by
    rw [← gl_binom n hodd, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.1 hk
    have hd : (n + 1) ∣ (n + 1).choose (k + 1) :=
      hp.dvd_choose_self (by omega) (by omega)
    rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
  have hx : ((n + 1 : ℕ) : ℤ) ∣ (2 : ℤ) ^ ((n + 1) ^ J) - 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card_pow, sub_self]
  obtain ⟨m, hm⟩ := dvd_sub_pow_of_dvd_sub hx 1
  have hN : (2 : ℤ) ^ ((n + 1) ^ (J + 1)) - 2 = ((n + 1 : ℕ) : ℤ) * (S + ((n + 1 : ℕ) : ℤ) * m) := by
    have e : (2 : ℤ) ^ ((n + 1) ^ (J + 1)) = ((2 : ℤ) ^ ((n + 1) ^ J)) ^ ((n + 1) ^ 1) := by
      rw [← pow_mul, pow_one, ← pow_succ]
    rw [e]
    simp only [pow_one] at hm ⊢
    linear_combination hm + hSp
  have hpz : ((n + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  rw [hN, Int.mul_ediv_cancel_left _ hpz]
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, hS]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg,
    Int.cast_ofNat]
  have hterm : ∀ k ∈ Finset.range n,
      ((((n + 1).choose (k + 1) / (n + 1) : ℕ) : ZMod (n + 1))) * (-2) ^ (k + 1) +
        ((2 : ZMod (n + 1)) ^ (k + 1) - 2) * (((k + 1 : ℕ) : ZMod (n + 1)))⁻¹ =
      -2 * (((k + 1 : ℕ) : ZMod (n + 1)))⁻¹ := by
    intro k hk
    rw [gl_cj n hp k (Finset.mem_range.1 hk)]
    rw [neg_pow (2 : ZMod (n + 1)), pow_succ (-1 : ZMod (n + 1))]
    ring_nf
    rw [mul_comm k 2, pow_mul, neg_one_sq, one_pow]
    ring
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    gl_harm n hp h2, mul_zero]





theorem cB_reindex {R : Type*} [AddCommMonoid R] (q n : ℕ) (hq : 0 < q) (h : ℕ → R) :
    ∑ k ∈ Finset.Icc 1 n, (if q ∣ k then h (k / q) else 0) =
      ∑ j ∈ Finset.Icc 1 (n / q), h j := by
  rw [← Finset.sum_filter]
  have hset : (Finset.Icc 1 n).filter (fun k => q ∣ k) =
      (Finset.Icc 1 (n / q)).map ⟨fun j => q * j, mul_right_injective₀ (by omega)⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨c, rfl⟩⟩
      refine ⟨c, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos c with hc | hc
        · subst hc; simp at h1
        · exact hc
      · exact (Nat.le_div_iff_mul_le hq).2 (by linarith [mul_comm q c])
    · rintro ⟨c, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right q c⟩
      · exact le_trans h1 (Nat.le_mul_of_pos_left c hq)
      · have := (Nat.le_div_iff_mul_le hq).1 h2
        linarith [mul_comm q c]
  rw [hset, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  simp [Nat.mul_div_cancel_left j hq]

theorem cB_split {R : Type*} [AddCommMonoid R] (f : ℕ → R) (p d : ℕ) (hp : 1 ≤ p) :
    ∑ j ∈ Finset.Icc 1 (p + d), f j =
      ∑ j ∈ Finset.Icc 1 (p - 1), f j + f p + ∑ i ∈ Finset.Icc 1 d, f (p + i) := by
  induction d with
  | zero =>
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_zero, Nat.add_sub_cancel]
    rw [Finset.sum_Icc_succ_top (by omega)]
    simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_Icc_succ_top (by omega)]
    simp only [add_assoc]

theorem caseB (p n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hJ : 2 ≤ Nat.log p n) (hc : n / p ^ Nat.log p n = 1)
    (hd : 1 ≤ n / p ^ (Nat.log p n - 1) - p)
    (hW : ∑ i ∈ Finset.Icc 1 (n / p ^ (Nat.log p n - 1) - p),
      ((2 : ZMod p) ^ i - 1) * (i : ZMod p)⁻¹ ≠ 0) :
    ¬ (p : ℤ) ∣ a n := by
  have := Fact.mk hp
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hJ
  have hp1 : 1 < p := hp.one_lt
  have hpJ : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p hn0
  have hn2 : n < 2 * p ^ Nat.log p n :=
    (Nat.div_lt_iff_lt_mul (by positivity)).1 (by omega)
  obtain ⟨e, he⟩ : ∃ e, Nat.log p n = e + 1 := ⟨Nat.log p n - 1, by omega⟩
  rw [he] at hpJ hn2 hc
  rw [he, Nat.add_sub_cancel] at hd hW
  have hq0 : 0 < p ^ e := by positivity
  have hpq : p ^ (e + 1) = p * p ^ e := by rw [pow_succ]; ring
  have hN2 : n / p ^ e < 2 * p :=
    (Nat.div_lt_iff_lt_mul hq0).2 (by rw [hpq] at hn2; linarith)
  have hNp : p ≤ n / p ^ e :=
    (Nat.le_div_iff_mul_le hq0).2 (by rw [hpq] at hpJ; linarith)
  obtain ⟨d, hNd⟩ : ∃ d, n / p ^ e = p + d := ⟨n / p ^ e - p, by omega⟩
  rw [hNd, Nat.add_sub_cancel_left] at hd hW
  -- the p-free part product
  obtain ⟨M, hM⟩ : ∃ M, M = ∏ k ∈ Finset.Icc 1 n, (k / p ^ (k.factorization p)) := ⟨_, rfl⟩
  have hcM : ∀ k ∈ Finset.Icc 1 n, k / p ^ (k.factorization p) ∣ M := by
    intro k hk
    rw [hM]
    exact Finset.dvd_prod_of_mem _ hk
  have hMc : Nat.Coprime p M := by
    rw [hM]
    apply Nat.Coprime.prod_right
    intro k hk
    exact Nat.coprime_ordCompl hp (by simp at hk; omega)
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at hMc
      simp at hMc
      omega
    · exact h
  -- divisibility of all terms except p^(e+1)
  have hkdvd : ∀ k ∈ Finset.Icc 1 n, k ≠ p ^ (e + 1) → k ∣ p ^ e * M := by
    intro k hk hne
    have hk' := Finset.mem_Icc.1 hk
    have hv : k.factorization p ≤ e := by
      by_contra hlt
      push Not at hlt
      have hdv : p ^ (e + 1) ∣ k :=
        (pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd k p)
      obtain ⟨c, hcd⟩ := hdv
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · rw [h] at hcd; omega
        · exact h
      have hc2 : c < 2 := by
        have : p ^ (e + 1) * c < p ^ (e + 1) * 2 := by rw [← hcd]; linarith
        exact Nat.lt_of_mul_lt_mul_left this
      apply hne
      rw [hcd]
      have : c = 1 := by omega
      rw [this, mul_one]
    calc k = p ^ (k.factorization p) * (k / p ^ (k.factorization p)) :=
          (Nat.ordProj_mul_ordCompl_eq_self k p).symm
      _ ∣ p ^ e * M := mul_dvd_mul (pow_dvd_pow p hv) (hcM k hk)
  -- Fermat
  have hdvd2 : (p : ℤ) ∣ 2 ^ (p ^ (e + 1)) - 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card_pow]
    ring
  have hpQ : ((p : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hG : ((((2 : ℤ) ^ (p ^ (e + 1)) - 2) / (p : ℤ) : ℤ) : ℚ) =
      ((2 : ℚ) ^ (p ^ (e + 1)) - 2) / p := by
    rw [Int.cast_div hdvd2 hpQ]
    push_cast
    ring
  -- the integer Z
  obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, Z = ∑ k ∈ Finset.Icc 1 n,
      (if k = p ^ (e + 1) then (((2 : ℤ) ^ (p ^ (e + 1)) - 2) / (p : ℤ)) * (M : ℤ)
        else ((2 : ℤ) ^ k - 2) * ((p ^ e * M / k : ℕ) : ℤ)) := ⟨_, rfl⟩
  have hS : (∑ k ∈ Finset.Icc 1 n, ((2 : ℚ) ^ k - 2) / k) * ((p ^ e * M : ℕ) : ℚ) =
      (Z : ℚ) := by
    rw [hZ, Finset.sum_mul, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : (k : ℚ) ≠ 0 := by
      have := (Finset.mem_Icc.1 hk).1
      exact_mod_cast (show k ≠ 0 by omega)
    split_ifs with h
    · rw [Int.cast_mul, hG, h]
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      push_cast
      field_simp
      ring
    · rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (hkdvd k hk h) hk0]
      push_cast
      field_simp
  -- Z modulo p
  have hp0Z : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      (((if k = p ^ (e + 1) then (((2 : ℤ) ^ (p ^ (e + 1)) - 2) / (p : ℤ)) * (M : ℤ)
        else ((2 : ℤ) ^ k - 2) * ((p ^ e * M / k : ℕ) : ℤ)) : ℤ) : ZMod p) =
      if p ^ e ∣ k then
        (fun j : ℕ => if j = p then
          ((((2 : ℤ) ^ (p ^ (e + 1)) - 2) / (p : ℤ) : ℤ) : ZMod p) * (M : ZMod p)
          else ((2 : ZMod p) ^ j - 2) * (j : ZMod p)⁻¹ * (M : ZMod p)) (k / p ^ e)
      else 0 := by
    intro k hk
    have hk' := Finset.mem_Icc.1 hk
    by_cases hqk : p ^ e ∣ k
    · obtain ⟨j, rfl⟩ := hqk
      rw [if_pos (dvd_mul_right _ j), Nat.mul_div_cancel_left j hq0]
      dsimp only
      have hjN : j ≤ p + d := by
        rw [← hNd]
        exact (Nat.le_div_iff_mul_le hq0).2 (by linarith [hk'.2, mul_comm (p ^ e) j])
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h | h
        · rw [h] at hk'; omega
        · exact h
      by_cases hjp : j = p
      · rw [if_pos (by rw [hjp, hpq, mul_comm]), if_pos hjp]
        push_cast
        rfl
      · have hne : p ^ e * j ≠ p ^ (e + 1) := by
          intro h
          apply hjp
          rw [hpq, mul_comm p] at h
          exact Nat.eq_of_mul_eq_mul_left hq0 h
        rw [if_neg hne, if_neg hjp, Nat.mul_div_mul_left M j hq0]
        have hpj : ¬ p ∣ j := by
          rintro ⟨c, rfl⟩
          have hc1 : 1 ≤ c := by
            rcases Nat.eq_zero_or_pos c with h | h
            · rw [h] at hj1; omega
            · exact h
          have hc2 : c < 2 := by
            have : p * c < p * 2 := by omega
            exact Nat.lt_of_mul_lt_mul_left this
          apply hjp
          have : c = 1 := by omega
          rw [this, mul_one]
        have hjM : j ∣ M := by
          have := hcM j (Finset.mem_Icc.2 ⟨hj1, le_trans (Nat.le_mul_of_pos_left j hq0) hk'.2⟩)
          rwa [Nat.factorization_eq_zero_of_not_dvd hpj, pow_zero, Nat.div_one] at this
        have hjZ : (j : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact hpj
        rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hjM hjZ]
        push_cast
        rw [pow_mul, ZMod.pow_card_pow]
        ring
    · rw [if_neg hqk]
      have hne : k ≠ p ^ (e + 1) := by
        intro h
        apply hqk
        rw [h, hpq]
        exact dvd_mul_left _ _
      rw [if_neg hne]
      have hv : k.factorization p < e := by
        by_contra hlt
        push Not at hlt
        exact hqk ((pow_dvd_pow p hlt).trans (Nat.ordProj_dvd k p))
      have hcm := hcM k hk
      have hkc := Nat.ordProj_mul_ordCompl_eq_self k p
      have hX : p ^ e * M / k =
          p ^ (e - k.factorization p) * (M / (k / p ^ (k.factorization p))) := by
        apply Nat.div_eq_of_eq_mul_left (by omega)
        have h1 : p ^ e = p ^ (e - k.factorization p) * p ^ (k.factorization p) := by
          rw [← pow_add, Nat.sub_add_cancel hv.le]
        have h2 : M = (k / p ^ (k.factorization p)) *
            (M / (k / p ^ (k.factorization p))) := (Nat.mul_div_cancel' hcm).symm
        calc p ^ e * M = p ^ (e - k.factorization p) * p ^ (k.factorization p) *
              ((k / p ^ (k.factorization p)) * (M / (k / p ^ (k.factorization p)))) := by
                rw [← h1, ← h2]
          _ = p ^ (e - k.factorization p) * (M / (k / p ^ (k.factorization p))) *
              (p ^ (k.factorization p) * (k / p ^ (k.factorization p))) := by ring
          _ = _ := by rw [hkc]
      rw [hX]
      push_cast
      rw [hp0Z, zero_pow (by omega)]
      ring
  have hZp : (Z : ZMod p) = 2 * (M : ZMod p) * ∑ i ∈ Finset.Icc 1 d,
      ((2 : ZMod p) ^ i - 1) * (i : ZMod p)⁻¹ := by
    rw [hZ, Int.cast_sum, Finset.sum_congr rfl hterm, cB_reindex (p ^ e) n hq0
      (fun j : ℕ => if j = p then
          ((((2 : ℤ) ^ (p ^ (e + 1)) - 2) / (p : ℤ) : ℤ) : ZMod p) * (M : ZMod p)
          else ((2 : ZMod p) ^ j - 2) * (j : ZMod p)⁻¹ * (M : ZMod p)), hNd,
      cB_split _ p d hp.one_le]
    have hgl := glaisher p (e + 1) hp hp2 (by omega)
    have h1 : ∑ j ∈ Finset.Icc 1 (p - 1), (if j = p then
          ((((2 : ℤ) ^ (p ^ (e + 1)) - 2) / (p : ℤ) : ℤ) : ZMod p) * (M : ZMod p)
          else ((2 : ZMod p) ^ j - 2) * (j : ZMod p)⁻¹ * (M : ZMod p)) =
        (∑ j ∈ Finset.Icc 1 (p - 1), ((2 : ZMod p) ^ j - 2) * (j : ZMod p)⁻¹) *
          (M : ZMod p) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have := (Finset.mem_Icc.1 hj).2
      rw [if_neg (by omega)]
    have h2 : ∑ i ∈ Finset.Icc 1 d, (if p + i = p then
          ((((2 : ℤ) ^ (p ^ (e + 1)) - 2) / (p : ℤ) : ℤ) : ZMod p) * (M : ZMod p)
          else ((2 : ZMod p) ^ (p + i) - 2) * ((p + i : ℕ) : ZMod p)⁻¹ * (M : ZMod p)) =
        2 * (M : ZMod p) * ∑ i ∈ Finset.Icc 1 d, ((2 : ZMod p) ^ i - 1) * (i : ZMod p)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have := (Finset.mem_Icc.1 hi).1
      rw [if_neg (by omega)]
      push_cast
      rw [hp0Z, zero_add, pow_add, ZMod.pow_card]
      ring
    rw [h1, h2, if_pos rfl]
    linear_combination (M : ZMod p) * hgl
  -- conclude
  intro hdiv
  have hD : ((p ^ e * M : ℕ) : ℤ) ≠ 0 := by
    have : 0 < p ^ e * M := Nat.mul_pos hq0 hM0
    exact_mod_cast this.ne'
  have hDQ : ((p ^ e * M : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hD
  have hSeq : (∑ k ∈ Finset.Icc 1 n, ((2 : ℚ) ^ k - 2) / k) =
      Rat.divInt Z ((p ^ e * M : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div, ← hS]
    push_cast
    field_simp
  have hnum : a n ∣ Z := by
    unfold a
    rw [hSeq]
    exact Rat.num_dvd Z hD
  have hpZ : (p : ℤ) ∣ Z := hdiv.trans hnum
  have hZ0 : (Z : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Z p).2 hpZ
  rw [hZp] at hZ0
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
    exact hp2 this
  have hMz : (M : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp).1 hMc
  rcases mul_eq_zero.1 hZ0 with h | h
  · rcases mul_eq_zero.1 h with h' | h'
    · exact h2 h'
    · exact hMz h'
  · exact hW h

/-- `H1`: prime powers. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → p ≠ 2 → 2 ≤ k → ¬ ((p : ℤ) ^ k) ^ 2 ∣ a (p ^ k)

/-- `H2`: odd composite non-prime-powers all of whose prime factors fail both tests. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime → ¬ IsPrimePow n →
    (∀ p ∈ n.primeFactors,
      (2 ≤ n / p ^ Nat.log p n →
        ∑ j ∈ Finset.Icc 1 (n / p ^ Nat.log p n), ((2 : ZMod p) ^ j - 2) * (j : ZMod p)⁻¹ = 0) ∧
      (n / p ^ Nat.log p n = 1 → 1 ≤ n / p ^ (Nat.log p n - 1) - p →
        ∑ i ∈ Finset.Icc 1 (n / p ^ (Nat.log p n - 1) - p),
          ((2 : ZMod p) ^ i - 1) * (i : ZMod p)⁻¹ = 0)) →
    ¬ (n : ℤ) ^ 2 ∣ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330718.main := by
  intro h1 h2 n hn hdiv
  by_contra hnp
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, hm⟩ := he
    apply even_case n ⟨m, hm⟩ (by omega)
    refine dvd_trans ⟨(m : ℤ) ^ 2, ?_⟩ hdiv
    subst hm; push_cast; ring
  · by_cases hpp : IsPrimePow n
    · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.2 ho) ((Nat.even_pow' hk.ne').2 even_two)
      have hk2 : 2 ≤ k := by
        by_contra h
        have : k = 1 := by omega
        subst this; exact hnp (by simpa using hp)
      exact h1 p k hp hp2 hk2 (by push_cast at hdiv; exact hdiv)
    · refine h2 n ho (by omega) hnp hpp ?_ hdiv
      intro p hpf
      have hp := Nat.prime_of_mem_primeFactors hpf
      have hpn := Nat.dvd_of_mem_primeFactors hpf
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 hpn)
      have hple : p ≤ n := Nat.le_of_dvd (by omega) hpn
      have hpa : (p : ℤ) ∣ a n :=
        dvd_trans (dvd_trans (Int.natCast_dvd_natCast.2 hpn) (dvd_pow_self _ two_ne_zero)) hdiv
      refine ⟨fun hc => ?_, fun hc hd => ?_⟩
      · by_contra hT
        exact caseA p n hp hp2 hple hc hT hpa
      · by_contra hW
        have hJ1 : 0 < Nat.log p n := Nat.log_pos hp.one_lt hple
        have hJ : 2 ≤ Nat.log p n := by
          by_contra h
          have h1' : Nat.log p n = 1 := by omega
          rw [h1', pow_one] at hc
          have : n = p := by
            obtain ⟨t, ht⟩ := hpn
            rw [ht, Nat.mul_div_cancel_left _ hp.pos] at hc
            rw [ht, hc, mul_one]
          exact hnp (this ▸ hp)
        exact caseB p n hp hp2 hJ hc hd hW hpa

end OMA.R_oeis_a330718_R1
