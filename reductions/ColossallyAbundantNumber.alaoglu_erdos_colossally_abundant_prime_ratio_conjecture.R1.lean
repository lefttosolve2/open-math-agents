import FormalConjectures.Wikipedia.ColossallyAbundantNumber

/-!
# Consecutive two-sided maximizers meet at one exponent

The logarithms of the scores are affine functions of the exponent. At the
crossing of the two endpoint lines, points outside the finite interval cannot
beat the endpoints. A larger score inside would yield an intervening
colossally abundant number. This applies to the two-sided definition over k>1.
-/
-- Credit: @magnusbjorklof

namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1

open ColossallyAbundantNumber
open scoped ArithmeticFunction.sigma

private theorem common {m n : ℕ} (h : AreConsecutiveColossallyAbundant m n) :
    ∃ e : ℝ, 0 < e ∧ ∀ k : ℕ, 1 < k →
      (σ 1 k : ℝ)/(k:ℝ)^(1+e) ≤ (σ 1 m : ℝ)/(m:ℝ)^(1+e) ∧
      (σ 1 k : ℝ)/(k:ℝ)^(1+e) ≤ (σ 1 n : ℝ)/(n:ℝ)^(1+e) := by
  obtain ⟨hmn,⟨hm,u,hu,um⟩,⟨hn,v,hv,vn⟩,consec⟩ := h
  let L (k : ℕ) := Real.log (k:ℝ)
  let A (k : ℕ) := Real.log (σ 1 k : ℝ)
  let f (e : ℝ) (k : ℕ) := A k - (1+e)*L k
  have cmp (e : ℝ) {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
      (σ 1 a : ℝ)/(a:ℝ)^(1+e) ≤ (σ 1 b : ℝ)/(b:ℝ)^(1+e) ↔ f e a ≤ f e b := by
    have sa : 0 < (σ 1 a : ℝ) := by exact_mod_cast ArithmeticFunction.sigma_pos 1 a (by omega)
    have sb : 0 < (σ 1 b : ℝ) := by exact_mod_cast ArithmeticFunction.sigma_pos 1 b (by omega)
    have ap : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
    have bp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    rw [← Real.log_le_log_iff (div_pos sa (Real.rpow_pos_of_pos ap _))
      (div_pos sb (Real.rpow_pos_of_pos bp _))]
    simp [f,L,A, Real.log_div,Real.log_rpow,sa.ne',sb.ne',(Real.rpow_pos_of_pos ap (1+e)).ne',
      (Real.rpow_pos_of_pos bp (1+e)).ne',ap,bp]
  have mono {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) : L a ≤ L b :=
    Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast hab)
  have diff : 0 < L n - L m := sub_pos.mpr (Real.log_lt_log
    (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hmn))
  let e := (A n-A m)/(L n-L m)-1
  have equ : f e m = f e n := by
    dsimp only [f,e]
    field_simp [diff.ne']
    ring
  have eu : e ≤ u := by
    have atU := (cmp u hn hm).mp (um n hn)
    dsimp only [e]
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ diff).mpr
    dsimp only [f] at atU
    linarith
  have ve : v ≤ e := by
    have atV := (cmp v hm hn).mp (vn m hm)
    dsimp only [e]
    apply (le_sub_iff_add_le).mpr
    apply (le_div_iff₀ diff).mpr
    dsimp only [f] at atV
    linarith
  have ep := hv.trans_le ve
  obtain ⟨z,hz,hbest⟩ := Finset.exists_max_image (Finset.Icc m n) (f e)
    ⟨m,Finset.mem_Icc.mpr ⟨le_rfl,hmn.le⟩⟩
  obtain ⟨mz,zn⟩ := Finset.mem_Icc.mp hz
  have global (k : ℕ) (hk : 1 < k) : f e k ≤ f e z := by
    by_cases left : k < m
    · apply le_trans _ (hbest m (Finset.mem_Icc.mpr ⟨le_rfl,hmn.le⟩))
      have old := (cmp u hk hm).mp (um k hk)
      dsimp only [f] at old ⊢
      nlinarith only [old, mul_nonneg (sub_nonneg.mpr eu) (sub_nonneg.mpr (mono hk left.le))]
    by_cases right : n < k
    · apply le_trans _ (hbest n (Finset.mem_Icc.mpr ⟨hmn.le,le_rfl⟩))
      have old := (cmp v hk hn).mp (vn k hk)
      dsimp only [f] at old ⊢
      nlinarith only [old, mul_nonneg (sub_nonneg.mpr ve) (sub_nonneg.mpr (mono hn right.le))]
    exact hbest _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  have cz : IsColossallyAbundant z := ⟨by omega,e,ep,fun k hk =>
    (cmp e hk (by omega)).mpr (global k hk)⟩
  have ends : z = m ∨ z = n := by
    by_contra! hne
    exact consec z (by omega) (by omega) cz
  refine ⟨e,ep,fun k hk => ?_⟩
  have g := global k hk
  rcases ends with rfl | rfl <;> constructor
  · exact (cmp e hk hm).mpr g
  · exact (cmp e hk hn).mpr (equ ▸ g)
  · exact (cmp e hk hm).mpr (equ.symm ▸ g)
  · exact (cmp e hk hn).mpr g

/-- At a fixed parameter, two distinct maximizers can differ at any given
prime only by one exponent. A differing coordinate forces a rational power. -/
def H1 : Prop := ∀ (m n : ℕ) (e : ℝ), 1 < m → m < n → 0 < e →
  (∀ k : ℕ, 1 < k →
    (σ 1 k : ℝ)/(k:ℝ)^(1+e) ≤ (σ 1 m : ℝ)/(m:ℝ)^(1+e) ∧
    (σ 1 k : ℝ)/(k:ℝ)^(1+e) ≤ (σ 1 n : ℝ)/(n:ℝ)^(1+e)) →
  ∀ p : ℕ, p.Prime → m.factorization p ≠ n.factorization p →
    (m.factorization p + 1 = n.factorization p ∨ n.factorization p + 1 = m.factorization p) ∧
    e < 1 ∧ ∃ a : ℚ, (p:ℝ)^e = a

/-- Rational powers of distinct primes at a common exponent. This is the
separate Alaoglu–Erdős rational prime-powers conjecture. -/
def H2 : Prop := ∀ (p q : ℕ) (x : ℝ), p.Prime → q.Prime → p ≠ q →
  (∃ r : ℚ, (p:ℝ)^x = r) → (∃ r : ℚ, (q:ℝ)^x = r) → ∃ z : ℤ, x = z

theorem main : H1 → H2 →
    type_of% @ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture := by
  intro coord rational m n h
  have hm := h.2.1.1
  have hmn := h.1
  obtain ⟨e,he,both⟩ := common h
  have step := coord m n e hm hmn he both
  obtain ⟨p,hp⟩ : ∃ p, m.factorization p < n.factorization p := by
    by_contra! hle
    have d := (Nat.factorization_le_iff_dvd (by omega : n ≠ 0) (by omega : m ≠ 0)).mp hle
    exact hmn.not_ge (Nat.le_of_dvd (by omega) d)
  have prime : p.Prime := by
    by_contra no
    simpa [Nat.factorization_eq_zero_of_not_prime _ no] using hp
  obtain ⟨neighbor,he1,rat⟩ := step p prime hp.ne
  refine ⟨p,prime,Nat.eq_of_factorization_eq (by omega) (mul_ne_zero prime.ne_zero (by omega)) ?_⟩
  intro q
  rw [Nat.factorization_mul prime.ne_zero (by omega), Finsupp.add_apply]
  by_cases same : q = p
  · subst q
    rw [prime.factorization_self]
    omega
  have zero : p.factorization q = 0 := by
    by_contra nonzero
    exact same (prime.eq_of_factorization_pos nonzero).symm
  rw [zero,zero_add]
  by_contra change
  have qprime : q.Prime := by
    by_contra no
    exact change (by simp [Nat.factorization_eq_zero_of_not_prime _ no])
  obtain ⟨z,hz⟩ := rational p q e prime qprime (Ne.symm same) rat (step q qprime (Ne.symm change)).2.2
  have zpos : 0 < z := by exact_mod_cast (show (0:ℝ) < z by linarith)
  have zone : z < 1 := by exact_mod_cast (show (z:ℝ) < 1 by linarith)
  omega

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1
