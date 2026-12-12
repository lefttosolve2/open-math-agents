import OMAStatements.S_oeis_a256132
import Mathlib

/-!
Legendre–Gauss three squares, sufficiency. The squarefree reduction, auxiliary primes, and Minkowski argument are from Kenta Kitamura, KitaKen1/lean-eval-conway-schneeberger-fifteen, Submission/ConwayFifteen.lean at commit 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c. Copyright 2026 Kenta Kitamura. Used under the Apache License, Version 2.0. The source project includes benchmark scaffolding copyright 2026 Lean FRO, LLC under the same license. This extraction uses only the proof and adds the natural-number and zero cases.
-/
open Matrix
namespace ThreeSquares

def q3 (n : ℤ) : Prop := ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n

theorem q3.q85 {n : ℤ} (k : ℤ) (h : q3 n) :
    q3 (k ^ 2 * n) := by
  obtain ⟨x, y, z, hxyz⟩ := h
  exact ⟨k * x, k * y, k * z, by linear_combination (k ^ 2) * hxyz⟩

private lemma q45 {k : ℕ} (hk : ¬ 2 ∣ k) : k ^ 2 % 8 = 1 := by
  obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, j * (j + 1) = 2 * t := (Nat.even_mul_succ_self j).exists_two_nsmul _
  have : k ^ 2 = 8 * t + 1 := by subst hj; ring_nf; nlinarith [ht]
  omega

theorem q26
    (core : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) →
      q3 (m : ℤ)) :
    ∀ n : ℕ, 0 < n → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      q3 (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn hform
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm : q3 (m : ℤ) :=
        IH m (by omega) (by omega)
          (fun a b hab => hform (a + 1) b (by rw [hab]; ring))
      obtain ⟨x, y, z, hxyz⟩ := hm
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; linear_combination (4 : ℤ) * hxyz⟩
    · by_cases h8 : n % 8 = 7
      · exact absurd (by omega : n = 4 ^ 0 * (8 * (n / 8) + 7))
          (hform 0 (n / 8))
      · -- strip the square part
        obtain ⟨m, k, hmk, hsf⟩ := Nat.sq_mul_squarefree n
        have hk2 : ¬ 2 ∣ k := by
          intro ⟨j, hj⟩
          exact h4 ⟨j ^ 2 * m, by subst hj; rw [← hmk]; ring⟩
        have q110 : k ^ 2 % 8 = 1 := q45 hk2
        have q143 : m % 8 = n % 8 := by
          have h1 : n % 8 = k ^ 2 % 8 * (m % 8) % 8 := by
            rw [← Nat.mul_mod, hmk]
          rw [q110, one_mul] at h1
          omega
        have q116 : q3 (m : ℤ) := by
          refine core m hsf ?_
          have q142 : ¬ n % 4 = 0 := fun hc => h4 (Nat.dvd_of_mod_eq_zero hc)
          omega
        have := q116.q85 (k : ℤ)
        rwa [show ((k : ℤ)) ^ 2 * (m : ℤ) = ((n : ℕ) : ℤ) by
          rw [← hmk]; push_cast; ring] at this
end ThreeSquares
namespace Dirichlet

open Finset Function

end Dirichlet

namespace Ankeny

def q37 (m c b t x y z : ℤ) : ℤ := t * (c * x + b * y) + m * z

def q4 (c b h' x y : ℤ) : ℤ := c * x ^ 2 + 2 * b * x * y + h' * y ^ 2

def q9 (m c b h' t x y z : ℤ) : ℤ :=
  q37 m c b t x y z ^ 2 + q4 c b h' x y

theorem q8 {m c b h' : ℤ} (hch : c * h' = b ^ 2 + m) (x y : ℤ) :
    c * q4 c b h' x y = (c * x + b * y) ^ 2 + m * y ^ 2 := by
  unfold q4
  linear_combination y ^ 2 * hch

theorem q34 {m c b h' : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) (x y : ℤ) : 0 ≤ q4 c b h' x y := by
  have h := q8 hch x y
  nlinarith [sq_nonneg (c * x + b * y), sq_nonneg y]

theorem q51 {m c b h' : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < q4 c b h' x y := by
  have h := q8 hch x y
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      rcases hxy with h' | h'
      · exact h'
      · exact absurd rfl h'
    have hcx : c * x ≠ 0 := mul_ne_zero hc.ne' hx
    have h2 : 0 < (c * x) ^ 2 := by
      rcases lt_or_gt_of_ne hcx with h' | h' <;> nlinarith
    nlinarith [h]
  · have hy2 : 0 < y ^ 2 := by
      rcases lt_or_gt_of_ne hy with h' | h' <;> nlinarith
    nlinarith [h, sq_nonneg (c * x + b * y), mul_pos hm hy2]

theorem q62 {m c b h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < q9 m c b h' t x y z := by
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : q9 m c b h' t 0 0 z = (m * z) ^ 2 := by
      unfold q9 q37 q4
      ring
    rw [hQ]
    have hmz : m * z ≠ 0 := mul_ne_zero hm.ne' hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have q121 : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 := q51 hc hm hch q121
    have h2 := sq_nonneg (q37 m c b t x y z)
    unfold q9
    linarith

theorem q47 {m c b h' t : ℤ} (hch : c * h' = b ^ 2 + m)
    (hmt : m ∣ c * t ^ 2 + 1) (hcm : IsCoprime c m) (x y z : ℤ) :
    m ∣ q9 m c b h' t x y z := by
  obtain ⟨k, hk⟩ := hmt
  have q70 : m ∣ c * q9 m c b h' t x y z := by
    refine ⟨k * (c * x + b * y) ^ 2 + 2 * c * t * (c * x + b * y) * z
      + c * m * z ^ 2 + y ^ 2, ?_⟩
    unfold q9 q37 q4
    linear_combination ((c * x + b * y) ^ 2) * hk + y ^ 2 * hch
  exact hcm.symm.dvd_of_dvd_mul_left q70

theorem q10 {m v : ℤ} (hm : 0 < m) (hv : m ∣ v)
    (h0 : 0 < v) (h2 : v < 2 * m) : v = m := by
  obtain ⟨k, rfl⟩ := hv
  have h1 : 1 ≤ k := by nlinarith
  have hk2 : k < 2 := by nlinarith
  have hk : k = 1 := by omega
  rw [hk, mul_one]

theorem q56 {m c b h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) (hmt : m ∣ c * t ^ 2 + 1) (hcm : IsCoprime c m)
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : q9 m c b h' t x y z < 2 * m) :
    q9 m c b h' t x y z = m :=
  q10 hm (q47 hch hmt hcm x y z)
    (q62 hc hm hch hne) hlt

theorem q1 {p m : ℕ} [hp : Fact p.Prime]
    (hns : ¬ IsSquare (-(m : ZMod p))) :
    ∀ N a b : ℕ, N = a ^ 2 + m * b ^ 2 → N ≠ 0 → Even (N.factorization p) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro a b hN hN0
    by_cases hpN : p ∣ N
    · have hpb : p ∣ b := by
        by_contra hpb
        apply hns
        have hb0 : (b : ZMod p) ≠ 0 := fun hb0 =>
          hpb ((CharP.cast_eq_zero_iff (ZMod p) p b).mp hb0)
        have q48 : ((a : ZMod p)) ^ 2 + (m : ZMod p) * ((b : ZMod p)) ^ 2 = 0 := by
          have h1 : ((N : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff _ p N).mpr hpN
          rw [hN] at h1
          push_cast at h1
          exact h1
        refine ⟨(a : ZMod p) * ((b : ZMod p))⁻¹, ?_⟩
        field_simp
        linear_combination -q48
      have hpa : p ∣ a := by
        have hmb : p ∣ m * b ^ 2 := Dvd.dvd.mul_left (dvd_pow hpb two_ne_zero) m
        have ha2 : p ∣ a ^ 2 := by
          have q64 := Nat.dvd_sub hpN hmb
          have heq : N - m * b ^ 2 = a ^ 2 := by omega
          rwa [heq] at q64
        exact hp.out.dvd_of_dvd_pow ha2
      obtain ⟨a', rfl⟩ := hpa
      obtain ⟨b', rfl⟩ := hpb
      have q59 : N = p ^ 2 * (a' ^ 2 + m * b' ^ 2) := by rw [hN]; ring
      have q100 : a' ^ 2 + m * b' ^ 2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at q59
        exact hN0 q59
      have q146 : 2 ≤ p := hp.out.two_le
      have hlt : a' ^ 2 + m * b' ^ 2 < N := by
        have h1 : 0 < a' ^ 2 + m * b' ^ 2 := Nat.pos_of_ne_zero q100
        have hp4 : 4 ≤ p ^ 2 := by nlinarith
        nlinarith [q59, h1, hp4]
      have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.out.pos.ne'
      have q123 : N.factorization p
          = 2 + (a' ^ 2 + m * b' ^ 2).factorization p := by
        rw [q59, Nat.factorization_mul hp2 q100, Finsupp.add_apply, hp.out.factorization_pow, Finsupp.single_eq_same]
      rw [q123]
      exact Even.add ⟨1, rfl⟩ (IH _ hlt a' b' rfl q100)
    · rw [Nat.factorization_eq_zero_of_not_dvd hpN]
      exact Even.zero

theorem q11
    {m : ℕ} (hm : 0 < m) (hsf : Squarefree m)
    {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    {δ c b h' t : ℤ} (hδ : δ = 1 ∨ δ = 2) (hcδ : c = δ * q)
    (hch : c * h' = b ^ 2 + (m : ℤ))
    (hmt : (m : ℤ) ∣ c * t ^ 2 + 1)
    (hcm : IsCoprime c (m : ℤ))
    (hC1 : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → IsSquare ((-c : ℤ) : ZMod p))
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : q9 (m : ℤ) c b h' t x y z < 2 * m) :
    ThreeSquares.q3 (m : ℤ) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  have hc : 0 < c := by
    rcases hδ with h1 | h1 <;> rw [hcδ, h1] <;> linarith
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hQm := q56 hc hmZ hch hmt hcm hne hlt
  have q71 := q8 hch x y
  have hv0 : 0 ≤ q4 c b h' x y := q34 hc hmZ hch x y
  set v : ℤ := q4 c b h' x y with hvd
  set R₁ : ℤ := q37 (m : ℤ) c b t x y z with hRd
  have hv : R₁ ^ 2 + v = (m : ℤ) := by rw [hRd, hvd]; exact hQm
  have hVv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  have q141 : ∃ X Y : ℕ, v.toNat = X ^ 2 + Y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro p hpmem hp43
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    haveI : Fact p.Prime := ⟨hpp⟩
    have hpV : p ∣ v.toNat := Nat.dvd_of_mem_primeFactors hpmem
    have hV0 : v.toNat ≠ 0 := (Nat.mem_primeFactors.mp hpmem).2.2
    have hp2 : p ≠ 2 := by omega
    have hpq : p ≠ q := by intro h; rw [h] at hp43; omega
    have q68 : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have q90 : ((p : ℕ) : ℤ) ∣ v := by
      have h := Int.natCast_dvd_natCast.mpr hpV
      rwa [hVv] at h
    have hpc : ¬ ((p : ℕ) : ℤ) ∣ c := by
      rw [hcδ]
      intro q70
      rcases q68.dvd_mul.mp q70 with hdδ | hdq
      · rcases hδ with h1 | h1 <;> rw [h1] at hdδ
        · exact q68.not_unit (isUnit_of_dvd_one hdδ)
        · have h2' : p ∣ 2 := by exact_mod_cast hdδ
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2')
      · have hq' : p ∣ q := by exact_mod_cast hdq
        exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    have q147 : ((c : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
    by_cases hpm : p ∣ m
    · -- impossible branch
      exfalso
      have q108 : ((p : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        refine q68.dvd_of_dvd_pow (n := 2) ?_
        have hRe : R₁ ^ 2 = (m : ℤ) - v := by rw [← hv]; ring
        rw [hRe]
        exact dvd_sub q108 q90
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + b * y) := by
        refine q68.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + b * y) ^ 2 = c * v - (m : ℤ) * y ^ 2 := by
          rw [hvd, q71]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left q90 c) (Dvd.dvd.mul_right q108 (y ^ 2))
      obtain ⟨m₁, hm₁⟩ := hpm
      have q131 : ¬ p ∣ m₁ := by
        rintro ⟨k, hk⟩
        have hu := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hm₁, hk]; ring⟩)
        have q151 := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have q80 : (m : ℤ) = ((p : ℕ) : ℤ) * ((m₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm₁
      have q130 : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have q82 : (c - y ^ 2) * ((m₁ : ℕ) : ℤ)
          = ((p : ℕ) : ℤ) * (c * R' ^ 2 + A' ^ 2) := by
        refine mul_left_cancel₀ q130 ?_
        linear_combination (-c) * hv + q71 + (c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + ((c * x + b * y) + ((p : ℕ) : ℤ) * A') * hA'
          + (-(c - y ^ 2)) * q80
      have q113 : ((p : ℕ) : ℤ) ∣ (c - y ^ 2) := by
        rcases q68.dvd_mul.mp ⟨c * R' ^ 2 + A' ^ 2, q82⟩ with h | h
        · exact h
        · exact absurd (Int.natCast_dvd_natCast.mp h) q131
      have q125 : IsSquare ((c : ℤ) : ZMod p) := by
        have h0 : ((c - y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr q113
        push_cast at h0
        exact ⟨((y : ℤ) : ZMod p), by linear_combination h0⟩
      have q104 : IsSquare ((-c : ℤ) : ZMod p) := hC1 p hpp ⟨m₁, hm₁⟩ hp2
      have q65 : IsSquare (-1 : ZMod p) := by
        have q50 := q104.mul q125.inv
        have he : ((-c : ℤ) : ZMod p) * ((c : ℤ) : ZMod p)⁻¹ = -1 := by
          push_cast
          field_simp
        rwa [he] at q50
      rw [ZMod.exists_sq_eq_neg_one_iff] at q65
      exact q65 hp43
    · -- descent branch
      have q149 : ((m : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        exact hpm ((CharP.cast_eq_zero_iff (ZMod p) p m).mp h0)
      have q133 : ¬ IsSquare (-((m : ℕ)) : ZMod p) := by
        intro hsq
        have q87 : IsSquare ((m : ℕ) : ZMod p) := by
          have q122 : ((v : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr q90
          have q23 := congrArg (fun w : ℤ => (w : ZMod p)) hv
          push_cast at q23
          rw [q122] at q23  -- placeholder; fixed below if needed
          exact ⟨((R₁ : ℤ) : ZMod p), by linear_combination -q23⟩
        have q78 : IsSquare (-1 : ZMod p) := by
          have q50 := hsq.mul q87.inv
          have he : (-((m : ℕ)) : ZMod p) * ((m : ℕ) : ZMod p)⁻¹ = -1 := by
            field_simp
          rwa [he] at q50
        rw [ZMod.exists_sq_eq_neg_one_iff] at q78
        exact q78 hp43
      -- ℕ-side equation `c·v = A² + m·y²`
      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have q140 : c.natAbs * v.toNat
          = (c * x + b * y).natAbs ^ 2 + m * y.natAbs ^ 2 := by
        have q23 : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + b * y).natAbs ^ 2 + m * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_nonneg hc.le, sq_abs, sq_abs, hVv]
          linarith [q71]
        exact_mod_cast q23
      have q73 : c.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        exact hc.ne' h0
      have q91 : c.natAbs * v.toNat ≠ 0 := Nat.mul_ne_zero q73 hV0
      have q69 := q1 q133
        (c.natAbs * v.toNat) (c * x + b * y).natAbs y.natAbs q140 q91
      have q92 : ¬ p ∣ c.natAbs := by
        intro q70
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr q70))
      rw [Nat.factorization_mul q73 hV0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd q92, zero_add] at q69
      first
      | simpa only [Nat.factorization_def _ hpp] using q69
      | simpa only [Nat.padicValNat_def, Nat.factorization_def _ hpp] using q69
  obtain ⟨X, Y, hXY⟩ := q141
  refine ⟨R₁, X, Y, ?_⟩
  have q124 : v = (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 := by
    rw [← hVv]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hXY
  linarith [hv, q124]

theorem q6 (m₀ : ℕ) (hm₀ : 0 < m₀) (hodd : ¬ 2 ∣ m₀)
    (δ : ℕ) (hδ : δ = 1 ∨ δ = 2) (r : ℕ) (hr : r = 1 ∨ r = 5) (N₀ : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N₀ < q ∧ q % 8 = r ∧ (m₀ : ℤ) ∣ (δ : ℤ) * q + 1 := by
  haveI : NeZero m₀ := ⟨hm₀.ne'⟩
  haveI : NeZero (8 * m₀) := ⟨by positivity⟩
  have h8m : Nat.Coprime 8 m₀ := by
    have h2 : Nat.Coprime 2 m₀ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h8 := h2.pow_left 3
    norm_num at h8
    exact h8
  have hδu : IsUnit ((δ : ℕ) : ZMod m₀) := by
    rcases hδ with h1 | h1 <;> subst h1
    · simp
    · rw [Nat.cast_ofNat]
      refine (ZMod.isUnit_iff_coprime 2 m₀).mpr ?_
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
  have hru : IsUnit ((r : ℕ) : ZMod 8) := by
    rcases hr with h1 | h1 <;> subst h1
    · simp
    · exact ⟨⟨5, 5, by decide, by decide⟩, by rfl⟩
  set w : ZMod m₀ := -(((δ : ℕ) : ZMod m₀))⁻¹ with hw
  have hwu : IsUnit w := by
    rw [hw]
    have q50 : (-((((δ : ℕ) : ZMod m₀)))⁻¹) * (-(((δ : ℕ) : ZMod m₀))) = 1 := by
      rw [neg_mul_neg, mul_comm]
      exact ZMod.mul_inv_of_unit _ hδu
    exact ⟨⟨_, _, q50, by rwa [mul_comm] at q50⟩, rfl⟩
  set e2 := ZMod.chineseRemainder h8m with he2
  set α : ZMod (8 * m₀) := e2.symm (((r : ℕ) : ZMod 8), w) with hα
  have hunitα : IsUnit α := by
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hru, hwu⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα N₀
  have q66 : ((q : ZMod 8), (q : ZMod m₀)) = (((r : ℕ) : ZMod 8), w) := by
    have h1 : e2 ((q : ℕ) : ZMod (8 * m₀)) = (((r : ℕ) : ZMod 8), w) := by
      rw [hqeq, hα, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hq8 : q % 8 = r := by
    have h1 : (q : ZMod 8) = ((r : ℕ) : ZMod 8) := (Prod.mk.injEq _ _ _ _).mp q66 |>.1
    have h2 : q % 8 = r % 8 := (ZMod.natCast_eq_natCast_iff' q r 8).mp h1
    rcases hr with h3 | h3 <;> omega
  have q128 : (m₀ : ℤ) ∣ (δ : ℤ) * q + 1 := by
    have h1 : (q : ZMod m₀) = w := (Prod.mk.injEq _ _ _ _).mp q66 |>.2
    have h2 : (((δ : ℤ) * q + 1 : ℤ) : ZMod m₀) = 0 := by
      push_cast
      rw [h1, hw]
      have := ZMod.mul_inv_of_unit _ hδu
      ring_nf
      ring_nf at this
      linear_combination -this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₀).mp h2
  exact ⟨q, hqp, hqgt, hq8, q128⟩

open scoped NumberTheorySymbols in

theorem q25 {m : ℕ} (hm2 : m % 2 = 1)
    {δ q : ℕ} (hq4 : q % 4 = 1) (q7 : q % 2 = 1)
    (hδcase : (δ = 1 ∧ m % 4 = 1) ∨ (δ = 2 ∧ m % 8 = 3))
    (hres : (m : ℤ) ∣ (δ : ℤ) * q + 1) :
    J((-(m : ℤ)) | q) = 1 := by
  have q28 : Odd m := Nat.odd_iff.mpr hm2
  have q49 : Odd q := Nat.odd_iff.mpr q7
  have h1 : J((-(m : ℤ)) | q) = J((-1 : ℤ) | q) * J(((m : ℕ) : ℤ) | q) := by
    rw [← jacobiSym.mul_left]
    congr 1
    ring
  have h2 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one q49, ZMod.χ₄_nat_eq_if_mod_four]
    simp [q7, hq4]
  have h3 : J(((m : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 q28).symm
  have hδm : Int.gcd ((δ : ℕ) : ℤ) m = 1 := by
    rcases hδcase with ⟨h6, _⟩ | ⟨h6, _⟩ <;> subst h6
    · simp
    · have q97 : Nat.Coprime 2 m :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa [Int.gcd] using q97
  have h4 : J(((δ : ℕ) : ℤ) | m) * J(((q : ℕ) : ℤ) | m) = J((-1 : ℤ) | m) := by
    rw [← jacobiSym.mul_left]
    refine jacobiSym.mod_left' ?_
    have q53 : (((δ : ℕ) : ℤ) * ((q : ℕ) : ℤ)) ≡ (-1 : ℤ) [ZMOD (m : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((δ : ℕ) : ℤ) * ((q : ℕ) : ℤ)) - (-1) = (δ : ℤ) * q + 1 by ring]
        exact hres))
    exact q53
  have hsq := jacobiSym.sq_one hδm
  have h5 : J(((q : ℕ) : ℤ) | m)
      = J(((δ : ℕ) : ℤ) | m) * J((-1 : ℤ) | m) := by
    calc J(((q : ℕ) : ℤ) | m)
        = J(((δ : ℕ) : ℤ) | m) ^ 2 * J(((q : ℕ) : ℤ) | m) := by rw [hsq, one_mul]
      _ = J(((δ : ℕ) : ℤ) | m)
          * (J(((δ : ℕ) : ℤ) | m) * J(((q : ℕ) : ℤ) | m)) := by ring
      _ = J(((δ : ℕ) : ℤ) | m) * J((-1 : ℤ) | m) := by rw [h4]
  rcases hδcase with ⟨h6, hm4⟩ | ⟨h6, hm8⟩ <;> subst h6
  · have e1 : J(((1 : ℕ) : ℤ) | m) = 1 := by
      norm_num [jacobiSym.one_left]
    have e2 : J((-1 : ℤ) | m) = 1 := by
      rw [jacobiSym.at_neg_one q28, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm2, hm4]
    rw [h1, h2, h3, h5, e1, e2]
    norm_num
  · have hm4 : m % 4 = 3 := by omega
    have e1 : J(((2 : ℕ) : ℤ) | m) = -1 := by
      rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) by norm_num,
        jacobiSym.at_two q28, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hm2, hm8]
    have e2 : J((-1 : ℤ) | m) = -1 := by
      rw [jacobiSym.at_neg_one q28, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm2, hm4]
    rw [h1, h2, h3, h5, e1, e2]
    norm_num

open scoped NumberTheorySymbols in

theorem q22 {m₀ : ℕ} (hm₀2 : m₀ % 2 = 1)
    {q : ℕ} (q7 : q % 2 = 1) (hq4 : q % 4 = 1)
    (q72 : (m₀ % 4 = 1 ∧ q % 8 = 1) ∨ (m₀ % 4 = 3 ∧ q % 8 = 5))
    (hres : (m₀ : ℤ) ∣ (q : ℤ) + 1) :
    J((-((2 * m₀ : ℕ) : ℤ)) | q) = 1 := by
  have q28 : Odd m₀ := Nat.odd_iff.mpr hm₀2
  have q49 : Odd q := Nat.odd_iff.mpr q7
  have h1 : J((-((2 * m₀ : ℕ) : ℤ)) | q)
      = J((-1 : ℤ) | q) * (J((2 : ℤ) | q) * J(((m₀ : ℕ) : ℤ) | q)) := by
    rw [← jacobiSym.mul_left, ← jacobiSym.mul_left]
    congr 1
    push_cast
    ring
  have h2 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one q49, ZMod.χ₄_nat_eq_if_mod_four]
    simp [q7, hq4]
  have h3 : J(((m₀ : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m₀) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 q28).symm
  have h4 : J(((q : ℕ) : ℤ) | m₀) = J((-1 : ℤ) | m₀) := by
    refine jacobiSym.mod_left' ?_
    have q53 : (((q : ℕ) : ℤ)) ≡ (-1 : ℤ) [ZMOD (m₀ : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((q : ℕ) : ℤ)) - (-1) = (q : ℤ) + 1 by ring]
        exact hres))
    exact q53
  rcases q72 with ⟨hm4, hq8⟩ | ⟨hm4, hq8⟩
  · have e1 : J((2 : ℤ) | q) = 1 := by
      rw [jacobiSym.at_two q49, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [q7, hq8]
    have e2 : J((-1 : ℤ) | m₀) = 1 := by
      rw [jacobiSym.at_neg_one q28, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2, hm4]
    rw [h1, h2, h3, h4, e1, e2]
    norm_num
  · have e1 : J((2 : ℤ) | q) = -1 := by
      rw [jacobiSym.at_two q49, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [q7, hq8]
    have e2 : J((-1 : ℤ) | m₀) = -1 := by
      rw [jacobiSym.at_neg_one q28, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2, hm4]
    rw [h1, h2, h3, h4, e1, e2]
    norm_num

theorem q29 {m q : ℕ} [Fact q.Prime] (q7 : q % 2 = 1)
    {δ : ℕ} (hδ : δ = 1 ∨ δ = 2) (hmδ : δ = 2 → m % 2 = 1)
    (hsq : IsSquare (-((m : ℕ) : ZMod q))) :
    ∃ b h' : ℤ, ((δ : ℤ) * q) * h' = b ^ 2 + (m : ℤ) := by
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + m := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    linear_combination -hr
  rcases hδ with h1 | h1 <;> subst h1
  · obtain ⟨h', hh'⟩ := hb₀
    refine ⟨(r.val : ℤ), h', ?_⟩
    push_cast
    linarith [hh']
  · have hm2 := hmδ rfl
    set b : ℤ := if 2 ∣ (r.val : ℤ) then (r.val : ℤ) + q else (r.val : ℤ) with hb
    have hqb : (q : ℤ) ∣ b ^ 2 + m := by
      rw [hb]
      split_ifs with h
      · have q135 : ((r.val : ℤ) + q) ^ 2 + m
            = ((r.val : ℤ) ^ 2 + m) + (q : ℤ) * (2 * r.val + q) := by ring
        rw [q135]
        exact dvd_add hb₀ (Dvd.intro _ rfl)
      · exact hb₀
    have q144 : ¬ (2 : ℤ) ∣ b := by
      rw [hb]
      split_ifs with h
      · intro h2
        omega
      · exact h
    have h2b : (2 : ℤ) ∣ b ^ 2 + m := by
      obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨(b - 1) / 2, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j, (m : ℤ) = 2 * j + 1 := ⟨((m : ℤ) - 1) / 2, by omega⟩
      exact ⟨2 * k ^ 2 + 2 * k + j + 1, by rw [hk, hj]; ring⟩
    have q97 : IsCoprime (2 : ℤ) (q : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hc : Nat.Coprime 2 q :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa [Int.gcd] using hc
    obtain ⟨h', hh'⟩ := q97.mul_dvd h2b hqb
    refine ⟨b, h', ?_⟩
    push_cast
    linarith [hh']

theorem q20 {m : ℕ} (hm : 0 < m)
    (q79 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ (q : ℕ) (δ c b h' t : ℤ),
      q.Prime ∧ q % 4 = 1 ∧ (δ = 1 ∨ δ = 2) ∧ c = δ * q ∧
      c * h' = b ^ 2 + (m : ℤ) ∧ ((m : ℤ) ∣ c * t ^ 2 + 1) ∧
      IsCoprime c (m : ℤ) ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → IsSquare ((-c : ℤ) : ZMod p)) := by
  by_cases hpar : m % 2 = 1
  · -- odd case
    set δN : ℕ := if m % 8 = 3 then 2 else 1 with hδN
    have hδN12 : δN = 1 ∨ δN = 2 := by rw [hδN]; split_ifs <;> simp
    obtain ⟨q, hqp, hqgt, hq8, hres⟩ :=
      q6 m hm (by omega) δN hδN12 1 (Or.inl rfl) m
    haveI : Fact q.Prime := ⟨hqp⟩
    have hq4 : q % 4 = 1 := by omega
    have q7 : q % 2 = 1 := by omega
    have hδcase : (δN = 1 ∧ m % 4 = 1) ∨ (δN = 2 ∧ m % 8 = 3) := by
      rw [hδN]
      split_ifs with h
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl ⟨rfl, by omega⟩
    have hJ := q25 hpar hq4 q7 hδcase hres
    have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
      have hs := ZMod.isSquare_of_jacobiSym_eq_one hJ
      push_cast at hs
      exact hs
    obtain ⟨b, h', hch⟩ := q29 q7 hδN12 (fun _ => hpar) hsq
    have hqm : Nat.Coprime q m := by
      have hd1 : (Nat.gcd q m : ℤ) ∣ (δN : ℤ) * q + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hres
      have hd2 : (Nat.gcd q m : ℤ) ∣ (δN : ℤ) * q :=
        Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)) _
      have hd3 : (Nat.gcd q m : ℤ) ∣ 1 := by
        have q64 := dvd_sub hd1 hd2
        simpa using q64
      have hd4 : (Nat.gcd q m : ℤ) = 1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      exact_mod_cast hd4
    have hδm : Nat.Coprime δN m := by
      rcases hδN12 with h1 | h1 <;> rw [h1]
      · exact Nat.coprime_one_left m
      · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have hcm : IsCoprime ((δN : ℤ) * q) ((m : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have q23 : ((δN : ℤ) * q) = (((δN * q : ℕ)) : ℤ) := by push_cast; ring
      rw [q23, Int.gcd_natCast_natCast]
      exact Nat.Coprime.mul_left hδm hqm
    refine ⟨q, (δN : ℤ), (δN : ℤ) * q, b, h', 1, hqp, hq4, ?_, rfl, hch, ?_, hcm, ?_⟩
    · rcases hδN12 with h1 | h1
      · exact Or.inl (by rw [h1]; norm_num)
      · exact Or.inr (by rw [h1]; norm_num)
    · rw [one_pow, mul_one]
      exact hres
    · intro p hpp hpm hp2
      have hpd : ((p : ℕ) : ℤ) ∣ (δN : ℤ) * q + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm) hres
      have h0 : (((δN : ℤ) * q + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1, ?_⟩
      push_cast at h0 ⊢
      linear_combination -h0
  · -- even case
    have q94 : (m / 2) % 2 = 1 := by omega
    have q93 : 0 < m / 2 := by omega
    have hm2 : m = 2 * (m / 2) := by omega
    set r : ℕ := if m % 8 = 2 then 1 else 5 with hrdef
    have q89 : r = 1 ∨ r = 5 := by rw [hrdef]; split_ifs <;> simp
    obtain ⟨q, hqp, hqgt, hq8, hres⟩ :=
      q6 (m / 2) q93 (by omega) 1 (Or.inl rfl) r q89 m
    haveI : Fact q.Prime := ⟨hqp⟩
    have hq4 : q % 4 = 1 := by rcases q89 with h | h <;> omega
    have q7 : q % 2 = 1 := by rcases q89 with h | h <;> omega
    have q67 : ((m / 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by
      have q83 := hres
      rw [Nat.cast_one, one_mul] at q83
      exact q83
    have q72 : ((m / 2) % 4 = 1 ∧ q % 8 = 1) ∨ ((m / 2) % 4 = 3 ∧ q % 8 = 5) := by
      rw [hrdef] at hq8
      split_ifs at hq8 with h
      · exact Or.inl ⟨by omega, hq8⟩
      · exact Or.inr ⟨by omega, hq8⟩
    have hJ := q22 q94 q7 hq4 q72 q67
    have hJm : jacobiSym (-(m : ℤ)) q = 1 := by
      have q54 : ((m : ℕ) : ℤ) = ((2 * (m / 2) : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm2
      rw [q54]
      exact hJ
    have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
      have hs := ZMod.isSquare_of_jacobiSym_eq_one hJm
      push_cast at hs
      exact hs
    obtain ⟨b, h', hch⟩ :=
      q29 q7 (Or.inl rfl) (fun h => absurd h (by norm_num)) hsq
    have q84 : (m : ℤ) ∣ (q : ℤ) + 1 := by
      have h2d : (2 : ℤ) ∣ (q : ℤ) + 1 := by omega
      have q117 : IsCoprime (2 : ℤ) ((m / 2 : ℕ) : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one,
          show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      have q50 := q117.mul_dvd h2d q67
      have q54 : ((m : ℕ) : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by
        push_cast
        omega
      rw [q54]
      exact q50
    have hqm : Nat.Coprime q m := by
      have hd1 : (Nat.gcd q m : ℤ) ∣ (q : ℤ) + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) q84
      have hd2 : (Nat.gcd q m : ℤ) ∣ (q : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)
      have hd3 : (Nat.gcd q m : ℤ) ∣ 1 := by
        have q64 := dvd_sub hd1 hd2
        simpa using q64
      have hd4 : (Nat.gcd q m : ℤ) = 1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      exact_mod_cast hd4
    have hcm : IsCoprime ((1 : ℤ) * q) ((m : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, one_mul, Int.gcd_natCast_natCast]
      exact hqm
    refine ⟨q, 1, (1 : ℤ) * q, b, h', 1, hqp, hq4, Or.inl rfl, rfl, ?_, ?_, hcm, ?_⟩
    · have q118 := hch
      rw [Nat.cast_one] at q118
      exact q118
    · rw [one_pow, mul_one, one_mul]
      exact q84
    · intro p hpp hpm hp2
      have q132 : p ∣ m / 2 := by
        rcases (Nat.Prime.dvd_mul hpp).mp (hm2 ▸ hpm) with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h) hp2
        · exact h
      have hpd : ((p : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr q132) q67
      have h0 : (((q : ℤ) + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1, ?_⟩
      push_cast at h0 ⊢
      linear_combination -h0

def q18 : Prop :=
  ∀ m c b h' t : ℤ, 0 < m → 0 < c → c * h' = b ^ 2 + m →
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ q9 m c b h' t x y z < 2 * m

theorem q5 (W3 : q18) :
    ∀ n : ℕ, 0 < n → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      ThreeSquares.q3 (n : ℤ) := by
  refine ThreeSquares.q26 ?_
  intro m hsf q79
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨q, δ, c, b, h', t, hqp, hq4, hδ, hcδ, hch, hmt, hcm, hC1⟩ :=
    q20 hm q79
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
  have hc : 0 < c := by
    rcases hδ with h1 | h1 <;> rw [hcδ, h1] <;> linarith
  obtain ⟨x, y, z, hne, hlt⟩ :=
    W3 ((m : ℕ) : ℤ) c b h' t (by exact_mod_cast hm) hc hch
  exact q11 hm hsf hqp hq4 hδ hcδ hch hmt hcm hC1 hne hlt
end Ankeny

open Matrix
namespace Ankeny


private lemma q31 : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma q44 : 0 < Real.sqrt Real.pi :=
  Real.sqrt_pos.mpr Real.pi_pos

private lemma q30 {m : ℝ} (hm : 0 < m) :
    8 * (m * Real.sqrt m)
      < Real.sqrt (2 * m) ^ 3
        * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) := by
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsπ := q44
  have h2m : Real.sqrt (2 * m) = Real.sqrt 2 * Real.sqrt m :=
    Real.sqrt_mul (by norm_num) m
  have hmm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hππ : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have q126 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have q134 : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
      = 4 / 3 * Real.pi := by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi * hππ
  have q115 : (Real.sqrt 2 * Real.sqrt m) ^ 3
      = 2 * Real.sqrt 2 * (m * Real.sqrt m) := by
    linear_combination (Real.sqrt 2 * Real.sqrt m ^ 3) * h22
      + (2 * Real.sqrt 2 * Real.sqrt m) * hmm
  rw [q31, h2m, q134, q115,
    show 2 * Real.sqrt 2 * (m * Real.sqrt m) * (4 / 3 * Real.pi)
      = 2 * Real.sqrt 2 * (4 / 3 * Real.pi) * (m * Real.sqrt m) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hm hsm)
  nlinarith [hπ3, q126, hs2]

private noncomputable def q24 (m c b t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t * c, t * b, m;
     Real.sqrt c, b / Real.sqrt c, 0;
     0, Real.sqrt (m / c), 0]

private lemma q40 (m c b t : ℝ) (w : Fin 3 → ℝ) :
    (q24 m c b t).mulVec w 0 = t * c * w 0 + t * b * w 1 + m * w 2
    ∧ (q24 m c b t).mulVec w 1
        = Real.sqrt c * w 0 + b / Real.sqrt c * w 1
    ∧ (q24 m c b t).mulVec w 2 = Real.sqrt (m / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [q24, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma q63 {m c b t : ℝ} (hc : 0 < c) :
    (q24 m c b t).det = m * Real.sqrt m := by
  have h1 : Real.sqrt c * Real.sqrt (m / c) = Real.sqrt m := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  rw [q24, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination m * h1

private lemma q46 {m c b h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + m) (w : Fin 3 → ℝ) :
    ((q24 m c b t).mulVec w 0) ^ 2 + ((q24 m c b t).mulVec w 1) ^ 2
      + ((q24 m c b t).mulVec w 2) ^ 2
      = (t * (c * w 0 + b * w 1) + m * w 2) ^ 2
        + (c * w 0 ^ 2 + 2 * b * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := q40 m c b t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set u : ℝ := Real.sqrt (m / c) with hudef
  have q88 : 0 < sc := Real.sqrt_pos.mpr hc
  have q105 : sc ≠ 0 := q88.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hu : u * u * c = m := by
    rw [hudef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ m hc.ne'
  have hbs : b / sc = b * sc / c := by
    rw [div_eq_div_iff q105 hc.ne']
    linear_combination (-b) * hsc
  rw [hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hu + ((c * w 0 + b * w 1) ^ 2) * hsc
    + (-(c * w 1 ^ 2)) * hch

open MeasureTheory in

private theorem q27 {m c b h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + m) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      (t * (c * (n 0 : ℝ) + b * (n 1 : ℝ)) + m * (n 2 : ℝ)) ^ 2
        + (c * (n 0 : ℝ) ^ 2 + 2 * b * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 2 * m := by
  classical
  have q87 : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have h2m : (0 : ℝ) < 2 * m := by linarith
  have q106 : (0 : ℝ) < Real.sqrt (2 * m) := Real.sqrt_pos.mpr h2m
  have q114 : LinearMap.det (Matrix.toLin' (q24 m c b t)) = m * Real.sqrt m := by
    rw [LinearMap.det_toLin']
    exact q63 hc
  have q41 : (0 : ℝ) < m * Real.sqrt m := mul_pos hm q87
  have q96 : LinearMap.det (Matrix.toLin' (q24 m c b t)) ≠ 0 := by
    rw [q114]
    exact q41.ne'
  have q58 : {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m}
      = (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          Metric.ball 0 (Real.sqrt (2 * m)) := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    have q81 : ∀ i : Fin 3,
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) i‖ = |v i| := fun i => rfl
    simp only [q81, Fin.sum_univ_three, sq_abs]
    rw [Real.sqrt_lt_sqrt_iff (by positivity)]
  have q86 : volume {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m}
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * m))) := by
    rw [q58]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet
  have q77 : Convex ℝ {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m} := by
    rw [q58]
    exact Convex.linear_preimage
      (f := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap)
      (convex_ball 0 _)
  set S : Set (Fin 3 → ℝ) :=
    ⇑(Matrix.toLin' (q24 m c b t)) ⁻¹'
      {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m} with hSdef
  have q99 : Convex ℝ S :=
    Convex.linear_preimage q77 (Matrix.toLin' (q24 m c b t))
  have q98 : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [hSdef, Set.mem_preimage, map_neg, Set.mem_setOf_eq, Pi.neg_apply,
      neg_sq] at hx ⊢
    exact hx
  have q119 : volume S
      = ENNReal.ofReal ((m * Real.sqrt m)⁻¹)
        * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * m))) := by
    rw [hSdef, Measure.addHaar_preimage_linearMap volume q96, q114,
      q86, abs_of_pos (inv_pos.mpr q41)]
  have q112 := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have q103 : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have q78 : (Matrix.of ⇑(Pi.basisFun ℝ (Fin 3)))
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [q78, Matrix.det_one]
    simp
  have q74 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3))
        (Real.sqrt (2 * m)))
      = ENNReal.ofReal (Real.sqrt (2 * m) ^ 3
          * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1))) := by
    rw [EuclideanSpace.volume_ball]
    rw [← ENNReal.ofReal_pow q106.le, ← ENNReal.ofReal_mul (by positivity)]
    norm_num [Fintype.card_fin]
  have q111 : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))
      * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [q103, one_mul, q119, q74, ← ENNReal.ofReal_mul (by positivity)]
    have q107 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
      simp
    rw [q107, show ((2 : ENNReal) ^ 3) = ENNReal.ofReal 8 by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have q150 := q30 hm
    rw [lt_inv_mul_iff₀ q41]
    linarith
  haveI : Countable
      ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))).toAddSubgroup :=
    (inferInstance :
      Countable ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      q112 q98 q99 q111
  have q102 : (x : Fin 3 → ℝ)
      ∈ Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3))) := by
    have := x.2
    rwa [Submodule.mem_toAddSubgroup] at this
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp q102
  have q57 : ∀ j, (x : Fin 3 → ℝ) j = (n j : ℝ) := by
    intro j
    rw [← hn]
    simp [Pi.basisFun_apply, Pi.single_apply, zsmul_eq_mul]
  refine ⟨n, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    have q136 : (x : Fin 3 → ℝ) = 0 := by
      funext j
      rw [q57 j]
      fin_cases j <;> simp [h0, h1, h2]
    exact (ZeroMemClass.coe_eq_zero).mp q136
  · have q76 := hxS
    rw [hSdef, Set.mem_preimage, Matrix.toLin'_apply, Set.mem_setOf_eq] at q76
    rw [q46 hm hc hch] at q76
    rw [q57 0, q57 1, q57 2] at q76
    exact q76

theorem q16 : q18 := by
  intro m c b h' t hm hc hch
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have q137 : (c : ℝ) * (h' : ℝ) = (b : ℝ) ^ 2 + (m : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := q27 (t := (t : ℝ)) hmR hcR q137
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have q23 : ((q9 m c b h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < (((2 : ℤ) * m : ℤ) : ℝ) := by
    unfold q9 q37 q4
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast q23

theorem q21 (n : ℕ) (hn : 0 < n)
    (hform : ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) :=
  q5 q16 n hn hform
end Ankeny
theorem q52 (n : ℕ) (h : ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℕ, n = x^2 + y^2 + z^2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0,0,0,by decide⟩
  obtain ⟨x,y,z,he⟩ := Ankeny.q21 n hn h
  refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
  zify [Int.natCast_natAbs, sq_abs]
  exact he.symm


-- Three-square proof above from open-math-agents #4995. The following
-- centre selection, residue arguments, and interval certificates are for Sun's conjecture.
-- Credit: @Iraeeee
namespace SignedPolygonal

/-- Choose a centre just below the square root. The first argument of the
certificate is the square root modulo 72. -/
private lemma q42 (N : ℕ) (hN : 10000 ≤ N) (q55 : ℕ → ℕ → Prop)
    (q75 : ∀ k : Fin 72, ∃ d : Fin 12,
      let s := (k.val+72-d.val)%72
      q55 s ((N%72+5184-s^2)%72)) :
    ∃ s r : ℕ, s^2+r=N ∧ 3*r<s^2 ∧ q55 (s%72) (r%72) := by
  let k := N.sqrt
  have hk : 100 ≤ k := Nat.le_sqrt.mpr hN
  obtain ⟨d,hd⟩ := q75 ⟨k%72,Nat.mod_lt _ (by decide)⟩
  let s := k-d.val
  let r := N-s^2
  have hdk := d.isLt
  have hs : s+d.val=k := by dsimp [s]; omega
  have q109 : 89 ≤ s := by omega
  have hs2 : s^2 ≤ N := (Nat.pow_le_pow_left (show s≤k by omega) 2).trans (Nat.sqrt_le' N)
  have he : s^2+r=N := by dsimp [r]; omega
  have q139 : N < (k+1)^2 := Nat.lt_succ_sqrt' N
  have hk' : k+1 ≤ s+12 := by omega
  have hb := q139.trans_le (Nat.pow_le_pow_left hk' 2)
  have q129 : 3*r < s^2 := by nlinarith only [hb,he,Nat.mul_le_mul_right s q109,q109]
  have q79 : s%72=(k%72+72-d.val)%72 := by omega
  change q55 ((k%72+72-d.val)%72) ((N%72+5184-((k%72+72-d.val)%72)^2)%72) at hd
  rw [← q79] at hd
  have hr' : (s%72)^2%72+r%72 ≡ N [MOD 72] := by
    calc
      _ ≡ (s%72)^2 + r [MOD 72] := (Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)
      _ ≡ s^2+r [MOD 72] := ((Nat.mod_modEq s 72).pow 2).add_right r
      _ = N := he
  have q145 : ((s%72)^2%72+r%72)%72 = N%72 := hr'
  have hs' : (s%72)^2 ≤ 5184 := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.mod_lt s (by decide))) 2
  have q127 : r%72 = (N%72+5184-(s%72)^2)%72 := by omega
  exact ⟨s,r,he,q129,q127 ▸ hd⟩

private lemma q12 {r : ℕ} (h4 : r%4 ≠ 0) (h8 : r%8 ≠ 7) :
    ∀ a b : ℕ, r ≠ 4^a*(8*b+7) := by
  rintro (_|a) b he
  · simp at he; omega
  · rw [pow_succ] at he
    have h : 4 ∣ r := ⟨4^a*(8*b+7), by rw [he]; ring⟩
    omega

private lemma q14 (s a b c : ℤ) (hs : 0 ≤ s)
    (hb : 3*(a^2+b^2+c^2) < s^2) :
    0 < s+a+b+c ∧ 0 < s+a-b-c ∧ 0 < s-a+b-c ∧ 0 < s-a-b+c := by
  have aux (x y z : ℤ) (he : 3*(x^2+y^2+z^2) < s^2) : 0 < s+x+y+z := by
    by_contra! h
    have hle : s ≤ -(x+y+z) := by omega
    have hh := mul_self_le_mul_self hs hle
    nlinarith only [hh,he,sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  exact ⟨aux a b c hb,by simpa [sub_eq_add_neg] using aux a (-b) (-c) (by simpa using hb),
    by simpa [sub_eq_add_neg] using aux (-a) b (-c) (by simpa using hb),
    by simpa [sub_eq_add_neg] using aux (-a) (-b) c (by simpa using hb)⟩

private def q15 (x : ℕ) := x*(3*x-1)/2
private def q0 (x : ℕ) := x*(3*x+1)/2

private lemma q13 (x : ℕ) (b : Bool) :
    (if b then x*(3*x+1) else x*(3*x-1)) % 2 = 0 := by
  have h : (x*(3*x+1))%2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod 3]
    rcases Nat.mod_two_eq_zero_or_one x with he|he <;> rw [he] <;> decide
  cases b
  · by_cases hx : x = 0
    · simp [hx]
    · have hh : x*(3*x-1)+2*x=x*(3*x+1) := by
        rw [show 3*x+1=(3*x-1)+2 by omega,Nat.mul_add]; ring
      simp only [Bool.false_eq_true,if_false]; omega
  · simpa using h

/-- Convert a positive coordinate of the required residue type into an index. -/
private lemma q38 {u : ℤ} (hu : 0 < u) (hr : u%6=5) :
    ∃ x : ℕ, 24*(q15 x : ℤ)+1=u^2 := by
  let x := ((u+1)/6).toNat
  have hx : (x:ℤ)= (u+1)/6 := Int.toNat_of_nonneg (by omega)
  have he : 6*(x:ℤ)-1=u := by omega
  have h0 : 1 ≤ x := by omega
  have ht := q13 x false
  have q95 : 2*q15 x = x*(3*x-1) := by simp only [Bool.false_eq_true,if_false] at ht; dsimp [q15]; omega
  have h' : 2*(q15 x : ℤ)=(x:ℤ)*(3*(x:ℤ)-1) := by
    have hle : 1 ≤ 3*x := by omega
    exact_mod_cast (show (2*q15 x : ℕ) = x*(3*x-1) from q95)
  refine ⟨x,?_⟩
  rw [← he]
  nlinarith only [h']

private lemma q61 {u : ℤ} (hu : 0 < u) (hr : u%6=1) :
    ∃ x : ℕ, 24*(q0 x : ℤ)+1=u^2 := by
  let x := ((u-1)/6).toNat
  have hx : (x:ℤ)= (u-1)/6 := Int.toNat_of_nonneg (by omega)
  have he : 6*(x:ℤ)+1=u := by omega
  have ht := q13 x true
  have q95 : 2*q0 x = x*(3*x+1) := by simp only [if_true] at ht; dsimp [q0]; omega
  have h' : 2*(q0 x : ℤ)=(x:ℤ)*(3*(x:ℤ)+1) := by exact_mod_cast q95
  refine ⟨x,?_⟩
  rw [← he]
  nlinarith only [h']

private lemma q2 (x : ℤ) : x^2%2=x%2 := by
  rw [pow_two,Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one x with h|h <;> rw [h] <;> decide

private lemma q39 (s a b c : ℤ) (hn : (s^2+a^2+b^2+c^2)%2=1) :
    (s+a+b+c)%2=1 ∧ (s+a-b-c)%2=1 ∧ (s-a+b-c)%2=1 ∧ (s-a-b+c)%2=1 := by
  have h1 := q2 s
  have h2 := q2 a
  have h3 := q2 b
  have h4 := q2 c
  omega

private lemma q35 {r a b c : ℕ} (he : r = a^2+b^2+c^2)
    (h3 : r%3=0) (h9 : r%9≠0) : a%3≠0 ∧ b%3≠0 ∧ c%3≠0 := by
  have sq (x : ℕ) : x^2%3 = if x%3=0 then 0 else 1 := by
    rw [Nat.pow_mod]
    have hh := Nat.mod_lt x (by decide : 0<3)
    interval_cases x%3 <;> decide
  have ha := sq a; have hb := sq b; have hc := sq c
  by_contra! H
  have q48 : a%3=0 ∧ b%3=0 ∧ c%3=0 := by
    split_ifs at ha hb hc <;> omega
  obtain ⟨a',rfl⟩ := Nat.dvd_of_mod_eq_zero q48.1
  obtain ⟨b',rfl⟩ := Nat.dvd_of_mod_eq_zero q48.2.1
  obtain ⟨c',rfl⟩ := Nat.dvd_of_mod_eq_zero q48.2.2
  have hh : 9 ∣ r := ⟨a'^2+b'^2+c'^2,by rw [he]; ring⟩
  omega

private lemma q17 (a : ℕ) (h : a%3≠0) :
    ∃ u : ℤ, u^2=(a:ℤ)^2 ∧ u%3=2 := by
  by_cases h2 : (a:ℤ)%3=2
  · exact ⟨a,rfl,h2⟩
  · exact ⟨-(a:ℤ),by ring,by omega⟩

private theorem q33 (three : ∀ r : ℕ, (∀ i j : ℕ, r ≠ 4^i*(8*j+7)) →
    ∃ a b c : ℕ, r=a^2+b^2+c^2) (n : ℕ) (hn : 5000 ≤ n) :
    ∃ w x y z : ℕ, n = q0 w + q15 x + q15 y + q15 z := by
  let N := 6*n+1
  let q55 := fun s r : ℕ => s%3=1 ∧ r%3=0 ∧ r%9≠0 ∧ r%4≠0 ∧ r%8≠7
  have q101 : ∀ i : Fin 12, ∀ k : Fin 72, ∃ d : Fin 12,
      let s := (k.val+72-d.val)%72
      q55 s (((6*i.val+1)%72+5184-s^2)%72) := by decide
  have q120 : N%72 = (6*(n%12)+1)%72 := by dsimp [N]; omega
  have q75 := q101 ⟨n%12,Nat.mod_lt _ (by decide)⟩
  simp only at q75
  rw [← q120] at q75
  obtain ⟨s,r,hs,hr,hg⟩ := q42 N (by dsimp [N]; omega) q55 q75
  change _ ∧ _ ∧ _ ∧ _ ∧ _ at hg
  dsimp [q55] at hg
  obtain ⟨hs3,hr3,hr9,hr4,hr8⟩ := hg
  obtain ⟨a,b,c,habc⟩ := three r (q12 (by omega) (by omega))
  obtain ⟨ha,hb,hc⟩ := q35 habc (by omega) (by omega)
  obtain ⟨u,hu,hu3⟩ := q17 a ha
  obtain ⟨v,hv,hv3⟩ := q17 b hb
  obtain ⟨t,ht,ht3⟩ := q17 c hc
  have q148 : s^2 + (a^2+b^2+c^2) = 6*n+1 := habc ▸ hs
  have hid : (s:ℤ)^2+u^2+v^2+t^2=6*(n:ℤ)+1 := by
    rw [hu,hv,ht]; exact_mod_cast (by omega : s^2+a^2+b^2+c^2=6*n+1)
  have q138 : 3*(u^2+v^2+t^2)<(s:ℤ)^2 := by
    rw [hu,hv,ht]; exact_mod_cast (habc ▸ hr : 3*(a^2+b^2+c^2)<s^2)
  obtain ⟨h0,h1,h2,h3⟩ := q14 s u v t (by positivity) q138
  obtain ⟨o0,o1,o2,o3⟩ := q39 s u v t (by rw [hid]; omega)
  obtain ⟨w,hw⟩ := q61 h0 (by omega)
  obtain ⟨x,hx⟩ := q38 h1 (by omega)
  obtain ⟨y,hy⟩ := q38 h2 (by omega)
  obtain ⟨z,hz⟩ := q38 h3 (by omega)
  refine ⟨w,x,y,z,?_⟩
  have he : (n:ℤ) = q0 w + (q15 x:ℤ) + q15 y + q15 z := by
    linarith only [hw,hx,hy,hz,hid]
  exact_mod_cast he

private def q43 (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => q43 b f k ||| (b <<< f k)

private lemma q19 (b : ℕ) (f : ℕ → ℕ) (k n : ℕ) (h : (q43 b f k).testBit n=true) :
    ∃ i < k, f i ≤ n ∧ b.testBit (n-f i)=true := by
  induction k with
  | zero => simp [q43] at h
  | succ k ih =>
    simp only [q43,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h|⟨hl,hb⟩
    · obtain ⟨i,hi,hle,hh⟩ := ih h
      exact ⟨i,by omega,hle,hh⟩
    · exact ⟨k,by omega,hl,hb⟩

private def q36 (a b c d : ℕ → ℕ) := q43 (q43 (q43 (q43 1 d 72) c 72) b 72) a 72

set_option maxRecDepth 8192 in
private theorem q32 (a b c d : ℕ → ℕ)
    {K : ℕ} (mask : q36 a b c d % (1 <<< K) = (1 <<< K)-1)
    (n : ℕ) (hn : n < K) : ∃ w x y z : ℕ, n=a w+b x+c y+d z := by
  have hm : q36 a b c d % 2^K = 2^K-1 := by simpa [Nat.shiftLeft_eq] using mask
  have hb := congrArg (fun s : ℕ => s.testBit n) hm
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true hn,Bool.true_and] at hb
  obtain ⟨w,_,hw,hr⟩ := q19 _ _ _ _ hb
  obtain ⟨x,_,hx,hr⟩ := q19 _ _ _ _ hr
  obtain ⟨y,_,hy,hr⟩ := q19 _ _ _ _ hr
  obtain ⟨z,_,hz,hr⟩ := q19 _ _ _ _ hr
  let q := n-a w-b x-c y-d z
  have hq : q=0 := by
    by_contra! hh
    have hp : 1 < (2:ℕ)^q := Nat.one_lt_pow (by omega) (by decide)
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow hp).symm.trans hr)
  exact ⟨w,x,y,z,by dsimp [q] at hq; omega⟩

set_option maxRecDepth 8192 in
private theorem q60 (n : ℕ) (hn : n < 5000) :
    ∃ w x y z : ℕ, n=q0 w+q15 x+q15 y+q15 z :=
  q32 q0 q15 q15 q15 (by decide) n hn

end SignedPolygonal

theorem OMA.solution : type_of% @OMA.S_oeis_a256132.main := by
  intro n
  by_cases hn : n < 5000
  · exact SignedPolygonal.q60 n hn
  · exact SignedPolygonal.q33 q52 n (by omega)
