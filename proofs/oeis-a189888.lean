import OMAStatements.S_oeis_a189888
import Mathlib

/-!
OEIS A189888, assuming Dickson's conjecture as stated.

Fix `n ≥ 1`. Take distinct primes `q_k > 12 n` for `0 < k < n`, let `M` be their product and, by
the Chinese remainder theorem, `c` with `q_k ∣ c + 6 k`. The three forms `M x + c`,
`M x + c - 6 n`, `M x + c + 6 n` have no fixed prime divisor: a prime `q_k` divides none of
`c`, `c - 6 n`, `c + 6 n`, and for a prime `p` not dividing `M` one can choose `x` with
`M x + c ≡ t (mod p)` where `t ∈ {1, 2}` is such that `p` divides none of `t`, `t - 6 n`,
`t + 6 n`. Dickson gives `x ≥ 1` with all three values prime; then `P = M x + c` is prime with
`P ± 6 n` prime, while `P + 6 k` is a proper multiple of `q_k` for `0 < k < n`. So the set
defining `A139602 n` is nonempty and `A139602 n > 6 n`.

Hence the values tend to infinity. Given `N`, among the indices `N < k ≤ A139602 (N + 1)` take one
with the least value and, among those, the largest index `m`. Every later index has a larger
value, so `A139602 m` is a term, and it exceeds `N`.
-/

namespace OMA.A189888

open OMA.S_oeis_a189888

noncomputable def q (n k : ℕ) : ℕ := Nat.nth Nat.Prime (k + 12 * n + 1)

lemma q_prime (n k : ℕ) : (q n k).Prime := Nat.prime_nth_prime _

lemma q_gt (n k : ℕ) : 12 * n < q n k := by
  have h1 : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h2 : k + 12 * n + 1 ≤ Nat.nth Nat.Prime (k + 12 * n + 1) := h1.le_apply
  unfold q
  omega

lemma q_inj (n : ℕ) : Function.Injective (q n) := by
  intro a b h
  have h1 := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
  omega

lemma exists_setup (n : ℕ) : ∃ M c : ℕ, 0 < M ∧
    (∀ k, 0 < k → k < n → ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p ∣ c + 6 * k) ∧
    (∀ p : ℕ, p.Prime → p ∣ M → 12 * n < p ∧ ∃ k, 0 < k ∧ k < n ∧ p ∣ c + 6 * k) := by
  have hne : ∀ k ∈ Finset.Ioo 0 n, q n k ≠ 0 := fun k _ => (q_prime n k).ne_zero
  have hco : Set.Pairwise (Finset.Ioo 0 n : Set ℕ) (Function.onFun Nat.Coprime (q n)) := by
    intro a _ b _ hab
    exact (Nat.coprime_primes (q_prime n a) (q_prime n b)).2 (fun h => hab (q_inj n h))
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset (fun k => q n k - 6 * k) (q n)
    (Finset.Ioo 0 n) hne hco
  have hdiv : ∀ k ∈ Finset.Ioo 0 n, q n k ∣ c + 6 * k := by
    intro k hk
    obtain ⟨hk0, hkn⟩ := Finset.mem_Ioo.1 hk
    have h1 : c ≡ q n k - 6 * k [MOD q n k] := hc k hk
    have h2 := q_gt n k
    have h3 : c + 6 * k ≡ q n k - 6 * k + 6 * k [MOD q n k] := Nat.ModEq.add_right _ h1
    rw [Nat.sub_add_cancel (by omega)] at h3
    exact Nat.modEq_zero_iff_dvd.1 (h3.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
  refine ⟨∏ k ∈ Finset.Ioo 0 n, q n k, c, Finset.prod_pos (fun k _ => (q_prime n k).pos), ?_, ?_⟩
  · intro k hk0 hkn
    have hks : k ∈ Finset.Ioo 0 n := Finset.mem_Ioo.2 ⟨hk0, hkn⟩
    exact ⟨q n k, q_prime n k, Finset.dvd_prod_of_mem _ hks, hdiv k hks⟩
  · intro p hp hpM
    obtain ⟨k, hks, hpk⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hpM
    have hpq : p = q n k := (Nat.prime_dvd_prime_iff_eq hp (q_prime n k)).1 hpk
    obtain ⟨hk0, hkn⟩ := Finset.mem_Ioo.1 hks
    subst hpq
    exact ⟨q_gt n k, k, hk0, hkn, hdiv k hks⟩

lemma exists_t (p n : ℕ) (hp : p.Prime) :
    ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ ¬ (p : ℤ) ∣ t - 6 * n ∧ ¬ (p : ℤ) ∣ t + 6 * n := by
  have h1 : ¬ (p : ℤ) ∣ 1 := fun h => hp.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h))
  by_cases hA : (p : ℤ) ∣ 6 * n - 1 ∨ (p : ℤ) ∣ 6 * n + 1
  · have hp2 : p ≠ 2 := by
      rintro rfl
      rcases hA with h | h <;> (push_cast at h; omega)
    have hp3 : p ≠ 3 := by
      rintro rfl
      rcases hA with h | h <;> (push_cast at h; omega)
    have h2 : ¬ (p : ℤ) ∣ 2 := fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast h))
    have h3 : ¬ (p : ℤ) ∣ 3 := fun h =>
      hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (by exact_mod_cast h))
    refine ⟨2, h2, ?_, ?_⟩
    · intro h
      rcases hA with h' | h'
      · have h4 := dvd_add h h'
        have e : (2 - 6 * (n : ℤ)) + (6 * n - 1) = 1 := by ring
        rw [e] at h4
        exact h1 h4
      · have h4 := dvd_add h h'
        have e : (2 - 6 * (n : ℤ)) + (6 * n + 1) = 3 := by ring
        rw [e] at h4
        exact h3 h4
    · intro h
      rcases hA with h' | h'
      · have h4 := dvd_sub h h'
        have e : (2 + 6 * (n : ℤ)) - (6 * n - 1) = 3 := by ring
        rw [e] at h4
        exact h3 h4
      · have h4 := dvd_sub h h'
        have e : (2 + 6 * (n : ℤ)) - (6 * n + 1) = 1 := by ring
        rw [e] at h4
        exact h1 h4
  · obtain ⟨hA1, hA2⟩ := not_or.1 hA
    refine ⟨1, h1, ?_, ?_⟩
    · intro h
      apply hA1
      have h4 := (dvd_neg (a := (p : ℤ))).2 h
      have e : -(1 - 6 * (n : ℤ)) = 6 * n - 1 := by ring
      rw [e] at h4
      exact h4
    · intro h
      apply hA2
      have e : (1 : ℤ) + 6 * n = 6 * n + 1 := by ring
      rw [e] at h
      exact h

lemma exists_point (hD : Dickson) (n : ℕ) :
    ∃ P : ℕ, P.Prime ∧ (P - 6 * n).Prime ∧ (P + 6 * n).Prime ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ ((P - 6 * k).Prime ∧ (P + 6 * k).Prime) := by
  obtain ⟨M, c, hM, hcomp, hprimes⟩ := exists_setup n
  have hloc : ∀ p : ℕ, p.Prime → ∃ x : ℤ, ∀ i : Fin 3,
      ¬ ((p : ℤ) ∣ (![(M : ℤ), M, M] i) * x + (![(c : ℤ), c - 6 * n, c + 6 * n] i)) := by
    intro p hp
    by_cases hpM : p ∣ M
    · obtain ⟨hbig, k, hk0, hkn, hpk⟩ := hprimes p hp hpM
      have hpk' : (p : ℤ) ∣ (c : ℤ) + 6 * k := by exact_mod_cast hpk
      refine ⟨0, ?_⟩
      intro i
      fin_cases i
      · show ¬ (p : ℤ) ∣ (M : ℤ) * 0 + (c : ℤ)
        intro h
        have h2 := dvd_sub hpk' h
        have e : ((c : ℤ) + 6 * k) - ((M : ℤ) * 0 + c) = ((6 * k : ℕ) : ℤ) := by
          push_cast
          ring
        rw [e] at h2
        have h3 : p ∣ 6 * k := by exact_mod_cast h2
        have h4 := Nat.le_of_dvd (by omega) h3
        omega
      · show ¬ (p : ℤ) ∣ (M : ℤ) * 0 + ((c : ℤ) - 6 * n)
        intro h
        have h2 := dvd_sub hpk' h
        have e : ((c : ℤ) + 6 * k) - ((M : ℤ) * 0 + ((c : ℤ) - 6 * n)) =
            ((6 * k + 6 * n : ℕ) : ℤ) := by
          push_cast
          ring
        rw [e] at h2
        have h3 : p ∣ 6 * k + 6 * n := by exact_mod_cast h2
        have h4 := Nat.le_of_dvd (by omega) h3
        omega
      · show ¬ (p : ℤ) ∣ (M : ℤ) * 0 + ((c : ℤ) + 6 * n)
        intro h
        have h2 := dvd_sub h hpk'
        obtain ⟨d, hd⟩ : ∃ d : ℕ, n = k + d + 1 := ⟨n - k - 1, by omega⟩
        have e : ((M : ℤ) * 0 + ((c : ℤ) + 6 * n)) - ((c : ℤ) + 6 * k) =
            ((6 * d + 6 : ℕ) : ℤ) := by
          rw [hd]
          push_cast
          ring
        rw [e] at h2
        have h3 : p ∣ 6 * d + 6 := by exact_mod_cast h2
        have h4 := Nat.le_of_dvd (by omega) h3
        omega
    · have hcop : Nat.Coprime M p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpM).symm
      obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
      obtain ⟨t, ht0, ht1, ht2⟩ := exists_t p n hp
      have hdm := Nat.div_add_mod (M * m) p
      rw [hm] at hdm
      obtain ⟨d, hd⟩ : ∃ d : ℕ, p * d + 1 = M * m := ⟨M * m / p, hdm⟩
      have hMm : (p : ℤ) ∣ (M : ℤ) * m - 1 := by
        refine ⟨(d : ℤ), ?_⟩
        have h5 := congrArg (Nat.cast : ℕ → ℤ) hd
        push_cast at h5
        linarith
      have key : ∀ h : ℤ,
          (p : ℤ) ∣ ((M : ℤ) * (m * (t - c)) + (c + h)) - (t + h) := by
        intro h
        have e : ((M : ℤ) * (m * (t - c)) + (c + h)) - (t + h) =
            ((M : ℤ) * m - 1) * (t - c) := by ring
        rw [e]
        exact Dvd.dvd.mul_right hMm _
      refine ⟨m * (t - c), ?_⟩
      intro i
      fin_cases i
      · show ¬ (p : ℤ) ∣ (M : ℤ) * (m * (t - c)) + (c : ℤ)
        intro h
        apply ht0
        have h3 := dvd_sub h (key 0)
        have e : ((M : ℤ) * (m * (t - c)) + (c : ℤ)) -
            (((M : ℤ) * (m * (t - c)) + (c + 0)) - (t + 0)) = t := by ring
        rw [e] at h3
        exact h3
      · show ¬ (p : ℤ) ∣ (M : ℤ) * (m * (t - c)) + ((c : ℤ) - 6 * n)
        intro h
        apply ht1
        have h3 := dvd_sub h (key (-(6 * n)))
        have e : ((M : ℤ) * (m * (t - c)) + ((c : ℤ) - 6 * n)) -
            (((M : ℤ) * (m * (t - c)) + (c + -(6 * n))) - (t + -(6 * n))) = t - 6 * n := by ring
        rw [e] at h3
        exact h3
      · show ¬ (p : ℤ) ∣ (M : ℤ) * (m * (t - c)) + ((c : ℤ) + 6 * n)
        intro h
        apply ht2
        have h3 := dvd_sub h (key (6 * n))
        have e : ((M : ℤ) * (m * (t - c)) + ((c : ℤ) + 6 * n)) -
            (((M : ℤ) * (m * (t - c)) + (c + 6 * n)) - (t + 6 * n)) = t + 6 * n := by ring
        rw [e] at h3
        exact h3
  have hpos : ∀ i : Fin 3, 0 < (![(M : ℤ), M, M] i) := by
    intro i
    fin_cases i <;> (show (0 : ℤ) < M; exact_mod_cast hM)
  have hinf := hD 3 ![(M : ℤ), M, M] ![(c : ℤ), c - 6 * n, c + 6 * n] (by norm_num) hpos hloc
  obtain ⟨x, hx0, hx⟩ := hinf.nonempty
  have h0 : ((M : ℤ) * x + (c : ℤ)).toNat.Prime := hx 0
  have h1 : ((M : ℤ) * x + ((c : ℤ) - 6 * n)).toNat.Prime := hx 1
  have h2 : ((M : ℤ) * x + ((c : ℤ) + 6 * n)).toNat.Prime := hx 2
  have e0 : ((M : ℤ) * x + (c : ℤ)).toNat = M * x + c := by
    have e : (M : ℤ) * x + (c : ℤ) = ((M * x + c : ℕ) : ℤ) := by push_cast; ring
    rw [e, Int.toNat_natCast]
  have e1 : ((M : ℤ) * x + ((c : ℤ) - 6 * n)).toNat = M * x + c - 6 * n := by
    have e : (M : ℤ) * x + ((c : ℤ) - 6 * n) = ((M * x + c : ℕ) : ℤ) - ((6 * n : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e, Int.toNat_sub]
  have e2 : ((M : ℤ) * x + ((c : ℤ) + 6 * n)).toNat = M * x + c + 6 * n := by
    have e : (M : ℤ) * x + ((c : ℤ) + 6 * n) = ((M * x + c + 6 * n : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e, Int.toNat_natCast]
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  refine ⟨M * x + c, h0, h1, h2, ?_⟩
  rintro k hk0 hkn ⟨-, hpr⟩
  obtain ⟨p, hp, hpM, hpk⟩ := hcomp k hk0 hkn
  have hdvd : p ∣ M * x + c + 6 * k := by
    rw [Nat.add_assoc]
    exact dvd_add (Dvd.dvd.mul_right hpM x) hpk
  have hpe : p = M * x + c + 6 * k := (Nat.prime_dvd_prime_iff_eq hp hpr).1 hdvd
  have hpM' : p ≤ M := Nat.le_of_dvd hM hpM
  have hMx : M ≤ M * x := Nat.le_mul_of_pos_right M hx0
  omega

lemma A_mem (hD : Dickson) (n : ℕ) : (A139602 n).Prime ∧ (A139602 n - 6 * n).Prime := by
  have hne : {p : ℕ | p.Prime ∧ (p - 6 * n).Prime ∧ (p + 6 * n).Prime ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ ((p - 6 * k).Prime ∧ (p + 6 * k).Prime)}.Nonempty :=
    exists_point hD n
  have h := Nat.sInf_mem hne
  exact ⟨h.1, h.2.1⟩

lemma A_gt (hD : Dickson) (n : ℕ) : 6 * n < A139602 n := by
  have h := (A_mem hD n).2.two_le
  omega

end OMA.A189888

open OMA.S_oeis_a189888 OMA.A189888 in
theorem OMA.solution : type_of% @OMA.S_oeis_a189888.main := by
  intro hD
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨B, hB⟩ : ∃ B, B = A139602 (N + 1) := ⟨_, rfl⟩
  have hB1 : 6 * (N + 1) < B := hB ▸ A_gt hD (N + 1)
  have hN1 : N + 1 ∈ Finset.Ioc N B := Finset.mem_Ioc.2 ⟨by omega, by omega⟩
  obtain ⟨m, hmF, hmin⟩ := Finset.exists_min_image (Finset.Ioc N B)
    (fun k => A139602 k * (B + 1) + (B - k)) ⟨N + 1, hN1⟩
  obtain ⟨hNm, hmB⟩ := Finset.mem_Ioc.1 hmF
  have hAm : A139602 m ≤ B := by
    have h : A139602 m * (B + 1) + (B - m) ≤ A139602 (N + 1) * (B + 1) + (B - (N + 1)) :=
      hmin (N + 1) hN1
    rw [← hB] at h
    by_contra hlt
    have hlt' : B + 1 ≤ A139602 m := Nat.lt_of_not_le hlt
    have h2 : (B + 1) * (B + 1) ≤ A139602 m * (B + 1) := Nat.mul_le_mul_right _ hlt'
    have e : (B + 1) * (B + 1) = B * (B + 1) + (B + 1) := by ring
    omega
  refine ⟨A139602 m, ?_, ?_⟩
  · show ∃ m' : ℕ, 1 ≤ m' ∧ A139602 m' = A139602 m ∧
      ∀ k : ℕ, m' < k → A139602 m' < A139602 k
    refine ⟨m, by omega, rfl, ?_⟩
    intro k hmk
    by_cases hkB : k ≤ B
    · have h : A139602 m * (B + 1) + (B - m) ≤ A139602 k * (B + 1) + (B - k) :=
        hmin k (Finset.mem_Ioc.2 ⟨by omega, hkB⟩)
      by_contra hle
      have hle' : A139602 k ≤ A139602 m := Nat.le_of_not_lt hle
      have h2 : A139602 k * (B + 1) ≤ A139602 m * (B + 1) := Nat.mul_le_mul_right _ hle'
      omega
    · have h := A_gt hD k
      omega
  · have h := A_gt hD m
    omega
