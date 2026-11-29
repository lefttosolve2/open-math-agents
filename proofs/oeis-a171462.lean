import OMAStatements.S_oeis_a171462

namespace GcdArray

open OMA.S_oeis_a171462 Finset ArithmeticFunction

private def diagonal : ArithmeticFunction ℤ :=
  prodPrimeFactors (fun p => 1 - (p : ℤ))

private def phi : ArithmeticFunction ℤ :=
  ⟨fun n => n.totient, by simp⟩

private theorem diagonal_one : diagonal 1 = 1 := by
  simp [diagonal, prodPrimeFactors_apply]

private theorem diagonal_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    diagonal (p^e) = 1 - (p : ℤ) := by
  rw [diagonal, prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow he hp, prod_singleton]

private theorem diagonal_ne_zero {n : ℕ} (hn : 0 < n) : diagonal n ≠ 0 := by
  rw [diagonal, prodPrimeFactors_apply hn.ne']
  apply prod_ne_zero_iff.mpr
  intro p hp
  have hl := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

private theorem phi_apply (n : ℕ) : phi n = (n.totient : ℤ) := rfl

private theorem convolution : phi * diagonal = 1 := by
  have hphi : phi.IsMultiplicative := by
    refine ⟨by simp [phi_apply], ?_⟩
    intro m n hmn
    simp [phi_apply, Nat.totient_mul hmn]
  have hdiag : diagonal.IsMultiplicative := IsMultiplicative.prodPrimeFactors _
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (hphi.mul hdiag) _
    isMultiplicative_one).mpr
  intro p e hp
  cases e with
  | zero => simp [phi_apply, diagonal_one]
  | succ e =>
    have hpnot : p^(e+1) ≠ 1 := by
      have h := Nat.le_self_pow (by omega : e+1 ≠ 0) p
      have hp2 := hp.two_le
      omega
    have hsum : (∑ i ∈ range (e+1), phi (p^i)) = ((p^e : ℕ) : ℤ) := by
      have h := Nat.sum_totient (p^e)
      rw [Nat.sum_divisors_prime_pow hp] at h
      simp_rw [phi_apply]
      exact_mod_cast h
    rw [one_apply_ne hpnot, mul_apply,
      Nat.sum_divisorsAntidiagonal (fun x y => phi x * diagonal y),
      Nat.sum_divisors_prime_pow hp, sum_range_succ]
    have hlast : phi (p^(e+1)) * diagonal (p^(e+1)/p^(e+1)) =
        ((p^e : ℕ) : ℤ) * ((p : ℤ)-1) := by
      rw [Nat.div_self (pow_pos hp.pos _), diagonal_one, mul_one, phi_apply,
        Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    rw [hlast, ← hsum, sum_mul, ← sum_add_distrib]
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    rw [Nat.pow_div (by omega : i ≤ e+1) hp.pos,
      diagonal_pow hp (by omega : e+1-i ≠ 0)]
    ring

private theorem baseSum (k : ℕ) (hk : 1 < k) :
    (∑ j ∈ range k, diagonal (k.gcd j)) = 0 := by
  classical
  have hm : ∀ j ∈ range k, k.gcd j ∈ k.divisors :=
    fun j _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left k j, by omega⟩
  rw [← sum_fiberwise_of_maps_to hm (fun j => diagonal (k.gcd j))]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f k) convolution
  change (phi * diagonal) k = (1 : ArithmeticFunction ℤ) k at h
  rw [one_apply_ne (by omega : k ≠ 1), mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun x y => phi x * diagonal y)] at h
  rw [← h]
  apply sum_congr rfl
  intro d hd
  have hconst : (∑ j ∈ (range k).filter (fun j => k.gcd j = d), diagonal (k.gcd j)) =
      ∑ j ∈ (range k).filter (fun j => k.gcd j = d), diagonal d := by
    apply sum_congr rfl
    intro j hj
    rw [(mem_filter.mp hj).2]
  rw [hconst, sum_const, nsmul_eq_mul, ← Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]
  rfl

private theorem slidingSum (k : ℕ) (hk : 1 < k) (s : ℕ) :
    (∑ j ∈ range k, diagonal (k.gcd (s+j))) = 0 := by
  induction s with
  | zero => simpa using baseSum k hk
  | succ s ih =>
    let l := k-1
    have hl : l+1 = k := by dsimp [l]; omega
    have hb : (∑ j ∈ range (l+1), diagonal (k.gcd (s+j))) = 0 := by
      simpa only [hl] using ih
    rw [sum_range_succ'] at hb
    rw [← hl] at ⊢
    rw [sum_range_succ]
    have hlast : k.gcd (s+(1+l)) = k.gcd s := by
      rw [show s+(1+l) = s+k by omega, Nat.gcd_add_self_right]
    simpa only [hl, Nat.succ_eq_add_one, hlast, Nat.add_zero, Nat.add_left_comm,
      Nat.add_assoc, Nat.add_comm] using hb

private theorem diagonalRec (k m : ℕ) (hk : 1 < k) (hm : k ≤ m+1) :
    diagonal (k.gcd (m+1)) = -(∑ j ∈ range (k-1), diagonal (k.gcd (m-j))) := by
  let s := m+2-k
  let l := k-1
  have hl : l+1 = k := by dsimp [l]; omega
  have hwindow : (∑ j ∈ range (l+1), diagonal (k.gcd (s+j))) = 0 := by
    simpa only [hl] using slidingSum k hk s
  rw [sum_range_succ, show s+l=m+1 by dsimp [s,l]; omega] at hwindow
  have hprefix : (∑ j ∈ range l, diagonal (k.gcd (s+j))) =
      ∑ j ∈ range l, diagonal (k.gcd (m-j)) := by
    rw [← sum_range_reflect (fun j => diagonal (k.gcd (s+j))) l]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show s+(l-1-j) = m-j by dsimp [s,l] at *; omega]
  rw [hprefix] at hwindow
  linarith

private theorem auxLength (k : ℕ) (init : ℕ → ℤ) : ∀ m,
    (tColAux k init m).length = m+1
  | 0 => rfl
  | m+1 => by simp [tColAux, auxLength k init m, Nat.add_assoc]

private theorem auxGet (k : ℕ) (init : ℕ → ℤ) (m i : ℕ) (hi : i ≤ m) :
    (tColAux k init m).getD i 0 = (tColAux k init i).getD i 0 := by
  induction m with
  | zero => have hh : i = 0 := by omega
            subst i
            rfl
  | succ m ih =>
    by_cases he : i = m+1
    · subst i
      rfl
    · rw [tColAux, List.getD_append]
      · exact ih (by omega)
      · rw [auxLength]
        omega

private theorem auxCorrect (k : ℕ) (hk : 1 < k) (init : ℕ → ℤ)
    (hinit : ∀ i, 0 < i → i < k → init i = diagonal (k.gcd i)) :
    ∀ m, 0 < m → (tColAux k init m).getD m 0 = diagonal (k.gcd m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    cases m with
    | zero => omega
    | succ m =>
      rw [tColAux, List.getD_append_right]
      · rw [auxLength, Nat.sub_self]
        change (if m+1 < k then init (m+1) else
          -(∑ j ∈ range (k-1), (tColAux k init m).getD (m-j) 0)) = _
        split_ifs with ht
        · exact hinit _ hm ht
        · rw [diagonalRec k m hk (by omega)]
          congr 1
          apply sum_congr rfl
          intro j hj
          have hj' := mem_range.mp hj
          rw [auxGet k init m (m-j) (by omega)]
          exact ih (m-j) (by omega) (by omega)
      · rw [auxLength]

private theorem colsLength : ∀ k, (tCols k).length = k+1
  | 0 => rfl
  | 1 => rfl
  | k+2 => by simp [tCols, colsLength (k+1), Nat.add_assoc]

private theorem colsGet (k i : ℕ) (hi : i ≤ k) :
    (tCols k).getD i (fun _ => 0) = (tCols i).getD i (fun _ => 0) := by
  induction k with
  | zero => have hh : i = 0 := by omega
            subst i
            rfl
  | succ k ih =>
    by_cases he : i = k+1
    · subst i
      rfl
    · cases k with
      | zero => have hh : i = 0 := by omega
                subst i
                rfl
      | succ k =>
        rw [show k+1+1 = k+2 by omega, tCols, List.getD_append]
        · exact ih (by omega)
        · rw [colsLength]
          omega

private theorem columnCorrect (k : ℕ) : ∀ n, 0 < k → 0 < n →
    ((tCols k).getD k (fun _ => 0)) n = diagonal (k.gcd n) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hk hn
    rcases k with _ | _ | k
    · omega
    · simp [tCols, diagonal_one]
    · rw [show k+1+1 = k+2 by omega, tCols, List.getD_append_right]
      · rw [colsLength, show k+2-(k+1+1)=0 by omega]
        change (tColAux (k+2) (fun j => ((tCols (k+1)).getD j (fun _ => 0)) (k+2)) n).getD n 0 = _
        apply auxCorrect _ (by omega) _ _ n hn
        intro i hi hi'
        rw [colsGet (k+1) i (by omega), Nat.gcd_comm (k+2) i]
        exact ih i hi' (k+2) hi (by omega)
      · rw [colsLength]

theorem gcdFormula (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    T n k = diagonal (n.gcd k) := by
  unfold T
  split
  · rw [Nat.gcd_comm]
    exact columnCorrect k n hk hn
  · exact columnCorrect n k hn hk

theorem diag_prime (P : ℕ) (hP : P.Prime) : diagonal P = 1 - (P : ℤ) := by
  simpa using diagonal_pow hP one_ne_zero

theorem nat_bound (P : ℕ) (s : Finset ℕ) : s.Nonempty → (∀ p ∈ s, 1 ≤ p ∧ p ≤ P) →
    P * ∏ p ∈ s, (p - 1) ≤ (P - 1) * ∏ p ∈ s, p := by
  classical
  induction s using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert a s ha ih =>
    intro _ hall
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    obtain ⟨ha1, haP⟩ := hall a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [Finset.prod_empty, mul_one]
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
    · have ih' := ih hs (fun p hp => hall p (Finset.mem_insert_of_mem hp))
      calc P * ((a - 1) * ∏ p ∈ s, (p - 1)) = (a - 1) * (P * ∏ p ∈ s, (p - 1)) := by ring
        _ ≤ (a - 1) * ((P - 1) * ∏ p ∈ s, p) := Nat.mul_le_mul_left _ ih'
        _ ≤ a * ((P - 1) * ∏ p ∈ s, p) := Nat.mul_le_mul_right _ (Nat.sub_le a 1)
        _ = (P - 1) * (a * ∏ p ∈ s, p) := by ring

theorem lower (g k P : ℕ) (hg : 0 < g) (hgk : g ∣ k) (hk : 0 < k)
    (hP : ∀ p ∈ g.primeFactors, p ≤ P) (hP1 : 1 ≤ P) :
    (1 - (P : ℤ)) * k ≤ P * diagonal g := by
  have hkz : (0 : ℤ) < k := by exact_mod_cast hk
  have hPz : (1 : ℤ) ≤ P := by exact_mod_cast hP1
  rw [diagonal, prodPrimeFactors_apply hg.ne']
  rcases g.primeFactors.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.prod_empty]
    nlinarith
  · have key := nat_bound P g.primeFactors hne
      (fun p hp => ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le, hP p hp⟩)
    have hprod : ∏ p ∈ g.primeFactors, p ≤ k :=
      (Nat.le_of_dvd hg (Nat.prod_primeFactors_dvd g)).trans (Nat.le_of_dvd hk hgk)
    have habs : |∏ p ∈ g.primeFactors, (1 - (p : ℤ))|
        = ((∏ p ∈ g.primeFactors, (p - 1) : ℕ) : ℤ) := by
      rw [Finset.abs_prod, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      have h1 := (Nat.prime_of_mem_primeFactors hp).one_lt
      have h2 : (1 : ℤ) ≤ p := by exact_mod_cast h1.le
      rw [Nat.cast_sub h1.le, abs_of_nonpos (by linarith)]
      push_cast
      ring
    have h1 := neg_abs_le (∏ p ∈ g.primeFactors, (1 - (p : ℤ)))
    rw [habs] at h1
    have k0 : P * ∏ p ∈ g.primeFactors, (p - 1) ≤ (P - 1) * k :=
      key.trans (Nat.mul_le_mul_left _ hprod)
    have k1 : ((P * ∏ p ∈ g.primeFactors, (p - 1) : ℕ) : ℤ) ≤ (((P - 1) * k : ℕ) : ℤ) := by
      exact_mod_cast k0
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hP1, Nat.cast_one] at k1
    have k3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ P by linarith)
    linarith

theorem gpf_spec (n : ℕ) (hn : 2 ≤ n) :
    (gpf n).Prime ∧ gpf n ∣ n ∧ ∀ p ∈ n.primeFactors, p ≤ gpf n := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  refine ⟨?_, ?_, fun q hq => Finset.le_sup (f := id) hq⟩
  · unfold gpf
    rw [he]
    exact Nat.prime_of_mem_primeFactors hp
  · unfold gpf
    rw [he]
    exact Nat.dvd_of_mem_primeFactors hp

end GcdArray

open OMA.S_oeis_a171462 GcdArray in
theorem OMA.solution : type_of% @OMA.S_oeis_a171462.main := by
  intro n hn
  obtain ⟨hPp, hPn, hPmax⟩ := gpf_spec n hn
  have hP0 : (0 : ℚ) < (gpf n : ℚ) := by exact_mod_cast hPp.pos
  refine ⟨(((1 - (gpf n : ℤ) : ℤ)) : ℚ) / (gpf n : ℚ), ⟨⟨gpf n, hPp.one_lt.le,
    Nat.le_of_dvd (by omega) hPn, ?_⟩, ?_⟩, ?_⟩
  · rw [gcdFormula n (gpf n) (by omega) hPp.pos, Nat.gcd_eq_right hPn, diag_prime _ hPp]
  · rintro q ⟨k, hk1, hkn, rfl⟩
    rw [gcdFormula n k (by omega) (by omega)]
    have hg : 0 < n.gcd k := Nat.gcd_pos_of_pos_left k (by omega)
    have hl := lower (n.gcd k) k (gpf n) hg (Nat.gcd_dvd_right n k) (by omega)
      (fun p hp => hPmax p (Nat.primeFactors_mono (Nat.gcd_dvd_left n k) (by omega) hp))
      hPp.one_lt.le
    have hk0 : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    rw [div_le_div_iff₀ hP0 hk0]
    have hl' : (((1 - (gpf n : ℤ)) * (k : ℤ) : ℤ) : ℚ) ≤ (((gpf n : ℤ) * diagonal (n.gcd k) : ℤ) : ℚ) := by
      exact_mod_cast hl
    push_cast at hl' ⊢
    linarith
  · have hdiv : ((n / gpf n : ℕ) : ℚ) = (n : ℚ) / (gpf n : ℚ) :=
      Nat.cast_div hPn (by exact_mod_cast hPp.ne_zero)
    have hn0 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
    show ((if n ≤ 1 then 0 else n - n / gpf n : ℕ) : ℚ) = _
    rw [if_neg (by omega), Nat.cast_sub (Nat.div_le_self n (gpf n)), hdiv]
    push_cast
    field_simp
    ring
