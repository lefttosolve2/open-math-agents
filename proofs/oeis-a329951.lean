import OMAStatements.S_oeis_a329951
import Mathlib

open OMA.S_oeis_a329951

private theorem many (hD : DicksonConjecture) (n p : ℕ) (hp : p.Prime)
    (hpn : ¬ (p : ℤ) ∣ oddInput n) :
    Set.Infinite {q : ℕ | q.Prime ∧ (2 * (p : ℤ) * (q : ℤ) - oddInput n).toNat.Prime} := by
  let slope : Fin 2 → ℤ := ![1, 2 * (p : ℤ)]
  let intercept : Fin 2 → ℤ := ![0, -oddInput n]
  have hs : ∀ i, 0 < slope i := by
    intro i
    fin_cases i <;> simp [slope, hp.pos]
  have ha : ∀ ℓ : ℕ, ℓ.Prime → ∃ t : ℤ, ¬ (ℓ : ℤ) ∣
      ∏ i, (slope i * t + intercept i) := by
    intro ℓ hℓ
    letI : Fact ℓ.Prime := ⟨hℓ⟩
    have nonzero (t : ℤ) (ht : (t : ZMod ℓ) ≠ 0)
        (hy : (2 : ZMod ℓ) * (p : ZMod ℓ) * (t : ZMod ℓ) - (oddInput n : ZMod ℓ) ≠ 0) :
        ¬ (ℓ : ℤ) ∣ ∏ i, (slope i * t + intercept i) := by
      intro h
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).2 h
      simp [Fin.prod_univ_two, slope, intercept, sub_eq_add_neg] at hz hy
      exact hz.elim ht hy
    by_cases hz : (2 : ZMod ℓ) * (p : ZMod ℓ) - (oddInput n : ZMod ℓ) = 0
    · have h2 : (2 : ZMod ℓ) ≠ 0 := by
        intro h0
        simp [h0] at hz
        have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).1 hz
        have hℓ2 : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).1 h0
        have he : ℓ = 2 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hℓ2) hℓ.two_le
        rw [he] at hdiv
        unfold oddInput at hdiv
        omega
      have hpp : (p : ZMod ℓ) ≠ 0 := by
        intro h0
        simp [h0] at hz
        have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).1 hz
        have hd := (ZMod.natCast_eq_zero_iff p ℓ).1 h0
        have he := (hp.eq_one_or_self_of_dvd ℓ hd).resolve_left hℓ.ne_one
        exact hpn (by simpa [he] using hdiv)
      refine ⟨-1, nonzero (-1) (by norm_num) ?_⟩
      rw [Int.cast_neg, Int.cast_one, mul_neg_one, ← sub_eq_zero.mp hz]
      intro hb
      have hc : (2 : ZMod ℓ) * (2 * (p : ZMod ℓ)) = 0 := by linear_combination -hb
      exact (mul_ne_zero h2 (mul_ne_zero h2 hpp)) hc
    · refine ⟨1, nonzero 1 (by simp) (by simpa using hz)⟩
  have hi := hD 2 slope intercept (by decide) hs ha
  apply hi.mono
  intro q hq
  exact ⟨by simpa [slope, intercept] using hq.2 (0 : Fin 2),
    by simpa [slope, intercept, sub_eq_add_neg] using hq.2 (1 : Fin 2)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a329951.main := by
  classical
  intro hD n hn
  refine ⟨fun p hp hpn => many hD n p hp hpn, ?_⟩
  obtain ⟨p,hpB,hp⟩ := Nat.exists_infinite_primes (2*n+3)
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hd : ¬ (p : ℤ) ∣ oddInput n := by
    intro hd
    have hb := Int.le_of_dvd (show 0 < oddInput n by unfold oddInput; omega) hd
    unfold oddInput at hb
    omega
  obtain ⟨q,hq,hq2⟩ := (many hD n p hp hd).exists_gt 2
  have hqOdd := hq.1.odd_of_ne_two (by omega)
  let k := (2 * (p : ℤ) * (q : ℤ) - oddInput n).toNat
  have hk : k.Prime := hq.2
  have hkZ : (k : ℤ) = 2 * (p : ℤ) * (q : ℤ) - oddInput n :=
    Int.toNat_of_nonneg (by have h2 := hk.two_le; dsimp [k] at h2; omega)
  have h : ∃ k, IsCandidate n k :=
    ⟨k,hk,p,q,hp,hpOdd,hq.1,hqOdd,by rw [hkZ]; ring⟩
  exact ⟨Nat.find h, by simp [a, hn, h]⟩