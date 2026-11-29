import OMAStatements.S_oeis_a225767

open OMA.S_oeis_a225767

open Polynomial

private theorem noLatePrime {k m : ℕ} (hm : 0 < m) (hk : m ^ 5 < k) :
    ¬ (k ^ 5 + m ^ 5).Prime := by
  intro hp
  have hmk : m < k := lt_of_le_of_lt (Nat.le_self_pow (by decide) m) hk
  let b := k ^ 3 * (k - m) + k * m ^ 2 * (k - m) + m ^ 4
  have hb : 1 < b := by
    have hprod : 2 ≤ k ^ 3 * (k - m) := by
      have hk2 : 2 ≤ k := by omega
      calc
        2 ≤ k := hk2
        _ ≤ k ^ 3 := Nat.le_self_pow (by decide) _
        _ ≤ k ^ 3 * (k - m) := Nat.le_mul_of_pos_right _ (by omega)
    dsimp [b]
    omega
  have hfactor : k ^ 5 + m ^ 5 = (k + m) * b := by
    zify [b, hmk.le]
    ring
  have hd : k + m ∣ k ^ 5 + m ^ 5 := ⟨b, hfactor⟩
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · omega
  · have hg : k + m < (k + m) * b := by
      calc
        k + m = (k + m) * 1 := by simp
        _ < _ := Nat.mul_lt_mul_of_pos_left hb (by omega)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a225767.main := by
  constructor
  · intro n hn hlate
    have hs : {k : ℕ | 0 < k ∧ (k ^ 5 + n).Prime}.Nonempty := by
      by_contra! h
      simp [firstPrimeValue, h] at hlate
    have hk := Nat.sInf_mem hs
    change 0 < firstPrimeValue n ∧ ((firstPrimeValue n) ^ 5 + n).Prime at hk
    rw [← sub_neg_eq_add, ← map_neg]
    apply X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 5)
    intro b he
    have hden : b.den ^ 5 = 1 := by
      rw [← Rat.den_pow, he, ← Int.cast_natCast, ← Int.cast_neg, Rat.den_intCast]
    have hd : b.den = 1 := (Nat.pow_eq_one.mp hden).resolve_right (by decide)
    have hcast : (b.num : ℚ) = b := by
      simpa [hd] using b.num_div_den
    have hnum : b.num ^ 5 = -(n : ℤ) := by
      exact_mod_cast (show (b.num : ℚ) ^ 5 = -(n : ℚ) by rw [hcast, he])
    have hm : b.num.natAbs ^ 5 = n := by
      simpa [Int.natAbs_pow] using congrArg Int.natAbs hnum
    have hmpos : 0 < b.num.natAbs := by
      by_contra! hz
      have hz' : b.num.natAbs = 0 := by omega
      simp [hz'] at hm
      omega
    exact noLatePrime hmpos (hm ▸ hlate) (hm.symm ▸ hk.2)
  · intro hb n hirr
    let f := (X : ℤ[X]) ^ 5 + C (n : ℤ)
    have hfmap : f.map (Int.castRingHom ℚ) = X ^ 5 + C (n : ℚ) := by simp [f]
    have hfmonic : f.Monic := monic_X_pow_add_C (n : ℤ) (by decide)
    have hprimitive (p : ℕ) (hp : p.Prime) : ∃ x : ℕ, ¬ (p : ℤ) ∣ f.eval (x : ℤ) := by
      by_cases hd : p ∣ n
      · refine ⟨1, ?_⟩
        intro he
        have hdn : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hd
        have hn1 : (p : ℤ) ∣ (n : ℤ) + 1 := by simpa [f, add_comm] using he
        have h1 : (p : ℤ) ∣ 1 := by
          have hh := dvd_sub hn1 hdn
          simpa using hh
        exact hp.not_dvd_one (by exact_mod_cast h1)
      · exact ⟨0, by simpa [f, Int.natCast_dvd_natCast] using hd⟩
    obtain ⟨x, hx, hxp⟩ :=
      hb f (hfmap ▸ hirr) (by simp [hfmonic.leadingCoeff]) hprimitive 1
    have heval : f.eval (x : ℤ) = ((x ^ 5 + n : ℕ) : ℤ) := by simp [f]
    rw [heval, Int.toNat_natCast] at hxp
    have hp : (x ^ 5 + n).Prime := hxp
    exact (Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ (k ^ 5 + n).Prime})
      ⟨x, hx, hp⟩).1
