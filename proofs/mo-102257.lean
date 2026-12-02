import OMAStatements.S_mo_102257
import Mathlib

open Polynomial

lemma OMA.S102257_period (f : ℚ[X]) (q : ℕ) (hq : q.Prime) :
    ∃ N : ℕ, ∀ x y y' : ℤ, f.eval (x : ℚ) = y → f.eval ((x + (q : ℤ) ^ N : ℤ) : ℚ) = y' →
      (q : ℤ) ∣ y' - y := by
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  set g := IsLocalization.integerNormalization (nonZeroDivisors ℤ) f
  have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hbM
  obtain ⟨e, b', hqb', hbe⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hb0) q hq.one_lt.ne'
  refine ⟨e + 1, fun x y y' hy hy' => ?_⟩
  have hev : ∀ z : ℤ, ((g.eval z : ℤ) : ℚ) = (b : ℤ) * f.eval (z : ℚ) := by
    intro z
    have := congrArg (fun p : ℚ[X] => p.eval (z : ℚ)) hb
    simp only [eval_map, eval_smul] at this
    rw [Polynomial.eval₂_at_intCast, zsmul_eq_mul] at this
    simpa using this
  have hdiff : g.eval (x + (q : ℤ) ^ (e + 1)) - g.eval x = (b : ℤ) * (y' - y) := by
    have h1 := hev (x + (q : ℤ) ^ (e + 1))
    have h2 := hev x
    rw [hy'] at h1
    rw [hy] at h2
    exact_mod_cast (by rw [Int.cast_sub, h1, h2, Int.cast_mul, Int.cast_sub]; ring :
      ((g.eval (x + (q : ℤ) ^ (e + 1)) - g.eval x : ℤ) : ℚ) = (((b : ℤ) * (y' - y) : ℤ) : ℚ))
  have hdvd : (q : ℤ) ^ (e + 1) ∣ (b : ℤ) * (y' - y) := by
    rw [← hdiff]
    have := Polynomial.sub_dvd_eval_sub (x + (q : ℤ) ^ (e + 1)) x g
    simpa using this
  have hn : q ^ (e + 1) ∣ q ^ e * (b' * (y' - y).natAbs) := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    rw [Int.natAbs_mul, hbe, Int.natAbs_pow, Int.natAbs_natCast] at this
    simpa [mul_assoc] using this
  rw [pow_succ] at hn
  have hn2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos e) hn
  rcases (Nat.Prime.dvd_mul hq).mp hn2 with h | h
  · exact absurd h hqb'
  · exact Int.natCast_dvd.mpr h

theorem OMA.solution : type_of% @OMA.S_mo_102257.main := by
  intro n m hn hm H
  classical
  set a : ℕ → ℤ := fun i => if i = n then 1 else 0 with ha
  obtain ⟨f, hf⟩ := H a
  choose F hF hFa using hf
  have key : ∀ q : ℕ, q.Prime → q ∣ m → ∃ k : ℕ, n = q ^ k := by
    intro q hq hqm
    obtain ⟨N, hN⟩ := OMA.S102257_period f q hq
    have hqm' : (q : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hqm
    let P : ℤ → Prop := fun t => ∀ x, (q : ℤ) ∣ F (x + t) - F x
    have Pq : P ((q : ℤ) ^ N) := fun x => hN x (F x) (F (x + (q : ℤ) ^ N)) (hF x)
      (hF (x + (q : ℤ) ^ N))
    have Pn : P (n : ℤ) := by
      intro x
      have hn0 : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
      set r := (x - 1) % (n : ℤ) with hr
      have hr0 : 0 ≤ r := Int.emod_nonneg _ hn0.ne'
      have hrn : r < n := Int.emod_lt_of_pos _ hn0
      have hcast : ((r.toNat + 1 : ℕ) : ℤ) = r + 1 := by
        push_cast; rw [Int.toNat_of_nonneg hr0]
      have hi : x ≡ ((r.toNat + 1 : ℕ) : ℤ) [ZMOD n] := by
        rw [hcast, Int.modEq_iff_dvd]
        exact ⟨-((x - 1) / n), by have := Int.mul_ediv_add_emod (x - 1) n; rw [← hr] at this; linarith⟩
      have hle : r.toNat + 1 ≤ n := by
        have : ((r.toNat + 1 : ℕ) : ℤ) ≤ n := by rw [hcast]; linarith
        exact_mod_cast this
      have h1 := hFa x _ (by omega) hle hi
      have hxn : x + n ≡ x [ZMOD n] := Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
      have h2 := hFa (x + n) _ (by omega) hle (hxn.trans hi)
      exact dvd_trans hqm' (h1.trans h2.symm).dvd
    have Padd : ∀ s t, P s → P t → P (s + t) := fun s t hs ht x => by
      rw [show x + (s + t) = x + t + s by ring,
        show F (x + t + s) - F x = (F (x + t + s) - F (x + t)) + (F (x + t) - F x) by ring]
      exact dvd_add (hs (x + t)) (ht x)
    have Pneg : ∀ t, P t → P (-t) := fun t ht x => by
      have := ht (x + -t)
      rw [show x + -t + t = x by ring] at this
      rw [show F (x + -t) - F x = -(F x - F (x + -t)) by ring]
      exact (dvd_neg).mpr this
    have Pmul : ∀ t, P t → ∀ u : ℤ, P (t * u) := by
      intro t ht u
      induction u using Int.induction_on with
      | zero => intro x; simp
      | succ k ih => rw [mul_add, mul_one]; exact Padd _ _ ih ht
      | pred k ih => rw [mul_sub, mul_one, sub_eq_add_neg]; exact Padd _ _ ih (Pneg _ ht)
    set g := Nat.gcd n (q ^ N) with hgdef
    have Pg : P (g : ℤ) := by
      have := Nat.gcd_eq_gcd_ab n (q ^ N)
      rw [← hgdef] at this
      rw [this]
      push_cast
      exact Padd _ _ (Pmul _ Pn _) (Pmul _ Pq _)
    by_cases hg : g = n
    · have : n ∣ q ^ N := hg ▸ Nat.gcd_dvd_right n (q ^ N)
      obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hq).mp this
      exact ⟨k, hk⟩
    · exfalso
      have hgn : g ∣ n := Nat.gcd_dvd_left _ _
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
      have hglt : g < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hgn) hg
      have h1 := hFa (n : ℤ) n (by omega) le_rfl (Int.ModEq.refl _)
      have h2 := hFa ((n - g : ℕ) : ℤ) (n - g) (by omega) (by omega) (Int.ModEq.refl _)
      have h3 := Pg ((n - g : ℕ) : ℤ)
      rw [show ((n - g : ℕ) : ℤ) + (g : ℤ) = n by push_cast [Nat.cast_sub hglt.le]; ring] at h3
      simp only [ha, if_pos rfl, if_neg (by omega : n - g ≠ n)] at h1 h2
      have h4 : (q : ℤ) ∣ F n - 1 := dvd_trans hqm' h1.symm.dvd
      have h5 : (q : ℤ) ∣ F ((n - g : ℕ) : ℤ) - 0 := dvd_trans hqm' h2.symm.dvd
      have h6 : (q : ℤ) ∣ 1 := by
        have e : (1 : ℤ) = (F n - F ((n - g : ℕ) : ℤ)) - (F n - 1) + (F ((n - g : ℕ) : ℤ) - 0) := by
          ring
        rw [e]
        exact dvd_add (dvd_sub h3 h4) h5
      have h7 : q ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h6)
      exact hq.one_lt.ne' (Nat.dvd_one.mp h7)
  have hmp : m.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨k, hk⟩ := key m.minFac hmp (Nat.minFac_dvd m)
  refine ⟨m.minFac, k, m.primeFactorsList.length, hmp, hk, ?_⟩
  apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
  intro d hd hdm
  obtain ⟨k', hk'⟩ := key d hd hdm
  have hk'pos : k' ≠ 0 := by rintro rfl; simp at hk'; omega
  have : d ∣ m.minFac ^ k := by rw [← hk, hk']; exact dvd_pow_self d hk'pos
  exact (Nat.prime_dvd_prime_iff_eq hd hmp).mp (hd.dvd_of_dvd_pow this)
