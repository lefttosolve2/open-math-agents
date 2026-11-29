import FormalConjectures.ErdosProblems.«436»

-- Shorter proof of Erdős Problem 436 — even three

open Filter Erdos436 Finset

theorem OMA.solution : type_of% @Erdos436.erdos_436.variants.even_three := by
  rintro k _ ⟨j, rfl⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have l2 : legendreSym 3 ((2 : ℕ) : ℤ) = -1 := (legendreSym.eq_neg_one_iff' 3).2 (by unfold IsSquare; decide)
  show runLimsup (j + j) 3 = ⊤
  by_contra htop
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 htop
  have hfreq : ∃ᶠ p in atTop ⊓ 𝓟 {p : ℕ | p.Prime}, ((N + 1 : ℕ) : ℕ∞) ≤ r (j + j) 3 p := by
    rw [frequently_inf_principal, frequently_atTop]
    intro a
    set S := (range (N + 4)).filter fun q => q.Prime ∧ q ≠ 3
    let L := 8 * ∏ q ∈ S, q
    have hc3 : Nat.Coprime 3 L := Nat.Coprime.mul_right (by norm_num)
      (Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes Nat.prime_three (mem_filter.1 hq).2.1).2 (mem_filter.1 hq).2.2.symm)
    obtain ⟨p, hpa, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq a
      (Nat.mul_ne_zero (by norm_num) (prod_pos fun q hq => (mem_filter.1 hq).2.1.pos).ne')
      (by simpa using (Nat.isCoprime_iff_coprime.2 hc3).neg_left : IsCoprime (-3 : ℤ) (L : ℤ))
    haveI := Fact.mk hp
    have hp8 : p % 8 = 5 := by
      have : (p : ℤ) % 8 = (-3) % 8 := hmod.of_dvd ⟨((∏ q ∈ S, q : ℕ) : ℤ), by dsimp [L]; push_cast; ring⟩
      omega
    have la : ∀ m : ℕ, 1 ≤ m → m ≤ N + 3 → ¬ 3 ∣ m → legendreSym p m = legendreSym 3 m := by
      intro m
      induction m using induction_on_primes with
      | zero => intro h; omega
      | one => simp [legendreSym.at_one]
      | prime_mul q b hq ih =>
        intro h1 hM h3
        have hb : 1 ≤ b := Nat.pos_of_ne_zero fun h => by simp [h] at h1
        haveI := Fact.mk hq
        have hqp : legendreSym p q = legendreSym 3 q := by
          by_cases hq2 : q = 2
          · subst hq2
            have h1 : legendreSym p ((2 : ℕ) : ℤ) = -1 := by
              refine (legendreSym.eq_neg_one_iff' p).2 ?_
              rw [Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]; omega
            rw [h1, l2]
          · have hqm : (p : ℤ) ≡ -3 [ZMOD (q : ℤ)] := hmod.of_dvd (Int.natCast_dvd_natCast.2
              (Dvd.dvd.mul_left (dvd_prod_of_mem _ (mem_filter.2 ⟨mem_range.2 (by nlinarith), hq, fun h => h3 (h ▸ dvd_mul_right q b)⟩)) 8))
            have hodd : q % 2 = 1 := (Nat.Prime.eq_two_or_odd hq).resolve_left hq2
            rw [(legendreSym.quadratic_reciprocity_one_mod_four (p := p) (by omega) hq2).symm,
              legendreSym.mod q (p : ℤ), show (p : ℤ) % q = (-3) % q from hqm, ← legendreSym.mod q (-3),
              show (-3 : ℤ) = (-1) * ((3 : ℕ) : ℤ) by norm_num, legendreSym.mul, legendreSym.at_neg_one hq2,
              legendreSym.quadratic_reciprocity' (p := 3) (q := q) (by norm_num) hq2,
              ZMod.χ₄_eq_neg_one_pow hodd, show 3 / 2 = 1 by norm_num, one_mul, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
            norm_num
        rw [Nat.cast_mul, legendreSym.mul, legendreSym.mul, hqp, ih hb (by nlinarith [hq.pos]) fun h => h3 (Dvd.dvd.mul_left h q)]
    have key (m : ℕ) (h1 : 1 ≤ m) (hM : m ≤ N + 3) (h3 : m % 3 = 2) : ¬ IsPowerResidue (j + j) p m := by
      rintro ⟨-, x, hx⟩
      refine (legendreSym.eq_neg_one_iff' p).1 ?_ ⟨x ^ j, by rw [← hx, pow_add]⟩
      rw [la m h1 hM (by omega), legendreSym.mod 3 (m : ℤ),
        show (m : ℤ) % ((3 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by push_cast; omega]
      exact l2
    refine ⟨p, hpa.le, hp, le_iInf₂ fun n ⟨hn, h⟩ => by_contra fun hlt => ?_⟩
    have hnN : n < N + 1 := by exact_mod_cast lt_of_not_ge hlt
    have h0 : IsPowerResidue (j + j) p n := by simpa using h 0 (by norm_num)
    rcases (by omega : n % 3 = 2 ∨ (n + 1) % 3 = 2 ∨ (n + 2) % 3 = 2) with c | c | c
    · exact key n hn (by omega) c h0
    · exact key (n + 1) (by omega) (by omega) c (h 1 (by norm_num))
    · exact key (n + 2) (by omega) (by omega) c (h 2 (by norm_num))
  have hle : ((N + 1 : ℕ) : ℕ∞) ≤ runLimsup (j + j) 3 := le_limsup_of_frequently_le' hfreq
  rw [← hN] at hle
  have : N + 1 ≤ N := by exact_mod_cast hle
  omega
