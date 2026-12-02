import OMAStatements.S_oeis_a205534

/-!
Proof of the conjecture in OEIS A205534. At a prime p the two quotient congruences hold
automatically once (y^2 - 4 / p) = -1 (Frobenius sends a root of x^2 - yx + 1 to the other root),
so A205535(p) is the least y with (y^2 - 4 / p) = -1. For p = 1 mod 4 with least nonresidue
m at least 5 this least y is m - 2; the small cases give values at most 6. Hence a record value
above 6 at p forces the least nonresidue of p to be at least the record value plus 2, while every
smaller odd prime q has least nonresidue at most A205535(q) + 2, which is smaller.
-/

open Polynomial OMA.S_oeis_a205534

namespace OMA.P205534

theorem frob_key (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (y : ZMod p)
    (hD : (y ^ 2 - 4) ^ (p / 2) = -1) :
    ((X + 2 : (ZMod p)[X]) ^ (p + 1)) %ₘ (X ^ 2 - C y * X + 1) = C (5 + 2 * y) := by
  have hdeg1 : (C y * X - 1 : (ZMod p)[X]).degree < ((2 : ℕ) : WithBot ℕ) := by
    compute_degree!
  have hfeq : (X ^ 2 - C y * X + 1 : (ZMod p)[X]) = X ^ 2 - (C y * X - 1) := by ring
  have hmo : (X ^ 2 - C y * X + 1 : (ZMod p)[X]).Monic := by
    rw [hfeq]; exact monic_X_pow_sub hdeg1
  set f : (ZMod p)[X] := X ^ 2 - C y * X + 1 with hf
  have hfdeg : f.natDegree = 2 := by
    rw [hf]; compute_degree!
  haveI : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f (by
    rw [Polynomial.degree_eq_natDegree hmo.ne_zero, hfdeg]; decide)
  haveI : CharP (AdjoinRoot f) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRoot f)).injective p
  set α : AdjoinRoot f := AdjoinRoot.root f with hα
  set yy : AdjoinRoot f := AdjoinRoot.of f y with hyy
  have h0 : α ^ 2 - yy * α + 1 = 0 := by
    have := AdjoinRoot.mk_self (f := f)
    rw [hf] at this
    simpa [map_add, map_sub, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] using this
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h'
    exact hp2 this
  have hpow2 : (2 : AdjoinRoot f) ^ p = 2 := by
    have : (2 : ZMod p) ^ p = 2 := ZMod.pow_card 2
    have h := congrArg (AdjoinRoot.of f) this
    rw [map_pow, map_ofNat] at h
    exact h
  have hpowy : yy ^ p = yy := by
    rw [hyy, ← map_pow, ZMod.pow_card]
  have hδsq : (2 * α - yy) ^ 2 = AdjoinRoot.of f (y ^ 2 - 4) := by
    rw [map_sub, map_pow, ← hyy, map_ofNat (AdjoinRoot.of f) 4]
    linear_combination 4 * h0
  have hodd : p = 2 * (p / 2) + 1 := by
    have : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hp.out with h | h
      · exact absurd h hp2
      · exact h
    omega
  have hδp : (2 * α - yy) ^ p = -(2 * α - yy) := by
    have e1 := congrArg (fun k => (2 * α - yy) ^ k) hodd
    rw [e1, pow_succ, pow_mul, hδsq, ← map_pow, hD]
    simp
  have hfrob : (2 * α - yy) ^ p = 2 * α ^ p - yy := by
    rw [sub_pow_char, mul_pow, hpow2, hpowy]
  have E : 2 * α ^ p - yy + (2 * α - yy) = 0 := by
    rw [← hfrob, hδp]; ring
  set t : AdjoinRoot f := AdjoinRoot.of f (2 : ZMod p)⁻¹ with ht
  have H2 : (2 : AdjoinRoot f) * t = 1 := by
    have : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    have h := congrArg (AdjoinRoot.of f) this
    rw [map_mul, map_one, map_ofNat] at h
    exact h
  have hαp : α ^ p = yy - α := by
    linear_combination t * E - (α ^ p - yy + α) * H2
  have hmain : (α + 2) ^ (p + 1) = 5 + 2 * yy := by
    rw [pow_succ, add_pow_char, hpow2, hαp]
    linear_combination (-1 : AdjoinRoot f) * h0
  have hmk : AdjoinRoot.mk f ((X + 2 : (ZMod p)[X]) ^ (p + 1)) = AdjoinRoot.mk f (C (5 + 2 * y)) := by
    rw [map_pow, map_add, AdjoinRoot.mk_X, map_ofNat, AdjoinRoot.mk_C, ← hα, hmain]
    rw [hyy, map_add, map_mul, map_ofNat, map_ofNat]
  have := congrArg (AdjoinRoot.modByMonicHom hmo) hmk
  rw [AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk] at this
  rw [this]
  rw [(modByMonic_eq_self_iff hmo).2]
  rw [Polynomial.degree_eq_natDegree hmo.ne_zero, hfdeg]
  exact lt_of_le_of_lt degree_C_le (by decide)

theorem key_test (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (y : ℕ)
    (hJ : jacobiSym ((y : ℤ) ^ 2 - 4) p = -1) : test p y := by
  have hD : ((y : ZMod p) ^ 2 - 4) ^ (p / 2) = -1 := by
    have h1 := legendreSym.eq_pow p ((y : ℤ) ^ 2 - 4)
    rw [jacobiSym.legendreSym.to_jacobiSym, hJ] at h1
    push_cast at h1
    exact h1.symm
  refine ⟨?_, ?_, ?_⟩
  · unfold kron; rw [if_neg hp2]; exact hJ
  · exact frob_key p hp2 (y : ZMod p) hD
  · have h := frob_key p hp2 (-(y : ZMod p)) (by rw [neg_sq]; exact hD)
    rw [show (X ^ 2 + C (y : ZMod p) * X + 1 : (ZMod p)[X]) =
      X ^ 2 - C (-(y : ZMod p)) * X + 1 by rw [map_neg]; ring]
    rw [h]; congr 1; ring

theorem test_jac {p y : ℕ} (hp2 : p ≠ 2) (h : test p y) :
    jacobiSym ((y : ℤ) ^ 2 - 4) p = -1 := by
  have := h.1
  unfold kron at this
  rwa [if_neg hp2] at this

/-- a member of the nonresidue set below `y + 2` -/
theorem nonres_mem (q : ℕ) (hq1 : 1 < q) (y : ℕ)
    (hJ : jacobiSym ((y : ℤ) ^ 2 - 4) q = -1) :
    ∃ k, k ∈ {k : ℕ | 1 ≤ k ∧ (jacobiSym (k : ℤ) q = -1 ∨ jacobiSym (-(k : ℤ)) q = -1)} ∧
      k ≤ y + 2 := by
  have hfac : ((y : ℤ) ^ 2 - 4) = ((y : ℤ) - 2) * ((y : ℤ) + 2) := by ring
  rw [hfac, jacobiSym.mul_left] at hJ
  rcases jacobiSym.trichotomy ((y : ℤ) - 2) q with h | h | h
  · rw [h] at hJ; simp at hJ
  · rw [h, one_mul] at hJ
    refine ⟨y + 2, ⟨by omega, Or.inl ?_⟩, le_refl _⟩
    push_cast; exact hJ
  · rcases le_or_gt 2 y with hy | hy
    · rcases eq_or_lt_of_le hy with rfl | hy3
      · simp at h; rw [jacobiSym.zero_left hq1] at h; norm_num at h
      · refine ⟨y - 2, ⟨by omega, Or.inl ?_⟩, by omega⟩
        rw [Nat.cast_sub (by omega)]; push_cast; exact h
    · refine ⟨2 - y, ⟨by omega, Or.inr ?_⟩, by omega⟩
      rw [Nat.cast_sub (by omega)]; push_cast
      rw [show -(2 - (y : ℤ)) = (y : ℤ) - 2 by ring]; exact h

theorem coprime_small {p j : ℕ} (hp : p.Prime) (h1 : 1 ≤ j) (h2 : j < p) :
    Int.gcd (j : ℤ) (p : ℤ) = 1 := by
  rw [Int.gcd_natCast_natCast]
  exact (Nat.coprime_of_lt_prime (by omega) h2 hp).symm

theorem lemmaE (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (N : ℕ)
    (hN : N ∈ {k : ℕ | 1 ≤ k ∧ (jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1)})
    (hmin : ∀ j, j < N →
      j ∉ {k : ℕ | 1 ≤ k ∧ (jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1)})
    (hNp : N ≤ p + 1) :
    ∃ y : ℕ, (y = 0 ∨ y = 1 ∨ y = 6 ∨ y + 2 = N) ∧ jacobiSym ((y : ℤ) ^ 2 - 4) p = -1 := by
  have hp1 : 1 < p := hp.out.one_lt
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le; omega
  have hg2 : Int.gcd (2 : ℤ) (p : ℤ) = 1 := by
    have := coprime_small hp.out (j := 2) (by norm_num) (by omega)
    exact_mod_cast this
  have hJ4 : jacobiSym (4 : ℤ) p = 1 := by
    have := jacobiSym.sq_one' hg2
    norm_num at this; exact this
  have hgm1 : Int.gcd (-1 : ℤ) (p : ℤ) = 1 := by simp
  obtain ⟨hN1, hNJ⟩ := hN
  rcases jacobiSym.eq_one_or_neg_one hgm1 with hm1 | hm1
  swap
  · refine ⟨0, Or.inl rfl, ?_⟩
    rw [show ((0 : ℕ) : ℤ) ^ 2 - 4 = -1 * 4 by norm_num, jacobiSym.mul_left, hm1, hJ4]; norm_num
  have hneg : ∀ a : ℤ, jacobiSym (-a) p = jacobiSym a p := by
    intro a
    rw [show -a = -1 * a by ring, jacobiSym.mul_left, hm1, one_mul]
  have hNJ' : jacobiSym (N : ℤ) p = -1 := by
    rcases hNJ with h | h
    · exact h
    · rwa [hneg] at h
  -- values below N are residues
  have hres : ∀ j : ℕ, 1 ≤ j → j < N → j < p → jacobiSym (j : ℤ) p = 1 := by
    intro j hj1 hjN hjp
    have hm := hmin j hjN
    rcases jacobiSym.eq_one_or_neg_one (coprime_small hp.out hj1 hjp) with h | h
    · exact h
    · exact absurd ⟨hj1, Or.inl h⟩ hm
  rcases (show N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ 5 ≤ N by omega) with h | h | h | h | h
  · subst h; simp at hNJ'
  · subst h
    refine ⟨6, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    rw [show ((6 : ℕ) : ℤ) ^ 2 - 4 = 2 ^ 5 by norm_num, jacobiSym.pow_left]
    have : jacobiSym (2 : ℤ) p = -1 := by exact_mod_cast hNJ'
    rw [this]; norm_num
  · subst h
    refine ⟨1, Or.inr (Or.inl rfl), ?_⟩
    rw [show ((1 : ℕ) : ℤ) ^ 2 - 4 = -3 by norm_num, hneg]
    exact_mod_cast hNJ'
  · subst h
    have : jacobiSym (4 : ℤ) p = -1 := by exact_mod_cast hNJ'
    rw [hJ4] at this; norm_num at this
  · refine ⟨N - 2, Or.inr (Or.inr (Or.inr (by omega))), ?_⟩
    have hN4 := hres (N - 4) (by omega) (by omega) (by omega)
    rw [show (((N - 2 : ℕ) : ℤ) ^ 2 - 4) = ((N - 4 : ℕ) : ℤ) * (N : ℤ) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring]
    rw [jacobiSym.mul_left, hN4, hNJ']; norm_num

theorem exists_test (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) : ∃ y, y ≤ q ∧ test q y := by
  have hchar : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hq2
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
  have hval : ((a.val : ℤ) : ZMod q) = a := by push_cast; exact ZMod.natCast_zmod_val a
  have hleg : legendreSym q (a.val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff, hval]; exact ha
  rw [jacobiSym.legendreSym.to_jacobiSym] at hleg
  have hv1 : 1 ≤ a.val := by
    rcases Nat.eq_zero_or_pos a.val with h | h
    · exact absurd ((ZMod.val_eq_zero a).1 h) ha0
    · exact h
  have hvq : a.val < q := ZMod.val_lt a
  have hmemA : a.val ∈
      {k : ℕ | 1 ≤ k ∧ (jacobiSym (k : ℤ) q = -1 ∨ jacobiSym (-(k : ℤ)) q = -1)} :=
    ⟨hv1, Or.inl hleg⟩
  have hNmem := Nat.sInf_mem ⟨_, hmemA⟩
  have hNle := Nat.sInf_le hmemA
  obtain ⟨y, -, hJy⟩ := lemmaE q hq2 _ hNmem (fun j hj => Nat.notMem_of_lt_sInf hj) (by omega)
  refine ⟨y % q, (Nat.mod_lt _ hq.out.pos).le, key_test q hq2 _ ?_⟩
  rw [← hJy]
  apply jacobiSym.mod_left'
  have h1 : (((y % q : ℕ) : ℤ)) ≡ (y : ℤ) [ZMOD q] := by
    push_cast; exact Int.mod_modEq _ _
  exact ((h1.pow 2).sub_right 4)

theorem find_gen {P : ℕ → Prop} (inst : DecidablePred P) (h : ∃ y, P y) :
    ∃ y : ℕ, ((@Nat.find P inst h : ℕ) : ℤ) = y ∧ P y ∧ ∀ z, z < y → ¬ P z :=
  ⟨_, rfl, @Nat.find_spec P inst h, fun z hz => @Nat.find_min P inst h z hz⟩

theorem a_spec (n : ℕ) (h : ∃ y : ℕ, y ≤ n ∧ test n y) :
    ∃ y : ℕ, a205535 n = y ∧ (y ≤ n ∧ test n y) ∧ ∀ z, z < y → ¬ (z ≤ n ∧ test n z) := by
  unfold a205535
  rw [dif_pos h]
  exact find_gen _ h

theorem a_le (n : ℕ) : a205535 n ≤ n := by
  by_cases h : ∃ y : ℕ, y ≤ n ∧ test n y
  · obtain ⟨y, hy, ⟨hyn, -⟩, -⟩ := a_spec n h
    rw [hy]; exact_mod_cast hyn
  · unfold a205535; rw [dif_neg h]; omega

theorem a_neg (n : ℕ) (h : ¬ ∃ y : ℕ, y ≤ n ∧ test n y) : a205535 n = -1 := by
  unfold a205535; rw [dif_neg h]

end OMA.P205534

theorem OMA.solution : type_of% @OMA.S_oeis_a205534.main := by
  intro p hrec h6
  obtain ⟨hp, hrq⟩ := hrec
  have hpa := OMA.P205534.a_le p
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  haveI : Fact p.Prime := ⟨hp⟩
  have hex : ∃ y : ℕ, y ≤ p ∧ test p y := by
    by_contra hne
    have := OMA.P205534.a_neg p hne
    omega
  obtain ⟨y0, hy0, ⟨hy0p, hty0⟩, hmin0⟩ := OMA.P205534.a_spec p hex
  have h6' : 6 < y0 := by rw [hy0] at h6; exact_mod_cast h6
  have hJ0 := OMA.P205534.test_jac hp2 hty0
  have hA : y0 + 2 ≤ leastNonres p := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨k, hk, -⟩ := OMA.P205534.nonres_mem p hp.one_lt y0 hJ0
    have hNmem := Nat.sInf_mem ⟨k, hk⟩
    obtain ⟨y, hy, hJy⟩ := OMA.P205534.lemmaE p hp2 (leastNonres p) hNmem
      (fun j hj => Nat.notMem_of_lt_sInf hj) (by omega)
    have hylt : y < y0 := by rcases hy with h | h | h | h <;> omega
    exact hmin0 y hylt ⟨by omega, OMA.P205534.key_test p hp2 y hJy⟩
  refine ⟨hp, hp2, ?_⟩
  intro q hq hq2 hqp
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨y1, hy1, ⟨-, hty1⟩, -⟩ := OMA.P205534.a_spec q (OMA.P205534.exists_test q hq2)
  have hlt := hrq q hq hqp
  rw [hy1, hy0] at hlt
  have hlt' : y1 < y0 := by exact_mod_cast hlt
  obtain ⟨k, hk, hk2⟩ :=
    OMA.P205534.nonres_mem q hq.one_lt y1 (OMA.P205534.test_jac hq2 hty1)
  have : leastNonres q ≤ k := Nat.sInf_le hk
  omega
