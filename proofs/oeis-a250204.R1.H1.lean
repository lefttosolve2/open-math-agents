import OMAReductions.R_oeis_a250204_R1

namespace OMA.R_oeis_a250204_R1_Proof

private def witness : ℕ → ℕ × ℕ
  | 1 => (1, 3) | 2 => (1, 2) | 3 => (1, 2) | 5 => (1, 3) | 6 => (1, 2) | 7 => (1, 3)
  | 8 => (4, 13) | 10 => (1, 2) | 11 => (1, 2) | 12 => (1, 5) | 13 => (1, 3) | 15 => (2, 2)
  | 16 => (1, 5) | 17 => (1, 5) | 18 => (1, 6) | 20 => (5, 34) | 21 => (1, 3) | 22 => (4, 5)
  | 23 => (1, 2) | 25 => (1, 6) | 26 => (1, 5) | 27 => (1, 2) | 28 => (2, 11) | 30 => (1, 2)
  | 31 => (2, 2) | 32 => (1, 5) | 33 => (1, 3) | 35 => (1, 2) | 36 => (2, 10) | 37 => (1, 3)
  | 38 => (1, 6) | 40 => (1, 7) | 41 => (5, 5) | 42 => (5, 5) | 43 => (2, 2) | 45 => (1, 6)
  | 46 => (1, 5) | 47 => (1, 3) | 48 => (3, 13) | 50 => (2, 11) | 51 => (1, 5) | 52 => (1, 10)
  | 53 => (7, 11) | 55 => (1, 3) | 56 => (1, 10) | 57 => (2, 2) | 58 => (1, 2) | 60 => (2, 23)
  | 61 => (1, 6) | 62 => (1, 2) | 63 => (1, 2) | 65 => (2, 7) | 66 => (1, 5) | 67 => (8, 13)
  | 68 => (1, 21) | 70 => (1, 2) | 71 => (2, 2) | 72 => (1, 5) | 73 => (1, 15) | 75 => (7, 13)
  | 76 => (1, 13) | 77 => (1, 3) | 78 => (4, 31) | 80 => (4, 11) | 81 => (1, 3) | 82 => (2, 13)
  | 83 => (1, 7) | 85 => (2, 6) | 86 => (5, 5) | 87 => (1, 2) | 88 => (2, 7) | 90 => (1, 2)
  | 91 => (1, 2) | 92 => (2, 10) | 93 => (3, 7) | 95 => (1, 3) | 96 => (1, 5) | 97 => (9, 5)
  | 98 => (2, 17) | 100 => (1, 7) | 101 => (1, 3) | 102 => (1, 2) | 103 => (1, 2) | 105 => (1, 3)
  | 106 => (6, 10) | 107 => (1, 11) | 108 => (2, 11) | 110 => (1, 2) | 111 => (3, 5) | 112 => (1, 5)
  | 113 => (4, 11) | 115 => (1, 3) | 116 => (2, 5)
  | _ => (0, 0)

private def modPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | _ + 1, _, 0, m => 1 % m
  | fuel + 1, b, e, m =>
    if e % 2 = 1 then (b * modPow fuel ((b * b) % m) (e / 2) m) % m
    else modPow fuel ((b * b) % m) (e / 2) m

private lemma modPow_lt (fuel b e m : ℕ) (hm : 0 < m) : modPow fuel b e m < m := by
  induction fuel generalizing b e with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel ih =>
    cases e with
    | zero => exact Nat.mod_lt _ hm
    | succ e' =>
      simp only [modPow]
      split_ifs
      · exact Nat.mod_lt _ hm
      · exact ih _ _

private lemma modPow_cast (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    (modPow fuel b e m : ZMod m) = (b : ZMod m) ^ e := by
  induction fuel generalizing b e with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [modPow, ZMod.natCast_mod]
  | succ fuel ih =>
    cases e with
    | zero =>
      simp [modPow, ZMod.natCast_mod]
    | succ e' =>
      have hdiv : (e' + 1) / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      have hih := ih ((b * b) % m) ((e' + 1) / 2) hdiv
      have hsq : (((b * b) % m : ℕ) : ZMod m) = (b : ZMod m) ^ 2 := by
        rw [ZMod.natCast_mod, Nat.cast_mul, sq]
      rw [hsq, ← pow_mul] at hih
      simp only [modPow]
      split_ifs with hodd
      · rw [ZMod.natCast_mod, Nat.cast_mul, hih, ← pow_succ']
        congr 1
        omega
      · rw [hih]
        congr 1
        omega

private lemma zmod_pow_ne_one_of_modPow_ne_one {a e p : ℕ} (hp : 1 < p) (he : e < 2 ^ 32)
    (hne : modPow 32 a e p ≠ 1) : ((a : ZMod p) ^ e) ≠ 1 := by
  rw [← modPow_cast 32 a e p he]
  intro h
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨hp⟩
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_one] at hval
  have hlt : modPow 32 a e p < p := modPow_lt 32 a e p (by omega)
  rw [Nat.mod_eq_of_lt hlt] at hval
  exact hne hval

private def checkDivs (n a pm1 p : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 2 =>
    (if n % (d + 2) == 0 then modPow 32 a (pm1 / (d + 2)) p != 1 else true) &&
      checkDivs n a pm1 p (d + 1)

private lemma checkDivs_sound (n a pm1 p bound : ℕ)
    (h : checkDivs n a pm1 p bound = true) :
    ∀ q, 2 ≤ q → q ≤ bound → q ∣ n → modPow 32 a (pm1 / q) p ≠ 1 := by
  induction bound with
  | zero => intro q hq1 hq2; omega
  | succ b ih =>
    cases b with
    | zero => intro q hq1 hq2; omega
    | succ d =>
      simp only [checkDivs, Bool.and_eq_true] at h
      intro q hq1 hq2 hdvd
      by_cases hqe : q = d + 2
      · subst hqe
        have hmod : (n % (d + 2) == 0) = true := by
          simp [Nat.dvd_iff_mod_eq_zero.mp hdvd]
        have h1 := h.1
        rw [hmod] at h1
        simpa using h1
      · exact ih h.2 q hq1 (by omega) hdvd

private def checkOne (n : ℕ) : Bool :=
  if n == 0 || n % 5 == 4 then true
  else
    let p_ka := witness n
    let k := p_ka.1
    let a := p_ka.2
    let pm1 := n * 6 ^ k
    let p := pm1 + 1
    Nat.blt 0 k &&
    Nat.blt pm1 4294967296 &&
    (modPow 32 a pm1 p == 1) &&
    (modPow 32 a (pm1 / 2) p != 1) &&
    (modPow 32 a (pm1 / 3) p != 1) &&
    checkDivs n a pm1 p n

private def checkAll : ℕ → Bool
  | 0 => true
  | n + 1 => checkOne (n + 1) && checkAll n

private lemma checkAll_sound (bound : ℕ) (h : checkAll bound = true) :
    ∀ n, 1 ≤ n → n ≤ bound → checkOne n = true := by
  induction bound with
  | zero => intro n hn1 hn2; omega
  | succ b ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    intro n hn1 hn2
    by_cases hne : n = b + 1
    · subst hne; exact h.1
    · exact ih h.2 n hn1 (by omega)

private lemma checkAll_116 : checkAll 116 = true := by
  decide +kernel

private lemma checkOne_sound (n : ℕ) (hn1 : 1 ≤ n) (hn5 : n % 5 ≠ 4)
    (h : checkOne n = true) :
    ∃ k : ℕ, 0 < k ∧ (n * 6 ^ k + 1).Prime := by
  have hcond : (n == 0 || n % 5 == 4) = false := by
    simp [show n ≠ 0 by omega, hn5]
  simp only [checkOne, hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hk_lt, hpm1_lt⟩, hpow1⟩, hpow2⟩, hpow3⟩, hdivs⟩
  set k := (witness n).1
  set a := (witness n).2
  set pm1 := n * 6 ^ k
  set p := pm1 + 1
  have hk : 0 < k := by simpa [Nat.blt_eq] using hk_lt
  have hpm1_bound : pm1 < 2 ^ 32 := by
    have : pm1 < 4294967296 := by simpa [Nat.blt_eq] using hpm1_lt
    omega
  have hp_gt1 : 1 < p := by
    have : 1 ≤ 6 ^ k := Nat.one_le_pow k 6 (by decide)
    have : 1 ≤ pm1 := Nat.mul_pos (by omega) this
    omega
  have hpow1_eq : modPow 32 a pm1 p = 1 := by simpa using hpow1
  have hpow2_ne : modPow 32 a (pm1 / 2) p ≠ 1 := by simpa using hpow2
  have hpow3_ne : modPow 32 a (pm1 / 3) p ≠ 1 := by simpa using hpow3
  have hdivs_ne := checkDivs_sound n a pm1 p n hdivs
  refine ⟨k, hk, ?_⟩
  apply lucas_primality p (a : ZMod p)
  · have hsub : p - 1 = pm1 := by omega
    rw [hsub, ← modPow_cast 32 a pm1 p hpm1_bound, hpow1_eq]
    simp
  · intro q hq hdvd
    have hsub : p - 1 = pm1 := by omega
    rw [hsub] at hdvd ⊢
    have hlt_q : pm1 / q < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self pm1 q) hpm1_bound
    apply zmod_pow_ne_one_of_modPow_ne_one hp_gt1 hlt_q
    rcases hq.dvd_mul.mp hdvd with hqn | hq6k
    · exact hdivs_ne q hq.two_le (Nat.le_of_dvd (by omega) hqn) hqn
    · have hq6 : q ∣ 6 := hq.dvd_of_dvd_pow hq6k
      have hq_le6 : q ≤ 6 := Nat.le_of_dvd (by decide) hq6
      have hq23 : q = 2 ∨ q = 3 := by
        have hq2 := hq.two_le
        have hq_ne4 : q ≠ 4 := by intro h4; subst h4; exact absurd hq (by decide)
        have hq_ne5 : q ≠ 5 := by intro h5; subst h5; exact absurd hq6 (by decide)
        have hq_ne6 : q ≠ 6 := by intro h6; subst h6; exact absurd hq (by decide)
        omega
      rcases hq23 with rfl | rfl
      · exact hpow2_ne
      · exact hpow3_ne

end OMA.R_oeis_a250204_R1_Proof

theorem OMA.solution : OMA.R_oeis_a250204_R1.H1 := by
  intro n hn1 _ hn5 hn116
  exact OMA.R_oeis_a250204_R1_Proof.checkOne_sound n hn1 hn5
    (OMA.R_oeis_a250204_R1_Proof.checkAll_sound 116 OMA.R_oeis_a250204_R1_Proof.checkAll_116 n hn1 hn116)
