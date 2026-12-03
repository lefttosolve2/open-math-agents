import OMAStatements.S_mo_508621

private def hasRep (p : ℕ) : Bool :=
  (List.range 25).any fun x => (List.range 4).any fun y => x ^ 2 + 65 * y ^ 2 == p

private def isSqMod (p a : ℕ) : Bool :=
  (List.range p).any fun x => (x * x) % p == a % p

private def hasResidue (p : ℕ) : Bool :=
  isSqMod p 5 && isSqMod p 13 &&
    (List.range p).any fun s =>
      (s * s + 1) % p == 0 && isSqMod p ((p - 7 % p + 4 * s) % p)

private lemma check_all_primes :
    ∀ p ∈ List.range 500,
      (Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 13) →
      hasRep p = hasResidue p := by
  decide +kernel

private lemma hasRep_iff (p : ℕ) (hp : p < 500) :
    hasRep p = true ↔ ∃ x y : ℕ, p = x ^ 2 + 65 * y ^ 2 := by
  unfold hasRep
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨x, _, y, _, h⟩
    exact ⟨x, y, h.symm⟩
  · rintro ⟨x, y, h⟩
    refine ⟨x, ?_, y, ?_, h.symm⟩
    · nlinarith
    · nlinarith

private lemma isSqMod_iff (p : ℕ) (hp : 0 < p) (a : ℕ) :
    isSqMod p a = true ↔ IsSquare (a : ZMod p) := by
  haveI : NeZero p := ⟨by omega⟩
  unfold isSqMod
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨x, _, hx⟩
    refine ⟨(x : ZMod p), ?_⟩
    have h1 : ((x * x : ℕ) : ZMod p) = ((a : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact hx
    simpa [Nat.cast_mul] using h1.symm
  · rintro ⟨r, hr⟩
    refine ⟨r.val, ZMod.val_lt r, ?_⟩
    have h1 : ((r.val * r.val : ℕ) : ZMod p) = ((a : ℕ) : ZMod p) := by
      simp [Nat.cast_mul, ZMod.natCast_zmod_val, ← hr]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1

private lemma hasResidue_iff (p : ℕ) (hp : 7 < p) :
    hasResidue p = true ↔
      (IsSquare (5 : ZMod p) ∧ IsSquare (13 : ZMod p) ∧
        ∃ s : ZMod p, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s)) := by
  haveI : NeZero p := ⟨by omega⟩
  unfold hasResidue
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
  rw [isSqMod_iff p (by omega) 5, isSqMod_iff p (by omega) 13]
  have h5 : ((5 : ℕ) : ZMod p) = (5 : ZMod p) := by norm_num
  have h13 : ((13 : ℕ) : ZMod p) = (13 : ZMod p) := by norm_num
  rw [h5, h13]
  constructor
  · rintro ⟨⟨h5s, h13s⟩, ⟨s, hs, hsq, hres⟩⟩
    refine ⟨h5s, h13s, (s : ZMod p), ?_, ?_⟩
    · have h0 : ((s * s + 1 : ℕ) : ZMod p) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_of_mod_eq_zero hsq
      push_cast at h0
      linear_combination h0
    · rw [isSqMod_iff p (by omega)] at hres
      have hcast : (((p - 7 % p + 4 * s) % p : ℕ) : ZMod p) = -7 + 4 * (s : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.mod_eq_of_lt hp]
        rw [Nat.cast_add, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        push_cast
        ring
      rwa [hcast] at hres
  · rintro ⟨h5s, h13s, s, hs, hres⟩
    refine ⟨⟨h5s, h13s⟩, s.val, ZMod.val_lt s, ?_, ?_⟩
    · have h0 : ((s.val * s.val + 1 : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        linear_combination hs
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    · rw [isSqMod_iff p (by omega)]
      have hcast : (((p - 7 % p + 4 * s.val) % p : ℕ) : ZMod p) = -7 + 4 * s := by
        rw [ZMod.natCast_mod, Nat.mod_eq_of_lt hp]
        rw [Nat.cast_add, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        push_cast
        rw [ZMod.natCast_zmod_val]
      rwa [hcast]

theorem OMA.solution : type_of% @OMA.S_mo_508621.main := by
  intro p hp hlt h2 h5 h13
  by_cases hp7 : 7 < p
  · have hchk := check_all_primes p (List.mem_range.mpr hlt) ⟨hp, h2, h5, h13⟩
    rw [← hasRep_iff p hlt, ← hasResidue_iff p hp7, hchk]
  · have hp_cases : p = 3 ∨ p = 7 := by
      have hp2 := hp.two_le
      interval_cases p
      · exact absurd rfl h2
      · left; rfl
      · exfalso; exact absurd hp (by decide)
      · exact absurd rfl h5
      · exfalso; exact absurd hp (by decide)
      · right; rfl
    rcases hp_cases with rfl | rfl
    · constructor
      · rintro ⟨x, y, h⟩
        have hy : y = 0 := by nlinarith
        subst hy
        have hx : x ≤ 2 := by nlinarith
        interval_cases x <;> omega
      · rintro ⟨⟨r, hr⟩, _, _⟩
        exfalso
        fin_cases r <;> revert hr <;> decide
    · constructor
      · rintro ⟨x, y, h⟩
        have hy : y = 0 := by nlinarith
        subst hy
        have hx : x ≤ 3 := by nlinarith
        interval_cases x <;> omega
      · rintro ⟨⟨r, hr⟩, _, _⟩
        exfalso
        fin_cases r <;> revert hr <;> decide
