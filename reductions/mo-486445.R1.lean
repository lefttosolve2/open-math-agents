import OMAStatements.S_mo_486445

-- Reduction mo-486445.R1 of Sequence of polynomals from linear recursion: Decidable or not if all are real-rooted?
-- Credit: @para1lel
-- Source: https://mathoverflow.net/questions/486445

namespace OMA.R_mo_486445_R1

open Polynomial OMA.S_mo_486445

/-- For a well-formed recurrence, test whether the polynomial at one index
is nonzero and splits over the reals. -/
def H1 : Prop :=
  ∃ test : Input → ℕ → Bool, Computable₂ test ∧
    ∀ (D : Input), 0 < D.2.length → D.1.length = D.2.length →
      ∀ (Q : ℕ → ℝ[X]), follows D (fun n z => (Q n).eval₂ Complex.ofRealHom z) →
        ∀ n, test D n = true ↔ Q n ≠ 0 ∧ (Q n).Splits

/-- Bound a failing index whenever a well-formed recurrence has one. -/
def H2 : Prop :=
  ∃ horizon : Input → ℕ, Computable horizon ∧
    ∀ (D : Input), 0 < D.2.length → D.1.length = D.2.length →
      ∀ (Q : ℕ → ℝ[X]), follows D (fun n z => (Q n).eval₂ Complex.ofRealHom z) →
        (∃ n, Q n = 0 ∨ ¬ (Q n).Splits) →
        ∃ n ≤ horizon D, Q n = 0 ∨ ¬ (Q n).Splits

/-- A real polynomial has only real complex roots exactly when it is nonzero
and splits over the reals. For the zero polynomial, `I` is a nonreal root. -/
theorem all_complex_roots_real_iff (p : ℝ[X]) :
    (∀ z : ℂ, p.eval₂ Complex.ofRealHom z = 0 → z.im = 0) ↔ p ≠ 0 ∧ p.Splits := by
  constructor
  · intro rootsReal
    have hp : p ≠ 0 := by
      rintro rfl
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using rootsReal Complex.I (by simp))
    refine ⟨hp, Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _) ?_⟩
    intro z hz
    have hm : p.map Complex.ofRealHom ≠ 0 :=
      fun h => hp ((Polynomial.map_eq_zero_iff Complex.ofReal_injective).mp h)
    have hroot : (p.map Complex.ofRealHom).IsRoot z := (Polynomial.mem_roots hm).mp hz
    have him := rootsReal z (by simpa [Polynomial.IsRoot, Polynomial.eval₂_eq_eval_map] using hroot)
    exact ⟨z.re, Complex.ext (Complex.ofReal_re _) (by simp [him])⟩
  · rintro ⟨hp, hs⟩ z hz
    have hroot : (p.map Complex.ofRealHom).IsRoot z := by
      simpa [Polynomial.IsRoot, Polynomial.eval₂_eq_eval_map] using hz
    obtain ⟨r, hr⟩ := hs.mem_range_of_isRoot hp hroot
    rw [← hr]
    exact Complex.ofReal_im r

/-- The recurrence produces a sequence of real polynomials, whose complex
evaluations satisfy the original function-valued recurrence. -/
theorem exists_polynomial_sequence (D : Input) :
    ∃ Q : ℕ → ℝ[X], follows D (fun n z => (Q n).eval₂ Complex.ofRealHom z) := by
  let val (r : RatCode) : ℝ := (r.1 : ℝ) / (r.2 + 1 : ℝ)
  let liftPoly (p : PolyCode) : ℝ[X] := p.foldr (fun c q => C (val c) + X * q) 0
  let liftCoeff (p : CoeffCode) (index : ℕ) : ℝ[X] :=
    p.foldr (fun q acc => liftPoly q + C (index : ℝ) * acc) 0
  have evPoly (p : PolyCode) (z : ℂ) : (liftPoly p).eval₂ Complex.ofRealHom z = polyValue p z := by
    induction p with
    | nil => simp [liftPoly, polyValue]
    | cons c p ih =>
      change (C (val c) + X * liftPoly p).eval₂ Complex.ofRealHom z =
        rationalValue c + z * polyValue p z
      simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, val, rationalValue, ih]
  have evCoeff (p : CoeffCode) (index : ℕ) (z : ℂ) :
      (liftCoeff p index).eval₂ Complex.ofRealHom z = coefficient p index z := by
    induction p with
    | nil => simp [liftCoeff, coefficient]
    | cons q p ih =>
      change (liftPoly q + C (index : ℝ) * liftCoeff p index).eval₂ Complex.ofRealHom z =
        polyValue q z + (index : ℂ) * coefficient p index z
      simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, evPoly, ih]
  let d := D.2.length
  let step (m : ℕ) (prev : (j : ℕ) → j < m → ℝ[X]) : ℝ[X] :=
    if h : m < d then liftPoly (D.1.getD m []) else
      ∑ i : Fin d, liftCoeff (D.2.getD i.val []) (m + 1) *
        prev (m - d + i.val) (by have := i.isLt; omega)
  let Q (m : ℕ) : ℝ[X] := Nat.strongRecOn m step
  have eqn (m : ℕ) : Q m = step m (fun j _ => Q j) := Nat.strongRecOn_eq step m
  refine ⟨Q, ?_, ?_⟩
  · intro i z
    change (Q i.val).eval₂ Complex.ofRealHom z = polyValue (D.1.getD i.val []) z
    have hi : i.val < d := i.isLt
    rw [eqn, show step i.val (fun j _ => Q j) = liftPoly (D.1.getD i.val []) by simp [step, hi], evPoly]
  · intro n z
    have hnd : ¬ n + d < d := by omega
    have he : Q (n + d) = ∑ i : Fin d, liftCoeff (D.2.getD i.val []) (n + d + 1) * Q (n + i.val) := by
      rw [eqn]
      simp [step, hnd]
    change (Q (n + d)).eval₂ Complex.ofRealHom z = ∑ i : Fin d,
      coefficient (D.2.getD i.val []) (n + d + 1) z * (Q (n + i.val)).eval₂ Complex.ofRealHom z
    rw [he]
    change (Polynomial.eval₂RingHom Complex.ofRealHom z) (∑ i : Fin d, _) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul]
    exact congrArg (fun x => x * (Q (n + i.val)).eval₂ Complex.ofRealHom z) (evCoeff _ _ _)

/-- The initial conditions and recurrence determine all complex values. -/
theorem follows_unique (D : Input) {P Q : ℕ → ℂ → ℂ}
    (hP : follows D P) (hQ : follows D Q) : P = Q := by
  let d := D.2.length
  funext n z
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < d
    · exact (hP.1 ⟨n, hn⟩ z).trans (hQ.1 ⟨n, hn⟩ z).symm
    · have he : n - d + d = n := Nat.sub_add_cancel (Nat.le_of_not_gt hn)
      conv_lhs => rw [← he, hP.2]
      conv_rhs => rw [← he, hQ.2]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih _ (by have := i.isLt; omega)]

theorem main : H1 → H2 → type_of% @OMA.S_mo_486445.main := by
  classical
  intro h1 h2
  obtain ⟨test, htest, test_spec⟩ := h1
  obtain ⟨horizon, hhorizon, horizon_spec⟩ := h2
  let checkUpTo (D : Input) (k : ℕ) : Bool :=
    Nat.rec true (fun n acc => acc && test D n) k
  have hprefix : Computable fun D => checkUpTo D (horizon D + 1) := by
    have hand : Computable₂ (fun a b : Bool => a && b) := Primrec.and.to_comp
    have hstep : Computable₂ (fun (D : Input) (p : ℕ × Bool) => p.2 && test D p.1) := by
      apply hand.comp₂
      · exact (Computable.snd.comp Computable.snd).to₂
      · exact htest.comp₂ Computable.fst.to₂ (Computable.fst.comp Computable.snd).to₂
    exact Computable.nat_rec (Computable.succ.comp hhorizon) (Computable.const true) hstep
  have prefix_spec (D : Input) (k : ℕ) : checkUpTo D k = true ↔ ∀ n < k, test D n = true := by
    induction k with
    | zero => simp [checkUpTo]
    | succ k ih =>
      change (checkUpTo D k && test D k) = true ↔ _
      rw [Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hold, last⟩ n hn
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h | rfl
        · exact hold n h
        · exact last
      · intro ha
        exact ⟨fun n hn => ha n (Nat.lt_succ_of_lt hn), ha k (Nat.lt_succ_self k)⟩
  have shape : ComputablePred (fun D : Input => 0 < D.2.length ∧ D.1.length = D.2.length) := by
    have initialLen : Primrec (fun D : Input => D.1.length) := Primrec.list_length.comp Primrec.fst
    have orderLen : Primrec (fun D : Input => D.2.length) := Primrec.list_length.comp Primrec.snd
    obtain ⟨decidableShape, h⟩ :=
      (Primrec.nat_lt.comp (Primrec.const 0) orderLen).and (Primrec.eq.comp initialLen orderLen)
    exact ⟨decidableShape, h.to_comp⟩
  obtain ⟨ok, hok, ok_spec⟩ := ComputablePred.computable_iff.mp shape
  refine ComputablePred.computable_iff.mpr ⟨fun D => ok D && checkUpTo D (horizon D + 1),
    Primrec.and.to_comp.comp hok hprefix, ?_⟩
  funext D
  apply propext
  rw [Bool.and_eq_true]
  have hs : ok D = true ↔ 0 < D.2.length ∧ D.1.length = D.2.length :=
    (congrFun ok_spec D).symm.to_iff
  change (0 < D.2.length ∧ D.1.length = D.2.length ∧ _) ↔ _
  rw [hs]
  have hps := prefix_spec D (horizon D + 1)
  constructor
  · rintro ⟨hd, he, hall⟩
    obtain ⟨Q, hQ⟩ := exists_polynomial_sequence D
    exact ⟨⟨hd, he⟩, hps.mpr (fun n _ => (test_spec D hd he Q hQ n).mpr
      ((all_complex_roots_real_iff (Q n)).mp (hall _ hQ n)))⟩
  · rintro ⟨⟨hd, he⟩, hbounded⟩
    obtain ⟨Q, hQ⟩ := exists_polynomial_sequence D
    have hgood (n : ℕ) : Q n ≠ 0 ∧ (Q n).Splits := by
      by_contra h
      have bad : Q n = 0 ∨ ¬ (Q n).Splits := by
        by_cases hz : Q n = 0
        · exact Or.inl hz
        · exact Or.inr (fun hs => h ⟨hz, hs⟩)
      obtain ⟨k, hk, hb⟩ := horizon_spec D hd he Q hQ ⟨n, bad⟩
      have hg := (test_spec D hd he Q hQ k).mp (hps.mp hbounded k (Nat.lt_succ_of_le hk))
      exact hb.elim hg.1 (fun h => h hg.2)
    refine ⟨hd, he, fun P hP => ?_⟩
    rw [follows_unique D hP hQ]
    exact fun n => (all_complex_roots_real_iff (Q n)).mpr (hgood n)

end OMA.R_mo_486445_R1
