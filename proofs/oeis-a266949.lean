import OMAStatements.S_oeis_a266949


namespace MobiusProduct
open PowerSeries

def q9 (f : PowerSeries ℤ) : Prop := ∀ n, 0 ≤ coeff n f

def Below (f g : PowerSeries ℤ) : Prop := ∀ n, coeff n f ≤ coeff n g

lemma q4 {f g : PowerSeries ℤ} (hf : q9 f) (hg : q9 g) :
    q9 (f * g) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

lemma qS {f g r : PowerSeries ℤ} (h : Below f g) (hr : q9 r) :
    Below (f * r) (g * r) := by
  intro n
  simp only [coeff_mul]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (h p.1) (hr p.2)

noncomputable def geo (c : ℤ) (d : ℕ) : PowerSeries ℤ :=
  (1 - C c * X ^ d).invOfUnit 1

lemma q1 (c : ℤ) {d : ℕ} (hd : 0 < d) :
    (1 - C c * X ^ d) * geo c d = 1 := by
  apply mul_invOfUnit
  simp [ne_of_gt hd]

lemma qG (c : ℤ) (d : ℕ) : coeff 0 (geo c d) = 1 := by
  simp [geo, coeff_zero_eq_constantCoeff]

lemma qc (f : PowerSeries ℤ) (c : ℤ) (d n : ℕ) :
    coeff n ((1 - C c * X ^ d) * f) =
      coeff n f - c * if d ≤ n then coeff (n-d) f else 0 := by
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_pow_mul']

lemma qz (c : ℤ) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    coeff n (geo c d) = (if n = 0 then 1 else 0) +
      c * if d ≤ n then coeff (n-d) (geo c d) else 0 := by
  have h := congrArg (coeff n) (q1 c hd)
  rw [qc, coeff_one] at h
  linarith

lemma q8 {c : ℤ} (hc : 0 ≤ c) {d : ℕ} (hd : 0 < d) : q9 (geo c d) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [qz c hd]
    apply add_nonneg
    · split_ifs <;> norm_num
    · apply mul_nonneg hc
      split_ifs with h
      · exact ih _ (by omega)
      · exact le_rfl

lemma qC {f g : PowerSeries ℤ} (hf : q9 f) (hg : q9 g)
    (h0 : coeff 0 g = 1) (n : ℕ) : coeff n f ≤ coeff n (f*g) := by
  rw [coeff_mul]
  have h := Finset.single_le_sum (s := Finset.HasAntidiagonal.antidiagonal n)
    (f := fun p : ℕ × ℕ => coeff p.1 f * coeff p.2 g)
    (fun p _ => mul_nonneg (hf p.1) (hg p.2))
    (show (n,0) ∈ Finset.HasAntidiagonal.antidiagonal n by simp)
  simpa [h0] using h

def Good (m : ℕ) (f : PowerSeries ℤ) : Prop :=
  coeff 0 f = 1 ∧
  (∀ n, 0 < n → n < m → coeff n f = 0) ∧
  (∀ n, m ≤ n → coeff n f < 0) ∧
  (∀ n, m ≤ n → coeff (n+1) f < coeff n f)

lemma q5 (f : PowerSeries ℤ) (c : ℤ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    coeff n (f * geo c m) = coeff n f +
      c * if m ≤ n then coeff (n-m) (f * geo c m) else 0 := by
  have he : (1 - C c * X ^ m) * (f * geo c m) = f := by
    calc
      _ = f * ((1 - C c * X ^ m) * geo c m) := by ring
      _ = f := by rw [q1 c hm, mul_one]
  have h := congrArg (coeff n) he
  rw [qc] at h
  linarith

lemma qF {m : ℕ} (hm : 0 < m) {f : PowerSeries ℤ} (hf : Good m f) :
    Good (m+1) (f * geo (-coeff m f) m) := by
  let c := -coeff m f
  let g := f * geo c m
  have hc : 0 < c := neg_pos.mpr (hf.2.2.1 m le_rfl)
  have h0 : coeff 0 g = 1 := by
    change coeff 0 (f * geo c m) = 1
    rw [coeff_zero_eq_constantCoeff_apply, map_mul,
      ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      hf.1, qG, mul_one]
  have hz (n : ℕ) (hn : 0 < n) (hnm : n ≤ m) : coeff n g = 0 := by
    by_cases h : n = m
    · subst n
      rw [show g = f * geo c m from rfl, q5 f c hm, if_pos le_rfl,
        Nat.sub_self]
      change coeff m f + c * coeff 0 g = 0
      rw [h0]
      dsimp [c]
      ring
    · rw [show g = f * geo c m from rfl, q5 f c hm,
        if_neg (by omega), mul_zero, add_zero]
      exact hf.2.1 n hn (by omega)
  have hall (n : ℕ) (hn : 0 < n) :
      coeff n g ≤ 0 ∧ coeff (n+1) g ≤ coeff n g ∧
      (m < n → coeff n g < 0 ∧ coeff (n+1) g < coeff n g) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hnm : n ≤ m
      · rw [hz n hn hnm]
        by_cases hnext : n+1 ≤ m
        · rw [hz (n+1) (by omega) hnext]
          exact ⟨le_rfl, le_rfl, by omega⟩
        · have he : n = m := by omega
          subst n
          have hrec := q5 f c hm (m+1)
          change coeff (m+1) g = _ at hrec
          rw [if_pos (by omega), show m+1-m = 1 by omega, hz 1 (by omega) hm,
            mul_zero, add_zero] at hrec
          rw [hrec]
          exact ⟨le_rfl, le_of_lt (hf.2.2.1 _ (by omega)), by omega⟩
      · have hsmall : 0 < n-m ∧ n-m < n := by omega
        have hprev := ih (n-m) hsmall.2 hsmall.1
        have hrec := q5 f c hm n
        have hnext := q5 f c hm (n+1)
        change coeff n g = _ at hrec
        change coeff (n+1) g = _ at hnext
        rw [if_pos (by omega)] at hrec hnext
        have hs : n+1-m = (n-m)+1 := by omega
        rw [hs] at hnext
        have hneg : coeff n g < 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) hprev.1
          have := hf.2.2.1 n (by omega)
          linarith
        have hlt : coeff (n+1) g < coeff n g := by
          have := mul_le_mul_of_nonneg_left hprev.2.1 (le_of_lt hc)
          have := hf.2.2.2 n (by omega)
          linarith
        exact ⟨le_of_lt hneg, le_of_lt hlt, fun _ => ⟨hneg,hlt⟩⟩
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro n hn hnm
    exact hz n hn (by omega)
  · intro n hn
    exact ((hall n (by omega)).2.2 (by omega)).1
  · intro n hn
    exact ((hall n (by omega)).2.2 (by omega)).2
end MobiusProduct

namespace MobiusProduct
open PowerSeries

noncomputable def q0 : List ℤ → PowerSeries ℤ
  | [] => 0
  | a :: l => C a + X * q0 l

lemma q2 (l : List ℤ) (n : ℕ) :
    coeff n (q0 l) = l[n]?.getD 0 := by
  induction l generalizing n with
  | nil => simp [q0]
  | cons a l ih =>
    cases n with
    | zero => simp [q0]
    | succ n =>
      simp only [q0, map_add, coeff_C, coeff_succ_X_mul, ih,
        List.getElem?_cons_succ, Nat.succ_ne_zero, if_false, zero_add]

lemma ql (l : List ℤ) (n : ℕ) (h : l.length ≤ n) :
    coeff n (q0 l) = 0 := by
  rw [q2, List.getElem?_eq_none h]
  rfl

lemma qg (l : List ℤ) (h : ∀ a ∈ l, 0 ≤ a) : q9 (q0 l) := by
  intro n
  rw [q2]
  by_cases hn : n < l.length
  · rw [List.getElem?_eq_getElem hn]
    exact h _ (List.getElem_mem hn)
  · rw [List.getElem?_eq_none (by omega)]
    exact le_rfl

noncomputable def qa : PowerSeries ℤ := q0 [1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 1, 0]

noncomputable def den : PowerSeries ℤ := q0 [1, -1, -1, 0, -1, 3, 1, 0, -2, -2, 2]

noncomputable def q6 : PowerSeries ℤ := q0 [1, -2, 0, 1, -1, 2, -2, 1, 0, 1, -2, 1, -1, 2, 0, -1, 1]

noncomputable def qB : PowerSeries ℤ := q0 [0, 0, 0, 0, 0, 2, 0, -2, -2, -1, 6, -3, 1, -2, 0, 1, -1]

noncomputable def scale : PowerSeries ℤ := q0 [1, 1, 2, 3, 6, 7, 11, 14, 22, 26, 36, 44, 52, 62, 74, 82, 90, 102, 108, 116, 114, 120, 114, 112, 107, 101, 88, 83, 72, 59, 49, 38, 32, 22, 18, 12, 8, 4, 4]

noncomputable def qd : PowerSeries ℤ := q0 [0, 0, 0, 0, 0, 2, 2, 2, 2, 5, 9, 5, 9, 13, 22, 13, 23, 5, 26, 5, 25, -2, -3, -6, -8, -44, -58, -56, -82, -62, -122, -90, -144, -113, -137, -133, -155, -109, -122, -113, -105, -113, -70, -85, -51, -58, -37, -34, -14, -28, -10, -12, -4, 0, -4]

noncomputable def qb : PowerSeries ℤ := q0 [0, 0, 0, 0, 0, 2, 2, 2, 2, 5, 9, 5, 9, 13, 22, 13, 23, 21, 42, 21, 41, 38, 69, 34, 64, 60, 118, 48, 102, 106, 214, 78, 184, 191, 415, 139, 357, 371, 822, 271, 711, 735, 1642, 539, 1421, 1470, 3283, 1078, 2842, 2940, 6566, 2156, 5684, 5880, 13132]

noncomputable def q7 : PowerSeries ℤ := q0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4312, 11368, 11760, 26264, 8624, 22736, 23520, 52528, 17248, 45472, 47040, 105056]

lemma qU : den = (1-X)*(1-X^2)*(1-X^3)*(1-2*X^4) := by
  norm_num [den, q0]
  ring

lemma qE : q6 = (1-X)*qa + X^16 := by
  norm_num [q6, qa, q0]
  ring

lemma qO : qB = (1-X)*den - q6 := by
  norm_num [qB, q6, den, q0]
  ring

lemma qP : den*scale = (1-X^12)^3*(1-8*X^12) := by
  norm_num [den, scale, q0]
  ring

lemma qL : qd = qB*scale := by
  norm_num [qd, qB, scale, q0]
  ring

lemma qw : qd = (1-8*X^12)*qb + q7 := by
  norm_num [qd, qb, q7, q0]
  ring

noncomputable def certG : PowerSeries ℤ := qb + q7 * geo 8 12

lemma qD : (1-8*X^12)*certG = qd := by
  have h := q1 8 (show 0 < 12 by omega)
  norm_num at h
  rw [qw, certG, mul_add]
  rw [show (1-8*X^12)*(q7*geo 8 12) =
    q7*((1-8*X^12)*geo 8 12) by ring, h, mul_one]

lemma qn : q9 certG := by
  have hG : q9 qb := qg _ (by decide)
  have hH : q9 q7 := qg _ (by decide)
  intro n
  rw [certG, map_add]
  exact add_nonneg (hG n) (q4 hH (q8 (by norm_num) (by omega)) n)

lemma qJ (n : ℕ) (hn : n < 55) : coeff n certG = coeff n qb := by
  have hH (i : ℕ) (hi : i < 55) : coeff i q7 = 0 := by
    interval_cases i <;> norm_num [q7, q2]
  rw [certG, map_add, coeff_mul]
  have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      coeff p.1 q7 * coeff p.2 (geo 8 12) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [hH p.1 (by omega), zero_mul]
  rw [hsum, add_zero]

lemma qQ (n : ℕ) (hn : 5 ≤ n) : 0 < coeff n certG := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 55
    · rw [qJ n hsmall]
      interval_cases n <;> norm_num [qb, q2]
    · have hN : coeff n qd = 0 := ql _ _ (by simpa [qd] using hsmall)
      have h := congrArg (coeff n) qD
      change coeff n ((1-C 8*X^12)*certG) = _ at h
      rw [qc, if_pos (by omega), hN] at h
      have := ih (n-12) (by omega) (by omega)
      linarith

noncomputable def certE : PowerSeries ℤ := certG * (geo 1 12)^3

lemma qW : q9 certE := by
  have hg := q8 (c := 1) (by omega) (d := 12) (by omega)
  simpa [certE, pow_succ] using q4 qn
    (q4 (q4 hg hg) hg)

lemma qR (n : ℕ) (hn : 5 ≤ n) : 0 < coeff n certE := by
  have hg := q8 (c := 1) (by omega) (d := 12) (by omega)
  have hp : q9 ((geo 1 12)^3) := by
    simpa [pow_succ] using q4 (q4 hg hg) hg
  have h0 : coeff 0 ((geo 1 12)^3) = 1 := by
    simp [coeff_zero_eq_constantCoeff, geo]
  exact lt_of_lt_of_le (qQ n hn) (qC qn hp h0 n)
end MobiusProduct

namespace MobiusProduct
open PowerSeries

lemma qr {f g : PowerSeries ℤ} {m : ℕ} (hm : 0 < m)
    (hf : coeff 0 f = 1) (hg : coeff 0 g = 1)
    (hz : ∀ i, 0 < i → i < m → coeff i g = 0) :
    coeff m (f*g) = coeff m f + coeff m g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g), Finset.sum_range_succ]
  have hsum : ∑ i ∈ Finset.range m, coeff i f * coeff (m-i) g = coeff m g := by
    rw [Finset.sum_eq_single 0]
    · simp [hf]
    · intro b hb hb0
      rw [hz _ (by have := Finset.mem_range.mp hb; omega) (by omega), mul_zero]
    · intro h
      exact False.elim (h (by simpa using hm))
  rw [hsum]
  simp [hg, add_comm]

noncomputable def F : PowerSeries ℤ := mk fun n => ArithmeticFunction.moebius (n+1)
noncomputable def qi : PowerSeries ℤ := geo 1 2 * geo 1 3 * geo 2 4
noncomputable def baseR : PowerSeries ℤ := geo 1 1 * qi
noncomputable def qu : PowerSeries ℤ := qa + X^16 * geo 1 1

lemma qk : q9 qi := by
  exact q4 (q4 (q8 (by omega) (by omega))
    (q8 (by omega) (by omega))) (q8 (by omega) (by omega))

lemma qX : q9 baseR :=
  q4 (q8 (by omega) (by omega)) qk

lemma qp : den*baseR = 1 := by
  have h1 := q1 1 (show 0 < 1 by omega)
  have h2 := q1 1 (show 0 < 2 by omega)
  have h3 := q1 1 (show 0 < 3 by omega)
  have h4 := q1 2 (show 0 < 4 by omega)
  norm_num at h1 h2 h3 h4
  rw [qU, baseR, qi]
  calc
    _ = ((1-X)*geo 1 1)*((1-X^2)*geo 1 2)*
      ((1-X^3)*geo 1 3)*((1-2*X^4)*geo 2 4) := by ring
    _ = 1 := by rw [h1,h2,h3,h4]; norm_num

lemma qK : baseR = scale * (geo 1 12)^3 * geo 8 12 := by
  have h1 := q1 1 (show 0 < 12 by omega)
  have h8 := q1 8 (show 0 < 12 by omega)
  norm_num at h1 h8
  have hs : den*(scale*(geo 1 12)^3*geo 8 12) = 1 := by
    calc
      _ = (den*scale)*((geo 1 12)^3*geo 8 12) := by ring
      _ = ((1-X^12)*geo 1 12)^3*((1-8*X^12)*geo 8 12) := by rw [qP]; ring
      _ = 1 := by rw [h1,h8]; norm_num
  calc
    baseR = baseR*1 := by ring
    _ = baseR*(den*(scale*(geo 1 12)^3*geo 8 12)) := by rw [hs]
    _ = (den*baseR)*(scale*(geo 1 12)^3*geo 8 12) := by ring
    _ = _ := by rw [qp,one_mul]

lemma qV : certE = (1-X)-q6*baseR := by
  have h8 := q1 8 (show 0 < 12 by omega)
  norm_num at h8
  have hN : qd*geo 8 12 = certG := by
    rw [qw]
    calc
      _ = qb*((1-8*X^12)*geo 8 12)+q7*geo 8 12 := by ring
      _ = certG := by rw [h8,mul_one]; rfl
  calc
    certE = (qd*geo 8 12)*(geo 1 12)^3 := by rw [hN]; rfl
    _ = ((1-X)*den-q6)*(scale*(geo 1 12)^3*geo 8 12) := by
      rw [qL,qO]; ring
    _ = ((1-X)*den-q6)*baseR := by rw [qK]
    _ = (1-X)-q6*baseR := by
      calc
        _ = (1-X)*(den*baseR)-q6*baseR := by ring
        _ = _ := by rw [qp,mul_one]

lemma qH (n : ℕ) : coeff n (geo 1 1) = 1 := by
  induction n with
  | zero => exact qG 1 1
  | succ n ih =>
    rw [qz 1 (by omega), if_neg (by omega), if_pos (by omega)]
    simpa using ih

lemma qt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p.Coprime q) :
    ArithmeticFunction.moebius (p*q) = 1 := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h,
    ArithmeticFunction.moebius_apply_prime hp,ArithmeticFunction.moebius_apply_prime hq]
  norm_num

lemma q3 {p n : ℕ} (hp : p.Prime) (h : p*p ∣ n) :
    ArithmeticFunction.moebius n = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hs
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp h

lemma qj (n : ℕ) (hn : n < 16) :
    coeff n F = coeff n qa := by
  have h2 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 2)
  have h3 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 3)
  have h5 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 5)
  have h7 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 7)
  have h11 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 11)
  have h13 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 13)
  have h4 : ArithmeticFunction.moebius 4 = 0 := q3 (p := 2) (by norm_num) (by norm_num)
  have h8 : ArithmeticFunction.moebius 8 = 0 := q3 (p := 2) (by norm_num) (by norm_num)
  have h9 : ArithmeticFunction.moebius 9 = 0 := q3 (p := 3) (by norm_num) (by norm_num)
  have h12 : ArithmeticFunction.moebius 12 = 0 := q3 (p := 2) (by norm_num) (by norm_num)
  have h16 : ArithmeticFunction.moebius 16 = 0 := q3 (p := 2) (by norm_num) (by norm_num)
  have h6 := qt (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num)
  have h10 := qt (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num)
  have h14 := qt (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num)
  have h15 := qt (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num)
  interval_cases n <;> norm_num [F,qa,q2,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]

lemma qy : Below F qu := by
  intro n
  by_cases hn : n < 16
  · simp only [qu,map_add,coeff_X_pow_mul',if_neg (by omega : ¬16 ≤ n),add_zero]
    exact le_of_eq (qj n hn)
  · rw [qu,map_add,coeff_X_pow_mul',if_pos (by omega),qH]
    have hp : coeff n qa = 0 := ql _ _ (by simpa [qa] using hn)
    rw [hp,zero_add]
    simp only [F,coeff_mk]
    exact (abs_le.mp ArithmeticFunction.abs_moebius_le_one).2

lemma qs : (1-X)*baseR = qi := by
  have h := q1 1 (show 0 < 1 by omega)
  norm_num at h
  rw [baseR,← mul_assoc,h,one_mul]

lemma qm : qu*qi = q6*baseR := by
  rw [qE,qu]
  calc
    _ = qa*((1-X)*baseR)+X^16*(geo 1 1*qi) := by rw [qs]; ring
    _ = _ := by rw [← baseR]; ring

lemma qq (n : ℕ) (hn : 5 ≤ n) :
    coeff n (F*baseR) < coeff (n-1) (F*baseR) := by
  have hc := qR n hn
  have hle := qS qy qk n
  rw [qm] at hle
  have he : (1-X)*(1-F*baseR) = (1-X)-F*qi := by
    calc
      _ = (1-X)-F*((1-X)*baseR) := by ring
      _ = _ := by rw [qs]
  have hcoeff : coeff n ((1-X)*(1-F*baseR)) > 0 := by
    rw [he,map_sub]
    rw [qV,map_sub] at hc
    linarith
  have heq := qc (1-F*baseR) 1 1 n
  norm_num only [map_one,one_mul,pow_one] at heq
  rw [heq,if_pos (by omega),map_sub,map_sub,coeff_one,coeff_one,
    if_neg (by omega : n ≠ 0),if_neg (by omega : n-1 ≠ 0)] at hcoeff
  linarith

lemma qh : coeff 0 (F*baseR) = 1 := by
  simp [F,baseR,qi,geo,coeff_zero_eq_constantCoeff]

lemma qv : coeff 0 den = 1 := by norm_num [den,q2]

lemma qo : F = den*(F*baseR) := by
  calc
    F = F*1 := by ring
    _ = F*(den*baseR) := by rw [qp]
    _ = _ := by ring

lemma qA (n : ℕ) (hn : 0 < n) (hsmall : n < 5) : coeff n (F*baseR) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hm := qr hn qv qh
      (fun i hi hin => ih i hin hi (by omega))
    rw [← qo] at hm
    have hfd : coeff n F = coeff n den := by
      rw [qj n (by omega)]
      interval_cases n <;> norm_num [qa,den,q2]
    linarith

lemma qT : Good 5 (F*baseR) := by
  refine ⟨qh,qA,?_,?_⟩
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have := qq 5 (by omega)
      have hz := qA 4 (by omega) (by omega)
      norm_num at this
      linarith
    | succ n hn ih =>
      have := qq (n+1) (by omega)
      simpa using lt_trans this ih
  · intro n hn
    simpa using qq (n+1) (by omega)
end MobiusProduct

namespace MobiusProduct
open PowerSeries OMA.S_oeis_a266949

lemma qZ (m : ℕ) : (Q m).coeff 0 = 1 := by
  induction m with
  | zero => simp [Q]
  | succ m ih => simp [Q, Polynomial.mul_coeff_zero, ih]

lemma Q_step (m : ℕ) (hm : 0 < m) :
    Q m = Q (m-1)*(1-Polynomial.C (a m)*Polynomial.X^m) := by
  cases m with
  | zero => omega
  | succ m => simp [Q,a]

lemma qx (m : ℕ) (hm : 0 < m) :
    (Q m : PowerSeries ℤ) = (Q (m-1) : PowerSeries ℤ)*(1-C (a m)*X^m) := by
  rw [Q_step m hm]
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]

lemma Q_one : Q 1 = 1 - Polynomial.X := by
  have h2 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 2)
  norm_num [Polynomial.coeff_one,Polynomial.coeff_X,Q,h2]

lemma Q_two : Q 2 = 1-Polynomial.X-Polynomial.X^2+Polynomial.X^3 := by
  have h3 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 3)
  rw [Q,Q_one]
  norm_num [Polynomial.coeff_one,Polynomial.coeff_X,h3]
  ring

lemma qN : Q 3 = 1-Polynomial.X-Polynomial.X^2+Polynomial.X^4+
    Polynomial.X^5-Polynomial.X^6 := by
  have h4 : ArithmeticFunction.moebius 4 = 0 := q3 (p := 2) (by norm_num) (by norm_num)
  rw [Q,Q_two]
  norm_num [Polynomial.coeff_one,Polynomial.coeff_X,h4]
  ring

lemma Q_four : (Q 4 : PowerSeries ℤ) = den := by
  have h5 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 5)
  have hcast : ((2 : Polynomial ℤ) : PowerSeries ℤ) = 2 := by
    rw [show (2 : Polynomial ℤ) = 1+1 by ring]
    simp only [Polynomial.coe_add, Polynomial.coe_one]
    ring
  have hpoly : Q 4 = (1-Polynomial.X)*(1-Polynomial.X^2)*
      (1-Polynomial.X^3)*(1-2*Polynomial.X^4) := by
    rw [Q,qN]
    norm_num [Polynomial.coeff_one,Polynomial.coeff_X,h5]
    ring_nf; simp
  rw [hpoly,qU]
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_pow, Polynomial.coe_X, hcast]

lemma qY (n : ℕ) (hn : 1 ≤ n) (hn4 : n ≤ 4) : 0 < a n := by
  have h2 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 2)
  have h3 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 3)
  have h4 : ArithmeticFunction.moebius 4 = 0 := q3 (p := 2) (by norm_num) (by norm_num)
  have h5 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 5)
  have h0 : Q 0 = 1 := rfl
  interval_cases n <;> norm_num [Polynomial.coeff_one,Polynomial.coeff_X,a,Q_one,Q_two,qN,h0,h2,h3,h4,h5]

lemma qe {m : ℕ} (hm : 0 < m) {r : PowerSeries ℤ}
    (hr : Good m r) (he : F = (Q (m-1) : PowerSeries ℤ)*r) :
    a m = -coeff m r := by
  have h := qr hm
    (f := (Q (m-1) : PowerSeries ℤ)) (g := r)
    (by simpa using qZ (m-1)) hr.1 hr.2.1
  rw [← he,F,coeff_mk,Polynomial.coeff_coe] at h
  dsimp [a]
  linarith

lemma qM {m : ℕ} (hm : 0 < m) {r : PowerSeries ℤ}
    (hr : Good m r) (he : F = (Q (m-1) : PowerSeries ℤ)*r) :
    Good (m+1) (r*geo (a m) m) ∧
      F = (Q m : PowerSeries ℤ)*(r*geo (a m) m) := by
  have ha := qe hm hr he
  constructor
  · rw [ha]
    exact qF hm hr
  · rw [qx m hm,he]
    have hc := q1 (a m) hm
    calc
      _ = (Q (m-1) : PowerSeries ℤ)*r*1 := by ring
      _ = (Q (m-1) : PowerSeries ℤ)*r*((1-C (a m)*X^m)*geo (a m) m) := by rw [hc]
      _ = _ := by ring

lemma qf (m : ℕ) (hm : 5 ≤ m) :
    ∃ r : PowerSeries ℤ, Good m r ∧ F = (Q (m-1) : PowerSeries ℤ)*r := by
  induction m,hm using Nat.le_induction with
  | base =>
    refine ⟨F*baseR,qT,?_⟩
    norm_num
    rw [Q_four]
    exact qo
  | succ m hm ih =>
    obtain ⟨r,hr,he⟩ := ih
    refine ⟨r*geo (a m) m,?_⟩
    simpa using qM (by omega : 0 < m) hr he

theorem qI : (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧
    (∀ n : ℕ, 5 ≤ n → a n < a (n+1)) := by
  constructor
  · intro n hn
    by_cases hsmall : n ≤ 4
    · exact qY n hn hsmall
    · obtain ⟨r,hr,he⟩ := qf n (by omega)
      rw [qe (by omega) hr he]
      exact neg_pos.mpr (hr.2.2.1 n le_rfl)
  · intro n hn
    obtain ⟨r,hr,he⟩ := qf n hn
    have hadv := qM (by omega : 0 < n) hr he
    have hc := qe (by omega : 0 < n+1) hadv.1 (by simpa using hadv.2)
    have hz : coeff 1 (r*geo (a n) n) = 0 := hadv.1.2.1 1 (by omega) (by omega)
    have hnext := q5 r (a n) (by omega : 0 < n) (n+1)
    rw [if_pos (by omega),show n+1-n = 1 by omega,hz,mul_zero,add_zero] at hnext
    rw [hnext] at hc
    rw [qe (by omega) hr he,hc]
    exact neg_lt_neg (hr.2.2.2 n le_rfl)
end MobiusProduct

theorem OMA.solution : type_of% @OMA.S_oeis_a266949.main :=
  MobiusProduct.qI
