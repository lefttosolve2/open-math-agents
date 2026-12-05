import OMAStatements.S_mo_317288

-- Credit: @clf65577-spec
-- At word length l the two steps involve only 4*3^l
-- absolute pivots. Every finite row has an owner, forcing all other
-- (exceptional) columns into the kernel after elimination. The period extension to arbitrary higher digits is
-- proved below from the defining recurrence by telescoping Frobenius scales.
-- Digits are least significant first. H1 asks for cancellation above a seed row.
-- H2 obstructs cancellation down to and including that row.
namespace OMA.R_mo_317288_R1
open OMA.S_mo_317288

def H1 : Prop :=
  ∀ (l : List ℕ) (r : ℕ), (∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) → (r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 7) →
    let n := List.foldr (fun (s x : ℕ) => 9*x+s) r l
    let g := List.foldr (fun (s : ℕ) (x : ℤ) => 9*x + (if s=1 then -2 else 1)) (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) l
    ∃ e ∈ degSet (9*n+1), e ≤ (↑(9*(n:ℤ)+1-3*g) : WithBot ℤ)

def H2 : Prop :=
  ∀ (l : List ℕ) (r : ℕ), (∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) → (r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 7) →
    let n := List.foldr (fun (s x : ℕ) => 9*x+s) r l
    let g := List.foldr (fun (s : ℕ) (x : ℤ) => 9*x + (if s=1 then -2 else 1)) (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) l
    ∀ e ∈ degSet (9*n+1), (↑(9*(n:ℤ)+1-3*g) : WithBot ℤ) ≤ e


namespace MonskyPeriod

open Polynomial OMA.S_mo_317288

/-- Cube a recurrence in commuting operators over a ring of characteristic 3. -/
theorem triple {R : Type*} [CommRing R] [CharP R 3]
    (f : ℕ → R) (q : ℕ) (a b : R)
    (h : ∀ j, f (j + 3*q) = - a * f j + b * f (j + q)) (j : ℕ) :
    f (j + 9*q) = -(a^3) * f j + b^3 * f (j + 3*q) := by
  have h3 : (3 : R) = 0 := CharP.cast_eq_zero R 3
  have h6 := h (j + 6*q)
  have h4 := h (j + 4*q)
  have h33 := h (j + 3*q)
  have h2 := h (j + 2*q)
  have h1 := h (j + q)
  have h0 := h j
  ring_nf at h6 h4 h33 h2 h1 h0 ⊢
  linear_combination h6 + b*h4 - a*h33 + b^2*h2 - 2*a*b*h1 + a^2*h0 +
    (a^2*b*f (j+q) - a*b^2*f (j+q*2))*h3

/-- Exact recurrence at every power-of-three scale for the official basis. -/
theorem abasis_pow_three (k j : ℕ) :
    Abasis (j + 3 * 3^k) =
      -X^(9 * 3^k) * Abasis j + X^(3 * 3^k) * Abasis (j + 3^k) := by
  induction k generalizing j with
  | zero =>
    have h3 : (3 : (ZMod 3)[X]) = 0 := CharP.cast_eq_zero _ 3
    have h2 : (2 : (ZMod 3)[X]) = -1 := by linear_combination h3
    simp only [pow_zero, mul_one, Abasis, h2, neg_one_mul]
  | succ k ih =>
    have h := triple Abasis (3^k) (X^(9*3^k)) (X^(3*3^k)) ih j
    rw [← pow_mul, ← pow_mul] at h
    rw [pow_succ]
    convert h using 1 <;> ring_nf

theorem abasis_bound (j : ℕ) : (Abasis j).natDegree ≤ 3*j-2 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [Abasis]
    | 1 => simp [Abasis]
    | 2 => simp [Abasis]
    | t + 3 =>
      have hr := abasis_pow_three 0 t
      simp only [pow_zero, mul_one] at hr
      rw [hr]
      apply natDegree_add_le_of_degree_le
      · by_cases ht : t = 0
        · simp [ht, Abasis]
        · refine natDegree_mul_le.trans ?_
          rw [natDegree_neg, natDegree_X_pow]
          have := ih t (by omega)
          omega
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X_pow]
        have := ih (t+1) (by omega)
        omega

theorem a_add (f g : (ZMod 3)[X]) : A (f+g) = A f + A g := by
  unfold A
  apply sum_add_index <;> simp [add_smul]

theorem a_sum (s : Finset ℕ) (f : ℕ → (ZMod 3)[X]) :
    A (∑ i ∈ s, f i) = ∑ i ∈ s, A (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [A, sum_zero_index]
  | @insert i s hi ih => rw [Finset.sum_insert hi, a_add, ih, Finset.sum_insert hi]

theorem a_monomial (i : ℕ) (c : ZMod 3) :
    A (monomial i c) = c • Abasis (i/3) := by
  unfold A
  apply sum_monomial_index
  simp

theorem a_shift (q : ℕ) (f : (ZMod 3)[X]) :
    A (X^(3*q)*f) = ∑ i ∈ f.support, f.coeff i • Abasis (i/3+q) := by
  conv_lhs => rw [f.as_sum_support, Finset.mul_sum, a_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [X_pow_mul_monomial, a_monomial, show (i+3*q)/3 = i/3+q by omega]

/-- No degree or domain restriction is needed for the exact polynomial identity. -/
theorem a_pow_three (a : ℕ) (f : (ZMod 3)[X]) :
    A (X^(9*3^a)*f) + X^(9*3^a)*A f = X^(3*3^a)*A (X^(3*3^a)*f) := by
  have h := a_shift (3*3^a) f
  rw [show 3*(3*3^a) = 9*3^a by omega] at h
  rw [h, a_shift, A, sum_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [abasis_pow_three, mul_smul_comm, mul_smul_comm, ← smul_add]
  congr 1
  ring

theorem a_lt (k : ℕ) (f : (ZMod 3)[X]) (hf : InDomain f) (hk : f.natDegree ≤ k) :
    (A f).degree < (k : WithBot ℕ) := by
  rw [A, sum_def]
  refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
  intro i hi
  have hi' := hf i hi
  have hle := (le_natDegree_of_mem_supp i hi).trans hk
  have hb := abasis_bound (i/3)
  refine lt_of_le_of_lt (degree_smul_le _ _) (lt_of_le_of_lt degree_le_natDegree ?_)
  exact WithBot.coe_lt_coe.mpr (show (Abasis (i/3)).natDegree < k by omega)

/-- Above the Frobenius error band, the simultaneous translation is exact up to sign. -/
theorem a_error_lt (a k : ℕ) (f : (ZMod 3)[X]) (hf : InDomain f) (hk : f.natDegree ≤ k) :
    (A (X^(9*3^a)*f) + X^(9*3^a)*A f).degree < (↑(k+6*3^a : ℕ) : WithBot ℕ) := by
  rw [a_pow_three, a_shift, Finset.mul_sum]
  refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
  intro i hi
  have hi' := hf i hi
  have hle := (le_natDegree_of_mem_supp i hi).trans hk
  have hq : 0 < 3^a := Nat.pow_pos (by decide)
  rw [mul_smul_comm]
  refine lt_of_le_of_lt (degree_smul_le _ _) (lt_of_le_of_lt degree_le_natDegree ?_)
  refine WithBot.coe_lt_coe.mpr (show (X^(3*3^a) * Abasis (i/3+3^a)).natDegree < k+6*3^a from ?_)
  refine lt_of_le_of_lt natDegree_mul_le ?_
  rw [natDegree_X_pow]
  have hb := abasis_bound (i/3+3^a)
  omega

end MonskyPeriod

namespace MonskyPeriod

open Polynomial OMA.S_mo_317288

/-- Telescope all the way down to scale one, giving a wider leading-term band. -/
theorem error_tel (a k m t : ℕ) (f : (ZMod 3)[X])
    (hf : InDomain f) (hk : f.natDegree ≤ k) (hm : (A f).degree ≤ (m : WithBot ℕ))
    (hl : m+9*3^a ≤ t) (hr : 2*k+9*3^a+3 ≤ 2*t) :
    (A (X^(9*3^a)*f) + X^(9*3^a)*A f).degree < (t : WithBot ℕ) := by
  induction a generalizing t with
  | zero =>
    refine (a_error_lt 0 k f hf hk).trans_le (WithBot.coe_le_coe.mpr ?_)
    change k+6*3^0 ≤ t
    omega
  | succ a ih =>
    have hq : 0 < 3^a := Nat.pow_pos (by decide)
    have hmul : 3^(a+1) = 3^a*3 := pow_succ 3 a
    have he := ih (t-9*3^a) (by omega) (by omega)
    rw [a_pow_three, show 3*3^(a+1) = 9*3^a by omega]
    have rep : X^(9*3^a)*A (X^(9*3^a)*f) =
        (A (X^(9*3^a)*f) + X^(9*3^a)*A f) * X^(9*3^a) - A f * X^(18*3^a) := by
      rw [show 18*3^a = 9*3^a+9*3^a by omega, pow_add]
      ring
    rw [rep]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_mul_X_pow]
      have ht : (↑(9*3^a : ℕ) : WithBot ℕ) ≠ ⊥ := WithBot.coe_ne_bot
      have hx := WithBot.add_lt_add_right ht he
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : 9*3^a ≤ t)] at hx
      exact hx
    · rw [degree_mul_X_pow]
      refine (add_le_add hm le_rfl).trans_lt ?_
      rw [← Nat.cast_add]
      exact WithBot.coe_lt_coe.mpr (show m+18*3^a < t by omega)

theorem a_tel (a k n : ℕ) (f : (ZMod 3)[X])
    (hf : InDomain f) (hk : f.natDegree ≤ k)
    (hn : (n : WithBot ℕ) ≤ (A f).degree) (hg : 2*k+3 ≤ 2*n+9*3^a) :
    (A (X^(9*3^a)*f) + X^(9*3^a)*A f).degree < (A f).degree + ↑(9*3^a : ℕ) := by
  have hne : A f ≠ 0 := by
    intro hz
    rw [hz, degree_zero] at hn
    exact (WithBot.bot_lt_coe n).not_ge hn
  rw [degree_eq_natDegree hne, ← Nat.cast_add]
  have hn' : n ≤ (A f).natDegree := WithBot.coe_le_coe.mp (hn.trans degree_le_natDegree)
  exact error_tel a k (A f).natDegree _ f hf hk degree_le_natDegree le_rfl (by omega)

end MonskyPeriod


namespace MonskySplit

open Polynomial OMA.S_mo_317288

theorem shift_inDomain (q : ℕ) (g : (ZMod 3)[X]) (hg : InDomain g) :
    InDomain (X ^ (9*q) * g) := by
  intro n hn
  rw [mem_support_iff, coeff_X_pow_mul'] at hn
  by_cases hk : 9*q ≤ n
  · rw [if_pos hk] at hn
    have hmod := hg (n - 9*q) (mem_support_iff.mpr hn)
    omega
  · simp [hk] at hn

theorem split_shift (q k : ℕ) (f : (ZMod 3)[X]) (hf : InDomain f)
    (hdeg : f.degree = ((k+9*q : ℕ) : WithBot ℕ)) :
    ∃ g h : (ZMod 3)[X], f = X ^ (9*q) * g + h ∧
      InDomain g ∧ g.degree = (k : WithBot ℕ) ∧ InDomain h ∧
      h.degree < ((9*q : ℕ) : WithBot ℕ) := by
  let N := 9*q
  let g := f /ₘ X ^ N
  let h := f %ₘ X ^ N
  have hsplit : f = X ^ N * g + h := by
    simpa [g, h, add_comm] using (modByMonic_add_div f (X ^ N)).symm
  have hhdeg : h.degree < (N : WithBot ℕ) := by
    simpa [h] using degree_modByMonic_lt f (monic_X_pow (R := ZMod 3) N)
  have hgcoeff (n : ℕ) : g.coeff n = f.coeff (n+N) := by
    have hNN : N ≤ n + N := by omega
    have hhcoeff : h.coeff (n+N) = 0 :=
      coeff_eq_zero_of_degree_lt (hhdeg.trans_le (WithBot.coe_le_coe.mpr hNN))
    conv_rhs => rw [hsplit]
    rw [coeff_add, coeff_X_pow_mul, hhcoeff, add_zero]
  have hgin : InDomain g := by
    intro n hn
    rw [mem_support_iff, hgcoeff] at hn
    have hmod := hf (n+N) (mem_support_iff.mpr hn)
    dsimp [N] at hmod
    omega
  have hhin : InDomain h := by
    intro n hn
    have hnz : h.coeff n ≠ 0 := mem_support_iff.mp hn
    have hlt : n < N := WithBot.coe_lt_coe.mp ((le_degree_of_ne_zero hnz).trans_lt hhdeg)
    apply hf n
    rw [mem_support_iff, hsplit, coeff_add, coeff_X_pow_mul', if_neg (not_le_of_gt hlt), zero_add]
    exact hnz
  have hsub : f - h = X ^ N * g := sub_eq_iff_eq_add.mpr hsplit
  have hshiftdeg : (X ^ N * g).degree = f.degree := by
    rw [← hsub]
    apply degree_sub_eq_left_of_degree_lt
    refine hhdeg.trans_le ?_
    rw [hdeg]
    exact WithBot.coe_le_coe.mpr (by dsimp [N]; omega)
  have hgnz : g ≠ 0 := by
    intro hg
    rw [hg, mul_zero, degree_zero, hdeg] at hshiftdeg
    exact WithBot.bot_ne_coe hshiftdeg
  have hgne := degree_eq_natDegree hgnz
  rw [mul_comm, degree_mul_X_pow, hdeg, hgne] at hshiftdeg
  have hgEq : ((g.natDegree + N : ℕ) : WithBot ℕ) = ((k+9*q : ℕ) : WithBot ℕ) :=
    (WithBot.coe_add g.natDegree N).trans hshiftdeg
  have hgnat : g.natDegree = k := by
    have := WithBot.coe_injective hgEq
    dsimp [N] at this
    omega
  exact ⟨g, h, hsplit, hgin, hgne.trans (congrArg (fun n : ℕ => (n : WithBot ℕ)) hgnat),
    hhin, hhdeg⟩

end MonskySplit



namespace MonskyTranslationTel

open Polynomial OMA.S_mo_317288

theorem output_degree
  (aAdd : ∀ f g : (ZMod 3)[X], A (f + g) = A f + A g)
  (aLt : ∀ (k : ℕ) (f : (ZMod 3)[X]), InDomain f → f.natDegree ≤ k →
    (A f).degree < (k : WithBot ℕ))
  (aTel : ∀ (a k n : ℕ) (f : (ZMod 3)[X]),
      InDomain f → f.natDegree ≤ k → (n : WithBot ℕ) ≤ (A f).degree →
      2 * k + 3 ≤ 2 * n + 9 * 3 ^ a → (A (X ^ (9 * 3 ^ a) * f) + X ^ (9 * 3 ^ a) * A f).degree <
        (A f).degree + ↑(9 * 3 ^ a : ℕ))
    (a k n : ℕ) (g r : (ZMod 3)[X])
    (hg : InDomain g) (hgdeg : g.degree = ↑k)
    (hr : InDomain r) (hrdeg : r.degree < ↑(9 * 3 ^ a : ℕ))
    (hn : (n : WithBot ℕ) ≤ (A g).degree)
    (gap : 2 * k + 3 ≤ 2 * n + 9 * 3 ^ a) :
    (A (X ^ (9 * 3 ^ a) * g + r)).degree = (A g).degree + ↑(9 * 3 ^ a : ℕ) := by
  have gNat : g.natDegree ≤ k := Polynomial.natDegree_le_of_degree_le hgdeg.le
  have rNat : r.natDegree ≤ 9 * 3 ^ a :=
    Polynomial.natDegree_le_of_degree_le hrdeg.le
  have rem := aLt (9 * 3 ^ a) r hr rNat
  have leadEq : (-(X ^ (9 * 3 ^ a) * A g)).degree =
      (A g).degree + ↑(9 * 3 ^ a : ℕ) := by
    rw [degree_neg, mul_comm, degree_mul_X_pow]
  have leadGe : (↑(n + 9 * 3 ^ a) : WithBot ℕ) ≤
      (-(X ^ (9 * 3 ^ a) * A g)).degree := by
    rw [leadEq]
    exact (WithBot.coe_add n (9 * 3 ^ a)).trans_le (add_le_add_left hn _)
  have errLt : (A (X ^ (9 * 3 ^ a) * g) + X ^ (9 * 3 ^ a) * A g).degree <
      (-(X ^ (9 * 3 ^ a) * A g)).degree := by
    rw [leadEq]
    exact aTel a k n g hg gNat hn gap
  have remLt : (A r).degree < (-(X ^ (9 * 3 ^ a) * A g)).degree :=
    rem.trans_le ((WithBot.coe_le_coe.mpr (by omega :
      9 * 3 ^ a ≤ n + 9 * 3 ^ a)).trans leadGe)
  have rep : A (X ^ (9 * 3 ^ a) * g + r) =
      -(X ^ (9 * 3 ^ a) * A g) +
        ((A (X ^ (9 * 3 ^ a) * g) + X ^ (9 * 3 ^ a) * A g) + A r) := by
    rw [aAdd]
    abel
  rw [rep, degree_add_eq_left_of_degree_lt
    ((degree_add_le _ _).trans_lt (max_lt errLt remLt)), leadEq]

theorem one_step_nat
    (aAdd : ∀ f g : (ZMod 3)[X], A (f + g) = A f + A g)
    (aLt : ∀ (k : ℕ) (f : (ZMod 3)[X]), InDomain f → f.natDegree ≤ k →
      (A f).degree < (k : WithBot ℕ))
    (aTel : ∀ (a k n : ℕ) (f : (ZMod 3)[X]),
      InDomain f → f.natDegree ≤ k → (n : WithBot ℕ) ≤ (A f).degree →
      2 * k + 3 ≤ 2 * n + 9 * 3 ^ a → (A (X ^ (9 * 3 ^ a) * f) + X ^ (9 * 3 ^ a) * A f).degree <
        (A f).degree + ↑(9 * 3 ^ a : ℕ))
    (splitShift : ∀ (q k : ℕ) (f : (ZMod 3)[X]), InDomain f →
      f.degree = ↑(k + 9 * q) →
        ∃ g r, f = X ^ (9 * q) * g + r ∧ InDomain g ∧ g.degree = ↑k ∧
          InDomain r ∧ r.degree < ↑(9 * q))
    (shiftInDomain : ∀ (q : ℕ) (g : (ZMod 3)[X]), InDomain g →
      InDomain (X ^ (9 * q) * g))
    (a k n : ℕ)
    (h : IsLeast (degSet k) (↑(n : ℤ) : WithBot ℤ))
    (gap : 2 * k + 3 ≤ 2 * n + 9 * 3 ^ a) :
    IsLeast (degSet (k + 9 * 3 ^ a)) (↑((n : ℤ) + 9 * ((3 ^ a : ℕ) : ℤ)) : WithBot ℤ) := by
  have castMono : ∀ {a b : ℕ}, (a : ℤ) ≤ (b : ℤ) ↔ a ≤ b := by
    intro a b
    exact Int.ofNat_le
  have castShift : (n : ℤ) + 9 * ((3 ^ a : ℕ) : ℤ) = ((n + 9 * 3 ^ a : ℕ) : ℤ) := by
    push_cast
    norm_num
  rw [castShift]
  constructor
  · obtain ⟨g, hg, hgdeg, hout⟩ := h.1
    have hnLe : (n : WithBot ℕ) ≤ (A g).degree :=
      (WithBot.map_le_iff (fun d : ℕ => (d : ℤ)) castMono).mp (by simpa using hout.le)
    have hnGe : (A g).degree ≤ (n : WithBot ℕ) :=
      (WithBot.map_le_iff (fun d : ℕ => (d : ℤ)) castMono).mp (by simpa using hout.ge)
    have hz : InDomain (0 : (ZMod 3)[X]) := by simp [InDomain]
    have hd : (0 : (ZMod 3)[X]).degree < (↑(9 * 3 ^ a : ℕ) : WithBot ℕ) := by
      rw [degree_zero]
      exact WithBot.bot_lt_coe _
    have hs := output_degree aAdd aLt aTel a k n g 0 hg hgdeg hz hd hnLe gap
    refine ⟨X ^ (9 * 3 ^ a) * g, shiftInDomain (3 ^ a) g hg, ?_, ?_⟩
    · rw [mul_comm, degree_mul_X_pow, hgdeg]
      exact (WithBot.coe_add k (9 * 3 ^ a)).symm
    · rw [add_zero, le_antisymm hnGe hnLe] at hs
      have hss := hs.trans (WithBot.coe_add n (9 * 3 ^ a)).symm
      rw [hss, WithBot.map_coe]
  · intro d hd
    obtain ⟨f, hf, hfdeg, hout⟩ := hd
    obtain ⟨g, r, heq, hg, hgdeg, hr, hrdeg⟩ := splitShift (3 ^ a) k f hf hfdeg
    have hmem : (A g).degree.map (fun m : ℕ => (m : ℤ)) ∈ degSet k := ⟨g, hg, hgdeg, rfl⟩
    have hnLe : (n : WithBot ℕ) ≤ (A g).degree :=
      (WithBot.map_le_iff (fun d : ℕ => (d : ℤ)) castMono).mp (by simpa using h.2 hmem)
    have hs := output_degree aAdd aLt aTel a k n g r hg hgdeg hr hrdeg hnLe gap
    rw [hout, heq, hs]
    have hb : (↑(n + 9 * 3 ^ a) : WithBot ℕ) ≤ (A g).degree + ↑(9 * 3 ^ a : ℕ) :=
      (WithBot.coe_add n (9 * 3 ^ a)).trans_le (add_le_add_left hnLe _)
    have hz := (WithBot.map_le_iff (fun d : ℕ => (d : ℤ)) castMono).mpr hb
    exact hz

theorem one_step_with
    (aAdd : ∀ f g : (ZMod 3)[X], A (f + g) = A f + A g)
    (aLt : ∀ (k : ℕ) (f : (ZMod 3)[X]), InDomain f → f.natDegree ≤ k →
      (A f).degree < (k : WithBot ℕ))
    (aTel : ∀ (a k n : ℕ) (f : (ZMod 3)[X]),
      InDomain f → f.natDegree ≤ k → (n : WithBot ℕ) ≤ (A f).degree →
      2 * k + 3 ≤ 2 * n + 9 * 3 ^ a → (A (X ^ (9 * 3 ^ a) * f) + X ^ (9 * 3 ^ a) * A f).degree <
        (A f).degree + ↑(9 * 3 ^ a : ℕ))
    (splitShift : ∀ (q k : ℕ) (f : (ZMod 3)[X]), InDomain f →
      f.degree = ↑(k + 9 * q) →
        ∃ g r, f = X ^ (9 * q) * g + r ∧ InDomain g ∧ g.degree = ↑k ∧
          InDomain r ∧ r.degree < ↑(9 * q))
    (shiftInDomain : ∀ (q : ℕ) (g : (ZMod 3)[X]), InDomain g →
      InDomain (X ^ (9 * q) * g))
    (a j : ℕ) (e : ℤ)
    (h : IsLeast (degSet (3 * j + 1)) (↑e : WithBot ℤ))
    (gap : 2 * (3 * (j : ℤ) + 1) + 3 ≤ 2 * e + 9 * ((3 ^ a : ℕ) : ℤ)) :
    IsLeast (degSet (3 * j + 1 + 9 * 3 ^ a)) (↑(e + 9 * ((3 ^ a : ℕ) : ℤ)) : WithBot ℤ) := by
  obtain ⟨f, hf, hfdeg, hout⟩ := h.1
  cases hd : (A f).degree with
  | bot => simp [hd] at hout
  | coe n =>
    have he : e = (n : ℤ) := by simpa [hd] using hout
    subst e
    apply one_step_nat aAdd aLt aTel splitShift shiftInDomain a (3 * j + 1) n h
    exact_mod_cast gap

end MonskyTranslationTel


namespace MonskyDomain

open Polynomial OMA.S_mo_317288

private theorem domain_add {f g : (ZMod 3)[X]} (hf : InDomain f) (hg : InDomain g) :
    InDomain (f + g) := by
  intro i hi
  rcases Finset.mem_union.mp (support_add hi) with hi | hi
  · exact hf i hi
  · exact hg i hi

private theorem domain_smul (c : ZMod 3) {f : (ZMod 3)[X]} (hf : InDomain f) :
    InDomain (c • f) := by
  intro i hi
  exact hf i (support_smul c f hi)

private theorem domain_shift (q : ℕ) {f : (ZMod 3)[X]} (hf : InDomain f) :
    InDomain (X ^ (3 * q) * f) := by
  intro i hi
  rw [mem_support_iff, coeff_X_pow_mul'] at hi
  by_cases he : 3 * q ≤ i
  · rw [if_pos he] at hi
    have h := hf (i - 3 * q) (mem_support_iff.mpr hi)
    omega
  · simp [he] at hi

private theorem domain_mul_pow (n : ℕ) (hn : n % 3 = 1) :
    InDomain ((X : (ZMod 3)[X]) ^ n) := by
  intro i hi
  rw [support_X_pow, Finset.mem_singleton] at hi
  rwa [hi]

theorem abasis_domain (j : ℕ) : InDomain (Abasis j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [Abasis, InDomain]
    | 1 =>
      simpa [Abasis] using domain_mul_pow 1 (by decide)
    | 2 =>
      simpa [Abasis] using domain_mul_pow 4 (by decide)
    | t + 3 =>
      have h₂ : (2 : (ZMod 3)[X]) = C (2 : ZMod 3) := by
        exact (map_ofNat (C : ZMod 3 →+* (ZMod 3)[X]) 2).symm
      rw [Abasis, h₂, mul_assoc, C_mul']
      exact domain_add (domain_smul 2 (domain_shift 3 (ih t (by omega))))
        (domain_shift 1 (ih (t + 1) (by omega)))

private theorem domain_sum (s : Finset ℕ) (f : ℕ → (ZMod 3)[X])
    (hf : ∀ i ∈ s, InDomain (f i)) : InDomain (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [InDomain]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact domain_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem a_domain (f : (ZMod 3)[X]) : InDomain (A f) := by
  rw [A, sum_def]
  exact domain_sum _ _ (fun i _ => domain_smul _ (abasis_domain (i / 3)))

theorem column_cases (n : ℕ) :
    ⊥ ∈ degSet (9 * n + 1) ∨
      ∃ j : ℕ, IsLeast (degSet (9 * n + 1)) (↑(3 * (j : ℤ) + 1) : WithBot ℤ) := by
  classical
  by_cases hb : ⊥ ∈ degSet (9 * n + 1)
  · exact Or.inl hb
  have finite_repr (d : WithBot ℤ) (hd : d ∈ degSet (9 * n + 1)) :
      ∃ j : ℕ, d = (↑(3 * (j : ℤ) + 1) : WithBot ℤ) := by
    obtain ⟨f, hf, hfd, he⟩ := hd
    have hnz : A f ≠ 0 := by
      intro hz
      exact hb ⟨f, hf, hfd, by simp [hz]⟩
    let m := (A f).natDegree
    have hm : m % 3 = 1 := a_domain f m (natDegree_mem_support_of_nonzero hnz)
    have heq : m = 3 * (m / 3) + 1 := by omega
    refine ⟨m / 3, ?_⟩
    rw [he, degree_eq_natDegree hnz]
    change (↑(m : ℤ) : WithBot ℤ) = ↑(3 * ((m / 3 : ℕ) : ℤ) + 1)
    apply congrArg (fun x : ℤ => (x : WithBot ℤ))
    exact_mod_cast heq
  let input : (ZMod 3)[X] := X ^ (9 * n + 1)
  have hInput (d : WithBot ℤ) (h : d = (A input).degree.map (fun d : ℕ => (d : ℤ))) :
      d ∈ degSet (9 * n + 1) :=
    ⟨input, domain_mul_pow _ (by omega), degree_X_pow (9 * n + 1), h⟩
  let p : ℕ → Prop := fun j => (↑(3 * (j : ℤ) + 1) : WithBot ℤ) ∈ degSet (9 * n + 1)
  have hex : ∃ j, p j := by
    obtain ⟨j, he⟩ := finite_repr _ (hInput _ rfl)
    exact ⟨j, hInput _ he.symm⟩
  let j := Nat.find hex
  refine Or.inr ⟨j, Nat.find_spec hex, ?_⟩
  intro d hd
  obtain ⟨k, rfl⟩ := finite_repr d hd
  have hle : j ≤ k := Nat.find_min' hex hd
  apply WithBot.coe_le_coe.mpr
  have hle' : (j : ℤ) ≤ (k : ℤ) := by exact_mod_cast hle
  omega

end MonskyDomain


namespace MonskyUnique

open Polynomial OMA.S_mo_317288

private theorem least_A_add (f g : (ZMod 3)[X]) : A (f + g) = A f + A g := by
  unfold A
  exact sum_add_index _ _ _ (by simp) (by simp [add_smul])

private theorem least_A_smul (a : ZMod 3) (f : (ZMod 3)[X]) : A (a • f) = a • A f := by
  unfold A
  rw [sum_smul_index _ _ _ (by simp), Polynomial.smul_sum]
  simp only [mul_smul]

private theorem least_not_lt {k l : ℕ} {e : ℤ}
    (hlt : k < l) (hk : IsLeast (degSet k) (e : WithBot ℤ))
    (hl : IsLeast (degSet l) (e : WithBot ℤ)) : False := by
  obtain ⟨f, hf, hfd, hef⟩ := hk.1
  obtain ⟨g, hg, hgd, heg⟩ := hl.1
  have hmono : StrictMono (fun d : ℕ => (d : ℤ)) := by
    intro d₁ d₂ hd
    exact Int.ofNat_lt.mpr hd
  have hsame : (A g).degree = (A f).degree :=
    hmono.withBot_map.injective (heg.symm.trans hef)
  have hfnz : A f ≠ 0 := by
    intro h
    simp [h] at hef
  have hgnz : A g ≠ 0 := by
    intro h
    simp [h] at heg
  have hlcf := leadingCoeff_ne_zero.mpr hfnz
  have hlcg := leadingCoeff_ne_zero.mpr hgnz
  let c := (A g).leadingCoeff / (A f).leadingCoeff
  have hc : c ≠ 0 := div_ne_zero hlcg hlcf
  let h := g - c • f
  have hdin : h.degree = (l : WithBot ℕ) := by
    dsimp [h]
    rw [degree_sub_eq_left_of_degree_lt, hgd]
    refine (degree_smul_le _ _).trans_lt ?_
    rw [hfd, hgd]
    exact WithBot.coe_lt_coe.mpr hlt
  have hdom : InDomain h := by
    intro n hn
    by_contra hmod
    have hfc : f.coeff n = 0 :=
      not_not.mp fun h => hmod (hf n (mem_support_iff.mpr h))
    have hgc : g.coeff n = 0 :=
      not_not.mp fun h => hmod (hg n (mem_support_iff.mpr h))
    apply (mem_support_iff.mp hn)
    simp [h, coeff_sub, coeff_smul, hfc, hgc]
  have hA : A h = A g - c • A f := by
    dsimp [h]
    simp only [sub_eq_add_neg, ← neg_smul, least_A_add, least_A_smul]
  have hsdeg : (c • A f).degree = (A g).degree := by
    rw [smul_eq_C_mul, degree_C_mul hc, hsame]
  have hslc : (c • A f).leadingCoeff = (A g).leadingCoeff := by
    rw [smul_eq_C_mul, leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hc)]
    exact div_mul_cancel₀ _ hlcf
  have hltout : (A h).degree < (A g).degree := by
    rw [hA]
    exact (A g).degree_sub_lt_left hsdeg.symm hgnz hslc.symm
  have hltmap : (A h).degree.map (fun d : ℕ => (d : ℤ)) < (e : WithBot ℤ) := by
    rw [heg]
    exact hmono.withBot_map hltout
  exact (not_lt_of_ge (hl.2 ⟨h, hdom, hdin, rfl⟩)) hltmap

/-- A finite least output degree can occur for only one exact input degree. -/
theorem least_inj {k l : ℕ} {e : ℤ}
    (hk : IsLeast (degSet k) (e : WithBot ℤ))
    (hl : IsLeast (degSet l) (e : WithBot ℤ)) : k = l := by
  rcases lt_trichotomy k l with h | h | h
  · exact (least_not_lt h hk hl).elim
  · exact h
  · exact (least_not_lt h hl hk).elim

end MonskyUnique


namespace MonskyOrdinary

open Polynomial OMA.S_mo_317288

private theorem small_image (f : (ZMod 3)[X]) (hf : InDomain f) (hd : f.natDegree ≤ 7) :
    A f = monomial 1 (f.coeff 4) + monomial 4 (f.coeff 7) := by
  have hs : f.support ⊆ ({1, 4, 7} : Finset ℕ) := by
    intro i hi
    have hr := hf i hi
    have hb := (le_natDegree_of_mem_supp i hi).trans hd
    simp
    omega
  rw [A, sum_def]
  calc
    _ = ∑ i ∈ ({1, 4, 7} : Finset ℕ), f.coeff i • Abasis (i / 3) :=
      Finset.sum_subset hs fun i _ hi => by simp [notMem_support_iff.mp hi]
    _ = _ := by
      simp [Abasis, smul_eq_C_mul, C_mul_X_eq_monomial, C_mul_X_pow_eq_monomial]

private theorem top_coeff {f : (ZMod 3)[X]} {k : ℕ} (hd : f.degree = ↑k) :
    f.coeff k ≠ 0 := by
  have hn : f ≠ 0 := by
    intro h
    simp [h] at hd
  rw [← natDegree_eq_of_degree_eq_some hd, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hn

private theorem image_degree_four {f : (ZMod 3)[X]} (hf : InDomain f)
    (hd : f.degree = (4 : WithBot ℕ)) : (A f).degree = 1 := by
  have hn : f.natDegree = 4 := natDegree_eq_of_degree_eq_some hd
  have hz : f.coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [small_image f hf (by omega), hz, monomial_zero_right, add_zero]
  exact degree_monomial 1 (top_coeff hd)

private theorem image_degree_seven {f : (ZMod 3)[X]} (hf : InDomain f)
    (hd : f.degree = (7 : WithBot ℕ)) : (A f).degree = 4 := by
  have hn : f.natDegree = 7 := natDegree_eq_of_degree_eq_some hd
  have h7 : (monomial 4 (f.coeff 7) : (ZMod 3)[X]).degree = 4 :=
    degree_monomial 4 (top_coeff hd)
  rw [small_image f hf (by omega), degree_add_eq_right_of_degree_lt _]
  · exact h7
  · rw [h7]
    exact (degree_monomial_le 1 _).trans_lt (by decide : (1 : WithBot ℕ) < 4)

private theorem base_zero : IsLeast (degSet 4) (↑(1 : ℤ) : WithBot ℤ) := by
  have hdom : InDomain (X ^ 4 : (ZMod 3)[X]) := by
    intro i hi
    rw [support_X_pow, Finset.mem_singleton] at hi
    subst i
    decide
  have hdeg : (X ^ 4 : (ZMod 3)[X]).degree = 4 := degree_X_pow 4
  refine ⟨⟨X ^ 4, hdom, hdeg, ?_⟩, ?_⟩
  · rw [image_degree_four hdom hdeg]
    rfl
  · rintro d ⟨f, hf, hd, rfl⟩
    rw [image_degree_four hf hd]
    exact le_rfl

private theorem base_one : IsLeast (degSet 7) (↑(4 : ℤ) : WithBot ℤ) := by
  have hdom : InDomain (X ^ 7 : (ZMod 3)[X]) := by
    intro i hi
    rw [support_X_pow, Finset.mem_singleton] at hi
    subst i
    decide
  have hdeg : (X ^ 7 : (ZMod 3)[X]).degree = 7 := degree_X_pow 7
  refine ⟨⟨X ^ 7, hdom, hdeg, ?_⟩, ?_⟩
  · rw [image_degree_seven hdom hdeg]
    rfl
  · rintro d ⟨f, hf, hd, rfl⟩
    rw [image_degree_seven hf hd]
    exact le_rfl

private theorem advance_three (j : ℕ)
    (h : IsLeast (degSet (3 * (j + 1) + 1)) (↑(3 * (j : ℤ) + 1) : WithBot ℤ)) :
    IsLeast (degSet (3 * (j + 3 + 1) + 1))
      (↑(3 * ((j + 3 : ℕ) : ℤ) + 1) : WithBot ℤ) := by
  have hg : 2 * (3 * ((j + 1 : ℕ) : ℤ) + 1) + 3 ≤
      2 * (3 * (j : ℤ) + 1) + 9 * ((3 ^ (0 : ℕ) : ℕ) : ℤ) := by
    push_cast
    omega
  have hn := MonskyTranslationTel.one_step_with MonskyPeriod.a_add MonskyPeriod.a_lt
    MonskyPeriod.a_tel MonskySplit.split_shift MonskySplit.shift_inDomain
    0 (j + 1) (3 * (j : ℤ) + 1) h hg
  convert hn using 2 <;> simp only [pow_zero, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] <;> ring

/-- Every ordinary output row is occupied at the next input column. -/
theorem ordinary (j : ℕ) (h : j % 3 ≠ 2) :
    IsLeast (degSet (3 * (j + 1) + 1)) (↑(3 * (j : ℤ) + 1) : WithBot ℤ) := by
  let r := j % 3
  have hr : r = 0 ∨ r = 1 := by dsimp [r]; omega
  have hj : j = r + 3 * (j / 3) := by dsimp [r]; omega
  have hp (q : ℕ) : IsLeast (degSet (3 * (r + 3 * q + 1) + 1))
      (↑(3 * ((r + 3 * q : ℕ) : ℤ) + 1) : WithBot ℤ) := by
    induction q with
    | zero =>
      rcases hr with h0 | h1
      · simpa [h0] using base_zero
      · simpa [h1] using base_one
    | succ q ih =>
      rw [show r + 3 * (q + 1) = r + 3 * q + 3 by omega]
      exact advance_three _ ih
  simpa only [← hj] using hp (j / 3)

end MonskyOrdinary

section

private theorem cases_digits (n : ℕ) :
    (∃ l : List ℕ, (∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) ∧ n = List.foldr (fun (s x : ℕ) => 9*x+s) 0 l) ∨
    (∃ (l : List ℕ) (r u : ℕ), (∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) ∧ (r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8) ∧ n = List.foldr (fun (s x : ℕ) => 9*x+s) (9*u+r) l) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact Or.inl ⟨[], by simp, hn⟩
    let s := n % 9
    have hs : n = 9*(n/9)+s := by dsimp [s]; omega
    by_cases h : s = 0 ∨ s = 1 ∨ s = 3
    · rcases ih (n/9) (by omega) with ⟨l, hl, he⟩ | ⟨l, r, u, hl, hr, he⟩
      · exact Or.inl ⟨s::l, by simpa using And.intro h hl, by simp only [List.foldr_cons]; omega⟩
      · exact Or.inr ⟨s::l, r, u, by simpa using And.intro h hl, hr, by simp only [List.foldr_cons]; omega⟩
    · exact Or.inr ⟨[], s, n/9, by simp, by dsimp [s] at *; omega, hs⟩

private theorem append_high (l : List ℕ) (u v : ℕ) :
    List.foldr (fun (s x : ℕ) => 9*x+s) (u+v) l = (List.foldr (fun (s x : ℕ) => 9*x+s) u l) + 9^l.length * v := by
  induction l with
  | nil => simp
  | cons s l ih => simp only [List.foldr_cons, List.length_cons, ih, pow_succ]; ring

private theorem gap_bound (l : List ℕ) (g : ℤ) :
    8*(List.foldr (fun (s : ℕ) (x : ℤ) => 9*x + (if s=1 then -2 else 1)) g l)+1 ≤ (8*g+1)*9^l.length := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    split <;> linarith

private theorem translate_many (hs : ∀ (a j : ℕ) (e : ℤ), IsLeast (degSet (3*j+1)) (↑e : WithBot ℤ) →
    (2*(3*(j:ℤ)+1)+3 ≤ 2*e+9*((3^a:ℕ):ℤ)) →
    IsLeast (degSet (3*j+1+9*3^a)) (↑(e+9*((3^a:ℕ):ℤ)) : WithBot ℤ)) (n a : ℕ) (g : ℤ)
    (hg : 6*g+3 ≤ 9*(3:ℤ)^a)
    (h : IsLeast (degSet (9*n+1)) (↑(9*(n:ℤ)+1-3*g) : WithBot ℤ)) (v : ℕ) :
    let m := n+3^a*v
    IsLeast (degSet (9*m+1)) (↑(9*(m:ℤ)+1-3*g) : WithBot ℤ) := by
  dsimp only
  induction v with
  | zero => simpa using h
  | succ v ih =>
    let m := n+3^a*v
    have hi : IsLeast (degSet (3*(3*m)+1)) (↑(9*(m:ℤ)+1-3*g) : WithBot ℤ) := by
      rw [show 3*(3*m) = 9*m by ring]; exact ih
    have hx := hs a (3*m) (9*(m:ℤ)+1-3*g) hi (by push_cast; linarith)
    rw [show n+3^a*(v+1) = m+3^a by dsimp [m]; ring]
    rw [show 9*(m+3^a)+1 = 3*(3*m)+1+9*3^a by ring,
        show 9*((m+3^a:ℕ):ℤ)+1-3*g = (9*(m:ℤ)+1-3*g)+9*((3^a:ℕ):ℤ) by push_cast; ring]
    exact hx

private theorem seeds_extend (hs : ∀ (a j : ℕ) (e : ℤ), IsLeast (degSet (3*j+1)) (↑e : WithBot ℤ) →
    (2*(3*(j:ℤ)+1)+3 ≤ 2*e+9*((3^a:ℕ):ℤ)) →
    IsLeast (degSet (3*j+1+9*3^a)) (↑(e+9*((3^a:ℕ):ℤ)) : WithBot ℤ)) (h : H1) (hh : H2)
    (l : List ℕ) (r u : ℕ) (hl : ∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) (hr : r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8) :
    let n := List.foldr (fun (s x : ℕ) => 9*x+s) (9*u+r) l
    let g := List.foldr (fun (s : ℕ) (x : ℤ) => 9*x + (if s=1 then -2 else 1)) (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) l
    IsLeast (degSet (9*n+1)) (↑(9*(n:ℤ)+1-3*g) : WithBot ℤ) := by
  let g := List.foldr (fun (s : ℕ) (x : ℤ) => 9*x + (if s=1 then -2 else 1)) (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) l
  have hp : 1 ≤ (9:ℤ)^l.length := by
    have : 0 < (9:ℤ)^l.length := by positivity
    omega
  have aux (b t v : ℕ) (ht : t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 7)
      (hu : 9*u+r = t+3^b*v)
      (he : (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) = (if t=6 then (10:ℤ) else if t=4 ∨ t=7 then 7 else 4))
      (hg : 6*g+3 ≤ 9*((9:ℤ)^l.length * 3^b)) :
      let n := List.foldr (fun (s x : ℕ) => 9*x+s) (9*u+r) l
      IsLeast (degSet (9*n+1)) (↑(9*(n:ℤ)+1-3*g) : WithBot ℤ) := by
    have hx : 6*g+3 ≤ 9*(3:ℤ)^(2*l.length+b) := by
      rw [pow_add, pow_mul, show (3:ℤ)^2=9 by norm_num]; exact hg
    have hupp := h l t hl ht
    have hlow := hh l t hl ht
    rw [← he] at hupp hlow
    obtain ⟨e, he', hle⟩ := hupp
    have ht' : IsLeast (degSet (9*(List.foldr (fun (s x : ℕ) => 9*x+s) t l)+1))
        (↑(9*((List.foldr (fun (s x : ℕ) => 9*x+s) t l : ℕ):ℤ)+1-3*g) : WithBot ℤ) :=
      ⟨(le_antisymm hle (hlow e he')) ▸ he', hlow⟩
    have hy := translate_many hs (List.foldr (fun (s x : ℕ) => 9*x+s) t l) (2*l.length+b) g hx ht' v
    rw [hu, append_high, ← mul_assoc]
    rw [pow_add, pow_mul, show (3:ℕ)^2=9 by norm_num] at hy
    exact hy
  have hb : 8*g+1 ≤ (8*(if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4)+1)*9^l.length := gap_bound l _
  by_cases he : r = 5 ∨ r = 8
  · have hrb : (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) = 4 := by rcases he with e | e <;> simp [e]
    rw [hrb] at hb
    apply aux 1 2 (3*u+r/3) (by simp) (by norm_num; omega) (by simpa using hrb)
    norm_num
    linarith
  · apply aux 2 r u (by omega) (by norm_num; omega) rfl
    split at hb
    · linarith
    · split at hb <;> linarith

-- Every compressed row 3*y+2 has an owner with a regular digit.
private theorem owners (y : ℕ) :
    ∃ (l : List ℕ) (r u : ℕ), (∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) ∧ (r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8) ∧
      3*((List.foldr (fun (s x : ℕ) => 9*x+s) (9*u+r) l : ℕ):ℤ) - (List.foldr (fun (s : ℕ) (x : ℤ) => 9*x + (if s=1 then -2 else 1)) (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) l) = 3*(y:ℤ)+2 := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases ht : y % 9 = 5 ∨ y % 9 = 7 ∨ y % 9 = 8
    · obtain ⟨l, r, u, hl, hr, hp⟩ := ih (y/9) (by omega)
      have aux (s : ℕ) (hs : s = 0 ∨ s = 1 ∨ s = 3)
          (he : 3*(y:ℤ)+2 = 9*(3*((y/9:ℕ):ℤ)+2)+3*(s:ℤ)-(if s=1 then -2 else 1)) :
          ∃ (l : List ℕ) (r u : ℕ), (∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) ∧ (r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8) ∧
            3*((List.foldr (fun (s x : ℕ) => 9*x+s) (9*u+r) l : ℕ):ℤ) - (List.foldr (fun (s : ℕ) (x : ℤ) => 9*x + (if s=1 then -2 else 1)) (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) l) = 3*(y:ℤ)+2 := by
        refine ⟨s::l, r, u, by simpa using And.intro hs hl, hr, ?_⟩
        simp only [List.foldr_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        rw [he, ← hp]
        ring
      rcases ht with h5 | h7 | h8
      · exact aux 0 (by simp) (by norm_num; omega)
      · exact aux 1 (by simp) (by norm_num; omega)
      · exact aux 3 (by simp) (by norm_num; omega)
    · have hc : y%9=0 ∨ y%9=1 ∨ y%9=2 ∨ y%9=3 ∨ y%9=4 ∨ y%9=6 := by omega
      rcases hc with h0 | h1 | h2 | h3 | h4 | h6
      · exact ⟨[], 2, y/9, by simp, by simp, by norm_num; omega⟩
      · exact ⟨[], 4, y/9, by simp, by simp, by norm_num; omega⟩
      · exact ⟨[], 6, y/9, by simp, by simp, by norm_num; omega⟩
      · exact ⟨[], 5, y/9, by simp, by simp, by norm_num; omega⟩
      · exact ⟨[], 7, y/9, by simp, by simp, by norm_num; omega⟩
      · exact ⟨[], 8, y/9, by simp, by simp, by norm_num; omega⟩

private theorem disjoint_digits (l v : List ℕ) (r u : ℕ)
    (hl : ∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) (hv : ∀ s ∈ v, s=0 ∨ s=1 ∨ s=3) (hr : r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8) :
    List.foldr (fun (s x : ℕ) => 9*x+s) 0 v ≠ List.foldr (fun (s x : ℕ) => 9*x+s) (9*u+r) l := by
  induction l generalizing v with
  | nil =>
    cases v with
    | nil => simp only [List.foldr_nil]; omega
    | cons a v =>
      have ha := hv a (by simp)
      simp only [List.foldr_nil, List.foldr_cons]
      omega
  | cons b l ih =>
    have hb := hl b (by simp)
    have hl' : ∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3 := fun x hx => hl x (by simp [hx])
    cases v with
    | nil =>
      have hh := ih [] hl' (by simp)
      simp only [List.foldr_nil, List.foldr_cons] at hh ⊢
      omega
    | cons a v =>
      have ha := hv a (by simp)
      have hh := ih v hl' (fun x hx => hv x (by simp [hx]))
      simp only [List.foldr_cons]
      omega

-- If the exceptional input produced any finite minimum it would
-- duplicate an occupied row, impossible by leading coefficient cancellation.
private theorem exceptional (hs : ∀ (a j : ℕ) (e : ℤ), IsLeast (degSet (3*j+1)) (↑e : WithBot ℤ) →
    (2*(3*(j:ℤ)+1)+3 ≤ 2*e+9*((3^a:ℕ):ℤ)) →
    IsLeast (degSet (3*j+1+9*3^a)) (↑(e+9*((3^a:ℕ):ℤ)) : WithBot ℤ)) (h : H1) (hh : H2)
    (hc : ∀ n : ℕ, ⊥ ∈ degSet (9*n+1) ∨
       ∃ j : ℕ, IsLeast (degSet (9*n+1)) (↑(3*(j:ℤ)+1) : WithBot ℤ))
    (hinj : ∀ {k l : ℕ} {e : ℤ}, IsLeast (degSet k) (↑e : WithBot ℤ) →
      IsLeast (degSet l) (↑e : WithBot ℤ) → k=l)
    (ho : ∀ j : ℕ, j%3 ≠ 2 →
      IsLeast (degSet (3*(j+1)+1)) (↑(3*(j:ℤ)+1):WithBot ℤ))
    (v : List ℕ) (hv : ∀ s ∈ v, s = 0 ∨ s = 1 ∨ s = 3) :
    ⊥ ∈ degSet (9*(List.foldr (fun (s x : ℕ) => 9*x+s) 0 v)+1) := by
  let n := List.foldr (fun (s x : ℕ) => 9*x+s) 0 v
  rcases hc n with hzero | ⟨j, hj⟩
  · exact hzero
  exfalso
  by_cases he : j % 3 = 2
  · obtain ⟨l,r,u,hl,hr,hp⟩ := owners (j/3)
    have hz := seeds_extend hs h hh l r u hl hr
    let m := List.foldr (fun (s x : ℕ) => 9*x+s) (9*u+r) l
    let g := List.foldr (fun (s : ℕ) (x : ℤ) => 9*x + (if s=1 then -2 else 1)) (if r=6 then (10:ℤ) else if r=4 ∨ r=7 then 7 else 4) l
    change IsLeast (degSet (9*m+1)) (↑(9*(m:ℤ)+1-3*g):WithBot ℤ) at hz
    change 3*(m:ℤ)-g = 3*((j/3:ℕ):ℤ)+2 at hp
    rw [show 9*(m:ℤ)+1-3*g=3*(j:ℤ)+1 by omega] at hz
    have hd : n ≠ m := disjoint_digits l v r u hl hv hr
    have := hinj hj hz
    omega
  · have := hinj hj (ho j he)
    omega

private theorem assemble (hs : ∀ (a j : ℕ) (e : ℤ), IsLeast (degSet (3*j+1)) (↑e : WithBot ℤ) →
    (2*(3*(j:ℤ)+1)+3 ≤ 2*e+9*((3^a:ℕ):ℤ)) →
    IsLeast (degSet (3*j+1+9*3^a)) (↑(e+9*((3^a:ℕ):ℤ)) : WithBot ℤ)) (h : H1) (hh : H2)
    (hker : ∀ l : List ℕ, (∀ s ∈ l, s = 0 ∨ s = 1 ∨ s = 3) → ⊥ ∈ degSet (9*(List.foldr (fun (s x : ℕ) => 9*x+s) 0 l)+1)) :
    type_of% @OMA.S_mo_317288.main := by
  intro n d hd
  have hx (s : ℕ) (hsp : s = 0 ∨ s = 1 ∨ s = 3) :
      IsLeast (degSet (9*(9*n+s)+1))
        (d.map fun x => 9*x + 9*(s:ℤ)-8-3*(if s=1 then -2 else 1)) := by
    rcases cases_digits n with ⟨l, hl, hn⟩ | ⟨l, r, u, hl, hr, hn⟩
    · have he : d = ⊥ := le_bot_iff.mp (hd.2 (hn.symm ▸ hker l hl))
      rw [he, WithBot.map_bot]
      refine ⟨?_, fun _ _ => bot_le⟩
      rw [hn]
      exact hker (s::l) (by simpa using And.intro hsp hl)
    · have lo := seeds_extend hs h hh l r u hl hr
      have hi := seeds_extend hs h hh (s::l) r u (by simpa using And.intro hsp hl) hr
      simp only [List.foldr_cons, ← hn] at lo hi
      rw [hd.unique lo, WithBot.map_coe]
      convert hi using 2; push_cast; ring
  have h0 := hx 0 (by simp)
  have h1 := hx 1 (by simp)
  have h3 := hx 3 (by simp)
  norm_num at h0 h1 h3
  ring_nf at h0 h1 h3 ⊢
  exact ⟨h0,h1,h3⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_317288.main := by
  intro h hh
  have hs := MonskyTranslationTel.one_step_with MonskyPeriod.a_add MonskyPeriod.a_lt
    MonskyPeriod.a_tel MonskySplit.split_shift MonskySplit.shift_inDomain
  exact assemble hs h hh (exceptional hs h hh MonskyDomain.column_cases
    (@MonskyUnique.least_inj) MonskyOrdinary.ordinary)

end OMA.R_mo_317288_R1
