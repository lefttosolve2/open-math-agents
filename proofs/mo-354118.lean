import OMAStatements.S_mo_354118
import Mathlib
namespace Codex354118

noncomputable section

open scoped Classical ENNReal

private abbrev Space := lp (fun _ : ℕ => ℂ) 2
private abbrev Block := Space × Space

private def q0 (r : ℕ) : Prop :=
  ∃ n : ℕ, r = 5 ^ n

private theorem q1 {r s : ℕ} (hr : q0 r) (hs : q0 s) (hlt : r < s) :
    2 * r < s := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hs
  have hab : a < b := (pow_lt_pow_iff_right₀ (by decide : 1 < (5 : ℕ))).mp hlt
  have hle : (5 : ℕ) ^ (a + 1) ≤ 5 ^ b := pow_le_pow_right₀ (by decide) hab
  rw [pow_succ] at hle
  have hp : 0 < (5 : ℕ) ^ a := by positivity
  omega

private def Entry (m i j : ℕ) : Prop :=
  ∃ r : ℕ, q0 r ∧ i ≤ r ∧ j ≤ r ∧ i + j + m = 2 * r + 1

private theorem q2 (m i j : ℕ) : Entry m i j ↔ Entry m j i := by
  simp only [Entry, add_comm i j, and_comm, and_left_comm]

private theorem q3 {m : ℕ} ⦃i j k : ℕ⦄ (hj : Entry m i j) (hk : Entry m i k) :
    j = k := by
  obtain ⟨r, hr, hir, hjr, heq⟩ := hj
  obtain ⟨s, hs, his, hks, heq'⟩ := hk
  rcases lt_trichotomy r s with hlt | he | hgt
  · have h := q1 hr hs hlt
    omega
  · omega
  · have h := q1 hs hr hgt
    omega

private theorem q4 {m : ℕ} ⦃i j k : ℕ⦄ (hj : Entry m j i) (hk : Entry m k i) :
    j = k :=
  q3 ((q2 _ _ _).mp hj) ((q2 _ _ _).mp hk)

private theorem q5 (i j : ℕ) : ¬ Entry 0 i j := by
  rintro ⟨r, _, hi, hj, h⟩
  omega

private theorem q6 (m i j : ℕ) :
    Entry (m + 1) i j ↔ (q0 i ∧ i = j + m) ∨ Entry m (i + 1) j := by
  constructor
  · rintro ⟨r, hr, hi, hj, h⟩
    by_cases he : r = i
    · subst r
      exact Or.inl ⟨hr, by omega⟩
    · exact Or.inr ⟨r, hr, by omega, hj, by omega⟩
  · rintro (⟨hi, h⟩ | ⟨r, hr, hi, hj, h⟩)
    · exact ⟨i, hi, le_rfl, by omega, by omega⟩
    · exact ⟨r, hr, by omega, hj, by omega⟩

private theorem q7 (m : ℕ) : Entry m 0 0 ↔ ∃ n : ℕ, m = 2 * 5 ^ n + 1 := by
  constructor
  · rintro ⟨r, ⟨n, rfl⟩, _, _, h⟩
    exact ⟨n, by omega⟩
  · rintro ⟨n, rfl⟩
    exact ⟨5 ^ n, ⟨n, rfl⟩, Nat.zero_le _, Nat.zero_le _, by omega⟩

private theorem q8 (x : Space) : Summable (fun i : ℕ => ‖x i‖ ^ 2) := by
  have h := (memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)).mp (lp.memℓp x)
  convert h using 2
  norm_num

private theorem q9 (x : Space) : ‖x‖ ^ 2 = ∑' i : ℕ, ‖x i‖ ^ 2 := by
  have hf := lp.norm_eq_tsum_rpow (E := fun _ : ℕ => ℂ) (p := 2)
    (show 0 < (2 : ℝ≥0∞).toReal by norm_num) x
  have hsum :
      (∑' i : ℕ, ‖x i‖ ^ (2 : ℝ≥0∞).toReal) = ∑' i : ℕ, ‖x i‖ ^ 2 := by
    apply tsum_congr
    intro i
    norm_num
  rw [hsum, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hf
  rw [hf, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact tsum_nonneg fun _ => sq_nonneg _

private def qa (rel : ℕ → ℕ → Prop) (i : ℕ) : ℕ :=
  if h : ∃ j, rel i j then Classical.choose h else 0

private theorem qb {rel : ℕ → ℕ → Prop} {i : ℕ} (h : ∃ j, rel i j) :
    rel i (qa rel i) := by
  rw [qa, dif_pos h]
  exact Classical.choose_spec h

private def qc (rel : ℕ → ℕ → Prop) (x : Space) (i : ℕ) : ℂ :=
  if ∃ j, rel i j then x (qa rel i) else 0

private theorem qd {rel : ℕ → ℕ → Prop}
    (hfun : ∀ ⦃i j k : ℕ⦄, rel i j → rel i k → j = k)
    {i j : ℕ} (h : rel i j) (x : Space) :
    qc rel x i = x j := by
  rw [qc, if_pos ⟨j, h⟩, hfun (qb ⟨j, h⟩) h]

private theorem qe {rel : ℕ → ℕ → Prop} {i : ℕ}
    (h : ¬ ∃ j, rel i j) (x : Space) : qc rel x i = 0 := if_neg h

private theorem qf {rel : ℕ → ℕ → Prop}
    (hinj : ∀ ⦃i j k : ℕ⦄, rel j i → rel k i → j = k)
    (x : Space) (s : Finset ℕ) :
    ∑ i ∈ s, ‖qc rel x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  let t := s.filter fun i => ∃ j, rel i j
  have ht : Set.InjOn (qa rel) (t : Set ℕ) := by
    intro i hi k hk he
    have hi' := (Finset.mem_filter.mp hi).2
    have hk' := (Finset.mem_filter.mp hk).2
    exact hinj (qb hi') (he ▸ qb hk')
  calc
    ∑ i ∈ s, ‖qc rel x i‖ ^ 2 = ∑ i ∈ t, ‖x (qa rel i)‖ ^ 2 := by
      simp only [t, Finset.sum_filter, qc]
      apply Finset.sum_congr rfl
      intro i hi
      split <;> simp_all
    _ = ∑ j ∈ t.image (qa rel), ‖x j‖ ^ 2 := (Finset.sum_image (f := fun j : ℕ => ‖x j‖ ^ 2) ht).symm
    _ ≤ ‖x‖ ^ 2 := by
      rw [q9]
      exact (q8 x).sum_le_tsum _ (fun i _ => sq_nonneg ‖x i‖)

private def pull {rel : ℕ → ℕ → Prop}
    (hinj : ∀ ⦃i j k : ℕ⦄, rel j i → rel k i → j = k) : Space →L[ℂ] Space :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨qc rel x, by
        apply memℓp_gen' (C := ‖x‖ ^ 2)
        intro s
        simpa only [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast] using qf hinj x s⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext i
        change qc rel (x + y) i = qc rel x i + qc rel y i
        classical
        unfold qc
        split <;> simp
      map_smul' := by
        intro c x
        apply lp.ext
        funext i
        change qc rel (c • x) i = c • qc rel x i
        classical
        unfold qc
        split <;> simp }
    1 (by
      intro x
      simp only [one_mul]
      apply le_of_sq_le_sq _ (norm_nonneg x)
      rw [q9]
      apply (q8 _).tsum_le_of_sum_le
      exact qf hinj x)

private theorem qg {rel : ℕ → ℕ → Prop}
    (hinj : ∀ ⦃i j k : ℕ⦄, rel j i → rel k i → j = k) (x : Space) :
    ‖pull hinj x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg x)
  rw [q9]
  apply (q8 _).tsum_le_of_sum_le
  exact qf hinj x

private def qh (m : ℕ) : Space →L[ℂ] Space :=
  pull (rel := fun i j => j = i + m) (by omega)

private def qi (m : ℕ) : Space →L[ℂ] Space :=
  pull (rel := fun i j => i = j + m) (by omega)

private def qj : Space →L[ℂ] Space :=
  pull (rel := fun i j => q0 i ∧ j = i) (by
    intro i j k hj hk
    exact hj.2.symm.trans hk.2)

private def cross (m : ℕ) : Space →L[ℂ] Space :=
  pull (rel := Entry m) q4

private theorem qk (m i : ℕ) (x : Space) : qh m x i = x (i + m) := by
  exact qd (rel := fun i j => j = i + m)
    (fun _ _ _ h h' => h.trans h'.symm) rfl x

private theorem ql (m i : ℕ) (x : Space) :
    qi m x i = if m ≤ i then x (i - m) else 0 := by
  by_cases h : m ≤ i
  · rw [if_pos h]
    exact qd (rel := fun i j => i = j + m) (by omega)
      (show i = i - m + m by omega) x
  · rw [if_neg h]
    exact qe (rel := fun i j => i = j + m) (i := i) (by
      rintro ⟨j, hj⟩
      omega) x

private theorem qm (i : ℕ) (x : Space) :
    qj x i = if q0 i then x i else 0 := by
  by_cases h : q0 i
  · rw [if_pos h]
    exact qd (rel := fun i j => q0 i ∧ j = i)
      (fun _ _ _ hj hk => hj.2.trans hk.2.symm) ⟨h, rfl⟩ x
  · rw [if_neg h]
    exact qe (rel := fun i j => q0 i ∧ j = i)
      (i := i) (by simpa) x

private theorem qn (m i : ℕ) (x : Space) :
    cross (m + 1) x i = qj (qi m x) i + cross m x (i + 1) := by
  rw [qm, ql]
  by_cases h : q0 i ∧ m ≤ i
  · have he : Entry (m + 1) i (i - m) :=
      (q6 _ _ _).mpr (Or.inl ⟨h.1, by omega⟩)
    have hh : ¬ ∃ j, Entry m (i + 1) j := by
      rintro ⟨j, hj⟩
      have hm := (q6 m i j).mpr (Or.inr hj)
      have hj' := q3 hm he
      subst j
      obtain ⟨r, _, hr, _, hr'⟩ := hj
      omega
    rw [if_pos h.1, if_pos h.2]
    change qc (Entry (m + 1)) x i = x (i - m) + qc (Entry m) x (i + 1)
    rw [qd q3 he, qe hh, add_zero]
  · have hz : (if q0 i then if m ≤ i then x (i - m) else 0 else 0) = 0 := by
      by_cases hs : q0 i
      · simp [hs, show ¬ m ≤ i from fun hm => h ⟨hs, hm⟩]
      · simp [hs]
    rw [hz, zero_add]
    change qc (Entry (m + 1)) x i = qc (Entry m) x (i + 1)
    by_cases he : ∃ j, Entry m (i + 1) j
    · obtain ⟨j, hj⟩ := he
      rw [qd q3 hj,
        qd q3 ((q6 _ _ _).mpr (Or.inr hj))]
    · refine (qe ?_ x).trans (qe he x).symm
      rintro ⟨j, hj⟩
      rcases (q6 _ _ _).mp hj with ⟨hs, heq⟩ | hh
      · exact h ⟨hs, by omega⟩
      · exact he ⟨j, hh⟩

private def qo : Block →L[ℂ] Block :=
  ((qh 1).comp (ContinuousLinearMap.fst ℂ Space Space) +
    qj.comp (ContinuousLinearMap.snd ℂ Space Space)).prod
      ((qi 1).comp (ContinuousLinearMap.snd ℂ Space Space))

private theorem qp (m : ℕ) (x : Block) :
    (qo ^ m) x = (qh m x.1 + cross m x.2, qi m x.2) := by
  induction m with
  | zero =>
    rw [pow_zero]
    apply Prod.ext <;> apply lp.ext <;> funext i
    · change x.1 i = qh 0 x.1 i + qc (Entry 0) x.2 i
      rw [qk, qe (not_exists.mpr (q5 i)), add_zero, add_zero]
    · change x.2 i = qi 0 x.2 i
      simp [ql]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    apply Prod.ext <;> apply lp.ext <;> funext i
    · change qh 1 (qh m x.1 + cross m x.2) i + qj (qi m x.2) i =
        qh (m + 1) x.1 i + cross (m + 1) x.2 i
      rw [qk, lp.coeFn_add, Pi.add_apply, qk, qk,
        qn, show i + 1 + m = i + (m + 1) by omega]
      ring
    · change qi 1 (qi m x.2) i = qi (m + 1) x.2 i
      rw [ql (m + 1), ql 1]
      by_cases hi : 1 ≤ i
      · rw [if_pos hi, ql]
        simp only [show m ≤ i - 1 ↔ m + 1 ≤ i by omega,
          show i - 1 - m = i - (m + 1) by omega]
      · rw [if_neg hi, if_neg (by omega)]

private theorem qq (m : ℕ) (x : Block) : ‖(qo ^ m) x‖ ≤ 2 * ‖x‖ := by
  rw [qp, Prod.norm_def]
  refine max_le ?_ ?_
  · calc
      ‖qh m x.1 + cross m x.2‖ ≤ ‖qh m x.1‖ + ‖cross m x.2‖ := norm_add_le _ _
      _ ≤ ‖x.1‖ + ‖x.2‖ := add_le_add (qg _ _) (qg _ _)
      _ ≤ 2 * ‖x‖ := by
        have h₁ : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
        have h₂ : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
        linarith
  · calc
      ‖qi m x.2‖ ≤ ‖x.2‖ := qg _ _
      _ ≤ ‖x‖ := le_max_right _ _
      _ ≤ 2 * ‖x‖ := by linarith [norm_nonneg x]

private def qr : Block :=
  (0, lp.single (E := fun _ : ℕ => ℂ) 2 0 1)

private theorem qs : ‖qr‖ = 1 := by
  simp [qr, Prod.norm_def, lp.norm_single]

private theorem qt (m : ℕ) :
    ((qo ^ m) qr).1 0 = if Entry m 0 0 then 1 else 0 := by
  rw [qp]
  change (qh m 0 + cross m qr.2) 0 = _
  rw [map_zero, zero_add]
  by_cases h : Entry m 0 0
  · rw [if_pos h]
    change qc (Entry m) qr.2 0 = 1
    rw [qd q3 h]
    exact lp.single_apply_self _ _ _
  · rw [if_neg h]
    change qc (Entry m) qr.2 0 = 0
    by_cases he : ∃ j, Entry m 0 j
    · obtain ⟨j, hj⟩ := he
      rw [qd q3 hj]
      exact lp.single_apply_ne _ _ _ (fun h' => h (h' ▸ hj))
    · exact qe he _

end
end Codex354118

namespace Codex354118

noncomputable section

open Polynomial

private def qu (j : ℕ) : ℕ := 2 * 5 ^ j + 1

private def qv : ℕ → ℕ
  | 0 => 0
  | n + 1 => qu n

private theorem qw (n : ℕ) : 2 * qv n < qu n := by
  cases n with
  | zero => decide
  | succ n =>
    simp only [qv, qu, pow_succ]
    have hp : 0 < (5 : ℕ) ^ n := by positivity
    omega

private theorem qx (n : ℕ) : qv n ≤ qu n :=
  by have h := qw n; omega

private theorem qy : StrictMono qu := by
  intro i j hij
  unfold qu
  have h := pow_lt_pow_right₀ (by decide : 1 < (5 : ℕ)) hij
  omega

private theorem qz {i n : ℕ} (h : i < n) :
    qu i ≤ qv n := by
  cases n with
  | zero => omega
  | succ n => exact qy.monotone (by omega)

private def qA (a b : ℝ) : ℕ → ℂ[X] × ℂ[X]
  | 0 => (0, 1)
  | n + 1 =>
      let (P, Q) := qA a b n
      (C (a : ℂ) * P + C (b : ℂ) * Q.reflect (qu n),
       C (a : ℂ) * Q - C (b : ℂ) * P.reflect (qu n))

private theorem qB (a b : ℝ) (n : ℕ) :
    (qA a b n).1.natDegree ≤ qv n ∧
      (qA a b n).2.natDegree ≤ qv n := by
  induction n with
  | zero => simp [qA, qv]
  | succ n ih =>
    have hp := ih.1.trans (qx n)
    have hq := ih.2.trans (qx n)
    have hP : ((qA a b n).1.reflect (qu n)).natDegree ≤ qu n :=
      natDegree_reflect_le.trans (max_eq_left hp).le
    have hQ : ((qA a b n).2.reflect (qu n)).natDegree ≤ qu n :=
      natDegree_reflect_le.trans (max_eq_left hq).le
    change
      (C (a : ℂ) * (qA a b n).1 +
        C (b : ℂ) * (qA a b n).2.reflect (qu n)).natDegree ≤ qu n ∧
      (C (a : ℂ) * (qA a b n).2 -
        C (b : ℂ) * (qA a b n).1.reflect (qu n)).natDegree ≤ qu n
    constructor
    · simpa only [max_self] using natDegree_add_le_of_le
        ((natDegree_C_mul_le _ _).trans hp) ((natDegree_C_mul_le _ _).trans hQ)
    · simpa only [max_self] using natDegree_sub_le_of_le
        ((natDegree_C_mul_le _ _).trans hq) ((natDegree_C_mul_le _ _).trans hP)

private theorem qC (a b : ℝ) (n : ℕ) :
    (qA a b n).2.coeff 0 = (a : ℂ) ^ n := by
  induction n with
  | zero => simp [qA]
  | succ n ih =>
    have hp : (qA a b n).1.natDegree < qu n :=
      by have h := (qB a b n).1; have hg := qw n; omega
    change (C (a : ℂ) * (qA a b n).2 -
      C (b : ℂ) * (qA a b n).1.reflect (qu n)).coeff 0 = _
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_reflect, revAt_zero,
      coeff_eq_zero_of_natDegree_lt hp, mul_zero, sub_zero, ih, pow_succ']

private theorem qD (a b : ℝ) (n i : ℕ) (h : i < n) :
    (qA a b n).1.coeff (qu i) = (b : ℂ) * (a : ℂ) ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (C (a : ℂ) * (qA a b n).1 +
      C (b : ℂ) * (qA a b n).2.reflect (qu n)).coeff (qu i) = _
    rw [coeff_add, coeff_C_mul, coeff_C_mul]
    by_cases hi : i = n
    · subst i
      have hp : (qA a b n).1.natDegree < qu n :=
        by have h := (qB a b n).1; have hg := qw n; omega
      rw [coeff_eq_zero_of_natDegree_lt hp, coeff_reflect, revAt_le le_rfl, Nat.sub_self,
        qC, mul_zero, zero_add, Nat.add_sub_cancel]
    · have hin : i < n := by omega
      have hl := qz hin
      have hg := qw n
      have hq : (qA a b n).2.natDegree < qu n - qu i :=
        by have h := (qB a b n).2; omega
      rw [ih hin, coeff_reflect, revAt_le (by omega), coeff_eq_zero_of_natDegree_lt hq,
        mul_zero, add_zero, Nat.add_sub_cancel]
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring

private theorem qE (p : ℂ[X]) (z : ℂ) (hz : z ≠ 0) (m : ℕ)
    (hp : p.natDegree ≤ m) : (p.reflect m).eval z⁻¹ * z ^ m = p.eval z := by
  let := invertibleOfNonzero hz
  simpa only [eval₂_id, invOf_eq_inv] using
    (eval₂_reflect_mul_pow (RingHom.id ℂ) z m p hp)

private theorem qF (p : ℂ[X]) (z : ℂ) (hz : z ≠ 0) (m : ℕ)
    (hp : p.natDegree ≤ m) : (p.reflect m).eval z = z ^ m * p.eval z⁻¹ := by
  have h := qE p z⁻¹ (inv_ne_zero hz) m hp
  rw [inv_inv, inv_pow] at h
  calc
    (p.reflect m).eval z =
        z ^ m * ((p.reflect m).eval z * (z ^ m)⁻¹) := by
      field_simp
    _ = _ := by rw [h]

private theorem qG (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (x y : ℂ) :
    ‖(a : ℂ) * x + (b : ℂ) * y‖ ^ 2 + ‖(a : ℂ) * y - (b : ℂ) * x‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (x.re ^ 2 + x.im ^ 2 + y.re ^ 2 + y.im ^ 2) * hab

private theorem qH (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (n : ℕ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(qA a b n).1.eval z‖ ^ 2 + ‖(qA a b n).2.eval z⁻¹‖ ^ 2 = 1 := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  induction n with
  | zero => simp [qA]
  | succ n ih =>
    let P := (qA a b n).1
    let Q := (qA a b n).2
    let m := qu n
    have hp : P.natDegree ≤ m := (qB a b n).1.trans (qx n)
    have hq : Q.natDegree ≤ m := (qB a b n).2.trans (qx n)
    have hnorm : ‖z ^ m‖ = 1 := by simp [norm_pow, hz]
    change ‖(C (a : ℂ) * P + C (b : ℂ) * Q.reflect m).eval z‖ ^ 2 +
      ‖(C (a : ℂ) * Q - C (b : ℂ) * P.reflect m).eval z⁻¹‖ ^ 2 = 1
    simp only [eval_add, eval_sub, eval_mul, eval_C]
    rw [qF Q z hz0 m hq]
    have hsecond :
        z ^ m * ((a : ℂ) * Q.eval z⁻¹ - (b : ℂ) * (P.reflect m).eval z⁻¹) =
          (a : ℂ) * (z ^ m * Q.eval z⁻¹) - (b : ℂ) * P.eval z := by
      rw [← qE P z hz0 m hp]
      ring
    have hnorm_second := congrArg (fun w : ℂ => ‖w‖) hsecond
    rw [norm_mul, hnorm, one_mul] at hnorm_second
    rw [hnorm_second, qG a b hab, norm_mul, hnorm, one_mul]
    exact ih

private theorem qI (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (n : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) : ‖(qA a b n).1.eval z‖ ≤ 1 := by
  let P := (qA a b n).1
  have hd : DiffContOnCl ℂ (fun w : ℂ => P.eval w) (Metric.ball 0 1) :=
    P.differentiable.diffContOnCl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd ?_ ?_
  · intro w hw
    rw [frontier_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0), Metric.mem_sphere, dist_zero_right] at hw
    have h := qH a b hab n w hw
    nlinarith [sq_nonneg ‖(qA a b n).2.eval w⁻¹‖, norm_nonneg (P.eval w)]
  · exact subset_closure (by simpa [Metric.mem_ball, dist_zero_right] using hz)

end
end Codex354118

namespace Codex354118

noncomputable section

open Polynomial
open scoped Classical ENNReal

private def qJ : Block →L[ℂ] (BoundedContinuousFunction ℕ Block) :=
  LinearMap.mkContinuous
    { toFun := fun x => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun n => (qo ^ n) x) (2 * ‖x‖) (fun n => qq n x)
      map_add' := by
        intro x y
        apply BoundedContinuousFunction.ext
        intro n
        exact (qo ^ n).map_add x y
      map_smul' := by
        intro c x
        apply BoundedContinuousFunction.ext
        intro n
        exact (qo ^ n).map_smul c x }
    2 (by
      intro x
      exact (BoundedContinuousFunction.norm_le (by positivity)).2
        (fun n => qq n x))

private theorem qK (x : Block) (n : ℕ) : qJ x n = (qo ^ n) x := rfl

private theorem qL : Function.Injective qJ := by
  intro x y h
  have hh := DFunLike.congr_fun h 0
  simpa only [qK, pow_zero, one_apply_eq_self] using hh

private def qM : Type := Block

private instance : AddCommGroup qM := inferInstanceAs (AddCommGroup Block)

private instance : Module ℂ qM := inferInstanceAs (Module ℂ Block)

private def qN : qM →ₗ[ℂ] BoundedContinuousFunction ℕ Block :=
  qJ.toLinearMap

private instance : NormedAddCommGroup qM :=
  NormedAddCommGroup.induced _ _ qN.toAddMonoidHom qL

private instance : NormedSpace ℂ qM :=
  NormedSpace.induced ℂ qM _ qN

private def qO : Block ≃ₗ[ℂ] qM :=
  LinearEquiv.refl ℂ Block

private def qP : Block ≃L[ℂ] qM :=
  LinearEquiv.toContinuousLinearEquivOfBounds qO
    2 1 (by
      intro x
      change ‖qJ x‖ ≤ 2 * ‖x‖
      exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun n => qq n x)
    (by
      intro y
      rw [one_mul]
      change ‖qO.symm y‖ ≤ ‖qJ (qO.symm y)‖
      have h := (qJ (qO.symm y)).norm_coe_le_norm 0
      simpa only [qK, pow_zero, one_apply_eq_self] using h)

private theorem qQ (x : Block) :
    ‖qP x‖ = ‖qJ x‖ := rfl

private theorem qR (x : Block) : ‖x‖ ≤ ‖qP x‖ := by
  rw [qQ]
  have h := (qJ x).norm_coe_le_norm 0
  simpa only [qK, pow_zero, one_apply_eq_self] using h

private theorem qS (x : Block) : ‖qP x‖ ≤ 2 * ‖x‖ := by
  rw [qQ]
  exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun n => qq n x

private theorem qT : CompleteSpace qM :=
  (completeSpace_congr (e := qP.toEquiv) qP.isUniformEmbedding).mp inferInstance

private def qU : qM →L[ℂ] qM :=
  qP.conjContinuousAlgEquiv qo

private theorem qV : ‖qU‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro y
  obtain ⟨x, rfl⟩ := qP.surjective y
  rw [qU, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    qP.symm_apply_apply, one_mul, qQ, qQ]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
  intro n
  rw [qK, ← mul_apply_eq_comp, ← pow_succ]
  simpa only [qK] using (qJ x).norm_coe_le_norm (n + 1)

private def qW : Block →L[ℂ] ℂ :=
  (lp.evalCLM (𝕜 := ℂ) (E := fun _ : ℕ => ℂ) (p := 2) 0).comp
    (ContinuousLinearMap.fst ℂ Space Space)

private theorem qX (x : Block) : ‖qW x‖ ≤ ‖x‖ :=
  (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x.1 0).trans (le_max_left _ _)

private def qY : (Block →L[ℂ] Block) →ₗ[ℂ] ℂ :=
  qW.toLinearMap.comp (ContinuousLinearMap.apply ℂ Block qr).toLinearMap

private theorem qZ (p : ℂ[X]) {m : ℕ} (hm : p.natDegree < m) :
    qY (aeval qo p) =
      ∑ k ∈ Finset.range m, if Entry k 0 0 then p.coeff k else 0 := by
  rw [aeval_eq_sum_range' hm, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_smul]
  change p.coeff k * ((qo ^ k) qr).1 0 = _
  rw [qt]
  split <;> simp_all

private theorem z0 (a b : ℝ) (n : ℕ) :
    qY (aeval qo (qA a b n).1) =
      (n : ℂ) * ((b : ℂ) * (a : ℂ) ^ (n - 1)) := by
  have hdeg : (qA a b n).1.natDegree < qu n :=
    by have h := (qB a b n).1; have hg := qw n; omega
  have hfilter :
      ((Finset.range (qu n)).filter (fun k => Entry k 0 0)) =
        (Finset.range n).image qu := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, q7]
    constructor
    · rintro ⟨hk, i, rfl⟩
      exact ⟨i, qy.lt_iff_lt.mp hk, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨qy hi, i, rfl⟩
  rw [qZ _ hdeg, ← Finset.sum_filter, hfilter,
    Finset.sum_image (fun _ _ _ _ h => qy.injective h)]
  calc
    _ = ∑ i ∈ Finset.range n, (b : ℂ) * (a : ℂ) ^ (n - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact qD a b n i (Finset.mem_range.mp hi)
    _ = _ := by simp

private theorem z1 (p : ℂ[X]) :
    ‖qY (aeval qo p)‖ ≤ 2 * ‖aeval qU p‖ := by
  have ha := Polynomial.aeval_algHom_apply qP.conjContinuousAlgEquiv qo p
  have ht : aeval qU p (qP qr) =
      qP (aeval qo p qr) := by
    rw [qU, ha, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
      qP.symm_apply_apply]
  calc
    ‖qY (aeval qo p)‖ ≤ ‖aeval qo p qr‖ := qX _
    _ ≤ ‖qP (aeval qo p qr)‖ := qR _
    _ = ‖aeval qU p (qP qr)‖ := congrArg norm ht.symm
    _ ≤ ‖aeval qU p‖ * ‖qP qr‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * ‖aeval qU p‖ := by
      rw [mul_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [qs, mul_one] using qS qr

private theorem z2 (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    1 - (n : ℝ) * (1 - a) ≤ a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih ha
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hdiff : 0 ≤ (n : ℝ) * (1 - a) ^ 2 := mul_nonneg hn (sq_nonneg _)
    rw [Nat.cast_succ, pow_succ]
    nlinarith

private theorem z3 (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ p : ℂ[X], C₀ * OMA.S_mo_354118.diskSup p < ‖aeval qU p‖ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * C₀ + 1)
  have hm' : 1 ≤ (m : ℝ) := by linarith
  have hm0 : 0 < (m : ℝ) := by linarith
  let n := m ^ 2
  let b : ℝ := 1 / (2 * (m : ℝ))
  have hb : 0 ≤ b := by positivity
  have hb_half : b ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ))).2
    linarith
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  let a := Real.sqrt (1 - b ^ 2)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by linarith)
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg (a - 1)]
  have hab : a ^ 2 + b ^ 2 = 1 := by linarith
  have hdef : 1 - a ≤ b ^ 2 := by
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
  have hn_b2 : (n : ℝ) * b ^ 2 = 1 / 4 := by
    dsimp [n, b]
    rw [Nat.cast_pow]
    field_simp
    norm_num
  have hn_b : (n : ℝ) * b = (m : ℝ) / 2 := by
    dsimp [n, b]
    rw [Nat.cast_pow]
    field_simp
  have hpow : 1 / 2 ≤ a ^ (n - 1) := by
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hstep := mul_le_mul_of_nonneg_left hdef (Nat.cast_nonneg (n - 1))
    have hstep' := mul_le_mul_of_nonneg_right hcast (sq_nonneg b)
    have hp := z2 a ha0 (n - 1)
    linarith
  let p := (qA a b n).1
  refine ⟨p, ?_⟩
  have hsup : OMA.S_mo_354118.diskSup p ≤ 1 := by
    apply csSup_le
    · exact ⟨‖p.eval 0‖, 0, by simp, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact qI a b hab n hz
  have hnorm := z1 p
  have htest : ‖qY (aeval qo p)‖ = (n : ℝ) * (b * a ^ (n - 1)) := by
    change ‖qY (aeval qo (qA a b n).1)‖ = _
    rw [z0, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hb, Real.norm_of_nonneg ha0]
  have hgain : (m : ℝ) / 4 ≤ ‖qY (aeval qo p)‖ := by
    rw [htest, ← mul_assoc, hn_b]
    have h := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (m : ℝ) / 2)
    linarith
  have hC := mul_le_mul_of_nonneg_left hsup hC₀.le
  linarith

private theorem z4 {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (e : U ≃ₗᵢ[ℂ] V) (f : U →L[ℂ] U) :
    ‖e.toContinuousLinearEquiv.conjContinuousAlgEquiv f‖ = ‖f‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
    change ‖e (f (e.symm v))‖ ≤ ‖f‖ * ‖v‖
    rw [e.norm_map, ← e.symm.norm_map v]
    exact f.le_opNorm _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    have h := (e.toContinuousLinearEquiv.conjContinuousAlgEquiv f).le_opNorm (e u)
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply] at h
    change ‖e (f (e.symm (e u)))‖ ≤ _ at h
    simpa only [e.symm_apply_apply, e.norm_map] using h

private abbrev z5 {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] :
    InnerProductSpace ℂ (ULift U) where
  inner x y := inner ℂ x.down y.down
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℂ) x.down
  conj_inner_symm x y := inner_conj_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y c := inner_smul_left x.down y.down c

end
end Codex354118

open Codex354118 in
theorem OMA.solution : type_of% @OMA.S_mo_354118.main := by
  let H₀ := WithLp 2 (Space × Space)
  let E := ULift qM
  let H := ULift H₀
  let eE : E ≃ₗᵢ[ℂ] qM := LinearIsometryEquiv.ulift ℂ qM
  let eH : H ≃ₗᵢ[ℂ] H₀ := LinearIsometryEquiv.ulift ℂ H₀
  let : InnerProductSpace ℂ H := z5
  have hE : CompleteSpace E :=
    eE.isometry.isUniformEmbedding.completeSpace_congr eE.surjective |>.mpr qT
  have hH : CompleteSpace H :=
    eH.isometry.isUniformEmbedding.completeSpace_congr eH.surjective |>.mpr inferInstance
  refine ⟨E, H, inferInstance, inferInstance, hE, inferInstance, inferInstance, hH, ?_, ?_⟩
  · exact ⟨eE.toContinuousLinearEquiv.trans (qP.symm.trans
      ((WithLp.prodContinuousLinearEquiv 2 ℂ Space Space).symm.trans
        eH.symm.toContinuousLinearEquiv))⟩
  · intro C₀ hC₀
    obtain ⟨p, hp⟩ := z3 C₀ hC₀
    let f := eE.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
    refine ⟨f qU, p, ?_, ?_⟩
    · change ‖eE.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv qU‖ ≤ 1
      rw [z4]
      exact qV
    · rw [Polynomial.aeval_algHom_apply f]
      change C₀ * _ < ‖eE.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
        (Polynomial.aeval qU p)‖
      rw [z4]
      exact hp
