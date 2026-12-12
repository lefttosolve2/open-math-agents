import OMAStatements.S_mo_339557
open OMA.S_mo_339557
open Filter

namespace SeparationProof

private noncomputable def small (h : ℝ) (z : Point) : ℝ :=
  h / (2 * (h + 1 + |z.1| + |z.2|))

private noncomputable def normal (h : ℝ) (z : Point) : Point :=
  (-z.2 + small h z * z.1, z.1 + small h z * z.2)

private noncomputable def q0 (h : ℝ) (z : Point) : ℝ :=
  small h z / (1 + small h z ^ 2)

private noncomputable def q1 (h : ℝ) (z : Point) : Point :=
  (z.1 - q0 h z * (normal h z).1, z.2 - q0 h z * (normal h z).2)

private theorem q2 (h : ℝ) (z : Point) (hh : 0 < h) :
    0 < 2 * (h + 1 + |z.1| + |z.2|) := by positivity

private theorem q3 (h : ℝ) (z : Point) (hh : 0 < h) : 0 < small h z :=
  div_pos hh (q2 h z hh)

private theorem q4 (h : ℝ) (z : Point) (hh : 0 < h) :
    0 < q0 h z := by
  unfold q0
  exact div_pos (q3 h z hh) (by positivity)

private theorem q5 (h : ℝ) (z : Point) (hh : 0 < h) : small h z ≤ 1 := by
  unfold small
  apply (div_le_iff₀ (q2 h z hh)).2
  linarith [abs_nonneg z.1, abs_nonneg z.2]

private theorem q6 (h : ℝ) (z : Point) (hh : 0 < h) :
    z.1 - h / 2 ≤ (q1 h z).1 := by
  let e := small h z
  let c := q0 h z
  have h₀ : 0 ≤ e := (q3 h z hh).le
  have h₁ : e ≤ 1 := q5 h z hh
  have hc : 0 ≤ c := (q4 h z hh).le
  have hce : c ≤ e := div_le_self h₀ (by linarith [sq_nonneg e])
  have hnormal : (normal h z).1 ≤ |z.1| + |z.2| := by
    change -z.2 + e * z.1 ≤ |z.1| + |z.2|
    have hx := (mul_le_mul_of_nonneg_left (le_abs_self z.1) h₀).trans
      (mul_le_mul_of_nonneg_right h₁ (abs_nonneg z.1))
    linarith [neg_le_abs z.2]
  have hsmall : e * (|z.1| + |z.2|) ≤ h / 2 := by
    dsimp only [e, small]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (q2 h z hh)).2
    nlinarith [mul_nonneg hh.le (show 0 ≤ h + 1 by positivity)]
  have hbound : c * (normal h z).1 ≤ h / 2 :=
    (mul_le_mul_of_nonneg_left hnormal hc).trans
      ((mul_le_mul_of_nonneg_right hce (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hsmall)
  change z.1 - h / 2 ≤ z.1 - c * (normal h z).1
  linarith only [hbound]

private theorem q7 (h : ℝ) (x : Point) (hh : 0 < h) :
    x.1 + h / 2 ≤ (q1 h (advance h x)).1 := by
  have hbound := q6 h (advance h x) hh
  change x.1 + h - h / 2 ≤ _ at hbound
  linarith only [hbound]

private theorem q8 (h : ℝ) (z : Point) (hh : 0 < h) (hz : z ≠ (0, 0)) :
    SeparatingProjection (normal h z) z (q1 h z) := by
  let n := normal h z
  let p := q1 h z
  let e := small h z
  let c := q0 h z
  have hs : 0 < z.1 ^ 2 + z.2 ^ 2 := by
    by_cases hx : z.1 = 0
    · have hy : z.2 ≠ 0 := fun h => hz (Prod.ext hx h)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  have hi : dot n z = e * (z.1 ^ 2 + z.2 ^ 2) := by
    change (-z.2 + e * z.1) * z.1 + (z.1 + e * z.2) * z.2 = _
    ring
  have hn : dot n n = (1 + e ^ 2) * (z.1 ^ 2 + z.2 ^ 2) := by
    change (-z.2 + e * z.1) * (-z.2 + e * z.1) +
      (z.1 + e * z.2) * (z.1 + e * z.2) = _
    ring
  have hce : c * (1 + e ^ 2) = e :=
    div_mul_cancel₀ e (by positivity)
  have hboundary : dot n p = 0 := by
    have hid : dot n p = dot n z - c * dot n n := by
      change dot n (z.1 - c * n.1, z.2 - c * n.2) = _
      unfold dot
      ring
    rw [hid, hi, hn, ← mul_assoc, hce, sub_self]
  refine ⟨hi.symm ▸ mul_pos (q3 h z hh) hs, hboundary, ?_⟩
  intro w hw
  have hgap : sqDistance w z - sqDistance p z =
      sqDistance w p - 2 * c * (dot n w - dot n p) := by
    change sqDistance w z - sqDistance (z.1 - c * n.1, z.2 - c * n.2) z =
      sqDistance w (z.1 - c * n.1, z.2 - c * n.2) -
        2 * c * (dot n w - dot n (z.1 - c * n.1, z.2 - c * n.2))
    unfold sqDistance dot
    ring
  rw [hboundary, sub_zero] at hgap
  have hsq : 0 ≤ sqDistance w p := by unfold sqDistance; positivity
  have hnonpos : 2 * c * dot n w ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity [q4 h z hh]) hw
  linarith only [hgap, hsq, hnonpos]

private noncomputable def walk (steps : ℕ → ℝ) : ℕ → Point
  | 0 => (0, 0)
  | n + 1 => q1 (steps n) (advance (steps n) (walk steps n))

private theorem q9 (steps : ℕ → ℝ) (hs : ∀ t, 0 < steps t) (n : ℕ) :
    (∑ j ∈ Finset.range n, steps j) / 2 ≤ (walk steps n).1 := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have h := q7 (steps n) (walk steps n) (hs n)
    rw [Finset.sum_range_succ, walk]
    linarith only [h, ih]

private noncomputable def qa (z : Point) : ℝ := 1 / (1 + max z.1 0)

private theorem qb (z : Point) : 0 < qa z := by
  unfold qa
  exact one_div_pos.mpr (by linarith [le_max_right z.1 (0 : ℝ)])

private theorem qc {x z : Point} (h : x.1 ≤ z.1) : qa z ≤ qa x := by
  apply one_div_le_one_div_of_le (by linarith [le_max_right x.1 (0 : ℝ)])
  exact add_le_add (le_refl 1) (max_le_max h le_rfl)

private noncomputable def qd : ℕ → Point
  | 0 => (0, 0)
  | n + 1 =>
      let z := advance (qa (qd n)) (qd n)
      q1 (qa z) z

private theorem qe (n : ℕ) :
    (qd n).1 + qa (qd n) / 2 ≤ (qd (n + 1)).1 := by
  let z := advance (qa (qd n)) (qd n)
  have hz : (qd n).1 ≤ z.1 := by
    change (qd n).1 ≤ (qd n).1 + qa (qd n)
    linarith [qb (qd n)]
  have hratio := qc hz
  have hloss := q6 (qa z) z (qb z)
  change (qd n).1 + qa (qd n) - qa z / 2 ≤
    (qd (n + 1)).1 at hloss
  linarith only [hloss, hratio]

private theorem qf : Monotone (fun n => (qd n).1) :=
  monotone_nat_of_le_succ (fun n => by linarith only [qe n, qb (qd n)])

private theorem qg : Tendsto (fun n => (qd n).1) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  have hen : ∃ n, B ≤ (qd n).1 := by
    by_contra! h
    let lower := qa (B, 0) / 2
    have hc : 0 < lower := by dsimp [lower]; linarith [qb (B, 0)]
    have hfloor (n : ℕ) : (n : ℝ) * lower ≤ (qd n).1 := by
      induction n with
      | zero => simp [qd]
      | succ n ih =>
        have hb := qc (x := qd n) (z := (B, 0)) (h n).le
        have hs : 2 * lower ≤ qa (qd n) := by dsimp [lower]; linarith only [hb]
        push_cast
        linarith only [hs, ih, qe n]
    obtain ⟨n, hn⟩ := exists_nat_gt (B / lower)
    have hh := (div_lt_iff₀ hc).mp hn
    linarith only [hh, hfloor n, h n]
  obtain ⟨n, hn⟩ := hen
  exact (eventually_ge_atTop n).mono (fun m hm => hn.trans (qf hm))

private theorem qh :
    Tendsto (fun n => qa (qd n)) atTop (nhds 0) := by
  have hden : Tendsto (fun n => 1 + max (qd n).1 0) atTop atTop :=
    tendsto_atTop.2 (fun B =>
      (tendsto_atTop.1 qg (B - 1)).mono (fun n hn => by
        linarith only [hn, le_max_left (qd n).1 (0 : ℝ)]))
  simpa only [qa, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden

theorem solution : type_of% @OMA.S_mo_339557.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold objective sqDistance
    nlinarith only [sq_nonneg (x.2 - y.2)]
  · intro x h
    simp [objective, dot]
  · intro steps hs
    refine ⟨walk steps, fun n => normal (steps n) (advance (steps n) (walk steps n)),
      rfl, ?_, ?_, ?_⟩
    · intro n
      have hsum : 0 ≤ ∑ i ∈ Finset.range n, steps i := Finset.sum_nonneg fun i _ => (hs i).le
      apply q8 (steps n) _ (hs n)
      intro hzero
      have hz : (walk steps n).1 + steps n = 0 := congrArg Prod.fst hzero
      linarith only [hs n, hsum, q9 steps hs n, hz]
    · intro n
      exact q7 (steps n) (walk steps n) (hs n)
    · intro ht
      apply tendsto_atTop.2
      intro B
      filter_upwards [tendsto_atTop.1 ht (2 * B)] with n hn
      linarith only [hn, q9 steps hs n]
  · refine ⟨fun z => normal (qa z) z, fun n => qa (qd n), qd,
      ?_, rfl, fun n => qb _, qh, ?_, qg⟩
    · intro z hz
      exact (q8 (qa z) z (qb z) hz).1
    · intro n
      let z := advance (qa (qd n)) (qd n)
      apply q8 (qa z) z (qb z)
      intro hz
      have hh : (qd n).1 + qa (qd n) = 0 := congrArg Prod.fst hz
      have hnonneg : 0 ≤ (qd n).1 := qf (Nat.zero_le n)
      linarith only [hh, hnonneg, qb (qd n)]

end SeparationProof

theorem OMA.solution : type_of% @OMA.S_mo_339557.main := SeparationProof.solution

