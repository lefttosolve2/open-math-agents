import OMAStatements.S_mo_300511

namespace OMA.S_mo_300511.Proof

open Finset Filter
open scoped Topology

lemma child_le_row {n : ℕ} {p : Fin (n+1) → ℕ} (hp : Antitone p)
    (c : Extensions p) (i : Fin n) : child p c i ≤ p i.castSucc := by
  have hrow : p i.succ ≤ p i.castSucc := (Fin.antitone_iff_succ_le.mp hp) i
  have hi := (c i).isLt
  unfold child
  omega

lemma child_antitone {n : ℕ} {p : Fin (n+2) → ℕ} (hp : Antitone p)
    (c : Extensions p) : Antitone (child p c) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  calc
    child p c i.succ ≤ p i.succ.castSucc := child_le_row hp c i.succ
    _ = p i.castSucc.succ := by rw [Fin.succ_castSucc]
    _ ≤ child p c i.castSucc := Nat.le_add_right _ _

def rowExponent (d j : ℕ) : ℤ := 2 * (j : ℤ) - (d : ℤ)

noncomputable def rowSum (d k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (d+1), (rowExponent d j : ℝ)^k * x ^ rowExponent d j

noncomputable def shapeSum (m : ℕ) (w : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ range m, w d * rowSum d k x

lemma tableau_one (y : Fin 1 → ℝ) (p : Fin 1 → ℕ) :
    tableauSchur 1 y p = y 0 ^ p 0 := by
  simp [tableauSchur]

lemma tableau_two (p : Fin 2 → ℕ) (hp : Antitone p) {x : ℝ} (hx : x ≠ 0) :
    tableauSchur 2 (letters x x⁻¹ 0) p = rowSum (p 0-p 1) 0 x := by
  have hab : p 1 ≤ p 0 := hp (by decide)
  rw [tableauSchur]
  simp only [tableau_one, letters, Fin.sum_univ_one]
  change (∑ c : Extensions p, x ^ (p 1 + (c 0).val) *
    (x⁻¹) ^ (p 0 + p 1 - (p 1 + (c 0).val))) = _
  let e : Extensions p ≃ Fin (p 0 - p 1 + 1) := Equiv.piUnique _
  calc
    _ = ∑ j : Fin (p 0 - p 1 + 1), x ^ (p 1 + j.val) *
        (x⁻¹) ^ (p 0 + p 1 - (p 1 + j.val)) := by
      apply Fintype.sum_equiv e
      intro c
      rfl
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => x ^ (p 1 + j) *
        (x⁻¹) ^ (p 0 + p 1 - (p 1 + j)))]
      simp only [rowSum, pow_zero, one_mul]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hx]
      congr 1
      unfold rowExponent
      omega

-- A common cutoff works for the shape and all of its descendants.
lemma tableau_expansion (m r : ℕ) (p : Fin (r+2) → ℕ) (hp : Antitone p)
    (hm : p 0 < m) {x : ℝ} (hx : x ≠ 0) :
    tableauSchur (r+2) (letters x x⁻¹ r) p =
      shapeSum m (fun d => multiplicity d r p) 0 x := by
  induction r with
  | zero =>
    have hd : p 0 - p 1 ∈ range m := mem_range.mpr (by omega)
    rw [tableau_two p hp hx]
    simp [shapeSum, multiplicity, Nat.cast_ite, ite_mul, hd]
  | succ r ih =>
    rw [tableauSchur, letters]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, one_pow, mul_one]
    calc
      _ = ∑ c : Extensions p, shapeSum m (fun d => multiplicity d r (child p c)) 0 x := by
        apply sum_congr rfl
        intro c _
        exact ih (child p c) (child_antitone hp c)
          (lt_of_le_of_lt (child_le_row hp c 0) hm)
      _ = _ := by
        simp only [shapeSum, multiplicity, Nat.cast_sum, sum_mul]
        exact sum_comm

lemma euler_congr_nonzero {f g : ℝ → ℝ} (h : ∀ x ≠ 0, f x = g x)
    {x : ℝ} (hx : x ≠ 0) : euler f x = euler g x := by
  unfold euler
  congr 1
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact h y hy

lemma euler_shapeSum (m : ℕ) (w : ℕ → ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    euler (shapeSum m w k) x = shapeSum m w (k+1) x := by
  have hDeriv : HasDerivAt (shapeSum m w k)
      (∑ d ∈ range m, w d * ∑ j ∈ range (d+1),
        (rowExponent d j : ℝ)^k * ((rowExponent d j : ℝ) * x ^ (rowExponent d j - 1))) x := by
    apply HasDerivAt.fun_sum
    intro d _
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro j _
    exact (hasDerivAt_zpow (rowExponent d j) x (Or.inl hx)).const_mul _
  unfold euler
  rw [hDeriv.deriv, mul_sum]
  unfold shapeSum
  apply sum_congr rfl
  intro d _
  rw [mul_left_comm x, mul_sum]
  unfold rowSum
  congr 1
  apply sum_congr rfl
  intro j _
  have hxpow : x * x ^ (rowExponent d j - 1) = x ^ rowExponent d j := by
    calc
      _ = x ^ (1 : ℤ) * x ^ (rowExponent d j - 1) := by rw [zpow_one]
      _ = _ := by
        rw [← zpow_add₀ hx]
        congr 1
        omega
  rw [mul_left_comm x, mul_left_comm x, hxpow, pow_succ, mul_assoc]

lemma row_squares (d : ℕ) :
    (∑ j ∈ range (d+1), (2 * (j : ℝ) - (d : ℝ))^2) =
      2 * ((d+2).choose 3 : ℝ) := by
  induction d using Nat.twoStepInduction with
  | zero => norm_num [sum_range_succ, Nat.choose_eq_zero_of_lt]
  | one => norm_num [sum_range_succ]
  | more d ih _ =>
    have hchoose : ((d+4).choose 3 : ℝ) =
        ((d+2).choose 3 : ℝ) + ((d : ℝ)+2)^2 := by
      rw [show (d+4).choose 3 = (d+3).choose 2 + (d+3).choose 3 from
        Nat.choose_succ_succ (d+3) 2]
      rw [show (d+3).choose 3 = (d+2).choose 2 + (d+2).choose 3 from
        Nat.choose_succ_succ (d+2) 2]
      push_cast
      simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_ofNat]
      ring
    change (∑ j ∈ range (d+2+1), (2 * (j : ℝ) - ((d+2 : ℕ) : ℝ))^2) =
      2 * ((d+4).choose 3 : ℝ)
    rw [sum_range_succ' (fun j : ℕ => (2 * (j : ℝ) - ((d+2 : ℕ) : ℝ))^2) (d+2),
      sum_range_succ (fun j : ℕ => (2 * ((j+1 : ℕ) : ℝ) - ((d+2 : ℕ) : ℝ))^2) (d+1)]
    -- Removing the first and last terms leaves the sum for d.
    have hmid :
        (∑ j ∈ range (d+1), (2 * ((j+1 : ℕ) : ℝ) - ((d+2 : ℕ) : ℝ))^2) =
          ∑ j ∈ range (d+1), (2 * (j : ℝ) - (d : ℝ))^2 := by
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    rw [hmid, ih, hchoose]
    push_cast
    ring

lemma rowSum_two_one (d : ℕ) :
    rowSum d 2 1 = 2 * ((d+2).choose 3 : ℝ) := by
  simpa only [rowSum, one_zpow, mul_one, rowExponent, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, Int.cast_ofNat] using row_squares d

end OMA.S_mo_300511.Proof

open OMA.S_mo_300511 OMA.S_mo_300511.Proof
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_300511.main := by
  intro r p hp
  let m := p 0 + 1
  let w : ℕ → ℝ := fun d => multiplicity d r p
  have h₁ : ∀ x : ℝ, x ≠ 0 →
      euler (fun t : ℝ => tableauSchur (r+2) (letters t t⁻¹ r) p) x = shapeSum m w 1 x := by
    intro x hx
    exact (euler_congr_nonzero (fun _ hy => tableau_expansion m r p hp (Nat.lt_succ_self _) hy) hx).trans
      (euler_shapeSum m w 0 hx)
  rw [euler_congr_nonzero h₁ one_ne_zero, euler_shapeSum m w 1 one_ne_zero]
  change shapeSum m w 2 1 / 2 =
    ((∑ d ∈ range m, multiplicity d r p * (d+2).choose 3 : ℕ) : ℝ)
  simp only [shapeSum, rowSum_two_one, Nat.cast_sum, Nat.cast_mul, w]
  simp_rw [mul_left_comm _ (2 : ℝ)]
  rw [← mul_sum]
  ring
