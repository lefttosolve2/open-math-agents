import OMAStatements.S_oeis_a217772

open Finset

-- Sum the normalized interior terms. Their products with i² are constant modulo p.
private lemma cancelSum {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (f : ℕ → ℕ)
    (step : ∀ i, 1 ≤ i → i+1 < p →
      ((i : ZMod p)+1)^2 * f (i+1) = (i : ZMod p)^2 * f i) :
    p ∣ ∑ i ∈ Ico 1 p, f i := by
  let _ : Fact p.Prime := ⟨hp⟩
  have shape (i : ℕ) (hi : 1 ≤ i) (hi' : i < p) :
      (i : ZMod p)^2 * f i = f 1 := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i hi ih => rw [Nat.cast_succ, step i hi hi', ih (by omega)]
  have ps : ∑ i ∈ Ico 1 p, (i : ZMod p)^(p-3) = 0 := by
    have h : ∑ i ∈ range p, (i : ZMod p)^(p-3) = ∑ x : ZMod p, x^(p-3) := by
      refine sum_bij' (fun i _ => (i : ZMod p)) (fun x _ => x.val) (by simp)
        (fun x _ => mem_range.mpr (ZMod.val_lt x)) ?_ ?_ (by simp)
      · exact fun i hi => ZMod.val_cast_of_lt (mem_range.mp hi)
      · exact fun x _ => ZMod.natCast_zmod_val x
    rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ p), sum_range_one,
      Nat.cast_zero, zero_pow (by omega : p-3 ≠ 0), zero_add] at h
    exact h.trans (FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) _ (by rw [ZMod.card]; omega))
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  refine Eq.trans (b := (∑ i ∈ Ico 1 p, (i : ZMod p)^(p-3)) * f 1) ?_ (by rw [ps, zero_mul])
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hl, hu⟩ := mem_Ico.mp hi
  have nz : (i : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff i p).mp (Nat.not_dvd_of_pos_of_lt hl hu)
  rw [← shape i hl hu, ← mul_assoc, ← pow_add, show p-3+2 = p-1 by omega,
    ZMod.pow_card_sub_one_eq_one nz, one_mul]

-- Marking an element of a chosen subset supplies a factor of N.
private lemma marked {d N : ℕ} (hd : d ∣ N) (i : ℕ) : d ∣ N.choose i * i := by
  cases i with
  | zero => simp
  | succ i =>
    cases N with
    | zero => simp
    | succ N => rw [← Nat.add_one_mul_choose_eq]; exact hd.mul_right _


-- In the convolution of rows p and N, all interior terms are multiples of p².
private lemma middle {p N K : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hN : p ∣ N) (hK : p ∣ K) (lo : p ≤ K) (hi : K ≤ N) :
    p^3 ∣ ∑ i ∈ Ico 1 p, p.choose i * N.choose (K-i) := by
  let T := fun i => p.choose i * N.choose (K-i)
  let f := fun i => T i / p^2
  have norm (i : ℕ) (h : 1 ≤ i) (u : i < p) : p^2 * f i = T i := by
    apply Nat.mul_div_cancel'
    have nd : ¬p ∣ K-i := by
      intro d
      have := Nat.dvd_sub hK d
      rw [Nat.sub_sub_self (by omega)] at this
      exact Nat.not_dvd_of_pos_of_lt h u this
    rw [sq]
    exact mul_dvd_mul (hp.dvd_choose_self (by omega) u)
      ((hp.coprime_iff_not_dvd.mpr nd).dvd_of_dvd_mul_right (marked hN _))
  have total : ∑ i ∈ Ico 1 p, p.choose i * N.choose (K-i) = p^2 * ∑ i ∈ Ico 1 p, f i := by
    rw [mul_sum]
    exact sum_congr rfl fun i h => (norm i (mem_Ico.mp h).1 (mem_Ico.mp h).2).symm
  rw [total, pow_succ]
  apply mul_dvd_mul_left
  apply cancelSum hp h5
  intro i h u
  -- Cross-multiply the two consecutive binomial recurrences before dividing by p².
  have eq : (i+1) * (N-(K-(i+1))) * f (i+1) = (p-i) * (K-i) * f i := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    rw [mul_left_comm, norm (i+1) (by omega) u, mul_left_comm (p^2), norm i h (by omega)]
    have e := Nat.choose_succ_right_eq N (K-(i+1))
    rw [show K-(i+1)+1 = K-i by omega] at e
    unfold T
    calc
      _ = (p.choose (i+1) * (i+1)) * (N.choose (K-(i+1)) * (N-(K-(i+1)))) := by ring
      _ = _ := by rw [Nat.choose_succ_right_eq, ← e]; ring
  have z := congrArg (fun t : ℕ => (t : ZMod p)) eq
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : K-(i+1) ≤ N),
    Nat.cast_sub (by omega : i+1 ≤ K), Nat.cast_sub (by omega : i ≤ p),
    Nat.cast_sub (by omega : i ≤ K), Nat.cast_add, Nat.cast_one, ZMod.natCast_self,
    (ZMod.natCast_eq_zero_iff N p).mpr hN, (ZMod.natCast_eq_zero_iff K p).mpr hK] at z
  linear_combination z

-- Only the two endpoints survive, giving Pascal's recurrence modulo p³.
private lemma shiftedPascal {p N K : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hN : p ∣ N) (hK : p ∣ K) (lo : p ≤ K) (hi : K ≤ N) :
    (p+N).choose K ≡ N.choose K + N.choose (K-p) [MOD p^3] := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have cut : (∑ i ∈ range (p+1), p.choose i * N.choose (K-i)) =
      ∑ i ∈ range (K+1), p.choose i * N.choose (K-i) := by
    refine sum_subset (range_mono (by omega)) fun i _ h => ?_
    rw [Nat.choose_eq_zero_of_lt (by simp at h; omega : p < i), zero_mul]
  rw [← cut, sum_range_succ, ← sum_range_add_sum_Ico _ (by omega : 1 ≤ p)]
  simp only [sum_range_one, Nat.choose_zero_right, Nat.sub_zero, Nat.choose_self, one_mul]
  exact ((middle hp h5 hN hK lo hi).modEq_zero_nat.add_left _).add_right _ |>.trans
    (by rw [add_zero])

private lemma glaisher {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (a b : ℕ) :
    (a*p).choose (b*p) ≡ a.choose b [MOD p^3] := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [Nat.ModEq]
    | succ b => simp [Nat.choose_eq_zero_of_lt (Nat.mul_pos (Nat.succ_pos b) hp.pos), Nat.ModEq]
  | succ a ih =>
    rcases lt_trichotomy b (a+1) with hl | rfl | hg
    · cases b with
      | zero => simp [Nat.ModEq]
      | succ b =>
        rw [Nat.succ_mul a, add_comm (a*p), Nat.choose_succ_succ', add_comm (a.choose b)]
        refine (shiftedPascal hp h5 (dvd_mul_left p a) (dvd_mul_left p (b+1))
          (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right p (by omega))).trans ?_
        rw [show (b+1)*p-p = b*p by rw [Nat.succ_mul, Nat.add_sub_cancel]]
        exact (ih (b+1)).add (ih b)
    · simp [Nat.ModEq]
    · rw [Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_right hg hp.pos),
        Nat.choose_eq_zero_of_lt hg]

theorem OMA.solution : type_of% @OMA.S_oeis_a217772.main := by
  intro p hp ho
  have hp2 := hp.two_le
  by_cases h : p = 3
  · subst p
    decide
  have h5 : 5 ≤ p := by obtain ⟨t, ht⟩ := ho; omega
  -- Reassemble the factorials to get choose (3*p) p.
  have den : (2*p-1).factorial * (p+1).factorial * (2*p) =
      (p+1) * (p.factorial * (3*p-p).factorial) := by
    have e := Nat.factorial_succ (2*p-1)
    rw [Nat.sub_add_cancel (by omega)] at e
    rw [show 3*p-p = 2*p by omega, e, Nat.factorial_succ p]
    ring
  rw [den, Nat.mul_div_mul_left _ _ (Nat.succ_pos p),
    ← Nat.choose_eq_factorial_div_factorial (by omega : p ≤ 3*p)]
  have hc := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega))).symm.pow_right 3
  apply hc.mul_dvd_of_dvd_of_dvd
  · rw [Nat.choose_mul_right hp.ne_zero]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_refl _)
  · simpa using (glaisher hp h5 3 1).symm.dvd'
