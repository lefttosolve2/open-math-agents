import OMAStatements.S_mo_97782

namespace OMA.Mo97782Proof

open Finset OMA.S_mo_97782

private lemma q6 (n : ℕ) (c : ℝ) :
    wordMean n (fun _ => c) = c := by
  have hc : Fintype.card (Fin n → Move) = 4 ^ n := by
    simp [Fintype.card_pi]
  unfold wordMean
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hc, Nat.cast_pow, Nat.cast_ofNat]
  have hp : (4 : ℝ)^n ≠ 0 := by positivity
  exact mul_div_cancel_left₀ c hp

private lemma q7 (n : ℕ) (f : (Fin (n + 1) → Move) → ℝ) :
    wordMean (n + 1) f =
      (∑ d : Move, wordMean n (fun v => f (Fin.cons d v))) / 4 := by
  unfold wordMean
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Move)) _
    f (fun _ => rfl), Fintype.sum_prod_type, ← Finset.sum_div, div_div, pow_succ]
  rfl

private lemma qd (L : ℕ) (h : Site) (n : ℕ) (z : Site) :
    wordMean n (pathHit L h n z) = value L h n z := by
  induction n generalizing z with
  | zero =>
    simp [pathHit, value, q6]
  | succ n ih =>
    by_cases hz : trap L z
    · simp [pathHit, value, hz, q6]
    · rw [q7]
      simp only [pathHit, value, hz, if_false, Fin.cons_zero, Fin.cons_succ, ih, average]

private lemma qh (L : ℕ) (w : Site) :
    windingProbability L w = ⨆ n : ℕ, average (value L (target L w) n) (0, 0) := by
  unfold windingProbability
  congr 1
  funext n
  rw [q7]
  simp only [Fin.cons_zero, Fin.cons_succ, average]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  exact qd L (target L w) n (advance (0, 0) d)

private lemma q1 {f g : Site → ℝ} (h : ∀ z, f z ≤ g z) (z : Site) :
    average f z ≤ average g z :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun d _ => h (advance z d)) (by norm_num)

private lemma q2 (c : ℝ) (z : Site) : average (fun _ => c) z = c := by
  simp [average, Finset.sum_const, nsmul_eq_mul]

private lemma qe (f g : Site → ℝ) (z : Site) :
    average (fun x => f x + g x) z = average f z + average g z := by
  simp only [average, Finset.sum_add_distrib, add_div]

private lemma qg (f : Site → ℝ) (c : ℝ) (z : Site) :
    average (fun x => f x * c) z = average f z * c := by
  simp only [average, ← Finset.sum_mul]
  ring

private lemma q8 (h z : Site) : 0 ≤ payout h z ∧ payout h z ≤ 1 := by
  unfold payout
  split <;> norm_num

private lemma qc (L : ℕ) (h : Site) (n : ℕ) (z : Site) :
    0 ≤ value L h n z ∧ value L h n z ≤ 1 := by
  induction n generalizing z with
  | zero =>
    by_cases hz : trap L z <;> simp [value, hz, q8]
  | succ n ih =>
    by_cases hz : trap L z
    · simpa [value, hz] using q8 h z
    · simp only [value, hz, if_false]
      constructor
      · simpa only [q2] using q1 (fun x => (ih x).1) z
      · simpa only [q2] using q1 (fun x => (ih x).2) z

private noncomputable def q0 (L : ℕ) : ℕ → Site → ℝ
  | 0, z => if trap L z then 0 else 1
  | n + 1, z => if trap L z then 0 else average (q0 L n) z

private lemma q5 (L n : ℕ) (z : Site) : q0 L n z ≤ 1 := by
  induction n generalizing z with
  | zero =>
    by_cases hz : trap L z <;> simp [q0, hz]
  | succ n ih =>
    by_cases hz : trap L z
    · simp [q0, hz]
    · simpa only [q0, hz, if_false, q2] using q1 ih z

private lemma q4 (L : ℕ) (h : Site) (n m : ℕ) (z : Site) :
    value L h n z ≤ value L h (n + m) z ∧
      value L h (n + m) z ≤ value L h n z + q0 L n z := by
  induction n generalizing z with
  | zero =>
    rw [Nat.zero_add]
    by_cases hz : trap L z
    · cases m <;> simp [value, q0, hz]
    · simpa [value, q0, hz] using qc L h m z
  | succ n ih =>
    rw [Nat.succ_add]
    by_cases hz : trap L z
    · simp [value, q0, hz]
    · simp only [value, q0, hz, if_false]
      exact ⟨q1 (fun x => (ih x).1) z,
        by simpa only [qe] using q1 (fun x => (ih x).2) z⟩

private lemma qb {f : Site → ℝ} {z : Site} (d : Move) {p : ℝ}
    (h : ∀ x, f x ≤ 1) (hd : f (advance z d) ≤ 1 - p) :
    average f z ≤ 1 - p / 4 := by
  have hsum : (∑ e ∈ (univ : Finset Move).erase d, f (advance z e)) ≤ 3 := by
    calc
      _ ≤ ∑ _e ∈ (univ : Finset Move).erase d, (1 : ℝ) :=
        Finset.sum_le_sum fun e _ => h (advance z e)
      _ = 3 := by simp [Finset.card_erase_of_mem (Finset.mem_univ d)]
  unfold average
  rw [← Finset.sum_erase_add univ _ (Finset.mem_univ d)]
  linarith

private lemma q3 (L : ℕ) {a b : ℤ} (hab : trap L (a, b))
    (n : ℕ) (r s : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s ≤ (n : ℤ)) :
    q0 L n (a + r, b + s) ≤ 1 - (1 / 4 : ℝ)^n := by
  induction n generalizing r s with
  | zero =>
    have er : r = 0 := by omega
    have es : s = 0 := by omega
    simp [er, es, q0, hab]
  | succ n ih =>
    by_cases hz : trap L (a + r, b + s)
    · rw [q0, if_pos hz]
      exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    · rw [q0, if_neg hz, pow_succ]
      have hquarter (d : Move)
          (hd : q0 L n (advance (a + r, b + s) d) ≤ 1 - (1 / 4 : ℝ)^n) :
          average (q0 L n) (a + r, b + s) ≤ 1 - (1 / 4 : ℝ)^n * (1 / 4) := by
        simpa only [div_eq_mul_inv, one_mul] using
          qb d (q5 L n) hd
      by_cases hpos : 0 < r
      · apply hquarter 1
        have hstep : advance (a + r, b + s) 1 = (a + (r - 1), b + s) := by
          norm_num [advance, add_sub_assoc]
        rw [hstep]
        exact ih (r - 1) s (by omega) hs (by omega)
      · have hpos' : 0 < s := by
          by_contra hneg
          have er : r = 0 := by omega
          have es : s = 0 := by omega
          exact hz (by simpa [er, es] using hab)
        apply hquarter 3
        have hstep : advance (a + r, b + s) 3 = (a + r, b + (s - 1)) := by
          simp [advance, add_sub_assoc, show (3 : Move) ≠ 0 by decide,
            show (3 : Move) ≠ 1 by decide, show (3 : Move) ≠ 2 by decide]
        rw [hstep]
        exact ih r (s - 1) hr (by omega) (by omega)

private lemma qf (L : ℕ) (hL : 0 < L) (z : Site) :
    q0 L (2 * L) z ≤ 1 - (1 / 4 : ℝ)^(2 * L) := by
  have hLi : 0 < (L : ℤ) := by exact_mod_cast hL
  let a := (L : ℤ) * (z.1 / (L : ℤ))
  let b := (L : ℤ) * (z.2 / (L : ℤ))
  let r := z.1 % (L : ℤ)
  let s := z.2 % (L : ℤ)
  have hab : trap L (a, b) := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hz : (a + r, b + s) = z := by
    apply Prod.ext
    · simpa [a, r, add_comm] using Int.emod_add_mul_ediv z.1 (L : ℤ)
    · simpa [b, s, add_comm] using Int.emod_add_mul_ediv z.2 (L : ℤ)
  rw [← hz]
  apply q3 L hab
  · exact Int.emod_nonneg _ hLi.ne'
  · exact Int.emod_nonneg _ hLi.ne'
  · have hr : r < (L : ℤ) := Int.emod_lt_of_pos _ hLi
    have hs : s < (L : ℤ) := Int.emod_lt_of_pos _ hLi
    push_cast
    omega

private lemma qa (L n m : ℕ) {c : ℝ}
    (hm : ∀ x, q0 L m x ≤ c) (z : Site) :
    q0 L (n + m) z ≤ q0 L n z * c := by
  induction n generalizing z with
  | zero =>
    rw [Nat.zero_add]
    by_cases hz : trap L z
    · cases m <;> simp [q0, hz]
    · simpa [q0, hz] using hm z
  | succ n ih =>
    rw [Nat.succ_add]
    by_cases hz : trap L z
    · simp [q0, hz]
    · simpa only [q0, hz, if_false, qg] using q1 ih z

private lemma q9 (L : ℕ) (hL : 0 < L) (j : ℕ) (z : Site) :
    q0 L (j * (2 * L)) z ≤ (1 - (1 / 4 : ℝ)^(2 * L))^j := by
  let c : ℝ := 1 - (1 / 4 : ℝ)^(2 * L)
  have hc : 0 ≤ c := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  change q0 L (j * (2 * L)) z ≤ c^j
  induction j with
  | zero => simpa using q5 L 0 z
  | succ j ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (qa L _ _ (qf L hL) z).trans
      (mul_le_mul_of_nonneg_right ih hc)

end OMA.Mo97782Proof

open OMA.S_mo_97782 OMA.Mo97782Proof in
theorem OMA.solution : type_of% @OMA.S_mo_97782.main := by
  intro L hL w j
  rw [qh]
  let h := target L w
  let n := j * (2 * L)
  let c : ℝ := (1 - (1 / 4 : ℝ)^(2 * L))^j
  change average (value L h n) (0, 0) ≤ (⨆ k : ℕ, average (value L h k) (0, 0)) ∧
    (⨆ k : ℕ, average (value L h k) (0, 0)) ≤ average (value L h n) (0, 0) + c
  constructor
  · refine le_ciSup (f := fun k : ℕ => average (value L h k) (0, 0)) ?_ n
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    simpa only [q2] using q1 (fun x => (qc L h k x).2) (0, 0)
  · apply ciSup_le
    intro k
    calc
      _ ≤ average (value L h (n + k)) (0, 0) := by
        rw [Nat.add_comm n k]
        exact q1 (fun x => (q4 L h k n x).1) (0, 0)
      _ ≤ average (fun x => value L h n x + q0 L n x) (0, 0) :=
        q1 (fun x => (q4 L h n k x).2) (0, 0)
      _ ≤ _ := by
        rw [qe]
        apply add_le_add_right
        simpa only [q2] using q1 (q9 L hL j) (0, 0)
