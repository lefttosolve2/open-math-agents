import OMAStatements.S_oeis_a082447

/-!
# Dual rounding recurrence for Cloitre's stopping time

Put q(k) = s(k)/(k+1), and B(j) = min_k { q(k) + (j+1)(k+1) }.
Two consecutive minima are attained together at the first k with
q(k) ≤ (j+1)(k+2). This gives an exact backwards recurrence for B
using nearest-integer division by odd numbers.

After multiplication by the Wallis weights w(j), the recurrence
telescopes into a sum of centered rounding errors. Stopping at
J = ⌊√n⌋+1 gives a uniformly bounded error relative to √(πn).
The optimal error bound is equivalent to cancellation in the first J
errors. An elementary estimate at the cubic scale proves an O(n^(1/6))
error without any cancellation.
-/

namespace OMA.R_oeis_a082447_R1

open OMA.S_oeis_a082447 Finset Real Filter

private noncomputable def weight (j : ℕ) : ℝ :=
  ∏ i ∈ range j, (2 * (i:ℝ) + 2) / (2 * i + 3)

/-- Centered rounding errors for the backwards recurrence. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ b : ℕ → ℕ, b n = 2*n+1 →
    (∀ j < n, b j + (b (j+1) + j+1) / (2*j+3) = b (j+1)) →
    |∑ j ∈ range (n.sqrt + 1),
      (∏ t ∈ range j, (2*(t:ℝ)+2)/(2*t+3)) * ((b (j+1):ℝ) / (2*j+3) -
      (((b (j+1) + j+1) / (2*j+3) : ℕ):ℝ))| ≤ C

/-- Uniform error in the Wallis approximation at any intermediate scale. -/
def H2 : Prop :=
  ∀ n J i x : ℕ, 1 ≤ n → 1 ≤ J → 1 ≤ i →
    i*x ≤ n → n ≤ i*x + i^2 →
    J*(i-1) ≤ x → x ≤ J*(i+1) →
    |(∏ t ∈ range J, (2*(t:ℝ)+2)/(2*t+3)) * ((x + (J+1)*i : ℕ):ℝ) - √(π * n)| *
      (J * √(n:ℝ)) ≤ 24*((J:ℝ)^2+n)

section

private def q (n k : ℕ) := s n k / (k+1)

private lemma q_zero (n : ℕ) : q n 0 = n := by simp [q, s]

private lemma mul_q (n k : ℕ) : (k+1)*q n k = s n k := by
  unfold q
  rw [Nat.mul_div_cancel']
  cases k with
  | zero => simp
  | succ k =>
    rw [s]
    change (k+2) ∣ s n k - s n k % (k+2)
    exact ⟨s n k / (k+2), by have := Nat.div_add_mod (s n k) (k+2); omega⟩

private lemma q_next (n k : ℕ) : q n (k+1) = (k+1)*q n k / (k+2) := by
  have h : s n k - s n k % (k+2) = (k+2) * (s n k / (k+2)) := by
    have := Nat.div_add_mod (s n k) (k+2)
    omega
  rw [mul_q, q, s, h, Nat.mul_div_cancel_left _ (by omega)]

private lemma q_bounds (n k : ℕ) :
    (k+2) * q n (k+1) ≤ (k+1) * q n k ∧
    (k+1) * q n k < (k+2) * (q n (k+1) + 1) := by
  rw [q_next]
  exact ⟨Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ (by omega)⟩

private lemma q_mono (n : ℕ) : Antitone (q n) := by
  apply antitone_nat_of_succ_le
  intro k
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
  exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (q_bounds n k).1

private lemma cost (n k : ℕ) :
    (k+1)*q n k ≤ n ∧ n ≤ (k+1)*q n k + (k+1)^2 := by
  induction k with
  | zero => simp [q_zero]
  | succ k ih =>
    obtain ⟨h,h'⟩ := q_bounds n k
    exact ⟨h.trans ih.1, by nlinarith [ih.2]⟩

private lemma slope (n k j : ℕ) :
    q n k ≤ q n (k+1) + j ↔ q n k ≤ j*(k+2) := by
  obtain ⟨hl,hu⟩ := q_bounds n k
  constructor
  · intro h
    nlinarith [Nat.mul_le_mul_left (k+2) h]
  · intro h
    by_contra! hc
    nlinarith [Nat.mul_le_mul_left (k+2) hc]

private def shift (n t k : ℕ) := q n k + t*(k+1)
private noncomputable def B (n j : ℕ) := sInf (Set.range (shift n (j+1)))

private lemma common (n j : ℕ) :
    ∃ k : ℕ, j*k ≤ q n k ∧ q n k ≤ j*(k+2) ∧
      (∀ i < k, j*(i+2) < q n i) ∧
      ∀ t : ℕ, j ≤ t → t ≤ j+1 → ∀ i, shift n t k ≤ shift n t i := by
  have hz : q n n = 0 := by
    have h := (cost n n).1
    by_contra! hc
    nlinarith [Nat.mul_le_mul_left (n+1) (Nat.one_le_iff_ne_zero.mpr hc)]
  have hex : ∃ k, q n k ≤ j*(k+2) := ⟨n, by rw [hz]; omega⟩
  let k := Nat.find hex
  have hk : q n k ≤ j*(k+2) := Nat.find_spec hex
  have hlt (i : ℕ) (hi : i < k) : j*(i+2) < q n i := lt_of_not_ge (Nat.find_min hex hi)
  refine ⟨k, ?_, hk, hlt, ?_⟩
  · cases he : k with
    | zero => simp
    | succ i =>
      have hprev := hlt i (by omega)
      have hnext := (q_bounds n i).2
      by_contra! hc
      nlinarith [Nat.mul_le_mul_left (i+1) hprev, Nat.mul_le_mul_left (i+2) hc]
  intro t ht ht' i
  rcases le_total k i with h | h
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have hq : q n i ≤ q n (i+1) + t :=
        (slope n i t).mpr (((q_mono n hi).trans hk).trans (by gcongr))
      exact ih.trans (by unfold shift; nlinarith)
  · have hd : ∀ m : ℕ, i+m ≤ k → shift n t (i+m) ≤ shift n t i := by
      intro m hm
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        have he : q n (i+m+1) + j < q n (i+m) :=
          lt_of_not_ge (fun hq => (hlt (i+m) (by omega)).not_ge ((slope _ _ _).mp hq))
        refine le_trans ?_ (ih (by omega))
        unfold shift
        rw [← add_assoc i m 1, Nat.mul_add t (i+m+1) 1,mul_one]
        omega
    simpa [Nat.add_sub_of_le h] using hd (k-i) (by omega)

private lemma minimum {n j k : ℕ} (h : ∀ i, shift n (j+1) k ≤ shift n (j+1) i) :
    B n j = shift n (j+1) k := by
  unfold B
  refine le_antisymm (Nat.sInf_le ⟨k, rfl⟩) ?_
  obtain ⟨i,hi⟩ := Nat.sInf_mem (Set.range_nonempty (shift n (j+1)))
  exact (h i).trans_eq hi

private theorem base (n : ℕ) : B n 0 = a n + 1 := by
  obtain ⟨k,_,hk,hlt,h⟩ := common n 0
  have hq : q n k = 0 := by simpa using hk
  have hz : s n k = 0 := by rw [← mul_q,hq,mul_zero]
  have hak : a n = k := by
    refine le_antisymm (Nat.sInf_le (show k ∈ {i | s n i = 0} from hz)) ?_
    by_contra! hc
    have ha : s n (a n) = 0 := Nat.sInf_mem (show {i | s n i = 0}.Nonempty from ⟨k,hz⟩)
    have : 0 < q n (a n) := by simpa using hlt _ hc
    simp [q,ha] at this
  rw [minimum (h 1 (by decide) (by decide)),shift,hq,hak]
  simp

private theorem seed (n : ℕ) : B n n = 2*n+1 := by
  have h (i : ℕ) : shift n (n+1) 0 ≤ shift n (n+1) i := by
    cases i with
    | zero => exact le_rfl
    | succ i => unfold shift; rw [q_zero]; nlinarith
  rw [minimum h,shift,q_zero]
  ring

private theorem recurrence (n j : ℕ) :
    B n j + (B n (j+1) + j+1)/(2*j+3) = B n (j+1) := by
  obtain ⟨k,hk,hk',_,h⟩ := common n (j+1)
  rw [minimum (h _ le_rfl (Nat.le_succ _)), minimum (h _ (Nat.le_succ _) le_rfl)]
  have he : (shift n (j+1+1) k + j+1)/(2*j+3) = k+1 := by
    refine Nat.div_eq_of_lt_le ?_ ?_ <;> unfold shift <;> nlinarith
  rw [he]
  unfold shift
  ring

private lemma telescoping (n J : ℕ) :
    (∑ j ∈ range J, weight j * ((B n (j+1):ℝ) / (2*j+3) -
      (((B n (j+1) + j+1) / (2*j+3) : ℕ):ℝ))) =
    ((a n:ℝ) + 1) - weight J * B n J := by
  induction J with
  | zero => simp [base,weight]
  | succ j ih =>
    have hr : (B n j:ℝ) + (((B n (j+1) + j+1)/(2*j+3) : ℕ):ℝ) = B n (j+1) := by
      rw [← Nat.cast_add, recurrence]
    have hw : weight (j+1) = weight j * ((2*(j:ℝ)+2)/(2*j+3)) := prod_range_succ _ _
    rw [sum_range_succ, ih, hw, eq_sub_of_add_eq' hr]
    field_simp
    ring

private theorem approximate_at (h2 : H2) {n J : ℕ} (hn : 1 ≤ n) (hJ : 1 ≤ J)
    (hj : (J:ℝ) ≤ 2 * √n) {m : ℝ} (hm : √n ≤ m*J) :
    |weight J * B n J - √(π*n)| ≤ 24*(2+m) := by
  obtain ⟨k,hk,hk',_,h⟩ := common n J
  have hb : B n J = q n k + (J+1)*(k+1) := minimum (h _ (Nat.le_succ _) le_rfl)
  obtain ⟨hl,hu⟩ := cost n k
  rw [hb]
  apply le_of_mul_le_mul_right _ (show 0 < (J:ℝ)*√n by positivity)
  refine (h2 n J (k+1) (q n k) hn hJ (Nat.succ_pos k) hl hu hk hk').trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg J),
    mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg (n:ℝ)),Real.sq_sqrt (Nat.cast_nonneg n)]

private lemma sqrt_window {n : ℕ} (hn : 1 ≤ n) :
    √(n:ℝ) ≤ (↑(n.sqrt+1 : ℕ) : ℝ) ∧ (↑(n.sqrt+1 : ℕ) : ℝ) ≤ 2*√n := by
  constructor
  · exact Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast (Nat.lt_succ_sqrt' n).le⟩
  · have h : (n.sqrt:ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
    have h' : 1 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by simpa using (Nat.one_le_cast.mpr hn : (1:ℝ) ≤ n))
    push_cast
    linarith

private lemma approximate (h2 : H2) {n : ℕ} (hn : 1 ≤ n) :
    |weight (n.sqrt+1) * B n (n.sqrt+1) - √(π*n)| ≤ 80 := by
  obtain ⟨ha,hb⟩ := sqrt_window hn
  exact (approximate_at h2 hn (Nat.succ_pos _) hb (m := 1) (by simpa using ha)).trans
    (by norm_num)

private theorem round_error (v j : ℕ) :
    |(v:ℝ)/(2*j+3) - (((v+j+1)/(2*j+3) : ℕ):ℝ)| ≤ 1/2 := by
  let r := (v+j+1)/(2*j+3)
  have h := Nat.div_add_mod (v+j+1) (2*j+3)
  have h' := Nat.mod_lt (v+j+1) (show 0 < 2*j+3 by omega)
  have h₁ : (2*(j:ℝ)+3)*r ≤ v+j+1 := by
    exact_mod_cast (show (2*j+3)*r ≤ v+j+1 by unfold r; omega)
  have h₂ : (v:ℝ) ≤ (2*j+3)*r+j+1 := by
    exact_mod_cast (show v ≤ (2*j+3)*r+j+1 by unfold r; omega)
  change |(v:ℝ)/(2*j+3) - r| ≤ 1/2
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith

private theorem weight_bound (j : ℕ) : weight j ^ 2 * ((j:ℝ)+1) ≤ 1 := by
  induction j with
  | zero => simp [weight]
  | succ j ih =>
    have hw : weight (j+1) = weight j * ((2*(j:ℝ)+2)/(2*j+3)) := prod_range_succ _ _
    apply le_trans _ ih
    rw [hw,mul_pow,div_pow, mul_assoc]
    push_cast
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

private lemma rough (n J : ℕ) :
    |((a n:ℝ)+1)-weight J * B n J| ≤ √((J:ℝ)+1) := by
  have hw (j : ℕ) : 0 ≤ weight j := by unfold weight; positivity
  have hs : (∑ j ∈ range J, weight j * (1/2)) = (J+1/2)*weight J - 1/2 := by
    induction J with
    | zero => simp [weight]
    | succ j ih =>
      have he : weight (j+1) = weight j * ((2*(j:ℝ)+2)/(2*j+3)) := prod_range_succ _ _
      rw [sum_range_succ, ih, he]
      push_cast
      field_simp
      ring
  rw [← telescoping]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ j ∈ range J, weight j * (1/2)) (sum_le_sum ?_) ?_
  · intro j _
    rw [abs_mul,abs_of_nonneg (hw j)]
    exact mul_le_mul_of_nonneg_left (round_error _ _) (hw j)
  rw [hs]
  refine le_trans (b := ((J:ℝ)+1)*weight J) (by linarith [hw J]) ?_
  apply Real.le_sqrt_of_sq_le
  nlinarith [mul_le_mul_of_nonneg_right (weight_bound J) (by positivity : (0:ℝ) ≤ J+1)]

/-- No cancellation is needed to get an O(n^(1/6)) remainder. -/
theorem sixth_root (h2 : H2) {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m^6) :
    |(a n:ℝ) - √(π*n)| ≤ 25*m + 50 := by
  have hm' : 1 ≤ m := by by_contra! h; simp [show m = 0 by omega] at hm; omega
  let J := min (m^2) (n.sqrt+1)
  obtain ⟨hl,hu⟩ := sqrt_window hn
  have hj : 1 ≤ J := le_min (one_le_pow₀ hm') (Nat.succ_pos _)
  have hj' : (J:ℝ) ≤ 2*√n := le_trans (by exact_mod_cast min_le_right (m^2) (n.sqrt+1)) hu
  have hjm : √(n:ℝ) ≤ (m:ℝ)*J := by
    unfold J
    rcases min_choice (m^2) (n.sqrt+1) with h | h
    · rw [h]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      push_cast
      rw [show ((m:ℝ)*m^2)^2 = (m:ℝ)^6 by ring]
      exact_mod_cast hm
    · rw [h]
      exact hl.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm'))
  have hr : √((J:ℝ)+1) ≤ (m:ℝ)+1 := by
    have hl' : (J:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast min_le_left (m^2) (n.sqrt+1)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hb := (rough n J).trans hr
  have hc := approximate_at h2 hn hj hj' hjm
  rw [abs_le] at hb hc ⊢
  constructor <;> linarith

/-- In fact bounded discrepancy of the centered errors is necessary too. -/
theorem converse (h2 : H2)
    (h : (fun n : ℕ => (a n : ℝ) - √(π*n)) =O[atTop] (fun _ => (1:ℝ))) : H1 := by
  obtain ⟨C,hC⟩ := Asymptotics.isBigO_iff.mp h
  refine ⟨C+81, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 2] with n hn hn2
  intro b hseed hr
  have huniq (j : ℕ) (hj : j ≤ n) : b j = B n j := by
    refine Nat.decreasingInduction' (P := fun i => b i = B n i) ?_ hj (hseed.trans (seed n).symm)
    intro i hi _ ih
    have hi' := hr i hi
    rw [ih] at hi'
    exact Nat.add_right_cancel (hi'.trans (recurrence n i).symm)
  have hsum : (∑ j ∈ range (n.sqrt+1), weight j * ((b (j+1):ℝ)/(2*j+3) -
      (((b (j+1) + j+1) / (2*j+3) : ℕ):ℝ))) =
      ((a n:ℝ)+1) - weight (n.sqrt+1) * B n (n.sqrt+1) := by
    refine (sum_congr rfl ?_).trans (telescoping n (n.sqrt+1))
    intro i hi
    have hi' := mem_range.mp hi
    rw [huniq (i+1) (by have := Nat.sqrt_lt_self hn2; omega)]
  change |∑ j ∈ range (n.sqrt+1), weight j * ((b (j+1):ℝ)/(2*j+3) -
      (((b (j+1) + j+1) / (2*j+3) : ℕ):ℝ))| ≤ C+81
  rw [hsum]
  simp only [Real.norm_eq_abs,norm_one,mul_one] at hn
  have he := approximate h2 (show 1 ≤ n by omega)
  rw [abs_le] at hn he ⊢
  constructor <;> linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a082447.main := by
  rintro ⟨C,hC⟩ h2
  refine Asymptotics.isBigO_iff.mpr ⟨C+81, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
  have hh := hn (B n) (seed n) (fun i _ => recurrence n i)
  change |∑ j ∈ range (n.sqrt+1), weight j * ((B n (j+1):ℝ)/(2*j+3) -
      (((B n (j+1) + j+1) / (2*j+3) : ℕ):ℝ))| ≤ C at hh
  rw [telescoping] at hh
  have he := approximate h2 hn1
  simp only [Real.norm_eq_abs,norm_one,mul_one]
  rw [abs_le] at hh he ⊢
  constructor <;> linarith

end

end OMA.R_oeis_a082447_R1
