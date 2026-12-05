import OMAStatements.S_mo_127029

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_127029 Finset

private def firstRise (r u : ℕ) : ℚ :=
  let h : ℚ := (r : ℚ) - 2*(u : ℚ)
  (u : ℚ)*(h+2)/((r : ℚ)*(h+1))

private def nextAverage (r u : ℕ) (f : ℕ → ℚ) : ℚ :=
  firstRise (r+1) u * f (u-1) + (1-firstRise (r+1) u) * f (min u (r/2))

private def rise : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 0
  | r+1, u, 0 => firstRise (r+1) u
  | r+1, u, j+1 => nextAverage r u (fun v => rise r v j)

private lemma weights {r u : ℕ} (hf : 2*u ≤ r+1) :
    0 ≤ firstRise (r+1) u ∧ firstRise (r+1) u ≤ 1 := by
  have h : 2*(u:ℚ) ≤ r+1 := by exact_mod_cast hf
  have ur : 0 ≤ (u:ℚ) := Nat.cast_nonneg _
  unfold firstRise
  push_cast
  have hp : 0 < ((r:ℚ)+1)*((r+1)-2*u+1) := mul_pos (by positivity) (by linarith)
  constructor
  · exact div_nonneg (mul_nonneg ur (by linarith)) hp.le
  · apply (div_le_one hp).2
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (r:ℚ)+1-u+1 by linarith)]

private lemma wall {r u : ℕ} (h : r+1 = 2*u) : firstRise (r+1) u = 1 := by
  have hu : 0 < u := by omega
  rw [h]
  unfold firstRise
  push_cast
  field_simp
  all_goals push_cast; nlinarith

private lemma avg_bounds {r u : ℕ} (hf : 2*u ≤ r+1) (f : ℕ → ℚ) (a b : ℚ)
    (hl : a ≤ f (u-1) ∧ f (u-1) ≤ b)
    (hr : a ≤ f (min u (r/2)) ∧ f (min u (r/2)) ≤ b) :
    a ≤ nextAverage r u f ∧ nextAverage r u f ≤ b := by
  obtain ⟨hw,hw'⟩ := weights hf
  unfold nextAverage
  constructor
  · nlinarith only [mul_nonneg hw (sub_nonneg.mpr hl.1),
      mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr hr.1)]
  · nlinarith only [mul_nonneg hw (sub_nonneg.mpr hl.2),
      mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr hr.2)]

private lemma marginal_bounds (r u j : ℕ) (hf : 2*u ≤ r) :
    0 ≤ rise r u j ∧ rise r u j ≤ 1 := by
  induction r generalizing u j with
  | zero => simp [rise]
  | succ r ih =>
    cases j with
    | zero => exact weights hf
    | succ j => exact avg_bounds hf _ _ _ (ih _ _ (by omega)) (ih _ _ (by omega))

private lemma past_end (r u j : ℕ) (hj : r ≤ j) : rise r u j = 0 := by
  induction r generalizing u j with
  | zero => rfl
  | succ r ih =>
    cases j with
    | zero => omega
    | succ j => simp [rise,nextAverage,ih _ _ (by omega : r ≤ j)]

/-- Off the wall, exchanging the first two unlike steps pairs a rise-fall
with a fall-rise. This is the same cancellation in the ballot probabilities. -/
private lemma first_exchange (r u : ℕ) (hu : 2*u < r+2) :
    rise (r+2) u 0 = rise (r+2) u 1 := by
  cases u with
  | zero => simp [rise,nextAverage,firstRise]
  | succ v =>
    have hmin : min (v+1) ((r+1)/2) = v+1 := min_eq_left (by omega)
    simp only [rise,nextAverage,hmin,Nat.add_one_sub_one,firstRise]
    push_cast
    have hf : (2:ℚ)*(v+1) < r+2 := by exact_mod_cast hu
    have h₀ : 0 < (r:ℚ)+1 := by positivity
    field_simp (disch := first | positivity | (apply ne_of_gt; linarith) | linarith) <;> ring

private def dropAt (r u j : ℕ) : ℚ := rise r u j - rise r u (j+1)

private lemma avg_sub (r u : ℕ) (f g : ℕ → ℚ) :
    nextAverage r u f - nextAverage r u g = nextAverage r u (fun v => f v - g v) := by
  unfold nextAverage
  ring

private lemma drop_order (r i j s : ℕ) (hij : i ≤ j) (hj : 2*j ≤ r) :
    dropAt r i s ≤ dropAt r j s := by
  induction r generalizing i j s with
  | zero => simp [dropAt,rise]
  | succ r ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    cases s with
    | zero =>
      cases r with
      | zero => omega
      | succ r =>
        rw [dropAt,first_exchange r i (by omega),sub_self]
        unfold dropAt
        by_cases hb : 2*j < r+2
        · rw [first_exchange r j hb,sub_self]
        · change 0 ≤ firstRise (r+2) j - rise (r+2) j 1
          rw [wall (by omega : r+1+1=2*j)]
          linarith [(marginal_bounds (r+2) j 1 hj).2]
    | succ s =>
      simp only [dropAt,rise,avg_sub]
      let middle := dropAt r (j-1) s
      have hi : 2*i ≤ r+1 := by omega
      have lo : ∀ a, a ≤ j-1 → dropAt r a s ≤ middle :=
        fun a ha => ih a (j-1) s ha (by omega)
      have up : middle ≤ dropAt r (min j (r/2)) s :=
        ih _ _ _ (by omega) (by omega)
      exact le_trans (by
        apply (avg_bounds hi (fun a => dropAt r a s) (min (dropAt r (i-1) s) (dropAt r (min i (r/2)) s)) middle
          ⟨min_le_left _ _,lo _ (by omega)⟩ ⟨min_le_right _ _,lo _ (by omega)⟩).2)
        ((avg_bounds hj (fun a => dropAt r a s) middle (max middle (dropAt r (min j (r/2)) s))
          ⟨le_rfl,le_max_left _ _⟩ ⟨up,le_max_right _ _⟩).1)

/-- Every completion uses exactly u rises. -/
private lemma sum_rises (r u : ℕ) (hu : 2*u ≤ r) :
    ∑ s ∈ range r, rise r u s = (u:ℚ) := by
  induction r generalizing u with
  | zero => have : u = 0 := by omega
            simp [this]
  | succ r ih =>
    rw [sum_range_succ']
    simp only [rise,nextAverage,sum_add_distrib,← mul_sum]
    rw [ih (u-1) (by omega),ih (min u (r/2)) (by omega)]
    cases u with
    | zero => simp [firstRise]
    | succ u =>
      by_cases hb : 2*(u+1) ≤ r
      · rw [min_eq_left (by omega)]
        simp only [Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one]
        ring
      · rw [wall (by omega : r+1=2*(u+1))]
        simp

private lemma difference_bound (r i j s : ℕ) (hij : i ≤ j) (hj : 2*j ≤ r) (hs : s < r) :
    (s+1:ℚ) * (rise r j s - rise r i s) ≤ (j:ℚ)-i := by
  let d (t : ℕ) := rise r j t - rise r i t
  have hd : Antitone d := by
    apply antitone_nat_of_succ_le
    intro t
    have h := drop_order r i j t hij hj
    unfold dropAt at h
    dsimp [d]
    linarith
  have hn (t : ℕ) : 0 ≤ d t := by
    have h := hd (show t ≤ max t r from le_max_left _ _)
    have hp := le_max_right t r
    simpa [d,past_end r j _ hp,past_end r i _ hp] using h
  have hall : ∑ t ∈ range r, d t = (j:ℚ)-i := by
    simp only [d,sum_sub_distrib,sum_rises r j hj,sum_rises r i (by omega)]
  calc
    _ = ∑ _t ∈ range (s+1), d s := by simp [d,mul_sub]
    _ ≤ ∑ t ∈ range (s+1), d t := sum_le_sum (fun t ht => hd (by have := mem_range.mp ht; omega))
    _ ≤ ∑ t ∈ range r, d t := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun t _ _ => hn t)
    _ = _ := hall

/-- Iterating the first-step recursion keeps the unconditional marginal in
the interval spanned by all reachable suffix marginals. -/
private lemma envelope (k r a s : ℕ) (ha : 2*a ≤ r+k) (lo hi : ℚ)
    (h : ∀ v, a-k ≤ v → v ≤ a → 2*v ≤ r → lo ≤ rise r v s ∧ rise r v s ≤ hi) :
    lo ≤ rise (r+k) a (k+s) ∧ rise (r+k) a (k+s) ≤ hi := by
  induction k generalizing a with
  | zero => simpa using h a (by omega) le_rfl (by omega)
  | succ k ih =>
    rw [Nat.add_succ, Nat.succ_add]
    simp only [rise]
    apply avg_bounds ha
    · exact ih (a-1) (by omega) (fun v h₁ h₂ h₃ => h v (by omega) (by omega) h₃)
    · exact ih (min a ((r+k)/2)) (by omega) (fun v h₁ h₂ h₃ => h v (by omega) (by omega) h₃)

private lemma analytic_bound : ∀ n k u s : ℕ, k+s < 2*n → n-k ≤ u → u ≤ n → 2*u ≤ 2*n-k →
    |rise (2*n-k) u s - rise (2*n) n (k+s)| ≤ (k:ℚ)/(2*(s+1)) := by
  intro n k u s ht hlo hhi hu
  let r := 2*n-k
  have hr : r+k = 2*n := by dsimp [r]; omega
  have hs : s < r := by dsimp [r]; omega
  have hwidth (v w : ℕ) (hv : n-k ≤ v) (hw : 2*w ≤ r) :
      2*(w:ℚ)-2*v ≤ k := by
    have : 2*w ≤ k+2*v := by dsimp [r] at hw; omega
    have hq : (2:ℚ)*w ≤ k+2*v := by exact_mod_cast this
    linarith
  let b : ℚ := k/(2*(s+1))
  have bound (v w : ℕ) (hv : n-k ≤ v) (hw : 2*w ≤ r) (hvw : v ≤ w) :
      rise r w s - rise r v s ≤ b := by
    apply (le_div_iff₀ (by positivity : (0:ℚ) < 2*(s+1))).2
    linarith only [difference_bound r v w s hvw hw hs,hwidth v w hv hw]
  have hab (v : ℕ) (hv : n-k ≤ v) (hf : 2*v ≤ r) :
      rise r u s - b ≤ rise r v s ∧ rise r v s ≤ rise r u s + b := by
    have order (i j : ℕ) (hij : i ≤ j) (hj : 2*j ≤ r) : rise r i s ≤ rise r j s := by
      have h := antitone_nat_of_succ_le (f := fun t => rise r j t - rise r i t)
        (fun t => by have q := drop_order r i j t hij hj; unfold dropAt at q; linarith)
      have hh := h hs.le
      dsimp only at hh
      rw [past_end r j r le_rfl,past_end r i r le_rfl] at hh
      linarith
    have hb : 0 ≤ b := by dsimp [b]; positivity
    rcases le_total v u with h | h
    · constructor <;> linarith [bound v u hv hu h,order v u h hu]
    · constructor <;> linarith [bound u v hlo hf h,order u v h hf]
  have hav := envelope k r n s (by omega) (rise r u s-b) (rise r u s+b)
    (fun v hv _ hf => hab v hv hf)
  rw [hr] at hav
  apply abs_le.mpr
  constructor <;> linarith [hav.1,hav.2]

/-- Ballot count of admissible completions, for 2u ≤ r. -/
private def ballot (r u : ℕ) : ℚ :=
  ((r:ℚ)-2*u+1)*r.factorial / ((u.factorial:ℚ)*(r+1-u).factorial)

private lemma ballot_pos {r u : ℕ} (hu : 2*u ≤ r) : 0 < ballot r u := by
  have hq : 2*(u:ℚ) ≤ r := by exact_mod_cast hu
  unfold ballot
  apply div_pos (mul_pos (by linarith) (by positivity)) (by positivity)

private lemma ballot_up (r u : ℕ) (hu : 2*u ≤ r+1) :
    firstRise (r+1) u * ballot (r+1) u = if 0 < u then ballot r (u-1) else 0 := by
  cases u with
  | zero => simp [firstRise]
  | succ v =>
    simp only [Nat.zero_lt_succ,if_true,Nat.add_one_sub_one]
    have he : r+1+1-(v+1) = r+1-v := by omega
    have hq : 2*((v:ℚ)+1) ≤ r+1 := by exact_mod_cast hu
    unfold firstRise ballot
    rw [he,Nat.factorial_succ r,Nat.factorial_succ v]
    push_cast
    field_simp (disch := first | positivity | (apply ne_of_gt; linarith) | linarith)
    all_goals ring_nf
    all_goals field_simp [(show (r:ℚ)-v*2 ≠ 0 by linarith)] <;> ring

private lemma ballot_down (r u : ℕ) (hu : 2*u ≤ r+1) :
    (1-firstRise (r+1) u)*ballot (r+1) u = if 2*u ≤ r then ballot r u else 0 := by
  split_ifs with hd
  · have he : r+1+1-u = (r+1-u)+1 := by omega
    have hcast : ((r+1-u:ℕ):ℚ) = r+1-u := by
      rw [Nat.cast_sub (by omega : u ≤ r+1)]
      push_cast
      rfl
    have hq : 2*(u:ℚ) ≤ r := by exact_mod_cast hd
    unfold firstRise ballot
    rw [he,Nat.factorial_succ (r+1-u),Nat.factorial_succ r]
    push_cast
    rw [hcast]
    field_simp (disch := first | positivity | (apply ne_of_gt; linarith) | linarith)
    all_goals ring_nf
    all_goals field_simp [(show 2+(r:ℚ)-u*2 ≠ 0 by linarith),
      (show 2+(r:ℚ)-u ≠ 0 by linarith [Nat.cast_nonneg (α := ℚ) u])] <;> ring
  · rw [wall (by omega : r+1=2*u)]
    ring

private lemma counts (r u : ℕ) (hu : 2*u ≤ r) : (completions r u : ℚ) = ballot r u := by
  induction r generalizing u with
  | zero =>
    obtain rfl : u = 0 := by omega
    norm_num [completions,ballot]
  | succ r ih =>
    have up : ((if 0 < u then completions r (u-1) else 0 : ℕ):ℚ) =
        firstRise (r+1) u * ballot (r+1) u := by
      rw [ballot_up r u hu]
      split_ifs <;> simp [ih (u-1) (by omega)]
    have down : ((if 2*u ≤ r then completions r u else 0 : ℕ):ℚ) =
        (1-firstRise (r+1) u)*ballot (r+1) u := by
      rw [ballot_down r u hu]
      split_ifs with h
      · exact ih u h
      · rfl
    rw [completions,Nat.cast_add,up,down]
    ring

private lemma marked (r u j : ℕ) (hu : 2*u ≤ r) : (withRise r u j:ℚ) = rise r u j * ballot r u := by
  induction r generalizing u j with
  | zero => simp [withRise,rise]
  | succ r ih =>
    cases j with
    | zero =>
      rw [withRise,rise,ballot_up r u hu]
      split_ifs <;> simp [counts r (u-1) (by omega)]
    | succ j =>
      have up : ((if 0 < u then withRise r (u-1) j else 0 : ℕ):ℚ) =
          rise r (u-1) j * (firstRise (r+1) u * ballot (r+1) u) := by
        rw [ballot_up r u hu]
        split_ifs <;> simp [ih (u-1) j (by omega)]
      have down : ((if 2*u ≤ r then withRise r u j else 0 : ℕ):ℚ) =
          rise r (min u (r/2)) j * ((1-firstRise (r+1) u)*ballot (r+1) u) := by
        rw [ballot_down r u hu]
        split_ifs with h
        · rw [min_eq_left (by omega)]
          exact ih u j h
        · simp
      rw [withRise,Nat.cast_add,up,down,rise,nextAverage]
      ring

private lemma uniform (r u j : ℕ) (hu : 2*u ≤ r) : probability r u j = rise r u j := by
  rw [probability,marked r u j hu,counts r u hu]
  exact mul_div_cancel_right₀ _ (ballot_pos hu).ne'

theorem OMA.solution : type_of% @OMA.S_mo_127029.main := by
  intro n k u s ht hlo hhi hu
  rw [uniform _ _ _ hu,uniform _ _ _ le_rfl]
  exact analytic_bound n k u s ht hlo hhi hu
