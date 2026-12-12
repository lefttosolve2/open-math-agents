import OMAReductions.R_oeis_a087705_R1_H2_R1

/-!
# A087705, group 4. Escape under maximal-run acceleration
Credit: @detochenko

Let g(y) = floor(5y/3). On a run of residue one put x = 2y - 2, and
on a run of residue two put x = 2y - 1. In either case 3 divides x,
and the same coordinate evolves by x ↦ 5x/3 until the run ends.
After v = v₃(x) steps its value is u = 5^v (x / 3^v). If no multiple
of three was encountered, the residue has now switched. The new
coordinate is u+1 for even x and u-1 for odd x. Thus the accelerated
orbit of any counterexample stays in the multiples of three forever.

The 128 residues in the parent lie over just four classes mod 3^7.
We handle all their starts below 3^15 by a kernel computation and
leave four arithmetic progressions for this different dynamical system.
-/

namespace OMA.R_oeis_a087705_R1_H2_R1_H4_R1

/-- Accelerated escape for the class 1873 modulo 2187 beyond the first period. -/
def H1 : Prop := ∀ t : ℕ, 6561 ≤ t → ∃ j : ℕ, ¬ 3 ∣
  (fun x : ℕ =>
    let v := padicValNat 3 x
    let u := 5^v * (x / 3^v)
    if x % 2 = 0 then u + 1 else u - 1)^[j] (80250 + 93750*t)

/-- Accelerated escape for the class 1954 modulo 2187 beyond the first period. -/
def H2 : Prop := ∀ t : ℕ, 6561 ≤ t → ∃ j : ℕ, ¬ 3 ∣
  (fun x : ℕ =>
    let v := padicValNat 3 x
    let u := 5^v * (x / 3^v)
    if x % 2 = 0 then u + 1 else u - 1)^[j] (83724 + 93750*t)

/-- Accelerated escape for the class 2008 modulo 2187 beyond the first period. -/
def H3 : Prop := ∀ t : ℕ, 6561 ≤ t → ∃ j : ℕ, ¬ 3 ∣
  (fun x : ℕ =>
    let v := padicValNat 3 x
    let u := 5^v * (x / 3^v)
    if x % 2 = 0 then u + 1 else u - 1)^[j] (86040 + 93750*t)

/-- Accelerated escape for the class 2170 modulo 2187 beyond the first period. -/
def H4 : Prop := ∀ t : ℕ, 6561 ≤ t → ∃ j : ℕ, ¬ 3 ∣
  (fun x : ℕ =>
    let v := padicValNat 3 x
    let u := 5^v * (x / 3^v)
    if x % 2 = 0 then u + 1 else u - 1)^[j] (92985 + 93750*t)

/-- A whole constant run can be taken in one step. The offset is two
for residue one, and one for residue two. -/
theorem run (s k y b : ℕ) (hs : s = 1 ∨ s = 2) (he : 3^k * b + s = 2*y) :
    5^k * b + s = 2 * (fun z : ℕ => 5*z/3)^[k] y := by
  induction k generalizing y b with
  | zero => simpa using he
  | succ k ih =>
    rw [pow_succ', mul_assoc] at he
    have hc : 3^k * (5*b) + s = 2 * (5*y/3) := by
      rw [mul_left_comm]
      omega
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact ih _ _ hc

/-- At the end of a maximal run a surviving orbit must change residue.
The two offsets therefore alternate. -/
theorem run_survives (y x s : ℕ) (hy : 2 ≤ y)
    (miss : ∀ i : ℕ, ¬ 3 ∣ (fun z : ℕ => 5*z/3)^[i] y)
    (hs : s = 1 ∨ s = 2) (he : x + s = 2*y) :
    let w := (fun x : ℕ =>
    let v := padicValNat 3 x
    let u := 5^v * (x / 3^v)
    if x % 2 = 0 then u + 1 else u - 1) x
    ∃ (y' s' : ℕ), 2 ≤ y' ∧ (∀ i : ℕ, ¬ 3 ∣ (fun z : ℕ => 5*z/3)^[i] y') ∧
      (s' = 1 ∨ s' = 2) ∧ w + s' = 2*y' ∧ 3 ∣ w := by
  let k := padicValNat 3 x
  let b := x / 3^k
  let u := 5^k * b
  let g := fun z : ℕ => 5*z/3
  have hx : 3^k * b = x := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hb : ¬ 3 ∣ b := by
    intro h
    apply pow_succ_padicValNat_not_dvd (p := 3) (show x ≠ 0 by omega)
    rw [pow_succ]
    exact (mul_dvd_mul_left (3^k) h).trans (dvd_of_eq hx)
  have hu : ¬ 3 ∣ u := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h | h
    · exact (show ¬ 3 ∣ 5 by decide) (Nat.prime_three.dvd_of_dvd_pow h)
    · exact hb h
  have hr : u + s = 2 * g^[k] y := run s k y b hs (by rw [hx, he])
  have hg (j : ℕ) : 2 ≤ g^[j] y := by
    induction j with
    | zero => exact hy
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      change 2 ≤ 5 * g^[j] y / 3
      omega
  have hm : ¬ 3 ∣ g^[k] y := miss k
  have ht : ∀ i : ℕ, ¬ 3 ∣ g^[i] (g^[k] y) := by
    intro i
    rw [← Function.iterate_add_apply]
    exact miss _
  change ∃ y' s' : ℕ, 2 ≤ y' ∧ (∀ i : ℕ, ¬ 3 ∣ g^[i] y') ∧
    (s' = 1 ∨ s' = 2) ∧ (if x % 2 = 0 then u+1 else u-1) + s' = 2*y' ∧
    3 ∣ (if x % 2 = 0 then u+1 else u-1)
  have hk := hg k
  refine ⟨g^[k] y, 3-s, hk, ht, ?_⟩
  let m := g^[k] y
  have hm' : m = 3*(m/3)+1 ∨ m = 3*(m/3)+2 := by
    dsimp [m]
    omega
  change u + s = 2 * m at hr
  rcases hs with rfl | rfl
  · rw [if_neg (show ¬ x % 2 = 0 by omega)]
    rcases hm' with h | h
    · exact ⟨Or.inr rfl, by omega, 2*(m/3), by omega⟩
    · exact (hu ⟨2*(m/3)+1, by omega⟩).elim
  · rw [if_pos (show x % 2 = 0 by omega)]
    rcases hm' with h | h
    · exact (hu ⟨2*(m/3), by omega⟩).elim
    · exact ⟨Or.inl rfl, by omega, 2*(m/3)+1, by omega⟩

/- A short-circuiting Boolean test certifies the 26,244 small starts.
The six initial steps have already been applied, leaving at most 25 more. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem first_period (a t : ℕ) (ha : a ∈ [40126,41863,43021,46493]) (ht : t < 6561) :
    ∃ i ≤ 25, 3 ∣ (fun z : ℕ => 5*z/3)^[i] (a + 46875*t) := by
  let check := (Nat.rec (motive := fun _ => ℕ → Bool)
    (fun x => x % 3 == 0) (fun _ f x => x % 3 == 0 || f (5*x/3)))
  have hit : ([40126,41863,43021,46493] : List ℕ).all (fun c =>
      (List.range 81).all fun p => (List.range 81).all fun q =>
        check 25 (c + 46875*(p*81+q))) = true := by
    unfold check
    decide +kernel
  have hp := List.all_eq_true.mp (List.all_eq_true.mp hit a ha) (t/81)
    (List.mem_range.mpr (by omega))
  have hq := List.all_eq_true.mp hp (t%81) (List.mem_range.mpr (by omega))
  have hd : t/81*81 + t%81 = t := by omega
  change check 25 (a + 46875*(t/81*81 + t%81)) = true at hq
  rw [hd] at hq
  suffices ∀ (k n : ℕ), check k n = true → ∃ i ≤ k, 3 ∣ (fun z : ℕ => 5*z/3)^[i] n from
    this 25 _ hq
  intro k
  induction k with
  | zero =>
    intro n h
    change (n % 3 == 0) = true at h
    exact ⟨0, le_rfl, Nat.dvd_iff_mod_eq_zero.mpr (eq_of_beq h)⟩
  | succ k ih =>
    intro n h
    change ((n % 3 == 0) || check k (5*n/3)) = true at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨0, Nat.zero_le _, Nat.dvd_iff_mod_eq_zero.mpr (eq_of_beq h)⟩
    obtain ⟨i, hi, hhit⟩ := ih _ h
    exact ⟨i+1, Nat.succ_le_succ hi, by rw [Function.iterate_succ_apply]; exact hhit⟩

/-- If the accelerated orbit leaves the multiples of three, the slower
orbit has visited a multiple of three. -/
theorem hit_of_escape (a s c t : ℕ) (ha : a ∈ [40126,41863,43021,46493])
    (hs : s = 1 ∨ s = 2) (hc : c + s = 2*a) (hd : 3 ∣ c)
    (esc : 6561 ≤ t → ∃ j : ℕ, ¬ 3 ∣
      (fun x : ℕ =>
    let v := padicValNat 3 x
    let u := 5^v * (x / 3^v)
    if x % 2 = 0 then u + 1 else u - 1)^[j] (c + 93750*t)) :
    ∃ i : ℕ, 3 ∣ (fun z : ℕ => 5*z/3)^[i] (a + 46875*t) := by
  by_cases ht : t < 6561
  · obtain ⟨i, _, hi⟩ := first_period a t ha ht
    exact ⟨i, hi⟩
  let F := (fun x : ℕ =>
    let v := padicValNat 3 x
    let u := 5^v * (x / 3^v)
    if x % 2 = 0 then u + 1 else u - 1)
  let g := fun z : ℕ => 5*z/3
  by_contra! h
  have inv (j : ℕ) :
      ∃ (y r : ℕ), 2 ≤ y ∧ (∀ i : ℕ, ¬ 3 ∣ g^[i] y) ∧ (r = 1 ∨ r = 2) ∧
        F^[j] (c + 93750*t) + r = 2*y ∧ 3 ∣ F^[j] (c + 93750*t) := by
    induction j with
    | zero =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rw [Function.iterate_zero_apply]
      exact ⟨a + 46875*t, s, by omega, h, hs, by omega, by omega⟩
    | succ j ih =>
      obtain ⟨y, r, hy, miss, hr, he, _⟩ := ih
      rw [Function.iterate_succ_apply']
      exact run_survives y _ r hy miss hr he
  obtain ⟨j, hj⟩ := esc (by omega)
  obtain ⟨_, _, _, _, _, _, hdj⟩ := inv j
  exact hj hdj

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/reductions/oeis-a087705.R1.H2.R1.lean#L37-L40 (via LTS Wiki)
private lemma g_add (y s : ℕ) :
    (fun y : ℕ => 5 * y / 3) (y + 3 * s) = (fun y : ℕ => 5 * y / 3) y + 5 * s := by
  show 5 * (y + 3 * s) / 3 = 5 * y / 3 + 5 * s
  rw [show 5 * (y + 3 * s) = 5 * y + 3 * (5 * s) by ring, Nat.add_mul_div_left _ _ (by norm_num)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/reductions/oeis-a087705.R1.H2.R1.lean#L42-L54 (via LTS Wiki)
private lemma g_iter_add (j : ℕ) : ∀ y t : ℕ,
    (fun y : ℕ => 5 * y / 3)^[j] (y + 3 ^ (j + 1) * t) =
      (fun y : ℕ => 5 * y / 3)^[j] y + 3 * 5 ^ j * t := by
  induction j with
  | zero => intro y t; simp
  | succ j ih =>
    intro y t
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show 3 ^ (j + 1 + 1) * t = 3 * (3 ^ (j + 1) * t) by ring]
    have e := g_add y (3 ^ (j + 1) * t)
    dsimp only at e ⊢
    rw [e, show 5 * (3 ^ (j + 1) * t) = 3 ^ (j + 1) * (5 * t) by ring, ih]
    ring

/-- Six initial iterations convert the four ternary classes into progressions
of common difference 46875. -/
theorem initial_six (n r t a : ℕ) (he : r + 2187*t = n)
    (ha : (fun z : ℕ => 5*z/3)^[6] r = a)
    (hh : ∃ i : ℕ, 3 ∣ (fun z : ℕ => 5*z/3)^[i] (a + 46875*t)) :
    ∃ j : ℕ, 3 ∣ (fun z : ℕ => 5*z/3)^[j] n := by
  obtain ⟨i, hi⟩ := hh
  have hn : (fun z : ℕ => 5*z/3)^[6] n = a + 46875*t := by
    rw [← he, ← ha]
    exact g_iter_add 6 r t
  exact ⟨i+6, by rw [Function.iterate_add_apply, hn]; exact hi⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087705_R1_H2_R1.H4 := by
  intro h₁ h₂ h₃ h₄ n _ L hm _
  -- This stronger conclusion needs only the list, not the extra bit mask.
  have filter : L.all (fun r => decide (r % 2187 ∈ ([1873,1954,2008,2170] : List ℕ))) =
      true := by
    unfold L
    decide +kernel
  have h : n % 531441 % 2187 ∈ ([1873,1954,2008,2170] : List ℕ) :=
    of_decide_eq_true (List.all_eq_true.mp filter _ hm)
  rw [Nat.mod_mod_of_dvd n (by decide : 2187 ∣ 531441)] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  let t := n / 2187
  have eqn : n % 2187 + 2187*t = n := Nat.mod_add_div n 2187
  rcases h with h | h | h | h
  · rw [h] at eqn
    exact initial_six n 1873 t 40126 eqn (by decide)
      (hit_of_escape 40126 2 80250 t (by decide) (by decide) (by decide) (by decide) (h₁ t))
  · rw [h] at eqn
    exact initial_six n 1954 t 41863 eqn (by decide)
      (hit_of_escape 41863 2 83724 t (by decide) (by decide) (by decide) (by decide) (h₂ t))
  · rw [h] at eqn
    exact initial_six n 2008 t 43021 eqn (by decide)
      (hit_of_escape 43021 2 86040 t (by decide) (by decide) (by decide) (by decide) (h₃ t))
  · rw [h] at eqn
    exact initial_six n 2170 t 46493 eqn (by decide)
      (hit_of_escape 46493 1 92985 t (by decide) (by decide) (by decide) (by decide) (h₄ t))

end OMA.R_oeis_a087705_R1_H2_R1_H4_R1
