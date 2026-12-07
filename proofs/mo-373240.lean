import OMAStatements.S_mo_373240

-- Problem: Are stable matchings (noise-)stable?  (mo-373240)
-- Credit: @hooplajoop (building on the proof outline of @seionwon)


namespace OMA.S_mo_373240
open Finset Filter
open scoped Topology

theorem swapAt_swapAt {n : ℕ} (x : Profile n) (m : Move n) : swapAt (swapAt x m) m = x := by
  obtain ⟨⟨b, i⟩, a, c⟩ := m
  obtain ⟨x1, x2⟩ := x
  cases b <;> simp only [swapAt] <;> ext k l <;> by_cases h : k = i <;>
    simp [h, Function.update, Equiv.swap_apply_self]

theorem sum_swapAt {n : ℕ} (m : Move n) (f : Profile n → ℝ) :
    ∑ x, f (swapAt x m) = ∑ x, f x :=
  Fintype.sum_bijective (fun x => swapAt x m)
    (Function.Involutive.bijective (fun x => swapAt_swapAt x m)) _ _ (fun _ => rfl)

theorem sum_mul_swapAt {n : ℕ} (m : Move n) (f g : Profile n → ℝ) :
    ∑ x, f x * g (swapAt x m) = ∑ x, f (swapAt x m) * g x := by
  rw [← sum_swapAt m (fun x => f x * g (swapAt x m))]
  simp [swapAt_swapAt]

theorem sum_mul_step_eq {n : ℕ} (f g : Profile n → ℝ) :
    ∑ x, f x * step g x = ∑ x, f x * g x +
      (∑ m : Move n, ∑ x, (f x * g (swapAt x m) - f x * g x)) / moveCount n := by
  simp only [step, mul_add, Finset.sum_add_distrib, mul_div_assoc', Finset.mul_sum,
    ← Finset.sum_div, mul_sub]
  rw [Finset.sum_comm]

theorem sum_mul_step {n : ℕ} (f g : Profile n → ℝ) :
    ∑ x, f x * step g x = ∑ x, step f x * g x := by
  rw [show ∑ x, step f x * g x = ∑ x, g x * step f x from
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _), sum_mul_step_eq g f, sum_mul_step_eq f g]
  congr 2
  · funext x; exact mul_comm (f x) (g x)
  · refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_mul_swapAt]
    congr 1 <;> exact Finset.sum_congr rfl (fun x _ => mul_comm (f _) (g x))

theorem step_const {n : ℕ} (c : ℝ) : step (fun _ : Profile n => c) = fun _ => c := by
  funext x; simp [step]

theorem sum_step {n : ℕ} (f : Profile n → ℝ) : ∑ x, step f x = ∑ x, f x := by
  have := sum_mul_step (fun _ => (1:ℝ)) f
  simp only [one_mul, step_const] at this
  exact this

theorem step_smul {n : ℕ} (c : ℝ) (f : Profile n → ℝ) :
    step (fun x => c * f x) = fun x => c * step f x := by
  funext x; simp only [step, ← mul_sub, ← Finset.mul_sum]; ring

theorem tagStep_smul {n : ℕ} (c : ℝ) (f : TaggedState n → ℝ) :
    tagStep (fun x => c * f x) = fun x => c * tagStep f x := by
  funext x; exact congrFun (step_smul c (fun p => f (x.1, p))) x.2

theorem sum_mul_tagStep {n : ℕ} (f g : TaggedState n → ℝ) :
    ∑ x, f x * tagStep g x = ∑ x, tagStep f x * g x := by
  calc ∑ x, f x * tagStep g x
      = ∑ t, ∑ p, f (t, p) * step (fun q => g (t, q)) p :=
        Fintype.sum_prod_type (fun x : TaggedState n => f x * tagStep g x)
    _ = ∑ t, ∑ p, step (fun q => f (t, q)) p * g (t, p) :=
        Finset.sum_congr rfl (fun t _ => sum_mul_step (fun p => f (t, p)) (fun p => g (t, p)))
    _ = ∑ x, tagStep f x * g x :=
        (Fintype.sum_prod_type (fun x : TaggedState n => tagStep f x * g x)).symm

theorem sum_mul_iter {n : ℕ} (s : ℕ) (f g : TaggedState n → ℝ) :
    ∑ x, f x * (tagStep^[s] g) x = ∑ x, (tagStep^[s] f) x * g x := by
  induction s generalizing f g with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', sum_mul_tagStep, ih, Function.iterate_succ_apply]

/-- Pointwise rank-swap identity. -/
theorem swap_sub (φ : Fin n → ℝ) (a c r : Fin n) : φ (Equiv.swap a c r) - φ r =
    (if a = r then φ c - φ r else 0) + (if c = r then φ a - φ r else 0) := by
  by_cases ha : a = r <;> by_cases hc : c = r
  · subst ha; subst hc; simp
  · subst ha; simp [hc]
  · subst hc; simp [ha]
  · simp [ha, hc, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hc)]

theorem swap_sum {n : ℕ} (φ : Fin n → ℝ) (hφ : ∑ c, φ c = 0) (r : Fin n) :
    ∑ ac : Fin n × Fin n, (φ (Equiv.swap ac.1 ac.2 r) - φ r) = -(2 * n) * φ r := by
  rw [Fintype.sum_prod_type]
  simp only [swap_sub, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a c => if a = r then φ c - φ r else 0)]
  simp [Finset.sum_sub_distrib, hφ]
  ring

/-- Two ranks in distinct lists with vanishing row and column sums. -/
theorem step_two_rank {n : ℕ} (hn : 2 ≤ n) (G : Fin n → Fin n → ℝ)
    (hrow : ∀ s, ∑ r, G r s = 0) (hcol : ∀ r, ∑ s, G r s = 0) (i j : Fin n) :
    step (fun p : Profile n => G (p.1 i j) (p.2 j i)) =
      fun p => (1 - 2 / relaxation n) * G (p.1 i j) (p.2 j i) := by
  funext p
  have hsum : ∑ m : Move n, (G ((swapAt p m).1 i j) ((swapAt p m).2 j i) - G (p.1 i j) (p.2 j i))
      = -(4 * n) * G (p.1 i j) (p.2 j i) := by
    rw [Fintype.sum_prod_type, Fintype.sum_eq_add (true, i) (false, j) (by simp)]
    · have e1 := swap_sum (fun r => G r (p.2 j i)) (hrow _) (p.1 i j)
      have e2 := swap_sum (fun s => G (p.1 i j) s) (hcol _) (p.2 j i)
      simp only [swapAt, if_true, Bool.false_eq_true, if_false, Function.update_self,
        Equiv.trans_apply] at *
      rw [e1, e2]; ring
    · rintro ⟨b, l⟩ ⟨h1, h2⟩
      refine Finset.sum_eq_zero (fun ac _ => ?_)
      cases b
      · have : j ≠ l := fun h => h2 (by rw [h])
        simp [swapAt, Function.update_of_ne this]
      · have : i ≠ l := fun h => h1 (by rw [h])
        simp [swapAt, Function.update_of_ne this]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [step]
  rw [hsum]
  simp only [moveCount, relaxation]
  field_simp
  ring

/-- Double centering of a rank table. -/
noncomputable def dc {n : ℕ} (H : Fin n → Fin n → ℝ) (r s : Fin n) : ℝ :=
  H r s - avg (H r) - avg (fun i => H i s) + avg (fun i => avg (H i))

theorem avg_fin {n : ℕ} (f : Fin n → ℝ) : avg f = (∑ i, f i) / n := by
  simp [avg]

theorem dc_row {n : ℕ} (hn : n ≠ 0) (H : Fin n → Fin n → ℝ) (s : Fin n) :
    ∑ r, dc H r s = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [dc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, avg_fin]
  field_simp
  ring

theorem dc_col {n : ℕ} (hn : n ≠ 0) (H : Fin n → Fin n → ℝ) (r : Fin n) :
    ∑ s, dc H r s = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [dc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, avg_fin, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun s i => H i s)]
  field_simp
  ring

theorem tagStep_witness (k : ℕ) :
    tagStep (witness k) = fun x => eigen k * witness k x := by
  funext x
  have := step_two_rank (n := k+2) (by omega) (dc (triangle (k+2)))
    (dc_row (by omega) _) (dc_col (by omega) _) x.1.1 x.1.2
  exact congrFun this x.2

theorem iter_witness (k s : ℕ) :
    tagStep^[s] (witness k) = fun x => eigen k ^ s * witness k x := by
  induction s with
  | zero => funext x; simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, tagStep_smul, tagStep_witness]
    funext x; ring

/-- Even-time Cauchy-Schwarz bound. -/
theorem even_bound (k s : ℕ) :
    eigen k ^ (2*s) * mass k ^ 2 ≤ overlap (k+2) (2*s) * energy k := by
  set F : TaggedState (k+2) → ℝ := matched
  set W := witness k
  set U := tagStep^[s] F
  have hUU : ∑ x, F x * (tagStep^[2*s] F) x = ∑ x, U x * U x := by
    rw [two_mul, Function.iterate_add_apply, sum_mul_iter]
  have hUW : ∑ x, U x * W x = eigen k ^ s * ∑ x, F x * W x := by
    rw [← sum_mul_iter, iter_witness, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ U W
  have hm : mass k = ((k+2:ℕ):ℝ) * (∑ x, F x * W x) / Fintype.card (TaggedState (k+2)) := by
    simp only [mass, moment, avg, tagged]; ring
  have he : energy k = ((k+2:ℕ):ℝ) * (∑ x, W x ^ 2) / Fintype.card (TaggedState (k+2)) := by
    simp only [energy, moment, avg, sq]; ring
  have ho : overlap (k+2) (2*s) =
      ((k+2:ℕ):ℝ) * (∑ x, U x ^ 2) / Fintype.card (TaggedState (k+2)) := by
    simp only [overlap, avg, sq]; rw [hUU]; ring
  rw [hm, he, ho]
  have hC : (0:ℝ) < Fintype.card (TaggedState (k+2)) := by
    exact_mod_cast Fintype.card_pos
  have key : (eigen k ^ s) ^ 2 * (∑ x, F x * W x) ^ 2 ≤ (∑ x, U x ^ 2) * ∑ x, W x ^ 2 := by
    rw [← mul_pow, ← hUW]; exact cs
  have hN : (0:ℝ) ≤ ((k+2:ℕ):ℝ) ^ 2 := by positivity
  have hnum : eigen k ^ (2*s) * (((k+2:ℕ):ℝ) * ∑ x, F x * W x) ^ 2 ≤
      (((k+2:ℕ):ℝ) * ∑ x, U x ^ 2) * (((k+2:ℕ):ℝ) * ∑ x, W x ^ 2) := by
    rw [mul_comm 2 s, pow_mul]
    nlinarith [mul_le_mul_of_nonneg_left key hN]
  rw [div_pow, div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity),
    ← sq]
  exact mul_le_mul_of_nonneg_right hnum (by positivity)

/-- The two tagged ranks are jointly uniform. -/
theorem sum_profile_uniform (k : ℕ) (i j : Fin (k+2)) (φ : Fin (k+2) → Fin (k+2) → ℝ) :
    ((k+2:ℕ):ℝ)^2 * ∑ p : Profile (k+2), φ (p.1 i j) (p.2 j i) =
      Fintype.card (Profile (k+2)) * ∑ r, ∑ s, φ r s := by
  have inv : ∀ c d : Fin (k+2), ∑ p : Profile (k+2), φ (p.1 i j) (p.2 j i) =
      ∑ p : Profile (k+2), φ (p.1 i j + c) (p.2 j i + d) := by
    intro c d
    let T : Profile (k+2) ≃ Profile (k+2) :=
      Equiv.prodCongr (Equiv.piCongrRight fun _ => Equiv.mulLeft (Equiv.addRight c))
        (Equiv.piCongrRight fun _ => Equiv.mulLeft (Equiv.addRight d))
    exact (Fintype.sum_equiv T _ _ (fun p => by simp [T, Equiv.Perm.mul_apply])).symm
  have shift : ∀ r s : Fin (k+2), ∑ c : Fin (k+2), ∑ d : Fin (k+2), φ (r + c) (s + d) =
      ∑ a, ∑ b, φ a b := by
    intro r s
    rw [Fintype.sum_equiv (Equiv.addLeft r) (fun c => ∑ d : Fin (k+2), φ (r + c) (s + d))
      (fun a => ∑ d : Fin (k+2), φ a (s + d)) (fun _ => rfl)]
    exact Finset.sum_congr rfl (fun a _ =>
      Fintype.sum_equiv (Equiv.addLeft s) _ _ (fun _ => rfl))
  calc ((k+2:ℕ):ℝ)^2 * ∑ p : Profile (k+2), φ (p.1 i j) (p.2 j i)
      = ∑ c : Fin (k+2), ∑ d : Fin (k+2), ∑ p : Profile (k+2), φ (p.1 i j + c) (p.2 j i + d) := by
        simp only [← inv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = ∑ p : Profile (k+2), ∑ c : Fin (k+2), ∑ d : Fin (k+2), φ (p.1 i j + c) (p.2 j i + d) := by
        refine (Finset.sum_congr rfl (fun c _ => Finset.sum_comm)).trans Finset.sum_comm
    _ = Fintype.card (Profile (k+2)) * ∑ r, ∑ s, φ r s := by
        simp only [shift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem energy_eq (k : ℕ) :
    energy k = (∑ r, ∑ s, dc (triangle (k+2)) r s ^ 2) / ((k+2:ℕ):ℝ) := by
  have hP : (0:ℝ) < Fintype.card (Profile (k+2)) := by exact_mod_cast Fintype.card_pos
  have hN : (0:ℝ) < ((k+2:ℕ):ℝ) := by positivity
  have hsum : ∑ x : TaggedState (k+2), witness k x * witness k x =
      Fintype.card (Profile (k+2)) * ∑ r, ∑ s, dc (triangle (k+2)) r s ^ 2 := by
    rw [Fintype.sum_prod_type]
    have : ∀ t : Fin (k+2) × Fin (k+2), ∑ p : Profile (k+2), witness k (t, p) * witness k (t, p)
        = Fintype.card (Profile (k+2)) * (∑ r, ∑ s, dc (triangle (k+2)) r s ^ 2)
          / ((k+2:ℕ):ℝ)^2 := by
      intro t
      rw [eq_div_iff (by positivity), mul_comm, ← sum_profile_uniform k t.1 t.2
        (fun r s => dc (triangle (k+2)) r s ^ 2)]
      congr 1
      exact Finset.sum_congr rfl (fun p _ => by simp only [witness, dc]; ring)
    rw [Finset.sum_congr rfl (fun t _ => this t), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
    field_simp
    push_cast
    ring
  simp only [energy, moment, avg, hsum, Fintype.card_prod, Fintype.card_fin]
  push_cast
  field_simp

theorem dc_sq_le {n : ℕ} (hn : n ≠ 0) (H : Fin n → Fin n → ℝ) :
    ∑ r, ∑ s, dc H r s ^ 2 ≤ ∑ r, ∑ s, H r s ^ 2 := by
  set A := fun r => avg (H r)
  set B := fun s => avg (fun i => H i s)
  set C := avg (fun i => avg (H i))
  have hH : ∀ r s, H r s = dc H r s + (A r + B s - C) := by
    intro r s; simp only [dc, A, B, C]; ring
  have c1 : ∑ r, ∑ s, dc H r s * A r = 0 := Finset.sum_eq_zero (fun r _ => by
    rw [← Finset.sum_mul, dc_col hn, zero_mul])
  have c2 : ∑ r, ∑ s, dc H r s * B s = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun s _ => by rw [← Finset.sum_mul, dc_row hn, zero_mul])
  have c3 : ∑ r, ∑ s, dc H r s * C = 0 := Finset.sum_eq_zero (fun r _ => by
    rw [← Finset.sum_mul, dc_col hn, zero_mul])
  have expand : ∑ r, ∑ s, H r s ^ 2 = ∑ r, ∑ s, dc H r s ^ 2 +
      2 * (∑ r, ∑ s, dc H r s * A r + ∑ r, ∑ s, dc H r s * B s - ∑ r, ∑ s, dc H r s * C) +
      ∑ r, ∑ s, (A r + B s - C) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
    rw [hH r s]; simp only [dc]; ring
  rw [expand, c1, c2, c3]
  have : 0 ≤ ∑ r, ∑ s, (A r + B s - C) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  linarith

theorem M3 (v d : ℝ) (hd : 0 ≤ d) :
    3 * d * (max 0 v) ^ 2 ≤ (max 0 (v + d)) ^ 3 - (max 0 v) ^ 3 := by
  rcases le_or_gt v 0 with hv | hv
  · rw [max_eq_left hv]; simp
  · rw [max_eq_right hv.le, max_eq_right (by linarith)]
    nlinarith [mul_nonneg hd hv.le, mul_nonneg (mul_nonneg hd hd) hv.le, pow_nonneg hd 3]

theorem M4 (v d : ℝ) (hd : 0 ≤ d) :
    4 * d * (max 0 v) ^ 3 ≤ (max 0 (v + d)) ^ 4 - (max 0 v) ^ 4 := by
  rcases le_or_gt v 0 with hv | hv
  · rw [max_eq_left hv]; simp
  · rw [max_eq_right hv.le, max_eq_right (by linarith)]
    have h1 := mul_nonneg (mul_nonneg hd hd) (mul_nonneg hv.le hv.le)
    have h2 := mul_nonneg (mul_nonneg hd hd) (mul_nonneg hd hv.le)
    have h3 := pow_nonneg hd 4
    nlinarith

theorem inner_tel (n : ℕ) (a x : ℝ) (ha : 0 ≤ a) :
    ∑ r ∈ range n, a * (max 0 (1 - ((r + 1) * a + x) / 4)) ^ 2 ≤
      4 / 3 * (max 0 (1 - x / 4)) ^ 3 := by
  set f : ℕ → ℝ := fun r => (max 0 (1 - (r * a + x) / 4)) ^ 3
  have step : ∀ r : ℕ, a * (max 0 (1 - ((r + 1) * a + x) / 4)) ^ 2 ≤ 4 / 3 * (f r - f (r+1)) := by
    intro r
    have := M3 (1 - ((r + 1) * a + x) / 4) (a / 4) (by positivity)
    simp only [f]; push_cast
    have e : 1 - ((r + 1) * a + x) / 4 + a / 4 = 1 - (r * a + x) / 4 := by ring
    rw [e] at this
    linarith
  calc _ ≤ ∑ r ∈ range n, 4 / 3 * (f r - f (r+1)) := Finset.sum_le_sum (fun r _ => step r)
    _ = 4 / 3 * (f 0 - f n) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ 4 / 3 * f 0 := by
        have : 0 ≤ f n := pow_nonneg (le_max_left _ _) _
        linarith
    _ = _ := by simp [f]

theorem outer_tel (n : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    ∑ s ∈ range n, b * (4 / 3 * (max 0 (1 - (s + 1) * b / 4)) ^ 3) ≤ 4 / 3 := by
  set g : ℕ → ℝ := fun s => (max 0 (1 - s * b / 4)) ^ 4
  have step : ∀ s : ℕ, b * (4 / 3 * (max 0 (1 - (s + 1) * b / 4)) ^ 3) ≤
      4 / 3 * (g s - g (s+1)) := by
    intro s
    have := M4 (1 - (s + 1) * b / 4) (b / 4) (by positivity)
    simp only [g]; push_cast
    have e : 1 - (s + 1) * b / 4 + b / 4 = 1 - s * b / 4 := by ring
    rw [e] at this
    linarith
  calc _ ≤ ∑ s ∈ range n, 4 / 3 * (g s - g (s+1)) := Finset.sum_le_sum (fun s _ => step s)
    _ = 4 / 3 * (g 0 - g n) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ 4 / 3 * g 0 := by
        have : 0 ≤ g n := pow_nonneg (le_max_left _ _) _
        linarith
    _ = 4 / 3 := by simp [g]

theorem triangle_sq_le {n : ℕ} (hn : 2 ≤ n) :
    (∑ r, ∑ s, triangle n r s ^ 2) / n ≤ 4 / 3 := by
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn0 : (0:ℝ) < n := by positivity
  set a := 1 / Real.log n
  set b := Real.log n / n
  have hab : a * b = 1 / n := by simp only [a, b]; field_simp
  have key : (∑ r, ∑ s, triangle n r s ^ 2) / n =
      ∑ s ∈ range n, b * ∑ r ∈ range n, a * (max 0 (1 - ((r + 1) * a + (s + 1) * b) / 4)) ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_div]
    rw [← Fin.sum_univ_eq_sum_range (fun s => b * ∑ r ∈ range n,
      a * (max 0 (1 - ((r + 1) * a + (s + 1) * b) / 4)) ^ 2)]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Fin.sum_univ_eq_sum_range (fun r => a * (max 0 (1 - ((r + 1) * a + (s + 1) * b) / 4)) ^ 2),
      Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [triangle]
    push_cast
    rw [← mul_assoc, mul_comm b a, hab]
    simp only [a, b]
    field_simp
  rw [key]
  calc _ ≤ ∑ s ∈ range n, b * (4 / 3 * (max 0 (1 - (s + 1) * b / 4)) ^ 3) := by
        refine Finset.sum_le_sum (fun s _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact inner_tel n a ((s + 1) * b) (by positivity)
    _ ≤ 4 / 3 := outer_tel n b (by positivity)

theorem energy_le (k : ℕ) : energy k ≤ 4 / 3 := by
  rw [energy_eq]
  have hN : (0:ℝ) < ((k+2:ℕ):ℝ) := by positivity
  calc _ ≤ (∑ r, ∑ s, triangle (k+2) r s ^ 2) / ((k+2:ℕ):ℝ) :=
        div_le_div_of_nonneg_right (dc_sq_le (by omega) _) hN.le
    _ ≤ 4 / 3 := triangle_sq_le (by omega)


theorem swapAt_diag {n : ℕ} (x : Profile n) (b : Bool) (i a : Fin n) :
    swapAt x ((b, i), (a, a)) = x := by
  obtain ⟨x1, x2⟩ := x
  cases b <;> simp [swapAt]

theorem count_offdiag (n : ℕ) :
    ∑ m : Move n, (if m.2.1 = m.2.2 then (0:ℝ) else 1) = moveCount n := by
  have h1 : ∀ a : Fin n, ∑ c : Fin n, (if a = c then (0:ℝ) else 1) = n - 1 := by
    intro a
    have : ∑ c : Fin n, (if a = c then (0:ℝ) else 1) =
        ∑ c : Fin n, (1 - if a = c then (1:ℝ) else 0) :=
      Finset.sum_congr rfl (fun c _ => by split_ifs <;> norm_num)
    rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq]; simp
  simp only [Fintype.sum_prod_type, h1, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, moveCount]
  push_cast; ring

theorem moveCount_pos {n : ℕ} (hn : 2 ≤ n) : 0 < moveCount n := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have : (0:ℝ) < (n:ℝ)^2 := pow_pos (by linarith) 2
  simp only [moveCount]
  exact mul_pos (mul_pos two_pos this) (by linarith)

theorem step_eq_avg {n : ℕ} (hn : 2 ≤ n) (f : Profile n → ℝ) (x : Profile n) :
    step f x = (∑ m : Move n, if m.2.1 = m.2.2 then 0 else f (swapAt x m)) / moveCount n := by
  have hM := (moveCount_pos hn).ne'
  have key : ∑ m : Move n, (f (swapAt x m) - f x) =
      (∑ m : Move n, if m.2.1 = m.2.2 then 0 else f (swapAt x m)) -
      (∑ m : Move n, if m.2.1 = m.2.2 then (0:ℝ) else 1) * f x := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    obtain ⟨⟨b, i⟩, a, c⟩ := m
    by_cases h : a = c
    · subst h; simp [swapAt_diag]
    · simp [h]
  rw [step, key, count_offdiag]
  field_simp
  ring

theorem step_mono {n : ℕ} (hn : 2 ≤ n) {f g : Profile n → ℝ} (h : ∀ x, f x ≤ g x)
    (x : Profile n) : step f x ≤ step g x := by
  rw [step_eq_avg hn, step_eq_avg hn]
  apply div_le_div_of_nonneg_right _ (moveCount_pos hn).le
  exact Finset.sum_le_sum (fun m _ => by split_ifs; exacts [le_rfl, h _])

theorem step_add {n : ℕ} (f g : Profile n → ℝ) :
    step (fun x => f x + g x) = fun x => step f x + step g x := by
  funext x; simp only [step, add_sub_add_comm, Finset.sum_add_distrib]; ring

theorem tagStep_mono {n : ℕ} (hn : 2 ≤ n) {f g : TaggedState n → ℝ} (h : ∀ x, f x ≤ g x)
    (x : TaggedState n) : tagStep f x ≤ tagStep g x :=
  step_mono hn (fun p => h (x.1, p)) x.2

theorem iter_mono {n : ℕ} (hn : 2 ≤ n) (t : ℕ) {f g : TaggedState n → ℝ} (h : ∀ x, f x ≤ g x) :
    ∀ x, (tagStep^[t] f) x ≤ (tagStep^[t] g) x := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact tagStep_mono hn ih x

theorem tagStep_add {n : ℕ} (f g : TaggedState n → ℝ) :
    tagStep (fun x => f x + g x) = fun x => tagStep f x + tagStep g x := by
  funext x; exact congrFun (step_add (fun p => f (x.1, p)) (fun p => g (x.1, p))) x.2

theorem iter_add {n : ℕ} (t : ℕ) (f g : TaggedState n → ℝ) :
    tagStep^[t] (fun x => f x + g x) = fun x => (tagStep^[t] f) x + (tagStep^[t] g) x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, tagStep_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem iter_const {n : ℕ} (t : ℕ) (c : ℝ) :
    tagStep^[t] (fun _ : TaggedState n => c) = fun _ => c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x; exact congrFun (step_const c) x.2

theorem iter_tag {n : ℕ} (t : ℕ) (g : TaggedState n → ℝ) (t0 : Fin n × Fin n) (p : Profile n) :
    (tagStep^[t] g) (t0, p) = (step^[t] (fun q => g (t0, q))) p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    show step (fun q => (tagStep^[t] g) (t0, q)) p = _
    congr 1
    funext q; exact ih q

theorem sum_iter_step {n : ℕ} (t : ℕ) (f : Profile n → ℝ) :
    ∑ p, (step^[t] f) p = ∑ p, f p := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', sum_step, ih]

theorem step_one_rank {n : ℕ} (hn : 2 ≤ n) (φ : Fin n → ℝ) (hφ : ∑ r, φ r = 0) (i j : Fin n) :
    step (fun p : Profile n => φ (p.1 i j)) = fun p => (1 - 1 / relaxation n) * φ (p.1 i j) := by
  funext p
  have hsum : ∑ m : Move n, (φ ((swapAt p m).1 i j) - φ (p.1 i j)) = -(2 * n) * φ (p.1 i j) := by
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single (true, i)]
    · have e1 := swap_sum φ hφ (p.1 i j)
      simp only [swapAt, if_true, Function.update_self, Equiv.trans_apply]
      exact e1
    · rintro ⟨b, l⟩ h1
      refine Finset.sum_eq_zero (fun ac _ => ?_)
      cases b
      · simp [swapAt]
      · have : i ≠ l := fun h => h1 (by rw [h])
        simp [swapAt, Function.update_of_ne this]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [step]
  rw [hsum]
  simp only [moveCount, relaxation]
  field_simp
  ring

theorem iter_rank {n : ℕ} (hn : 2 ≤ n) (φ : Fin n → ℝ) (hφ : ∑ r, φ r = 0) (t : ℕ) :
    tagStep^[t] (fun x : TaggedState n => φ (x.2.1 x.1.1 x.1.2)) =
      fun x => (1 - 1 / relaxation n) ^ t * φ (x.2.1 x.1.1 x.1.2) := by
  induction t with
  | zero => funext x; simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, tagStep_smul]
    funext x
    have := congrFun (step_one_rank hn φ hφ x.1.1 x.1.2) x.2
    simp only [tagStep] at *
    rw [this]; ring

theorem count_lt {n K : ℕ} (hK : K ≤ n) : ∑ r : Fin n, (if r.val < K then (1:ℝ) else 0) = K := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if r < K then (1:ℝ) else 0) n,
    ← Finset.sum_range_add_sum_Ico _ hK]
  rw [Finset.sum_congr rfl (fun r hr => if_pos (Finset.mem_range.1 hr)),
    Finset.sum_congr rfl (fun r hr => if_neg (not_lt.2 (Finset.mem_Ico.1 hr).1))]
  simp

theorem sum_tagged {n : ℕ} (f : TaggedState n → ℝ) :
    ∑ x, f x = ∑ i, ∑ j, ∑ p, f ((i, j), p) := by
  simp only [Fintype.sum_prod_type]

theorem sum_matched {n : ℕ} (p : Profile n) (i : Fin n) :
    ∑ j, matched ((i, j), p) = 1 := by
  simp [matched]

/-- Upper bound through the old partner rank and the static proposer-rank tail. -/
theorem overlap_upper {n : ℕ} (hn : 2 ≤ n) (K : ℕ) (hK : K ≤ n) (t : ℕ) :
    overlap n t ≤ (1 - 1 / relaxation n) ^ t + K / n +
      (∑ i : Fin n, ∑ p : Profile n, (if K ≤ (p.1 i (partner p i)).val then (1:ℝ) else 0)) /
        (n * Fintype.card (Profile n)) := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hτ : (2:ℝ) ≤ relaxation n := by simp only [relaxation]; nlinarith
  set lam := 1 - 1 / relaxation n with hlam
  have hlam0 : 0 ≤ lam := by
    rw [hlam, sub_nonneg, div_le_one (by linarith)]; linarith
  have hP : (0:ℝ) < Fintype.card (Profile n) := by exact_mod_cast Fintype.card_pos
  set F : TaggedState n → ℝ := matched with hFdef
  set φ : Fin n → ℝ := fun r => (if r.val < K then (1:ℝ) else 0) - K / n with hφdef
  have hφ : ∑ r, φ r = 0 := by
    simp only [φ, Finset.sum_sub_distrib, count_lt hK, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  set Bi : Fin n → Profile n → ℝ :=
    fun i q => if K ≤ (q.1 i (partner q i)).val then (1:ℝ) else 0 with hBi
  set B : TaggedState n → ℝ := fun x => Bi x.1.1 x.2 with hB
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    simp only [F, matched]; split_ifs <;> norm_num
  have hFAB : ∀ x, F x ≤ (fun x => (fun _ => (K:ℝ) / n) x + φ (x.2.1 x.1.1 x.1.2)) x + B x := by
    intro x
    simp only [F, φ, B, Bi, matched]
    by_cases h1 : partner x.2 x.1.1 = x.1.2
    · rw [if_pos h1]
      by_cases h3 : (x.2.1 x.1.1 x.1.2).val < K
      · rw [if_pos h3]; split_ifs <;> norm_num
      · rw [if_neg h3, if_pos (by rw [h1]; omega)]; norm_num
    · rw [if_neg h1]; split_ifs <;> norm_num
  have hiter : ∀ x, (tagStep^[t] F) x ≤ (K:ℝ) / n + lam ^ t * φ (x.2.1 x.1.1 x.1.2) +
      (tagStep^[t] B) x := by
    intro x
    have := iter_mono hn t hFAB x
    rw [iter_add, iter_add, iter_const, iter_rank hn φ hφ] at this
    exact this
  have hφ1 : ∀ r, φ r ≤ 1 := fun r => by
    simp only [φ]; split_ifs <;> [skip; skip] <;> linarith [div_nonneg (Nat.cast_nonneg K) hn0.le]
  have hpt : ∀ x, F x * (tagStep^[t] F) x ≤ F x * ((K:ℝ) / n + lam ^ t) + F x * (tagStep^[t] B) x := by
    intro x
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (le_trans (hiter x) ?_) (hF0 x)
    have := mul_le_mul_of_nonneg_left (hφ1 (x.2.1 x.1.1 x.1.2)) (pow_nonneg hlam0 t)
    linarith
  have hsumF : ∑ x, F x = n * Fintype.card (Profile n) := by
    rw [sum_tagged]
    simp only [F]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
    simp [sum_matched]
  have hsumB : ∑ x, F x * (tagStep^[t] B) x = ∑ i, ∑ p, Bi i p := by
    rw [sum_tagged]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm, ← sum_iter_step t (Bi i)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [iter_tag]
    show ∑ j, matched ((i, j), p) * (step^[t] (Bi i)) p = _
    rw [← Finset.sum_mul, sum_matched, one_mul]
  have htot : ∑ x, F x * (tagStep^[t] F) x ≤
      ((K:ℝ) / n + lam ^ t) * (n * Fintype.card (Profile n)) + ∑ i, ∑ p, Bi i p := by
    rw [← hsumF, ← hsumB, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun x _ => by linarith [hpt x])
  have hcard : (Fintype.card (TaggedState n) : ℝ) = n * n * Fintype.card (Profile n) := by
    simp [Fintype.card_prod]
  simp only [overlap, avg, hcard]
  rw [show (n:ℝ) * ((∑ x, F x * (tagStep^[t] F) x) / (n * n * Fintype.card (Profile n))) =
    (∑ x, F x * (tagStep^[t] F) x) / (n * Fintype.card (Profile n)) by field_simp]
  rw [div_le_iff₀ (by positivity)]
  have : ((K:ℝ) / n + lam ^ t) * (n * Fintype.card (Profile n)) + ∑ i, ∑ p, Bi i p =
      (lam ^ t + K / n + (∑ i, ∑ p, Bi i p) / (n * Fintype.card (Profile n))) *
        (n * Fintype.card (Profile n)) := by
    field_simp; ring
  linarith


theorem overlap_even_nonneg {n : ℕ} (s : ℕ) : 0 ≤ overlap n (2*s) := by
  have h : ∑ x : TaggedState n, matched x * (tagStep^[2*s] matched) x =
      ∑ x : TaggedState n, (tagStep^[s] (matched : TaggedState n → ℝ)) x *
        (tagStep^[s] (matched : TaggedState n → ℝ)) x := by
    rw [two_mul, Function.iterate_add_apply, sum_mul_iter]
  simp only [overlap, avg]
  rw [h]
  exact mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _))

theorem pow_le_exp (x : ℝ) (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-(m * x)) := by
  calc (1 - x) ^ m ≤ (Real.exp (-x)) ^ m :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) m
    _ = Real.exp (-(m * x)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem exp_le_pow (x : ℝ) (hx1 : x < 1) (m : ℕ) :
    Real.exp (-(m * (x / (1 - x)))) ≤ (1 - x) ^ m := by
  have h1 : 0 < 1 - x := by linarith
  have key : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
    have := Real.add_one_le_exp (x / (1 - x))
    have e : x / (1 - x) + 1 = (1 - x)⁻¹ := by field_simp; ring
    rw [e] at this
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1]
    exact this
  calc Real.exp (-(m * (x / (1 - x)))) = (Real.exp (-(x / (1 - x)))) ^ m := by
        rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ (1 - x) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le key m

theorem relax_eq (k : ℕ) : relaxation (k+2) = ((k:ℝ) + 2) * ((k:ℝ) + 1) := by
  simp only [relaxation]; push_cast; ring

theorem relax_ge (k : ℕ) : (k:ℝ) + 2 ≤ relaxation (k+2) := by
  rw [relax_eq]; nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem relax_tendsto : Tendsto (fun k : ℕ => relaxation (k+2)) atTop atTop :=
  tendsto_atTop_mono (fun k => by linarith [relax_ge k]) tendsto_natCast_atTop_atTop

theorem inv_relax_tendsto : Tendsto (fun k : ℕ => 1 / relaxation (k+2)) atTop (𝓝 0) := by
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp relax_tendsto

theorem energy_nonneg (k : ℕ) : 0 ≤ energy k := by
  simp only [energy, moment, avg]
  exact mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _))

/-- Parity transfer: every time is within one step of an even time. -/
theorem parity_lower {η : ℕ → ℝ} (hη : ∀ k t, |overlap (k+2) (t+1) - overlap (k+2) t| ≤ η k)
    (k t : ℕ) : ∃ s, 2 * s ≤ t ∧ overlap (k+2) (2*s) - |η k| ≤ overlap (k+2) t := by
  obtain ⟨s, hs | hs⟩ := Nat.even_or_odd' t
  · exact ⟨s, hs.ge, by subst hs; linarith [abs_nonneg (η k)]⟩
  · refine ⟨s, by omega, ?_⟩
    subst hs
    have := hη k (2*s)
    have := le_abs_self (η k)
    have := neg_abs_le (overlap (k+2) (2*s+1) - overlap (k+2) (2*s))
    linarith

/-- The lower half at the even time two times s. -/
theorem even_lower (k s : ℕ) (δ : ℝ) (hδ : δ ≤ 1/2) (hm : 1/2 - δ ≤ mass k)
    (hk : 1 ≤ k) (c : ℝ) (hs : (2 * s : ℝ) ≤ c * relaxation (k+2)) :
    3/4 * (Real.exp (-(2 * c / (1 - 2 / relaxation (k+2)))) * (1/2 - δ)^2) ≤ overlap (k+2) (2*s) := by
  have hτ : (3:ℝ) ≤ relaxation (k+2) := by
    have := relax_ge k; have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hτ0 : (0:ℝ) < relaxation (k+2) := by linarith
  set x := 2 / relaxation (k+2) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one hτ0]; linarith
  have h1x : 0 < 1 - x := by linarith
  have hpow : Real.exp (-(2 * c / (1 - x))) ≤ eigen k ^ (2*s) := by
    have e1 := exp_le_pow x hx1 (2*s)
    have heig : eigen k = 1 - x := rfl
    rw [heig]
    refine le_trans (Real.exp_le_exp.2 ?_) e1
    have hq : 0 ≤ x / (1 - x) := div_nonneg hx0 h1x.le
    have : ((2*s : ℕ) : ℝ) * (x / (1 - x)) ≤ c * relaxation (k+2) * (x / (1 - x)) := by
      push_cast; exact mul_le_mul_of_nonneg_right hs hq
    have e2 : c * relaxation (k+2) * (x / (1 - x)) = 2 * c / (1 - x) := by
      rw [hx]; field_simp
    linarith
  have hmass : (1/2 - δ)^2 ≤ mass k ^ 2 := pow_le_pow_left₀ (by linarith) hm 2
  have hb := even_bound k s
  have hE := energy_le k
  have hO := overlap_even_nonneg (n := k+2) s
  have hexp := Real.exp_pos (-(2 * c / (1 - x)))
  have : overlap (k+2) (2*s) * energy k ≤ overlap (k+2) (2*s) * (4/3) :=
    mul_le_mul_of_nonneg_left hE hO
  have : Real.exp (-(2 * c / (1 - x))) * (1/2 - δ)^2 ≤ eigen k ^ (2*s) * mass k ^ 2 :=
    mul_le_mul hpow hmass (sq_nonneg _) (le_trans hexp.le hpow)
  linarith

/-- Reduction of the main statement to three Gale-Shapley estimates. -/
theorem main_of
    (Hmass : ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, 1/2 - δ ≤ mass k)
    (η : ℕ → ℝ) (hη0 : Tendsto η atTop (𝓝 0))
    (hη : ∀ k t, |overlap (k+2) (t+1) - overlap (k+2) t| ≤ η k)
    (ρ : ℕ → ℝ) (hρ0 : Tendsto ρ atTop (𝓝 0))
    (hρ : ∀ k t, overlap (k+2) t ≤ (1 - 1 / relaxation (k+2)) ^ t + ρ k) :
    (∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      3 / 16 * Real.exp (-(2*c)) - ε ≤ overlap (k+2) (ticks (k+2) c) ∧
      overlap (k+2) (ticks (k+2) c) ≤ Real.exp (-c) + ε) ∧
    (∀ t : ℕ → ℕ, Tendsto (fun k => (t k : ℝ) / relaxation (k+2)) atTop atTop →
      Tendsto (fun k => overlap (k+2) (t k)) atTop (𝓝 0)) := by
  have hτpos : ∀ k : ℕ, (0:ℝ) < relaxation (k+2) := fun k => by
    linarith [relax_ge k, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hxle : ∀ k : ℕ, 1 / relaxation (k+2) ≤ 1 := fun k => by
    rw [div_le_one (hτpos k)]; linarith [relax_ge k, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hupper : ∀ k t, overlap (k+2) t ≤ Real.exp (-((t:ℝ) / relaxation (k+2))) + ρ k := by
    intro k t
    have := pow_le_exp (1 / relaxation (k+2)) (hxle k) t
    have e : (t:ℝ) * (1 / relaxation (k+2)) = (t:ℝ) / relaxation (k+2) := by ring
    rw [e] at this
    linarith [hρ k t]
  have habsη : Tendsto (fun k => |η k|) atTop (𝓝 0) := by
    simpa using hη0.abs
  refine ⟨fun c hc ε hε => ?_, fun t ht => ?_⟩
  · -- upper half
    have hlim1 : Tendsto (fun k : ℕ => Real.exp (-(c - 1 / relaxation (k+2)))) atTop
        (𝓝 (Real.exp (-c))) := by
      have : Tendsto (fun k : ℕ => -(c - 1 / relaxation (k+2))) atTop (𝓝 (-(c - 0))) :=
        (tendsto_const_nhds.sub inv_relax_tendsto).neg
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp this
    have hU1 := (tendsto_order.1 hlim1).2 _ (by linarith : Real.exp (-c) < Real.exp (-c) + ε/2)
    have hU2 := (tendsto_order.1 hρ0).2 _ (by linarith : (0:ℝ) < ε/2)
    -- lower half
    set δ := min (1/4) (ε/2) with hδ
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ1 : δ ≤ 1/4 := min_le_left _ _
    have hδ2 : δ ≤ ε/2 := min_le_right _ _
    have hlim2 : Tendsto (fun k : ℕ => Real.exp (-(2 * c / (1 - 2 / relaxation (k+2))))) atTop
        (𝓝 (Real.exp (-(2*c)))) := by
      have h2 : Tendsto (fun k : ℕ => 2 / relaxation (k+2)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using inv_relax_tendsto.const_mul 2
      have : Tendsto (fun k : ℕ => -(2 * c / (1 - 2 / relaxation (k+2)))) atTop
          (𝓝 (-(2 * c / (1 - 0)))) :=
        (tendsto_const_nhds.div (tendsto_const_nhds.sub h2) (by norm_num)).neg
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp this
    have hL1 := (tendsto_order.1 hlim2).1 _
      (by linarith : Real.exp (-(2*c)) - ε/4 < Real.exp (-(2*c)))
    have hL2 := (tendsto_order.1 habsη).2 _ (by linarith : (0:ℝ) < ε/4)
    filter_upwards [hU1, hU2, hL1, hL2, Hmass δ hδ0, eventually_ge_atTop 1]
      with k u1 u2 l1 l2 hm hk
    have hcτ : 0 ≤ c * relaxation (k+2) := (mul_pos hc (hτpos k)).le
    have hfl := Nat.floor_le hcτ
    have hfl2 := Nat.lt_floor_add_one (c * relaxation (k+2))
    constructor
    · obtain ⟨s, hs, hpar⟩ := parity_lower hη k (ticks (k+2) c)
      have hs' : (2 * s : ℝ) ≤ c * relaxation (k+2) := by
        have : ((2 * s : ℕ) : ℝ) ≤ (ticks (k+2) c : ℝ) := by exact_mod_cast hs
        push_cast at this
        exact le_trans this hfl
      have hev := even_lower k s δ (by linarith) hm hk c hs'
      have hE0 : 0 ≤ Real.exp (-(2*c)) := (Real.exp_pos _).le
      have hE1 : Real.exp (-(2*c)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hq1 : (1/2 - δ)^2 ≤ 1/4 := by nlinarith
      have hq2 : 1/4 - δ ≤ (1/2 - δ)^2 := by nlinarith
      set G := Real.exp (-(2 * c / (1 - 2 / relaxation (k+2))))
      have hG : 0 ≤ G := (Real.exp_pos _).le
      have : (Real.exp (-(2*c)) - ε/4) * (1/2 - δ)^2 ≤ G * (1/2 - δ)^2 :=
        mul_le_mul_of_nonneg_right l1.le (sq_nonneg _)
      have : Real.exp (-(2*c)) * (1/4 - δ) ≤ Real.exp (-(2*c)) * (1/2 - δ)^2 :=
        mul_le_mul_of_nonneg_left hq2 hE0
      have : ε/4 * (1/2 - δ)^2 ≤ ε/4 * (1/4) := mul_le_mul_of_nonneg_left hq1 (by linarith)
      have : Real.exp (-(2*c)) * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hE1 hδ0.le
      nlinarith
    · have h1 := hupper k (ticks (k+2) c)
      have hdiv : c - 1 / relaxation (k+2) ≤ (ticks (k+2) c : ℝ) / relaxation (k+2) := by
        rw [le_div_iff₀ (hτpos k), sub_mul, one_div_mul_cancel (hτpos k).ne']
        simp only [ticks]; linarith
      have := Real.exp_le_exp.2 (neg_le_neg hdiv)
      linarith
  · have hup : Tendsto (fun k => Real.exp (-((t k : ℝ) / relaxation (k+2))) + ρ k) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).add hρ0
      simpa using this
    have hlo : Tendsto (fun k => -|η k|) atTop (𝓝 0) := by simpa using habsη.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup (fun k => ?_) (fun k => hupper k (t k))
    obtain ⟨s, -, hpar⟩ := parity_lower hη k (t k)
    have := overlap_even_nonneg (n := k+2) s
    simp only
    linarith


/-- Probability that one uniform move changes the proposer-optimal matching. -/
noncomputable def chg (n : ℕ) : ℝ :=
  (∑ p : Profile n, ∑ m : Move n, (if partner (swapAt p m) = partner p then (0:ℝ) else 1)) /
    (moveCount n * Fintype.card (Profile n))

/-- Probability that a uniform proposer has matched rank at least K (ranks from zero). -/
noncomputable def tail (n K : ℕ) : ℝ :=
  (∑ i : Fin n, ∑ p : Profile n, (if K ≤ (p.1 i (partner p i)).val then (1:ℝ) else 0)) /
    (n * Fintype.card (Profile n))

theorem matched_bounds {n : ℕ} (x : TaggedState n) : 0 ≤ matched x ∧ matched x ≤ 1 := by
  simp only [matched]; split_ifs <;> norm_num

theorem tag_change {n : ℕ} (p q : Profile n) :
    ∑ i, ∑ j, |matched ((i, j), q) - matched ((i, j), p)| ≤
      2 * n * (if partner q = partner p then 0 else 1) := by
  split_ifs with h
  · simp [matched, h]
  · calc _ ≤ ∑ i, ∑ j, (matched ((i, j), q) + matched ((i, j), p)) := by
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
          have := matched_bounds ((i, j), q); have := matched_bounds ((i, j), p)
          rw [abs_le]; constructor <;> linarith
      _ = 2 * n * 1 := by simp only [Finset.sum_add_distrib, sum_matched]; simp; ring

theorem overlap_step_diff {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    |overlap n (t+1) - overlap n t| ≤ 2 * chg n := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hP : (0:ℝ) < Fintype.card (Profile n) := by exact_mod_cast Fintype.card_pos
  have hM := moveCount_pos hn
  set F : TaggedState n → ℝ := matched with hFdef
  set U := tagStep^[t] F with hUdef
  have hU : ∀ x, 0 ≤ U x ∧ U x ≤ 1 := by
    intro x
    have h0 := iter_mono hn t (f := fun _ => (0:ℝ)) (g := F) (fun y => (matched_bounds y).1) x
    have h1 := iter_mono hn t (f := F) (g := fun _ => (1:ℝ)) (fun y => (matched_bounds y).2) x
    rw [iter_const] at h0 h1
    exact ⟨h0, h1⟩
  have hdiff : ∑ x, F x * (tagStep^[t+1] F) x - ∑ x, F x * (tagStep^[t] F) x =
      ∑ x, U x * (tagStep F x - F x) := by
    rw [Function.iterate_succ_apply, sum_mul_iter, sum_mul_iter, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have hpt : ∀ x : TaggedState n, |tagStep F x - F x| ≤
      (∑ m : Move n, |F (x.1, swapAt x.2 m) - F (x.1, x.2)|) / moveCount n := by
    rintro ⟨tg, p⟩
    have : tagStep F (tg, p) - F (tg, p) =
        (∑ m : Move n, (F (tg, swapAt p m) - F (tg, p))) / moveCount n := by
      simp only [tagStep, step]; ring
    rw [this, abs_div, abs_of_pos hM]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hM.le
  set S := ∑ p : Profile n, ∑ m : Move n,
      (if partner (swapAt p m) = partner p then (0:ℝ) else 1) with hSdef
  have hS : ∑ x, |tagStep F x - F x| ≤ 2 * n * S / moveCount n := by
    calc ∑ x, |tagStep F x - F x|
        ≤ ∑ x : TaggedState n, (∑ m : Move n, |F (x.1, swapAt x.2 m) - F (x.1, x.2)|) /
            moveCount n := Finset.sum_le_sum (fun x _ => hpt x)
      _ = (∑ p : Profile n, ∑ m : Move n, ∑ i, ∑ j,
            |matched ((i, j), swapAt p m) - matched ((i, j), p)|) / moveCount n := by
          rw [← Finset.sum_div, sum_tagged]
          congr 1
          calc ∑ i, ∑ j, ∑ p : Profile n, ∑ m : Move n,
                |matched ((i, j), swapAt p m) - matched ((i, j), p)|
              = ∑ i, ∑ p : Profile n, ∑ j, ∑ m : Move n,
                |matched ((i, j), swapAt p m) - matched ((i, j), p)| :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = ∑ p : Profile n, ∑ i, ∑ j, ∑ m : Move n,
                |matched ((i, j), swapAt p m) - matched ((i, j), p)| := Finset.sum_comm
            _ = ∑ p : Profile n, ∑ i, ∑ m : Move n, ∑ j,
                |matched ((i, j), swapAt p m) - matched ((i, j), p)| :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
            _ = ∑ p : Profile n, ∑ m : Move n, ∑ i, ∑ j,
                |matched ((i, j), swapAt p m) - matched ((i, j), p)| :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ ≤ (∑ p : Profile n, ∑ m : Move n,
            2 * n * (if partner (swapAt p m) = partner p then (0:ℝ) else 1)) / moveCount n := by
          apply div_le_div_of_nonneg_right _ hM.le
          exact Finset.sum_le_sum (fun p _ => Finset.sum_le_sum
            (fun m _ => tag_change p (swapAt p m)))
      _ = 2 * n * S / moveCount n := by simp only [hSdef, ← Finset.mul_sum]
  have hcard : (Fintype.card (TaggedState n) : ℝ) = n * n * Fintype.card (Profile n) := by
    simp [Fintype.card_prod]
  have hO : overlap n (t+1) - overlap n t =
      n * (∑ x, U x * (tagStep F x - F x)) / (n * n * Fintype.card (Profile n)) := by
    simp only [overlap, avg, hcard]
    rw [← hdiff]; ring
  have habs : |∑ x, U x * (tagStep F x - F x)| ≤ ∑ x, |tagStep F x - F x| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun x _ => ?_))
    rw [abs_mul]
    have := hU x
    exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg this.1]; exact this.2)
  have hden : (0:ℝ) < n * n * Fintype.card (Profile n) := mul_pos (mul_pos hn0 hn0) hP
  rw [hO, abs_div, abs_mul, abs_of_pos hn0, abs_of_pos hden]
  have h1 : (n:ℝ) * |∑ x, U x * (tagStep F x - F x)| ≤ n * (2 * n * S / moveCount n) :=
    mul_le_mul_of_nonneg_left (habs.trans hS) hn0.le
  calc (n:ℝ) * |∑ x, U x * (tagStep F x - F x)| / (n * n * Fintype.card (Profile n))
      ≤ n * (2 * n * S / moveCount n) / (n * n * Fintype.card (Profile n)) :=
        div_le_div_of_nonneg_right h1 hden.le
    _ = 2 * chg n := by
        simp only [chg, ← hSdef]
        field_simp

/-- Main statement from three static estimates on one uniform profile. -/
theorem main_of_static
    (Hmass : ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, 1/2 - δ ≤ mass k)
    (Hchg : Tendsto (fun k => chg (k+2)) atTop (𝓝 0))
    (K : ℕ → ℕ) (hK : ∀ k, K k ≤ k+2)
    (hK0 : Tendsto (fun k => (K k : ℝ) / ((k+2 : ℕ) : ℝ)) atTop (𝓝 0))
    (Htail : Tendsto (fun k => tail (k+2) (K k)) atTop (𝓝 0)) :
    (∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      3 / 16 * Real.exp (-(2*c)) - ε ≤ overlap (k+2) (ticks (k+2) c) ∧
      overlap (k+2) (ticks (k+2) c) ≤ Real.exp (-c) + ε) ∧
    (∀ t : ℕ → ℕ, Tendsto (fun k => (t k : ℝ) / relaxation (k+2)) atTop atTop →
      Tendsto (fun k => overlap (k+2) (t k)) atTop (𝓝 0)) := by
  refine main_of Hmass (fun k => 2 * chg (k+2)) (by simpa using Hchg.const_mul 2)
    (fun k t => overlap_step_diff (by omega) t)
    (fun k => (K k : ℝ) / ((k+2 : ℕ) : ℝ) + tail (k+2) (K k)) (by simpa using hK0.add Htail)
    (fun k t => ?_)
  have := overlap_upper (n := k+2) (by omega) (K k) (hK k) t
  simp only [tail]
  linarith

section GS
variable {n : ℕ}

/-- Proposers who have proposed to recipient j when proposer i has made c i proposals. -/
def Aset (p : Profile n) (c : Fin n → ℕ) (j : Fin n) : Finset (Fin n) :=
  univ.filter (fun i => ((p.1 i j : Fin n) : ℕ) < c i)

def HeldAt (p : Profile n) (c : Fin n → ℕ) (j i : Fin n) : Prop :=
  i ∈ Aset p c j ∧ ∀ i' ∈ Aset p c j, p.2 j i ≤ p.2 j i'

instance (p : Profile n) (c : Fin n → ℕ) (j i : Fin n) : Decidable (HeldAt p c j i) := by
  unfold HeldAt; infer_instance

def freeSet (p : Profile n) (c : Fin n → ℕ) : Finset (Fin n) :=
  univ.filter (fun i => ∀ j, ¬ HeldAt p c j i)

abbrev Rule (n : ℕ) := (Fin n → ℕ) → Finset (Fin n) → (Fin n → Finset (Fin n)) → Fin n

def Rule.Valid (pk : Rule n) : Prop := ∀ c F A, F.Nonempty → pk c F A ∈ F

def cur (pk : Rule n) (p : Profile n) (c : Fin n → ℕ) : Fin n :=
  pk c (freeSet p c) (Aset p c)

def gstep (pk : Rule n) (p : Profile n) (c : Fin n → ℕ) : Fin n → ℕ :=
  if (freeSet p c).Nonempty then Function.update c (cur pk p c) (c (cur pk p c) + 1) else c

def run (pk : Rule n) (p : Profile n) (t : ℕ) : Fin n → ℕ := (gstep pk p)^[t] (fun _ => 0)

theorem mem_Aset {p : Profile n} {c : Fin n → ℕ} {j i : Fin n} :
    i ∈ Aset p c j ↔ ((p.1 i j : Fin n) : ℕ) < c i := by simp [Aset]

theorem mem_free {p : Profile n} {c : Fin n → ℕ} {i : Fin n} :
    i ∈ freeSet p c ↔ ∀ j, ¬ HeldAt p c j i := by simp [freeSet]

theorem Aset_mono {p : Profile n} {c c' : Fin n → ℕ} (h : c ≤ c') (j : Fin n) :
    Aset p c j ⊆ Aset p c' j := by
  intro i hi
  rw [mem_Aset] at hi ⊢
  exact lt_of_lt_of_le hi (h i)

theorem run_zero (pk : Rule n) (p : Profile n) : run pk p 0 = fun _ => 0 := rfl

theorem run_succ (pk : Rule n) (p : Profile n) (t : ℕ) :
    run pk p (t+1) = gstep pk p (run pk p t) := by
  simp only [run]; rw [Function.iterate_succ_apply']

theorem gstep_of_not {pk : Rule n} {p : Profile n} {c : Fin n → ℕ}
    (h : ¬ (freeSet p c).Nonempty) : gstep pk p c = c := by
  simp [gstep, h]

theorem gstep_of_act {pk : Rule n} {p : Profile n} {c : Fin n → ℕ}
    (h : (freeSet p c).Nonempty) :
    gstep pk p c = Function.update c (cur pk p c) (c (cur pk p c) + 1) := by
  simp [gstep, h]

theorem update_succ_ge (c : Fin n → ℕ) (i : Fin n) : c ≤ Function.update c i (c i + 1) := by
  intro k
  rcases eq_or_ne k i with rfl | h
  · simp
  · simp [Function.update_of_ne h]

theorem gstep_ge (pk : Rule n) (p : Profile n) (c : Fin n → ℕ) : c ≤ gstep pk p c := by
  unfold gstep; split_ifs
  · exact update_succ_ge _ _
  · exact le_refl _

theorem run_mono (pk : Rule n) (p : Profile n) {s t : ℕ} (h : s ≤ t) :
    run pk p s ≤ run pk p t := by
  induction t, h using Nat.le_induction with
  | base => exact le_refl _
  | succ t _ ih => rw [run_succ]; exact le_trans ih (gstep_ge _ _ _)

/-- Invariant: a proposer that moved past j was beaten at j. -/
def GInv (p : Profile n) (c : Fin n → ℕ) : Prop :=
  ∀ i j, ((p.1 i j : Fin n) : ℕ) + 1 < c i → ∃ i' ∈ Aset p c j, p.2 j i' < p.2 j i

theorem inv_step {pk : Rule n} (hv : pk.Valid) {p : Profile n} {c : Fin n → ℕ} (h : GInv p c) :
    GInv p (gstep pk p c) := by
  by_cases ha : (freeSet p c).Nonempty
  · rw [gstep_of_act ha]
    have hfree : cur pk p c ∈ freeSet p c := hv _ _ _ ha
    have hle := update_succ_ge c (cur pk p c)
    intro i j hij
    by_cases hii : i = cur pk p c
    · rw [hii, Function.update_self] at hij
      rw [hii]
      rcases Nat.lt_or_ge (((p.1 (cur pk p c) j : Fin n) : ℕ) + 1) (c (cur pk p c)) with hlt | hge
      · obtain ⟨i', hi', hlt'⟩ := h _ _ hlt
        exact ⟨i', Aset_mono hle j hi', hlt'⟩
      · have hin : cur pk p c ∈ Aset p c j := by rw [mem_Aset]; omega
        have hnh := (mem_free.1 hfree) j
        simp only [HeldAt, not_and, not_forall, not_le] at hnh
        obtain ⟨i', hi', hlt'⟩ := hnh hin
        exact ⟨i', Aset_mono hle j hi', hlt'⟩
    · rw [Function.update_of_ne hii] at hij
      obtain ⟨i', hi', hlt'⟩ := h _ _ hij
      exact ⟨i', Aset_mono hle j hi', hlt'⟩
  · rw [gstep_of_not ha]; exact h

theorem inv_run {pk : Rule n} (hv : pk.Valid) (p : Profile n) (t : ℕ) : GInv p (run pk p t) := by
  induction t with
  | zero => intro i j h; simp [run_zero] at h
  | succ t ih => rw [run_succ]; exact inv_step hv ih

theorem heldAt_last {p : Profile n} {c : Fin n → ℕ} (h : GInv p c) {j i : Fin n}
    (hh : HeldAt p c j i) : ((p.1 i j : Fin n) : ℕ) + 1 = c i := by
  have h1 := mem_Aset.1 hh.1
  by_contra hne
  obtain ⟨i', hi', hlt⟩ := h i j (by omega)
  exact absurd (hh.2 i' hi') (not_le.2 hlt)

theorem heldAt_unique {p : Profile n} {c : Fin n → ℕ} {j i i' : Fin n}
    (h1 : HeldAt p c j i) (h2 : HeldAt p c j i') : i = i' :=
  (p.2 j).injective (le_antisymm (h1.2 i' h2.1) (h2.2 i h1.1))

/-- Number of recipients without any proposal. -/
def Uc (p : Profile n) (c : Fin n → ℕ) : ℕ := (univ.filter (fun j => Aset p c j = ∅)).card

theorem card_free {p : Profile n} {c : Fin n → ℕ} (h : GInv p c) :
    (freeSet p c).card = Uc p c := by
  classical
  set Hs : Fin n → Finset (Fin n) := fun j => (Aset p c j).filter
    (fun i => ∀ i' ∈ Aset p c j, p.2 j i ≤ p.2 j i') with hHs
  have hmemHs : ∀ j i, i ∈ Hs j ↔ HeldAt p c j i := by
    intro j i; simp [hHs, HeldAt]
  have hheld : univ.filter (fun i => ¬ ∀ j, ¬ HeldAt p c j i) = univ.biUnion Hs := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_biUnion, hmemHs, not_forall, not_not]
  have hdisj : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint Hs := by
    intro j _ j' _ hjj'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi hi'
    rw [hmemHs] at hi hi'
    have e1 := heldAt_last h hi
    have e2 := heldAt_last h hi'
    exact hjj' ((p.1 i).injective (Fin.ext (by omega)))
  have hcardHs : ∀ j, (Hs j).card + (if Aset p c j = ∅ then 1 else 0) = 1 := by
    intro j
    split_ifs with hA
    · simp [hHs, hA]
    · have hne : (Aset p c j).Nonempty := Finset.nonempty_iff_ne_empty.2 hA
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Aset p c j) (fun i => p.2 j i) hne
      have hiH : i ∈ Hs j := (hmemHs j i).2 ⟨hi, hmin⟩
      have hle : (Hs j).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        exact heldAt_unique ((hmemHs j a).1 ha) ((hmemHs j b).1 hb)
      have hpos : 0 < (Hs j).card := Finset.card_pos.2 ⟨i, hiH⟩
      omega
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (fun i => ∀ j, ¬ HeldAt p c j i)
  rw [hheld, Finset.card_biUnion hdisj] at hsplit
  have hsum : ∑ j, ((Hs j).card + (if Aset p c j = ∅ then 1 else 0)) = n := by
    simp only [hcardHs]; simp
  rw [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
  simp only [Uc, freeSet]
  simp only [card_univ, Fintype.card_fin] at hsplit
  omega

theorem free_lt {p : Profile n} {c : Fin n → ℕ} (h : GInv p c) {i : Fin n}
    (hi : i ∈ freeSet p c) : c i < n := by
  by_contra hge
  push Not at hge
  have hU : Uc p c = 0 := by
    simp only [Uc, Finset.card_eq_zero, Finset.filter_eq_empty_iff, mem_univ, true_implies]
    intro j hj
    have : i ∈ Aset p c j := by rw [mem_Aset]; exact lt_of_lt_of_le (p.1 i j).isLt hge
    rw [hj] at this; simp at this
  have := card_free h
  rw [hU, Finset.card_eq_zero] at this
  rw [this] at hi; simp at hi

theorem act_iff {p : Profile n} {c : Fin n → ℕ} (h : GInv p c) :
    (freeSet p c).Nonempty ↔ 0 < Uc p c := by
  rw [← card_free h, Finset.card_pos]

theorem cur_mem {pk : Rule n} (hv : pk.Valid) {p : Profile n} {c : Fin n → ℕ}
    (ha : (freeSet p c).Nonempty) : cur pk p c ∈ freeSet p c := hv _ _ _ ha

theorem sum_update_succ (c : Fin n → ℕ) (i0 : Fin n) :
    ∑ i, Function.update c i0 (c i0 + 1) i = ∑ i, c i + 1 := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i0), ← Finset.add_sum_erase _ _ (mem_univ i0),
    Function.update_self]
  have : ∑ x ∈ univ.erase i0, Function.update c i0 (c i0 + 1) x = ∑ x ∈ univ.erase i0, c x :=
    Finset.sum_congr rfl (fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _)
  rw [this]; ring

theorem run_le_n {pk : Rule n} (hv : pk.Valid) (p : Profile n) (t : ℕ) (i : Fin n) :
    run pk p t i ≤ n := by
  induction t with
  | zero => simp [run_zero]
  | succ t ih =>
    rw [run_succ]
    by_cases ha : (freeSet p (run pk p t)).Nonempty
    · rw [gstep_of_act ha]
      rcases eq_or_ne i (cur pk p (run pk p t)) with rfl | hne
      · rw [Function.update_self]
        have := free_lt (inv_run hv p t) (cur_mem hv ha)
        omega
      · rw [Function.update_of_ne hne]; exact ih
    · rw [gstep_of_not ha]; exact ih

theorem run_stop {pk : Rule n} {p : Profile n} {t : ℕ}
    (h : ¬ (freeSet p (run pk p t)).Nonempty) (s : ℕ) : run pk p (t + s) = run pk p t := by
  induction s with
  | zero => rfl
  | succ s ih => rw [← add_assoc, run_succ, ih, gstep_of_not h]

theorem sum_run_act {pk : Rule n} (p : Profile n) (t : ℕ)
    (h : ∀ s < t, (freeSet p (run pk p s)).Nonempty) : ∑ i, run pk p t i = t := by
  induction t with
  | zero => simp [run_zero]
  | succ t ih =>
    rw [run_succ, gstep_of_act (h t (Nat.lt_succ_self t))]
    have ih' := ih (fun s hs => h s (Nat.lt_succ_of_lt hs))
    rw [sum_update_succ, ih']

theorem run_term {pk : Rule n} (hv : pk.Valid) (p : Profile n) :
    ¬ (freeSet p (run pk p (n*n))).Nonempty := by
  intro hact
  have hall : ∀ s < n*n, (freeSet p (run pk p s)).Nonempty := by
    intro s hs
    by_contra hs'
    have := run_stop hs' (n*n - s)
    rw [Nat.add_sub_cancel' hs.le] at this
    rw [this] at hact; exact hs' hact
  have hsum := sum_run_act p (n*n) hall
  obtain ⟨i0, hi0⟩ := hact
  have hlt := free_lt (inv_run hv p (n*n)) hi0
  have : ∑ i, run pk p (n*n) i < ∑ _i : Fin n, n :=
    Finset.sum_lt_sum (fun i _ => run_le_n hv p _ i) ⟨i0, mem_univ _, hlt⟩
  simp at this; omega

/-- No proposer ever passes a stable partner. -/
theorem run_le_stable {pk : Rule n} (hv : pk.Valid) {p : Profile n} {μ : Matching n}
    (hμ : stable p μ) (t : ℕ) (i : Fin n) :
    run pk p t i ≤ ((p.1 i (μ i) : Fin n) : ℕ) + 1 := by
  induction t generalizing i with
  | zero => simp [run_zero]
  | succ t ih =>
    rw [run_succ]
    set c := run pk p t with hc
    by_cases ha : (freeSet p c).Nonempty
    · rw [gstep_of_act ha]
      rcases eq_or_ne i (cur pk p c) with hi | hne
      · rw [hi, Function.update_self]
        set i0 := cur pk p c
        have hfree : i0 ∈ freeSet p c := cur_mem hv ha
        have h1 := ih i0
        by_contra hgt
        have heq : c i0 = ((p.1 i0 (μ i0) : Fin n) : ℕ) + 1 := by omega
        set j := μ i0
        have hin : i0 ∈ Aset p c j := by rw [mem_Aset]; omega
        have hnh := (mem_free.1 hfree) j
        simp only [HeldAt, not_and, not_forall, not_le] at hnh
        obtain ⟨i', hi', hlt'⟩ := hnh hin
        have hi'A := mem_Aset.1 hi'
        have h2 := ih i'
        have hne' : i' ≠ i0 := by rintro rfl; exact lt_irrefl _ hlt'
        have hjne : μ i' ≠ j := by
          intro e; apply hne'; exact μ.injective e
        have hrank : p.1 i' j < p.1 i' (μ i') := by
          have : ((p.1 i' j : Fin n) : ℕ) ≤ ((p.1 i' (μ i') : Fin n) : ℕ) := by omega
          rcases lt_or_eq_of_le this with hl | he
          · exact hl
          · exact absurd ((p.1 i').injective (Fin.ext he)).symm hjne
        have hsymm : μ.symm j = i0 := by simp [j]
        apply hμ i' j
        refine ⟨hrank, ?_⟩
        rw [hsymm]; exact hlt'
      · rw [Function.update_of_ne hne]; exact ih i
    · rw [gstep_of_not ha]; exact ih i

theorem exists_final {pk : Rule n} (hv : pk.Valid) (p : Profile n) :
    ∃ m : Matching n, proposerOptimal p m ∧
      ∀ i, run pk p (n*n) i = ((p.1 i (m i) : Fin n) : ℕ) + 1 := by
  set c := run pk p (n*n) with hc
  have hinv : GInv p c := inv_run hv p _
  have hnf := run_term hv p
  have hall : ∀ i, ∃ j, HeldAt p c j i := by
    intro i
    by_contra hno
    push Not at hno
    exact hnf ⟨i, mem_free.2 hno⟩
  choose ν hν using hall
  have hlast : ∀ i, ((p.1 i (ν i) : Fin n) : ℕ) + 1 = c i := fun i => heldAt_last hinv (hν i)
  have hinj : Function.Injective ν := by
    intro a b hab
    have hb := hν b
    rw [← hab] at hb
    exact heldAt_unique (hν a) hb
  set m : Matching n := Equiv.ofBijective ν (Finite.injective_iff_bijective.1 hinj) with hm
  have hmν : ∀ i, m i = ν i := fun i => rfl
  have hsymm : ∀ j, ν (m.symm j) = j := fun j => by
    rw [← hmν]; simp
  have hstab : stable p m := by
    intro i j ⟨h1, h2⟩
    rw [hmν] at h1
    have h1' : ((p.1 i j : Fin n) : ℕ) + 1 < c i := by
      rw [← hlast]; have := Fin.lt_def.1 h1; omega
    obtain ⟨i', hi', hlt⟩ := hinv i j h1'
    have hh : HeldAt p c j (m.symm j) := by
      have := hν (m.symm j); rwa [hsymm] at this
    have := hh.2 i' hi'
    exact absurd (lt_of_le_of_lt this hlt) (not_lt.2 h2.le)
  refine ⟨m, ⟨hstab, fun m' hm' i => ?_⟩, fun i => (hlast i).symm⟩
  have h1 := run_le_stable hv hm' (n*n) i
  rw [← hc, ← hlast i, ← hmν] at h1
  exact Fin.le_def.2 (by omega)

/-- A valid rule exists in positive size. -/
def pkMin (hn : 0 < n) : Rule n := fun _ F _ =>
  if h : F.Nonempty then F.min' h else ⟨0, hn⟩

theorem pkMin_valid (hn : 0 < n) : (pkMin hn).Valid := by
  intro c F A hF
  simp only [pkMin, dif_pos hF]
  exact Finset.min'_mem _ _

theorem exists_po (p : Profile n) : ∃ m, proposerOptimal p m := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    refine ⟨Equiv.refl _, fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
  · obtain ⟨m, hm, -⟩ := exists_final (pkMin_valid hpos) p
    exact ⟨m, hm⟩

theorem po_unique {p : Profile n} {m m' : Matching n} (h : proposerOptimal p m)
    (h' : proposerOptimal p m') : m = m' := by
  ext i
  have a := h.2 m' h'.1 i
  have b := h'.2 m h.1 i
  have := (p.1 i).injective (le_antisymm a b)
  rw [this]

theorem partner_po (p : Profile n) : proposerOptimal p (partner p) := by
  have h := exists_po p
  simp only [partner, dif_pos h]
  exact h.choose_spec

/-- Final proposal counts. -/
noncomputable def cstar (p : Profile n) (i : Fin n) : ℕ := ((p.1 i (partner p i) : Fin n) : ℕ) + 1

theorem run_final {pk : Rule n} (hv : pk.Valid) (p : Profile n) :
    run pk p (n*n) = cstar p := by
  obtain ⟨m, hm, hrun⟩ := exists_final hv p
  have := po_unique hm (partner_po p)
  ext i; rw [hrun i, this]; rfl

theorem run_final' {pk : Rule n} (hv : pk.Valid) (p : Profile n) {t : ℕ} (ht : n*n ≤ t) :
    run pk p t = cstar p := by
  have := run_stop (run_term hv p) (t - n*n)
  rw [Nat.add_sub_cancel' ht] at this
  rw [this, run_final hv]

end GS

section VIS
variable {n : ℕ}

/-- q agrees with p on everything the process has looked at under counts c. -/
def Vis (p : Profile n) (c : Fin n → ℕ) (q : Profile n) : Prop :=
  ∀ i j, ((p.1 i j : Fin n) : ℕ) < c i → q.1 i j = p.1 i j ∧ q.2 j i = p.2 j i

theorem Aset_vis {p q : Profile n} {c : Fin n → ℕ} (h : Vis p c q) (j : Fin n) :
    Aset q c j = Aset p c j := by
  ext i; rw [mem_Aset, mem_Aset]; constructor
  · intro hq
    set j' := (p.1 i).symm (q.1 i j) with hj'def
    have hj' : p.1 i j' = q.1 i j := by simp [j']
    have h1 : ((p.1 i j' : Fin n) : ℕ) < c i := by rw [hj']; exact hq
    have h2 := (h i j' h1).1
    rw [hj'] at h2
    have := (q.1 i).injective h2
    rw [← this]; exact h1
  · intro hp; rw [(h i j hp).1]; exact hp

theorem heldAt_vis {p q : Profile n} {c : Fin n → ℕ} (h : Vis p c q) (j i : Fin n) :
    HeldAt q c j i ↔ HeldAt p c j i := by
  unfold HeldAt; rw [Aset_vis h]
  constructor
  · rintro ⟨hi, hall⟩; refine ⟨hi, fun i' hi' => ?_⟩
    have := hall i' hi'
    rwa [(h i j (mem_Aset.1 hi)).2, (h i' j (mem_Aset.1 hi')).2] at this
  · rintro ⟨hi, hall⟩; refine ⟨hi, fun i' hi' => ?_⟩
    have := hall i' hi'
    rwa [(h i j (mem_Aset.1 hi)).2, (h i' j (mem_Aset.1 hi')).2]

theorem free_vis {p q : Profile n} {c : Fin n → ℕ} (h : Vis p c q) :
    freeSet q c = freeSet p c := by
  ext i; simp only [mem_free, heldAt_vis h]

theorem Uc_vis {p q : Profile n} {c : Fin n → ℕ} (h : Vis p c q) : Uc q c = Uc p c := by
  simp only [Uc, Aset_vis h]

theorem cur_vis (pk : Rule n) {p q : Profile n} {c : Fin n → ℕ} (h : Vis p c q) :
    cur pk q c = cur pk p c := by
  simp only [cur, free_vis h]
  congr 1; funext j; exact Aset_vis h j

theorem gstep_vis (pk : Rule n) {p q : Profile n} {c : Fin n → ℕ} (h : Vis p c q) :
    gstep pk q c = gstep pk p c := by
  simp only [gstep, free_vis h, cur_vis pk h]

theorem vis_mono {p q : Profile n} {c c' : Fin n → ℕ} (hc : c' ≤ c) (h : Vis p c q) :
    Vis p c' q := fun i j hij => h i j (lt_of_lt_of_le hij (hc i))

theorem run_vis (pk : Rule n) {p q : Profile n} {T : ℕ} (h : Vis p (run pk p T) q) :
    ∀ t ≤ T, run pk q t = run pk p t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, run_succ, ih (by omega)]
    exact gstep_vis pk (vis_mono (run_mono pk p (by omega)) h)

theorem cstar_vis {pk : Rule n} (hv : pk.Valid) {p q : Profile n} (h : Vis p (cstar p) q) :
    cstar q = cstar p ∧ partner q = partner p := by
  have h' : Vis p (run pk p (n*n)) q := by rwa [run_final hv]
  have e := run_vis pk h' (n*n) le_rfl
  rw [run_final hv, run_final hv] at e
  refine ⟨e, ?_⟩
  ext i
  have hlt : ((p.1 i (partner p i) : Fin n) : ℕ) < cstar p i := by simp [cstar]
  have h1 := (h i _ hlt).1
  have h2 : cstar q i = cstar p i := by rw [e]
  simp only [cstar] at h2
  have h3 : q.1 i (partner q i) = q.1 i (partner p i) := by
    rw [h1]; exact Fin.ext (by omega)
  rw [(q.1 i).injective h3]

/-! Finite deferred decisions -/

theorem dd_sum {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq Ω] [DecidableEq X]
    (S : Finset Ω) (H : Ω → Finset X) (φ : Ω → X → Ω) (cu : Ω → X)
    (hcu : ∀ ω ∈ S, cu ω ∈ H ω)
    (hS : ∀ ω ∈ S, ∀ v ∈ H ω, φ ω v ∈ S)
    (hH : ∀ ω ∈ S, ∀ v ∈ H ω, H (φ ω v) = H ω)
    (hc : ∀ ω ∈ S, ∀ v ∈ H ω, cu (φ ω v) = v)
    (hinv : ∀ ω ∈ S, ∀ v ∈ H ω, φ (φ ω v) (cu ω) = ω)
    (F : Ω → ℝ) :
    ∑ ω ∈ S, (∑ v ∈ H ω, F (φ ω v)) / (H ω).card = ∑ ω ∈ S, F ω := by
  set T : Finset (Ω × X) := (S ×ˢ univ).filter (fun x => x.2 ∈ H x.1) with hT
  have hTmem : ∀ x : Ω × X, x ∈ T ↔ x.1 ∈ S ∧ x.2 ∈ H x.1 := by
    intro x; simp [hT]
  have e1 : ∑ ω ∈ S, (∑ v ∈ H ω, F (φ ω v)) / (H ω).card =
      ∑ x ∈ T, F (φ x.1 x.2) / (H (φ x.1 x.2)).card := by
    rw [Finset.sum_finset_product T S H hTmem]
    refine Finset.sum_congr rfl (fun ω hω => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [hH ω hω v hv]
  have e2 : ∑ x ∈ T, F (φ x.1 x.2) / (H (φ x.1 x.2)).card =
      ∑ x ∈ T, F x.1 / (H x.1).card := by
    refine Finset.sum_nbij' (fun x => (φ x.1 x.2, cu x.1)) (fun x => (φ x.1 x.2, cu x.1))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [hTmem] at hx ⊢
      exact ⟨hS _ hx.1 _ hx.2, by rw [hH _ hx.1 _ hx.2]; exact hcu _ hx.1⟩
    · intro x hx
      rw [hTmem] at hx ⊢
      exact ⟨hS _ hx.1 _ hx.2, by rw [hH _ hx.1 _ hx.2]; exact hcu _ hx.1⟩
    · intro x hx
      rw [hTmem] at hx
      simp only [hinv _ hx.1 _ hx.2, hc _ hx.1 _ hx.2]
    · intro x hx
      rw [hTmem] at hx
      simp only [hinv _ hx.1 _ hx.2, hc _ hx.1 _ hx.2]
    · intro x _
      rfl
  have e3 : ∑ x ∈ T, F x.1 / (H x.1).card = ∑ ω ∈ S, F ω := by
    rw [Finset.sum_finset_product T S H hTmem]
    refine Finset.sum_congr rfl (fun ω hω => ?_)
    simp only [Finset.sum_const, nsmul_eq_mul]
    have : ((H ω).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2 ⟨_, hcu ω hω⟩).ne'
    field_simp
  rw [e1, e2, e3]

/-! Resampling the next entry of a proposer list -/

def hid1 (p : Profile n) (i : Fin n) (r : ℕ) : Finset (Fin n) :=
  univ.filter (fun y => r ≤ ((p.1 i y : Fin n) : ℕ))

def tg (p : Profile n) (i : Fin n) (r : ℕ) : Fin n :=
  if h : r < n then (p.1 i).symm ⟨r, h⟩ else i

def rs1 (p : Profile n) (i : Fin n) (r : ℕ) (y : Fin n) : Profile n :=
  (Function.update p.1 i ((p.1 i).trans (Equiv.swap (p.1 i y) (p.1 i (tg p i r)))), p.2)

theorem tg_val {p : Profile n} {i : Fin n} {r : ℕ} (hr : r < n) :
    ((p.1 i (tg p i r) : Fin n) : ℕ) = r := by
  simp [tg, hr]

theorem rs1_snd (p : Profile n) (i : Fin n) (r : ℕ) (y : Fin n) : (rs1 p i r y).2 = p.2 := rfl

theorem rs1_fst_ne (p : Profile n) {i i' : Fin n} (h : i' ≠ i) (r : ℕ) (y : Fin n) :
    (rs1 p i r y).1 i' = p.1 i' := by
  simp [rs1, Function.update_of_ne h]

theorem rs1_fst_self (p : Profile n) (i : Fin n) (r : ℕ) (y j : Fin n) :
    (rs1 p i r y).1 i j = Equiv.swap (p.1 i y) (p.1 i (tg p i r)) (p.1 i j) := by
  simp [rs1]

theorem rs1_low {p : Profile n} {i : Fin n} {r : ℕ} (hr : r < n) {y : Fin n}
    (hy : y ∈ hid1 p i r) {j : Fin n} (hj : ((p.1 i j : Fin n) : ℕ) < r) :
    (rs1 p i r y).1 i j = p.1 i j := by
  rw [rs1_fst_self]
  have hy' : r ≤ ((p.1 i y : Fin n) : ℕ) := by simpa [hid1] using hy
  have h1 : p.1 i j ≠ p.1 i y := by intro e; rw [e] at hj; omega
  have h2 : p.1 i j ≠ p.1 i (tg p i r) := by intro e; rw [e, tg_val hr] at hj; omega
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

theorem rs1_y {p : Profile n} {i : Fin n} {r : ℕ} (y : Fin n) :
    (rs1 p i r y).1 i y = p.1 i (tg p i r) := by
  rw [rs1_fst_self, Equiv.swap_apply_left]

theorem rs1_vis {p : Profile n} {c : Fin n → ℕ} {i : Fin n} (hr : c i < n) {y : Fin n}
    (hy : y ∈ hid1 p i (c i)) : Vis p c (rs1 p i (c i) y) := by
  intro i' j hij
  refine ⟨?_, by rw [rs1_snd]⟩
  rcases eq_or_ne i' i with rfl | hne
  · exact rs1_low hr hy hij
  · rw [rs1_fst_ne p hne]

theorem hid1_rs1 {p : Profile n} {i : Fin n} {r : ℕ} (hr : r < n) {y : Fin n}
    (hy : y ∈ hid1 p i r) : hid1 (rs1 p i r y) i r = hid1 p i r := by
  have hy' : r ≤ ((p.1 i y : Fin n) : ℕ) := by simpa [hid1] using hy
  ext j
  simp only [hid1, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rw [rs1_low hr hy hlt] at h; omega
  · intro h
    rw [rs1_fst_self]
    rcases eq_or_ne (p.1 i j) (p.1 i y) with e | e
    · rw [e, Equiv.swap_apply_left, tg_val hr]
    · rcases eq_or_ne (p.1 i j) (p.1 i (tg p i r)) with e' | e'
      · rw [e', Equiv.swap_apply_right]; exact hy'
      · rw [Equiv.swap_apply_of_ne_of_ne e e']; exact h

theorem tg_rs1 {p : Profile n} {i : Fin n} {r : ℕ} (hr : r < n) (y : Fin n) :
    tg (rs1 p i r y) i r = y := by
  have h := rs1_y (p := p) (i := i) (r := r) y
  simp only [tg, dif_pos hr]
  rw [Equiv.symm_apply_eq, h]
  exact Fin.ext (tg_val hr).symm

theorem rs1_rs1 {p : Profile n} {i : Fin n} {r : ℕ} (hr : r < n) (y : Fin n) :
    rs1 (rs1 p i r y) i r (tg p i r) = p := by
  have e1 : (rs1 p i r y).1 i (tg p i r) = p.1 i y := by
    rw [rs1_fst_self, Equiv.swap_apply_right]
  have e2 : (rs1 p i r y).1 i (tg (rs1 p i r y) i r) = p.1 i (tg p i r) := by
    rw [tg_rs1 hr, rs1_y]
  ext a b
  · rcases eq_or_ne a i with rfl | hne
    · rw [rs1_fst_self, e1, e2, rs1_fst_self, Equiv.swap_apply_self]
    · rw [rs1_fst_ne _ hne, rs1_fst_ne _ hne]
  · rfl

theorem card_hid1 (p : Profile n) (i : Fin n) {r : ℕ} (hr : r ≤ n) :
    (hid1 p i r).card = n - r := by
  have : (hid1 p i r) = (univ.filter (fun k : Fin n => r ≤ (k : ℕ))).map (p.1 i).symm.toEmbedding := by
    ext y; simp [hid1]
  rw [this, Finset.card_map]
  have h2 : (univ.filter (fun k : Fin n => r ≤ (k : ℕ))).card + (univ.filter (fun k : Fin n => ¬ r ≤ (k : ℕ))).card = n := by
    rw [Finset.card_filter_add_card_filter_not]; simp
  have h3 : (univ.filter (fun k : Fin n => ¬ r ≤ (k : ℕ))).card = r := by
    have : (univ.filter (fun k : Fin n => ¬ r ≤ (k : ℕ))) = (Finset.range r).attachFin (fun k hk => by
        simp at hk; omega) := by
      ext k; simp
    rw [this, Finset.card_attachFin, Finset.card_range]
  omega

/-! Resampling one rank of the special recipient -/

def hid2 (p : Profile n) (c : Fin n → ℕ) (j0 : Fin n) : Finset (Fin n) :=
  univ.filter (fun v => v ∉ (Aset p c j0).image (p.2 j0))

def rs2 (p : Profile n) (j0 i : Fin n) (v : Fin n) : Profile n :=
  (p.1, Function.update p.2 j0 ((p.2 j0).trans (Equiv.swap v (p.2 j0 i))))

theorem rs2_fst (p : Profile n) (j0 i v : Fin n) : (rs2 p j0 i v).1 = p.1 := rfl

theorem rs2_snd_ne (p : Profile n) {j0 j : Fin n} (h : j ≠ j0) (i v : Fin n) :
    (rs2 p j0 i v).2 j = p.2 j := by
  simp [rs2, Function.update_of_ne h]

theorem rs2_snd_self (p : Profile n) (j0 i v i' : Fin n) :
    (rs2 p j0 i v).2 j0 i' = Equiv.swap v (p.2 j0 i) (p.2 j0 i') := by
  simp [rs2]

theorem rs2_i (p : Profile n) (j0 i v : Fin n) : (rs2 p j0 i v).2 j0 i = v := by
  rw [rs2_snd_self, Equiv.swap_apply_right]

theorem rs2_A {p : Profile n} {c : Fin n → ℕ} {j0 i v i' : Fin n}
    (hi : i ∉ Aset p c j0) (hv : v ∈ hid2 p c j0) (hi' : i' ∈ Aset p c j0) :
    (rs2 p j0 i v).2 j0 i' = p.2 j0 i' := by
  rw [rs2_snd_self]
  have hv' : v ∉ (Aset p c j0).image (p.2 j0) := by simpa [hid2] using hv
  have h1 : p.2 j0 i' ≠ v := by
    intro e; exact hv' (Finset.mem_image.2 ⟨i', hi', e⟩)
  have h2 : p.2 j0 i' ≠ p.2 j0 i := by
    intro e; rw [(p.2 j0).injective e] at hi'; exact hi hi'
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

theorem rs2_vis {p : Profile n} {c : Fin n → ℕ} {j0 i v : Fin n}
    (hi : i ∉ Aset p c j0) (hv : v ∈ hid2 p c j0) : Vis p c (rs2 p j0 i v) := by
  intro i' j hij
  refine ⟨by rw [rs2_fst], ?_⟩
  rcases eq_or_ne j j0 with rfl | hne
  · exact rs2_A hi hv (mem_Aset.2 hij)
  · rw [rs2_snd_ne p hne]

theorem hid2_rs2 {p : Profile n} {c : Fin n → ℕ} {j0 i v : Fin n}
    (hi : i ∉ Aset p c j0) (hv : v ∈ hid2 p c j0) : hid2 (rs2 p j0 i v) c j0 = hid2 p c j0 := by
  have hA := Aset_vis (rs2_vis hi hv) j0
  have himg : (Aset p c j0).image ((rs2 p j0 i v).2 j0) = (Aset p c j0).image (p.2 j0) :=
    Finset.image_congr (fun i' hi' => rs2_A hi hv hi')
  simp only [hid2, hA, himg]

theorem rs2_rs2 (p : Profile n) (j0 i v : Fin n) :
    rs2 (rs2 p j0 i v) j0 i (p.2 j0 i) = p := by
  ext a b
  · rfl
  · rcases eq_or_ne a j0 with rfl | hne
    · rw [rs2_snd_self, rs2_i, rs2_snd_self]
      rw [Equiv.swap_comm]
      simp
    · rw [rs2_snd_ne _ hne, rs2_snd_ne _ hne]

theorem cur2_mem {p : Profile n} {c : Fin n → ℕ} {j0 i : Fin n} (hi : i ∉ Aset p c j0) :
    p.2 j0 i ∈ hid2 p c j0 := by
  simp only [hid2, mem_filter, mem_univ, true_and, Finset.mem_image, not_exists, not_and]
  intro i' hi' e
  rw [(p.2 j0).injective e] at hi'; exact hi hi'

theorem card_hid2 (p : Profile n) (c : Fin n → ℕ) (j0 : Fin n) :
    (hid2 p c j0).card = n - (Aset p c j0).card := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun v => v ∉ (Aset p c j0).image (p.2 j0))
  have h2 : (univ.filter (fun v => ¬ v ∉ (Aset p c j0).image (p.2 j0))) =
      (Aset p c j0).image (p.2 j0) := by ext v; simp
  rw [h2, Finset.card_image_of_injective _ (p.2 j0).injective, Finset.card_univ,
    Fintype.card_fin] at h
  simp only [hid2]; omega

end VIS

section DDT
variable {n : ℕ}

theorem run_succ_act {pk : Rule n} {p : Profile n} {t : ℕ}
    (ha : (freeSet p (run pk p t)).Nonempty) :
    run pk p (t+1) = Function.update (run pk p t) (cur pk p (run pk p t))
      (run pk p t (cur pk p (run pk p t)) + 1) := by
  rw [run_succ, gstep_of_act ha]

theorem run_succ_not {pk : Rule n} {p : Profile n} {t : ℕ}
    (ha : ¬ (freeSet p (run pk p t)).Nonempty) : run pk p (t+1) = run pk p t := by
  rw [run_succ, gstep_of_not ha]

theorem R_lt {pk : Rule n} (hv : pk.Valid) {p : Profile n} {t : ℕ}
    (ha : (freeSet p (run pk p t)).Nonempty) :
    run pk p t (cur pk p (run pk p t)) < n :=
  free_lt (inv_run hv p t) (cur_mem hv ha)

/-- Facts about resampling the next entry of the current proposer at time t. -/
theorem key1 {pk : Rule n} (hv : pk.Valid) {p : Profile n} {t : ℕ}
    (ha : (freeSet p (run pk p t)).Nonempty) {y : Fin n}
    (hy : y ∈ hid1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t)))) :
    Vis p (run pk p t) (rs1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t))) y) ∧
    run pk (rs1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t))) y) t =
      run pk p t ∧
    cur pk (rs1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t))) y)
      (run pk p t) = cur pk p (run pk p t) := by
  have hvis := rs1_vis (c := run pk p t) (R_lt hv ha) hy
  exact ⟨hvis, run_vis pk hvis t le_rfl, cur_vis pk hvis⟩

theorem dd1 {pk : Rule n} (hv : pk.Valid) (t : ℕ) (S : Finset (Profile n))
    (hSa : ∀ p ∈ S, (freeSet p (run pk p t)).Nonempty)
    (hSv : ∀ p ∈ S, ∀ q, Vis p (run pk p t) q → q ∈ S) (F : Profile n → ℝ) :
    ∑ p ∈ S, (∑ y ∈ hid1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t))),
        F (rs1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t))) y)) /
        (hid1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t)))).card
      = ∑ p ∈ S, F p := by
  classical
  apply dd_sum S (fun p => hid1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t))))
    (fun p y => rs1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t))) y)
    (fun p => tg p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t))))
  · intro p hp
    simp only [hid1, mem_filter, mem_univ, true_and]
    rw [tg_val (R_lt hv (hSa p hp))]
  · intro p hp y hy
    exact hSv p hp _ (key1 hv (hSa p hp) hy).1
  · intro p hp y hy
    obtain ⟨-, h2, h3⟩ := key1 hv (hSa p hp) hy
    simp only [h2, h3]
    exact hid1_rs1 (R_lt hv (hSa p hp)) hy
  · intro p hp y hy
    obtain ⟨-, h2, h3⟩ := key1 hv (hSa p hp) hy
    simp only [h2, h3]
    exact tg_rs1 (R_lt hv (hSa p hp)) y
  · intro p hp y hy
    obtain ⟨-, h2, h3⟩ := key1 hv (hSa p hp) hy
    simp only [h2, h3]
    exact rs1_rs1 (R_lt hv (hSa p hp)) y

/-- After resampling, the next state differs only by the new proposal to y. -/
theorem key1_next {pk : Rule n} (hv : pk.Valid) {p : Profile n} {t : ℕ}
    (ha : (freeSet p (run pk p t)).Nonempty) {y : Fin n}
    (hy : y ∈ hid1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t)))) :
    run pk (rs1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t))) y) (t+1) =
      run pk p (t+1) ∧
    ∀ j i', i' ∈ Aset (rs1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t))) y)
        (run pk p (t+1)) j ↔
      (i' ∈ Aset p (run pk p t) j ∨ (i' = cur pk p (run pk p t) ∧ j = y)) := by
  obtain ⟨hvis, h2, h3⟩ := key1 hv ha hy
  set c := run pk p t with hc
  set i := cur pk p c with hi
  set q := rs1 p i (c i) y with hq
  have hR : c i < n := R_lt hv ha
  have hnext : run pk p (t+1) = Function.update c i (c i + 1) := run_succ_act ha
  refine ⟨?_, ?_⟩
  · rw [run_succ, h2, gstep_vis pk hvis, ← run_succ]
  · intro j i'
    rw [hnext, mem_Aset, mem_Aset]
    rcases eq_or_ne i' i with hii | hne
    · subst hii
      rw [Function.update_self]
      have hy' : c i ≤ ((p.1 i y : Fin n) : ℕ) := by simpa [hid1] using hy
      constructor
      · intro hlt
        by_cases hj : ((p.1 i j : Fin n) : ℕ) < c i
        · exact Or.inl hj
        · right; refine ⟨rfl, ?_⟩
          push Not at hj
          have hjm : j ∈ hid1 p i (c i) := by simp [hid1, hj]
          have hjm' : j ∈ hid1 q i (c i) := by rw [hid1_rs1 hR hy]; exact hjm
          have hge : c i ≤ ((q.1 i j : Fin n) : ℕ) := by simpa [hid1] using hjm'
          have hval : ((q.1 i j : Fin n) : ℕ) = c i := by omega
          have hyv : ((q.1 i y : Fin n) : ℕ) = c i := by rw [hq, rs1_y, tg_val hR]
          exact (q.1 i).injective (Fin.ext (by rw [hval, hyv]))
      · rintro (h | ⟨-, rfl⟩)
        · rw [rs1_low hR hy h]; omega
        · rw [rs1_y, tg_val hR]; omega
    · rw [Function.update_of_ne hne, rs1_fst_ne p hne]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨h, -⟩)
        · exact h
        · exact absurd h hne

/-- Uc after resampling: one fewer empty recipient iff y had none. -/
theorem key1_U {pk : Rule n} (hv : pk.Valid) {p : Profile n} {t : ℕ}
    (ha : (freeSet p (run pk p t)).Nonempty) {y : Fin n}
    (hy : y ∈ hid1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t)))) :
    Uc (rs1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t))) y) (run pk p (t+1)) +
      (if Aset p (run pk p t) y = ∅ then 1 else 0) = Uc p (run pk p t) := by
  classical
  have hn := (key1_next hv ha hy).2
  set q := rs1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t))) y
  have hset : univ.filter (fun j => Aset q (run pk p (t+1)) j = ∅) =
      (univ.filter (fun j => Aset p (run pk p t) j = ∅)).erase y := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase, Finset.eq_empty_iff_forall_notMem, hn]
    constructor
    · intro h
      refine ⟨?_, fun i' hi' => h i' (Or.inl hi')⟩
      rintro rfl; exact h _ (Or.inr ⟨rfl, rfl⟩)
    · rintro ⟨hne, h⟩ i' (h1 | ⟨-, h2⟩)
      · exact h i' h1
      · exact hne h2
  simp only [Uc, hset]
  split_ifs with hy0
  · rw [Finset.card_erase_add_one]; simp [hy0]
  · rw [Finset.erase_eq_of_notMem]; · simp
    simp [hy0]

/-- Empty recipients are never already proposed to by the current proposer. -/
theorem empty_mem_hid1 {p : Profile n} {c : Fin n → ℕ} {i y : Fin n}
    (h : Aset p c y = ∅) : y ∈ hid1 p i (c i) := by
  simp only [hid1, mem_filter, mem_univ, true_and]
  by_contra hlt; push Not at hlt
  have : i ∈ Aset p c y := mem_Aset.2 hlt
  rw [h] at this; simp at this

theorem card_hid1_cur {pk : Rule n} (hv : pk.Valid) {p : Profile n} {t : ℕ}
    (ha : (freeSet p (run pk p t)).Nonempty) :
    (hid1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t)))).card =
      n - run pk p t (cur pk p (run pk p t)) :=
  card_hid1 p _ (R_lt hv ha).le

/-! The expected number of proposals -/

noncomputable def pot (g : ℕ → ℝ) (u : ℕ) : ℝ := ∑ r ∈ range u, g (r+1)

theorem pot_succ (g : ℕ → ℝ) (u : ℕ) : pot g (u+1) = pot g u + g (u+1) := by
  simp [pot, sum_range_succ]

theorem pot_nonneg {g : ℕ → ℝ} (hg : ∀ r, 0 ≤ g r) (u : ℕ) : 0 ≤ pot g u :=
  Finset.sum_nonneg (fun _ _ => hg _)

noncomputable def fQ (pk : Rule n) (t : ℕ) (p : Profile n) : ℝ :=
  pot (fun r => (n:ℝ) / r) (Uc p (run pk p t)) + ∑ i, (run pk p t i : ℝ)

theorem sum_fQ_step {pk : Rule n} (hv : pk.Valid) (t : ℕ) :
    ∑ p, fQ pk (t+1) p ≤ ∑ p, fQ pk t p := by
  classical
  set S := univ.filter (fun p : Profile n => (freeSet p (run pk p t)).Nonempty) with hS
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun p : Profile n =>
      (freeSet p (run pk p t)).Nonempty),
    ← Finset.sum_filter_add_sum_filter_not univ (fun p : Profile n =>
      (freeSet p (run pk p t)).Nonempty) (fQ pk t)]
  refine add_le_add ?_ (le_of_eq (Finset.sum_congr rfl (fun p hp => ?_)))
  · rw [← hS]
    rw [← dd1 hv t S (fun p hp => (mem_filter.1 hp).2) (fun p hp q hq => by
      rw [mem_filter] at hp ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [run_vis pk hq t le_rfl, free_vis hq]; exact hp.2) (fQ pk (t+1))]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have ha := (mem_filter.1 hp).2
    set c := run pk p t with hc
    set i := cur pk p c with hi
    set H := hid1 p i (c i) with hH
    set U := Uc p c with hU
    have hU1 : 1 ≤ U := (act_iff (inv_run hv p t)).1 ha
    have hHc : H.card = n - c i := card_hid1_cur hv ha
    have hR : c i < n := R_lt hv ha
    have hHpos : (0:ℝ) < H.card := by rw [hHc]; exact_mod_cast (by omega : 0 < n - c i)
    have hHle : (H.card : ℝ) ≤ n := by rw [hHc]; exact_mod_cast (by omega : n - c i ≤ n)
    have hval : ∀ y ∈ H, fQ pk (t+1) (rs1 p i (c i) y) =
        fQ pk t p + 1 - (if Aset p c y = ∅ then (n:ℝ) / U else 0) := by
      intro y hy
      obtain ⟨hr1, -⟩ := key1_next hv ha hy
      have hU' := key1_U hv ha hy
      simp only [fQ]
      rw [hr1, run_succ_act ha]
      rw [run_succ_act ha] at hU'
      rw [← hc] at hU' ⊢
      rw [← hi] at hU' ⊢
      have hsum : ∑ k, ((Function.update c i (c i + 1) k : ℕ) : ℝ) = ∑ k, (c k : ℝ) + 1 := by
        have := sum_update_succ c i
        exact_mod_cast this
      rw [hsum]
      split_ifs at hU' ⊢ with hy0
      · have hUV : (U:ℝ) = (Uc (rs1 p i (c i) y) (Function.update c i (c i + 1)) : ℝ) + 1 := by
          rw [hU, ← hU']; push_cast; ring
        rw [hUV, ← hU', pot_succ]
        push_cast; ring
      · have e : Uc (rs1 p i (c i) y) (Function.update c i (c i + 1)) = U := by simpa using hU'
        rw [e]; ring
    rw [Finset.sum_congr rfl hval, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcount : ∑ y ∈ H, (if Aset p c y = ∅ then (n:ℝ) / U else 0) = n := by
      rw [← Finset.sum_filter]
      have hsub : H.filter (fun y => Aset p c y = ∅) = univ.filter (fun y => Aset p c y = ∅) := by
        ext y; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨empty_mem_hid1 h, h⟩⟩
      rw [hsub, Finset.sum_const, nsmul_eq_mul]
      have : ((univ.filter (fun y => Aset p c y = ∅)).card : ℝ) = U := by simp [hU, Uc]
      rw [this]
      have : (0:ℝ) < U := by exact_mod_cast hU1
      field_simp
    rw [hcount, div_le_iff₀ hHpos]
    nlinarith
  · have ha := (mem_filter.1 hp).2
    simp only [fQ, run_succ_not ha]

theorem sum_fQ_le {pk : Rule n} (hv : pk.Valid) (t : ℕ) :
    ∑ p, fQ pk t p ≤ ∑ p, fQ pk 0 p := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact le_trans (sum_fQ_step hv t) ih

theorem Uc_zero (p : Profile n) : Uc p (fun _ => 0) = n := by
  have : univ.filter (fun j => Aset p (fun _ => 0) j = ∅) = univ := by
    ext j; simp [Aset]
  simp [Uc, this]

noncomputable def Qs (p : Profile n) : ℝ := ∑ i, (cstar p i : ℝ)

noncomputable def harm (n : ℕ) : ℝ := ∑ r ∈ range n, (1:ℝ) / (r+1)

theorem pot_n (n : ℕ) : pot (fun r => (n:ℝ) / r) n = n * harm n := by
  simp only [pot, harm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  push_cast; ring

theorem sum_Qs_le (hn : 0 < n) :
    ∑ p : Profile n, Qs p ≤ Fintype.card (Profile n) * (n * harm n) := by
  have hv := pkMin_valid hn
  have h1 := sum_fQ_le hv (n*n)
  have h0 : ∀ p : Profile n, fQ (pkMin hn) 0 p = n * harm n := by
    intro p; simp only [fQ, run_zero, Uc_zero, pot_n]; simp
  have h2 : ∀ p : Profile n, Qs p ≤ fQ (pkMin hn) (n*n) p := by
    intro p
    simp only [fQ, Qs, run_final hv]
    have := pot_nonneg (g := fun r => (n:ℝ) / r) (fun r => by positivity) (Uc p (cstar p))
    linarith
  calc ∑ p, Qs p ≤ ∑ p, fQ (pkMin hn) (n*n) p := Finset.sum_le_sum (fun p _ => h2 p)
    _ ≤ ∑ p, fQ (pkMin hn) 0 p := h1
    _ = _ := by simp only [h0, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end DDT

section H23
variable {n : ℕ}

theorem cstar_le (p : Profile n) (i : Fin n) : cstar p i ≤ n := by
  have := (p.1 i (partner p i)).isLt
  simp only [cstar]; omega

theorem sum_card_Aset (p : Profile n) {c : Fin n → ℕ} (hc : ∀ i, c i ≤ n) :
    ∑ j, ((Aset p c j).card : ℝ) = ∑ i, (c i : ℝ) := by
  have h1 : ∀ j, ((Aset p c j).card : ℝ) =
      ∑ i, (if ((p.1 i j : Fin n) : ℕ) < c i then (1:ℝ) else 0) := by
    intro j
    rw [Aset, Finset.card_filter]; push_cast; rfl
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Equiv.sum_comp (p.1 i) (fun r : Fin n => if (r : ℕ) < c i then (1:ℝ) else 0)]
  exact count_lt (hc i)

theorem sum_cstar (p : Profile n) : ∑ j, ((Aset p (cstar p) j).card : ℝ) = Qs p :=
  sum_card_Aset p (cstar_le p)

theorem swapAt_true (p : Profile n) (x a a' : Fin n) :
    swapAt p ((true, x), (a, a')) =
      (Function.update p.1 x ((p.1 x).trans (Equiv.swap a a')), p.2) := rfl

theorem swapAt_false (p : Profile n) (x a a' : Fin n) :
    swapAt p ((false, x), (a, a')) =
      (p.1, Function.update p.2 x ((p.2 x).trans (Equiv.swap a a'))) := rfl

theorem vis_swap_true {p : Profile n} {x a a' : Fin n} (ha : cstar p x ≤ (a : ℕ))
    (ha' : cstar p x ≤ (a' : ℕ)) : Vis p (cstar p) (swapAt p ((true, x), (a, a'))) := by
  intro i j hij
  rw [swapAt_true]
  refine ⟨?_, rfl⟩
  rcases eq_or_ne i x with rfl | hne
  · simp only [Function.update_self, Equiv.trans_apply]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro e; rw [e] at hij; omega
    · intro e; rw [e] at hij; omega
  · simp [Function.update_of_ne hne]

theorem vis_swap_false {p : Profile n} {x a a' : Fin n}
    (ha : a ∉ (Aset p (cstar p) x).image (p.2 x))
    (ha' : a' ∉ (Aset p (cstar p) x).image (p.2 x)) :
    Vis p (cstar p) (swapAt p ((false, x), (a, a'))) := by
  intro i j hij
  rw [swapAt_false]
  refine ⟨rfl, ?_⟩
  rcases eq_or_ne j x with rfl | hne
  · simp only [Function.update_self, Equiv.trans_apply]
    have hm : p.2 j i ∈ (Aset p (cstar p) j).image (p.2 j) :=
      Finset.mem_image.2 ⟨i, mem_Aset.2 hij, rfl⟩
    apply Equiv.swap_apply_of_ne_of_ne
    · intro e; rw [e] at hm; exact ha hm
    · intro e; rw [e] at hm; exact ha' hm
  · simp [Function.update_of_ne hne]

/-- Weight of the moves that can change the outcome. -/
noncomputable def badw (p : Profile n) (m : Move n) : ℝ :=
  if m.1.1 then
    (if (m.2.1 : ℕ) < cstar p m.1.2 then 1 else 0) + (if (m.2.2 : ℕ) < cstar p m.1.2 then 1 else 0)
  else
    (if m.2.1 ∈ (Aset p (cstar p) m.1.2).image (p.2 m.1.2) then 1 else 0) +
      (if m.2.2 ∈ (Aset p (cstar p) m.1.2).image (p.2 m.1.2) then 1 else 0)

theorem change_le_badw (hn : 0 < n) (p : Profile n) (m : Move n) :
    (if partner (swapAt p m) = partner p then (0:ℝ) else 1) ≤ badw p m := by
  obtain ⟨⟨b, x⟩, ⟨a, a'⟩⟩ := m
  have hv := pkMin_valid hn
  cases b
  · simp only [badw, Bool.false_eq_true, if_false]
    by_cases h1 : a ∈ (Aset p (cstar p) x).image (p.2 x)
    · rw [if_pos h1]; split_ifs <;> norm_num
    · by_cases h2 : a' ∈ (Aset p (cstar p) x).image (p.2 x)
      · rw [if_pos h2]; split_ifs <;> norm_num
      · rw [if_neg h1, if_neg h2, (cstar_vis hv (vis_swap_false h1 h2)).2]; simp
  · simp only [badw, if_true]
    by_cases h1 : (a : ℕ) < cstar p x
    · rw [if_pos h1]; split_ifs <;> norm_num
    · by_cases h2 : (a' : ℕ) < cstar p x
      · rw [if_pos h2]; split_ifs <;> norm_num
      · rw [if_neg h1, if_neg h2]
        rw [(cstar_vis hv (vis_swap_true (not_lt.1 h1) (not_lt.1 h2))).2]; simp

theorem sum_two_ind (S : Finset (Fin n)) :
    ∑ a : Fin n, ∑ a' : Fin n, ((if a ∈ S then (1:ℝ) else 0) + (if a' ∈ S then 1 else 0)) =
      2 * n * S.card := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_boole]
  rw [← Finset.mul_sum, Finset.sum_boole]
  simp; ring

theorem sum_badw (p : Profile n) : ∑ m : Move n, badw p m = 4 * n * Qs p := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [badw, if_true, Bool.false_eq_true, if_false]
  have e1 : ∀ x : Fin n, ∑ y : Fin n × Fin n,
      ((if (y.1 : ℕ) < cstar p x then (1:ℝ) else 0) + (if (y.2 : ℕ) < cstar p x then 1 else 0)) =
      2 * n * cstar p x := by
    intro x
    rw [Fintype.sum_prod_type]
    have := sum_two_ind (univ.filter (fun r : Fin n => (r : ℕ) < cstar p x))
    simp only [mem_filter, mem_univ, true_and] at this
    rw [this]
    have h2 := count_lt (n := n) (cstar_le p x)
    rw [Finset.sum_boole] at h2
    rw [h2]
  have e2 : ∀ x : Fin n, ∑ y : Fin n × Fin n,
      ((if y.1 ∈ (Aset p (cstar p) x).image (p.2 x) then (1:ℝ) else 0) +
        (if y.2 ∈ (Aset p (cstar p) x).image (p.2 x) then 1 else 0)) =
      2 * n * (Aset p (cstar p) x).card := by
    intro x
    rw [Fintype.sum_prod_type, sum_two_ind,
      Finset.card_image_of_injective _ (p.2 x).injective]
  simp only [e1, e2, ← Finset.mul_sum, sum_cstar]
  simp only [Qs]; ring

theorem chg_le (hn : 2 ≤ n) : chg n ≤ 2 * harm n / (n - 1) := by
  have hn0 : 0 < n := by omega
  have hP : (0:ℝ) < Fintype.card (Profile n) := by exact_mod_cast Fintype.card_pos
  have hM := moveCount_pos hn
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hsum : ∑ p : Profile n, ∑ m : Move n,
      (if partner (swapAt p m) = partner p then (0:ℝ) else 1) ≤
      4 * n * (Fintype.card (Profile n) * (n * harm n)) := by
    calc _ ≤ ∑ p : Profile n, ∑ m : Move n, badw p m :=
          Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun m _ => change_le_badw hn0 p m))
      _ = ∑ p : Profile n, 4 * n * Qs p := by simp only [sum_badw]
      _ = 4 * n * ∑ p : Profile n, Qs p := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Qs_le hn0) (by positivity)
  simp only [chg]
  rw [div_le_div_iff₀ (mul_pos hM hP) (by linarith)]
  simp only [moveCount]
  have : 4 * n * (Fintype.card (Profile n) * (n * harm n)) * ((n:ℝ) - 1) =
      2 * harm n * (2 * (n:ℝ)^2 * ((n:ℝ) - 1) * Fintype.card (Profile n)) := by ring
  nlinarith [mul_le_mul_of_nonneg_right hsum (by linarith : (0:ℝ) ≤ (n:ℝ) - 1)]

theorem tail_le (hn : 0 < n) {K : ℕ} (hK : 0 < K) : tail n K ≤ harm n / K := by
  have hP : (0:ℝ) < Fintype.card (Profile n) := by exact_mod_cast Fintype.card_pos
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hpt : ∀ i (p : Profile n), (if K ≤ ((p.1 i (partner p i) : Fin n) : ℕ) then (1:ℝ) else 0) ≤
      (cstar p i : ℝ) / K := by
    intro i p
    split_ifs with h
    · rw [le_div_iff₀ hKr, one_mul]
      simp only [cstar]; push_cast
      have : (K:ℝ) ≤ ((p.1 i (partner p i) : Fin n) : ℕ) := by exact_mod_cast h
      linarith
    · positivity
  have hsum : ∑ i : Fin n, ∑ p : Profile n,
      (if K ≤ ((p.1 i (partner p i) : Fin n) : ℕ) then (1:ℝ) else 0) ≤
      (Fintype.card (Profile n) * (n * harm n)) / K := by
    calc _ ≤ ∑ i : Fin n, ∑ p : Profile n, (cstar p i : ℝ) / K :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun p _ => hpt i p))
      _ = (∑ p : Profile n, Qs p) / K := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Qs, Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (sum_Qs_le hn) hKr.le
  simp only [tail]
  rw [div_le_div_iff₀ (mul_pos hnr hP) hKr]
  have := mul_le_mul_of_nonneg_right hsum hKr.le
  rw [div_mul_cancel₀ _ hKr.ne'] at this
  nlinarith

end H23

section SM
variable {n : ℕ}

theorem Uc_anti (p : Profile n) {c c' : Fin n → ℕ} (h : c ≤ c') : Uc p c' ≤ Uc p c := by
  apply Finset.card_le_card
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact Finset.subset_empty.1 (hj ▸ Aset_mono h j)

theorem kk_mono (p : Profile n) {c c' : Fin n → ℕ} (h : c ≤ c') (j : Fin n) :
    (Aset p c j).card ≤ (Aset p c' j).card := Finset.card_le_card (Aset_mono h j)

theorem sum_run_le (pk : Rule n) (p : Profile n) (t : ℕ) : ∑ i, run pk p t i ≤ t := by
  induction t with
  | zero => simp [run_zero]
  | succ t ih =>
    by_cases ha : (freeSet p (run pk p t)).Nonempty
    · rw [run_succ_act ha, sum_update_succ]; omega
    · rw [run_succ_not ha]; omega

theorem Aset_next {pk : Rule n} (hv : pk.Valid) {p : Profile n} {t : ℕ}
    (ha : (freeSet p (run pk p t)).Nonempty) {y : Fin n}
    (hy : y ∈ hid1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t)))) (j : Fin n) :
    Aset (rs1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t))) y)
      (run pk p (t+1)) j =
      if j = y then insert (cur pk p (run pk p t)) (Aset p (run pk p t) j)
      else Aset p (run pk p t) j := by
  have h := (key1_next hv ha hy).2 j
  ext i'
  rw [h]
  split_ifs with hj
  · simp [hj, or_comm]
  · simp [hj]

theorem rs1_tg (p : Profile n) (i : Fin n) (r : ℕ) : rs1 p i r (tg p i r) = p := by
  ext a b
  · rcases eq_or_ne a i with rfl | hne
    · rw [rs1_fst_self, Equiv.swap_self, Equiv.refl_apply]
    · rw [rs1_fst_ne _ hne]
  · rfl

theorem Aset_next_self {pk : Rule n} (hv : pk.Valid) {p : Profile n} {t : ℕ}
    (ha : (freeSet p (run pk p t)).Nonempty) (j : Fin n) :
    Aset p (run pk p (t+1)) j =
      if j = tg p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t)))
      then insert (cur pk p (run pk p t)) (Aset p (run pk p t) j)
      else Aset p (run pk p t) j := by
  have hy : tg p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t))) ∈
      hid1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t))) := by
    simp only [hid1, mem_filter, mem_univ, true_and]
    rw [tg_val (R_lt hv ha)]
  have := Aset_next hv ha hy j
  rwa [rs1_tg] at this

/-- Rules that prefer free proposers who have not yet proposed to j0, with fewest proposals. -/
def RuleJ (pk : Rule n) (j0 : Fin n) : Prop :=
  ∀ c F A, (F \ A j0).Nonempty → pk c F A ∈ F \ A j0 ∧ ∀ i' ∈ F \ A j0, c (pk c F A) ≤ c i'

noncomputable def pkJ (hn : 0 < n) (j0 : Fin n) : Rule n := fun c F A =>
  if h : (F \ A j0).Nonempty then Classical.choose (Finset.exists_min_image (F \ A j0) c h)
  else if h' : F.Nonempty then F.min' h' else ⟨0, hn⟩

theorem pkJ_valid (hn : 0 < n) (j0 : Fin n) : (pkJ hn j0).Valid := by
  intro c F A hF
  simp only [pkJ]
  split_ifs with h
  · exact (Finset.mem_sdiff.1 (Classical.choose_spec (Finset.exists_min_image (F \ A j0) c h)).1).1
  · exact Finset.min'_mem _ _

theorem pkJ_rule (hn : 0 < n) (j0 : Fin n) : RuleJ (pkJ hn j0) j0 := by
  intro c F A hF
  simp only [pkJ, dif_pos hF]
  exact Classical.choose_spec (Finset.exists_min_image (F \ A j0) c hF)

theorem cur_out {pk : Rule n} (hv : pk.Valid) {j0 : Fin n} (hJ : RuleJ pk j0) {p : Profile n}
    {t : ℕ} (hk : (Aset p (run pk p t) j0).card < Uc p (run pk p t)) :
    cur pk p (run pk p t) ∉ Aset p (run pk p t) j0 ∧
      (Uc p (run pk p t) - (Aset p (run pk p t) j0).card) * run pk p t (cur pk p (run pk p t)) ≤ t := by
  set c := run pk p t with hc
  have hcard := card_free (inv_run hv p t)
  rw [← hc] at hcard
  have hne : (freeSet p c \ Aset p c j0).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.le_card_sdiff (Aset p c j0) (freeSet p c)
    omega
  obtain ⟨hmem, hmin⟩ := hJ c (freeSet p c) (Aset p c) hne
  refine ⟨(Finset.mem_sdiff.1 hmem).2, ?_⟩
  have h1 : (freeSet p c \ Aset p c j0).card * c (cur pk p c) ≤
      ∑ i' ∈ freeSet p c \ Aset p c j0, c i' := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun i' hi' => hmin i' hi')
  have h2 : ∑ i' ∈ freeSet p c \ Aset p c j0, c i' ≤ ∑ i', c i' :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h3 := sum_run_le pk p t
  rw [← hc] at h3
  have h4 := Finset.le_card_sdiff (Aset p c j0) (freeSet p c)
  have h5 : (Uc p c - (Aset p c j0).card) * c (cur pk p c) ≤
      (freeSet p c \ Aset p c j0).card * c (cur pk p c) :=
    Nat.mul_le_mul_right _ (by omega)
  show (Uc p c - (Aset p c j0).card) * c (cur pk p c) ≤ t
  omega

theorem ite_le_self {P : Prop} [Decidable P] {a : ℝ} (ha : 0 ≤ a) :
    (if P then a else 0) ≤ a := by
  split_ifs <;> linarith

theorem sum_le_of_split (S : Finset (Profile n)) (F G : Profile n → ℝ)
    (h1 : ∀ p ∉ S, F p ≤ G p) (h2 : ∑ p ∈ S, F p ≤ ∑ p ∈ S, G p) : ∑ p, F p ≤ ∑ p, G p := by
  rw [← Finset.sum_add_sum_compl S F, ← Finset.sum_add_sum_compl S G]
  refine add_le_add h2 (Finset.sum_le_sum (fun p hp => h1 p ?_))
  simpa using hp

/-! Supermartingale for the number of proposals to j0 -/

noncomputable def Yf (pk : Rule n) (j0 : Fin n) (M K : ℕ) (s c2 : ℝ) (t : ℕ)
    (p : Profile n) : ℝ :=
  if M ≤ Uc p (run pk p t) ∧ (Aset p (run pk p t) j0).card < K then
    Real.exp (-s * (Aset p (run pk p t) j0).card + c2 * t) else 0

theorem Yf_nonneg (pk : Rule n) (j0 : Fin n) (M K : ℕ) (s c2 : ℝ) (t : ℕ) (p : Profile n) :
    0 ≤ Yf pk j0 M K s c2 t p := by
  unfold Yf; split_ifs <;> positivity

theorem Yf_step {pk : Rule n} (hv : pk.Valid) {j0 : Fin n} (hJ : RuleJ pk j0) {M K : ℕ}
    (hMK : K ≤ M) {s : ℝ} (hs : 0 ≤ s) (hn : 0 < n) (t : ℕ) :
    ∑ p, Yf pk j0 M K s ((1 - Real.exp (-s)) / n) (t+1) p ≤
      ∑ p, Yf pk j0 M K s ((1 - Real.exp (-s)) / n) t p := by
  classical
  set c2 := (1 - Real.exp (-s)) / n with hc2
  set S := univ.filter (fun p : Profile n =>
    M ≤ Uc p (run pk p t) ∧ (Aset p (run pk p t) j0).card < K) with hS
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hes : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hc2n : 0 ≤ c2 := div_nonneg (by linarith) hnr.le
  have hSact : ∀ p ∈ S, (freeSet p (run pk p t)).Nonempty := by
    intro p hp
    have hp' := (mem_filter.1 hp).2
    rw [act_iff (inv_run hv p t)]; omega
  refine sum_le_of_split S _ _ (fun p hp => ?_) ?_
  · have hp' : ¬ (M ≤ Uc p (run pk p t) ∧ (Aset p (run pk p t) j0).card < K) := by
      simpa [hS] using hp
    have hU := Uc_anti p (run_mono pk p (Nat.le_add_right t 1))
    have hk := kk_mono p (run_mono pk p (Nat.le_add_right t 1)) j0
    have : Yf pk j0 M K s c2 (t+1) p = 0 := by
      unfold Yf; rw [if_neg]; intro h; apply hp'; constructor <;> omega
    rw [this]; exact Yf_nonneg _ _ _ _ _ _ _ _
  · rw [← dd1 hv t S hSact (fun p hp q hq => by
      rw [mem_filter] at hp ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [run_vis pk hq t le_rfl, Uc_vis hq, Aset_vis hq]; exact hp.2)]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have ha := hSact p hp
    have hp' := (mem_filter.1 hp).2
    obtain ⟨hout, -⟩ := cur_out hv hJ (p := p) (t := t) (by omega)
    set c := run pk p t with hc
    set i := cur pk p c with hi
    set H := hid1 p i (c i) with hH
    set k := (Aset p c j0).card with hk
    have hHc : H.card = n - c i := card_hid1_cur hv ha
    have hR : c i < n := R_lt hv ha
    have hHpos : (0:ℝ) < H.card := by rw [hHc]; exact_mod_cast (by omega : 0 < n - c i)
    have hHle : (H.card : ℝ) ≤ n := by rw [hHc]; exact_mod_cast (by omega : n - c i ≤ n)
    have hj0H : j0 ∈ H := by
      simp only [hH, hid1, mem_filter, mem_univ, true_and]
      by_contra hlt; push Not at hlt; exact hout (mem_Aset.2 hlt)
    have hval : ∀ y ∈ H, Yf pk j0 M K s c2 (t+1) (rs1 p i (c i) y) ≤
        Real.exp (-s * k + c2 * (t+1)) * (if y = j0 then Real.exp (-s) else 1) := by
      intro y hy
      obtain ⟨hr1, -⟩ := key1_next hv ha hy
      have hA := Aset_next hv ha hy j0
      rw [← hc, ← hi] at hr1 hA
      unfold Yf
      rw [hr1, hA]
      by_cases hyj : y = j0
      · rw [if_pos hyj.symm, if_pos hyj, Finset.card_insert_of_notMem hout]
        refine le_trans (ite_le_self (Real.exp_pos _).le) (le_of_eq ?_)
        rw [← Real.exp_add]; congr 1; push_cast; ring
      · rw [if_neg (Ne.symm hyj), if_neg hyj, mul_one]
        refine le_trans (ite_le_self (Real.exp_pos _).le) (le_of_eq ?_)
        congr 1; push_cast; ring
    calc (∑ y ∈ H, Yf pk j0 M K s c2 (t+1) (rs1 p i (c i) y)) / H.card
        ≤ (∑ y ∈ H, Real.exp (-s * k + c2 * (t+1)) * (if y = j0 then Real.exp (-s) else 1)) /
            H.card := div_le_div_of_nonneg_right (Finset.sum_le_sum hval) hHpos.le
      _ = Real.exp (-s * k + c2 * (t+1)) * (H.card - 1 + Real.exp (-s)) / H.card := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          have e1 : H.filter (fun y => y = j0) = {j0} := by
            ext y; simp only [mem_filter, mem_singleton]; constructor
            · exact fun h => h.2
            · rintro rfl; exact ⟨hj0H, rfl⟩
          have e2 : (H.filter (fun y => ¬ y = j0)).card = H.card - 1 := by
            rw [Finset.filter_ne' H j0, Finset.card_erase_of_mem hj0H]
          rw [e1, e2, Finset.card_singleton]
          have : 1 ≤ H.card := Finset.card_pos.2 ⟨j0, hj0H⟩
          push_cast [this]; ring
      _ ≤ Yf pk j0 M K s c2 t p := by
          have hYt : Yf pk j0 M K s c2 t p = Real.exp (-s * k + c2 * t) := by
            unfold Yf; rw [if_pos hp']
          rw [hYt, div_le_iff₀ hHpos]
          have e : Real.exp (-s * k + c2 * (t+1)) = Real.exp (-s * k + c2 * t) * Real.exp c2 := by
            rw [← Real.exp_add]; congr 1; ring
          rw [e, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          -- exp c2 * (H - 1 + e^{-s}) ≤ H
          have hq : c2 * H.card ≤ 1 - Real.exp (-s) := by
            rw [hc2, div_mul_eq_mul_div, div_le_iff₀ hnr]
            exact mul_le_mul_of_nonneg_left hHle (by linarith)
          have hexp : Real.exp c2 * (1 - c2) ≤ 1 := by
            have := Real.add_one_le_exp (-c2)
            have h2 : Real.exp c2 * Real.exp (-c2) = 1 := by rw [← Real.exp_add]; simp
            nlinarith [Real.exp_pos c2]
          have : H.card - 1 + Real.exp (-s) ≤ H.card * (1 - c2) := by nlinarith
          calc Real.exp c2 * (H.card - 1 + Real.exp (-s))
              ≤ Real.exp c2 * (H.card * (1 - c2)) :=
                mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
            _ = H.card * (Real.exp c2 * (1 - c2)) := by ring
            _ ≤ H.card * 1 := mul_le_mul_of_nonneg_left hexp hHpos.le
            _ = H.card := mul_one _

end SM

section E1
variable {n : ℕ}

noncomputable def gM (n M : ℕ) (r : ℕ) : ℝ := if M ≤ r then (n:ℝ) / r else 0

theorem pot_gM_zero {M u : ℕ} (h : u < M) : pot (gM n M) u = 0 := by
  simp only [pot]
  refine Finset.sum_eq_zero (fun r hr => ?_)
  rw [Finset.mem_range] at hr
  simp only [gM]; rw [if_neg (by omega)]

theorem pot_gM_pred {M u : ℕ} (h : M ≤ u + 1) :
    pot (gM n M) (u + 1) = pot (gM n M) u + (n:ℝ) / ((u:ℝ) + 1) := by
  rw [pot_succ]; simp only [gM]; rw [if_pos h]; push_cast; ring

theorem exp_sub_one_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x - 1 ≤ x + x^2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  have := (abs_le.1 this).2
  linarith

noncomputable def Zf (pk : Rule n) (j0 : Fin n) (M K : ℕ) (c1 : ℝ) (t : ℕ) (p : Profile n) : ℝ :=
  if (Aset p (run pk p t) j0).card < K then
    Real.exp (-(1 / (2 * (n:ℝ))) * pot (gM n M) (Uc p (run pk p t)) - c1 * t) else 0

theorem Zf_nonneg (pk : Rule n) (j0 : Fin n) (M K : ℕ) (c1 : ℝ) (t : ℕ) (p : Profile n) :
    0 ≤ Zf pk j0 M K c1 t p := by
  unfold Zf; split_ifs <;> positivity

theorem Zf_step {pk : Rule n} (hv : pk.Valid) {j0 : Fin n} (hJ : RuleJ pk j0) {M K m : ℕ}
    (hMK : K ≤ M) (hM1 : 1 ≤ M) {η : ℝ} (hη1 : η < 1)
    (hm : (m:ℝ) ≤ η * n * ((M:ℝ) + 1 - K)) (hn : 0 < n) {t : ℕ} (ht : t < m) :
    ∑ p, Zf pk j0 M K ((1 + 1 / (2 * (M:ℝ))) / (2 * n * (1 - η))) (t+1) p ≤
      ∑ p, Zf pk j0 M K ((1 + 1 / (2 * (M:ℝ))) / (2 * n * (1 - η))) t p := by
  classical
  set c1 := (1 + 1 / (2 * (M:ℝ))) / (2 * n * (1 - η)) with hc1
  set θ := 1 / (2 * (n:ℝ)) with hθ
  set S := univ.filter (fun p : Profile n =>
    M ≤ Uc p (run pk p t) ∧ (Aset p (run pk p t) j0).card < K) with hS
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM1
  have hc1n : 0 ≤ c1 := by
    rw [hc1]; exact div_nonneg (by positivity) (by nlinarith)
  have hSact : ∀ p ∈ S, (freeSet p (run pk p t)).Nonempty := by
    intro p hp
    have hp' := (mem_filter.1 hp).2
    rw [act_iff (inv_run hv p t)]; omega
  refine sum_le_of_split S _ _ (fun p hp => ?_) ?_
  · have hp' : ¬ (M ≤ Uc p (run pk p t) ∧ (Aset p (run pk p t) j0).card < K) := by
      simpa [hS] using hp
    have hU := Uc_anti p (run_mono pk p (Nat.le_add_right t 1))
    have hk := kk_mono p (run_mono pk p (Nat.le_add_right t 1)) j0
    by_cases hkK : (Aset p (run pk p t) j0).card < K
    · have hUM : Uc p (run pk p t) < M := by
        by_contra h; exact hp' ⟨by omega, hkK⟩
      unfold Zf
      rw [if_pos hkK, pot_gM_zero hUM, pot_gM_zero (by omega)]
      refine le_trans (ite_le_self (Real.exp_pos _).le) ?_
      apply Real.exp_le_exp.2
      push_cast; nlinarith
    · unfold Zf
      rw [if_neg hkK, if_neg (by omega)]
  · rw [← dd1 hv t S hSact (fun p hp q hq => by
      rw [mem_filter] at hp ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [run_vis pk hq t le_rfl, Uc_vis hq, Aset_vis hq]; exact hp.2)]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have ha := hSact p hp
    have hp' := (mem_filter.1 hp).2
    obtain ⟨hout, hmin⟩ := cur_out hv hJ (p := p) (t := t) (by omega)
    set c := run pk p t with hc
    set i := cur pk p c with hi
    set H := hid1 p i (c i) with hH
    set U := Uc p c with hU
    have hHc : H.card = n - c i := card_hid1_cur hv ha
    have hR : c i < n := R_lt hv ha
    -- the current proposer has few proposals
    have hci : (c i : ℝ) ≤ η * n := by
      have h1 : ((U - (Aset p c j0).card : ℕ) : ℝ) * (c i : ℝ) ≤ t := by exact_mod_cast hmin
      have h2 : (M:ℝ) + 1 - K ≤ ((U - (Aset p c j0).card : ℕ) : ℝ) := by
        have : M + 1 - K ≤ U - (Aset p c j0).card := by omega
        have h3 : ((M + 1 - K : ℕ) : ℝ) = (M:ℝ) + 1 - K := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [← h3]; exact_mod_cast this
      have hD : (1:ℝ) ≤ (M:ℝ) + 1 - K := by
        have : (K:ℝ) ≤ M := by exact_mod_cast hMK
        linarith
      have htm : (t:ℝ) < m := by exact_mod_cast ht
      have hci0 : (0:ℝ) ≤ c i := by positivity
      by_contra hcon; push Not at hcon
      have : ((M:ℝ) + 1 - K) * (η * n) < ((M:ℝ) + 1 - K) * (c i : ℝ) :=
        mul_lt_mul_of_pos_left hcon (by linarith)
      nlinarith
    have hHr : (n:ℝ) * (1 - η) ≤ H.card := by
      rw [hHc, Nat.cast_sub hR.le]; nlinarith
    have hHpos : (0:ℝ) < H.card := lt_of_lt_of_le (by nlinarith) hHr
    have hU1 : (M:ℝ) ≤ U := by exact_mod_cast hp'.1
    have hUpos : (0:ℝ) < U := by linarith
    set a := Real.exp (θ * ((n:ℝ) / U)) with ha_def
    have hval : ∀ y ∈ H, Zf pk j0 M K c1 (t+1) (rs1 p i (c i) y) ≤
        Real.exp (-θ * pot (gM n M) U - c1 * (t+1)) * (if Aset p c y = ∅ then a else 1) := by
      intro y hy
      obtain ⟨hr1, -⟩ := key1_next hv ha hy
      have hU' := key1_U hv ha hy
      rw [← hc, ← hi] at hr1 hU'
      unfold Zf
      rw [hr1]
      refine le_trans (ite_le_self (Real.exp_pos _).le) ?_
      split_ifs at hU' ⊢ with hy0
      · have hUe : U = Uc (rs1 p i (c i) y) (run pk p (t+1)) + 1 := by rw [hU, ← hU']
        have hpot : pot (gM n M) U = pot (gM n M) (Uc (rs1 p i (c i) y) (run pk p (t+1))) +
            (n:ℝ) / U := by
          rw [hUe, pot_gM_pred (by rw [← hUe]; exact hp'.1)]; push_cast; ring
        rw [ha_def, ← Real.exp_add]
        apply le_of_eq; congr 1; rw [hpot]; push_cast; ring
      · have hUe : Uc (rs1 p i (c i) y) (run pk p (t+1)) = U := by rw [hU]; simpa using hU'
        rw [hUe, mul_one]; apply le_of_eq; congr 1; push_cast; ring
    have hcount : ∑ y ∈ H, (if Aset p c y = ∅ then a else 1) = H.card + U * (a - 1) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hsub : H.filter (fun y => Aset p c y = ∅) = univ.filter (fun y => Aset p c y = ∅) := by
        ext y; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨empty_mem_hid1 h, h⟩⟩
      have hc1' : (H.filter (fun y => Aset p c y = ∅)).card = U := by rw [hsub]; rfl
      have hc2' := Finset.card_filter_add_card_filter_not (s := H) (fun y => Aset p c y = ∅)
      have : ((H.filter (fun y => ¬ Aset p c y = ∅)).card : ℝ) = H.card - U := by
        rw [← hc1']; rw [← hc2']; push_cast; ring
      rw [this, hc1']; ring
    -- the key exponential estimate
    have hθU : θ * ((n:ℝ) / U) = 1 / (2 * U) := by rw [hθ]; field_simp
    have hx0 : 0 ≤ 1 / (2 * (U:ℝ)) := by positivity
    have hx1 : 1 / (2 * (U:ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hea : a - 1 ≤ 1 / (2 * U) + (1 / (2 * U))^2 := by
      rw [ha_def, hθU]; exact exp_sub_one_le hx0 hx1
    have hUa : U * (a - 1) ≤ (1 + 1 / (2 * (M:ℝ))) / 2 := by
      have e : (U:ℝ) * (1 / (2 * U) + (1 / (2 * U))^2) = (1 + 1 / (2 * (U:ℝ))) / 2 := by
        field_simp
      have hUM : 1 / (2 * (U:ℝ)) ≤ 1 / (2 * (M:ℝ)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity); linarith
      calc (U:ℝ) * (a - 1) ≤ U * (1 / (2 * U) + (1 / (2 * U))^2) :=
            mul_le_mul_of_nonneg_left hea hUpos.le
        _ = _ := e
        _ ≤ _ := by linarith
    have hfrac : U * (a - 1) / H.card ≤ c1 := by
      rw [div_le_iff₀ hHpos, hc1]
      have h1η : 0 < 1 - η := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hpos : 0 ≤ 1 + 1 / (2 * (M:ℝ)) := by positivity
      have e1 := mul_le_mul_of_nonneg_right hUa (by nlinarith : (0:ℝ) ≤ 2 * n * (1 - η))
      have e2 := mul_le_mul_of_nonneg_left hHr hpos
      linarith
    have hexpc : 1 + U * (a - 1) / H.card ≤ Real.exp c1 := by
      have := Real.add_one_le_exp c1; linarith
    calc (∑ y ∈ H, Zf pk j0 M K c1 (t+1) (rs1 p i (c i) y)) / H.card
        ≤ (∑ y ∈ H, Real.exp (-θ * pot (gM n M) U - c1 * (t+1)) *
            (if Aset p c y = ∅ then a else 1)) / H.card :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hval) hHpos.le
      _ = Real.exp (-θ * pot (gM n M) U - c1 * (t+1)) * (1 + U * (a - 1) / H.card) := by
          rw [← Finset.mul_sum, hcount]; field_simp
      _ ≤ Real.exp (-θ * pot (gM n M) U - c1 * (t+1)) * Real.exp c1 :=
          mul_le_mul_of_nonneg_left hexpc (Real.exp_pos _).le
      _ = Zf pk j0 M K c1 t p := by
          unfold Zf; rw [if_pos hp'.2, ← Real.exp_add]; congr 1; ring

end E1

section WS
variable {n : ℕ}

theorem dd2 {pk : Rule n} (t : ℕ) (j0 : Fin n) (S : Finset (Profile n))
    (hSa : ∀ p ∈ S, cur pk p (run pk p t) ∉ Aset p (run pk p t) j0)
    (hSv : ∀ p ∈ S, ∀ q, Vis p (run pk p t) q → q ∈ S) (F : Profile n → ℝ) :
    ∑ p ∈ S, (∑ v ∈ hid2 p (run pk p t) j0, F (rs2 p j0 (cur pk p (run pk p t)) v)) /
        (hid2 p (run pk p t) j0).card = ∑ p ∈ S, F p := by
  classical
  have key : ∀ p ∈ S, ∀ v ∈ hid2 p (run pk p t) j0,
      Vis p (run pk p t) (rs2 p j0 (cur pk p (run pk p t)) v) ∧
      run pk (rs2 p j0 (cur pk p (run pk p t)) v) t = run pk p t ∧
      cur pk (rs2 p j0 (cur pk p (run pk p t)) v) (run pk p t) = cur pk p (run pk p t) := by
    intro p hp v hv
    have hvis := rs2_vis (hSa p hp) hv
    exact ⟨hvis, run_vis pk hvis t le_rfl, cur_vis pk hvis⟩
  apply dd_sum S (fun p => hid2 p (run pk p t) j0)
    (fun p v => rs2 p j0 (cur pk p (run pk p t)) v)
    (fun p => p.2 j0 (cur pk p (run pk p t)))
  · intro p hp; exact cur2_mem (hSa p hp)
  · intro p hp v hv; exact hSv p hp _ (key p hp v hv).1
  · intro p hp v hv
    obtain ⟨-, h2, -⟩ := key p hp v hv
    simp only [h2]
    exact hid2_rs2 (hSa p hp) hv
  · intro p hp v hv
    obtain ⟨-, h2, h3⟩ := key p hp v hv
    simp only [h2, h3]
    exact rs2_i _ _ _ _
  · intro p hp v hv
    obtain ⟨-, h2, h3⟩ := key p hp v hv
    simp only [h2, h3]
    exact rs2_rs2 _ _ _ _

theorem card_filter_ge (n r : ℕ) (hr : r ≤ n) :
    (univ.filter (fun k : Fin n => r ≤ (k : ℕ))).card = n - r := by
  have h2 : (univ.filter (fun k : Fin n => r ≤ (k : ℕ))).card +
      (univ.filter (fun k : Fin n => ¬ r ≤ (k : ℕ))).card = n := by
    rw [Finset.card_filter_add_card_filter_not]; simp
  have h3 : (univ.filter (fun k : Fin n => ¬ r ≤ (k : ℕ))).card = r := by
    have : (univ.filter (fun k : Fin n => ¬ r ≤ (k : ℕ))) = (Finset.range r).attachFin
        (fun k hk => by simp at hk; omega) := by
      ext k; simp
    rw [this, Finset.card_attachFin, Finset.card_range]
  omega

theorem forall_rs2 {p : Profile n} {c : Fin n → ℕ} {j0 i v : Fin n} (x : ℕ)
    (hi : i ∉ Aset p c j0) (hv : v ∈ hid2 p c j0) :
    (∀ i' ∈ Aset p c j0, x ≤ (((rs2 p j0 i v).2 j0 i' : Fin n) : ℕ)) ↔
      (∀ i' ∈ Aset p c j0, x ≤ ((p.2 j0 i' : Fin n) : ℕ)) := by
  constructor
  · intro h i' hi'; rw [← rs2_A hi hv hi']; exact h i' hi'
  · intro h i' hi'; rw [rs2_A hi hv hi']; exact h i' hi'

noncomputable def Wf (pk : Rule n) (j0 : Fin n) (x : ℕ) (ρ : ℝ) (t : ℕ) (p : Profile n) : ℝ :=
  (if ∀ i ∈ Aset p (run pk p t) j0, x ≤ ((p.2 j0 i : Fin n) : ℕ) then 1 else 0) *
    ρ ^ (Aset p (run pk p t) j0).card

theorem Wf_step {pk : Rule n} (hv : pk.Valid) (j0 : Fin n) {x : ℕ} (hx : x < n) (t : ℕ) :
    ∑ p, Wf pk j0 x ((n:ℝ) / (n - x)) (t+1) p ≤ ∑ p, Wf pk j0 x ((n:ℝ) / (n - x)) t p := by
  classical
  set ρ : ℝ := (n:ℝ) / (n - x) with hρ
  have hnx : (0:ℝ) < (n:ℝ) - x := by
    have : (x:ℝ) < n := by exact_mod_cast hx
    linarith
  have hρ0 : 0 ≤ ρ := div_nonneg (by positivity) hnx.le
  set S := univ.filter (fun p : Profile n => (freeSet p (run pk p t)).Nonempty ∧
    cur pk p (run pk p t) ∉ Aset p (run pk p t) j0) with hS
  have hSv : ∀ p ∈ S, ∀ q, Vis p (run pk p t) q → q ∈ S := by
    intro p hp q hq
    rw [mem_filter] at hp ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [run_vis pk hq t le_rfl, free_vis hq, cur_vis pk hq, Aset_vis hq]; exact hp.2
  have hSa : ∀ p ∈ S, (freeSet p (run pk p t)).Nonempty := fun p hp => ((mem_filter.1 hp).2).1
  have hSo : ∀ p ∈ S, cur pk p (run pk p t) ∉ Aset p (run pk p t) j0 :=
    fun p hp => ((mem_filter.1 hp).2).2
  refine sum_le_of_split S _ _ (fun p hp => le_of_eq ?_) ?_
  · have hp' : ¬ ((freeSet p (run pk p t)).Nonempty ∧
        cur pk p (run pk p t) ∉ Aset p (run pk p t) j0) := by simpa [hS] using hp
    by_cases ha : (freeSet p (run pk p t)).Nonempty
    · have hin : cur pk p (run pk p t) ∈ Aset p (run pk p t) j0 := by
        by_contra h; exact hp' ⟨ha, h⟩
      have hA := Aset_next_self hv ha j0
      have hA' : Aset p (run pk p (t+1)) j0 = Aset p (run pk p t) j0 := by
        rw [hA]; split_ifs
        · exact Finset.insert_eq_of_mem hin
        · rfl
      simp only [Wf, hA']
    · simp only [Wf, run_succ_not ha]
  · -- the averaged inequality on S
    set B : Profile n → ℝ := fun p =>
      (if ∀ i ∈ insert (cur pk p (run pk p t)) (Aset p (run pk p t) j0),
        x ≤ ((p.2 j0 i : Fin n) : ℕ) then 1 else 0) * ρ ^ ((Aset p (run pk p t) j0).card + 1)
      with hB
    set h1 : Profile n → ℝ := fun p =>
      ((hid1 p (cur pk p (run pk p t)) (run pk p t (cur pk p (run pk p t)))).card : ℝ) with hh1
    have hh1pos : ∀ p ∈ S, 0 < h1 p := by
      intro p hp
      simp only [hh1]
      rw [card_hid1_cur hv (hSa p hp)]
      have := R_lt hv (hSa p hp)
      exact_mod_cast (by omega : 0 < n - run pk p t (cur pk p (run pk p t)))
    -- step 1: proposer side
    have step1 : ∑ p ∈ S, Wf pk j0 x ρ (t+1) p =
        ∑ p ∈ S, (Wf pk j0 x ρ t p * (h1 p - 1) / h1 p + B p / h1 p) := by
      rw [← dd1 hv t S hSa hSv]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have ha := hSa p hp
      have hout := hSo p hp
      set c := run pk p t with hc
      set i := cur pk p c with hi
      set H := hid1 p i (c i) with hH
      have hj0H : j0 ∈ H := by
        simp only [hH, hid1, mem_filter, mem_univ, true_and]
        by_contra hlt; push Not at hlt; exact hout (mem_Aset.2 hlt)
      have hval : ∀ y ∈ H, Wf pk j0 x ρ (t+1) (rs1 p i (c i) y) =
          if y = j0 then B p else Wf pk j0 x ρ t p := by
        intro y hy
        obtain ⟨hr1, -⟩ := key1_next hv ha hy
        have hA := Aset_next hv ha hy j0
        rw [← hc, ← hi] at hr1 hA
        simp only [Wf, hr1, hA, rs1_snd]
        by_cases hyj : y = j0
        · rw [if_pos hyj.symm, if_pos hyj, Finset.card_insert_of_notMem hout]
        · rw [if_neg (Ne.symm hyj), if_neg hyj]
      rw [Finset.sum_congr rfl hval, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      have e1 : H.filter (fun y => y = j0) = {j0} := by
        ext y; simp only [mem_filter, mem_singleton]; constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨hj0H, rfl⟩
      have e2 : (H.filter (fun y => ¬ y = j0)).card = H.card - 1 := by
        rw [Finset.filter_ne' H j0, Finset.card_erase_of_mem hj0H]
      rw [e1, e2, Finset.card_singleton]
      have : 1 ≤ H.card := Finset.card_pos.2 ⟨j0, hj0H⟩
      have hpos : (0:ℝ) < H.card := by exact_mod_cast this
      have hh : h1 p = (H.card : ℝ) := rfl
      rw [hh]
      push_cast [this]
      field_simp
      ring
    -- step 2: recipient side
    have step2 : ∑ p ∈ S, B p / h1 p ≤ ∑ p ∈ S, Wf pk j0 x ρ t p / h1 p := by
      rw [← dd2 t j0 S hSo hSv (fun p => B p / h1 p)]
      refine Finset.sum_le_sum (fun p hp => ?_)
      have ha := hSa p hp
      have hout := hSo p hp
      have hh1p := hh1pos p hp
      have hval : ∀ v ∈ hid2 p (run pk p t) j0,
          B (rs2 p j0 (cur pk p (run pk p t)) v) / h1 (rs2 p j0 (cur pk p (run pk p t)) v) =
          (if x ≤ (v : ℕ) ∧ (∀ i' ∈ Aset p (run pk p t) j0, x ≤ ((p.2 j0 i' : Fin n) : ℕ))
            then 1 else 0) * ρ ^ ((Aset p (run pk p t) j0).card + 1) / h1 p := by
        intro v hv2
        have hvis := rs2_vis hout hv2
        have hr := run_vis pk hvis t le_rfl
        have hcu := cur_vis pk hvis
        have hAq := Aset_vis hvis j0
        simp only [hB, hh1, hr, hcu, hAq, Finset.forall_mem_insert, rs2_i, forall_rs2 x hout hv2]
        rfl
      rw [Finset.sum_congr rfl hval]
      set c := run pk p t with hc
      set A := Aset p c j0 with hA
      set H2 := hid2 p c j0 with hH2
      by_cases hall : ∀ i' ∈ A, x ≤ ((p.2 j0 i' : Fin n) : ℕ)
      · simp only [eq_true hall, and_true]
        have hsum : ∑ v ∈ H2, (if x ≤ (v : ℕ) then (1:ℝ) else 0) * ρ ^ (A.card + 1) / h1 p =
            ((n - x - A.card : ℕ) : ℝ) * ρ ^ (A.card + 1) / h1 p := by
          rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_boole]
          congr 3
          have hsub : A.image (p.2 j0) ⊆ univ.filter (fun v : Fin n => x ≤ (v : ℕ)) := by
            intro v hv; obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hv
            simp only [mem_filter, mem_univ, true_and]; exact hall i' hi'
          have : H2.filter (fun v : Fin n => x ≤ (v : ℕ)) =
              univ.filter (fun v : Fin n => x ≤ (v : ℕ)) \ A.image (p.2 j0) := by
            refine Finset.ext (fun v => ?_)
            simp only [hH2, hid2, hA, mem_filter, mem_univ, true_and]
            rw [Finset.mem_sdiff, Finset.mem_filter]; simp only [mem_univ, true_and]; tauto
          rw [this, Finset.card_sdiff_of_subset hsub, card_filter_ge n x hx.le,
            Finset.card_image_of_injective _ (p.2 j0).injective]
        rw [hsum]
        have hkn : A.card ≤ n - x := by
          have hsub : A.image (p.2 j0) ⊆ univ.filter (fun v : Fin n => x ≤ (v : ℕ)) := by
            intro v hv; obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hv
            simp only [mem_filter, mem_univ, true_and]; exact hall i' hi'
          have := Finset.card_le_card hsub
          rw [card_filter_ge n x hx.le, Finset.card_image_of_injective _ (p.2 j0).injective]
            at this
          exact this
        have hH2c : H2.card = n - A.card := card_hid2 p c j0
        have hH2pos' : 0 < H2.card := Finset.card_pos.2 ⟨_, cur2_mem hout⟩
        have hH2pos : (0:ℝ) < (H2.card : ℝ) := by exact_mod_cast hH2pos'
        have hWt : Wf pk j0 x ρ t p = ρ ^ A.card := by
          simp only [Wf, ← hc, ← hA, if_pos hall, one_mul]
        rw [hWt, div_le_div_iff₀ hH2pos hh1p, hH2c]
        have e1 : ((n - x - A.card : ℕ) : ℝ) = (n:ℝ) - x - A.card := by
          rw [Nat.cast_sub hkn, Nat.cast_sub hx.le]
        have e2 : ((n - A.card : ℕ) : ℝ) = (n:ℝ) - A.card := Nat.cast_sub (by omega)
        rw [e1, e2, div_mul_cancel₀ _ hh1p.ne']
        have hxr : (x:ℝ) < n := by exact_mod_cast hx
        have hkr : (A.card : ℝ) ≤ n - x := by
          have := (Nat.cast_le (α := ℝ)).2 hkn
          rwa [Nat.cast_sub hx.le] at this
        have hρk : 0 ≤ ρ ^ A.card := pow_nonneg hρ0 _
        rw [pow_succ]
        -- ρ * (n - x - k) ≤ n - k
        have key : ρ * ((n:ℝ) - x - A.card) ≤ (n:ℝ) - A.card := by
          rw [hρ, div_mul_eq_mul_div, div_le_iff₀ hnx]
          have : (0:ℝ) ≤ x * A.card := by positivity
          nlinarith
        have := mul_le_mul_of_nonneg_left key hρk
        nlinarith
      · simp only [hall, and_false, if_false, zero_mul, zero_div, Finset.sum_const_zero]
        apply div_nonneg
        · simp only [Wf]; positivity
        · exact hh1p.le
    rw [step1]
    calc ∑ p ∈ S, (Wf pk j0 x ρ t p * (h1 p - 1) / h1 p + B p / h1 p)
        = ∑ p ∈ S, Wf pk j0 x ρ t p * (h1 p - 1) / h1 p + ∑ p ∈ S, B p / h1 p :=
          Finset.sum_add_distrib
      _ ≤ ∑ p ∈ S, Wf pk j0 x ρ t p * (h1 p - 1) / h1 p +
            ∑ p ∈ S, Wf pk j0 x ρ t p / h1 p := add_le_add le_rfl step2
      _ = ∑ p ∈ S, Wf pk j0 x ρ t p := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun p hp => ?_)
          have := hh1pos p hp
          field_simp
          ring

end WS

section FIN
variable {n : ℕ}

theorem harm_eq (n : ℕ) : harm n = ((harmonic n : ℚ) : ℝ) := by
  simp [harm, harmonic]

theorem harm_le (n : ℕ) : harm n ≤ 1 + Real.log n := by
  rw [harm_eq]; exact harmonic_le_one_add_log n

theorem harm_ge (n : ℕ) : Real.log ((n:ℝ) + 1) ≤ harm n := by
  rw [harm_eq]; have := log_add_one_le_harmonic n; push_cast at this; exact this

theorem harm_succ (u : ℕ) : harm (u+1) = harm u + 1 / ((u:ℝ) + 1) := by
  simp [harm, Finset.sum_range_succ]

theorem harm_mono {a b : ℕ} (h : a ≤ b) : harm a ≤ harm b := by
  simp only [harm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => by positivity)

theorem harm_nonneg (a : ℕ) : 0 ≤ harm a := by
  simp only [harm]; exact Finset.sum_nonneg (fun i _ => by positivity)

theorem gM_nonneg (M r : ℕ) : 0 ≤ gM n M r := by
  unfold gM; split_ifs <;> positivity

theorem pot_gM_ge (M u : ℕ) : (n:ℝ) * harm u ≤ pot (gM n M) u + n * harm M := by
  induction u with
  | zero =>
    have : harm 0 = 0 := by simp [harm]
    rw [this, mul_zero]
    have := harm_nonneg M
    have := pot_nonneg (fun r => gM_nonneg (n := n) M r) 0
    positivity
  | succ u ih =>
    by_cases h : M ≤ u + 1
    · rw [pot_gM_pred h, harm_succ]
      have : (n:ℝ) * (1 / ((u:ℝ) + 1)) = n / ((u:ℝ) + 1) := by ring
      linarith [mul_add (n:ℝ) (harm u) (1 / ((u:ℝ) + 1))]
    · rw [pot_succ]
      have hg : gM n M (u+1) = 0 := by unfold gM; rw [if_neg h]
      rw [hg, add_zero]
      have h1 := harm_mono (show u+1 ≤ M by omega)
      have h2 := pot_nonneg (fun r => gM_nonneg (n := n) M r) u
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      linarith

theorem Aset_zero (p : Profile n) (j0 : Fin n) : Aset p (fun _ => 0) j0 = ∅ := by
  ext i; simp [Aset]

theorem Wf_sum_le {pk : Rule n} (hv : pk.Valid) (j0 : Fin n) {x : ℕ} (hx : x < n) (t : ℕ) :
    ∑ p, Wf pk j0 x ((n:ℝ) / (n - x)) t p ≤ Fintype.card (Profile n) := by
  induction t with
  | zero =>
    have : ∀ p : Profile n, Wf pk j0 x ((n:ℝ) / (n - x)) 0 p = 1 := by
      intro p; simp [Wf, run_zero, Aset_zero]
    simp [this]
  | succ t ih => exact (Wf_step hv j0 hx t).trans ih

theorem Yf_sum_le {pk : Rule n} (hv : pk.Valid) {j0 : Fin n} (hJ : RuleJ pk j0) {M K : ℕ}
    (hMK : K ≤ M) (hMn : M ≤ n) (hK : 0 < K) {s : ℝ} (hs : 0 ≤ s) (hn : 0 < n) (t : ℕ) :
    ∑ p, Yf pk j0 M K s ((1 - Real.exp (-s)) / n) t p ≤ Fintype.card (Profile n) := by
  induction t with
  | zero =>
    have : ∀ p : Profile n, Yf pk j0 M K s ((1 - Real.exp (-s)) / n) 0 p = 1 := by
      intro p; simp [Yf, run_zero, Aset_zero, Uc_zero, hMn, hK]
    simp [this]
  | succ t ih => exact (Yf_step hv hJ hMK hs hn t).trans ih

theorem Zf_sum_le {pk : Rule n} (hv : pk.Valid) {j0 : Fin n} (hJ : RuleJ pk j0) {M K m : ℕ}
    (hMK : K ≤ M) (hM1 : 1 ≤ M) {η : ℝ} (hη1 : η < 1)
    (hm : (m:ℝ) ≤ η * n * ((M:ℝ) + 1 - K)) (hn : 0 < n) (hK : 0 < K) :
    ∀ t ≤ m, ∑ p, Zf pk j0 M K ((1 + 1 / (2 * (M:ℝ))) / (2 * n * (1 - η))) t p ≤
      Fintype.card (Profile n) * Real.exp (-(1 / (2 * (n:ℝ))) * pot (gM n M) n) := by
  intro t
  induction t with
  | zero =>
    intro _
    have : ∀ p : Profile n, Zf pk j0 M K ((1 + 1 / (2 * (M:ℝ))) / (2 * n * (1 - η))) 0 p =
        Real.exp (-(1 / (2 * (n:ℝ))) * pot (gM n M) n) := by
      intro p; simp [Zf, run_zero, Aset_zero, Uc_zero, hK]
    rw [Finset.sum_congr rfl (fun p _ => this p), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  | succ t ih =>
    intro ht
    exact (Zf_step hv hJ hMK hM1 hη1 hm hn (by omega : t < m)).trans (ih (by omega))

/-- The recipient keeps the best proposer among all who proposed to her. -/
theorem rank_min (p : Profile n) (j0 : Fin n) :
    (partner p).symm j0 ∈ Aset p (cstar p) j0 ∧
    ∀ i ∈ Aset p (cstar p) j0, p.2 j0 ((partner p).symm j0) ≤ p.2 j0 i := by
  constructor
  · rw [mem_Aset]; simp only [cstar, Equiv.apply_symm_apply]; omega
  · intro i hi
    rw [mem_Aset] at hi; simp only [cstar] at hi
    rcases Nat.lt_or_ge ((p.1 i j0 : Fin n) : ℕ) ((p.1 i (partner p i) : Fin n) : ℕ) with h | h
    · have hs := (partner_po p).1 i j0
      by_contra hc; push Not at hc
      exact hs ⟨h, hc⟩
    · have heq : p.1 i j0 = p.1 i (partner p i) := Fin.ext (by omega)
      have := (p.1 i).injective heq
      have hi0 : (partner p).symm j0 = i := by rw [this]; simp
      rw [hi0]

theorem run_le_cstar {pk : Rule n} (hv : pk.Valid) (p : Profile n) (t : ℕ) :
    run pk p t ≤ cstar p := by
  rw [← run_final' hv p (le_max_right t (n*n))]
  exact run_mono pk p (le_max_left _ _)

/-- Few profiles give few proposals to a fixed recipient. -/
theorem kfinal_count (hn : 0 < n) (j0 : Fin n) {M K m : ℕ} (hMK : K ≤ M) (hM1 : 1 ≤ M)
    (hMn : M ≤ n) (hK : 0 < K) {η : ℝ} (hη1 : η < 1)
    (hm : (m:ℝ) ≤ η * n * ((M:ℝ) + 1 - K)) {s : ℝ} (hs : 0 ≤ s) :
    ∑ p : Profile n, (if (Aset p (cstar p) j0).card < K then (1:ℝ) else 0) ≤
      Fintype.card (Profile n) * (Real.exp (s * K - (1 - Real.exp (-s)) / n * m) +
        Real.exp ((1 + 1 / (2 * (M:ℝ))) / (2 * n * (1 - η)) * m -
          1 / (2 * (n:ℝ)) * pot (gM n M) n)) := by
  set pk := pkJ hn j0 with hpk
  have hv : pk.Valid := pkJ_valid hn j0
  have hJ : RuleJ pk j0 := pkJ_rule hn j0
  set c2 := (1 - Real.exp (-s)) / n with hc2
  set c1 := (1 + 1 / (2 * (M:ℝ))) / (2 * n * (1 - η)) with hc1
  set θ := 1 / (2 * (n:ℝ)) with hθ
  have hpt : ∀ p : Profile n, (if (Aset p (cstar p) j0).card < K then (1:ℝ) else 0) ≤
      Yf pk j0 M K s c2 m p * Real.exp (s * K - c2 * m) +
        Zf pk j0 M K c1 m p * Real.exp (c1 * m) := by
    intro p
    have hY := Yf_nonneg pk j0 M K s c2 m p
    have hZ := Zf_nonneg pk j0 M K c1 m p
    split_ifs with hk
    · have hkm := kk_mono p (run_le_cstar hv p m) j0
      by_cases hU : M ≤ Uc p (run pk p m)
      · have hYv : Yf pk j0 M K s c2 m p =
            Real.exp (-s * (Aset p (run pk p m) j0).card + c2 * m) := by
          unfold Yf; rw [if_pos ⟨hU, by omega⟩]
        have : 1 ≤ Yf pk j0 M K s c2 m p * Real.exp (s * K - c2 * m) := by
          rw [hYv, ← Real.exp_add]
          apply Real.one_le_exp
          have : ((Aset p (run pk p m) j0).card : ℝ) ≤ K := by exact_mod_cast (by omega : _ ≤ K)
          nlinarith
        have := mul_nonneg hZ (Real.exp_pos (c1 * m)).le
        linarith
      · push Not at hU
        have hZv : Zf pk j0 M K c1 m p = Real.exp (-c1 * m) := by
          unfold Zf; rw [if_pos (by omega), pot_gM_zero hU]; congr 1; ring
        have : Zf pk j0 M K c1 m p * Real.exp (c1 * m) = 1 := by
          rw [hZv, ← Real.exp_add]; simp
        have := mul_nonneg hY (Real.exp_pos (s * K - c2 * m)).le
        linarith
    · have := mul_nonneg hY (Real.exp_pos (s * K - c2 * m)).le
      have := mul_nonneg hZ (Real.exp_pos (c1 * m)).le
      linarith
  have hYs := Yf_sum_le hv hJ hMK hMn hK hs hn m
  have hZs := Zf_sum_le hv hJ hMK hM1 hη1 hm hn hK m le_rfl
  rw [← hc2] at hYs; rw [← hc1] at hZs
  calc ∑ p : Profile n, (if (Aset p (cstar p) j0).card < K then (1:ℝ) else 0)
      ≤ ∑ p : Profile n, (Yf pk j0 M K s c2 m p * Real.exp (s * K - c2 * m) +
          Zf pk j0 M K c1 m p * Real.exp (c1 * m)) := Finset.sum_le_sum (fun p _ => hpt p)
    _ = (∑ p, Yf pk j0 M K s c2 m p) * Real.exp (s * K - c2 * m) +
          (∑ p, Zf pk j0 M K c1 m p) * Real.exp (c1 * m) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    _ ≤ Fintype.card (Profile n) * Real.exp (s * K - c2 * m) +
          Fintype.card (Profile n) * Real.exp (-θ * pot (gM n M) n) * Real.exp (c1 * m) := by
        gcongr
    _ = _ := by
        rw [mul_assoc, ← Real.exp_add, ← mul_add]
        congr 2
        ring_nf

theorem one_sub_pow_le_exp {a : ℝ} (ha1 : a ≤ 1) (K : ℕ) :
    (1 - a) ^ K ≤ Real.exp (-(K * a)) := by
  have h := Real.add_one_le_exp (-a)
  calc (1 - a) ^ K ≤ Real.exp (-a) ^ K := pow_le_pow_left₀ (by linarith) (by linarith) K
    _ = Real.exp (-(K * a)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem geom_exp_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ x ∈ range N, Real.exp (-a) ^ x ≤ 1 + 1 / a := by
  have h1 : Real.exp (-a) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have h0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) h0 h1
  rw [← Finset.range_eq_Ico, pow_zero] at hg
  refine hg.trans ?_
  have he : Real.exp (-a) * (1 + a) ≤ 1 := by
    have := Real.add_one_le_exp a
    have e : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-a)]
  rw [div_le_iff₀ (by linarith)]
  have : (1 + 1 / a) * (1 - Real.exp (-a)) = (1 + a) / a * (1 - Real.exp (-a)) := by
    field_simp; ring
  rw [this, div_mul_eq_mul_div, le_div_iff₀ ha]
  nlinarith

/-- Expected recipient rank of a fixed recipient. -/
theorem rank_sum_le (hn : 0 < n) (j0 : Fin n) (K : ℕ) (hK : 0 < K) (B : ℝ)
    (hB : ∑ p : Profile n, (if (Aset p (cstar p) j0).card < K then (1:ℝ) else 0) ≤ B) :
    ∑ p : Profile n, ((((p.2 j0 ((partner p).symm j0) : Fin n) : ℕ) : ℝ) + 1) ≤
      Fintype.card (Profile n) * (1 + n / K) + n * B := by
  set pk := pkMin hn with hpk
  have hv : pk.Valid := pkMin_valid hn
  set P := Fintype.card (Profile n) with hP
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  set S : Profile n → ℕ := fun p => ((p.2 j0 ((partner p).symm j0) : Fin n) : ℕ) with hS
  have hSlt : ∀ p, S p < n := fun p => (p.2 j0 ((partner p).symm j0)).isLt
  -- layer cake
  have hlay : ∀ p : Profile n, ((S p : ℝ) + 1) =
      ∑ x ∈ range n, (if x ≤ S p then (1:ℝ) else 0) := by
    intro p
    rw [Finset.sum_boole]
    have : (range n).filter (fun x => x ≤ S p) = range (S p + 1) := by
      ext x; simp only [mem_filter, mem_range]; have := hSlt p; omega
    rw [this, card_range]; push_cast; ring
  have hx : ∀ x ∈ range n, ∑ p : Profile n, (if x ≤ S p then (1:ℝ) else 0) ≤
      B + P * Real.exp (-(K / (n:ℝ))) ^ x := by
    intro x hxr
    rw [mem_range] at hxr
    set ρ : ℝ := (n:ℝ) / (n - x) with hρ
    have hnx : (0:ℝ) < (n:ℝ) - x := by
      have : (x:ℝ) < n := by exact_mod_cast hxr
      linarith
    have hρ1 : 1 ≤ ρ := by
      rw [hρ, le_div_iff₀ hnx]; have : (0:ℝ) ≤ x := Nat.cast_nonneg x; linarith
    have hρinv : ρ⁻¹ = 1 - x / n := by
      rw [hρ, inv_div]; field_simp
    have hpt : ∀ p : Profile n, (if x ≤ S p then (1:ℝ) else 0) ≤
        (if (Aset p (cstar p) j0).card < K then (1:ℝ) else 0) +
          Wf pk j0 x ρ (n*n) p * (1 - x / n) ^ K := by
      intro p
      have hW0 : 0 ≤ Wf pk j0 x ρ (n*n) p := by
        unfold Wf; positivity
      have hq0 : 0 ≤ (1 - (x:ℝ) / n) := by
        rw [sub_nonneg, div_le_one hnr]; exact_mod_cast hxr.le
      split_ifs with h1 h2
      · have := mul_nonneg hW0 (pow_nonneg hq0 K); linarith
      · push Not at h2
        have hall : ∀ i ∈ Aset p (run pk p (n*n)) j0, x ≤ ((p.2 j0 i : Fin n) : ℕ) := by
          intro i hi
          rw [run_final hv] at hi
          have := (rank_min p j0).2 i hi
          have h' : ((p.2 j0 ((partner p).symm j0) : Fin n) : ℕ) ≤ ((p.2 j0 i : Fin n) : ℕ) := this
          exact le_trans h1 h'
        have hWv : Wf pk j0 x ρ (n*n) p = ρ ^ (Aset p (cstar p) j0).card := by
          unfold Wf; rw [if_pos hall, one_mul, run_final hv]
        rw [hWv]
        have : ρ ^ K ≤ ρ ^ (Aset p (cstar p) j0).card := pow_le_pow_right₀ hρ1 h2
        have e : ρ ^ K * (1 - x / n) ^ K = 1 := by
          rw [← hρinv, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
        have := mul_le_mul_of_nonneg_right this (pow_nonneg hq0 K)
        linarith
      · have := mul_nonneg hW0 (pow_nonneg hq0 K); linarith
      · have := mul_nonneg hW0 (pow_nonneg hq0 K); linarith
    calc ∑ p : Profile n, (if x ≤ S p then (1:ℝ) else 0)
        ≤ ∑ p : Profile n, ((if (Aset p (cstar p) j0).card < K then (1:ℝ) else 0) +
          Wf pk j0 x ρ (n*n) p * (1 - x / n) ^ K) := Finset.sum_le_sum (fun p _ => hpt p)
      _ = (∑ p : Profile n, (if (Aset p (cstar p) j0).card < K then (1:ℝ) else 0)) +
          (∑ p, Wf pk j0 x ρ (n*n) p) * (1 - x / n) ^ K := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ B + P * Real.exp (-(K / (n:ℝ))) ^ x := by
          have hq0 : 0 ≤ (1 - (x:ℝ) / n) := by
            rw [sub_nonneg, div_le_one hnr]; exact_mod_cast hxr.le
          have hq1 : (1 - (x:ℝ) / n) ^ K ≤ Real.exp (-(K / (n:ℝ))) ^ x := by
            refine (one_sub_pow_le_exp (by linarith) K).trans (le_of_eq ?_)
            rw [← Real.exp_nat_mul]; congr 1; ring
          have hWs := Wf_sum_le hv j0 hxr (n*n)
          have := mul_le_mul hWs hq1 (pow_nonneg hq0 K) (Nat.cast_nonneg _)
          linarith
  calc ∑ p : Profile n, ((S p : ℝ) + 1)
      = ∑ x ∈ range n, ∑ p : Profile n, (if x ≤ S p then (1:ℝ) else 0) := by
        simp only [hlay]; exact Finset.sum_comm
    _ ≤ ∑ x ∈ range n, (B + P * Real.exp (-(K / (n:ℝ))) ^ x) := Finset.sum_le_sum hx
    _ = n * B + P * ∑ x ∈ range n, Real.exp (-(K / (n:ℝ))) ^ x := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]; simp
    _ ≤ n * B + P * (1 + 1 / (K / (n:ℝ))) := by
        gcongr; exact geom_exp_le (by positivity) n
    _ = P * (1 + n / K) + n * B := by rw [one_div_div]; ring

end FIN

section MASS

theorem count_lt_real (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ((univ.filter (fun s : Fin n => ((s.val + 1 : ℕ) : ℝ) < a)).card : ℝ) ≤ a := by
  have h : (univ.filter (fun s : Fin n => ((s.val + 1 : ℕ) : ℝ) < a)).card ≤ ⌊a⌋₊ := by
    have := Finset.card_le_card_of_injOn
      (s := univ.filter (fun s : Fin n => ((s.val + 1 : ℕ) : ℝ) < a)) (t := range ⌊a⌋₊)
      (fun s : Fin n => s.val) ?_ ?_
    · simpa using this
    · intro s hs
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs
      simp only [coe_range, Set.mem_Iio]
      have : s.val + 1 ≤ ⌊a⌋₊ := Nat.le_floor hs.le
      omega
    · intro x _ y _ h; exact Fin.ext h
  calc _ ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast h
    _ ≤ a := Nat.floor_le ha

theorem tri_nonneg (n : ℕ) (r s : Fin n) : 0 ≤ triangle n r s := le_max_left _ _

theorem tri_ge (n : ℕ) (r s : Fin n) :
    1 - (((r.val+1 : ℕ) : ℝ) / Real.log n + ((s.val+1 : ℕ) : ℝ) * Real.log n / n) / 4 ≤
      triangle n r s :=
  le_max_right _ _

theorem tri_le_row {n : ℕ} (hn : 0 < n) (hL : 0 < Real.log n) (r s : Fin n) :
    triangle n r s ≤ if ((s.val + 1 : ℕ) : ℝ) < 4 * n / Real.log n then 1 else 0 := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have ha : 0 ≤ ((r.val+1 : ℕ) : ℝ) / Real.log n := by positivity
  have hb : 0 ≤ ((s.val+1 : ℕ) : ℝ) * Real.log n / n := by positivity
  unfold triangle
  split_ifs with h
  · apply max_le (by norm_num); linarith
  · push Not at h
    apply max_le le_rfl
    have : 4 ≤ ((s.val+1 : ℕ) : ℝ) * Real.log n / n := by
      rw [le_div_iff₀ hnr]; rw [div_le_iff₀ hL] at h; linarith
    linarith

theorem tri_le_col {n : ℕ} (hn : 0 < n) (hL : 0 < Real.log n) (r s : Fin n) :
    triangle n r s ≤ if ((r.val + 1 : ℕ) : ℝ) < 4 * Real.log n then 1 else 0 := by
  have ha : 0 ≤ ((r.val+1 : ℕ) : ℝ) / Real.log n := by positivity
  have hb : 0 ≤ ((s.val+1 : ℕ) : ℝ) * Real.log n / n := by positivity
  unfold triangle
  split_ifs with h
  · apply max_le (by norm_num); linarith
  · push Not at h
    apply max_le le_rfl
    have : 4 ≤ ((r.val+1 : ℕ) : ℝ) / Real.log n := by
      rw [le_div_iff₀ hL]; linarith
    linarith

theorem tri_row_avg {n : ℕ} (hn : 0 < n) (hL : 0 < Real.log n) (r : Fin n) :
    avg (triangle n r) ≤ 4 / Real.log n := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  rw [avg_fin, div_le_iff₀ hnr]
  calc ∑ s, triangle n r s
      ≤ ∑ s : Fin n, (if ((s.val + 1 : ℕ) : ℝ) < 4 * n / Real.log n then (1:ℝ) else 0) :=
        Finset.sum_le_sum (fun s _ => tri_le_row hn hL r s)
    _ = ((univ.filter (fun s : Fin n => ((s.val + 1 : ℕ) : ℝ) < 4 * n / Real.log n)).card : ℝ) := by
        rw [Finset.sum_boole]
    _ ≤ 4 * n / Real.log n := count_lt_real n _ (by positivity)
    _ = 4 / Real.log n * n := by ring

theorem tri_col_avg {n : ℕ} (hn : 0 < n) (hL : 0 < Real.log n) (s : Fin n) :
    avg (fun i => triangle n i s) ≤ 4 * Real.log n / n := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  rw [avg_fin, div_le_div_iff_of_pos_right hnr]
  calc ∑ r, triangle n r s
      ≤ ∑ r : Fin n, (if ((r.val + 1 : ℕ) : ℝ) < 4 * Real.log n then (1:ℝ) else 0) :=
        Finset.sum_le_sum (fun r _ => tri_le_col hn hL r s)
    _ = ((univ.filter (fun r : Fin n => ((r.val + 1 : ℕ) : ℝ) < 4 * Real.log n)).card : ℝ) := by
        rw [Finset.sum_boole]
    _ ≤ 4 * Real.log n := count_lt_real n _ (by positivity)

theorem avg_nonneg' {α : Type*} [Fintype α] {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg (fun x _ => h x)) (Nat.cast_nonneg _)

theorem witness_ge (k : ℕ) (hL : 0 < Real.log ((k+2 : ℕ) : ℝ)) (x : TaggedState (k+2)) :
    1 - 4 / Real.log ((k+2:ℕ):ℝ) - 4 * Real.log ((k+2:ℕ):ℝ) / ((k+2:ℕ):ℝ)
      - (1 / (4 * Real.log ((k+2:ℕ):ℝ))) * (((x.2.1 x.1.1 x.1.2).val + 1 : ℕ) : ℝ)
      - (Real.log ((k+2:ℕ):ℝ) / (4 * ((k+2:ℕ):ℝ))) * (((x.2.2 x.1.2 x.1.1).val + 1 : ℕ) : ℝ)
      ≤ witness k x := by
  simp only [witness]
  have h1 := tri_ge (k+2) (x.2.1 x.1.1 x.1.2) (x.2.2 x.1.2 x.1.1)
  have h2 := tri_row_avg (n := k+2) (by omega) hL (x.2.1 x.1.1 x.1.2)
  have h3 := tri_col_avg (n := k+2) (by omega) hL (x.2.2 x.1.2 x.1.1)
  have h4 : 0 ≤ avg (fun i => avg (triangle (k+2) i)) :=
    avg_nonneg' (fun i => avg_nonneg' (fun s => tri_nonneg _ _ _))
  have e : (((x.2.1 x.1.1 x.1.2).val + 1 : ℕ) : ℝ) / Real.log ((k+2:ℕ):ℝ) +
      (((x.2.2 x.1.2 x.1.1).val + 1 : ℕ) : ℝ) * Real.log ((k+2:ℕ):ℝ) / ((k+2:ℕ):ℝ) =
      4 * ((1 / (4 * Real.log ((k+2:ℕ):ℝ))) * (((x.2.1 x.1.1 x.1.2).val + 1 : ℕ) : ℝ)
      + (Real.log ((k+2:ℕ):ℝ) / (4 * ((k+2:ℕ):ℝ))) * (((x.2.2 x.1.2 x.1.1).val + 1 : ℕ) : ℝ)) := by
    field_simp
  rw [e] at h1
  linarith

theorem mass_eq (k : ℕ) : mass k = (∑ p : Profile (k+2), ∑ i, witness k ((i, partner p i), p)) /
    (((k+2 : ℕ) : ℝ) * Fintype.card (Profile (k+2))) := by
  have hcard : Fintype.card (TaggedState (k+2)) =
      (k+2) * (k+2) * Fintype.card (Profile (k+2)) := by
    simp only [TaggedState, Fintype.card_prod, Fintype.card_fin]
  have hsum : ∑ x : TaggedState (k+2), tagged k x * witness k x =
      ∑ p : Profile (k+2), ∑ i, witness k ((i, partner p i), p) := by
    rw [sum_tagged]
    calc ∑ i, ∑ j, ∑ p : Profile (k+2), tagged k ((i, j), p) * witness k ((i, j), p)
        = ∑ i, ∑ p : Profile (k+2), ∑ j, tagged k ((i, j), p) * witness k ((i, j), p) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ p : Profile (k+2), ∑ i, ∑ j, tagged k ((i, j), p) * witness k ((i, j), p) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun i _ => ?_))
          simp only [tagged, matched, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_ite_eq]; simp
  have hP : (0:ℝ) < Fintype.card (Profile (k+2)) := by exact_mod_cast Fintype.card_pos
  simp only [mass, moment, avg, hsum, hcard]
  push_cast
  field_simp

theorem mass_ge (k : ℕ) (hL : 0 < Real.log ((k+2:ℕ):ℝ)) (K : ℕ) (hK : 0 < K) (ε : ℝ)
    (hε : ∀ j0 : Fin (k+2), ∑ p : Profile (k+2),
      (if (Aset p (cstar p) j0).card < K then (1:ℝ) else 0) ≤ Fintype.card (Profile (k+2)) * ε) :
    1 - 4 / Real.log ((k+2:ℕ):ℝ) - 4 * Real.log ((k+2:ℕ):ℝ) / ((k+2:ℕ):ℝ) -
      (harm (k+2) / Real.log ((k+2:ℕ):ℝ) + Real.log ((k+2:ℕ):ℝ) / ((k+2:ℕ):ℝ) +
        Real.log ((k+2:ℕ):ℝ) / K + Real.log ((k+2:ℕ):ℝ) * ε) / 4 ≤ mass k := by
  set n : ℕ := k+2 with hn
  set L := Real.log (n:ℝ) with hLdef
  set P : ℝ := ((Fintype.card (Profile n) : ℕ) : ℝ) with hPdef
  have hP : (0:ℝ) < P := by rw [hPdef]; exact_mod_cast Fintype.card_pos
  have hn0 : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  set c0 := 1 - 4 / L - 4 * L / n with hc0
  set α := 1 / (4 * L) with hα
  set β := L / (4 * (n:ℝ)) with hβ
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  -- pointwise
  have hpt : ∀ (p : Profile n) (i : Fin n),
      c0 - α * (cstar p i : ℝ) -
        β * ((((p.2 (partner p i) ((partner p).symm (partner p i)) : Fin n) : ℕ) : ℝ) + 1)
        ≤ witness k ((i, partner p i), p) := by
    intro p i
    have := witness_ge k hL ((i, partner p i), p)
    simp only [Equiv.symm_apply_apply]
    simp only at this
    have e1 : ((((p.1 i (partner p i)) : Fin n) : ℕ) + 1 : ℕ) = cstar p i := rfl
    have e2 : ((((p.2 (partner p i) i) : Fin n) : ℕ) + 1 : ℕ) =
        ((((p.2 (partner p i) i) : Fin n) : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e1, e2] at this
    rw [hc0, hα, hβ, hLdef]
    exact this
  -- sum of proposer ranks
  have hA : ∑ p : Profile n, ∑ i, (cstar p i : ℝ) ≤ P * (n * harm n) := sum_Qs_le hn0
  -- sum of recipient ranks
  have hB : ∑ p : Profile n, ∑ i,
      ((((p.2 (partner p i) ((partner p).symm (partner p i)) : Fin n) : ℕ) : ℝ) + 1) ≤
      n * (P * (1 + n / K) + n * (P * ε)) := by
    calc ∑ p : Profile n, ∑ i,
          ((((p.2 (partner p i) ((partner p).symm (partner p i)) : Fin n) : ℕ) : ℝ) + 1)
        = ∑ p : Profile n, ∑ j, ((((p.2 j ((partner p).symm j) : Fin n) : ℕ) : ℝ) + 1) :=
          Finset.sum_congr rfl (fun p _ => Equiv.sum_comp (partner p)
            (fun j => ((((p.2 j ((partner p).symm j) : Fin n) : ℕ) : ℝ) + 1)))
      _ = ∑ j, ∑ p : Profile n, ((((p.2 j ((partner p).symm j) : Fin n) : ℕ) : ℝ) + 1) :=
          Finset.sum_comm
      _ ≤ ∑ j : Fin n, (P * (1 + n / K) + n * (P * ε)) :=
          Finset.sum_le_sum (fun j _ => rank_sum_le hn0 j K hK _ (hε j))
      _ = n * (P * (1 + n / K) + n * (P * ε)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hT : (n * P) * c0 - α * (P * (n * harm n)) - β * (n * (P * (1 + n / K) + n * (P * ε))) ≤
      ∑ p : Profile n, ∑ i, witness k ((i, partner p i), p) := by
    calc (n * P) * c0 - α * (P * (n * harm n)) - β * (n * (P * (1 + n / K) + n * (P * ε)))
        ≤ (n * P) * c0 - α * ∑ p : Profile n, ∑ i, (cstar p i : ℝ) -
            β * ∑ p : Profile n, ∑ i,
              ((((p.2 (partner p i) ((partner p).symm (partner p i)) : Fin n) : ℕ) : ℝ) + 1) := by
          have := mul_le_mul_of_nonneg_left hA hα0
          have := mul_le_mul_of_nonneg_left hB hβ0
          linarith
      _ = ∑ p : Profile n, ∑ i, (c0 - α * (cstar p i : ℝ) -
            β * ((((p.2 (partner p i) ((partner p).symm (partner p i)) : Fin n) : ℕ) : ℝ) + 1)) := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, hPdef]
          ring
      _ ≤ _ := Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun i _ => hpt p i))
  rw [mass_eq]
  rw [le_div_iff₀ (by positivity)]
  have e : (n * P) * c0 - α * (P * (n * harm n)) - β * (n * (P * (1 + n / K) + n * (P * ε))) =
      (1 - 4 / L - 4 * L / n - (harm n / L + L / n + L / K + L * ε) / 4) * (n * P) := by
    rw [hc0, hα, hβ]; field_simp; ring
  rw [e] at hT
  exact hT

end MASS

section ASYM

theorem exp_ge_sq_half {x : ℝ} (hx : 0 ≤ x) : x^2/2 ≤ Real.exp x := by
  have := Real.pow_div_factorial_le_exp x hx 2
  simpa [Nat.factorial] using this

theorem exp_ge_cube {x : ℝ} (hx : 0 ≤ x) : x^3/6 ≤ Real.exp x := by
  have := Real.pow_div_factorial_le_exp x hx 3
  simpa [Nat.factorial] using this

theorem mul_exp_neg_le {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    x * Real.exp (-(a*x)) ≤ 2 / (a^2 * x) := by
  have h := exp_ge_sq_half (le_of_lt (mul_pos ha hx))
  have hE := Real.exp_pos (a*x)
  have e : Real.exp (-(a*x)) = 1 / Real.exp (a*x) := by rw [Real.exp_neg, one_div]
  rw [e, mul_one_div, div_le_div_iff₀ hE (by positivity)]
  have : (a*x)^2 = x*(a^2*x) := by ring
  nlinarith

theorem sqrt_le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y^2) : Real.sqrt x ≤ y := by
  rw [Real.sqrt_le_left hy] ; exact h

theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at h1
  linarith

theorem n_ge_cube (k : ℕ) : (Real.log ((k+2:ℕ):ℝ))^3 / 6 ≤ ((k+2:ℕ):ℝ) := by
  have hnr : (0:ℝ) < ((k+2:ℕ):ℝ) := by positivity
  have hL : 0 ≤ Real.log ((k+2:ℕ):ℝ) := Real.log_nonneg (by norm_cast; omega)
  have := exp_ge_cube hL
  rwa [Real.exp_log hnr] at this

theorem log_tendsto : Tendsto (fun k : ℕ => Real.log ((k+2 : ℕ) : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))

theorem inv_log_tendsto (C : ℝ) :
    Tendsto (fun k : ℕ => C / Real.log ((k+2 : ℕ) : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop log_tendsto

theorem one_sub_exp_neg_ge {s : ℝ} (hs : 0 ≤ s) : s / (1 + s) ≤ 1 - Real.exp (-s) := by
  have he : Real.exp (-s) * (1 + s) ≤ 1 := by
    have := Real.add_one_le_exp s
    have e : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-s)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem E1_bound {d L nr mr Kr : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1/4) (hL0 : 0 < L) (hn1 : 1 ≤ nr)
    (hK2 : Kr ≤ (1 - 2*d) * L + 1) (hm2 : (1 - d) * nr * L - 1 ≤ mr) :
    d/2 * Kr - (1 - Real.exp (-(d/2))) / nr * mr ≤ -(d^2/5) * L + 2 := by
  have hnr : 0 < nr := by linarith
  set q := 1 - Real.exp (-(d/2)) with hq
  have hq1 : (d/2) / (1 + d/2) ≤ q := one_sub_exp_neg_ge (by positivity)
  have hq2 : q ≤ 1 := by have := Real.exp_pos (-(d/2)); linarith
  have hd3 : 0 ≤ d^3 := by positivity
  have ht : d/2 - d^2/4 ≤ (d/2) / (1 + d/2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hqd : d/2 - d^2/4 ≤ q := le_trans ht hq1
  have hdd : d^2 ≤ d/4 := by
    have := mul_le_mul_of_nonneg_left hd1 hd0.le
    linarith
  have hq0 : 0 ≤ q := by linarith
  have p4 : q * (1 - d) * L - 1 ≤ q / nr * mr := by
    have a1 : q / nr * ((1 - d) * nr * L - 1) ≤ q / nr * mr :=
      mul_le_mul_of_nonneg_left hm2 (div_nonneg hq0 hnr.le)
    have a2 : q / nr * ((1 - d) * nr * L - 1) = q * (1 - d) * L - q / nr := by
      field_simp
    have a3 : q / nr ≤ 1 := by rw [div_le_one hnr]; linarith
    linarith
  have p3 : d/2 * Kr ≤ d/2 * ((1 - 2*d) * L + 1) :=
    mul_le_mul_of_nonneg_left hK2 (by positivity)
  have p1 : (d/2 - d^2/4) * ((1 - d) * L) ≤ q * ((1 - d) * L) :=
    mul_le_mul_of_nonneg_right hqd (mul_nonneg (by linarith) hL0.le)
  have p5 : 0 ≤ (d^2/20 + d^3/4) * L := by positivity
  linarith

theorem c1m_bound {d L nr mr x η : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1/4) (hL0 : 0 < L)
    (hnr : 0 < nr) (hx0 : 0 ≤ x) (hxd : x ≤ d/8) (hηd : η ≤ d/8)
    (hm1 : mr ≤ (1 - d) * nr * L) :
    (1 + x) / (2 * nr * (1 - η)) * mr ≤ (1 - d/2) * L / 2 := by
  have h1η : 0 < 1 - η := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have b1 : (1 + x) * mr ≤ (1 + x) * ((1 - d) * nr * L) :=
    mul_le_mul_of_nonneg_left hm1 (by linarith)
  have c1 : x * (1 - d) ≤ d/8 * (1 - d) := mul_le_mul_of_nonneg_right hxd (by linarith)
  have c2 : (1 - d/2) * η ≤ (1 - d/2) * (d/8) := mul_le_mul_of_nonneg_left hηd (by linarith)
  have hdd : d^2 ≤ d/4 := by
    have := mul_le_mul_of_nonneg_left hd1 hd0.le
    linarith
  have hsq := sq_nonneg d
  have b2 : (1 + x) * (1 - d) ≤ (1 - d/2) * (1 - η) := by nlinarith
  have b3 := mul_le_mul_of_nonneg_right b2 (show (0:ℝ) ≤ nr * L by positivity)
  linarith

/-- The quantitative lower bound on the mass. -/
theorem mass_lower (d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1/4) (k : ℕ)
    (hL7 : 7 ≤ Real.log ((k+2:ℕ):ℝ))
    (hLd : 1 + 16 / d ≤ Real.log ((k+2:ℕ):ℝ))
    (hLs : 512 / d^2 ≤ Real.log ((k+2:ℕ):ℝ)) :
    1/2 - d - (10 + Real.exp 2 * 50 / d^4 + Real.exp 1 * 128 / d^2) /
      Real.log ((k+2:ℕ):ℝ) ≤ mass k := by
  have hcube := n_ge_cube k
  set n : ℕ := k+2 with hn
  set L := Real.log (n:ℝ) with hLdef
  have hn0 : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hL0 : 0 < L := by linarith
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hdL : 0 ≤ d * L := by positivity
  have f7 : 7 * L ≤ L * L := mul_le_mul_of_nonneg_right hL7 hL0.le
  have f7' : 7 * L^2 ≤ L * L^2 := mul_le_mul_of_nonneg_right hL7 (sq_nonneg L)
  have hL2 : L + 2 ≤ L^2 := by nlinarith
  have hL49 : 49 ≤ L^2 := by nlinarith
  -- parameters
  set K : ℕ := ⌈(1 - 2*d) * L⌉₊ with hK
  set M : ℕ := ⌈L^2⌉₊ with hM
  set m : ℕ := ⌊(1 - d) * n * L⌋₊ with hm
  set s : ℝ := d / 2 with hs
  have h12d : 1/2 ≤ 1 - 2*d := by linarith
  have hhalf : 1/2 * L ≤ (1 - 2*d) * L := mul_le_mul_of_nonneg_right h12d hL0.le
  have hK1 : (1 - 2*d) * L ≤ K := Nat.le_ceil _
  have hK2 : (K:ℝ) < (1 - 2*d) * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hKr : (0:ℝ) < K := by linarith
  have hKpos : 0 < K := by exact_mod_cast hKr
  have hM1' : L^2 ≤ M := Nat.le_ceil _
  have hM2 : (M:ℝ) < L^2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm1 : (m:ℝ) ≤ (1 - d) * n * L := Nat.floor_le (by
    have : 0 ≤ 1 - d := by linarith
    positivity)
  have hm2 : (1 - d) * n * L - 1 < m := Nat.sub_one_lt_floor _
  have hMK : K ≤ M := by
    have : (K:ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hM1 : 1 ≤ M := by
    have : (1:ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hMn : M ≤ n := by
    have : (M:ℝ) ≤ n := by linarith
    exact_mod_cast this
  set D : ℝ := (M:ℝ) + 1 - K with hD
  have hD1 : L^2 - L ≤ D := by rw [hD]; linarith
  have hDpos : 0 < D := by linarith
  set η : ℝ := m / (n * D) with hη
  have hnD : (n:ℝ) * D ≠ 0 := by positivity
  have hmη : (m:ℝ) ≤ η * n * D := by
    rw [hη, mul_assoc, div_mul_cancel₀ _ hnD]
  have hη0 : 0 ≤ η := by positivity
  have hηd : η ≤ d / 8 := by
    rw [hη, div_le_iff₀ (by positivity)]
    have a3' : 8 / d ≤ 16 / d := div_le_div_of_nonneg_right (by norm_num) hd0.le
    have a3 : 8 / d ≤ L - 1 := by linarith
    have a4 : 8 ≤ d * (L - 1) := by
      rw [div_le_iff₀ hd0] at a3; linarith
    have f1 : (n * L) * 8 ≤ (n * L) * (d * (L - 1)) :=
      mul_le_mul_of_nonneg_left a4 (by positivity)
    have f2 : d / 8 * (n * (L^2 - L)) ≤ d / 8 * (n * D) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD1 hnr.le) (by positivity)
    have f3 : 0 ≤ d * n * L := by positivity
    linarith
  have hη1 : η < 1 := by linarith
  have hs0 : 0 ≤ s := by positivity
  -- the bad-event bound
  set c2 := (1 - Real.exp (-s)) / n with hc2
  set c1 := (1 + 1 / (2 * (M:ℝ))) / (2 * n * (1 - η)) with hc1
  set θ := 1 / (2 * (n:ℝ)) with hθ
  set ε := Real.exp (s * K - c2 * m) + Real.exp (c1 * m - θ * pot (gM n M) n) with hε
  have hcount : ∀ j0 : Fin n, ∑ p : Profile n,
      (if (Aset p (cstar p) j0).card < K then (1:ℝ) else 0) ≤ Fintype.card (Profile n) * ε := by
    intro j0
    exact kfinal_count hn0 j0 hMK hM1 hMn hKpos hη1 hmη hs0
  have hmass : 1 - 4 / L - 4 * L / n - (harm n / L + L / n + L / K + L * ε) / 4 ≤ mass k :=
    mass_ge k hL0 K hKpos ε hcount
  -- exponent one
  have hE1 : s * K - c2 * m ≤ -(d^2/5) * L + 2 := E1_bound hd0 hd1 hL0 hn1 hK2.le hm2.le
  -- exponent two
  have hE2 : c1 * m - θ * pot (gM n M) n ≤ -(d/8) * L + 1 := by
    have hpot := pot_gM_ge (n := n) M n
    have hθpot : (harm n - harm M) / 2 ≤ θ * pot (gM n M) n := by
      rw [hθ, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      linarith
    have hhn : L ≤ harm n := by
      have := harm_ge n
      have : L ≤ Real.log ((n:ℝ) + 1) := Real.log_le_log hnr (by linarith)
      linarith
    have hhM : harm M ≤ 1 + 4 * Real.sqrt (L + 1) := by
      have h1 := harm_le M
      have hMpos : (0:ℝ) < M := by exact_mod_cast hM1
      have h2 : Real.log M ≤ 2 * Real.log (L + 1) := by
        have : (M:ℝ) ≤ (L + 1)^2 := by linarith
        have := Real.log_le_log hMpos this
        rw [Real.log_pow] at this; push_cast at this; linarith
      have h3 := log_le_two_sqrt (show 0 < L + 1 by linarith)
      linarith
    have hsq : 2 * Real.sqrt (L + 1) ≤ d * L / 8 := by
      have hy : 0 ≤ d * L / 16 := by positivity
      have : Real.sqrt (L + 1) ≤ d * L / 16 := by
        apply sqrt_le_of_sq hy
        have a1 : 512 ≤ d^2 * L := by
          rw [div_le_iff₀ (by positivity)] at hLs; linarith
        have a2 : L * 512 ≤ L * (d^2 * L) := mul_le_mul_of_nonneg_left a1 hL0.le
        have e : (d * L / 16)^2 = L * (d^2 * L) / 256 := by ring
        rw [e]
        linarith
      linarith
    have hc1m : c1 * m ≤ (1 - d/2) * L / 2 := by
      have hx0 : 0 ≤ 1 / (2 * (M:ℝ)) := by positivity
      have hxd : 1 / (2 * (M:ℝ)) ≤ d / 8 := by
        rw [div_le_iff₀ (by positivity)]
        have a3 : 16 / d ≤ L := by linarith
        have a4 : 16 ≤ d * L := by rw [div_le_iff₀ hd0] at a3; linarith
        have a5 : d * L ≤ d * M := mul_le_mul_of_nonneg_left (by linarith) hd0.le
        linarith
      exact c1m_bound hd0 hd1 hL0 hnr hx0 hxd hηd hm1
    linarith
  -- assemble
  have hB1 : harm n / L ≤ 1 + 1 / L := by
    rw [div_le_iff₀ hL0, add_mul, one_div_mul_cancel hL0.ne']
    have := harm_le n; linarith
  have hB2 : L / n ≤ 1 / L := by
    rw [div_le_div_iff₀ hnr hL0]; linarith
  have hB3 : L / K ≤ 1 + 4 * d := by
    rw [div_le_iff₀ hKr]
    have g1 : (1 + 4*d) * ((1 - 2*d) * L) ≤ (1 + 4*d) * K :=
      mul_le_mul_of_nonneg_left hK1 (by linarith)
    have hdd : d^2 ≤ d/4 := by
      have := mul_le_mul_of_nonneg_left hd1 hd0.le
      linarith
    have g2 : 0 ≤ (2*d - 8*d^2) * L := mul_nonneg (by linarith) hL0.le
    linarith
  have hB4 : L * ε ≤ Real.exp 2 * 50 / d^4 / L + Real.exp 1 * 128 / d^2 / L := by
    have e1 : L * Real.exp (s * K - c2 * m) ≤ Real.exp 2 * (2 / ((d^2/5)^2 * L)) := by
      have : Real.exp (s * K - c2 * m) ≤ Real.exp 2 * Real.exp (-((d^2/5) * L)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
      have h2 := mul_exp_neg_le (show 0 < d^2/5 by positivity) hL0
      calc L * Real.exp (s * K - c2 * m) ≤ L * (Real.exp 2 * Real.exp (-((d^2/5) * L))) :=
            mul_le_mul_of_nonneg_left this hL0.le
        _ = Real.exp 2 * (L * Real.exp (-((d^2/5) * L))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    have e2 : L * Real.exp (c1 * m - θ * pot (gM n M) n) ≤ Real.exp 1 * (2 / ((d/8)^2 * L)) := by
      have : Real.exp (c1 * m - θ * pot (gM n M) n) ≤ Real.exp 1 * Real.exp (-((d/8) * L)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
      have h2 := mul_exp_neg_le (show 0 < d/8 by positivity) hL0
      calc L * Real.exp (c1 * m - θ * pot (gM n M) n)
          ≤ L * (Real.exp 1 * Real.exp (-((d/8) * L))) :=
            mul_le_mul_of_nonneg_left this hL0.le
        _ = Real.exp 1 * (L * Real.exp (-((d/8) * L))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    have f1 : Real.exp 2 * (2 / ((d^2/5)^2 * L)) = Real.exp 2 * 50 / d^4 / L := by
      field_simp; ring
    have f2 : Real.exp 1 * (2 / ((d/8)^2 * L)) = Real.exp 1 * 128 / d^2 / L := by
      field_simp; ring
    rw [hε, mul_add]
    linarith
  have h4n : 4 * L / n ≤ 4 / L := by
    have e1 : 4 * L / n = 4 * (L / n) := by ring
    have e2 : 4 / L = 4 * (1 / L) := by ring
    rw [e1, e2]; linarith
  have hfin : (10 + Real.exp 2 * 50 / d^4 + Real.exp 1 * 128 / d^2) / L =
      10 * (1 / L) + Real.exp 2 * 50 / d^4 / L + Real.exp 1 * 128 / d^2 / L := by ring
  have hfour : 4 / L = 4 * (1 / L) := by ring
  have hA0 : 0 ≤ Real.exp 2 * 50 / d^4 / L := by positivity
  have hB0 : 0 ≤ Real.exp 1 * 128 / d^2 / L := by positivity
  have hL1 : 0 ≤ 1 / L := by positivity
  rw [hfin]
  linarith

theorem Hmass_proof : ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, 1/2 - δ ≤ mass k := by
  intro δ hδ
  set d := min (δ/2) (1/4) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by norm_num)
  have hd1 : d ≤ 1/4 := min_le_right _ _
  have hd2 : d ≤ δ/2 := min_le_left _ _
  set C := 10 + Real.exp 2 * 50 / d^4 + Real.exp 1 * 128 / d^2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hev := (inv_log_tendsto C)
  filter_upwards [log_tendsto.eventually_ge_atTop 7, log_tendsto.eventually_ge_atTop (1 + 16/d),
    log_tendsto.eventually_ge_atTop (512 / d^2),
    (tendsto_order.1 hev).2 (δ/2) (by linarith)] with k h1 h2 h3 h4
  have := mass_lower d hd0 hd1 k h1 h2 h3
  linarith

theorem chg_nonneg (n : ℕ) (hn : 2 ≤ n) : 0 ≤ chg n := by
  unfold chg
  apply div_nonneg
  · exact Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun m _ => by split_ifs <;> norm_num))
  · exact mul_nonneg (moveCount_pos hn).le (Nat.cast_nonneg _)

theorem tail_nonneg (n K : ℕ) : 0 ≤ tail n K := by
  unfold tail
  apply div_nonneg
  · exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun p _ => by split_ifs <;> norm_num))
  · positivity

theorem Hchg_proof : Tendsto (fun k => chg (k+2)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (inv_log_tendsto 48)
    (Eventually.of_forall (fun k => chg_nonneg (k+2) (by omega))) ?_
  filter_upwards [log_tendsto.eventually_ge_atTop 1] with k hk
  have hcube := n_ge_cube k
  set n : ℕ := k+2 with hn
  set L := Real.log (n:ℝ) with hLdef
  have hL0 : 0 < L := by linarith
  have h2 : (2:ℝ) ≤ n := by rw [hn]; push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have h1 := chg_le (n := n) (by omega)
  have h3 := harm_le n
  have hn1 : (0:ℝ) < (n:ℝ) - 1 := by linarith
  refine h1.trans ?_
  rw [div_le_div_iff₀ hn1 hL0]
  have hL3 : L^3 ≤ 6 * n := by linarith
  have a1 : harm n * L ≤ (1 + L) * L := mul_le_mul_of_nonneg_right h3 hL0.le
  have a2 : (1 + L) * L ≤ 2 * L^2 := by nlinarith
  have a3 : L^2 ≤ L^3 := by nlinarith
  have a4 : (n:ℝ) ≤ 2 * ((n:ℝ) - 1) := by linarith
  nlinarith

noncomputable def Kt (k : ℕ) : ℕ := min (k+2) ⌈(Real.log ((k+2:ℕ):ℝ))^2⌉₊

theorem Kt_le (k : ℕ) : Kt k ≤ k+2 := min_le_left _ _

theorem Kt_eq (k : ℕ) (h : 7 ≤ Real.log ((k+2:ℕ):ℝ)) :
    Kt k = ⌈(Real.log ((k+2:ℕ):ℝ))^2⌉₊ := by
  apply min_eq_right
  have hcube := n_ge_cube k
  have h1 : (⌈(Real.log ((k+2:ℕ):ℝ))^2⌉₊ : ℝ) < (Real.log ((k+2:ℕ):ℝ))^2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have : (⌈(Real.log ((k+2:ℕ):ℝ))^2⌉₊ : ℝ) ≤ ((k+2:ℕ):ℝ) := by nlinarith
  exact_mod_cast this

theorem hK0_proof : Tendsto (fun k => (Kt k : ℝ) / ((k+2 : ℕ) : ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (inv_log_tendsto 12)
    (Eventually.of_forall (fun k => by positivity)) ?_
  filter_upwards [log_tendsto.eventually_ge_atTop 7] with k hk
  have hcube := n_ge_cube k
  rw [Kt_eq k hk]
  set L := Real.log ((k+2:ℕ):ℝ) with hLdef
  have hL0 : 0 < L := by linarith
  have hnr : (0:ℝ) < ((k+2:ℕ):ℝ) := by positivity
  have h1 : (⌈L^2⌉₊ : ℝ) < L^2 + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [div_le_div_iff₀ hnr hL0]
  nlinarith

theorem Htail_proof : Tendsto (fun k => tail (k+2) (Kt k)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (inv_log_tendsto 2)
    (Eventually.of_forall (fun k => tail_nonneg _ _)) ?_
  filter_upwards [log_tendsto.eventually_ge_atTop 7] with k hk
  have hKe := Kt_eq k hk
  set L := Real.log ((k+2:ℕ):ℝ) with hLdef
  have hL0 : 0 < L := by linarith
  have h1 : L^2 ≤ (⌈L^2⌉₊ : ℝ) := Nat.le_ceil _
  have hKr : (0:ℝ) < (Kt k : ℝ) := by rw [hKe]; nlinarith
  have hKp : 0 < Kt k := by exact_mod_cast hKr
  have h2 := tail_le (n := k+2) (by omega) hKp
  have h3 := harm_le (k+2)
  refine h2.trans ?_
  rw [div_le_div_iff₀ hKr hL0, hKe]
  have : harm (k+2) * L ≤ (1 + L) * L := mul_le_mul_of_nonneg_right h3 hL0.le
  nlinarith

theorem main_solved :
    (∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      3 / 16 * Real.exp (-(2*c)) - ε ≤ overlap (k+2) (ticks (k+2) c) ∧
      overlap (k+2) (ticks (k+2) c) ≤ Real.exp (-c) + ε) ∧
    (∀ t : ℕ → ℕ, Tendsto (fun k => (t k : ℝ) / relaxation (k+2)) atTop atTop →
      Tendsto (fun k => overlap (k+2) (t k)) atTop (𝓝 0)) :=
  main_of_static Hmass_proof Hchg_proof Kt Kt_le hK0_proof Htail_proof

end ASYM

end OMA.S_mo_373240

theorem OMA.solution : type_of% @OMA.S_mo_373240.main := OMA.S_mo_373240.main_solved
