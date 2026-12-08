import OMAStatements.S_mo_214368

namespace OMA.Mathieu
open OMA.S_mo_214368 Complex Filter Metric
open scoped Topology Real Interval

noncomputable abbrev gap (i : ℕ) : ℝ := cosineGap i
abbrev central (i : ℕ) (k : ℤ) : Prop := k = 0 ∨ k = -(i : ℤ)
noncomputable def diag (i : ℕ) (k : ℤ) : ℂ := -4 * (k : ℂ) * ((i : ℂ) + (k : ℂ))
def flip (i : ℕ) (k : ℤ) : ℤ := -(i : ℤ) - k

lemma gap_pos (i : ℕ) : 0 < gap i := by
  unfold gap cosineGap
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · have hi : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    linarith

lemma flip_central (i : ℕ) (k : ℤ) : central i (flip i k) ↔ central i k := by
  unfold central flip
  omega
lemma flip_succ (i : ℕ) (k : ℤ) : flip i k + 1 = flip i (k-1) := by unfold flip; ring
lemma flip_pred (i : ℕ) (k : ℤ) : flip i k - 1 = flip i (k+1) := by unfold flip; ring
@[simp] lemma diag_flip (i : ℕ) (k : ℤ) : diag i (flip i k) = diag i k := by
  simp [diag, flip]
  ring

lemma diag_norm (i : ℕ) (k : ℤ) : ‖diag i k‖ = 4 * |(k : ℝ)| * |(i : ℝ) + (k : ℝ)| := by
  rw [show diag i k = ((-4 * (k : ℝ) * ((i : ℝ) + (k : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
  norm_num

lemma gap_upper (i : ℕ) : gap i ≤ 4 * ((i : ℝ)+1) := by
  unfold gap cosineGap
  split_ifs with h0 h1
  · norm_num [h0]
  · norm_num [h1]
  · linarith

lemma gap_other (i : ℕ) (k : ℤ) (hk : ¬ central i k) :
    gap i ≤ ‖diag i k‖ ∧
    (¬ central i (k-1) → ¬ central i (k+1) → 5 * gap i / 4 ≤ ‖diag i k‖) ∧
    ((i = 1 ∧ ¬ central i (k-1) ∧ ¬ central i (k+1)) ∨ (i = 2 ∧ k ≠ -1) → 2 * gap i ≤ ‖diag i k‖) := by
  have hpos (l : ℤ) (h : 1 ≤ l) : 4 * ((i : ℝ) + 1) ≤ ‖diag i l‖ := by
    rw [diag_norm]
    have hl : (1 : ℝ) ≤ l := by exact_mod_cast h
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    rw [abs_of_nonneg (by linarith : 0 ≤ (l:ℝ)), abs_of_nonneg (by linarith : 0 ≤ (i:ℝ)+(l:ℝ))]
    nlinarith [mul_nonneg (show 0 ≤ (l:ℝ)-1 by linarith) (show 0 ≤ (i:ℝ)+(l:ℝ) by linarith)]
  have hpos2 (l : ℤ) (h : 2 ≤ l) : 8 * ((i : ℝ) + 2) ≤ ‖diag i l‖ := by
    rw [diag_norm]
    have hl : (2 : ℝ) ≤ l := by exact_mod_cast h
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    rw [abs_of_nonneg (by linarith : 0 ≤ (l:ℝ)), abs_of_nonneg (by linarith : 0 ≤ (i:ℝ)+(l:ℝ))]
    nlinarith [mul_nonneg (show 0 ≤ (l:ℝ)-2 by linarith) (show 0 ≤ (i:ℝ)+(l:ℝ) by linarith)]
  have hexterior (l : ℤ) (h : 1 ≤ l) :
      gap i ≤ ‖diag i l‖ ∧ (¬ central i (l-1) → 5 * gap i / 4 ≤ ‖diag i l‖) ∧
      ((i=1 ∧ ¬ central i (l-1)) ∨ i=2 → 2 * gap i ≤ ‖diag i l‖) := by
    refine ⟨(gap_upper i).trans (hpos l h), ?_, ?_⟩
    · intro hh
      have hl : 2 ≤ l := by unfold central at hh; omega
      linarith [gap_upper i, hpos2 l hl, Nat.cast_nonneg (α := ℝ) i]
    · rintro (⟨rfl, hh⟩ | rfl)
      · have hl : 2 ≤ l := by unfold central at hh; omega
        have hh' := hpos2 l hl
        norm_num [cosineGap] at hh' ⊢
        linarith
      · have hh' := hpos l h
        norm_num [cosineGap] at hh' ⊢
        linarith
  by_cases hp : 1 ≤ k
  · obtain ⟨a,b,c⟩ := hexterior k hp
    exact ⟨a, fun h _ => b h, fun h => c (h.elim (fun t => Or.inl ⟨t.1,t.2.1⟩) (fun t => Or.inr t.1))⟩
  by_cases hn : 1 ≤ flip i k
  · obtain ⟨a,b,c⟩ := hexterior (flip i k) hn
    rw [diag_flip] at a b c
    rw [flip_pred, flip_central] at b c
    exact ⟨a, fun _ h => b h, fun h => c (h.elim (fun t => Or.inl ⟨t.1,t.2.2⟩) (fun t => Or.inr t.1))⟩
  unfold flip at hn
  unfold central at hk
  have hi : 2 ≤ i := by omega
  have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  have hir : 1 ≤ (i : ℝ)+(k : ℝ) := by exact_mod_cast (show 1 ≤ (i:ℤ)+k by omega)
  have hg : gap i = 4 * ((i:ℝ)-1) := by simp [cosineGap, show i ≠ 0 by omega, show i ≠ 1 by omega]
  rw [diag_norm, hg, abs_of_nonpos (by linarith : (k:ℝ) ≤ 0), abs_of_nonneg (by linarith : 0 ≤ (i:ℝ)+(k:ℝ))]
  refine ⟨?_, fun hm hp' => ?_, ?_⟩
  · nlinarith [mul_nonneg (show 0 ≤ -(k:ℝ)-1 by linarith) (show 0 ≤ (i:ℝ)+(k:ℝ)-1 by linarith)]
  · unfold central at hm hp'
    have hkr2 : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
    have hir2 : 2 ≤ (i : ℝ)+(k : ℝ) := by exact_mod_cast (show 2 ≤ (i:ℤ)+k by omega)
    have hi4 : (4 : ℝ) ≤ i := by linarith
    nlinarith [mul_nonneg (show 0 ≤ -(k:ℝ)-2 by linarith) (show 0 ≤ (i:ℝ)+(k:ℝ)-2 by linarith)]
  · intro h
    omega

lemma diag_pos {i : ℕ} {k : ℤ} (hk : ¬central i k) : 0 < ‖diag i k‖ :=
  (gap_pos i).trans_le (gap_other i k hk).1

noncomputable def weight (i : ℕ) (k : ℤ) : ℝ :=
  if central i k then 1 else if i = 1 then 1 else if i = 2 then (if k = -1 then 3/4 else 1/4) else 1/2
noncomputable def sz (i : ℕ) : ℝ := if i = 1 then 2 else 1
noncomputable def ds (i : ℕ) : ℝ := if i = 1 then 1 else 2
noncomputable def wdiff (i : ℕ) (k : ℤ) : ℝ := if central i k then 0 else 1
noncomputable def seed (i : ℕ) (k : ℤ) : ℂ := if central i k then 1 else 0
noncomputable def neigh (u : ℤ → ℂ) (k : ℤ) : ℂ := u (k-1) + u (k+1)
noncomputable def step (i : ℕ) (q : ℂ) (u : ℤ → ℂ) (k : ℤ) : ℂ :=
  if central i k then 1 else q * ((neigh u k - neigh u 0 * u k) / diag i k)
def Good (i : ℕ) (u : ℤ → ℂ) : Prop :=
  (∀ k, central i k → u k = 1) ∧ (∀ k, ‖u k‖ ≤ weight i k)

lemma weight_bounds (i : ℕ) (k : ℤ) : 0 ≤ weight i k ∧ weight i k ≤ 1 := by
  unfold weight
  split_ifs <;> norm_num

lemma seed_good (i : ℕ) : Good i (seed i) := by
  refine ⟨fun k h => by simp [seed, h], fun k => ?_⟩
  by_cases h : central i k
  · simp [seed, weight, h]
  · simpa [seed, h] using (weight_bounds i k).1

lemma sz_bound (i : ℕ) : weight i (-1) + weight i 1 ≤ sz i := by
  have hr : ¬ central i 1 := by unfold central; omega
  have hl : central i (-1) ↔ i = 1 := by unfold central; omega
  by_cases h : i = 1
  · subst i
    norm_num [weight, sz, central]
  by_cases hh : i = 2
  · subst i
    norm_num [weight, sz, central]
  simp [weight, sz, hr, hl, h, hh]
  norm_num

lemma ds_bound (i : ℕ) : wdiff i (-1) + wdiff i 1 ≤ ds i := by
  have hr : ¬ central i 1 := by unfold central; omega
  have hl : central i (-1) ↔ i = 1 := by unfold central; omega
  by_cases h : i = 1
  · subst i
    norm_num [wdiff, ds, central]
  · norm_num [wdiff, hr, hl, h, ds]

lemma row_conditions (i : ℕ) (k : ℤ) (hk : ¬central i k) :
    ∃ a : ℝ, a * gap i ≤ ‖diag i k‖ ∧
      weight i (k-1) + weight i (k+1) + sz i * weight i k ≤ 4 * a * weight i k ∧
      wdiff i (k-1) + wdiff i (k+1) + sz i + ds i * weight i k ≤ 4 * a := by
  have hg := gap_other i k hk
  have two (hm : central i (k-1)) (hp : central i (k+1)) : i = 2 ∧ k = -1 := by
    unfold central at hm hp
    omega
  by_cases h1 : i = 1
  · subst i
    by_cases hm : central 1 (k-1) <;> by_cases hp : central 1 (k+1)
    · have := (two hm hp).1
      omega
    · exact ⟨1, by simpa using hg.1, by norm_num [weight, sz, ds, wdiff, hk, hm, hp]⟩
    · exact ⟨1, by simpa using hg.1, by norm_num [weight, sz, ds, wdiff, hk, hm, hp]⟩
    · exact ⟨2, hg.2.2 (Or.inl ⟨rfl, hm, hp⟩), by norm_num [weight, sz, ds, wdiff, hk, hm, hp]⟩
  by_cases h2 : i = 2
  · subst i
    by_cases hl : k = -1
    · subst k
      exact ⟨1, by simpa using hg.1, by norm_num [weight, sz, ds, wdiff, central]⟩
    · have hw : weight 2 k = 1/4 := by norm_num [weight, hk, hl]
      have hp := (weight_bounds 2 (k-1)).2
      have hm := (weight_bounds 2 (k+1)).2
      refine ⟨2, hg.2.2 (Or.inr ⟨rfl,hl⟩), ?_, ?_⟩
      · have h (l : ℤ) (hh : ¬central 2 l) : weight 2 l ≤ 3/4 := by
          by_cases hl' : l = -1
          · subst l
            norm_num [weight, central]
          · norm_num [weight, hh, hl']
        by_cases ha : central 2 (k-1)
        · have hb : ¬central 2 (k+1) := fun hh => hl (two ha hh).2
          norm_num [hw, sz]
          linarith [h _ hb]
        · norm_num [hw, sz]
          linarith [h _ ha]
      · unfold wdiff
        split_ifs <;> norm_num [sz, ds, hw]
  · by_cases hm : central i (k-1) <;> by_cases hp : central i (k+1)
    · exact (h2 (two hm hp).1).elim
    · exact ⟨1, by simpa using hg.1, by norm_num [weight, sz, ds, wdiff, hk, h1, h2, hm, hp]⟩
    · exact ⟨1, by simpa using hg.1, by norm_num [weight, sz, ds, wdiff, hk, h1, h2, hm, hp]⟩
    · exact ⟨5/4, by linarith [hg.2.1 hm hp], by norm_num [weight, sz, ds, wdiff, hk, h1, h2, hm, hp]⟩

noncomputable def rate (i : ℕ) (q : ℂ) : ℝ := 4 * ‖q‖ / gap i

lemma neigh_norm {i : ℕ} {u : ℤ → ℂ} (hu : Good i u) (k : ℤ) :
    ‖neigh u k‖ ≤ weight i (k-1) + weight i (k+1) :=
  (norm_add_le _ _).trans (add_le_add (hu.2 _) (hu.2 _))

lemma norm_neigh_sub {i : ℕ} {u v : ℤ → ℂ} (hu : Good i u) (hv : Good i v)
    {L : ℝ} (hL : ∀ k, ‖u k - v k‖ ≤ L) (k : ℤ) :
    ‖neigh u k - neigh v k‖ ≤ (wdiff i (k-1) + wdiff i (k+1)) * L := by
  have h (k : ℤ) : ‖u k - v k‖ ≤ wdiff i k * L := by
    by_cases hc : central i k
    · simp [wdiff, hc, hu.1 k hc, hv.1 k hc]
    · simpa [wdiff, hc] using hL k
  rw [add_mul, show neigh u k - neigh v k = (u (k-1)-v (k-1))+(u (k+1)-v (k+1)) by unfold neigh; ring]
  exact (norm_add_le _ _).trans (add_le_add (h _) (h _))

lemma step_good {i : ℕ} {q : ℂ} (hq : ‖q‖ ≤ gap i / 4) {u : ℤ → ℂ} (hu : Good i u) :
    Good i (step i q u) := by
  refine ⟨fun k hk => by simp [step, hk], fun k => ?_⟩
  by_cases hk : central i k
  · simp [step, weight, hk]
  obtain ⟨a, ha, hb, _⟩ := row_conditions i k hk
  have hS : ‖neigh u 0‖ ≤ sz i := (neigh_norm hu 0).trans (by simpa using sz_bound i)
  have hp : ‖neigh u 0 * u k‖ ≤ sz i * weight i k := by
    rw [norm_mul]
    exact mul_le_mul hS (hu.2 k) (norm_nonneg _) ((norm_nonneg _).trans hS)
  have hnum := (norm_sub_le (neigh u k) (neigh u 0 * u k)).trans (add_le_add (neigh_norm hu k) hp)
  simp only [step, if_neg hk, norm_mul, norm_div, ← mul_div_assoc]
  apply (div_le_iff₀ (diag_pos hk)).2
  calc
    _ ≤ (gap i/4)*(4*a*weight i k) := mul_le_mul hq (hnum.trans hb) (norm_nonneg _) (by linarith [gap_pos i])
    _ = weight i k * (a * gap i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (weight_bounds i k).1

lemma step_lip {i : ℕ} {q : ℂ} {u v : ℤ → ℂ} (hu : Good i u) (hv : Good i v)
    {L : ℝ} (hL : ∀ k, ‖u k - v k‖ ≤ L) (k : ℤ) :
    ‖step i q u k - step i q v k‖ ≤ rate i q * L := by
  have h0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hg := gap_pos i
  by_cases hk : central i k
  · simp only [step, if_pos hk, sub_self, norm_zero, rate]
    positivity
  obtain ⟨a, ha, _, hb⟩ := row_conditions i k hk
  have hS : ‖neigh u 0‖ ≤ sz i := (neigh_norm hu 0).trans (by simpa using sz_bound i)
  have hD : ‖neigh u 0 - neigh v 0‖ ≤ ds i * L := (norm_neigh_sub hu hv hL 0).trans
    (mul_le_mul_of_nonneg_right (by simpa using ds_bound i) h0)
  have hass : neigh u k - neigh u 0 * u k - (neigh v k - neigh v 0 * v k) =
      (neigh u k - neigh v k) - (neigh u 0 * (u k-v k) + (neigh u 0 - neigh v 0)*v k) := by ring
  have hp : ‖neigh u 0 * (u k-v k) + (neigh u 0 - neigh v 0)*v k‖ ≤ sz i * L + ds i * L * weight i k := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    exact add_le_add (mul_le_mul hS (hL k) (norm_nonneg _) ((norm_nonneg _).trans hS))
      (mul_le_mul hD (hv.2 k) (norm_nonneg _) ((norm_nonneg _).trans hD))
  have hn : ‖neigh u k - neigh u 0 * u k - (neigh v k - neigh v 0 * v k)‖ ≤ (4*a)*L := by
    rw [hass]
    calc
      _ ≤ (wdiff i (k-1) + wdiff i (k+1)) * L + (sz i * L + ds i * L * weight i k) :=
        (norm_sub_le _ _).trans (add_le_add (norm_neigh_sub hu hv hL k) hp)
      _ = (wdiff i (k-1) + wdiff i (k+1) + sz i + ds i * weight i k) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb h0
  simp only [step, if_neg hk, ← mul_sub, ← sub_div, norm_mul, norm_div, ← mul_div_assoc]
  apply (div_le_iff₀ (diag_pos hk)).2
  refine (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans ?_
  calc
    _ = rate i q * L * (a * gap i) := by unfold rate; field_simp [hg.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by unfold rate; positivity)

noncomputable def iter (i : ℕ) (q : ℂ) : ℕ → ℤ → ℂ
  | 0 => seed i
  | n+1 => step i q (iter i q n)
noncomputable def inc (i : ℕ) (q : ℂ) (n : ℕ) (k : ℤ) : ℂ := iter i q (n+1) k - iter i q n k
noncomputable def coeffs (i : ℕ) (q : ℂ) (k : ℤ) : ℂ := seed i k + ∑' n, inc i q n k

lemma iter_diff (i : ℕ) (n : ℕ) (k : ℤ) : Differentiable ℂ fun q => iter i q n k := by
  induction n generalizing k with
  | zero => exact differentiable_const _
  | succ n ih =>
    by_cases h : central i k
    · simpa only [iter, step, if_pos h] using (differentiable_const (𝕜 := ℂ) (c := (1 : ℂ)))
    · simp only [iter, step, if_neg h, neigh]
      exact differentiable_id.mul ((((ih _).add (ih _)).sub (((ih _).add (ih _)).mul (ih _))).div_const _)

lemma iter_good (i : ℕ) (q : ℂ) (hq : ‖q‖ ≤ gap i/4) (n : ℕ) : Good i (iter i q n) := by
  induction n with
  | zero => exact seed_good i
  | succ n ih => exact step_good hq ih

lemma inc_bound {i : ℕ} {q : ℂ} (hq : ‖q‖ ≤ gap i/4) (n : ℕ) (k : ℤ) :
    ‖inc i q n k‖ ≤ 2 * rate i q ^ n := by
  induction n generalizing k with
  | zero =>
    simp only [inc, pow_zero, mul_one]
    refine (norm_sub_le _ _).trans ?_
    have h := add_le_add ((iter_good i q hq 1).2 k |>.trans (weight_bounds i k).2)
      ((iter_good i q hq 0).2 k |>.trans (weight_bounds i k).2)
    norm_num at h
    exact h
  | succ n ih =>
    have hh := step_lip (q := q) (iter_good i q hq (n+1)) (iter_good i q hq n) ih k
    calc
      ‖inc i q (n+1) k‖ ≤ rate i q * (2 * rate i q ^ n) := hh
      _ = 2 * rate i q ^ (n+1) := by rw [pow_succ]; ring

lemma rate_props {i : ℕ} {q : ℂ} (hq : ‖q‖ < gap i/4) : 0 ≤ rate i q ∧ rate i q < 1 := by
  have h := gap_pos i
  refine ⟨by unfold rate; positivity, (div_lt_one h).2 ?_⟩
  linarith

lemma iter_limit {i : ℕ} {q : ℂ} (hq : ‖q‖ < gap i/4) (k : ℤ) :
    Tendsto (fun n => iter i q n k) atTop (𝓝 (coeffs i q k)) := by
  have hr := rate_props hq
  have hs : Summable (fun n => inc i q n k) :=
    ((summable_geometric_of_lt_one hr.1 hr.2).mul_left 2).of_norm_bounded (fun n => inc_bound hq.le n k)
  have h := tendsto_const_nhds (x := seed i k) |>.add hs.hasSum.tendsto_sum_nat
  have he (n : ℕ) : iter i q n k = seed i k + ∑ j ∈ Finset.range n, inc i q j k := by
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, inc]
      abel
  unfold coeffs
  exact h.congr' (Eventually.of_forall fun n => (he n).symm)

lemma coeffs_good {i : ℕ} {q : ℂ} (hq : ‖q‖ < gap i/4) : Good i (coeffs i q) := by
  refine ⟨fun k hc => ?_, fun k => ?_⟩
  · have ht : (fun n => iter i q n k) = fun _ => 1 := funext fun n => (iter_good i q hq.le n).1 k hc
    have hf := iter_limit hq k
    rw [ht] at hf
    exact tendsto_nhds_unique hf tendsto_const_nhds
  · exact le_of_tendsto' ((iter_limit hq k).norm) (fun n => (iter_good i q hq.le n).2 k)

lemma coeffs_step {i : ℕ} {q : ℂ} (hq : ‖q‖ < gap i/4) (k : ℤ) :
    coeffs i q k = step i q (coeffs i q) k := by
  have hlim (j : ℤ) := iter_limit hq j
  have hp : Tendsto (fun n => iter i q (n+1) k) atTop (𝓝 (coeffs i q k)) :=
    (tendsto_add_atTop_iff_nat 1).2 (hlim k)
  apply tendsto_nhds_unique hp
  by_cases h : central i k
  · simp only [iter, step, if_pos h]
    exact tendsto_const_nhds
  · simp only [iter, step, if_neg h, neigh]
    exact tendsto_const_nhds.mul ((((hlim _).add (hlim _)).sub (((hlim _).add (hlim _)).mul (hlim _))).div_const _)

lemma coeffs_analytic (i : ℕ) (k : ℤ) : AnalyticOnNhd ℂ (fun q => coeffs i q k) (ball 0 (gap i/4)) := by
  intro q hq
  have hq' : ‖q‖ < gap i/4 := by simpa [mem_ball, dist_zero_right] using hq
  obtain ⟨r, hr, hr'⟩ := exists_between hq'
  have hr0 : 0 ≤ r := (norm_nonneg q).trans hr.le
  let s := 4*r/gap i
  have hg := gap_pos i
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs1 : s < 1 := (div_lt_one hg).2 (by linarith)
  have hd : DifferentiableOn ℂ (fun w => ∑' n, inc i w n k) (ball 0 r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm ((summable_geometric_of_lt_one hs0 hs1).mul_left 2)
    · exact fun n => ((iter_diff i (n+1) k).sub (iter_diff i n k)).differentiableOn
    · exact isOpen_ball
    · intro n w hw
      have hw' : ‖w‖ < r := by simpa [mem_ball, dist_zero_right] using hw
      refine (inc_bound (hw'.le.trans hr'.le) n k).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_left₀ (rate_props (hw'.trans hr')).1
        (div_le_div_of_nonneg_right (by linarith) hg.le) n
  have hc : DifferentiableOn ℂ (fun _ : ℂ => seed i k) (ball 0 r) := differentiableOn_const _
  exact (hc.add hd).analyticAt (isOpen_ball.mem_nhds (by simpa [mem_ball, dist_zero_right] using hr))

lemma neigh_flip {i : ℕ} {u : ℤ → ℂ} (h : ∀ k, u (flip i k) = u k) (k : ℤ) :
    neigh u (flip i k) = neigh u k := by
  rw [neigh, neigh, flip_pred, flip_succ, h, h, add_comm]

lemma iter_flip (i : ℕ) (q : ℂ) (n : ℕ) (k : ℤ) : iter i q n (flip i k) = iter i q n k := by
  induction n generalizing k with
  | zero => simp [iter, seed, flip_central]
  | succ n ih => simp only [iter, step, flip_central, diag_flip, neigh_flip ih, ih]

lemma coeffs_flip (i : ℕ) (q : ℂ) (k : ℤ) : coeffs i q (flip i k) = coeffs i q k := by
  simp [coeffs, inc, seed, flip_central, iter_flip]

noncomputable def shift (i : ℕ) (q : ℂ) : ℂ := q * neigh (coeffs i q) 0

lemma recurrence {i : ℕ} {q : ℂ} (hq : ‖q‖ < gap i/4) (k : ℤ) :
    (diag i k + shift i q) * coeffs i q k = q * neigh (coeffs i q) k := by
  by_cases hc : central i k
  · have hg := (coeffs_good hq).1 k hc
    have he : flip i 0 = -(i : ℤ) := by simp [flip]
    have hd : diag i k = 0 := by
      rcases hc with h|h
      · simp [h, diag]
      · rw [h, ← he, diag_flip]
        simp [diag]
    have hn : neigh (coeffs i q) k = neigh (coeffs i q) 0 := by
      rcases hc with h|h
      · rw [h]
      · rw [h, ← he, neigh_flip (coeffs_flip i q)]
    simp [hg, hd, hn, shift]
  · have hD := norm_pos_iff.mp (diag_pos hc)
    have he := coeffs_step hq k
    simp only [step, if_neg hc] at he
    have hm : coeffs i q k * diag i k =
        q * (neigh (coeffs i q) k - neigh (coeffs i q) 0 * coeffs i q k) := by
      conv_lhs => rw [he]
      rw [mul_assoc, div_mul_cancel₀ _ hD]
    unfold shift
    linear_combination hm

lemma sum_norm_of_recurrence {i : ℕ} {q z : ℂ} {u : ℤ → ℂ}
    (hu : ∀ k, ‖u k‖ ≤ 1)
    (hr : ∀ k : ℤ, (diag i k + z) * u k = q * (u (k-1) + u (k+1))) :
    Summable fun k => ‖u k‖ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * (i : ℝ)) (max ‖z‖ 1))
  let b : ℤ → ℝ := fun k => 2 * ‖q‖ * (1 / (k : ℝ)^2)
  have hb : Summable b := (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left _
  let v : ℤ → ℝ := fun k => if |k| ≤ (N : ℤ) then ‖u k‖ else b k
  have hfinite : {k : ℤ | |k| ≤ (N : ℤ)}.Finite := (Set.finite_Icc (-(N:ℤ)) (N:ℤ)).subset fun _ hk => abs_le.mp hk
  have hv : Summable v := hb.congr_cofinite (Filter.eventually_cofinite.2 (hfinite.subset (by
    intro k hk
    by_contra h
    change ¬ |k| ≤ (N:ℤ) at h
    exact hk (by simp [v, h]))))
  refine hv.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  by_cases hk : |k| ≤ (N : ℤ)
  · simp [v, hk]
  simp only [v, if_neg hk]
  have hk' : (N : ℝ) < |(k : ℝ)| := by exact_mod_cast (lt_of_not_ge hk)
  have hi : 2*(i:ℝ) ≤ |(k:ℝ)| := le_of_lt ((le_max_left _ _).trans_lt (hN.trans hk'))
  have hz : ‖z‖ ≤ |(k:ℝ)| := le_of_lt ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt (hN.trans hk')))
  have h1 : 1 < |(k:ℝ)| := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (hN.trans hk'))
  have hlow := abs_sub_abs_le_abs_sub ((k:ℝ)) (-(i:ℝ))
  have hii : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
  rw [abs_neg, abs_of_nonneg hii, sub_neg_eq_add] at hlow
  have hl : (k:ℝ)^2 ≤ ‖diag i k+z‖ := by
    have ht : ‖diag i k‖ ≤ ‖diag i k+z‖ + ‖z‖ := by simpa using norm_sub_le (diag i k+z) z
    rw [diag_norm] at ht
    have hh := mul_nonneg (abs_nonneg (k:ℝ)) (show 0 ≤ |(k:ℝ)|-1 by linarith)
    rw [← sq_abs (k : ℝ)]
    nlinarith [mul_nonneg (abs_nonneg (k:ℝ)) (show 0 ≤ |(i:ℝ)+(k:ℝ)| - |(k:ℝ)|/2 by
      rw [add_comm]; linarith [hlow])]
  have hh := congrArg (fun a : ℂ => ‖a‖) (hr k)
  simp only [norm_mul] at hh
  have hkpos : 0 < (k:ℝ)^2 := by
    rw [← sq_abs (k : ℝ)]
    positivity
  dsimp [b]
  rw [← mul_div_assoc, mul_one]
  refine (le_div_iff₀ hkpos).2 ?_
  calc
    _ ≤ ‖diag i k + z‖ * ‖u k‖ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    _ = ‖q‖ * ‖u (k - 1) + u (k + 1)‖ := hh
    _ ≤ _ := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith [hu (k-1), hu (k+1)])) (norm_nonneg _)

noncomputable def wave (b x : ℝ) : ℂ := exp ((b : ℂ) * (x : ℂ) * I)
noncomputable def gfreq (i : ℕ) (k : ℤ) : ℝ := (i : ℝ) + 2 * (k : ℝ)
noncomputable def factor (b : ℝ) : ℂ := (b : ℂ) * I

@[simp] lemma norm_wave (b x : ℝ) : ‖wave b x‖ = 1 := by simp [wave, norm_exp, mul_assoc]
lemma wave_deriv (b x : ℝ) : HasDerivAt (wave b) (factor b * wave b x) x := by
  have h := (ofRealCLM.hasDerivAt (x := x)).const_mul (factor b)
  have h' := (hasDerivAt_exp (factor b * (x : ℂ))).hasFDerivAt.restrictScalars ℝ
  have h'' := (h'.comp x h.hasFDerivAt).hasDerivAt
  unfold wave
  simpa [factor, mul_assoc, mul_comm, mul_left_comm, Function.comp_def] using h''

lemma wave_cont (b : ℝ) : Continuous (wave b) :=
  continuous_iff_continuousAt.mpr fun x => (wave_deriv b x).continuousAt
lemma wave_add (b x y : ℝ) : wave b (x+y) = wave b x * wave b y := by
  simp only [wave, ofReal_add, mul_add, add_mul, exp_add]
lemma wave_add_left (b c x : ℝ) : wave (b+c) x = wave b x * wave c x := by
  simp only [wave, ofReal_add, add_mul, exp_add]
lemma wave_neg (b x : ℝ) : wave b (-x) = wave (-b) x := by simp [wave]
lemma wave_zero_arg (b : ℝ) : wave b 0 = 1 := by simp [wave]
lemma wave_pi_int (k : ℤ) : wave (2 * (k : ℝ)) π = 1 := by
  unfold wave
  push_cast
  rw [show (2 : ℂ) * (k : ℂ) * (π : ℂ) * I = (k : ℂ) * (2 * (π : ℂ) * I) by ring,
    Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

lemma wave_parity (i : ℕ) (k : ℤ) : wave (gfreq i k) π = if i % 2 = 0 then 1 else -1 := by
  rw [gfreq, wave_add_left, wave_pi_int, mul_one, wave, ofReal_natCast, mul_assoc, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  conv_lhs => rw [show i = i/2*2+i%2 by omega, pow_add, pow_mul]
  rw [← pow_mul, mul_comm (i/2) 2, pow_mul]
  norm_num
  have h : i%2 = 0 ∨ i%2 = 1 := by omega
  rcases h with h|h <;> simp [h]

lemma wave_cos (x : ℝ) : wave 2 x + wave (-2) x = 2 * (Real.cos (2*x) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  simp only [wave, ofReal_mul, ofReal_ofNat, ofReal_neg]
  rw [show -(2:ℂ) * (x:ℂ)*I = -(2*(x:ℂ)*I) by ring]
  ring

lemma wave_int_integral (k : ℤ) : (∫ x in 0..π, wave (2 * (k : ℝ)) x) = if k = 0 then (π : ℂ) else 0 := by
  split_ifs with h
  · simp [h, wave, intervalIntegral.integral_const]
  let b : ℝ := 2 * (k : ℝ)
  have hb : factor b ≠ 0 := by
    have hk : (k : ℂ) ≠ 0 := by exact_mod_cast h
    simp [factor, b, hk]
  have hr (x : ℝ) : HasDerivAt (fun t => (factor b)⁻¹ * wave b t) (wave b x) x := by
    have hh := (wave_deriv b x).const_mul (factor b)⁻¹
    rwa [← mul_assoc, inv_mul_cancel₀ hb, one_mul] at hh
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hr x) ((wave_cont b).intervalIntegrable 0 π)
  simpa [b, wave_pi_int, wave_zero_arg] using hh

set_option maxHeartbeats 1000000 in
lemma wave_sum_ne_zero (i : ℕ) {u : ℤ → ℂ} (hu : Summable fun k => ‖u k‖) (hu0 : u 0 = 1) :
    (fun x => ∑' k, u k * wave (gfreq i k) x) ≠ 0 := by
  intro hz
  let f : ℤ → C(ℝ, ℂ) := fun k => ⟨fun x => u k * wave (2 * (k : ℝ)) x,
    continuous_const.mul (wave_cont _)⟩
  let s : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc 0 π, isCompact_uIcc⟩
  have hs : Summable fun k => ‖ContinuousMap.restrict (s : Set ℝ) (f k)‖ := by
    refine hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro x
    change ‖u k * wave (2 * (k : ℝ)) (x : ℝ)‖ ≤ ‖u k‖
    simp
  have hf0 (x : ℝ) : ∑' k, f k x = 0 := by
    have he := congrFun hz x
    change (∑' k, u k * wave (gfreq i k) x) = 0 at he
    have e (k : ℤ) : u k * wave (gfreq i k) x = wave (i : ℝ) x * f k x := by
      rw [gfreq, wave_add_left]
      change _ = wave (i : ℝ) x * (u k * wave (2 * (k : ℝ)) x)
      ring
    simp_rw [e] at he
    rw [tsum_mul_left, mul_eq_zero] at he
    exact he.resolve_left (by simp [wave])
  have hh := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hs
  simp only [hf0, intervalIntegral.integral_zero] at hh
  have hi (k : ℤ) : (∫ x in 0..π, f k x) = if k = 0 then (π : ℂ) else 0 := by
    change (∫ x in 0..π, u k * wave (2 * (k : ℝ)) x) = _
    rw [intervalIntegral.integral_const_mul, wave_int_integral]
    split_ifs with hk <;> simp [hk, hu0]
  simp_rw [hi] at hh
  rw [tsum_ite_eq] at hh
  exact (by exact_mod_cast Real.pi_pos.ne' : (π : ℂ) ≠ 0) hh

lemma wave_sum_hasDeriv {u : ℤ → ℂ} {b : ℤ → ℝ}
    (hu : Summable fun k => ‖u k‖) (hbu : Summable fun k => ‖factor (b k) * u k‖) (x : ℝ) :
    HasDerivAt (fun x => ∑' k, u k * wave (b k) x)
      (∑' k, (factor (b k) * u k) * wave (b k) x) x := by
  refine hasDerivAt_tsum (y₀ := (0 : ℝ)) (g := fun k y => u k * wave (b k) y)
    (g' := fun k y => (factor (b k) * u k) * wave (b k) y) hbu ?_ ?_ ?_ x
  · intro k y
    simpa only [← mul_assoc, mul_comm (u k) (factor (b k))] using (wave_deriv (b k) y).const_mul (u k)
  · intro; simp
  · exact hu.of_norm_bounded (fun k => by simp)

lemma wave_sum_contDiff {u : ℤ → ℂ} {b : ℤ → ℝ}
    (hu : Summable fun k => ‖u k‖) (hbu : Summable fun k => ‖factor (b k) * u k‖)
    (hbbu : Summable fun k => ‖factor (b k) * (factor (b k) * u k)‖) :
    ContDiff ℝ 2 (fun x => ∑' k, u k * wave (b k) x) ∧
    (∀ x : ℝ, deriv (deriv (fun x => ∑' k, u k * wave (b k) x)) x =
      ∑' k, (factor (b k) * (factor (b k) * u k)) * wave (b k) x) := by
  have h₁ := wave_sum_hasDeriv (b := b) hu hbu
  have h₂ := wave_sum_hasDeriv (b := b) hbu hbbu
  have he : deriv (fun x => ∑' k, u k * wave (b k) x) = fun x => ∑' k, (factor (b k) * u k) * wave (b k) x :=
    funext fun x => (h₁ x).deriv
  refine ⟨?_, fun x => by rw [he, (h₂ x).deriv]⟩
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num, contDiff_succ_iff_deriv, he]
  refine ⟨fun x => (h₁ x).differentiableAt, by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0+1 by simp, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h₂ x).differentiableAt, by simp, ?_⟩
  rw [contDiff_zero]
  have he' : deriv (fun x => ∑' k, (factor (b k) * u k) * wave (b k) x) =
      fun x => ∑' k, (factor (b k) * (factor (b k) * u k)) * wave (b k) x :=
    funext fun x => (h₂ x).deriv
  rw [he']
  exact continuous_tsum (fun k => continuous_const.mul (wave_cont (b k))) hbbu (fun k x => by simp)

lemma eq_diag_freq (i : ℕ) (k : ℤ) : diag i k = (i : ℂ)^2 - (gfreq i k : ℂ)^2 := by
  unfold diag gfreq
  push_cast
  ring
lemma eq_factor_square (b : ℝ) (u : ℂ) : factor b * (factor b * u) = - (b : ℂ)^2 * u := by
  rw [← mul_assoc, ← pow_two, factor, mul_pow, I_sq]
  ring

set_option maxHeartbeats 1500000 in
lemma cv_of_sequence (i : ℕ) (q z : ℂ) (u : ℤ → ℂ) (hu : Summable fun k => ‖u k‖)
    (hu0 : u 0 = 1) (hsym : ∀ k, u (flip i k) = u k)
    (hrec : ∀ k, (diag i k + z) * u k = q * neigh u k) :
    IsCosineCharacteristicValue i q ((i : ℂ)^2 + z) := by
  let a : ℂ := (i:ℂ)^2 + z
  let b := gfreq i
  let y : ℝ → ℂ := fun x => ∑' k, u k * wave (b k) x
  have hform (k : ℤ) : factor (b k) * (factor (b k) * u k) = q * neigh u k - a * u k := by
    rw [eq_factor_square]
    have h := hrec k
    rw [eq_diag_freq] at h
    unfold a b
    linear_combination h
  have hL : Summable (fun k => ‖u (k-1)‖) := by
    rw [show (fun k => ‖u (k-1)‖) = (fun k => ‖u k‖) ∘ (Equiv.addRight (-1 : ℤ)) by
      funext k; change ‖u (k-1)‖ = ‖u (k + -1)‖; rw [sub_eq_add_neg] ]
    exact (Equiv.addRight (-1 : ℤ)).summable_iff.2 hu
  have hR : Summable (fun k => ‖u (k+1)‖) := (Equiv.addRight (1 : ℤ)).summable_iff.2 hu
  have hBB : Summable fun k => ‖factor (b k) * (factor (b k) * u k)‖ := by
    refine (((hL.add hR).mul_left ‖q‖).add (hu.mul_left ‖a‖)).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    rw [hform]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, neigh]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)) le_rfl
  have hB : Summable fun k => ‖factor (b k) * u k‖ := by
    refine (hu.add hBB).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    simp only [norm_mul]
    have leS : ‖factor (b k)‖ ≤ 1 + ‖factor (b k)‖ * ‖factor (b k)‖ := by
      nlinarith [sq_nonneg (‖factor (b k)‖ - 1/2)]
    simpa only [add_mul, one_mul, mul_assoc] using mul_le_mul_of_nonneg_right leS (norm_nonneg (u k))
  obtain ⟨hc,hd⟩ := wave_sum_contDiff (b := b) hu hB hBB
  refine ⟨y, wave_sum_ne_zero i hu hu0, hc, ?_, ?_, ?_⟩
  · intro x
    change (∑' k, u k * wave (b k) (-x)) = _
    have he (k : ℤ) : b (flip i k) = -b k := by unfold b gfreq flip; push_cast; ring
    calc
      _ = ∑' k, u (flip i k) * wave (b (flip i k)) x := by
        apply tsum_congr
        intro k
        rw [hsym, he, wave_neg]
      _ = y x := (Equiv.subLeft (-(i : ℤ))).tsum_eq (fun k => u k * wave (b k) x)
  · intro x
    change (∑' k, u k * wave (b k) (x + π)) = _
    have he (k : ℤ) : wave (b k) π = if i % 2 = 0 then 1 else -1 := wave_parity i k
    simp_rw [wave_add, he, ← mul_assoc]
    rw [tsum_mul_right]
    split_ifs <;> simp [y]
  · intro x
    have hs : Summable (fun k => u k * wave (b k) x) := hu.of_norm_bounded (fun k => by simp)
    have hsL : Summable (fun k => u (k-1) * wave (b k) x) := hL.of_norm_bounded (fun k => by simp)
    have hsR : Summable (fun k => u (k+1) * wave (b k) x) := hR.of_norm_bounded (fun k => by simp)
    have heL (k : ℤ) : b k = b (k-1) + 2 := by dsimp [b, gfreq]; push_cast; ring
    have heR (k : ℤ) : b k = b (k+1) + (-2) := by dsimp [b, gfreq]; push_cast; ring
    have hEq (f : ℤ → ℂ) (j : ℤ) : (∑' k, f (k+j)) = ∑' k, f k := (Equiv.addRight j).tsum_eq f
    have eL : (∑' k, u (k-1) * wave (b k) x) = y x * wave 2 x := by
      conv_lhs => arg 1; ext k; rw [heL k, wave_add_left, ← mul_assoc]
      rw [tsum_mul_right]
      congr 1
      simpa only [sub_eq_add_neg] using hEq (fun k => u k * wave (b k) x) (-1)
    have eR : (∑' k, u (k+1) * wave (b k) x) = y x * wave (-2) x := by
      conv_lhs => arg 1; ext k; rw [heR k, wave_add_left, ← mul_assoc]
      rw [tsum_mul_right]
      exact congrArg (· * wave (-2) x) (hEq (fun k => u k * wave (b k) x) 1)
    have e (k : ℤ) : (q * neigh u k - a * u k) * wave (b k) x =
        q * (u (k-1) * wave (b k) x + u (k+1) * wave (b k) x) - a * (u k * wave (b k) x) := by unfold neigh; ring
    change deriv (deriv y) x + (a - 2*q*(Real.cos (2*x) : ℂ)) * y x = 0
    rw [hd x]
    simp_rw [hform, e]
    rw [Summable.tsum_sub ((hsL.add hsR).mul_left q) (hs.mul_left a), tsum_mul_left, tsum_mul_left,
      Summable.tsum_add hsL hsR, eL, eR, ← mul_add, wave_cos]
    change q * (y x * (2 * (Real.cos (2*x) : ℂ))) - a * y x + _ = 0
    ring

lemma coefficient_bound {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (closedBall 0 r)) (hb : ∀ w ∈ sphere 0 r, ‖f w‖ ≤ M) (n : ℕ) :
    ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0‖ ≤ M / r^n := by
  have h := hd.circleIntegral_one_div_sub_center_pow_smul hr n
  simp only [sub_zero, smul_eq_mul] at h
  have hb' : ∀ w ∈ sphere (0 : ℂ) r, ‖1 / w^(n+1) * f w‖ ≤ M / r^(n+1) := by
    intro w hw
    have hw' : ‖w‖ = r := by simpa [mem_sphere, dist_zero_right] using hw
    simp only [norm_mul, norm_div, norm_one, norm_pow, hw']
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using div_le_div_of_nonneg_right (hb w hw) (pow_nonneg hr.le (n+1))
  have b := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hb'
  rw [h, smul_eq_mul, show (2 * (π : ℂ) * I)⁻¹ * (2 * (π : ℂ) * I / (n.factorial : ℂ) * iteratedDeriv n f 0) = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    field_simp] at b
  rw [pow_succ] at b
  convert b using 1
  field_simp

lemma tail_bound {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (closedBall 0 r)) (hb : ∀ w ∈ sphere 0 r, ‖f w‖ ≤ M)
    {q : ℂ} (hq : ‖q‖ < r) (m : ℕ) :
    ‖f q - ∑ n ∈ Finset.range m, ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0 * q^n‖ ≤
      M * (‖q‖ / r)^m / (1 - ‖q‖ / r) := by
  let t := ‖q‖ / r
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t < 1 := (div_lt_one hr).2 hq
  let b : ℕ → ℂ := fun n => ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0 * q^n
  have hbound n : ‖b n‖ ≤ M * t^n := by
    dsimp [b, t]
    rw [norm_mul, norm_pow]
    calc
      _ ≤ (M / r^n) * ‖q‖^n := mul_le_mul_of_nonneg_right (coefficient_bound hr hd hb n) (by positivity)
      _ = _ := by rw [div_pow]; ring
  have hs : Summable b := ((summable_geometric_of_lt_one ht ht').mul_left M).of_norm_bounded hbound
  have hw : q ∈ ball (0 : ℂ) r := by rwa [mem_ball, dist_zero_right]
  have hsum : ∑' n, b n = f q := by
    simpa [b] using Complex.taylorSeries_eq_on_ball' hw (hd.mono ball_subset_closedBall)
  have heq := hs.sum_add_tsum_nat_add m
  rw [hsum] at heq
  change ‖f q - ∑ n ∈ Finset.range m, b n‖ ≤ _
  rw [← heq, add_sub_cancel_left]
  have hsm := (summable_geometric_of_lt_one ht ht').mul_left (M * t^m)
  have hb' (n : ℕ) : ‖b (n+m)‖ ≤ (M * t^m) * t^n := by
    simpa only [pow_add, mul_assoc, mul_comm (t^n) (t^m)] using hbound (n+m)
  have hsn := hsm.of_nonneg_of_le (fun n => norm_nonneg (b (n+m))) hb'
  calc
    _ ≤ ∑' n, (M * t^m) * t^n := (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hb' hsm)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one ht ht', div_eq_mul_inv]

noncomputable def delta (i : ℕ) (k : ℤ) : ℂ := if central i k then 0 else neigh (seed i) k / diag i k

lemma poly_coeff (i : ℕ) (q : ℂ) (F : ℂ → ℂ) (h0 : F 0 = 0)
    (h1 : deriv F 0 = neigh (seed i) 0)
    (h2 : iteratedDeriv 2 F 0 = 2 * (delta i (-1) + delta i 1)) :
    (∑ n ∈ Finset.range (if i = 1 then 2 else 3), ((n.factorial : ℂ)⁻¹) * iteratedDeriv n F 0 * q^n) = secondTerm i q := by
  by_cases ha : i=0
  · subst i
    norm_num [Finset.sum_range_succ, h0, h1, h2, delta, diag, neigh, seed, central, secondTerm] <;> ring
  by_cases hb : i=1
  · subst i
    norm_num [Finset.sum_range_succ, h0, h1, delta, diag, neigh, seed, central, secondTerm]
  by_cases hc : i=2
  · subst i
    norm_num [Finset.sum_range_succ, h0, h1, h2, delta, diag, neigh, seed, central, secondTerm] <;> ring
  have hA : (1 : ℤ) ≠ i := by omega
  have hB : (2 : ℤ) ≠ i := by omega
  have hC : (1 : ℤ) ≠ -(i : ℤ) := by omega
  have hD : (2 : ℤ) ≠ -(i : ℤ) := by omega
  have hzero : (i : ℂ) + -1 ≠ 0 := by
    have h : (1 : ℝ) < i := by exact_mod_cast (show 1 < i by omega)
    exact_mod_cast (show (i : ℝ) + -1 ≠ 0 by linarith)
  have hzero' : (i : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show (i : ℝ) + 1 ≠ 0 by positivity)
  simp only [hb, if_false, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero,
    iteratedDeriv_one, h0, zero_mul, zero_add, h1, h2]
  norm_num [delta, neigh, seed, diag, secondTerm, ha, hb, hc, central, hA, hB, hC, hD]
  have he : (i : ℂ)^2 - 1 = ((i : ℂ) + -1) * ((i : ℂ) + 1) := by ring
  rw [he]
  field_simp [hzero, hzero']
  ring

set_option maxHeartbeats 1000000 in
lemma compute_derivs (i : ℕ) (r : ℝ) (hr : 0 < r) (v : ℂ → ℤ → ℂ)
    (hv : ∀ k, AnalyticOnNhd ℂ (fun q => v q k) (ball 0 r))
    (hn : ∀ q ∈ ball 0 r, ∀ k, v q k = step i q (v q) k) :
    let F := fun q => q * neigh (v q) 0
    F 0 = 0 ∧ deriv F 0 = neigh (seed i) 0 ∧ iteratedDeriv 2 F 0 = 2 * (delta i (-1) + delta i 1) := by
  have hr0 := Metric.mem_ball_self (x := (0 : ℂ)) hr
  have h0 : v 0 = seed i := by
    funext k
    rw [hn 0 hr0 k]
    simp [step, seed]
  have han : ∀ k, AnalyticAt ℂ (fun q => v q k) 0 := fun k => hv k 0 hr0
  have hder (k : ℤ) : HasDerivAt (fun q => v q k) (delta i k) 0 := by
    by_cases h : central i k
    · rw [delta, if_pos h]
      apply (hasDerivAt_const (x := (0 : ℂ)) (c := (1 : ℂ))).congr_of_eventuallyEq
      filter_upwards [isOpen_ball.eventually_mem hr0] with q hq
      rw [hn q hq k, step, if_pos h]
    · let f := fun q => (neigh (v q) k - neigh (v q) 0 * v q k) / diag i k
      have hf : AnalyticAt ℂ f 0 := by
        unfold f neigh
        exact (((han (k-1)).fun_add (han (k+1))).fun_sub (((han (0-1)).fun_add (han (0+1))).fun_mul (han k))).div_const
      have hd := (hasDerivAt_id (0 : ℂ)).fun_mul hf.differentiableAt.hasDerivAt
      have hF : HasDerivAt (fun q => q * f q) (delta i k) 0 := by
        simpa [f, delta, h, h0, seed] using hd
      apply hF.congr_of_eventuallyEq
      filter_upwards [isOpen_ball.eventually_mem hr0] with q hq
      rw [hn q hq k, step, if_neg h]
  let S := fun q => neigh (v q) 0
  have hS : AnalyticAt ℂ S 0 := by simpa [S, neigh] using (han (-1)).fun_add (han 1)
  have hDS : HasDerivAt S (delta i (-1) + delta i 1) 0 := by
    simpa [S, neigh] using (hder (-1)).fun_add (hder 1)
  refine ⟨by simp, ?_, ?_⟩
  · simpa [S, h0] using ((hasDerivAt_id (0 : ℂ)).fun_mul hDS).deriv
  · change iteratedDeriv 2 (fun q : ℂ => id q * S q) 0 = _
    rw [iteratedDeriv_fun_mul (n := 2) contDiff_id.contDiffAt hS.contDiffAt]
    norm_num [Finset.sum_range_succ, hDS.deriv, iteratedDeriv_succ]

end OMA.Mathieu

open OMA.Mathieu OMA.S_mo_214368 Metric

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_214368.main := by
  intro i
  have hA : AnalyticOnNhd ℂ (shift i) (ball 0 (gap i/4)) := by
    intro q hq
    exact (analyticAt_id : AnalyticAt ℂ (fun w : ℂ => w) q).fun_mul
      (by simpa only [neigh, zero_sub, zero_add] using
        ((coeffs_analytic i (-1) q hq).fun_add (coeffs_analytic i 1 q hq)))
  have hD := compute_derivs i (gap i/4) (by linarith [gap_pos i]) (coeffs i) (coeffs_analytic i)
    (fun q hq k => coeffs_step (by simpa [mem_ball, dist_zero_right] using hq) k)
  obtain ⟨h0,h1,h2⟩ : shift i 0 = 0 ∧ deriv (shift i) 0 = neigh (seed i) 0 ∧
    iteratedDeriv 2 (shift i) 0 = 2 * (delta i (-1) + delta i 1) := hD
  refine ⟨fun q => (i : ℂ)^2 + shift i q, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (i:ℂ)^2) q).fun_add (hA q hq)
  · simp [h0]
  · intro q hq
    have hq' : ‖q‖ < gap i/4 := by simpa [mem_ball, dist_zero_right] using hq
    have hg := coeffs_good hq'
    have hs := sum_norm_of_recurrence (fun k => (hg.2 k).trans (weight_bounds i k).2) (recurrence hq')
    exact cv_of_sequence i q (shift i q) (coeffs i q) hs (hg.1 0 (Or.inl rfl)) (coeffs_flip i q) (recurrence hq')
  · intro q r hq hr
    have hr0 : 0 < r := (norm_nonneg q).trans_lt hq
    have hcd : DifferentiableOn ℂ (shift i) (closedBall 0 r) := by
      intro w hw
      exact ((hA w (closedBall_subset_ball hr hw)).differentiableAt).differentiableWithinAt
    have hb : ∀ w ∈ sphere (0 : ℂ) r, ‖shift i w‖ ≤ 2*r := by
      intro w hw
      have hw' : ‖w‖ = r := by simpa [mem_sphere, dist_zero_right] using hw
      have hg := coeffs_good (show ‖w‖ < gap i/4 by rwa [hw'])
      rw [shift, norm_mul, hw', mul_comm 2]
      refine mul_le_mul_of_nonneg_left ((neigh_norm hg 0).trans ?_) hr0.le
      change weight i (-1) + weight i 1 ≤ 2
      linarith [(weight_bounds i (-1)).2, (weight_bounds i 1).2]
    have he := tail_bound hr0 hcd hb hq (if i = 1 then 2 else 3)
    rw [poly_coeff i q (shift i) h0 h1 h2] at he
    simpa only [add_sub_add_left_eq_sub] using he