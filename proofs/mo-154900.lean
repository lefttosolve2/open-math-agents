import OMAStatements.S_mo_154900

/-!
Proof of the cube cases of O'Rourke's hole-jamming question (statements/mo-154900.lean):
the unit-circumradius cube has d(C,2) = 1 and d(C,8) = 1/3.
The k = 8 upper bound uses the edge argument from teammate note #767742
(caps at the two ends of an edge are disjoint on that edge; sum over the 12 edges).
-- uses note #767742
-/

open scoped RealInnerProductSpace
open OMA.S_mo_154900

namespace OMA_Helpers_mo_154900

noncomputable abbrev a : ℝ := 1 / Real.sqrt 3

lemma a_pos : 0 < a := by positivity
lemma a_sq : a ^ 2 = 1 / 3 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
lemma a_mul_sqrt : a * Real.sqrt 3 = 1 := by
  field_simp

lemma inner_eq (u x : Space) : ⟪u, x⟫ = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma norm_sq_eq (u : Space) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three]

lemma cube_closed : IsClosed cube := by
  have : cube = ⋂ i, {x : Space | |x i| ≤ 1 / Real.sqrt 3} := by ext; simp [cube]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

lemma frontier_sub {x : Space} (hx : x ∈ frontier cube) : x ∈ cube := by
  have := frontier_subset_closure hx; rwa [cube_closed.closure_eq] at this

lemma face_frontier {x : Space} (hx : x ∈ cube) (m : Fin 3) (hm : |x m| = a) :
    x ∈ frontier cube := by
  rw [frontier, cube_closed.closure_eq]
  refine ⟨hx, fun hint => ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε, hε, hball⟩ := hint
  set σ : ℝ := if 0 ≤ x m then 1 else -1
  set y : Space := x + (ε / 2 * σ) • EuclideanSpace.single m 1
  have hy : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [y, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one]
    have : ‖σ‖ = 1 := by simp only [σ]; split_ifs <;> simp
    rw [norm_mul, this, Real.norm_of_nonneg (by positivity)]; linarith
  have := hball hy m
  simp only [y, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
    smul_eq_mul, mul_one] at this
  simp only [σ] at this
  split_ifs at this with h
  · rw [abs_of_nonneg h] at hm; rw [abs_of_nonneg (by positivity)] at this; linarith
  · push Not at h; rw [abs_of_neg h] at hm; rw [abs_of_neg (by linarith)] at this; linarith

lemma norm_le_one {x : Space} (hx : x ∈ cube) : ‖x‖ ≤ 1 := by
  have h := fun i => abs_le.mp (hx i)
  have : ‖x‖ ^ 2 ≤ 1 := by
    rw [norm_sq_eq]
    have := a_sq
    nlinarith [h 0, h 1, h 2, sq_abs (x 0), abs_le.mpr (h 0), abs_le.mpr (h 1), abs_le.mpr (h 2),
      sq_le_sq' (h 0).1 (h 0).2, sq_le_sq' (h 1).1 (h 1).2, sq_le_sq' (h 2).1 (h 2).2]
  nlinarith [norm_nonneg x]

noncomputable def vone : Space := WithLp.toLp 2 (fun _ => a)

lemma vone_mem : vone ∈ cube := fun i => by
  simp [vone, abs_of_pos (show (0:ℝ) < √3 by positivity)]
lemma neg_vone_mem : -vone ∈ cube := fun i => by
  simp [vone, abs_of_pos (show (0:ℝ) < √3 by positivity)]
lemma vone_norm : ‖vone‖ = 1 := by
  have : ‖vone‖ ^ 2 = 1 := by rw [norm_sq_eq]; simp [vone]; nlinarith [a_sq]
  nlinarith [norm_nonneg vone]

lemma circum : IsLeast {R : ℝ | ∃ center : Space, cube ⊆ Metric.closedBall center R} 1 := by
  refine ⟨⟨0, fun x hx => by simpa using norm_le_one hx⟩, ?_⟩
  rintro R ⟨z, hz⟩
  have h1 := hz vone_mem
  have h2 := hz neg_vone_mem
  rw [Metric.mem_closedBall, dist_eq_norm] at h1 h2
  have : ‖vone - -vone‖ ≤ ‖vone - z‖ + ‖-vone - z‖ := by
    calc ‖vone - -vone‖ = ‖(vone - z) - (-vone - z)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have h3 : ‖vone - -vone‖ = 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, vone_norm]; norm_num
  linarith

lemma exists_orth (u v : Space) : ∃ y : Space, y ≠ 0 ∧ ⟪u, y⟫ = 0 ∧ ⟪v, y⟫ = 0 := by
  let f : Space →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi ![innerₛₗ ℝ u, innerₛₗ ℝ v]
  have hk : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨y, hy0, ?_, ?_⟩
  · have := congrFun (LinearMap.mem_ker.mp hy) 0; simpa [f] using this
  · have := congrFun (LinearMap.mem_ker.mp hy) 1; simpa [f] using this

/-- a nonzero vector rescaled onto the surface of the cube -/
lemma exists_surface (y : Space) (hy : y ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t • y ∈ frontier cube := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|) Finset.univ_nonempty
  have hpos : 0 < |y m| := by
    by_contra h
    apply hy; ext i
    have := hm i (Finset.mem_univ _)
    simp only [PiLp.zero_apply]
    exact abs_nonpos_iff.mp (by linarith)
  have hc : (a / |y m|) • y ∈ cube := fun i => by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_div, abs_of_pos a_pos, abs_abs]
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    have := hm i (Finset.mem_univ _)
    have := a_pos
    show _ ≤ a * |y m|
    nlinarith
  refine ⟨a / |y m|, by have := a_pos; positivity, face_frontier hc m ?_⟩
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_div, abs_of_pos a_pos, abs_abs]
  field_simp

lemma packs2_upper {d : ℝ} (h : Packs cube 2 d) : d ≤ 1 := by
  obtain ⟨u, c, hu, hdisj⟩ := h
  by_contra hd; push Not at hd
  have hc : ∀ i, c i < 0 := fun i => by
    obtain ⟨hn, p, hp, hdp⟩ := hu i
    have h1 := real_inner_le_norm (u i) p
    have h2 := norm_le_one hp
    rw [hn] at h1
    linarith
  obtain ⟨y, hy0, h0, h1⟩ := exists_orth (u 0) (u 1)
  obtain ⟨t, ht, hts⟩ := exists_surface y hy0
  have : Disjoint (cap cube (u 0) (c 0)) (cap cube (u 1) (c 1)) := hdisj (show (0 : Fin 2) ≠ 1 by decide)
  rw [Set.disjoint_left] at this
  apply this (a := t • y)
  · exact ⟨hts, by rw [inner_smul_right, h0, mul_zero]; exact hc 0⟩
  · exact ⟨hts, by rw [inner_smul_right, h1, mul_zero]; exact hc 1⟩

lemma packs2_one : Packs cube 2 1 := by
  refine ⟨![vone, -vone], ![0, 0], fun i => ?_, ?_⟩
  · fin_cases i
    · refine ⟨vone_norm, vone, vone_mem, ?_⟩
      simp [vone_norm]
    · refine ⟨by simp [vone_norm], -vone, neg_vone_mem, ?_⟩
      simp [vone_norm]
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨-, hx1⟩ ⟨-, hx2⟩
    fin_cases i <;> fin_cases j <;> simp_all [inner_neg_left] <;> linarith

noncomputable def vert (β : Fin 3 → Bool) : Space := WithLp.toLp 2 (fun m => if β m then a else -a)

lemma vert_apply (β : Fin 3 → Bool) (m : Fin 3) : vert β m = if β m then a else -a := rfl

lemma vert_mem (β : Fin 3 → Bool) : vert β ∈ cube := fun i => by
  have := a_pos
  rw [vert_apply]; split_ifs
  · exact le_of_eq (abs_of_pos this)
  · exact le_of_eq ((abs_neg a).trans (abs_of_pos this))

lemma vert_frontier (β : Fin 3 → Bool) : vert β ∈ frontier cube := by
  have := a_pos
  refine face_frontier (vert_mem β) 0 ?_
  rw [vert_apply]; split_ifs
  · exact abs_of_pos this
  · exact (abs_neg a).trans (abs_of_pos this)

lemma vert_self (β : Fin 3 → Bool) : ⟪vert β, vert β⟫ = 1 := by
  rw [inner_eq]; simp only [vert_apply]
  have := a_sq
  split_ifs <;> nlinarith

lemma vert_norm (β : Fin 3 → Bool) : ‖vert β‖ = 1 := by
  have h := vert_self β
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (vert β)]

lemma pair_bound (b0 b1 b2 c0 c1 c2 : Bool) (hne : (b0, b1, b2) ≠ (c0, c1, c2)) (x : Space)
    (hx : x ∈ cube) : ⟪vert ![b0, b1, b2], x⟫ + ⟪vert ![c0, c1, c2], x⟫ ≤ 4 / 3 := by
  have h0 := abs_le.mp (hx 0)
  have h1 := abs_le.mp (hx 1)
  have h2 := abs_le.mp (hx 2)
  have ha : 1 / Real.sqrt 3 = a := rfl
  rw [ha] at h0 h1 h2
  have := a_sq
  have := a_pos
  rw [inner_eq, inner_eq]; simp only [vert_apply]
  cases b0 <;> cases b1 <;> cases b2 <;> cases c0 <;> cases c1 <;> cases c2 <;>
    first
    | exact absurd rfl hne
    | (simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
       nlinarith)

lemma vert_eta (β : Fin 3 → Bool) : β = ![β 0, β 1, β 2] := by
  ext m; fin_cases m <;> rfl

lemma pair_bound' (β γ : Fin 3 → Bool) (hne : β ≠ γ) (x : Space) (hx : x ∈ cube) :
    ⟪vert β, x⟫ + ⟪vert γ, x⟫ ≤ 4 / 3 := by
  rw [vert_eta β, vert_eta γ]
  refine pair_bound _ _ _ _ _ _ ?_ x hx
  intro h; apply hne
  simp only [Prod.mk.injEq] at h
  rw [vert_eta β, vert_eta γ, h.1, h.2.1, h.2.2]

def sg (i : Fin 8) : Fin 3 → Bool := fun m => Nat.testBit i m

lemma sg_inj : Function.Injective sg := by decide

lemma packs8_third : Packs cube 8 (1 / 3) := by
  refine ⟨fun i => vert (sg i), fun _ => 2 / 3, fun i => ⟨vert_norm _, vert (sg i), vert_mem _, ?_⟩, ?_⟩
  · rw [vert_self]; norm_num
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨hxf, hx1⟩ ⟨-, hx2⟩
    have := pair_bound' (sg i) (sg j) (fun h => hij (sg_inj h)) x (frontier_sub hxf)
    simp only at hx1 hx2
    linarith

noncomputable def pat (u : Space) : Fin 3 → Bool := fun m => decide (0 ≤ u m)

noncomputable def absum (u : Space) : ℝ := |u 0| + |u 1| + |u 2|

lemma pat_true {u : Space} {m : Fin 3} (h : 0 ≤ u m) : pat u m = true := by simp [pat, h]
lemma pat_false {u : Space} {m : Fin 3} (h : ¬ 0 ≤ u m) : pat u m = false := by simp [pat, h]

lemma mul_vert_pat (u : Space) (m : Fin 3) : u m * vert (pat u) m = a * |u m| := by
  rw [vert_apply]; by_cases h : 0 ≤ u m
  · rw [pat_true h, if_pos rfl, abs_of_nonneg h]; ring
  · rw [pat_false h]; simp only [Bool.false_eq_true, if_false]
    rw [abs_of_neg (not_le.mp h)]; ring

lemma inner_vert_pat (u : Space) : ⟪u, vert (pat u)⟫ = a * absum u := by
  rw [inner_eq, mul_vert_pat, mul_vert_pat, mul_vert_pat, absum]; ring

lemma inner_le_absum (u p : Space) (hp : p ∈ cube) : ⟪u, p⟫ ≤ a * absum u := by
  rw [inner_eq, absum]
  have key : ∀ m, u m * p m ≤ a * |u m| := fun m => by
    have h := hp m
    calc u m * p m ≤ |u m * p m| := le_abs_self _
      _ = |u m| * |p m| := abs_mul _ _
      _ ≤ |u m| * a := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = a * |u m| := mul_comm _ _
  linarith [key 0, key 1, key 2]

lemma absum_le (u : Space) (hu : ‖u‖ = 1) : absum u ≤ Real.sqrt 3 := by
  have h := norm_sq_eq u
  rw [hu] at h
  apply Real.le_sqrt_of_sq_le
  rw [absum]
  nlinarith [sq_abs (u 0), sq_abs (u 1), sq_abs (u 2), sq_nonneg (|u 0| - |u 1|),
    sq_nonneg (|u 1| - |u 2|), sq_nonneg (|u 0| - |u 2|)]

/-- point on the edge from `vert β` in direction `m`, at distance `s` -/
noncomputable def epoint (β : Fin 3 → Bool) (m : Fin 3) (s : ℝ) : Space :=
  WithLp.toLp 2 (fun l => if l = m then (if β m then a - s else -a + s) else (if β l then a else -a))

def flip (β : Fin 3 → Bool) (m : Fin 3) : Fin 3 → Bool := Function.update β m (!β m)

lemma flip_flip (β : Fin 3 → Bool) (m : Fin 3) : flip (flip β m) m = β := by
  ext l; by_cases h : l = m
  · subst h; simp [flip]
  · simp [flip, h]

lemma flip_ne (β : Fin 3 → Bool) (m : Fin 3) : flip β m ≠ β := by
  intro h; have := congrFun h m; simp [flip] at this

lemma epoint_flip (β : Fin 3 → Bool) (m : Fin 3) (s : ℝ) :
    epoint (flip β m) m (2 * a - s) = epoint β m s := by
  ext l
  simp only [epoint, flip]
  by_cases h : l = m
  · subst h; simp only [Function.update_self, if_true]
    cases β l <;> simp <;> ring
  · simp [h]

lemma epoint_frontier (β : Fin 3 → Bool) (m : Fin 3) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 2 * a) :
    epoint β m s ∈ frontier cube := by
  have ha := a_pos
  have mem : epoint β m s ∈ cube := fun l => by
    simp only [epoint]
    split_ifs <;> first
      | exact le_of_eq (abs_of_pos ha)
      | exact le_of_eq ((abs_neg a).trans (abs_of_pos ha))
      | exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine face_frontier mem (m + 1) ?_
  have : (m + 1 : Fin 3) ≠ m := by fin_cases m <;> decide
  simp only [epoint, this, if_false]
  split_ifs
  · exact abs_of_pos ha
  · exact (abs_neg a).trans (abs_of_pos ha)

lemma inner_epoint (u : Space) (m : Fin 3) (s : ℝ) :
    ⟪u, epoint (pat u) m s⟫ = a * absum u - s * |u m| := by
  have key : ∀ l, u l * epoint (pat u) m s l = a * |u l| - (if l = m then s * |u m| else 0) := by
    intro l
    have := mul_vert_pat u l
    rw [vert_apply] at this
    simp only [epoint]
    by_cases h : l = m
    · subst h; simp only [if_true]
      by_cases hh : 0 ≤ u l
      · rw [pat_true hh, if_pos rfl, abs_of_nonneg hh]; ring
      · rw [pat_false hh]; simp only [Bool.false_eq_true, if_false]
        rw [abs_of_neg (not_le.mp hh)]; ring
    · simp only [h, if_false]; rw [this]; ring
  rw [inner_eq, key, key, key, absum]
  fin_cases m <;> simp <;> ring

lemma edge_real (A B d : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 < d)
    (h : ∀ s, 0 ≤ s → s ≤ 2 * a → d ≤ s * A ∨ d ≤ (2 * a - s) * B) : 2 * d ≤ a * (A + B) := by
  have ha := a_pos
  by_contra hc; push Not at hc
  rcases eq_or_lt_of_le (add_nonneg hA hB) with h0 | h0
  · have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := by linarith
    rcases h 0 le_rfl (by linarith) with h1 | h1 <;> simp [hA0, hB0] at h1 <;> linarith
  · set s := 2 * a * B / (A + B)
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 2 * a := by
      rw [div_le_iff₀ h0]; nlinarith
    have e1 : s * A = 2 * a * A * B / (A + B) := by simp only [s]; ring
    have e2 : (2 * a - s) * B = 2 * a * A * B / (A + B) := by
      simp only [s]; field_simp; ring
    have key : 2 * a * A * B / (A + B) < d := by
      rw [div_lt_iff₀ h0]; nlinarith [sq_nonneg (A - B)]
    rcases h s hs0 hs1 with h1 | h1 <;> linarith

lemma packs8_upper {d : ℝ} (h : Packs cube 8 d) : d ≤ 1 / 3 := by
  by_contra hd; push Not at hd
  have hd0 : 0 < d := by linarith
  have ha := a_pos
  obtain ⟨u, c, hu, hdisj⟩ := h
  -- depth gives c i ≤ a * absum (u i) - d
  have hc : ∀ i, c i ≤ a * absum (u i) - d := fun i => by
    obtain ⟨-, p, hp, hdp⟩ := hu i
    linarith [inner_le_absum (u i) p hp]
  have hcap : ∀ i x, x ∈ frontier cube → c i < ⟪u i, x⟫ → x ∈ cap cube (u i) (c i) :=
    fun i x hx hlt => ⟨hx, hlt⟩
  have hdj : ∀ i j, i ≠ j → ∀ x, x ∈ cap cube (u i) (c i) → x ∉ cap cube (u j) (c j) :=
    fun i j hij x hx => Set.disjoint_left.mp (hdisj hij) hx
  -- injectivity of the sign patterns
  have hinj : Function.Injective (fun i => pat (u i)) := by
    intro i j hij
    by_contra hne
    simp only at hij
    apply hdj i j hne (vert (pat (u i)))
    · exact hcap i _ (vert_frontier _) (by rw [inner_vert_pat]; linarith [hc i])
    · rw [hij]; exact hcap j _ (vert_frontier _) (by rw [inner_vert_pat]; linarith [hc j])
  have hbij : Function.Bijective (fun i => pat (u i)) := by
    rw [Fintype.bijective_iff_injective_and_card]; exact ⟨hinj, by simp⟩
  set e := Equiv.ofBijective _ hbij
  -- the neighbour of cap i across direction m
  let g : Fin 3 → Fin 8 → Fin 8 := fun m i => e.symm (flip (pat (u i)) m)
  have hg : ∀ m i, pat (u (g m i)) = flip (pat (u i)) m := fun m i => by
    exact e.apply_symm_apply (flip (pat (u i)) m)
  -- edge inequality
  have hedge : ∀ i m, 2 * d ≤ a * (|u i m| + |u (g m i) m|) := by
    intro i m
    apply edge_real _ _ _ (abs_nonneg _) (abs_nonneg _) hd0
    intro s hs0 hs1
    by_contra hcon; push Not at hcon
    have hne : i ≠ g m i := by
      intro hh
      have := hg m i
      rw [← hh] at this
      exact flip_ne _ _ this.symm
    have hx := epoint_frontier (pat (u i)) m s hs0 hs1
    apply hdj i (g m i) hne (epoint (pat (u i)) m s)
    · exact hcap i _ hx (by rw [inner_epoint]; linarith [hc i])
    · have heq : epoint (pat (u i)) m s = epoint (pat (u (g m i))) m (2 * a - s) := by
        rw [hg, epoint_flip]
      refine hcap (g m i) _ hx ?_
      rw [heq, inner_epoint]; linarith [hc (g m i)]
  -- g m is a permutation
  have hperm : ∀ m, Function.Bijective (g m) := by
    intro m
    have hinv : Function.Involutive (g m) := by
      intro i
      apply hinj
      simp only
      rw [hg, hg, flip_flip]
    exact hinv.bijective
  have hsum_perm : ∀ m, ∑ i, |u (g m i) m| = ∑ i, |u i m| := fun m =>
    Equiv.sum_comp (Equiv.ofBijective _ (hperm m)) (fun i => |u i m|)
  have htot : ∑ i, ∑ m, 2 * d ≤ ∑ i, ∑ m, a * (|u i m| + |u (g m i) m|) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun m _ => hedge i m
  have hrhs : ∑ i, ∑ m, a * (|u i m| + |u (g m i) m|) = 2 * a * ∑ i, absum (u i) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i m => a * |u (g m i) m|)]
    simp only [← Finset.mul_sum, hsum_perm]
    simp only [absum, Fin.sum_univ_three, Finset.sum_add_distrib]
    ring
  have hab : ∑ i, absum (u i) ≤ 8 * Real.sqrt 3 := by
    calc ∑ i, absum (u i) ≤ ∑ _i : Fin 8, Real.sqrt 3 :=
          Finset.sum_le_sum fun i _ => absum_le _ (hu i).1
      _ = 8 * Real.sqrt 3 := by simp
  rw [hrhs] at htot
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  have := a_mul_sqrt
  have h2 : 2 * a * ∑ i, absum (u i) ≤ 2 * a * (8 * Real.sqrt 3) :=
    mul_le_mul_of_nonneg_left hab (by positivity)
  simp only [Nat.cast_ofNat] at htot
  nlinarith

end OMA_Helpers_mo_154900

open OMA_Helpers_mo_154900 in
theorem OMA.solution : type_of% @OMA.S_mo_154900.main :=
  ⟨circum, ⟨packs2_one, fun _ h => packs2_upper h⟩, ⟨packs8_third, fun _ h => packs8_upper h⟩⟩
