import OMAStatements.S_mo_315285
import Mathlib

-- Problem: mo-315285
-- Upstream: https://mathoverflow.net/questions/315285
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_315285

open OMA.S_mo_315285
open Filter Set
open scoped Topology

lemma project_zero : project 0 = 0 := by
  simp [project]

lemma project_add (x y : V) : project (x + y) = project x + project y := by
  simp [project]

lemma project_sub (x y : V) : project (x - y) = project x - project y := by
  simp [project]

lemma project_surj : Function.Surjective project := by
  have h : Function.Surjective (fun x : ℝ => (x : UnitAddCircle)) :=
    QuotientAddGroup.mk_surjective
  exact (h.prodMap h).prodMap (h.prodMap h)

lemma project_open : IsOpenMap project := by
  have h : IsOpenMap (fun x : ℝ => (x : UnitAddCircle)) :=
    QuotientAddGroup.isOpenMap_coe
  exact (h.prodMap h).prodMap (h.prodMap h)

lemma circle_dist (x y : ℝ) (h : dist x y < 1 / 2) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = dist x y := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, Real.dist_eq]
  apply (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr
  simpa [Real.dist_eq] using h.le

lemma project_dist (x y : V) (h : dist x y < 1 / 2) :
    dist (project x) (project y) = dist x y := by
  simp only [Prod.dist_eq, max_lt_iff] at h
  simp only [project, Prod.dist_eq, circle_dist _ _ h.1.1, circle_dist _ _ h.1.2,
    circle_dist _ _ h.2.1, circle_dist _ _ h.2.2]

lemma proj_trans (x y : V) (h : project x = project y) (z : V) :
    project (z + (y - x)) = project z := by
  rw [project_add, project_sub, h, sub_self, add_zero]

lemma inv_cat {G : Type*} [AddCommGroup G] (x : G × G) : invCat (cat x) = x := by
  rcases x with ⟨a, b⟩
  simp only [cat, invCat, Prod.mk.injEq]
  constructor <;> abel

lemma cat_inv {G : Type*} [AddCommGroup G] (x : G × G) : cat (invCat x) = x := by
  rcases x with ⟨a, b⟩
  simp only [cat, invCat, Prod.mk.injEq]
  constructor <;> abel

lemma dyn_proj (x : V) : project (dynamics x) = dynamics (project x) := by
  simp [project, dynamics, cat]

lemma inv_proj (x : V) : project (inverse x) = inverse (project x) := by
  simp [project, inverse, invCat]

lemma roots_bounds : 0 < stable ∧ stable < 1 ∧ 1 < unstable := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  have h1 : 1 < Real.sqrt 5 := by nlinarith
  have h3 : Real.sqrt 5 < 3 := by nlinarith
  unfold stable unstable
  constructor
  · linarith
  constructor <;> linarith

lemma roots_poly : stable ^ 2 - 3 * stable + 1 = 0 ∧ unstable ^ 2 - 3 * unstable + 1 = 0 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold stable unstable
  constructor <;> nlinarith

lemma root_scale (r t : ℝ) (h : r ^ 2 - 3 * r + 1 = 0) :
    cat (eigenline r t) = eigenline r (r * t) := by
  simp only [cat, eigenline, Prod.mk.injEq]
  constructor
  · ring
  · linear_combination -t * h

lemma cat_add_real (x y : ℝ × ℝ) : cat (x + y) = cat x + cat y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp only [cat, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

lemma eig_dyn (x : V) : dynamics (eigencoords x) =
    eigencoords ((stable ^ 2 * x.1.1, stable * x.1.2),
      (unstable ^ 2 * x.2.1, unstable * x.2.2)) := by
  simp only [dynamics, eigencoords, cat_add_real, root_scale _ _ roots_poly.1,
    root_scale _ _ roots_poly.2, pow_two, mul_assoc]

lemma mix_inj {a b c d : ℝ}
    (h : eigenline stable a + eigenline unstable b =
        eigenline stable c + eigenline unstable d) : a = c ∧ b = d := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change a + b = c + d at h₁
  change (stable - 1) * a + (unstable - 1) * b =
    (stable - 1) * c + (unstable - 1) * d at h₂
  have hne : unstable - stable ≠ 0 := by
    have := roots_bounds
    linarith [this.2.1, this.2.2]
  have hh : (unstable - stable) * (b - d) = 0 := by
    linear_combination h₂ - (stable - 1) * h₁
  have hb : b = d := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hne)
  exact ⟨by linarith, hb⟩

lemma mix_surj (x : ℝ × ℝ) :
    ∃ a b : ℝ, eigenline stable a + eigenline unstable b = x := by
  have hne : unstable - stable ≠ 0 := by
    have := roots_bounds
    linarith [this.2.1, this.2.2]
  let b := (x.2 - (stable - 1) * x.1) / (unstable - stable)
  refine ⟨x.1 - b, b, ?_⟩
  apply Prod.ext
  · change x.1 - b + b = x.1
    ring
  · change (stable - 1) * (x.1 - b) + (unstable - 1) * b = x.2
    dsimp [b]
    field_simp
    ring

lemma eig_bij : Function.Bijective eigencoords := by
  constructor
  · intro x y h
    have h₁ := mix_inj (congrArg Prod.fst h)
    have h₂ := mix_inj (congrArg Prod.snd h)
    exact Prod.ext (Prod.ext h₁.1 h₂.1) (Prod.ext h₁.2 h₂.2)
  · intro x
    obtain ⟨a, b, hab⟩ := mix_surj x.1
    obtain ⟨c, d, hcd⟩ := mix_surj x.2
    exact ⟨((a, c), (b, d)), Prod.ext hab hcd⟩

noncomputable def weak (t : ℝ) : V := (0, eigenline stable t)

lemma weak_zero : weak 0 = 0 := by
  simp [weak, eigenline]

lemma weak_dyn (t : ℝ) : dynamics (weak t) = weak (stable * t) := by
  simp only [dynamics, weak, root_scale _ _ roots_poly.1]
  simp [cat]

lemma weak_iter (n : ℕ) (t : ℝ) :
    (dynamics^[n]) (project (weak t)) = project (weak (stable ^ n * t)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← dyn_proj, weak_dyn, pow_succ']
    ring_nf

lemma weak_dist (t : ℝ) (ht : 0 ≤ t) :
    dist (weak t) 0 = t := by
  have h := roots_bounds
  have hneg : (stable - 1) * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [h.2.1]) ht
  have hle : -((stable - 1) * t) ≤ t := by nlinarith [mul_nonneg h.1.le ht]
  change max (dist (0 : ℝ × ℝ) 0) (max (dist t 0) (dist ((stable - 1) * t) 0)) = t
  rw [dist_self, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg ht,
    abs_of_nonpos hneg, max_eq_left hle, max_eq_right ht]

lemma weak_proj_dist (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1 / 2) :
    dist (project (weak t)) 0 = t := by
  rw [← project_zero, project_dist, weak_dist t ht]
  rwa [weak_dist t ht]

lemma weak_rate (t : ℝ) (ht : 0 < t) (ht' : t < 1 / 2) :
    hasNegativeRate (project (weak t)) := by
  obtain ⟨hs, hs', _⟩ := roots_bounds
  have hz (n : ℕ) : (dynamics^[n]) (0 : Torus) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ih, dynamics, cat]
  have hd (n : ℕ) : dist ((dynamics^[n]) (project (weak t))) ((dynamics^[n]) 0) =
      stable ^ n * t := by
    rw [weak_iter, hz]
    apply weak_proj_dist
    · positivity
    · have hp : stable ^ n ≤ 1 := pow_le_one₀ hs.le hs'.le
      exact (mul_le_of_le_one_left ht.le hp).trans_lt ht'
  right
  refine ⟨Real.log stable, Real.log_neg hs hs', ?_⟩
  have hlim : Tendsto (fun n : ℕ => Real.log stable + Real.log t / (n : ℝ))
      atTop (𝓝 (Real.log stable)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log t)).const_add (Real.log stable)
  apply hlim.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  rw [hd, Real.log_mul (pow_ne_zero _ hs.ne') ht.ne', Real.log_pow]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

lemma no_radius :
    ¬ ∃ r : Torus → ℝ, Measurable r ∧ (∀ p, 0 < r p) ∧
      {q | dist q 0 < r 0 ∧ hasNegativeRate q} ⊆ strongLeaf := by
  rintro ⟨r, _, hr, hsub⟩
  let t := min (r 0 / 2) (1 / 4)
  have ht : 0 < t := lt_min (by linarith [hr 0]) (by norm_num)
  have ht' : t < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have htr : t < r 0 := (min_le_left _ _).trans_lt (by linarith [hr 0])
  have hd := weak_proj_dist t ht.le ht'
  have hmem : project (weak t) ∈ strongLeaf :=
    hsub ⟨hd.trans_lt htr, weak_rate t ht ht'⟩
  obtain ⟨u, hu⟩ := hmem
  have h := congrArg Prod.snd hu
  have hzero : project (weak t) = 0 := by
    apply Prod.ext
    · simp [project, weak]
    · simpa [project] using h.symm
  rw [hzero, dist_self] at hd
  linarith

end OMA.Aux_mo_315285

theorem OMA.solution : type_of% @OMA.S_mo_315285.main := by
  open OMA.S_mo_315285 OMA.Aux_mo_315285 in
  refine ⟨isCompact_univ, project_surj, project_open, project_dist, proj_trans, ?_, ?_, ?_, ?_,
    dyn_proj, inv_proj, eig_bij, eig_dyn, ?_, no_radius⟩
  · unfold dynamics cat
    fun_prop
  · unfold inverse invCat
    fun_prop
  · intro x
    simp [inverse, dynamics, inv_cat]
  · intro x
    simp [inverse, dynamics, cat_inv]
  · obtain ⟨hs, hs', hu⟩ := roots_bounds
    exact ⟨sq_pos_of_pos hs, by nlinarith [mul_pos hs (sub_pos.mpr hs')],
      hs', hu, by nlinarith [mul_pos (show 0 < unstable by linarith) (sub_pos.mpr hu)]⟩
