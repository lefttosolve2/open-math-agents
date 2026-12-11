import OMAStatements.S_mo_315285

open OMA.S_mo_315285
open Filter Set
open scoped Topology

namespace OMA.P_mo_315285

lemma bounds : 0 < stable ∧ stable < 1 ∧ 1 < unstable := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h' := Real.sqrt_nonneg (5:ℝ)
  have hlt : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hgt : 1 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold stable unstable
  exact ⟨by linarith, by linarith, by linarith⟩

lemma stable_poly : stable ^ 2 - 3 * stable + 1 = 0 := by
  unfold stable
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

lemma unstable_poly : unstable ^ 2 - 3 * unstable + 1 = 0 := by
  unfold unstable
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

lemma circle_dist (a b : ℝ) (h : dist a b < 1/2) :
    dist (a : UnitAddCircle) (b : UnitAddCircle) = dist a b := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, Real.dist_eq]
  apply (AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) (by norm_num)).2
  rw [Real.dist_eq] at h
  simpa using h.le

lemma local_dist (x y : V) (h : dist x y < 1/2) :
    dist (project x) (project y) = dist x y := by
  simp only [Prod.dist_eq, max_lt_iff] at h
  simp only [project, Prod.dist_eq, circle_dist _ _ h.1.1, circle_dist _ _ h.1.2,
    circle_dist _ _ h.2.1, circle_dist _ _ h.2.2]

lemma project_zero : project 0 = 0 := by
  simp [project, AddCircle.coe_zero]

lemma project_add (x y : V) : project (x+y) = project x + project y := by
  simp [project, AddCircle.coe_add]

lemma project_sub (x y : V) : project (x-y) = project x - project y := by
  simp [project, AddCircle.coe_sub]

lemma project_dyn (x : V) : project (dynamics x) = dynamics (project x) := by
  simp [project, dynamics, cat, AddCircle.coe_add]

lemma cat_line (r t : ℝ) (h : r^2 - 3*r + 1 = 0) :
    cat (eigenline r t) = eigenline r (r*t) := by
  apply Prod.ext
  · simp [cat, eigenline]; ring
  · simp [cat, eigenline]
    linear_combination -t * h

lemma cat_add_real (x y : ℝ × ℝ) : cat (x+y) = cat x + cat y := by
  apply Prod.ext <;> simp [cat] <;> ring

lemma mix_bij : Function.Bijective
    (fun p : ℝ × ℝ => eigenline stable p.1 + eigenline unstable p.2) := by
  have hn : unstable - stable ≠ 0 := by linarith [bounds.2.1, bounds.2.2]
  constructor
  · intro p q h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [eigenline] at h1 h2
    have hh : (unstable-stable) * (p.2-q.2) = 0 := by
      linear_combination h2 - (stable-1)*h1
    have he : p.2 = q.2 := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn)
    exact Prod.ext (by linarith) he
  · intro p
    let b := (p.2 - (stable-1)*p.1)/(unstable-stable)
    refine ⟨(p.1-b,b), Prod.ext ?_ ?_⟩
    · simp [eigenline]
    · simp [eigenline, b]
      field_simp
      <;> ring

lemma eig_bij : Function.Bijective eigencoords := by
  constructor
  · intro x y h
    have a : (x.1.1,x.2.1) = (y.1.1,y.2.1) := mix_bij.1 (congrArg Prod.fst h)
    have b : (x.1.2,x.2.2) = (y.1.2,y.2.2) := mix_bij.1 (congrArg Prod.snd h)
    have aa := congrArg Prod.fst a
    have ab := congrArg Prod.snd a
    have ba := congrArg Prod.fst b
    have bb := congrArg Prod.snd b
    exact Prod.ext (Prod.ext aa ba) (Prod.ext ab bb)
  · intro y
    obtain ⟨a, ha⟩ := mix_bij.2 y.1
    obtain ⟨b, hb⟩ := mix_bij.2 y.2
    exact ⟨((a.1,b.1),(a.2,b.2)), Prod.ext ha hb⟩

lemma weak_dist (t : ℝ) (ht : 0 ≤ t) :
    dist ((0,eigenline stable t) : V) 0 = t := by
  have hs : |stable-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [bounds.1, bounds.2.1])
  simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_self, eigenline,
    Real.dist_eq, sub_zero, abs_of_nonneg ht, abs_mul]
  have h := mul_le_mul_of_nonneg_right hs ht
  simp only [one_mul] at h
  rw [max_eq_left h, max_eq_right ht]

lemma weak_iter (t : ℝ) (n : ℕ) :
    (dynamics^[n]) (project (0,eigenline stable t)) =
      project (0,eigenline stable (stable^n*t)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← project_dyn]
    simp only [dynamics, cat_line _ _ stable_poly]
    congr 2
    · simp [cat]
    · ring

lemma orbit_zero (n : ℕ) : (dynamics^[n]) (0 : Torus) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [dynamics, cat]

lemma counter : ¬ ∃ r : Torus → ℝ, Measurable r ∧ (∀ p, 0 < r p) ∧
      {q | dist q 0 < r 0 ∧ hasNegativeRate q} ⊆ strongLeaf := by
  rintro ⟨r, _, hr, hsub⟩
  let t := min (r 0 / 2) (1/4)
  have ht : 0 < t := lt_min (by linarith [hr 0]) (by norm_num)
  have ht' : t < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have htr : t < r 0 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hr 0])
  have hs := bounds.1
  have hd (n : ℕ) : dist ((dynamics^[n]) (project (0,eigenline stable t)))
      ((dynamics^[n]) (0 : Torus)) = stable^n*t := by
    have hp : 0 ≤ stable^n*t := by positivity
    have hle : stable^n*t ≤ t := by
      simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hs.le bounds.2.1.le : stable^n ≤ 1) ht.le
    have hh : dist ((0,eigenline stable (stable^n*t)) : V) 0 < 1/2 := by
      rw [weak_dist _ hp]
      exact hle.trans_lt ht'
    rw [weak_iter, orbit_zero, ← project_zero, local_dist _ _ hh, weak_dist _ hp]
  have hrate : hasNegativeRate (project (0,eigenline stable t)) := by
    right
    refine ⟨Real.log stable, Real.log_neg bounds.1 bounds.2.1, ?_⟩
    have hh : Tendsto (fun n : ℕ => Real.log stable + Real.log t / n) atTop
        (𝓝 (Real.log stable)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log t))
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by positivity
    change Real.log stable + Real.log t / n = Real.log (dist _ _) / n
    rw [hd, Real.log_mul (pow_ne_zero _ bounds.1.ne') ht.ne', Real.log_pow]
    field_simp
  have he0 : dist (project (0,eigenline stable t)) 0 = t := by simpa using hd 0
  have hmem := hsub (show project (0,eigenline stable t) ∈
    {q | dist q 0 < r 0 ∧ hasNegativeRate q} from
      ⟨he0.trans_lt htr, hrate⟩)
  obtain ⟨u, hu⟩ := hmem
  have hz : (t : UnitAddCircle) = 0 := by
    have he := congrArg (fun p : Torus => p.2.1) hu
    simpa [project, eigenline, AddCircle.coe_zero] using he.symm
  have hc := circle_dist t 0 (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht])
  rw [hz, AddCircle.coe_zero, dist_self, Real.dist_eq, sub_zero, abs_of_pos ht] at hc
  linarith

end OMA.P_mo_315285

open OMA.P_mo_315285

theorem OMA.solution : type_of% @OMA.S_mo_315285.main := by
  refine ⟨isCompact_univ, ?_, ?_, local_dist, ?_, ?_, ?_, ?_, ?_, project_dyn, ?_, eig_bij, ?_, ?_, counter⟩
  · intro ⟨⟨a,b⟩,⟨c,d⟩⟩
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨d,rfl⟩ := QuotientAddGroup.mk_surjective d
    exact ⟨((a,b),(c,d)), rfl⟩
  · have h : IsOpenMap (fun x : ℝ => (x : UnitAddCircle)) := QuotientAddGroup.isOpenMap_coe
    exact (h.prodMap h).prodMap (h.prodMap h)
  · intro x y h z
    rw [project_add, project_sub, h, sub_self, add_zero]
  · unfold dynamics cat; fun_prop
  · unfold inverse invCat; fun_prop
  · intro x
    apply Prod.ext <;> apply Prod.ext <;> simp [inverse, dynamics, cat, invCat] <;> abel
  · intro x
    apply Prod.ext <;> apply Prod.ext <;> simp [inverse, dynamics, cat, invCat] <;> abel
  · intro x
    simp [project, inverse, invCat, AddCircle.coe_add, AddCircle.coe_sub]
  · intro x
    simp only [dynamics, eigencoords, cat_add_real, cat_line _ _ stable_poly,
      cat_line _ _ unstable_poly]
    congr 3 <;> ring
  · obtain ⟨hs, hs', hu⟩ := bounds
    exact ⟨by positivity, by nlinarith, hs', hu, by nlinarith⟩
