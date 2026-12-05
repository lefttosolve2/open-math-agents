import OMAStatements.S_mo_349164

noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace OMA.S_mo_349164

section
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]

theorem radial {i : E → X} (hi : Isometry i) (u : X → X) (hc : ConeLaw (i 0) u)
    (v : X) (h : E) (t : ℝ) (ht : 0 ≤ t) :
    pairing (i 0) (i (t • h)) v = t * pairing (i 0) (i h) v := by
  by_cases hz : h = 0
  · simp [hz,pairing,dist_comm v (i 0)]
  by_cases ts : t = 0
  · simp [ts,pairing,dist_comm v (i 0)]
  have tn : 0 < t := lt_of_le_of_ne ht (Ne.symm ts)
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr hz
  have len : dist (i h) (i 0) = ‖h‖ := by rw [hi.dist_eq,dist_zero_right]
  have lens : dist (i (t • h)) (i 0) = t*‖h‖ := by
    rw [hi.dist_eq,dist_zero_right,norm_smul,Real.norm_of_nonneg ht]
  have bet : dist (i (t • h)) (i h) ^2 = (t*‖h‖ - ‖h‖)^2 := by
    rw [hi.dist_eq,dist_eq_norm,show t • h - h = (t-1) • h by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have eq := hc (i (t • h)) (i h)
  rw [lens,len,bet] at eq
  have hp : 0 < t*‖h‖ * ‖h‖ := by positivity
  have z : dist (u (i (t • h))) (u (i h)) = 0 := by
    by_contra ne
    have pos : 0 < t*‖h‖*‖h‖ * dist (u (i (t • h))) (u (i h))^2 :=
      mul_pos hp (sq_pos_of_ne_zero ne)
    linarith
  have same := dist_eq_zero.mp z
  have A := hc (i (t • h)) v
  have B := hc (i h) v
  rw [lens,same] at A
  rw [len] at B
  unfold pairing
  rw [A,B,lens,len]
  ring

theorem flat_pair {i : E → X} (hi : Isometry i) (h p : E) :
    pairing (i 0) (i h) (i p) = inner ℝ h p := by
  simp [pairing,hi.dist_eq,dist_eq_norm,norm_sub_sq_real]

theorem at_zero (A B : ℝ) (h : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ A+t*B) : 0 ≤ A := by
  have ht : Tendsto (fun t : ℝ => A+t*B) (𝓝[>] 0) (𝓝 (A+0*B)) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt
  apply ge_of_tendsto (by simpa using ht)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t ht'
  exact h t ht'
end

section
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]

theorem pythag {i : E → X} (hi : Isometry i) (cat : CATComparison X)
    (v : X) (p : E) (nearest : ∀ h, dist v (i p) ≤ dist v (i h)) (h : E) :
    dist v (i p)^2 + ‖h-p‖^2 ≤ dist v (i h)^2 := by
  let A := dist v (i h)^2-dist v (i p)^2-‖h-p‖^2
  have hh : 0 ≤ A := by
    apply at_zero A (‖h-p‖^2)
    intro t ht
    let m := p+t • (h-p)
    have hp : dist (i p) (i h) = ‖h-p‖ := by rw [hi.dist_eq,dist_comm,dist_eq_norm]
    have hl : dist (i p) (i m) = t*dist (i p) (i h) := by
      rw [hi.dist_eq,dist_comm,dist_eq_norm,hp]
      simp [m,norm_smul,Real.norm_of_nonneg ht.1.le]
    have hr : dist (i m) (i h) = (1-t)*dist (i p) (i h) := by
      rw [hi.dist_eq,dist_comm,dist_eq_norm,hp]
      have eq : h-m = (1-t) • (h-p) := by dsimp [m];module
      rw [eq,norm_smul,Real.norm_of_nonneg (by linarith [ht.2])]
    have comp := cat (i p) (i h) (i m) v t ht.1.le ht.2.le hl hr
    have low := pow_le_pow_left₀ dist_nonneg (nearest m) 2
    rw [hp] at comp
    have v0 : 0 ≤ t*(A+t*‖h-p‖^2) := by dsimp [A];nlinarith only [low,comp]
    exact nonneg_of_mul_nonneg_right v0 ht.1
  dsimp [A] at hh
  linarith

theorem split_at_projection {i : E → X} (hi : Isometry i) (u : X → X) (hc : ConeLaw (i 0) u)
    (v : X) (p : E) (nearest : ∀ h, dist v (i p) ≤ dist v (i h)) :
    dist v (i 0)^2 = dist v (i p)^2 + ‖p‖^2 := by
  let B := pairing (i 0) (i p) v
  let S := ‖p‖^2
  have law (t : ℝ) (ht : 0 ≤ t) :
      dist v (i (t • p))^2 = dist v (i 0)^2 + t^2*S - 2*t*B := by
    have hh := radial hi u hc v p t ht
    change pairing (i 0) (i (t • p)) v = t * B at hh
    unfold pairing at hh
    rw [hi.dist_eq,dist_zero_right,norm_smul,Real.norm_of_nonneg ht,dist_comm (i (t • p)) v] at hh
    dsimp [S];nlinarith only [hh]
  have at1 := law 1 (by norm_num)
  simp only [one_smul,one_pow,one_mul,mul_one] at at1
  have near (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ (t-1)*( (t+1)*S-2*B ) := by
    have hh := pow_le_pow_left₀ dist_nonneg (nearest (t • p)) 2
    rw [law t ht,at1] at hh
    nlinarith only [hh]
  have plus : 0 ≤ 2*S-2*B := by
    apply at_zero _ S
    intro t ht
    have hh := near (1+t) (by linarith [ht.1])
    have h : 0 ≤ t*((2*S-2*B)+t*S) := by nlinarith only [hh]
    exact nonneg_of_mul_nonneg_right h ht.1
  have minus : 0 ≤ 2*B-2*S := by
    apply at_zero _ S
    intro t ht
    have hh := near (1-t) (by linarith [ht.2])
    have h : 0 ≤ t*((2*B-2*S)+t*S) := by nlinarith only [hh]
    exact nonneg_of_mul_nonneg_right h ht.1
  change dist v (i 0)^2 = dist v (i p)^2+S
  linarith
end

section
theorem plane_dist {E : Type*} [NormedAddCommGroup E] (a b : E) :
    dist (plane a) (plane b) = dist a b := by
  change dist (WithLp.toLp 1 (a,(0:ℝ))) (WithLp.toLp 1 (b,0)) = _
  rw [WithLp.prod_dist_eq_of_L1]
  change dist a b + dist (0:ℝ) 0 = _
  simp

theorem ray_dist {E : Type*} [NormedAddCommGroup E] (h : E) :
    dist (rayPoint E) (plane h) = ‖h‖+1 := by
  change dist (WithLp.toLp 1 ((0:E),(1:ℝ))) (WithLp.toLp 1 (h,0)) = _
  rw [WithLp.prod_dist_eq_of_L1]
  change dist (0:E) h + dist (1:ℝ) 0 = _
  simp

theorem wedge_values (E : Type*) [NormedAddCommGroup E] :
    Isometry (@plane E _) ∧
    (∀ h : E, dist (rayPoint E) (plane 0) ≤ dist (rayPoint E) (plane h)) ∧
    ∀ h : E, pairing (plane 0) (plane h) (rayPoint E) = -‖h‖ ∧
      pairing (plane 0) (plane h) (plane 0) = 0 := by
  refine ⟨Isometry.of_dist_eq plane_dist, ?_, ?_⟩
  · intro h
    simp [ray_dist]
  · intro h
    constructor
    · unfold pairing
      rw [plane_dist,dist_comm (plane h) (rayPoint E),ray_dist,ray_dist]
      simp only [dist_zero_right,norm_zero,zero_add]
      ring
    · simp [pairing]
end

section
theorem gap {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]
    {i : E → X} (hi : Isometry i) (u : X → X) (hc : ConeLaw (i 0) u)
    (v : X) (p : E) (nearest : ∀ h, dist v (i p) ≤ dist v (i h)) (h : E) :
    2*(pairing (i 0) (i h) (i p)-pairing (i 0) (i h) v) =
      dist v (i h)^2-(dist v (i p)^2+‖h-p‖^2) := by
  have hsplit := split_at_projection hi u hc v p nearest
  have dp : dist (i p) (i 0) = ‖p‖ := by rw [hi.dist_eq,dist_zero_right]
  have dhp : dist (i h) (i p) = ‖h-p‖ := by rw [hi.dist_eq,dist_eq_norm]
  unfold pairing
  rw [dp,dhp,dist_comm (i h) v]
  linarith

theorem full : ∀ (E X : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]
    (i : E → X) (_ : Isometry i) (u : X → X) (_ : ConeLaw (i 0) u)
    (_ : CATComparison X) (v : X) (p : E) (_ : ∀ h, dist v (i p) ≤ dist v (i h)),
    (dist v (i 0)^2 = dist v (i p)^2 + ‖p‖^2) ∧
    (∀ h : E, pairing (i 0) (i h) (i p) = inner ℝ h p ∧
      pairing (i 0) (i h) v ≤ inner ℝ h p ∧ inner ℝ h p ≤ -pairing (i 0) (i (-h)) v ∧
      2*(pairing (i 0) (i h) (i p)-pairing (i 0) (i h) v) =
        dist v (i h)^2-(dist v (i p)^2+‖h-p‖^2)) ∧
    (Isometry (@plane E _) ∧
      (∀ h : E, dist (rayPoint E) (plane 0) ≤ dist (rayPoint E) (plane h)) ∧
      ∀ h : E, pairing (plane 0) (plane h) (rayPoint E) = -‖h‖ ∧
        pairing (plane 0) (plane h) (plane 0) = 0) := by
  intro E X _ _ _ i hi u hc cat v p nearest
  have lo (h : E) : pairing (i 0) (i h) v ≤ inner ℝ h p := by
    have g := gap hi u hc v p nearest h
    rw [flat_pair hi] at g
    linarith [pythag hi cat v p nearest h]
  refine ⟨split_at_projection hi u hc v p nearest, ?_, wedge_values E⟩
  intro h
  have upper := lo (-h)
  rw [inner_neg_left] at upper
  exact ⟨flat_pair hi h p,lo h,by linarith,gap hi u hc v p nearest h⟩
end

end OMA.S_mo_349164

theorem OMA.solution : type_of% @OMA.S_mo_349164.main := by
  exact OMA.S_mo_349164.full
