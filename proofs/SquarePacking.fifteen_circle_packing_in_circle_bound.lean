import FormalConjectures.Wikipedia.SquarePacking

/-!
An explicit fifteen-disk packing, using a central regular pentagon of side two
and ten outer centers in five pairs. Put t = sqrt(5) and a = sqrt(1 + 2/t).
The central pentagon has vertices (1,a), (-1,a), (-(t+1)/2,a*(t-3)/2),
(0,a*(1-t)), and ((t+1)/2,a*(t-3)/2). Each outer pair is obtained by moving
both endpoints of an edge outward by two units along its unit normal.

All coordinates are polynomial in t and a with rational coefficients.
The identities t^2 = 5 and a^2 = 1 + 2*t/5 reduce the distance checks to
polynomial inequalities. The resulting centers have norm at most
sqrt(6 + 2/t + 4*a), so translating the open unit disk gives the target.

Construction: Graham, Lubachevsky, Nurmela, and Ostergard,
Dense packings of congruent circles in a circle (1998), Figure 2.
Credit: @rleshner for the coordinate construction and algebraic certificates.
We pass to metric balls to establish separation and containment by center distances.
-/

namespace OMA.Packing15
open SquarePacking

noncomputable def cx (t a : ℝ) : Fin 15 → ℝ :=
  ![1, -1, -(t+1)/2, 0, (t+1)/2,
    1, a*(t-5)/2-1, a*(5-3*t)/2-(t+1)/2,
    a*(3*t-5)/2, a*(5-t)/2+(t+1)/2,
    -1, a*(t-5)/2-(t+1)/2, a*(5-3*t)/2,
    a*(3*t-5)/2+(t+1)/2, a*(5-t)/2+1]

noncomputable def cy (t a : ℝ) : Fin 15 → ℝ :=
  ![a, a, a*(t-3)/2, a*(1-t), a*(t-3)/2,
    a+2, a+(t-1)/2, a*(t-3)/2-(t+1)/2,
    a*(1-t)-(t+1)/2, a*(t-3)/2+(t-1)/2,
    a+2, a*(t-3)/2+(t-1)/2, a*(1-t)-(t+1)/2,
    a*(t-3)/2-(t+1)/2, a+(t-1)/2]

set_option maxHeartbeats 8000000 in
lemma separated (t a : ℝ) (ht : t^2 = 5) (ha : a^2 = 1+2*t/5)
    (ht0 : 0 ≤ t) (ht3 : t ≤ 3) (ha0 : 0 ≤ a) :
    ∀ i j : Fin 15, i ≠ j → 4 ≤ (cx t a i-cx t a j)^2+(cy t a i-cy t a j)^2 := by
  have hat : a*t ≤ 3*a := by nlinarith
  intro i j hij
  fin_cases i <;> fin_cases j <;> try { norm_num at hij }
  all_goals norm_num [cx, cy]
  all_goals ring_nf
  all_goals try simp only [ht, ha]
  all_goals ring_nf
  all_goals try simp only [ht]
  all_goals nlinarith only [ht0, ht3, ha0, hat]

set_option maxHeartbeats 2000000 in
lemma bounded (t a : ℝ) (ht : t^2 = 5) (ha : a^2 = 1+2*t/5)
    (ha0 : 0 ≤ a) (i : Fin 15) :
    (cx t a i)^2+(cy t a i)^2 ≤ 6+2*t/5+4*a := by
  fin_cases i <;> norm_num [cx, cy] <;>
    ring_nf <;> (try simp only [ht, ha]) <;> ring_nf <;> (try simp only [ht]) <;>
    nlinarith only [ha0]

lemma circle_ball (r : NNReal) : SquarePacking.Circle r = Metric.ball 0 (r : ℝ) := by
  ext p
  simp [SquarePacking.Circle, Metric.mem_ball, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [← Real.sqrt_lt_sqrt_iff (by positivity), Real.sqrt_sq r.coe_nonneg]

lemma L (t a r : NNReal) (ht : t^2 = 5) (ha : a^2 = 1+2/t) (hr : r^2 = 6+2/t+4*a) :
    Nonempty (Packing 15 UnitCircle (SquarePacking.Circle (1+r))) := by
  have ht' : (t:ℝ)^2 = 5 := by exact_mod_cast ht
  have h5 : (2:ℝ)/t = 2*t/5 := by grind
  have ha' : (a:ℝ)^2 = 1+2*t/5 := by linarith
  have s := separated t a ht' ha' t.2 (by nlinarith [t.2]) a.2
  have b := bounded t a ht' ha' a.2
  let center (i : Fin 15) : EuclideanSpace ℝ (Fin 2) := !₂[cx t a i, cy t a i]
  have image_disk (i) : IsometryEquiv.addRight (center i) '' UnitCircle = Metric.ball (center i) 1 := by
    rw [UnitCircle, circle_ball, IsometryEquiv.image_ball]
    simp
  refine ⟨⟨fun i => IsometryEquiv.addRight (center i), ?_, ?_⟩⟩
  · intro i j hij
    rw [image_disk, image_disk]
    apply Metric.ball_disjoint_ball
    apply (sq_le_sq₀ (by norm_num) dist_nonneg).mp
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    norm_num [center, Real.dist_eq, sq_abs]
    exact s i j hij
  · intro i
    rw [image_disk, circle_ball]
    apply Metric.ball_subset_ball'
    simp [EuclideanSpace.norm_eq, center, Fin.sum_univ_two, Real.sqrt_le_iff]
    nlinarith [b i]

end OMA.Packing15

open OMA.Packing15

theorem OMA.solution : type_of% @SquarePacking.fifteen_circle_packing_in_circle_bound :=
  L _ _ _ (NNReal.sq_sqrt _) (NNReal.sq_sqrt _) (NNReal.sq_sqrt _)
