import OMAStatements.S_mo_485417
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
/-- Triangle inequalities give the law-of-cosines bounds and an explicit planar model; the
net relation dist x (ι v) ≤ ε is the GH correspondence; the chord identity is the half-angle
formula and the error bound is sin t ≥ t - t³/6. -/
theorem OMA.solution : type_of% @OMA.S_mo_485417.main := by
  open OMA.S_mo_485417 in
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro X _ x y z hxy hxz
    have ha : 0 < dist x y := dist_pos.2 hxy
    have hb : 0 < dist x z := dist_pos.2 hxz
    have t1 := dist_triangle y x z
    have t2 := dist_triangle x z y
    have t3 := dist_triangle x y z
    rw [dist_comm y x] at t1
    rw [dist_comm z y] at t2
    set a := dist x y
    set b := dist x z
    set c := dist y z
    have hc : 0 ≤ c := dist_nonneg
    have hab : 0 < 2 * a * b := by positivity
    have k1 : -1 ≤ compCos a b c := by
      unfold compCos
      rw [le_div_iff₀ hab]
      nlinarith
    have k2 : compCos a b c ≤ 1 := by
      unfold compCos
      rw [div_le_iff₀ hab]
      nlinarith
    refine ⟨k1, k2, Real.arccos_nonneg _, Real.arccos_le_pi _, ?_⟩
    set k := compCos a b c with hk
    have hk2 : 2 * a * b * k = a ^ 2 + b ^ 2 - c ^ 2 := by
      rw [hk]; unfold compCos; field_simp
    have h1k : 0 ≤ 1 - k ^ 2 := by nlinarith
    refine ⟨(a, 0), (b * k, b * Real.sqrt (1 - k ^ 2)), ?_, ?_, ?_⟩
    · unfold euclidDist2
      simp only [sub_zero, zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, neg_sq]
      exact Real.sqrt_sq ha.le
    · unfold euclidDist2
      have : (0 - b * k) ^ 2 + (0 - b * Real.sqrt (1 - k ^ 2)) ^ 2 = b ^ 2 := by
        have := Real.sq_sqrt h1k
        nlinarith
      rw [this]
      exact Real.sqrt_sq hb.le
    · unfold euclidDist2
      have : (a - b * k) ^ 2 + (0 - b * Real.sqrt (1 - k ^ 2)) ^ 2 = c ^ 2 := by
        have := Real.sq_sqrt h1k
        nlinarith
      rw [this]
      exact Real.sqrt_sq hc
  · intro a b c' c ha hb hc' hcc
    unfold compAngle
    apply Real.arccos_le_arccos
    unfold compCos
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  · intro X _ k hk o p α hα hsum
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hα i)
    linarith
  · intro X V _ _ ι ε η hε hη hnet hη'
    refine ⟨{q | dist q.1 (ι q.2) ≤ ε}, ?_, ?_, ?_⟩
    · intro x
      exact hnet x
    · intro v
      exact ⟨ι v, by simp [hε]⟩
    · intro x x' v v' hx hx'
      simp only [Set.mem_ofPred_eq] at hx hx'
      have e1 := hη' v v'
      have t1 := dist_triangle4 x (ι v) (ι v') x'
      have t2 := dist_triangle4 (ι v) x x' (ι v')
      rw [dist_comm (ι v) x] at t2
      rw [dist_comm (ι v') x'] at t1
      rw [abs_le] at e1 ⊢
      constructor <;> linarith
  · intro u v hu hv
    unfold euclidNorm3 at hu hv ⊢
    have hu' : dot3 u u = 1 := by
      have h0 : 0 ≤ dot3 u u := by
        unfold dot3; nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2)]
      have := Real.sq_sqrt h0
      rw [hu] at this; linarith
    have hv' : dot3 v v = 1 := by
      have h0 : 0 ≤ dot3 v v := by
        unfold dot3; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
      have := Real.sq_sqrt h0
      rw [hv] at this; linarith
    unfold dot3 at hu' hv'
    have d1 : -1 ≤ dot3 u v := by
      unfold dot3
      nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2)]
    have d2 : dot3 u v ≤ 1 := by
      unfold dot3
      nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]
    refine ⟨d1, d2, ?_⟩
    have hdiff : dot3 (fun i => u i - v i) (fun i => u i - v i) = 2 - 2 * dot3 u v := by
      unfold dot3; linarith [hu', hv']
    unfold sphereDist
    set θ := Real.arccos (dot3 u v) with hθ
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
    have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
    have hcos : Real.cos θ = dot3 u v := Real.cos_arccos d1 d2
    have hs0 : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have hsq : Real.sin (θ / 2) ^ 2 = (1 - dot3 u v) / 2 := by
      have h2 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
      rw [Real.cos_two_mul'] at h2
      have := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hchord : Real.sqrt (dot3 (fun i => u i - v i) (fun i => u i - v i)) =
        2 * Real.sin (θ / 2) := by
      rw [hdiff, show 2 - 2 * dot3 u v = (2 * Real.sin (θ / 2)) ^ 2 by rw [mul_pow, hsq]; ring]
      exact Real.sqrt_sq (by linarith)
    rw [hchord]
    refine ⟨rfl, ?_, ?_⟩
    · have := Real.sin_le (show 0 ≤ θ / 2 by linarith)
      linarith
    · have := Real.sin_ge_sub_cube (show 0 ≤ θ / 2 by linarith)
      nlinarith
