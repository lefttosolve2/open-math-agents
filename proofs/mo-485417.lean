import OMAStatements.S_mo_485417
import Mathlib

open OMA.S_mo_485417

theorem OMA.tri_aux (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (h1 : c ≤ a + b) (h2 : a ≤ b + c) (h3 : b ≤ a + c) :
    -1 ≤ compCos a b c ∧ compCos a b c ≤ 1 ∧
      0 ≤ compAngle a b c ∧ compAngle a b c ≤ Real.pi ∧
      ∃ P Q : ℝ × ℝ, euclidDist2 (0, 0) P = a ∧ euclidDist2 (0, 0) Q = b ∧
        euclidDist2 P Q = c := by
  have hab : 0 < 2 * a * b := by positivity
  have hlo : -1 ≤ compCos a b c := by
    unfold compCos
    rw [le_div_iff₀ hab]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0:ℝ) ≤ a + b + c)]
  have hhi : compCos a b c ≤ 1 := by
    unfold compCos
    rw [div_le_one hab]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ c - a + b) (by linarith : (0:ℝ) ≤ c + a - b)]
  refine ⟨hlo, hhi, Real.arccos_nonneg _, Real.arccos_le_pi _, ?_⟩
  set k := compCos a b c with hk
  have hk1 : 0 ≤ 1 - k ^ 2 := by nlinarith
  have h2abk : 2 * a * b * k = a ^ 2 + b ^ 2 - c ^ 2 := by
    rw [hk]; unfold compCos; field_simp
  refine ⟨(a, 0), (b * k, b * Real.sqrt (1 - k ^ 2)), ?_, ?_, ?_⟩
  · unfold euclidDist2
    simp only [sub_zero, zero_sub, neg_sq]
    rw [show a ^ 2 + (0:ℝ) ^ 2 = a ^ 2 by ring, Real.sqrt_sq ha.le]
  · unfold euclidDist2
    simp only [zero_sub, neg_sq]
    rw [show (b * k) ^ 2 + (b * Real.sqrt (1 - k ^ 2)) ^ 2 = b ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt hk1]; ring, Real.sqrt_sq hb.le]
  · unfold euclidDist2
    simp only
    rw [show (a - b * k) ^ 2 + (0 - b * Real.sqrt (1 - k ^ 2)) ^ 2 = c ^ 2 by
      have : (0 - b * Real.sqrt (1 - k ^ 2)) ^ 2 = b ^ 2 * (1 - k ^ 2) := by
        rw [zero_sub, neg_sq, mul_pow, Real.sq_sqrt hk1]
      rw [this]; nlinarith [h2abk], Real.sqrt_sq hc]

theorem OMA.mono_aux (a b c' c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc' : 0 ≤ c') (hcc : c' ≤ c) :
    compAngle a b c' ≤ compAngle a b c := by
  unfold compAngle compCos
  apply Real.arccos_le_arccos
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

theorem OMA.gh_aux (X V : Type) [MetricSpace X] [MetricSpace V]
      (ι : V → X) (ε η : ℝ)
      (he : 0 ≤ ε) (hη : 0 ≤ η)
      (hnet : ∀ x : X, ∃ v : V, dist x (ι v) ≤ ε)
      (hd : ∀ u v : V, |dist u v - dist (ι u) (ι v)| ≤ η) :
      ∃ R : Set (X × V), HasGHDistortion R (2 * ε + η) := by
  refine ⟨{q | dist q.1 (ι q.2) ≤ ε}, hnet, fun v => ⟨ι v, by simp [he]⟩, ?_⟩
  intro x x' u u' h h'
  simp only [Set.mem_setOf_eq] at h h'
  have t1 := dist_triangle x (ι u) x'
  have t2 := dist_triangle (ι u) (ι u') x'
  have t3 := dist_triangle (ι u) x (ι u')
  have t4 := dist_triangle x x' (ι u')
  have c1 := dist_comm x (ι u)
  have c2 := dist_comm x' (ι u')
  have hh := hd u u'
  rw [abs_le] at hh ⊢
  constructor <;> linarith

theorem OMA.sum_aux (X : Type) [MetricSpace X] (k : ℕ) (hk : 0 < k) (o : X)
        (p : Fin k → X) (α : Fin k → ℝ) :
        (∀ i : Fin k,
          let j : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩
          compAngle (dist o (p i)) (dist o (p j)) (dist (p i) (p j)) ≤ α i) →
        (∑ i : Fin k, α i) ≤ 2 * Real.pi →
        0 ≤ 2 * Real.pi - ∑ i : Fin k,
          let j : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩
          compAngle (dist o (p i)) (dist o (p j)) (dist (p i) (p j)) := by
  intro h hs
  have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  linarith

theorem OMA.sph_aux (u v : Fin 3 → ℝ) (hu : euclidNorm3 u = 1) (hv : euclidNorm3 v = 1) :
        -1 ≤ dot3 u v ∧ dot3 u v ≤ 1 ∧
        euclidNorm3 (fun i => u i - v i) = 2 * Real.sin (sphereDist u v / 2) ∧
        0 ≤ sphereDist u v - euclidNorm3 (fun i => u i - v i) ∧
        sphereDist u v - euclidNorm3 (fun i => u i - v i) ≤ sphereDist u v ^ 3 / 24 := by
  have huu : dot3 u u = 1 := by
    unfold euclidNorm3 at hu
    have h0 : 0 ≤ dot3 u u := by unfold dot3; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have := Real.sq_sqrt h0
    rw [hu] at this; linarith
  have hvv : dot3 v v = 1 := by
    unfold euclidNorm3 at hv
    have h0 : 0 ≤ dot3 v v := by unfold dot3; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have := Real.sq_sqrt h0
    rw [hv] at this; linarith
  have hdiff : dot3 (fun i => u i - v i) (fun i => u i - v i) = 2 - 2 * dot3 u v := by
    unfold dot3 at *; linarith
  have hlo : -1 ≤ dot3 u v := by
    unfold dot3 at *
    nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2)]
  have hhi : dot3 u v ≤ 1 := by
    unfold dot3 at *
    nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]
  set d := dot3 u v with hd
  set θ := sphereDist u v with hθ
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos θ = d := Real.cos_arccos hlo hhi
  have hsin0 : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hsq : Real.sin (θ / 2) ^ 2 = (1 - d) / 2 := by
    have h1 := Real.cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hcos] at h1; linarith
  have hchord : euclidNorm3 (fun i => u i - v i) = 2 * Real.sin (θ / 2) := by
    unfold euclidNorm3
    rw [hdiff]
    rw [show 2 - 2 * d = (2 * Real.sin (θ / 2)) ^ 2 by rw [mul_pow, hsq]; ring]
    exact Real.sqrt_sq (by linarith)
  refine ⟨hlo, hhi, hchord, ?_, ?_⟩
  · rw [hchord]
    have := Real.sin_le (by linarith : (0:ℝ) ≤ θ / 2)
    linarith
  · rw [hchord]
    have := Real.sin_ge_sub_cube (by linarith : (0:ℝ) ≤ θ / 2)
    have e : (θ / 2) ^ 3 = θ ^ 3 / 8 := by ring
    rw [e] at this
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_485417.main := by
  refine ⟨fun X _ x y z hxy hxz => ?_, ⟨fun a b c' c ha hb hc' hcc => OMA.mono_aux a b c' c ha hb hc' hcc,
    fun X _ k hk o p α => OMA.sum_aux X k hk o p α⟩,
    fun X V _ _ ι ε η he hη hnet hd => OMA.gh_aux X V ι ε η he hη hnet hd,
    fun u v hu hv => OMA.sph_aux u v hu hv⟩
  have ha : 0 < dist x y := dist_pos.2 hxy
  have hb : 0 < dist x z := dist_pos.2 hxz
  have t1 := dist_triangle y x z
  have t2 := dist_triangle x z y
  have t3 := dist_triangle x y z
  have c1 := dist_comm x y
  have c2 := dist_comm y z
  exact OMA.tri_aux _ _ _ ha hb dist_nonneg (by linarith) (by linarith) (by linarith)
