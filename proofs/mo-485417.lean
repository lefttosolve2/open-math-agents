import OMAStatements.S_mo_485417
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

open OMA.S_mo_485417

private lemma dot3_self_nonneg (u : Fin 3 → ℝ) : 0 ≤ dot3 u u := by
  unfold dot3
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

private lemma dot3_self_eq_one {u : Fin 3 → ℝ} (hu : euclidNorm3 u = 1) : dot3 u u = 1 := by
  unfold euclidNorm3 at hu
  have hsq : (Real.sqrt (dot3 u u)) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hu
  rw [Real.sq_sqrt (dot3_self_nonneg u), one_pow] at hsq
  exact hsq

theorem OMA.solution : type_of% @OMA.S_mo_485417.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro X _ x y z hxy hxz
    set a : ℝ := dist x y
    set b : ℝ := dist x z
    set c : ℝ := dist y z
    have ha : 0 < a := dist_pos.mpr hxy
    have hb : 0 < b := dist_pos.mpr hxz
    have hc : 0 ≤ c := dist_nonneg
    have hcab : c ≤ a + b := by
      have h1 : dist y z ≤ dist y x + dist x z := dist_triangle y x z
      rw [dist_comm y x] at h1
      exact h1
    have habc : a ≤ b + c := by
      have h1 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      rw [dist_comm z y] at h1
      exact h1
    have hbac : b ≤ a + c := dist_triangle x y z
    have h2ab : 0 < 2 * a * b := by positivity
    have hge : -1 ≤ compCos a b c := by
      unfold compCos
      rw [le_div_iff₀ h2ab]
      nlinarith
    have hle : compCos a b c ≤ 1 := by
      unfold compCos
      rw [div_le_iff₀ h2ab]
      nlinarith
    refine ⟨hge, hle, Real.arccos_nonneg _, Real.arccos_le_pi _, ?_⟩
    set α : ℝ := compAngle a b c
    refine ⟨(a, 0), (b * Real.cos α, b * Real.sin α), ?_, ?_, ?_⟩
    · unfold euclidDist2
      have hsub : (0 - a) ^ 2 + (0 - 0 : ℝ) ^ 2 = a ^ 2 := by ring
      rw [hsub, Real.sqrt_sq ha.le]
    · unfold euclidDist2
      have htrig : (0 - b * Real.cos α) ^ 2 + (0 - b * Real.sin α) ^ 2 = b ^ 2 := by
        have hcs := Real.sin_sq_add_cos_sq α
        nlinarith
      rw [htrig, Real.sqrt_sq hb.le]
    · unfold euclidDist2
      have hcos : Real.cos α = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) := by
        exact Real.cos_arccos hge hle
      have h2ab_cos : 2 * a * b * Real.cos α = a ^ 2 + b ^ 2 - c ^ 2 := by
        rw [hcos, mul_div_cancel₀ _ h2ab.ne']
      have htrig : (a - b * Real.cos α) ^ 2 + (0 - b * Real.sin α) ^ 2 = c ^ 2 := by
        have hcs := Real.sin_sq_add_cos_sq α
        nlinarith
      rw [htrig, Real.sqrt_sq hc]
  · intro a b c' c ha hb hc' hcc
    unfold compAngle
    apply Real.arccos_le_arccos
    unfold compCos
    have h2ab : 0 < 2 * a * b := by positivity
    rw [div_le_div_iff_of_pos_right h2ab]
    nlinarith
  · intro X _ k hk o p α hcomp hsum
    have hle : (∑ i : Fin k,
        let j : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩
        compAngle (dist o (p i)) (dist o (p j)) (dist (p i) (p j))) ≤ ∑ i : Fin k, α i :=
      Finset.sum_le_sum (fun i _ => hcomp i)
    linarith
  · intro X V _ _ ι ε η hε hη hnet happ
    refine ⟨{p : X × V | dist p.1 (ι p.2) ≤ ε}, ?_, ?_, ?_⟩
    · intro x
      rcases hnet x with ⟨v, hv⟩
      exact ⟨v, hv⟩
    · intro v
      refine ⟨ι v, ?_⟩
      change dist (ι v) (ι v) ≤ ε
      simpa using hε
    · intro x x' u u' hxu hx'u'
      change dist x (ι u) ≤ ε at hxu
      change dist x' (ι u') ≤ ε at hx'u'
      have h1 : dist x x' ≤ dist (ι u) (ι u') + 2 * ε := by
        have ht1 : dist x x' ≤ dist x (ι u) + dist (ι u) x' := dist_triangle x (ι u) x'
        have ht2 : dist (ι u) x' ≤ dist (ι u) (ι u') + dist (ι u') x' :=
          dist_triangle (ι u) (ι u') x'
        rw [dist_comm (ι u') x'] at ht2
        linarith
      have h2 : dist (ι u) (ι u') ≤ dist x x' + 2 * ε := by
        have ht1 : dist (ι u) (ι u') ≤ dist (ι u) x + dist x (ι u') :=
          dist_triangle (ι u) x (ι u')
        have ht2 : dist x (ι u') ≤ dist x x' + dist x' (ι u') := dist_triangle x x' (ι u')
        rw [dist_comm (ι u) x] at ht1
        linarith
      have h3 := abs_le.mp (happ u u')
      rw [abs_le]
      constructor <;> linarith
  · intro u v hu hv
    have hu1 : dot3 u u = 1 := dot3_self_eq_one hu
    have hv1 : dot3 v v = 1 := dot3_self_eq_one hv
    have hsub_eq : dot3 (fun i => u i - v i) (fun i => u i - v i) = 2 - 2 * dot3 u v := by
      unfold dot3 at hu1 hv1 ⊢
      linarith
    have hadd_eq : dot3 (fun i => u i + v i) (fun i => u i + v i) = 2 + 2 * dot3 u v := by
      unfold dot3 at hu1 hv1 ⊢
      linarith
    have hle : dot3 u v ≤ 1 := by
      have hnn := dot3_self_nonneg (fun i => u i - v i)
      linarith
    have hge : -1 ≤ dot3 u v := by
      have hnn := dot3_self_nonneg (fun i => u i + v i)
      linarith
    set θ : ℝ := sphereDist u v
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
    have hθpi : θ ≤ Real.pi := Real.arccos_le_pi _
    have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hchord : euclidNorm3 (fun i => u i - v i) = 2 * Real.sin (θ / 2) := by
      unfold euclidNorm3
      rw [hsub_eq]
      have hcos : Real.cos θ = dot3 u v := Real.cos_arccos hge hle
      have hdouble : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h1 := Real.cos_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at h1
        have hcs := Real.sin_sq_add_cos_sq (θ / 2)
        linarith
      have hsq : 2 - 2 * dot3 u v = (2 * Real.sin (θ / 2)) ^ 2 := by
        linarith
      rw [hsq, Real.sqrt_sq (by linarith)]
    refine ⟨hge, hle, hchord, ?_, ?_⟩
    · rw [hchord]
      have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
      linarith
    · rw [hchord]
      rcases eq_or_lt_of_le hθ0 with h0 | hpos
      · rw [← h0]
        simp
      · have hgt : θ / 2 - (θ / 2) ^ 3 / 6 < Real.sin (θ / 2) :=
          Real.sin_gt_sub_cube (by linarith)
        linarith
