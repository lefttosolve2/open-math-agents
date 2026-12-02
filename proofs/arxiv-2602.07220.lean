import OMAStatements.S_arxiv_2602_07220

open Set MeasureTheory Metric OMA.S_arxiv_2602_07220
open scoped InnerProductSpace
namespace OMAWidth

theorem translate_width {n : ℕ} (K : Set (Space n)) (a : Space n) :
    meanWidth ((fun x => x+a) '' K) = meanWidth K := by
  unfold meanWidth directionalWidth
  apply integral_congr_ae
  filter_upwards with u
  congr 1
  ext r
  constructor
  · rintro ⟨_, ⟨x,hx,rfl⟩, _, ⟨y,hy,rfl⟩, h⟩
    refine ⟨x,hx,y,hy,?_⟩
    simpa only [add_sub_add_right_eq_sub] using h
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨x+a, ⟨x,hx,rfl⟩, y+a, ⟨y,hy,rfl⟩,
      by simpa only [add_sub_add_right_eq_sub] using h⟩

theorem translate_symplectic {n : ℕ} (f : Space n → Space n) (a : Space n)
    (hf : IsSymplectic f) : IsSymplectic (fun x => f (x+a)) := by
  obtain ⟨hs,⟨g,hg,hleft,hright⟩,hω⟩ := hf
  refine ⟨hs.comp (contDiff_id.add contDiff_const),
    ⟨fun x => g x - a, hg.sub contDiff_const, ?_,?_⟩,?_⟩
  · intro x
    simp [hleft (x+a)]
  · intro x
    simpa using hright x
  · intro x v w
    rw [fderiv_comp_add_right]
    exact hω (x+a) v w

theorem translate_minimal {n : ℕ} {K : Set (Space n)} (a : Space n) (h : MinimalWidth K) :
    MinimalWidth ((fun x => x+a) '' K) := by
  intro f hf
  rw [translate_width, ← Set.image_comp]
  exact h _ (translate_symplectic f a hf)

theorem unit_ball_toric (n : ℕ) : Toric (closedBall (0 : Space n) 1) := by
  intro z hz
  have hn (v : Space n) : ‖rotate z v‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [rotate, hz]
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩
    simpa only [mem_closedBall, dist_zero_right, hn] using hv
  · intro hw
    let v : Space n := WithLp.toLp 2 (fun i => (z i)⁻¹ * w i)
    have hrot : rotate z v = w := by
      apply WithLp.ofLp_injective 2
      funext i
      have hne : z i ≠ 0 := fun h => by simpa [h] using hz i
      change z i * ((z i)⁻¹ * w i) = w i
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    refine ⟨v,?_,hrot⟩
    simp only [mem_closedBall, dist_zero_right] at hw ⊢
    rw [← hn v, hrot]
    exact hw

theorem toric_has_neg {n : ℕ} {K : Set (Space n)} (h : Toric K) {x : Space n}
    (hx : x ∈ K) : -x ∈ K := by
  have hrot : rotate (fun _ : Fin n => (-1 : ℂ)) x = -x := by
    apply WithLp.ofLp_injective 2
    funext i
    change (-1 : ℂ) * x i = -(x i)
    exact neg_one_mul _
  rw [← hrot, ← h (fun _ => -1) (by simp)]
  exact mem_image_of_mem _ hx

theorem image_ball_translate {n : ℕ} (a : Space n) :
    ((fun x : Space n => x+a) '' closedBall 0 1) = closedBall a 1 := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa [mem_closedBall, dist_eq_norm] using hy
  · intro hx
    refine ⟨x-a,?_,sub_add_cancel x a⟩
    simpa [mem_closedBall, dist_eq_norm] using hx

end OMAWidth

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2602_07220.main) := by
  intro h
  let K : Set (Space 1) := closedBall 0 1
  let a : Space 1 := EuclideanSpace.single 0 (1/2 : ℂ)
  let K' : Set (Space 1) := closedBall a 1
  have ha : ‖a‖ = 1/2 := by norm_num [a, norm_div]
  have hbody (x : Space 1) : (interior (closedBall x 1)).Nonempty :=
    ⟨x, interior_mono ball_subset_closedBall
      (by rw [Metric.isOpen_ball.interior_eq]; exact mem_ball_self zero_lt_one)⟩
  have hmin : MinimalWidth K :=
    (h 1 (by decide) K (isCompact_closedBall 0 1) (convex_closedBall 0 1) (hbody 0)).2
      ⟨LinearIsometryEquiv.refl ℂ _, by simpa [K] using OMAWidth.unit_ball_toric 1⟩
  have hmin' : MinimalWidth K' := by
    change MinimalWidth (closedBall a 1)
    rw [← OMAWidth.image_ball_translate]
    exact OMAWidth.translate_minimal a hmin
  obtain ⟨Q,hQ⟩ := (h 1 (by decide) K' (isCompact_closedBall a 1)
    (convex_closedBall a 1) (hbody a)).1 hmin'
  let x : Space 1 := (3:ℝ) • a
  have hx : x ∈ K' := by
    rw [show K' = closedBall a 1 from rfl, mem_closedBall, dist_eq_norm]
    rw [show x-a = (2:ℝ) • a by dsimp [x]; module, norm_smul, ha]
    norm_num
  have hpa : Q x ∈ Q '' K' := mem_image_of_mem _ hx
  have hnpa := OMAWidth.toric_has_neg hQ hpa
  obtain ⟨y,hy,hya⟩ := hnpa
  have hym : y = -x := Q.injective (by simpa using hya)
  have hnorm : ‖(-x) - a‖ = 2 := by
    rw [show -x-a = (-4:ℝ) • a by dsimp [x]; module, norm_smul, ha]
    norm_num
  change dist y a ≤ 1 at hy
  rw [hym, dist_eq_norm, hnorm] at hy
  norm_num at hy
