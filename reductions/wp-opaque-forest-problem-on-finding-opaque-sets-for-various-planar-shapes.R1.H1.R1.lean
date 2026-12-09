import OMAReductions.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1

/-! Two diagonal shadows give the half-perimeter bound. The four-corner
case reduces to two-junction trees, with all three pairings checked below.
The supporting-line argument is the square case of the interior result
of Dumitrescu, Jiang and Pach, Opaque sets, Theorem 5. -/


open scoped ENNReal
open MeasureTheory
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes

namespace OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1_H1_R1

private theorem edist_le_chain {α E : Type*} [PseudoEMetricSpace E] (f : α → E) (l : List α) :
    ∀ a ∈ l, ∀ b ∈ l, edist (f a) (f b) ≤
      (List.zipWith (fun u v => edist (f u) (f v)) l l.tail).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y ys =>
      intro a ha b hb
      let c := (List.zipWith (fun u v => edist (f u) (f v)) (y :: ys) ys).sum
      change edist (f a) (f b) ≤ edist (f x) (f y) + c
      rcases List.mem_cons.mp ha with hax | ha <;> rcases List.mem_cons.mp hb with hbx | hb
      · subst a; subst b; simp
      · subst a
        exact (edist_triangle (f x) (f y) (f b)).trans
          (add_le_add_right (ih y (by simp) b hb) _)
      · subst b
        rw [edist_comm (f a) (f x)]
        exact (edist_triangle (f x) (f y) (f a)).trans
          (add_le_add_right (ih y (by simp) a ha) _)
      · exact (ih a ha b hb).trans (le_add_left le_rfl)

private theorem pair_chain_le_variation {α E : Type*} [LinearOrder α] [PseudoEMetricSpace E]
    (γ : α → E) (f g : α → ℝ) (c : ℝ≥0∞)
    (hfg : ∀ a b, edist (f a) (f b) + edist (g a) (g b) ≤ c * edist (γ a) (γ b))
    (l : List α) (hl : l.Pairwise (· ≤ ·)) (a₀ : α) :
    (List.zipWith (fun u v => edist (f u) (f v)) l l.tail).sum +
    (List.zipWith (fun u v => edist (g u) (g v)) l l.tail).sum ≤
      c * eVariationOn γ (Set.Icc (l.headD a₀) (l.getLastD a₀)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b bs =>
      have hab : a ≤ b := (List.pairwise_cons.mp hl).1 b (by simp)
      have hbl : b ≤ (b :: bs).getLastD a₀ := by
        rw [List.getLastD_cons]
        rcases List.mem_cons.mp (List.getLastD_mem_cons (a := b) (l := bs)) with h | h
        · exact h.ge
        · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).1 _ h
      have hc : edist (γ a) (γ b) ≤ eVariationOn γ (Set.Icc a b) :=
        eVariationOn.edist_le γ ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩
      have hv : eVariationOn γ (Set.Icc a b) +
          eVariationOn γ (Set.Icc b ((b :: bs).getLastD a₀)) =
          eVariationOn γ (Set.Icc a ((b :: bs).getLastD a₀)) := by
        simpa using eVariationOn.Icc_add_Icc γ (s := Set.univ) hab hbl (Set.mem_univ b)
      specialize ih (List.pairwise_cons.mp hl).2
      simp only [List.tail_cons,List.zipWith_cons_cons,List.sum_cons,List.headD_cons,List.getLastD_cons] at ih ⊢
      simp only [List.getLastD_cons] at hv
      rw [← hv, mul_add]
      exact (add_add_add_comm _ _ _ _).le.trans (add_le_add ((hfg a b).trans (by gcongr)) ih)

private theorem diagonal_edist (p q : Plane) :
    edist (p 0+p 1) (q 0+q 1) + edist (p 0-p 1) (q 0-q 1) ≤ 2 * edist p q := by
  have h0 : |p 0-q 0| ≤ dist p q := by
    simpa [dist_eq_norm, Real.norm_eq_abs, PiLp.sub_apply] using
      (PiLp.norm_apply_le (p-q) (0 : Fin 2))
  have h1 : |p 1-q 1| ≤ dist p q := by
    simpa [dist_eq_norm, Real.norm_eq_abs, PiLp.sub_apply] using
      (PiLp.norm_apply_le (p-q) (1 : Fin 2))
  have h :
      dist (p 0+p 1) (q 0+q 1) + dist (p 0-p 1) (q 0-q 1) ≤ 2 * dist p q := by
    rw [Real.dist_eq,Real.dist_eq]
    rw [abs_le] at h0 h1
    rcases le_total 0 (p 0+p 1-(q 0+q 1)) with hA | hA <;>
      rcases le_total 0 (p 0-p 1-(q 0-q 1)) with hB | hB
    · rw [abs_of_nonneg hA,abs_of_nonneg hB]; linarith
    · rw [abs_of_nonneg hA,abs_of_nonpos hB]; linarith
    · rw [abs_of_nonpos hA,abs_of_nonneg hB]; linarith
    · rw [abs_of_nonpos hA,abs_of_nonpos hB]; linarith
  simp only [edist_dist]
  rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg]
  simpa [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)] using ENNReal.ofReal_le_ofReal h

private theorem volume_range_le_edist_extrema {α : Type*} (g : α → ℝ) {lo hi : α}
    (hlo : ∀ t, g lo ≤ g t) (hhi : ∀ t, g t ≤ g hi) :
    volume (Set.range g) ≤ edist (g lo) (g hi) := by
  calc
    volume (Set.range g) ≤ volume (Set.Icc (g lo) (g hi)) := measure_mono (by
      rintro _ ⟨t,rfl⟩
      exact ⟨hlo t,hhi t⟩)
    _ = edist (g lo) (g hi) := by
      rw [Real.volume_Icc,edist_dist,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hlo hi)),neg_sub]

private theorem paired_projection_volume (γ : Arc) (hγ : Continuous γ) :
    volume (Set.range fun t => γ t 0+γ t 1) +
      volume (Set.range fun t => γ t 0-γ t 1) ≤ 2 * eVariationOn γ Set.univ := by
  classical
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun t => γ t 0 + γ t 1
  let g : Set.Icc (0 : ℝ) 1 → ℝ := fun t => γ t 0 - γ t 1
  let a₀ : Set.Icc (0 : ℝ) 1 := ⟨0,by norm_num⟩
  have h0 : Continuous (fun t => γ t 0) := by
    change Continuous ((fun p : Plane => p 0) ∘ γ)
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp hγ
  have h1 : Continuous (fun t => γ t 1) := by
    change Continuous ((fun p : Plane => p 1) ∘ γ)
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp hγ
  have hne : (Set.univ : Set (Set.Icc (0 : ℝ) 1)).Nonempty := ⟨a₀, Set.mem_univ _⟩
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMinOn hne (h0.add h1).continuousOn
  obtain ⟨b,_,hb⟩ := isCompact_univ.exists_isMaxOn hne (h0.add h1).continuousOn
  obtain ⟨c,_,hc⟩ := isCompact_univ.exists_isMinOn hne (h0.sub h1).continuousOn
  obtain ⟨d,_,hd⟩ := isCompact_univ.exists_isMaxOn hne (h0.sub h1).continuousOn
  let s : Finset (Set.Icc (0 : ℝ) 1) := {a,b,c,d}
  let l := s.sort (· ≤ ·)
  have inlist (t : Set.Icc (0 : ℝ) 1) (ht : t ∈ s) : t ∈ l := (s.mem_sort (· ≤ ·)).mpr ht
  calc
    volume (Set.range f) + volume (Set.range g) ≤ edist (f a) (f b) + edist (g c) (g d) :=
      add_le_add
        (volume_range_le_edist_extrema f (fun _ => ha (Set.mem_univ _)) (fun _ => hb (Set.mem_univ _)))
        (volume_range_le_edist_extrema g (fun _ => hc (Set.mem_univ _)) (fun _ => hd (Set.mem_univ _)))
    _ ≤ _ := add_le_add
      (edist_le_chain f l a (inlist a (by simp [s])) b (inlist b (by simp [s])))
      (edist_le_chain g l c (inlist c (by simp [s])) d (inlist d (by simp [s])))
    _ ≤ 2 * eVariationOn γ (Set.Icc (l.headD a₀) (l.getLastD a₀)) :=
      pair_chain_le_variation γ f g 2 (fun a b => diagonal_edist (γ a) (γ b)) l (s.pairwise_sort _) a₀
    _ ≤ _ := by
      gcongr
      exact eVariationOn.mono γ (Set.subset_univ _)

private theorem point_coords (a b : ℝ) :
    let p : Plane := EuclideanSpace.single 0 a + EuclideanSpace.single 1 b
    p 0 = a ∧ p 1 = b := by
  simp [PiLp.add_apply]

private theorem point_in_square {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (EuclideanSpace.single 0 a + EuclideanSpace.single 1 b : Plane) ∈ square := by
  have ⟨h0,h1⟩ := point_coords a b
  intro i
  fin_cases i
  · exact h0.symm ▸ ha
  · exact h1.symm ▸ hb

private theorem plus_shadow {curves : ℕ → Arc} (hop : Opaque (⋃ i, Set.range (curves i))) :
    Set.Icc (0 : ℝ) 2 ⊆ ⋃ i, Set.range (fun t => curves i t 0 + curves i t 1) := by
  intro s hs
  let a : ℝ := s/2
  let p : Plane := EuclideanSpace.single 0 a + EuclideanSpace.single 1 a
  let d : Plane := EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (-1 : ℝ)
  have hne : d ≠ 0 := by
    intro h
    have hd := congrArg (fun q : Plane => q 0) h
    norm_num [d,PiLp.add_apply] at hd
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [a]; linarith [hs.1], by dsimp [a]; linarith [hs.2]⟩
  obtain ⟨r,hr⟩ := hop p d hne ⟨0, by simpa using point_in_square ha ha⟩
  obtain ⟨i,t,ht⟩ := Set.mem_iUnion.mp hr
  refine Set.mem_iUnion.mpr ⟨i,t,?_⟩
  simp [ht,p,d,a,PiLp.add_apply,PiLp.smul_apply]
  ring

private theorem minus_shadow {curves : ℕ → Arc} (hop : Opaque (⋃ i, Set.range (curves i))) :
    Set.Icc (-1 : ℝ) 1 ⊆ ⋃ i, Set.range (fun t => curves i t 0 - curves i t 1) := by
  intro s hs
  let a : ℝ := (1+s)/2
  let b : ℝ := (1-s)/2
  let p : Plane := EuclideanSpace.single 0 a + EuclideanSpace.single 1 b
  let d : Plane := EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
  have hne : d ≠ 0 := by
    intro h
    have hd := congrArg (fun q : Plane => q 0) h
    norm_num [d,PiLp.add_apply] at hd
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [a]; linarith [hs.1], by dsimp [a]; linarith [hs.2]⟩
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [b]; linarith [hs.2], by dsimp [b]; linarith [hs.1]⟩
  obtain ⟨r,hr⟩ := hop p d hne ⟨0, by simpa using point_in_square ha hb⟩
  obtain ⟨i,t,ht⟩ := Set.mem_iUnion.mp hr
  refine Set.mem_iUnion.mpr ⟨i,t,?_⟩
  simp [ht,p,d,a,b,PiLp.add_apply,PiLp.smul_apply]
  ring

/-- The two diagonal shadows yield the unit-square half-perimeter bound. -/
theorem two_le_totalLength {curves : ℕ → Arc} (hcont : ∀ i, Continuous (curves i))
    (hop : Opaque (⋃ i, Set.range (curves i))) :
    2 ≤ totalLength curves := by
  let P (i : ℕ) := Set.range (fun t => curves i t 0+curves i t 1)
  let M (i : ℕ) := Set.range (fun t => curves i t 0-curves i t 1)
  have hp : (2 : ℝ≥0∞) ≤ ∑' i, volume (P i) := by
    calc (2 : ℝ≥0∞) = volume (Set.Icc (0 : ℝ) 2) := by rw [Real.volume_Icc]; norm_num
      _ ≤ volume (⋃ i, P i) := measure_mono (plus_shadow hop)
      _ ≤ _ := measure_iUnion_le _
  have hm : (2 : ℝ≥0∞) ≤ ∑' i, volume (M i) := by
    calc (2 : ℝ≥0∞) = volume (Set.Icc (-1 : ℝ) 1) := by rw [Real.volume_Icc]; norm_num
      _ ≤ volume (⋃ i, M i) := measure_mono (minus_shadow hop)
      _ ≤ _ := measure_iUnion_le _
  have hpairs (i : ℕ) : volume (P i) + volume (M i) ≤ 2 * eVariationOn (curves i) Set.univ :=
    paired_projection_volume (curves i) (hcont i)
  have hsum := ENNReal.tsum_le_tsum hpairs
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left] at hsum
  have h := (add_le_add hp hm).trans hsum
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mp
    (by simpa [totalLength,two_mul] using h)

/-- A supporting line isolates each corner for barriers inside the square. -/
theorem interior_contains_corners {B : Set Plane} (hop : Opaque B) (hin : B ⊆ square) :
    ∀ a b : ℝ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      (EuclideanSpace.single 0 a + EuclideanSpace.single 1 b : Plane) ∈ B := by
  intro a b ha hb
  let p : Plane := EuclideanSpace.single 0 a + EuclideanSpace.single 1 b
  let d : Plane := EuclideanSpace.single 0 (2*b-1) + EuclideanSpace.single 1 (1-2*a)
  have hne : d ≠ 0 := by
    intro h
    have hd := congrArg (fun q : Plane => q 0) h
    rcases hb with rfl | rfl <;> norm_num [d,PiLp.add_apply] at hd
  have ha' : a ∈ Set.Icc (0 : ℝ) 1 := by rcases ha with rfl | rfl <;> norm_num
  have hb' : b ∈ Set.Icc (0 : ℝ) 1 := by rcases hb with rfl | rfl <;> norm_num
  obtain ⟨r,hr⟩ := hop p d hne ⟨0, by simpa using point_in_square ha' hb'⟩
  have hx : a+r*(2*b-1) ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [p,d,PiLp.add_apply,PiLp.smul_apply] using hin hr (0 : Fin 2)
  have hy : b+r*(1-2*a) ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [p,d,PiLp.add_apply,PiLp.smul_apply] using hin hr (1 : Fin 2)
  have hzero : r = 0 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp only [Set.mem_Icc] at hx hy <;> norm_num at hx hy <;> linarith [hx.1,hx.2,hy.1,hy.2]
  simpa only [hzero,zero_smul,add_zero] using hr
private theorem linear_bound (p q : Plane) (a b : ℝ) (h : a^2+b^2=1) :
    a*(p 0-q 0)+b*(p 1-q 1) ≤ dist p q := by
  let v : Plane := EuclideanSpace.single 0 a + EuclideanSpace.single 1 b
  have ⟨v₀,v₁⟩ : v 0 = a ∧ v 1 = b := point_coords a b
  have hv : ‖v‖ = 1 := by
    rw [norm_eq_sqrt_real_inner]
    have hv' : inner ℝ v v = 1 := by
      rw [PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,RCLike.inner_apply,v₀,v₁]
      simp only [conj_trivial]
      nlinarith
    rw [hv',Real.sqrt_one]
  have hdot : inner ℝ (p-q) v = a*(p 0-q 0)+b*(p 1-q 1) := by
    rw [PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,RCLike.inner_apply,v₀,v₁]
    simp only [conj_trivial,PiLp.sub_apply]
  simpa [hdot,hv,dist_eq_norm] using real_inner_le_norm (p-q) v

private theorem dist_eq_sqrt_coordinates (p q : Plane) :
    dist p q = Real.sqrt ((p 0-q 0)^2+(p 1-q 1)^2) := by
  rw [dist_eq_norm,norm_eq_sqrt_real_inner]
  congr 1
  rw [PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,RCLike.inner_apply]
  simp only [conj_trivial,PiLp.sub_apply]
  ring

/-- The four corners require length at least 1 + sqrt 3 in every two-junction tree. -/
theorem four_corners_cost (u v : Plane) :
    let p (a b : ℝ) : Plane := EuclideanSpace.single 0 a + EuclideanSpace.single 1 b
    let cost (a b c d : Plane) := dist a u + dist b u + dist c v + dist d v + dist u v
    1 + Real.sqrt 3 ≤
      min (cost (p 0 0) (p 1 0) (p 0 1) (p 1 1))
        (min (cost (p 0 0) (p 0 1) (p 1 0) (p 1 1))
          (cost (p 0 0) (p 1 1) (p 1 0) (p 0 1))) := by
  let p (a b : ℝ) : Plane := EuclideanSpace.single 0 a + EuclideanSpace.single 1 b
  let cost (a b c d : Plane) := dist a u + dist b u + dist c v + dist d v + dist u v
  change 1 + Real.sqrt 3 ≤
    min (cost (p 0 0) (p 1 0) (p 0 1) (p 1 1))
      (min (cost (p 0 0) (p 0 1) (p 1 0) (p 1 1))
        (cost (p 0 0) (p 1 1) (p 1 0) (p 0 1)))
  have hcoord (a b : ℝ) : p a b 0 = a ∧ p a b 1 = b := point_coords a b
  let h := Real.sqrt 3 / 2
  have hunit : h^2 + (1/2 : ℝ)^2 = 1 := by
    dsimp [h]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  refine le_min ?_ (le_min ?_ ?_)
  · have h00 := linear_bound (p 0 0) u (-h) (-1/2) (by nlinarith [hunit])
    have h10 := linear_bound (p 1 0) u h (-1/2) (by nlinarith [hunit])
    have h01 := linear_bound (p 0 1) v (-h) (1/2) (by nlinarith [hunit])
    have h11 := linear_bound (p 1 1) v h (1/2) hunit
    have hmid : v 1-u 1 ≤ dist u v := by
      simpa [dist_comm] using linear_bound v u 0 1 (by norm_num)
    simp only [(hcoord _ _).1,(hcoord _ _).2] at h00 h10 h01 h11
    dsimp [cost]
    linarith [show 2*h=Real.sqrt 3 by dsimp [h]; ring]
  · have h00 := linear_bound (p 0 0) u (-1/2) (-h) (by nlinarith [hunit])
    have h01 := linear_bound (p 0 1) u (-1/2) h (by nlinarith [hunit])
    have h10 := linear_bound (p 1 0) v (1/2) (-h) (by nlinarith [hunit])
    have h11 := linear_bound (p 1 1) v (1/2) h (by rwa [add_comm])
    have hmid : v 0-u 0 ≤ dist u v := by
      simpa [dist_comm] using linear_bound v u 1 0 (by norm_num)
    simp only [(hcoord _ _).1,(hcoord _ _).2] at h00 h01 h10 h11
    dsimp [cost]
    linarith [show 2*h=Real.sqrt 3 by dsimp [h]; ring]
  · have htri₁ := dist_triangle (p 0 0) u (p 1 1)
    have htri₂ := dist_triangle (p 1 0) v (p 0 1)
    have hdiag₁ : dist (p 0 0) (p 1 1) = Real.sqrt 2 := by
      rw [dist_eq_sqrt_coordinates]
      simp only [(hcoord _ _).1,(hcoord _ _).2]
      norm_num
    have hdiag₂ : dist (p 1 0) (p 0 1) = Real.sqrt 2 := by
      rw [dist_eq_sqrt_coordinates]
      simp only [(hcoord _ _).1,(hcoord _ _).2]
      norm_num
    have hbound : 1 + Real.sqrt 3 ≤ 2*Real.sqrt 2 := by
      have hthree : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).mpr (by norm_num)
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hdiag₁,dist_comm u] at htri₁
    rw [hdiag₂,dist_comm v] at htri₂
    dsimp [cost]
    linarith [dist_nonneg (x := u) (y := v)]

/-- Four-terminal reduction to chord lengths of a two-junction tree, up to arbitrary error. -/
def H1 : Prop :=
  ∀ curves : ℕ → Arc, (∀ i, Continuous (curves i)) →
    totalLength curves < ⊤ → IsConnected (⋃ i, Set.range (curves i)) →
    (∀ a b : ℝ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      (EuclideanSpace.single 0 a + EuclideanSpace.single 1 b : Plane) ∈
        ⋃ i, Set.range (curves i)) →
    ∀ ε : NNReal, 0 < ε → ∃ u v : Plane,
      let p (a b : ℝ) : Plane := EuclideanSpace.single 0 a + EuclideanSpace.single 1 b
      let cost (a b c d : Plane) := dist a u + dist b u + dist c v + dist d v + dist u v
      ENNReal.ofReal
        (min (cost (p 0 0) (p 1 0) (p 0 1) (p 1 1))
          (min (cost (p 0 0) (p 0 1) (p 1 0) (p 1 1))
            (cost (p 0 0) (p 1 1) (p 1 0) (p 0 1)))) ≤ totalLength curves + ε

/-- Only exterior connected barriers that omit a corner remain. -/
def H2 : Prop :=
  ∀ curves : ℕ → Arc, (∀ i, Continuous (curves i)) →
    totalLength curves < ⊤ → (∀ i, BoundedVariationOn (curves i) Set.univ) →
    Opaque (⋃ i, Set.range (curves i)) → IsConnected (⋃ i, Set.range (curves i)) →
    2 ≤ totalLength curves → ¬ (⋃ i, Set.range (curves i)) ⊆ square →
    (¬ ∀ a b : ℝ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      (EuclideanSpace.single 0 a + EuclideanSpace.single 1 b : Plane) ∈
        ⋃ i, Set.range (curves i)) →
    ENNReal.ofReal (Real.sqrt 2 + Real.sqrt 6 / 2) ≤ totalLength curves

theorem main : H1 → H2 →
    OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1.H1 := by
  classical
  intro terminals exterior curves hcont hfin hvary hop _ hconn
  by_cases hcorners : ∀ a b : ℝ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
    (EuclideanSpace.single 0 a + EuclideanSpace.single 1 b : Plane) ∈
      ⋃ i, Set.range (curves i)
  · have hlen : ENNReal.ofReal (1+Real.sqrt 3) ≤ totalLength curves := by
      apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      obtain ⟨u,v,huv⟩ := terminals curves hcont hfin hconn hcorners ε hε
      exact (ENNReal.ofReal_le_ofReal (four_corners_cost u v)).trans huv
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlen
    have h2 : Real.sqrt 2 ≤ (10/7 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
    have h6 : Real.sqrt 6 ≤ (5/2 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
    have h3 : (17/10 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  · exact exterior curves hcont hfin hvary hop hconn (two_le_totalLength hcont hop)
      (fun hin => hcorners (interior_contains_corners hop hin)) hcorners

end OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1_H1_R1
