import OMAStatements.S_mo_514424

namespace MO514424

private theorem finThreeCases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

section Barycentric

variable (t : Fin 3 → P)

theorem bary_total (h : orient (t 0) (t 1) (t 2) ≠ 0) (p : P) :
    bary t p 0 + bary t p 1 + bary t p 2 = 1 := by
  simp only [bary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [h]
  unfold orient
  ring

theorem bary_reconstruct (h : orient (t 0) (t 1) (t 2) ≠ 0) (p : P) :
    p = (bary t p 0 * (t 0).1 + bary t p 1 * (t 1).1 + bary t p 2 * (t 2).1,
         bary t p 0 * (t 0).2 + bary t p 1 * (t 1).2 + bary t p 2 * (t 2).2) := by
  apply Prod.ext <;>
    simp only [bary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    field_simp [h] <;> unfold orient <;> ring

theorem bary_centroid (h : orient (t 0) (t 1) (t 2) ≠ 0) (i : Fin 3) :
    bary t (centroid t) i = 1 / 3 := by
  rcases finThreeCases i with rfl | rfl | rfl <;>
    simp only [bary, centroid, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    field_simp [h] <;> unfold orient <;> ring

theorem bary_vertex (h : orient (t 0) (t 1) (t 2) ≠ 0) (i j : Fin 3) :
    bary t (t j) i = if i = j then 1 else 0 := by
  have hbc : orient (t 1) (t 2) (t 0) = orient (t 0) (t 1) (t 2) := by
    unfold orient
    ring
  have hca : orient (t 2) (t 0) (t 1) = orient (t 0) (t 1) (t 2) := by
    unfold orient
    ring
  have hfirst (a b : P) : orient a b a = 0 := by simp [orient]
  have hsecond (a b : P) : orient a b b = 0 := by unfold orient; ring
  rcases finThreeCases i with rfl | rfl | rfl <;>
    rcases finThreeCases j with rfl | rfl | rfl <;>
      norm_num [bary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.ext_iff, hbc, hca, hfirst, hsecond, h]

noncomputable def gradX (i : Fin 3) : ℝ := bary t (1, 0) i - bary t (0, 0) i
noncomputable def gradY (i : Fin 3) : ℝ := bary t (0, 1) i - bary t (0, 0) i

theorem bary_affine (i : Fin 3) (o p : P) :
    bary t (o.1 + p.1, o.2 + p.2) i =
      bary t o i + gradX t i * p.1 + gradY t i * p.2 := by
  rcases finThreeCases i with rfl | rfl | rfl <;>
    simp only [gradX, gradY, bary, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, orient, div_eq_mul_inv] <;> ring

end Barycentric

noncomputable def squareSum (t : Fin 3 → P) (p : P) : ℝ :=
  (3 / 2) * ((gradX t 0 * p.1 + gradY t 0 * p.2)^2 +
    (gradX t 1 * p.1 + gradY t 1 * p.2)^2 + (gradX t 2 * p.1 + gradY t 2 * p.2)^2)

theorem steiner_centered_eq (t : Fin 3 → P) (h : orient (t 0) (t 1) (t 2) ≠ 0)
    (v : P) :
    steiner t ((centroid t).1 + v.1, (centroid t).2 + v.2) = squareSum t v - 1 := by
  have ht := bary_total t h ((centroid t).1 + v.1, (centroid t).2 + v.2)
  simp only [bary_affine, bary_centroid t h] at ht
  simp only [steiner, squareSum, bary_affine, bary_centroid t h]
  linear_combination ht

private theorem squareSum_pos (t : Fin 3 → P)
    (h : orient (t 0) (t 1) (t 2) ≠ 0) (v : P) (hv : v ≠ (0, 0)) :
    0 < squareSum t v := by
  by_contra! hn
  have h0 := sq_nonneg (gradX t 0 * v.1 + gradY t 0 * v.2)
  have h1 := sq_nonneg (gradX t 1 * v.1 + gradY t 1 * v.2)
  have h2 := sq_nonneg (gradX t 2 * v.1 + gradY t 2 * v.2)
  unfold squareSum at hn
  have he0 : gradX t 0 * v.1 + gradY t 0 * v.2 = 0 := by
    apply (sq_nonpos_iff _).mp
    linarith only [hn, h1, h2]
  have he1 : gradX t 1 * v.1 + gradY t 1 * v.2 = 0 := by
    apply (sq_nonpos_iff _).mp
    linarith only [hn, h2, h0]
  have he2 : gradX t 2 * v.1 + gradY t 2 * v.2 = 0 := by
    apply (sq_nonpos_iff _).mp
    linarith only [hn, h0, h1]
  have he (i : Fin 3) : gradX t i * v.1 + gradY t i * v.2 = 0 := by
    rcases finThreeCases i with rfl | rfl | rfl <;> assumption
  have hconst (i : Fin 3) :
      bary t ((centroid t).1 + v.1, (centroid t).2 + v.2) i = 1 / 3 := by
    rw [bary_affine, bary_centroid t h, add_assoc, he i, add_zero]
  have hr := bary_reconstruct t h ((centroid t).1 + v.1, (centroid t).2 + v.2)
  simp only [hconst] at hr
  apply hv
  apply Prod.ext
  · have hx := congrArg Prod.fst hr
    simp only [centroid] at hx
    change v.1 = 0
    linarith
  · have hy := congrArg Prod.snd hr
    simp only [centroid] at hy
    change v.2 = 0
    linarith

theorem steiner_centered (t : Fin 3 → P) (h : orient (t 0) (t 1) (t 2) ≠ 0) :
    CenteredEllipseEquation (centroid t) (steiner t) := by
  let a := (3 / 2) * ((gradX t 0)^2 + (gradX t 1)^2 + (gradX t 2)^2)
  let b := 3 * (gradX t 0 * gradY t 0 + gradX t 1 * gradY t 1 + gradX t 2 * gradY t 2)
  let c := (3 / 2) * ((gradY t 0)^2 + (gradY t 1)^2 + (gradY t 2)^2)
  have hquad (v : P) : quad a b c v = squareSum t v := by
    unfold quad squareSum a b c
    ring
  refine ⟨a, b, c, fun v hv => ?_, fun p => ?_⟩
  · rw [hquad]
    exact squareSum_pos t h v hv
  · rw [hquad]
    have hp : ((centroid t).1 + (p.1 - (centroid t).1),
        (centroid t).2 + (p.2 - (centroid t).2)) = p := by
      apply Prod.ext <;> dsimp <;> ring
    have hcenter :=
      steiner_centered_eq t h (p.1 - (centroid t).1, p.2 - (centroid t).2)
    rw [show steiner t ((centroid t).1 + (p.1 - (centroid t).1),
          (centroid t).2 + (p.2 - (centroid t).2)) = steiner t p from congrArg (steiner t) hp]
      at hcenter
    exact hcenter

theorem steiner_vertex (t : Fin 3 → P) (h : orient (t 0) (t 1) (t 2) ≠ 0)
    (i : Fin 3) : steiner t (t i) = 0 := by
  rcases finThreeCases i with rfl | rfl | rfl <;> norm_num [steiner, bary_vertex t h, Fin.ext_iff]

private theorem quad_two_basis (a b c : ℝ) (v w : P)
    (hv : quad a b c v = 1) (hw : quad a b c w = 1)
    (hneg : quad a b c (-v.1 - w.1, -v.2 - w.2) = 1) (μ ν : ℝ) :
    quad a b c (μ * v.1 + ν * w.1, μ * v.2 + ν * w.2) = μ^2 - μ*ν + ν^2 := by
  simp only [quad] at *
  linear_combination (μ^2-μ*ν)*hv + (ν^2-μ*ν)*hw + (μ*ν)*hneg

theorem steiner_unique (t : Fin 3 → P) (h : orient (t 0) (t 1) (t 2) ≠ 0)
    (f : P → ℝ) (hf : CenteredEllipseEquation (centroid t) f)
    (hvertex : ∀ i, f (t i) = 0) : f = steiner t := by
  obtain ⟨a, b, c, _, hf⟩ := hf
  obtain ⟨a', b', c', _, hs⟩ := steiner_centered t h
  let o := centroid t
  let v : P := ((t 0).1 - o.1, (t 0).2 - o.2)
  let w : P := ((t 1).1 - o.1, (t 1).2 - o.2)
  have hz : ((t 2).1 - o.1, (t 2).2 - o.2) =
      (-v.1 - w.1, -v.2 - w.2) := by
    apply Prod.ext <;> simp only [o, v, w, centroid] <;> ring
  have hn (i : Fin 3) :
      quad a b c ((t i).1 - o.1, (t i).2 - o.2) = 1 := by
    have hi := hf (t i)
    rw [hvertex i] at hi
    linarith [hi]
  have hn' (i : Fin 3) :
      quad a' b' c' ((t i).1 - o.1, (t i).2 - o.2) = 1 := by
    have hi := hs (t i)
    rw [steiner_vertex t h i] at hi
    linarith [hi]
  have hneg := hn 2
  rw [hz] at hneg
  have hneg' := hn' 2
  rw [hz] at hneg'
  funext p
  let μ := bary t p 0 - bary t p 2
  let ν := bary t p 1 - bary t p 2
  have hrepr : (p.1 - o.1, p.2 - o.2) =
      (μ * v.1 + ν * w.1, μ * v.2 + ν * w.2) := by
    have ht := bary_total t h p
    have hx := congrArg Prod.fst (bary_reconstruct t h p)
    have hy := congrArg Prod.snd (bary_reconstruct t h p)
    have hzx := congrArg Prod.fst hz
    have hzy := congrArg Prod.snd hz
    apply Prod.ext
    · dsimp only [μ, ν, v, w] at *
      linear_combination hx + o.1 * ht + bary t p 2 * hzx
    · dsimp only [μ, ν, v, w] at *
      linear_combination hy + o.2 * ht + bary t p 2 * hzy
  rw [hf p, hs p]
  change quad a b c (p.1 - o.1, p.2 - o.2) - 1 =
    quad a' b' c' (p.1 - o.1, p.2 - o.2) - 1
  rw [hrepr, quad_two_basis a b c v w (hn 0) (hn 1) hneg,
    quad_two_basis a' b' c' v w (hn' 0) (hn' 1) hneg']

end MO514424

namespace MO514424

open scoped BigOperators

theorem sumSteiner_eq_moments {ι : Type*} (faces : Finset ι) (tris : ι → Fin 3 → P)
    (p : P) :
    sumSteiner faces tris p = (3 / 2) * (moments faces tris).eval p := by
  calc
    _ = (3 / 2) * ∑ j ∈ faces, ((∑ i : Fin 3, (bary (tris j) p i)^2) - 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [steiner, Fin.sum_univ_three, add_assoc]
    _ = _ := by
      congr 1
      simp only [Moments.eval, moments, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Fin.sum_univ_three]
      have ha (i : Fin 3) :
          bary (tris j) p i = intercept (tris j) i +
            gradientX (tris j) i * p.1 + gradientY (tris j) i * p.2 := by
        simpa [intercept, gradientX, gradientY, gradX, gradY] using
          bary_affine (tris j) i (0, 0) p
      rw [ha 0, ha 1, ha 2]
      ring

theorem Moments.ext_of_eval {a b : Moments} (h : ∀ p : P, a.eval p = b.eval p) : a = b := by
  have h00 := h (0, 0)
  have h10 := h (1, 0)
  have hN0 := h (-1, 0)
  have h01 := h (0, 1)
  have h0N := h (0, -1)
  have h11 := h (1, 1)
  norm_num [eval] at h00 h10 hN0 h01 h0N h11
  cases a
  cases b
  congr 1 <;> linarith

theorem sameSum_iff_sameMoments {ι κ : Type*}
    (faces₁ : Finset ι) (tris₁ : ι → Fin 3 → P) (faces₂ : Finset κ) (tris₂ : κ → Fin 3 → P) :
    (∀ p, sumSteiner faces₁ tris₁ p = sumSteiner faces₂ tris₂ p) ↔
      moments faces₁ tris₁ = moments faces₂ tris₂ := by
  constructor
  · intro h
    apply Moments.ext_of_eval
    intro p
    have hp := h p
    rw [sumSteiner_eq_moments, sumSteiner_eq_moments] at hp
    linarith
  · intro h p
    rw [sumSteiner_eq_moments, sumSteiner_eq_moments, h]

end MO514424

open scoped BigOperators
open Set

namespace MO514424Hex

def base : Fin 6 → Point
  | 0 => (2, 0)
  | 1 => (1, 1)
  | 2 => (-1, 1)
  | 3 => (-2, 0)
  | 4 => (-1, -1)
  | 5 => (1, -1)

def face : Fin 4 → Fin 3 → Fin 6
  | 0, 0 => 0
  | 0, 1 => 2
  | 0, 2 => 4
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 2
  | 2, 0 => 2
  | 2, 1 => 3
  | 2, 2 => 4
  | 3, 0 => 4
  | 3, 1 => 5
  | 3, 2 => 0

noncomputable def realize : Point →ₗ[ℝ] Point where
  toFun p := (p.1 / 2, Real.sqrt 3 * p.2 / 2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring

noncomputable def vertex (i : Fin 6) : Point := realize (base i)

def baseTri (i : Fin 4) (j : Fin 3) : Point := base (face i j)
noncomputable def trisPlus (i : Fin 4) (j : Fin 3) : Point := vertex (face i j)
noncomputable def trisMinus (i : Fin 4) (j : Fin 3) : Point := -trisPlus i j

private theorem memHull {α : Type} [Fintype α] (ps : α → Point) (p : Point) :
    p ∈ convexHull ℝ (range ps) ↔
      ∃ w : α → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i • ps i) = p := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw, hone, hp⟩
    let v : α → ℝ := fun i => if i ∈ s then w i else 0
    have hsum : ∑ i, v i = ∑ i ∈ s, w i := by simp [v, Finset.sum_ite_mem]
    have hsum' : ∑ i, v i • ps i = ∑ i ∈ s, w i • ps i := by
      simp only [v, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    refine ⟨v, fun i => ?_, hsum.trans hone, ?_⟩
    · by_cases hi : i ∈ s <;> simp [v, hi, hw]
    · rw [hsum', ← Finset.affineCombination_eq_linear_combination _ _ _ hone]
      exact hp
  · rintro ⟨w, hw, hone, hp⟩
    refine ⟨Finset.univ, w, fun i _ => hw i, hone, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hone]
    exact hp

noncomputable def weights (p : Point) : Fin 4 → Fin 3 → ℝ
  | 0, 0 => (p.1+1)/3
  | 0, 1 => (2-p.1+3*p.2)/6
  | 0, 2 => (2-p.1-3*p.2)/6
  | 1, 0 => 1-p.2
  | 1, 1 => (p.1+3*p.2-2)/2
  | 1, 2 => (2-p.1-p.2)/2
  | 2, 0 => (p.1+p.2+2)/2
  | 2, 1 => -p.1-1
  | 2, 2 => (p.1-p.2+2)/2
  | 3, 0 => (2-p.1+p.2)/2
  | 3, 1 => (p.1-3*p.2-2)/2
  | 3, 2 => p.2+1

private theorem baseTri_hull_iff (i : Fin 4) (p : Point) :
    p ∈ convexHull ℝ (range (baseTri i)) ↔ ∀ j, 0 ≤ weights p i j := by
  rw [memHull]
  constructor
  · rintro ⟨w, hnonneg, hsum, hvec⟩
    have hx := congrArg Prod.fst hvec
    have hy := congrArg Prod.snd hvec
    have h0 := hnonneg 0
    have h1 := hnonneg 1
    have h2 := hnonneg 2
    simp only [Fin.sum_univ_three] at hsum hx hy
    intro j
    fin_cases i <;> fin_cases j <;>
      norm_num [weights, baseTri, base, face, smul_eq_mul] at hx hy ⊢ <;> linarith
  · intro hw
    refine ⟨weights p i, hw, ?_, ?_⟩
    · fin_cases i <;> norm_num [Fin.sum_univ_three, weights] <;> ring
    · fin_cases i <;> ext <;>
        norm_num [Fin.sum_univ_three, weights, baseTri, face, base, smul_eq_mul] <;> ring

private def hexRegion (p : Point) : Prop :=
  p.2 ≤ 1 ∧ -1 ≤ p.2 ∧ p.1 + p.2 ≤ 2 ∧ p.1 - p.2 ≤ 2 ∧
    -2 ≤ p.1 + p.2 ∧ -2 ≤ p.1 - p.2

private theorem hull_in_hex (p : Point) (h : p ∈ convexHull ℝ (range base)) :
    hexRegion p := by
  rw [memHull] at h
  obtain ⟨w, hw, hs, hv⟩ := h
  have hx := congrArg Prod.fst hv
  have hy := congrArg Prod.snd hv
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  have h3 := hw 3
  have h4 := hw 4
  have h5 := hw 5
  norm_num [Fin.sum_univ_six, base, smul_eq_mul] at hs hx hy
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem base_cover :
    (⋃ i : Fin 4, convexHull ℝ (range (baseTri i))) = convexHull ℝ (range base) := by
  ext p
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact convexHull_mono (by rintro _ ⟨j, rfl⟩; exact ⟨face i j, rfl⟩) hi
  · intro h
    obtain ⟨hy1, hy2, hxy1, hxy2, hxy3, hxy4⟩ := hull_in_hex p h
    have hm (i : Fin 4) (hi : ∀ j, 0 ≤ weights p i j) :
        p ∈ ⋃ i : Fin 4, convexHull ℝ (range (baseTri i)) :=
      mem_iUnion.mpr ⟨i, (baseTri_hull_iff i p).mpr hi⟩
    by_cases h1 : p.1 + 3*p.2 ≤ 2
    · by_cases h2 : -1 ≤ p.1
      · by_cases h3 : p.1 - 3*p.2 ≤ 2
        · apply hm 0
          intro j
          fin_cases j <;> norm_num [weights] <;> linarith
        · apply hm 3
          intro j
          fin_cases j <;> norm_num [weights] <;> linarith
      · apply hm 2
        intro j
        fin_cases j <;> norm_num [weights] <;> linarith
    · apply hm 1
      intro j
      fin_cases j <;> norm_num [weights] <;> linarith

theorem base_inter (i j : Fin 4) (hn : i ≠ j) :
    convexHull ℝ (range (baseTri i)) ∩ convexHull ℝ (range (baseTri j)) =
      convexHull ℝ (range (baseTri i) ∩ range (baseTri j)) := by
  classical
  refine Subset.antisymm ?_ (fun _ h => ⟨convexHull_mono inter_subset_left h,
    convexHull_mono inter_subset_right h⟩)
  rintro p ⟨hi, hj⟩
  have hwi := (baseTri_hull_iff i p).mp hi
  have hwj := (baseTri_hull_iff j p).mp hj
  have hz (k : Fin 3) (hk : baseTri i k ∉ range (baseTri j)) : weights p i k = 0 := by
    have hi0 := hwi 0
    have hi1 := hwi 1
    have hi2 := hwi 2
    have hj0 := hwj 0
    have hj1 := hwj 1
    have hj2 := hwj 2
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [baseTri, base, face, weights, Set.mem_range, Fin.exists_fin_succ] at hn hk hi0 hi1 hi2 hj0 hj1 hj2 ⊢ <;>
      linarith
  let s : Finset (Fin 3) := Finset.univ.filter fun k => baseTri i k ∈ range (baseTri j)
  have hsum : ∑ k, weights p i k = 1 := by
    fin_cases i <;> norm_num [Fin.sum_univ_three, weights] <;> ring
  have hvec : ∑ k, weights p i k • baseTri i k = p := by
    fin_cases i <;> ext <;>
      norm_num [Fin.sum_univ_three, weights, baseTri, face, base, smul_eq_mul] <;> ring
  have hs (k) (hk : k ∈ (Finset.univ : Finset (Fin 3))) (hks : k ∉ s) :
      weights p i k = 0 := by
    apply hz
    simpa [s, hk] using hks
  have hsub : s ⊆ Finset.univ := Finset.subset_univ _
  have hsum' : ∑ k ∈ s, weights p i k = 1 :=
    (Finset.sum_subset hsub hs).trans hsum
  have hvec' : ∑ k ∈ s, weights p i k • baseTri i k = p :=
    (Finset.sum_subset hsub (fun k hk hks => by rw [hs k hk hks, zero_smul])).trans hvec
  have hm : s.centerMass (weights p i) (baseTri i) ∈
      convexHull ℝ (range (baseTri i) ∩ range (baseTri j)) :=
    s.centerMass_mem_convexHull (fun k _ => hwi k) (by rw [hsum']; exact zero_lt_one)
      (fun k hk => ⟨⟨k,rfl⟩,(Finset.mem_filter.mp hk).2⟩)
  simpa [Finset.centerMass, hsum', hvec'] using hm

private theorem hull_image (f : Point →ₗ[ℝ] Point) {α : Type} (ps : α → Point) :
    convexHull ℝ (range (fun i => f (ps i))) = f '' convexHull ℝ (range ps) := by
  rw [Set.range_comp', f.image_convexHull]

private theorem image_inter_inj (f : Point →ₗ[ℝ] Point) (hf : Function.Injective f)
    (s t : Set Point) : f '' s ∩ f '' t = f '' (s ∩ t) := by
  ext z
  constructor
  · rintro ⟨⟨p,hp,rfl⟩, q,hq,he⟩
    exact ⟨p, ⟨hp, hf he ▸ hq⟩, rfl⟩
  · rintro ⟨p, ⟨hp,hq⟩, rfl⟩
    exact ⟨⟨p,hp,rfl⟩, ⟨p,hq,rfl⟩⟩

private theorem cover_transport (f : Point →ₗ[ℝ] Point) :
    (⋃ i : Fin 4, convexHull ℝ (range (fun j => f (baseTri i j)))) =
      convexHull ℝ (range (fun j => f (base j))) := by
  simp_rw [hull_image, ← Set.image_iUnion, base_cover]

private theorem inter_transport (f : Point →ₗ[ℝ] Point) (hf : Function.Injective f)
    (i j : Fin 4) (h : i ≠ j) :
    convexHull ℝ (range (fun k => f (baseTri i k))) ∩
      convexHull ℝ (range (fun k => f (baseTri j k))) =
      convexHull ℝ
        (range (fun k => f (baseTri i k)) ∩ range (fun k => f (baseTri j k))) := by
  simp_rw [hull_image]
  simp only [Set.range_comp']
  rw [image_inter_inj f hf, base_inter i j h, image_inter_inj f hf, f.image_convexHull]

private theorem realize_injective : Function.Injective realize := by
  intro p q h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  change p.1 / 2 = q.1 / 2 at hx
  change Real.sqrt 3 * p.2 / 2 = Real.sqrt 3 * q.2 / 2 at hy
  apply Prod.ext
  · linarith
  · apply mul_left_cancel₀ hs
    linarith

private theorem base_opposite (i : Fin 6) : -(base i) = base (i + 3) := by
  fin_cases i
  · change -base 0 = base 3
    norm_num [base]
  · change -base 1 = base 4
    norm_num [base]
  · change -base 2 = base 5
    norm_num [base]
  · change -base 3 = base 0
    norm_num [base]
  · change -base 4 = base 1
    norm_num [base]
  · change -base 5 = base 2
    norm_num [base]

theorem vertex_opposite (i : Fin 6) : -vertex i = vertex (i + 3) := by
  rw [vertex, vertex, ← map_neg, base_opposite]

private theorem opposite_range : range (fun i => (-realize) (base i)) = range vertex := by
  have h' (i : Fin 6) : (-realize) (base i) = vertex (i + 3) := vertex_opposite i
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i+3, h' i |>.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i+3, h' (i+3) |>.trans (congrArg vertex (by fin_cases i <;> decide))⟩

theorem vertex_unit (i : Fin 6) : (vertex i).1 ^ 2 + (vertex i).2 ^ 2 = 1 := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> norm_num [vertex, realize, base] <;> nlinarith [hs]

private theorem every_vertex (f : Point →ₗ[ℝ] Point) :
    (⋃ i : Fin 4, range (fun j => f (baseTri i j))) = range (fun j => f (base j)) := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,k,rfl⟩ := Set.mem_iUnion.mp hp
    exact ⟨face i k,rfl⟩
  · rintro ⟨j,rfl⟩
    have h (j : Fin 6) : ∃ i k, face i k = j := by
      fin_cases j <;> decide
    obtain ⟨i,k,rfl⟩ := h j
    exact Set.mem_iUnion.mpr ⟨i,k,rfl⟩

theorem triangulation_pos : IsDelaunay (range vertex) trisPlus := by
  refine ⟨every_vertex realize, cover_transport realize, inter_transport realize realize_injective,
    ?_, ?_⟩
  · intro i
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    fin_cases i <;> norm_num [trisPlus, vertex, realize, face, base] <;> linarith
  · intro i
    refine ⟨0, 1, by norm_num, ?_, ?_⟩
    · intro j
      simpa [trisPlus] using vertex_unit (face i j)
    · rintro _ ⟨j,rfl⟩
      simpa using (vertex_unit j).ge

theorem triangulation_neg : IsDelaunay (range vertex) trisMinus := by
  have hf : Function.Injective (-realize) := fun p q h => realize_injective (neg_injective h)
  have hv := opposite_range
  refine ⟨(every_vertex (-realize)).trans hv, (cover_transport (-realize)).trans (congrArg _ hv),
    inter_transport (-realize) hf, ?_, ?_⟩
  · intro i
    have hh := triangulation_pos.noncollinear i
    convert hh using 1 <;> (simp [trisMinus]; ring)
  · intro i
    refine ⟨0, 1, by norm_num, ?_, ?_⟩
    · intro j
      simpa [trisMinus, trisPlus] using vertex_unit (face i j)
    · rintro _ ⟨j,rfl⟩
      simpa using (vertex_unit j).ge


theorem vertex_injective : Function.Injective vertex := by
  intro i j h
  have he := realize_injective h
  fin_cases i <;> fin_cases j <;> norm_num [base, Prod.mk.injEq] at he <;> decide

/-- The two triangulations differ as unlabelled sets of triangle vertex sets. -/
theorem triangulations_distinct :
    range (fun i => range (trisPlus i)) ≠ range (fun i => range (trisMinus i)) := by
  intro h
  have hcen : range (trisPlus 0) ∈ range (fun i => range (trisMinus i)) := by
    rw [← h]
    exact ⟨0,rfl⟩
  obtain ⟨i, hi⟩ := hcen
  change range (trisMinus i) = range (trisPlus 0) at hi
  have h0 : vertex 0 ∈ range (trisMinus i) := by
    rw [hi]
    exact ⟨0,rfl⟩
  have h2 : vertex 2 ∈ range (trisMinus i) := by
    rw [hi]
    exact ⟨1,rfl⟩
  obtain ⟨k, hk⟩ := h0
  obtain ⟨l, hl⟩ := h2
  have hki : face i k + 3 = 0 := vertex_injective ((vertex_opposite (face i k)).symm.trans hk)
  have hli : face i l + 3 = 2 := vertex_injective ((vertex_opposite (face i l)).symm.trans hl)
  have hc : ∀ i : Fin 4, ¬ ((∃ k : Fin 3, face i k + 3 = 0) ∧
      (∃ l : Fin 3, face i l + 3 = 2)) := by decide
  exact hc i ⟨⟨k,hki⟩,⟨l,hli⟩⟩

end MO514424Hex

namespace MO514424
open MO514424Hex
open Set

private theorem sqrtThreeNe : Real.sqrt 3 ≠ 0 := by positivity

private theorem realize_coordinates (p : P) :
    realize p = (p.1 / 2, Real.sqrt 3 * p.2 / 2) := rfl

private theorem orientation_realize (a b c : P) :
    orient (realize a) (realize b) (realize c) = (Real.sqrt 3 / 4) * orient a b c := by
  simp only [realize_coordinates, orient]
  ring

private theorem steiner_realize (t : Fin 3 → P) (p : P) :
    steiner (fun j => realize (t j)) (realize p) = steiner t p := by
  have hmul (a b : ℝ) :
      ((Real.sqrt 3 / 4) * a) / ((Real.sqrt 3 / 4) * b) = a / b := by
    apply mul_div_mul_left
    positivity
  simp [steiner, bary, orientation_realize, hmul]

private theorem orient_neg (a b c : P) :
    orient (-a) (-b) (-c) = orient a b c := by
  simp [orient]
  ring

private theorem steiner_neg (t : Fin 3 → P) (p : P) :
    steiner (fun j => -t j) p = steiner t (-p) := by
  have he (a b : P) : orient (-a) (-b) p = orient a b (-p) := by
    simpa only [neg_neg] using orient_neg a b (-p)
  simp [steiner, bary, orient_neg, he]

private theorem hexBaseSum (p : P) :
    sumSteiner Finset.univ baseTri p = 4 * p.1 ^ 2 + 12 * p.2 ^ 2 + 8 := by
  simp only [sumSteiner, Fin.sum_univ_four]
  norm_num [steiner, bary, orient, baseTri, base, face, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem hexRealSum (p : P) :
    sumSteiner Finset.univ trisPlus p = 16 * (p.1 ^ 2 + p.2 ^ 2) + 8 := by
  let q := (2 * p.1, 2 * p.2 / Real.sqrt 3)
  have hcoords : realize q = p := by
    apply Prod.ext
    · simp [q, realize_coordinates]
    · simp only [q, realize_coordinates]
      field_simp [sqrtThreeNe]
  have hconvert :
      sumSteiner Finset.univ trisPlus (realize q) = sumSteiner Finset.univ baseTri q := by
    unfold sumSteiner
    apply Finset.sum_congr rfl
    intro j _
    exact steiner_realize (baseTri j) q
  calc
    _ = sumSteiner Finset.univ trisPlus (realize q) := congrArg _ hcoords.symm
    _ = sumSteiner Finset.univ baseTri q := hconvert
    _ = _ := by
      rw [hexBaseSum]
      have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      dsimp [q]
      rw [div_pow, hs]
      ring

theorem sameHexSum (p : P) :
    sumSteiner Finset.univ trisPlus p = sumSteiner Finset.univ trisMinus p := by
  have h : sumSteiner Finset.univ trisMinus p = sumSteiner Finset.univ trisPlus (-p) := by
    unfold sumSteiner
    apply Finset.sum_congr rfl
    intro j _
    exact steiner_neg (trisPlus j) p
  rw [h, hexRealSum, hexRealSum]
  simp

theorem leastHexLevel (r : ℝ) :
    (∀ i : Fin 6, sumSteiner Finset.univ trisPlus (vertex i) ≤ r) ↔ 24 ≤ r := by
  have hv (i : Fin 6) : sumSteiner Finset.univ trisPlus (vertex i) = 24 := by
    rw [hexRealSum, vertex_unit]
    norm_num
  constructor
  · intro h
    simpa only [hv] using h 0
  · intro h i
    simpa only [hv] using h

end MO514424

open MO514424 MO514424Hex

theorem OMA.solution : type_of% @OMA.S_mo_514424.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro T h
    exact ⟨steiner_centered T h, steiner_vertex T h, steiner_unique T h⟩
  · intro m n T U
    exact sameSum_iff_sameMoments Finset.univ T Finset.univ U
  · exact ⟨vertex, trisPlus, trisMinus, vertex_injective, triangulation_pos, triangulation_neg,
      triangulations_distinct, fun p => ⟨hexRealSum p, sameHexSum p⟩, leastHexLevel⟩
