import OMAReductions.R_arxiv_2011_07244_R1_H2_R1


/-!
The family is the union of six radial fans over unit spindles. Each fan lies
in the associated cap model. At the smallest radius the family is a
Reuleaux triangle. Mutual small dilations give continuity of its first
eigenvalue on the closed radius interval.
-/

section

open Set Metric MeasureTheory

open scoped ContDiff

open OMA.S_arxiv_2011_07244

open OMA.R_arxiv_2011_07244_R1

namespace BlaschkeLebesgue.Caps

def trialValues (K : Set Plane) (p : ℝ) : Set ℝ :=
  {q | ∃ f : Plane → ℝ, f ≠ 0 ∧ ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧
    q = (∫ x, ‖fderiv ℝ f x‖ ^ p) / (∫ x, |f x| ^ p)}

theorem eigenvalue_antitone {S K : Set Plane} (hSK : S ⊆ K)
    (hS : (interior S).Nonempty) (p : ℝ) : firstEigenvalue K p ≤ firstEigenvalue S p := by
  apply le_csInf (trialValues_nonempty hS p)
  rintro q ⟨f, hne, hf, hs, rfl⟩
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨g, _, _, _, rfl⟩
    exact div_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  · exact ⟨f, hne, hf, hs.trans (interior_mono hSK), rfl⟩

theorem rigid_measurePreserving (e : Plane ≃ᵃⁱ[ℝ] Plane) :
    MeasurePreserving e volume volume := by
  have he : (e : Plane → Plane) = (fun x => x + e 0) ∘ e.linearIsometryEquiv := by
    funext x
    simpa using e.map_vadd (0 : Plane) x
  rw [he]
  exact (measurePreserving_add_right volume (e 0)).comp e.linearIsometryEquiv.measurePreserving

theorem rigid_fderiv_norm (e : Plane ≃ᵃⁱ[ℝ] Plane) {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : Plane) :
    ‖fderiv ℝ (f ∘ e) x‖ = ‖fderiv ℝ f (e x)‖ := by
  have he : HasFDerivAt (e : Plane → Plane) (e.linearIsometryEquiv : Plane →L[ℝ] Plane) x :=
    e.toAffineIsometry.toContinuousAffineMap.hasFDerivAt
  rw [((hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x he).fderiv]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _

theorem rigid_trial_pullback {K : Set Plane} (e : Plane ≃ᵃⁱ[ℝ] Plane) (p : ℝ) :
    trialValues K p ⊆ trialValues (e ⁻¹' K) p := by
  rintro q ⟨f, hn, hf, hs, rfl⟩
  refine ⟨f ∘ e, ?_, hf.comp e.toAffineIsometry.toContinuousAffineMap.contDiff, ?_, ?_⟩
  · intro hz
    apply hn
    funext y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact congrFun hz x
  · change tsupport (f ∘ e.toHomeomorph) ⊆ interior (e.toHomeomorph ⁻¹' K)
    rw [tsupport_comp_eq_preimage, ← e.toHomeomorph.preimage_interior]
    exact preimage_mono hs
  · simp_rw [rigid_fderiv_norm e hf]
    have h (g : Plane → ℝ) : (∫ x, g (e x)) = ∫ x, g x :=
      (rigid_measurePreserving e).integral_comp e.toHomeomorph.measurableEmbedding g
    rw [h (fun x => ‖fderiv ℝ f x‖ ^ p), show (∫ x, |(f ∘ e) x| ^ p) =
      (∫ x, |f x| ^ p) from h (fun x => |f x| ^ p)]

theorem eigenvalue_preimage_rigid (K : Set Plane) (e : Plane ≃ᵃⁱ[ℝ] Plane) (p : ℝ) :
    firstEigenvalue (e ⁻¹' K) p = firstEigenvalue K p := by
  change sInf (trialValues (e ⁻¹' K) p) = sInf (trialValues K p)
  apply congrArg sInf
  apply Subset.antisymm _ (rigid_trial_pullback e p)
  intro q hq
  have ht := rigid_trial_pullback e.symm p hq
  simpa [← preimage_comp, Function.comp_def] using ht

def capBody (c : Plane) (r : ℝ) (a : Fin 3 → Plane) : Set Plane :=
  ⋃ i : Fin 3, {x | ∀ z : Plane, closedBall c r ⊆ closedBall z 1 →
    a i ∈ closedBall z 1 → x ∈ closedBall z 1}

end BlaschkeLebesgue.Caps

end

section

open Set Metric OMA.S_arxiv_2011_07244

open OMA.R_arxiv_2011_07244_R1

namespace BlaschkeLebesgue.Caps

def IsEquilateralFrame (a : Fin 3 → Plane) : Prop :=
  (∀ i, ‖a i‖ = 1) ∧ (∀ i j, i ≠ j → dist (a i) (a j) = Real.sqrt 3)

def radialCaps (r : ℝ) (u : Fin 3 → Plane) : Set Plane :=
  capBody 0 r (fun i => (1 - r) • u i)

theorem minRadius_pos : 0 < 1 - 1 / Real.sqrt 3 := by
  have hs : 1 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).2 (by linarith))

end BlaschkeLebesgue.Caps

end

section

open Set Metric OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.H2Endpoints

theorem disk_sector {a b c z x : Plane} {l n : ℝ}
    (ha : dist a c = 1) (hb : dist b c = 1)
    (haz : a ∈ closedBall z 1) (hbz : b ∈ closedBall z 1)
    (hx : x ∈ closedBall c 1) (hl : 0 ≤ l) (hn : 0 ≤ n) (hs : 1 ≤ l+n)
    (hcomb : x-c = l • (a-c) + n • (b-c)) : x ∈ closedBall z 1 := by
  have endpt {y : Plane} (hy : dist y c = 1) (hyz : y ∈ closedBall z 1) :
      ‖z-c‖^2 ≤ 2 * inner ℝ (y-c) (z-c) := by
    rw [dist_eq_norm] at hy
    have h : ‖(y-c)-(z-c)‖ ≤ 1 := by simpa [dist_eq_norm, sub_sub_sub_cancel_right] using mem_closedBall.mp hyz
    have he := norm_sub_square (y-c) (z-c)
    rw [hy] at he
    nlinarith only [he, sq_le_sq' (by linarith [norm_nonneg ((y-c)-(z-c))]) h]
  have hp := mul_le_mul_of_nonneg_left (endpt ha haz) hl
  have hq := mul_le_mul_of_nonneg_left (endpt hb hbz) hn
  have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖z-c‖)
  have he := norm_sub_square (x-c) (z-c)
  rw [sub_sub_sub_cancel_right] at he
  have hdir : inner ℝ (x-c) (z-c) = l * inner ℝ (a-c) (z-c) + n * inner ℝ (b-c) (z-c) := by
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [hdir] at he
  have hx' : ‖x-c‖ ≤ 1 := by simpa [dist_eq_norm] using mem_closedBall.mp hx
  change dist x z ≤ 1
  rw [dist_eq_norm]
  nlinarith only [hp,hq,hh,he,sq_le_sq' (by linarith [norm_nonneg (x-c)]) hx', sq_nonneg (‖x-z‖-1)]

private theorem triangle_mem_disk {a b x z : Plane} {l n : ℝ} (hl : 0 ≤ l) (hn : 0 ≤ n)
    (hs : l+n ≤ 1) (hx : x = l • a + n • b) (h0 : (0:Plane) ∈ closedBall z 1)
    (ha : a ∈ closedBall z 1) (hb : b ∈ closedBall z 1) : x ∈ closedBall z 1 := by
  have he : x-z = l • (a-z) + n • (b-z) + (1-l-n) • (0-z) := by rw [hx]; module
  have bound {y : Plane} {t : ℝ} (ht : 0 ≤ t) (hy : y ∈ closedBall z 1) : ‖t • (y-z)‖ ≤ t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    simpa using mul_le_mul_of_nonneg_left (show ‖y-z‖ ≤ 1 from (dist_eq_norm y z) ▸ mem_closedBall.mp hy) ht
  change dist x z ≤ 1
  rw [dist_eq_norm, he]
  linarith [norm_add_le (l • (a-z) + n • (b-z)) ((1-l-n) • (0-z)),
    norm_add_le (l • (a-z)) (n • (b-z)), bound hl ha, bound hn hb, bound (by linarith : 0 ≤ 1-l-n) h0]

theorem wedge_beyond_chord {a b c z x : Plane} {l n k : ℝ}
    (hl : 0 ≤ l) (hn : 0 ≤ n) (hk : 0 ≤ k) (hc : c = -k • b)
    (ha : dist a c = 1) (hb : dist b c = 1) (hx : x ∈ closedBall c 1)
    (haPos : 0 < inner ℝ a (a-c)) (hbPos : 0 ≤ inner ℝ b (a-c))
    (hcomb : x = l • a + n • b) (hs : 1 < l+n)
    (haz : a ∈ closedBall z 1) (hbz : b ∈ closedBall z 1) : x ∈ closedBall z 1 := by
  have hxc : ‖x-c‖ ≤ 1 := by simpa [dist_eq_norm] using mem_closedBall.mp hx
  have hac : ‖a-c‖ = 1 := by simpa [dist_eq_norm] using ha
  have hh := real_inner_le_norm (x-c) (a-c)
  rw [hac, mul_one] at hh
  have he : x-c = (l-1) • a + n • b + (a-c) := by rw [hcomb]; module
  replace hh := hh.trans hxc
  rw [he, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hac] at hh
  have hl1 : l ≤ 1 := by
    by_contra! h
    nlinarith only [hh, hxc, mul_pos (sub_pos.mpr h) haPos, mul_nonneg hn hbPos]
  let t := (n+k*(1-l))/(1+k)
  have hkt : 0 < 1+k := by linarith
  have ht : 0 ≤ t := div_nonneg (by positivity [sub_nonneg.mpr hl1]) hkt.le
  have hcoef : (1+k)*t = n+k*(1-l) := by dsimp [t]; field_simp
  apply disk_sector ha hb haz hbz hx hl ht
  · by_contra! h
    nlinarith only [hcoef, hs, mul_lt_mul_of_pos_left h hkt]
  · calc
      x-c = l • a + (n+k) • b := by rw [hcomb,hc]; module
      _ = l • a + (l*k+(1+k)*t) • b := by rw [show n+k=l*k+(1+k)*t by linarith only [hcoef]]
      _ = _ := by rw [hc]; module

theorem wedge_mem_disk {a b c z x : Plane} {l n k : ℝ}
    (hl : 0 ≤ l) (hn : 0 ≤ n) (hk : 0 ≤ k) (hc : c = -k • b)
    (ha : dist a c = 1) (hb : dist b c = 1) (hx : x ∈ closedBall c 1)
    (haPos : 0 < inner ℝ a (a-c)) (hbPos : 0 ≤ inner ℝ b (a-c))
    (hcomb : x = l • a + n • b) (h0z : (0:Plane) ∈ closedBall z 1)
    (haz : a ∈ closedBall z 1) (hbz : b ∈ closedBall z 1) : x ∈ closedBall z 1 := by
  by_cases hs : l+n ≤ 1
  · exact triangle_mem_disk hl hn hs hcomb h0z haz hbz
  · exact wedge_beyond_chord hl hn hk hc ha hb hx haPos hbPos hcomb (lt_of_not_ge hs) haz hbz

theorem frame_inner {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) {i j : Fin 3} (hij : i ≠ j) :
    inner ℝ (u i) (u j) = -(1/2) := by
  have h := norm_sub_square (u i) (u j)
  rw [← dist_eq_norm, hu.2 _ _ hij, Real.sq_sqrt (by norm_num), hu.1, hu.1] at h
  linarith

theorem frame_third {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) : u 2 = -(u 0) - u 1 := by
  have hd (i : Fin 3) : inner ℝ (u i) (u i) = 1 := by rw [real_inner_self_eq_norm_sq, hu.1]; norm_num
  have h : u 0 + u 1 + u 2 = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_add_left, inner_add_right, hd, frame_inner hu (show (0:Fin 3) ≠ 1 by decide),
      frame_inner hu (show (1:Fin 3) ≠ 0 by decide), frame_inner hu (show (0:Fin 3) ≠ 2 by decide),
      frame_inner hu (show (2:Fin 3) ≠ 0 by decide), frame_inner hu (show (1:Fin 3) ≠ 2 by decide),
      frame_inner hu (show (2:Fin 3) ≠ 1 by decide)]
    norm_num
  linear_combination (norm := abel) h

private theorem frame_basis {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) :
    LinearIndependent ℝ ![u 0, u 1] := by
  rw [linearIndependent_fin2]
  change u 1 ≠ 0 ∧ ∀ s : ℝ, s • u 1 ≠ u 0
  constructor
  · intro h
    simpa [h] using hu.1 1
  · intro s h
    have h10 := congrArg (fun x => inner ℝ x (u 1)) h
    have h00 := congrArg (fun x => inner ℝ x (u 0)) h
    change inner ℝ (s • u 1) (u 1) = inner ℝ (u 0) (u 1) at h10
    change inner ℝ (s • u 1) (u 0) = inner ℝ (u 0) (u 0) at h00
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu.1, frame_inner hu (by decide)] at h10
    rw [real_inner_smul_left, frame_inner hu (by decide), real_inner_self_eq_norm_sq, hu.1] at h00
    linarith

theorem frame_wedge_cover {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (x : Plane) :
    ∃ (i j : Fin 3) (l n : ℝ), i ≠ j ∧ 0 ≤ l ∧ 0 ≤ n ∧ x = l • u i - n • u j := by
  have hsp := (frame_basis hu).span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace])
  rw [Matrix.range_cons_cons_empty] at hsp
  obtain ⟨s,t,h⟩ := Submodule.mem_span_pair.mp (show x ∈ Submodule.span ℝ {u 0,u 1} from hsp ▸ Submodule.mem_top)
  have h2 := frame_third hu
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rcases le_total t s with hc | hc
    · exact ⟨0,2,s-t,t,by decide,by linarith,ht,by rw [← h,h2]; module⟩
    · exact ⟨1,2,t-s,s,by decide,by linarith,hs,by rw [← h,h2]; module⟩
  · exact ⟨0,1,s,-t,by decide,hs,by linarith,by rw [← h]; module⟩
  · exact ⟨1,0,t,-s,by decide,ht,by linarith,by rw [← h]; module⟩
  · rcases le_total t s with hc | hc
    · exact ⟨2,1,-s,s-t,by decide,by linarith,by linarith,by rw [← h,h2]; module⟩
    · exact ⟨2,0,-t,t-s,by decide,by linarith,by linarith,by rw [← h,h2]; module⟩

theorem align_point (a b : Plane) : ∃ e : Plane ≃ᵃⁱ[ℝ] Plane,
    e a = b ∧ ∀ x, dist x a = dist x b → e x = x := by
  let f := (ℝ ∙ (b-a))ᗮ.reflection.toAffineIsometryEquiv
  let e := ((AffineIsometryEquiv.vaddConst (𝕜 := ℝ) a).symm.trans f).trans
    (AffineIsometryEquiv.vaddConst (𝕜 := ℝ) b)
  have he (x : Plane) : e x = (ℝ ∙ (b-a))ᗮ.reflection (x-a) + b := rfl
  refine ⟨e, by simp [he], fun x hx => ?_⟩
  have h := Submodule.reflection_sub (show ‖x-a‖ = ‖x-b‖ by simpa [dist_eq_norm] using hx)
  rw [sub_sub_sub_cancel_left] at h
  rw [he,h,sub_add_cancel]

theorem align_triangles {u v : Fin 3 → Plane}
    (h : ∀ i j, dist (u i) (u j) = dist (v i) (v j)) :
    ∃ e : Plane ≃ᵃⁱ[ℝ] Plane, ∀ i, e (u i) = v i := by
  obtain ⟨f,h0,_⟩ := align_point (u 0) (v 0)
  obtain ⟨g,h1,hg⟩ := align_point (f (u 1)) (v 1)
  have h0' : g (f (u 0)) = v 0 := (hg _ (by rw [f.dist_map,h 0 1,h0])).trans h0
  let w := f.trans g
  have hw0 : w (u 0) = v 0 := h0'
  have hw1 : w (u 1) = v 1 := h1
  obtain ⟨k,h2,hk⟩ := align_point (w (u 2)) (v 2)
  refine ⟨w.trans k, fun i => ?_⟩
  fin_cases i
  · exact (hk (w (u 0)) (by rw [w.dist_map,h 0 2,hw0])).trans hw0
  · exact (hk (w (u 1)) (by rw [w.dist_map,h 1 2,hw1])).trans hw1
  · exact h2

private theorem scaled_frame_dist {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) {i j : Fin 3} (hij : i ≠ j) :
    dist ((1/Real.sqrt 3) • u i) ((1/Real.sqrt 3) • u j) = 1 := by
  rw [dist_eq_norm, ← smul_sub, norm_smul_of_nonneg (by positivity), ← dist_eq_norm, hu.2 _ _ hij]
  field_simp

theorem radialCaps_at_minRadius {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) :
    radialCaps (1-1/Real.sqrt 3) u = reuleaux (fun i => (1/Real.sqrt 3) • u i) := by
  let R := 1/Real.sqrt 3
  let r := 1-R
  have hR : 0 < R := by dsimp [R]; positivity
  have hr : 0 < r := minRadius_pos
  have hrR : r+R = 1 := by dsimp [r]; ring
  have hRr : 1-r=R := by linarith
  let A := fun i => R • u i
  let B := fun i => (-r) • u i
  have hAn (i : Fin 3) : ‖A i‖ = R := by simp [A, norm_smul_of_nonneg hR.le, hu.1]
  have hBn (i : Fin 3) : ‖B i‖ = r := by simp [B, norm_smul, Real.norm_eq_abs,abs_of_nonneg hr.le, hu.1]
  have hA (i j : Fin 3) (hij : i ≠ j) : dist (A i) (A j) = 1 := scaled_frame_dist hu hij
  have hAB (j : Fin 3) : dist (B j) (A j) = 1 := by
    rw [dist_eq_norm,show B j - A j = -(u j) by dsimp [B,A]; rw [← sub_smul,show -r-R = -1 by linarith, neg_one_smul]]
    simp [hu.1]
  change capBody 0 r (fun i => (1-r) • u i) = reuleaux A
  rw [hRr]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    apply mem_iInter.mpr
    intro j
    apply hi (A j)
    · intro y hy
      apply mem_closedBall.mpr
      have hh := dist_triangle y 0 (A j)
      rw [dist_zero_left,hAn] at hh
      linarith [mem_closedBall.mp hy]
    · change dist (A i) (A j) ≤ 1
      by_cases he : i=j
      · simp [he]
      · exact (hA _ _ he).le
  · intro x hx
    obtain ⟨i,j,l,n,hij,hl,hn,hcomb⟩ := frame_wedge_cover hu x
    apply mem_iUnion.mpr
    refine ⟨i, fun z hz haz => ?_⟩
    have hc : A j = -(R/r) • B j := by dsimp [A,B]; rw [smul_smul]; congr 1; field_simp
    have hapos : 0 < inner ℝ (A i) (A i - A j) := by
      simp only [A, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, frame_inner hu hij]
      nlinarith only [sq_pos_of_pos hR]
    have hbpos : 0 ≤ inner ℝ (B j) (A i - A j) := by
      simp only [B,A,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu.1, frame_inner hu hij.symm]
      nlinarith only [mul_pos hr hR]
    apply wedge_mem_disk (l := l/R) (n := n/r) (div_nonneg hl hR.le) (div_nonneg hn hr.le)
      (div_nonneg hR.le hr.le) hc (hA i j hij) (hAB j) (mem_iInter.mp hx j) hapos hbpos
    · dsimp [A,B]
      rw [smul_smul,smul_smul,div_mul_cancel₀ _ hR.ne',mul_neg,div_mul_cancel₀ _ hr.ne',neg_smul]
      simpa [sub_eq_add_neg] using hcomb
    · exact hz (by simpa using hr.le)
    · exact haz
    · apply hz
      simp only [mem_closedBall,dist_zero_right,hBn,le_refl]

theorem eigenvalue_at_minRadius {u v : Fin 3 → Plane} (hu : IsEquilateralFrame u)
    (hv : ∀ i j, i ≠ j → dist (v i) (v j) = 1) (p : ℝ) :
    firstEigenvalue (radialCaps (1-1/Real.sqrt 3) u) p = firstEigenvalue (reuleaux v) p := by
  let a := fun i => (1/Real.sqrt 3) • u i
  obtain ⟨e,he⟩ := align_triangles (u := a) (v := v) (by
    intro i j
    by_cases h : i=j
    · simp [h]
    · exact (scaled_frame_dist hu h).trans (hv _ _ h).symm)
  have hpre : e ⁻¹' reuleaux v = reuleaux a := by
    ext x
    change (e x ∈ ⋂ i, closedBall (v i) 1) ↔ x ∈ ⋂ i, closedBall (a i) 1
    simp only [mem_iInter, mem_closedBall, ← he, e.dist_map]
  rw [radialCaps_at_minRadius hu]
  change firstEigenvalue (reuleaux a) p = _
  rw [← hpre]
  exact eigenvalue_preimage_rigid _ _ _

open MeasureTheory Filter

open scoped Topology ContDiff

theorem dilate_trial {K : Set Plane} {s p q : ℝ} (hs : 0 < s) (hq : q ∈ trialValues K p) :
    s^p * q ∈ trialValues ((fun x : Plane => s • x) ⁻¹' K) p := by
  obtain ⟨f,hf0,hf,hsupp,rfl⟩ := hq
  let e := Homeomorph.smulOfNeZero (α := Plane) s hs.ne'
  refine ⟨fun x => f (s • x), ?_, hf.comp (show ContDiff ℝ ∞ (fun x : Plane => s • x) by fun_prop), ?_, ?_⟩
  · intro h
    apply hf0
    funext y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact congrFun h x
  · change tsupport (f ∘ e) ⊆ interior (e ⁻¹' K)
    rw [tsupport_comp_eq_preimage, ← e.preimage_interior]
    exact preimage_mono hsupp
  · have scale (g : Plane → ℝ) : (∫ x, g (s • x)) = (s^2)⁻¹ * ∫ x, g x := by
      simpa [finrank_euclideanSpace] using Measure.integral_comp_smul_of_nonneg volume g s (hR := hs.le)
    have grad (x : Plane) : ‖fderiv ℝ (fun y : Plane => f (s • y)) x‖ ^ p =
        s^p * ‖fderiv ℝ f (s • x)‖ ^ p := by
      rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs, Real.mul_rpow hs.le (norm_nonneg _)]
    simp_rw [grad]
    rw [integral_const_mul, scale (fun y => ‖fderiv ℝ f y‖ ^ p), scale (fun y => |f y|^p)]
    field_simp

theorem dilate_eigenvalue_le {K : Set Plane} (hK : (interior K).Nonempty) {s : ℝ} (hs : 0 < s) (p : ℝ) :
    firstEigenvalue ((fun x : Plane => s • x) ⁻¹' K) p ≤ s^p * firstEigenvalue K p := by
  rw [mul_comm, ← div_le_iff₀ (Real.rpow_pos_of_pos hs p)]
  apply le_csInf (trialValues_nonempty hK p)
  intro q hq
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hs p),mul_comm q]
  refine csInf_le ?_ (dilate_trial hs hq)
  refine ⟨0, ?_⟩
  rintro _ ⟨f,_,_,_,rfl⟩
  exact div_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)

end BlaschkeLebesgue.H2Endpoints

end

section

open Set Metric OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints

namespace BlaschkeLebesgue.CircularHexagons

def spindle (a b : Plane) : Set Plane :=
  {x | ∀ z, a ∈ closedBall z 1 → b ∈ closedBall z 1 → x ∈ closedBall z 1}

def radialFan (a b : Plane) : Set Plane := convexHull ℝ (insert 0 (spindle a b))

def circularHexagon (r : ℝ) (u : Fin 3 → Plane) : Set Plane :=
  {x | ∃ i j, i ≠ j ∧ x ∈ radialFan ((1-r) • u i) ((-r) • u j)}

theorem spindle_subset_fan (a b : Plane) : spindle a b ⊆ radialFan a b :=
  (subset_insert _ _).trans (subset_convexHull _ _)

theorem fan_subset_disk {a b z : Plane} (h0 : (0:Plane) ∈ closedBall z 1)
    (ha : a ∈ closedBall z 1) (hb : b ∈ closedBall z 1) : radialFan a b ⊆ closedBall z 1 :=
  convexHull_min (insert_subset h0 (fun _ hx => hx z ha hb)) (convex_closedBall z 1)

theorem hexagon_subset_radialCaps {r : ℝ} (hr : 0 ≤ r) {u : Fin 3 → Plane}
    (hu : ∀ i, ‖u i‖ = 1) : circularHexagon r u ⊆ radialCaps r u := by
  rintro x ⟨i,j,_,hx⟩
  apply mem_iUnion.mpr
  refine ⟨i, fun z hz ha => fan_subset_disk (hz (mem_closedBall_self hr)) ha (hz ?_) hx⟩
  simp [mem_closedBall,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hu]

theorem triangle_subset_fan {a b : Plane} {l n : ℝ} (hl : 0 ≤ l) (hn : 0 ≤ n) (hs : l+n ≤ 1) :
    l • a + n • b ∈ radialFan a b := by
  apply mem_convexHull_of_exists_fintype ![1-l-n,l,n] ![0,a,b]
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]; ring
  · intro i; fin_cases i
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (fun _ ha _ => ha : a ∈ spindle a b)
    · exact mem_insert_of_mem _ (fun _ _ hb => hb : b ∈ spindle a b)
  · simp [Fin.sum_univ_three]

theorem wedge_mem_fan {a b c x : Plane} {l n k : ℝ}
    (hl : 0 ≤ l) (hn : 0 ≤ n) (hk : 0 ≤ k) (hc : c = -k • b)
    (ha : dist a c = 1) (hb : dist b c = 1) (hx : x ∈ closedBall c 1)
    (haPos : 0 < inner ℝ a (a-c)) (hbPos : 0 ≤ inner ℝ b (a-c))
    (hcomb : x = l • a + n • b) : x ∈ radialFan a b := by
  by_cases hs : l+n ≤ 1
  · exact hcomb ▸ triangle_subset_fan hl hn hs
  · exact spindle_subset_fan a b (fun _ haz hbz =>
      wedge_beyond_chord hl hn hk hc ha hb hx haPos hbPos hcomb (lt_of_not_ge hs) haz hbz)

theorem hexagon_at_minRadius {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) :
    circularHexagon (1-1/Real.sqrt 3) u = reuleaux (fun i => (1/Real.sqrt 3) • u i) := by
  apply Subset.antisymm
  · exact (hexagon_subset_radialCaps minRadius_pos.le hu.1).trans (radialCaps_at_minRadius hu).subset
  intro x hx
  let R := 1/Real.sqrt 3
  let r := 1-R
  have hR : 0 < R := by dsimp [R]; positivity
  have hr : 0 < r := minRadius_pos
  have hrR : r+R = 1 := by dsimp [r]; ring
  have hRr : 1-r=R := by linarith
  let A := fun i => R • u i
  let B := fun i => (-r) • u i
  obtain ⟨i,j,l,n,hij,hl,hn,hcomb⟩ := frame_wedge_cover hu x
  have hA : dist (A i) (A j) = 1 := by
    dsimp [A]
    rw [dist_eq_norm,← smul_sub,norm_smul_of_nonneg hR.le,← dist_eq_norm,hu.2 _ _ hij]
    dsimp [R]; field_simp
  have hAB : dist (B j) (A j) = 1 := by
    rw [dist_eq_norm,show B j - A j = -(u j) by dsimp [B,A]; rw [← sub_smul,show -r-R = -1 by linarith, neg_one_smul]]
    simp [hu.1]
  have hc : A j = -(R/r) • B j := by dsimp [A,B]; rw [smul_smul]; congr 1; field_simp
  have hapos : 0 < inner ℝ (A i) (A i - A j) := by
    simp only [A, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, frame_inner hu hij]
    nlinarith only [sq_pos_of_pos hR]
  have hbpos : 0 ≤ inner ℝ (B j) (A i - A j) := by
    simp only [B,A,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu.1, frame_inner hu hij.symm]
    nlinarith only [mul_pos hr hR]
  refine ⟨i,j,hij,?_⟩
  change x ∈ radialFan ((1-r) • u i) (B j)
  rw [hRr]
  apply wedge_mem_fan (l := l/R) (n := n/r) (div_nonneg hl hR.le) (div_nonneg hn hr.le)
    (div_nonneg hR.le hr.le) hc hA hAB (mem_iInter.mp hx j) hapos hbpos
  dsimp [A,B]
  rw [smul_smul,smul_smul,div_mul_cancel₀ _ hR.ne',mul_neg,div_mul_cancel₀ _ hr.ne',neg_smul]
  simpa [sub_eq_add_neg] using hcomb

end BlaschkeLebesgue.CircularHexagons

end

section

open Set Metric OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons

namespace BlaschkeLebesgue.CircularSectors

def wedge (a b : Plane) : Set Plane := {x | ∃ l n : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ x = l • a + n • b}

def point (e f : Plane) (s t : ℝ) : Plane := s • e + t • f

theorem inner_point {e f : Plane} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2)
    (a b c d : ℝ) : inner ℝ (point e f a b) (point e f c d) = a*c+b*d+(a*d+b*c)/2 := by
  have hfe : inner ℝ f e = 1/2 := (real_inner_comm ..).trans hef
  simp only [point,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,he,hf,hef,hfe]
  ring

theorem point_sub (e f : Plane) (a b c d : ℝ) :
    point e f a b - point e f c d = point e f (a-c) (b-d) := by dsimp [point]; module

private theorem radial_coeff_le {a b c x : Plane} {l n : ℝ}
    (hn : 0 ≤ n) (hx : x ∈ closedBall c 1) (ha : dist a c = 1)
    (hapos : 0 < inner ℝ a (a-c)) (hbpos : 0 ≤ inner ℝ b (a-c))
    (hc : x = l • a + n • b) : l ≤ 1 := by
  have hxc : ‖x-c‖ ≤ 1 := by simpa [dist_eq_norm] using mem_closedBall.mp hx
  have hac : ‖a-c‖ = 1 := by simpa [dist_eq_norm] using ha
  have hh := real_inner_le_norm (x-c) (a-c)
  rw [hac,mul_one] at hh
  replace hh := hh.trans hxc
  have he : x-c = (l-1) • a + n • b + (a-c) := by rw [hc]; module
  rw [he,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hac] at hh
  by_contra! h
  nlinarith only [hh,mul_pos (sub_pos.mpr h) hapos,mul_nonneg hn hbpos]

theorem wedge_disk_subset_fan {a b c : Plane} {k m : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m)
    (hc : c = (-k) • a + (-m) • b) (ha : dist a c = 1) (hb : dist b c = 1)
    (haPos : 0 < inner ℝ a (a-c)) (hab : 0 ≤ inner ℝ a (b-c))
    (hbPos : 0 < inner ℝ b (b-c)) (hba : 0 ≤ inner ℝ b (a-c)) :
    wedge a b ∩ closedBall c 1 ⊆ radialFan a b := by
  rintro x ⟨⟨l,n,hl,hn,hx⟩,hD⟩
  by_cases hs : l+n ≤ 1
  · exact hx ▸ triangle_subset_fan hl hn hs
  apply spindle_subset_fan
  intro z haz hbz
  have hl1 := radial_coeff_le hn hD ha haPos hba hx
  have hn1 := radial_coeff_le hl hD hb hbPos hab (hx.trans (add_comm ..))
  let D := 1+k+m
  have hden : 0 < D := by dsimp [D]; linarith
  let s := (l*(1+m)+k*(1-n))/D
  let t := (n*(1+k)+m*(1-l))/D
  have hs' : 0 ≤ s := div_nonneg (by positivity [sub_nonneg.mpr hn1]) hden.le
  have ht' : 0 ≤ t := div_nonneg (by positivity [sub_nonneg.mpr hl1]) hden.le
  have hst : 1 ≤ s+t := by dsimp [s,t]; rw [← add_div,le_div_iff₀ hden]; dsimp [D]; linarith
  apply disk_sector ha hb haz hbz hD hs' ht' hst
  have hsc : l+k = (1+k)*s + k*t := by dsimp [s,t]; field_simp; dsimp [D]; ring
  have htc : n+m = m*s + (1+m)*t := by dsimp [s,t]; field_simp; dsimp [D]; ring
  calc
    x-c = (l+k) • a + (n+m) • b := by rw [hx,hc]; module
    _ = _ := by rw [hsc,htc,hc]; module

def chordSq (R r : ℝ) : ℝ := R^2 + r^2 - R*r

noncomputable def arcOffset (R r : ℝ) : ℝ := Real.sqrt ((1-chordSq R r/4)/(3*chordSq R r))

noncomputable def arcCenter (R r : ℝ) (e f : Plane) : Plane :=
  point e f (R/2-arcOffset R r*(2*r-R)) (r/2-arcOffset R r*(2*R-r))

private lemma offset_sign {x y d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hbound : d ≤ 2*y-x) (hD : d = chordSq x y) (ht2 : 3*d*t^2 = 1-d/4) :
    x/2 ≤ t*(2*y-x) := by
  have hpos : 0 ≤ 2*y-x := hd.le.trans hbound
  apply (sq_le_sq₀ (by positivity) (mul_nonneg ht hpos)).mp
  apply (mul_le_mul_iff_right₀ (show 0 < 12*d by positivity)).mp
  calc
    12*d*(x/2)^2 = 3*d*x^2 := by ring
    _ ≤ 3*d*x^2 + 4*((2*y-x)-d)*((2*y-x)+d) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hbound) (add_nonneg hpos hd.le)]
    _ = (4-d)*(2*y-x)^2 := by rw [hD]; dsimp [chordSq]; ring
    _ = 12*d*(t*(2*y-x))^2 := by linear_combination (norm := ring) -4*(2*y-x)^2*ht2

theorem arc_center_geometry {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2)
    {e f : Plane} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2) :
    let R := 1-r
    let c := arcCenter R r e f
    dist (R • e) c = 1 ∧ dist (r • f) c = 1 ∧
      ∃ k m : ℝ, 0 ≤ k ∧ 0 ≤ m ∧ c = point e f (-k) (-m) := by
  let R := 1-r
  let d := chordSq R r
  let t := arcOffset R r
  have hr := minRadius_pos.trans_le hlo
  have hR : 0 < R := by dsimp [R]; linarith
  have hsum : R+r=1 := by dsimp [R]; ring
  have hd : 0 < d := by dsimp [d,chordSq]; nlinarith only [sq_nonneg (R-r),mul_pos hR hr]
  have hd1 : d ≤ 1 := by dsimp [d,chordSq,R]; nlinarith [mul_nonneg hr.le hR.le,show r*(1-r) ≥ 0 from mul_nonneg hr.le hR.le]
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : 3*d*t^2 = 1-d/4 := by
    have heq : t^2 = (1-d/4)/(3*d) := Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
    rw [heq]; field_simp
  have hRs : R^2 ≤ 1/3 := by
    have hR' : R ≤ 1/Real.sqrt 3 := by dsimp [R]; linarith
    calc R^2 ≤ (1/Real.sqrt 3)^2 := (sq_le_sq₀ hR.le (by positivity)).mpr hR'
         _ = _ := by norm_num [div_pow,Real.sq_sqrt]
  have hrs : r^2 ≤ 1/3 := by nlinarith only [(sq_le_sq₀ hr.le (by norm_num : 0 ≤ (1/2:ℝ))).mpr hhi]
  have hk := offset_sign hd ht hR.le (show d ≤ 2*r-R by dsimp [d,chordSq,R] at *; nlinarith only [hRs]) rfl ht2
  have hm := offset_sign hd ht hr.le (show d ≤ 2*R-r by dsimp [d,chordSq,R]; nlinarith only [hrs])
    (show d=chordSq r R by dsimp [d,chordSq]; ring) ht2
  change dist (R • e) _ = 1 ∧ dist (r • f) _ = 1 ∧ _
  let k := t*(2*r-R)-R/2
  let m := t*(2*R-r)-r/2
  have hc : arcCenter R r e f = point e f (-k) (-m) := by dsimp [arcCenter,k,m,t]; congr 1 <;> ring
  have hdist (x y : ℝ) : dist (point e f x y) (arcCenter R r e f)^2 =
      (x+k)^2 + (y+m)^2 + (x+k)*(y+m) := by
    rw [hc,dist_eq_norm,point_sub,← real_inner_self_eq_norm_sq,inner_point he hf hef]; ring
  have hnorm (x y : ℝ) (h : (x+k)^2+(y+m)^2+(x+k)*(y+m) = d/4+3*d*t^2) :
      dist (point e f x y) (arcCenter R r e f) = 1 := by nlinarith only [hdist x y,h,ht2,dist_nonneg (x := point e f x y) (y := arcCenter R r e f)]
  refine ⟨?_,?_,k,m,sub_nonneg.mpr hk,sub_nonneg.mpr hm,hc⟩
  · convert hnorm R 0 (by dsimp [k,m,d,chordSq]; ring) using 2; simp [point]
  · convert hnorm 0 r (by dsimp [k,m,d,chordSq]; ring) using 2; simp [point]

private theorem tangent_side {a b n : Plane} (hn : ‖n‖ = 1) (ha : inner ℝ a n = 0)
    (hb : ‖b-a‖^2 ≤ 2*inner ℝ b n) : radialFan a b ⊆ {x | 0 ≤ inner ℝ x n} := by
  apply convexHull_min _ (convex_halfSpace_ge ⟨fun _ _ => inner_add_left ..,fun _ _ => real_inner_smul_left ..⟩ _)
  apply insert_subset (by simp)
  intro x hx
  let z := a+n
  have haz : a ∈ closedBall z 1 := by simp [z,mem_closedBall,dist_eq_norm,hn]
  have hbz : b ∈ closedBall z 1 := by
    have he := norm_sub_square (b-a) n
    rw [inner_sub_left,ha,hn] at he
    change dist b (a+n) ≤ 1
    rw [dist_eq_norm, ← sub_sub]
    nlinarith only [he,hb,sq_nonneg (‖b-a-n‖-1)]
  have h := hx z haz hbz
  have hdist : ‖z-x‖ ≤ 1 := by rw [← dist_eq_norm,dist_comm]; exact h
  have hinner := real_inner_le_norm (z-x) n
  rw [hn,mul_one,inner_sub_left,show z=a+n from rfl,inner_add_left,ha,real_inner_self_eq_norm_sq,hn] at hinner
  change 0 ≤ inner ℝ x n
  linarith

private theorem every_point {e f : Plane} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2) (x : Plane) :
    ∃ s t, x = point e f s t := by
  have hind : LinearIndependent ℝ ![e,f] := by
    rw [linearIndependent_fin2]
    change f ≠ 0 ∧ ∀ s : ℝ, s • f ≠ e
    refine ⟨fun h => by simp [h] at hf,fun s hs => ?_⟩
    have h₁ : inner ℝ (s • f) f = inner ℝ e f := congrArg (fun z => inner ℝ z f) hs
    have h₂ : inner ℝ (s • f) e = inner ℝ e e := congrArg (fun z => inner ℝ z e) hs
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hf,hef] at h₁
    have hfe : inner ℝ f e = 1/2 := (real_inner_comm ..).trans hef
    rw [real_inner_smul_left,hfe,real_inner_self_eq_norm_sq,he] at h₂
    linarith
  have hsp := hind.span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace])
  rw [Matrix.range_cons_cons_empty] at hsp
  obtain ⟨s,t,h⟩ := Submodule.mem_span_pair.mp (show x ∈ Submodule.span ℝ {e,f} from hsp ▸ Submodule.mem_top)
  exact ⟨s,t,h.symm⟩

private theorem fan_sign {e f : Plane} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2)
    {R r s t : ℝ} (hr : 0 ≤ r) (hd : chordSq R r ≤ r) (hx : point e f s t ∈ radialFan (R • e) (r • f)) : 0 ≤ t := by
  let q := 1/Real.sqrt 3
  let n := point e f (-q) (2*q)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq2 : q^2 = 1/3 := by dsimp [q]; norm_num [div_pow, Real.sq_sqrt]
  have hq1 : 1 ≤ 3*q := by nlinarith only [hq,hq2,sq_nonneg (q-1)]
  have hn : ‖n‖ = 1 := by
    have hh := inner_point he hf hef (-q) (2*q) (-q) (2*q)
    rw [real_inner_self_eq_norm_sq] at hh
    nlinarith only [hh,hq2,norm_nonneg n]
  have hi (a b : ℝ) : inner ℝ (point e f a b) n = 3*q*b/2 := by
    rw [show n=point e f (-q) (2*q) from rfl,inner_point he hf hef]; ring
  have h0 : inner ℝ (R • e) n = 0 := by simpa [point] using hi R 0
  have hz : inner ℝ (r • f) n = 3*q*r/2 := by simpa [point] using hi 0 r
  have hd2 : ‖r • f - R • e‖^2 = chordSq R r := by
    have h := inner_point he hf hef (-R) r (-R) r
    rw [real_inner_self_eq_norm_sq] at h
    rw [show r • f - R • e = point e f (-R) r by dsimp [point]; module,h]
    dsimp [chordSq]; ring
  have hh := tangent_side hn h0 (show ‖r • f - R • e‖^2 ≤ 2*inner ℝ (r • f) n by
    rw [hd2,hz]; nlinarith only [hd,mul_le_mul_of_nonneg_right hq1 hr]) hx
  change 0 ≤ inner ℝ (point e f s t) n at hh
  rw [hi] at hh
  by_contra! ht
  nlinarith only [hh,mul_neg_of_pos_of_neg hq ht]

private theorem fan_swap (a b : Plane) : radialFan a b = radialFan b a := by
  have hs : spindle a b = spindle b a := Set.ext fun _ => ⟨fun h z hb ha => h z ha hb,fun h z ha hb => h z hb ha⟩
  rw [radialFan,radialFan,hs]

theorem fan_subset_wedge {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {e f : Plane}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2) : radialFan ((1-r) • e) (r • f) ⊆ wedge ((1-r) • e) (r • f) := by
  let R := 1-r
  have hr := minRadius_pos.trans_le hlo
  have hR : 0 < R := by dsimp [R]; linarith
  have hthird : 1/3 ≤ r := by
    have hs : 0 < Real.sqrt 3 := by positivity
    have hs' : 1/Real.sqrt 3 ≤ 2/3 := (div_le_iff₀ hs).mpr (by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ)),Real.sqrt_nonneg 3])
    linarith
  have hd : chordSq R r ≤ r := by dsimp [chordSq,R]; nlinarith only [mul_nonneg (show 0 ≤ 3*r-1 by linarith) hR.le]
  have hd' : chordSq r R ≤ R := by dsimp [chordSq,R] at hd ⊢; linarith
  rintro x hx
  obtain ⟨s,t,hx'⟩ := every_point he hf hef x
  have ht := fan_sign he hf hef hr.le hd (hx' ▸ hx)
  have hs : 0 ≤ s := by
    apply fan_sign hf he ((real_inner_comm ..).trans hef) hR.le hd' (s := t)
    simpa only [fan_swap (r • f) (R • e),point,add_comm (t • f) (s • e)] using (show point e f s t ∈ radialFan (R • e) (r • f) from hx' ▸ hx)
  refine ⟨s/R,t/r,by positivity,by positivity,?_⟩
  rw [smul_smul,smul_smul,div_mul_cancel₀ _ hR.ne',div_mul_cancel₀ _ hr.ne']
  exact hx'

theorem fan_eq_sector {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {e f : Plane}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2) :
    let R := 1-r
    let c := arcCenter R r e f
    (0:Plane) ∈ ball c 1 ∧ radialFan (R • e) (r • f) = wedge (R • e) (r • f) ∩ closedBall c 1 := by
  let R := 1-r
  let c := arcCenter R r e f
  have hr := minRadius_pos.trans_le hlo
  have hR : 0 < R := by dsimp [R]; linarith
  obtain ⟨ha,hb,k,m,hk,hm,hc⟩ := arc_center_geometry hlo hhi he hf hef
  have hfe : inner ℝ f e = 1/2 := (real_inner_comm ..).trans hef
  have hec : inner ℝ e c = -k-m/2 := by
    rw [show c=point e f (-k) (-m) from hc]; simp [point,inner_add_right,real_inner_smul_right,he,hef]; ring
  have hfc : inner ℝ f c = -m-k/2 := by
    rw [show c=point e f (-k) (-m) from hc]; simp [point,inner_add_right,real_inner_smul_right,hf,hfe]; ring
  have hza : inner ℝ (R • e) c ≤ 0 := by rw [real_inner_smul_left,hec]; exact mul_nonpos_of_nonneg_of_nonpos hR.le (by linarith)
  have hzb : inner ℝ (r • f) c ≤ 0 := by rw [real_inner_smul_left,hfc]; exact mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)
  have h0 : (0:Plane) ∈ ball c 1 := by
    have hh := norm_sub_square (R • e) c
    rw [← dist_eq_norm,show dist (R • e) c = 1 from ha,norm_smul_of_nonneg hR.le,he,mul_one] at hh
    rw [mem_ball,dist_zero_left]
    nlinarith only [hh,hza,sq_pos_of_pos hR,sq_nonneg (‖c‖-1)]
  refine ⟨h0,Subset.antisymm (subset_inter (fan_subset_wedge hlo hhi he hf hef)
    (fan_subset_disk (ball_subset_closedBall h0) (mem_closedBall.mpr ha.le) (mem_closedBall.mpr hb.le))) ?_⟩
  have hc' : c = -(k/R) • (R • e) + -(m/r) • (r • f) := by
    rw [show c=point e f (-k) (-m) from hc,smul_smul,smul_smul,neg_mul,neg_mul,div_mul_cancel₀ _ hR.ne',div_mul_cancel₀ _ hr.ne']; rfl
  apply wedge_disk_subset_fan (div_nonneg hk hR.le) (div_nonneg hm hr.le) hc' ha hb
  · rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_smul_of_nonneg hR.le,he]; nlinarith only [hza,sq_pos_of_pos hR]
  · rw [inner_sub_right,real_inner_smul_left,real_inner_smul_right,hef]
    nlinarith only [hza,mul_pos hR hr,show inner ℝ (R • e) c = R*inner ℝ e c from real_inner_smul_left ..]
  · rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_smul_of_nonneg hr.le,hf]; nlinarith only [hzb,sq_pos_of_pos hr]
  · rw [inner_sub_right,real_inner_smul_left,real_inner_smul_right,hfe]
    nlinarith only [hzb,mul_pos hR hr,show inner ℝ (r • f) c = r*inner ℝ f c from real_inner_smul_left ..]

abbrev Side := {ij : Fin 3 × Fin 3 // ij.1 ≠ ij.2}

noncomputable def sideCenter (r : ℝ) (u : Fin 3 → Plane) (s : Side) : Plane :=
  arcCenter (1-r) r (u s.val.1) (-u s.val.2)

def sideWedge (r : ℝ) (u : Fin 3 → Plane) (s : Side) : Set Plane :=
  wedge ((1-r) • u s.val.1) ((-r) • u s.val.2)

private theorem side_angle {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side) :
    inner ℝ (u s.val.1) (-u s.val.2) = 1/2 := by rw [inner_neg_right,frame_inner hu s.property]; ring

theorem side_sector {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) : (0:Plane) ∈ ball (sideCenter r u s) 1 ∧
    radialFan ((1-r) • u s.val.1) ((-r) • u s.val.2) = sideWedge r u s ∩ closedBall (sideCenter r u s) 1 := by
  simpa [sideCenter,sideWedge,neg_smul] using fan_eq_sector hlo hhi (hu.1 s.val.1)
    (show ‖-u s.val.2‖=1 by simp [hu.1]) (side_angle hu s)

private theorem farther_vertex {e f a b c : Plane} {k m t : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hc : c = point e f (-k) (-m)) (hz : ‖a‖=‖b‖) (he : inner ℝ a e ≤ inner ℝ b e)
    (hf : inner ℝ a f ≤ inner ℝ b f) : dist (t • a) c ≤ dist (t • b) c := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm,norm_sub_square,norm_smul_of_nonneg ht,hz,real_inner_smul_left]
  have h : inner ℝ b c ≤ inner ℝ a c := by
    simp only [hc,point,inner_add_right,real_inner_smul_right]
    nlinarith only [mul_le_mul_of_nonneg_left he hk,mul_le_mul_of_nonneg_left hf hm]
  linarith only [mul_le_mul_of_nonneg_left h ht]

theorem all_vertices_mem {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) (k : Fin 3) :
    (1-r) • u k ∈ closedBall (sideCenter r u s) 1 ∧ (-r) • u k ∈ closedBall (sideCenter r u s) 1 := by
  let i := s.val.1
  let j := s.val.2
  have hr := minRadius_pos.trans_le hlo
  have hR : 0 ≤ 1-r := by linarith
  have hii (l : Fin 3) : inner ℝ (u l) (u l) = 1 := by rw [real_inner_self_eq_norm_sq,hu.1]; norm_num
  have hmax (i j : Fin 3) : inner ℝ (u i) (u j) ≤ 1 := by simpa [hu.1] using real_inner_le_norm (u i) (u j)
  have hmin (i j : Fin 3) : -(1/2) ≤ inner ℝ (u i) (u j) := by
    by_cases h : i=j
    · rw [h,hii]; norm_num
    · exact (frame_inner hu h).ge
  obtain ⟨ha,hb,a,b,hka,hmb,hc⟩ := arc_center_geometry hlo hhi (hu.1 i) (show ‖-u j‖=1 by simp [hu.1]) (side_angle hu s)
  constructor
  · apply mem_closedBall.mpr
    exact (farther_vertex hka hmb hR hc ((hu.1 k).trans (hu.1 i).symm) (by rw [hii]; exact hmax ..)
      (by rw [side_angle hu s,inner_neg_right]; linarith [hmin k j])).trans ha.le
  · rw [neg_smul,← smul_neg]
    apply mem_closedBall.mpr
    apply (farther_vertex hka hmb hr.le hc (by simp [hu.1] : ‖-u k‖ = ‖-u j‖) ?_ ?_).trans hb.le
    · rw [inner_neg_left,inner_neg_left,frame_inner hu s.property.symm]; linarith [hmin k i]
    · rw [inner_neg_neg,inner_neg_neg,hii]; exact hmax ..

theorem hexagon_eq_disks {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) : circularHexagon r u = ⋂ s : Side, closedBall (sideCenter r u s) 1 := by
  apply Subset.antisymm
  · rintro x ⟨i,j,_,hx⟩
    apply mem_iInter.mpr
    intro s
    exact fan_subset_disk (ball_subset_closedBall (side_sector hlo hhi hu s).1)
      (all_vertices_mem hlo hhi hu s i).1 (all_vertices_mem hlo hhi hu s j).2 hx
  · intro x hx
    obtain ⟨i,j,l,n,hij,hl,hn,h⟩ := frame_wedge_cover hu x
    let s : Side := ⟨(i,j),hij⟩
    refine ⟨i,j,hij,?_⟩
    rw [show radialFan ((1-r) • u i) ((-r) • u j) = _ from (side_sector hlo hhi hu s).2]
    refine ⟨?_,mem_iInter.mp hx s⟩
    have hr := minRadius_pos.trans_le hlo
    have hR : 0 < 1-r := by linarith
    refine ⟨l/(1-r),n/r,by positivity,by positivity,?_⟩
    change x = _ • ((1-r) • u i) + _ • ((-r) • u j)
    rw [smul_smul,smul_smul,div_mul_cancel₀ _ hR.ne',mul_neg,div_mul_cancel₀ _ hr.ne',neg_smul]
    simpa [sub_eq_add_neg] using h

open Filter

open scoped Topology

theorem hexagon_interior_eq_balls {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) : interior (circularHexagon r u) = ⋂ s : Side, ball (sideCenter r u s) 1 := by
  rw [hexagon_eq_disks hlo hhi hu,interior_iInter_of_finite]; simp only [interior_closedBall']

end BlaschkeLebesgue.CircularSectors

end

section

open Set Metric Filter OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.CircularSectors

open scoped Topology

namespace BlaschkeLebesgue.HexagonContinuity

theorem continuous_sideCenter (u : Fin 3 → Plane) (s : Side) : Continuous (fun r : ℝ => sideCenter r u s) := by
  have h (r : ℝ) : 3*chordSq (1-r) r ≠ 0 := by dsimp [chordSq]; nlinarith [sq_nonneg (r-1/2)]
  unfold sideCenter arcCenter point arcOffset chordSq
  unfold chordSq at h
  fun_prop (disch := first | exact h _ | exact h | norm_num)

theorem eigenvalue_of_shrink {S T : Set Plane} (hi : (interior S).Nonempty) {t : ℝ} (ht : 0 < t)
    (hmap : ∀ x ∈ S, t • x ∈ T) (p : ℝ) : firstEigenvalue T p ≤ (t⁻¹)^p * firstEigenvalue S p := by
  let e := Homeomorph.smulOfNeZero (α := Plane) t⁻¹ (inv_ne_zero ht.ne')
  have hsub : e ⁻¹' S ⊆ T := by
    intro x hx
    have h := hmap (t⁻¹ • x) hx
    simpa [smul_smul,ht.ne'] using h
  have hi' : (interior (e ⁻¹' S)).Nonempty := by
    rw [← e.preimage_interior]; exact hi.preimage e.surjective
  exact (eigenvalue_antitone hsub hi' p).trans (dilate_eigenvalue_le hi (inv_pos.mpr ht) p)

private theorem shrink_norm {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (x c : Plane) :
    dist (t • x) c ≤ t * dist x c + (1-t) * ‖c‖ := by
  have he : t • x - c = t • (x-c) + (1-t) • (-c) := by module
  simpa only [dist_eq_norm,he,norm_smul_of_nonneg ht,norm_smul_of_nonneg (sub_nonneg.mpr ht1),norm_neg]
    using norm_add_le (t • (x-c)) ((1-t) • (-c))

theorem eventually_mutual_shrink {r₀ : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r₀) (hhi : r₀ ≤ 1/2)
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∀ᶠ r : ℝ in 𝓝[Icc (1-1/Real.sqrt 3) (1/2)] r₀,
      (∀ x ∈ circularHexagon r₀ u, t • x ∈ circularHexagon r u) ∧
      (∀ x ∈ circularHexagon r u, t • x ∈ circularHexagon r₀ u) := by
  have near (s : Side) : ∀ᶠ r : ℝ in 𝓝 r₀,
      dist (sideCenter r u s) (sideCenter r₀ u s) < (1-t)*(1-‖sideCenter r₀ u s‖) := by
    have hs := (side_sector hlo hhi hu s).1
    rw [mem_ball,dist_zero_left] at hs
    exact (continuous_sideCenter u s).continuousAt.tendsto.eventually
      (ball_mem_nhds _ (mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hs)))
  filter_upwards [(eventually_all.mpr near).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr hR
  rw [hexagon_eq_disks hlo hhi hu,hexagon_eq_disks hR.1 hR.2 hu]
  constructor
  · intro x hx
    apply mem_iInter.mpr
    intro s
    have hh := shrink_norm ht.le ht1.le x (sideCenter r₀ u s)
    have hx' : dist x (sideCenter r₀ u s) ≤1 := mem_iInter.mp hx s
    have htri := dist_triangle (t • x) (sideCenter r₀ u s) (sideCenter r u s)
    rw [dist_comm (sideCenter r₀ u s) (sideCenter r u s)] at htri
    apply mem_closedBall.mpr
    nlinarith only [hh,htri,hr s,mul_le_mul_of_nonneg_left hx' ht.le]
  · intro x hx
    apply mem_iInter.mpr
    intro s
    have hx' : dist x (sideCenter r u s) ≤1 := mem_iInter.mp hx s
    have htri := dist_triangle x (sideCenter r u s) (sideCenter r₀ u s)
    have hi : dist x (sideCenter r₀ u s) ≤ 1 + dist (sideCenter r u s) (sideCenter r₀ u s) := by linarith
    apply mem_closedBall.mpr
    nlinarith only [shrink_norm ht.le ht1.le x (sideCenter r₀ u s),hr s,mul_le_mul_of_nonneg_left hi ht.le,
      mul_nonneg (sub_nonneg.mpr ht1.le) (dist_nonneg (x := sideCenter r u s) (y := sideCenter r₀ u s))]

theorem continuousOn_hexagon_eigenvalue {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (p : ℝ) :
    ContinuousOn (fun r => firstEigenvalue (circularHexagon r u) p) (Icc (1-1/Real.sqrt 3) (1/2)) := by
  intro r₀ hr₀
  let F := fun r => firstEigenvalue (circularHexagon r u) p
  let v := F r₀
  change Tendsto F _ (𝓝 v)
  have hi {r : ℝ} (hr : r ∈ Icc (1-1/Real.sqrt 3) (1/2)) : (interior (circularHexagon r u)).Nonempty := by
    rw [hexagon_interior_eq_balls hr.1 hr.2 hu]
    exact ⟨0,mem_iInter.mpr fun s => (side_sector hr.1 hr.2 hu s).1⟩
  have near {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : ∀ᶠ r : ℝ in 𝓝[Icc (1-1/Real.sqrt 3) (1/2)] r₀,
      F r ≤ (t⁻¹)^p*v ∧ v/(t⁻¹)^p ≤ F r := by
    filter_upwards [eventually_mutual_shrink hr₀.1 hr₀.2 hu ht ht1,self_mem_nhdsWithin] with r hh hr
    exact ⟨eigenvalue_of_shrink (hi hr₀) ht hh.1 p,(div_le_iff₀ (Real.rpow_pos_of_pos (inv_pos.mpr ht) _)).mpr
      (by rw [mul_comm]; exact eigenvalue_of_shrink (hi hr) ht hh.2 p)⟩
  have hc : ContinuousAt (fun t : ℝ => (t⁻¹)^p) 1 := by fun_prop (disch := norm_num)
  have hlim : Tendsto (fun t : ℝ => (t⁻¹)^p) (𝓝[<] (1:ℝ)) (𝓝 1) := by simpa using hc.continuousWithinAt (s := Iio (1:ℝ)) |>.tendsto
  have A : Tendsto (fun t : ℝ => (t⁻¹)^p*v) (𝓝[<] (1:ℝ)) (𝓝 v) := by
    simpa only [one_mul] using hlim.mul_const v
  have B : Tendsto (fun t : ℝ => v/(t⁻¹)^p) (𝓝[<] (1:ℝ)) (𝓝 v) := by
    have hh := (tendsto_const_nhds (x := v)).div hlim one_ne_zero
    change Tendsto (fun t : ℝ => v/(t⁻¹)^p) _ (𝓝 (v/1)) at hh
    simpa only [div_one] using hh
  have hpos : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), 0 < t := (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨t,ha',ht,hlt⟩ := ((B.eventually_const_lt ha).and (hpos.and self_mem_nhdsWithin)).exists
    exact (near ht hlt).mono fun r hr => ha'.trans_le hr.2
  · intro b hb
    obtain ⟨t,hb',ht,hlt⟩ := ((A.eventually_lt_const hb).and (hpos.and self_mem_nhdsWithin)).exists
    exact (near ht hlt).mono fun r hr => hr.1.trans_lt hb'

end BlaschkeLebesgue.HexagonContinuity

end

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244
open BlaschkeLebesgue.Caps BlaschkeLebesgue.CircularHexagons
open BlaschkeLebesgue.HexagonContinuity BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.H2Endpoints
open scoped Topology
theorem OMA.solution : OMA.R_arxiv_2011_07244_R1_H2_R1.H1 := by
  intro a ha p _
  refine ⟨continuousOn_hexagon_eigenvalue ha p, ?_, ?_⟩
  · intro r hr
    apply eigenvalue_antitone (hexagon_subset_radialCaps (minRadius_pos.le.trans hr.1) ha.1)
    rw [hexagon_interior_eq_balls hr.1 hr.2 ha]
    exact ⟨0,mem_iInter.mpr fun s => (side_sector hr.1 hr.2 ha s).1⟩
  · intro v hv
    change firstEigenvalue (circularHexagon (1-1/Real.sqrt 3) a) p ≤ firstEigenvalue (reuleaux v) p
    rw [hexagon_at_minRadius ha, ← radialCaps_at_minRadius ha]
    exact (eigenvalue_at_minRadius ha hv p).le

