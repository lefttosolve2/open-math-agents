import Mathlib

/-! A convexity criterion for the open unit ball swept by linear interpolation
of arbitrary real linear maps, including maps with nontrivial kernels. -/
namespace SingularTubes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At height t, apply the interpolated operator to the open unit ball. -/
def tube (A B : E →ₗ[ℝ] E) : Set (E × ℝ) :=
  {z | z.2 ∈ Set.Icc 0 1 ∧ ∃ u : E, ‖u‖ < 1 ∧
    (1-z.2) • A u + z.2 • B u = z.1}

omit [FiniteDimensional ℝ E] in
private theorem probe {r : E} (hr : r ≠ 0) {k : ℝ} (hk : 0 < k) (hk' : k < 1) :
    ∃ u : E, ‖u‖ < 1 ∧ inner ℝ r u = k * ‖r‖ := by
  have hp := norm_pos_iff.mpr hr
  refine ⟨(k / ‖r‖) • r, ?_, ?_⟩
  · rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hk hp), div_mul_cancel₀ _ hp.ne']
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

private theorem support_eq {A B : E →ₗ[ℝ] E} (h : Convex ℝ (tube A B)) (q : E) :
    ‖A.adjoint q + B.adjoint q‖ = ‖A.adjoint q‖ + ‖B.adjoint q‖ := by
  let r := A.adjoint q
  let s := B.adjoint q
  change ‖r + s‖ = ‖r‖ + ‖s‖
  by_cases hr : r = 0
  · simp [hr]
  by_cases hs : s = 0
  · simp [hs]
  apply le_antisymm (norm_add_le _ _)
  by_contra! hgap
  let k := (1 + ‖r + s‖ / (‖r‖ + ‖s‖)) / 2
  have hpos := add_pos (norm_pos_iff.mpr hr) (norm_pos_iff.mpr hs)
  have hk : 0 < k := by dsimp [k]; positivity
  have hk' : k < 1 := by dsimp [k]; linarith [(div_lt_one hpos).2 hgap]
  have hlarge : ‖r + s‖ < k * (‖r‖ + ‖s‖) := by
    dsimp [k]
    linarith [div_mul_cancel₀ ‖r+s‖ hpos.ne']
  obtain ⟨u,hu,huv⟩ := probe hr hk hk'
  obtain ⟨v,hv,hvv⟩ := probe hs hk hk'
  have hl : (A u, (0:ℝ)) ∈ tube A B := ⟨by norm_num,u,hu,by simp⟩
  have ht : (B v, (1:ℝ)) ∈ tube A B := ⟨by norm_num,v,hv,by simp⟩
  obtain ⟨_,w,hw,he⟩ :=
    h hl ht (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
  change (1 - ((1/2:ℝ)*0+(1/2:ℝ)*1)) • A w + ((1/2:ℝ)*0+(1/2:ℝ)*1) • B w =
    (1/2:ℝ) • A u + (1/2:ℝ) • B v at he
  norm_num at he
  have hh := congrArg (fun z : E => inner ℝ q z) he
  simp only [inner_add_right, real_inner_smul_right, ← LinearMap.adjoint_inner_left] at hh
  change _ * inner ℝ r w + _ * inner ℝ s w = _ * inner ℝ r u + _ * inner ℝ s v at hh
  rw [huv,hvv] at hh
  have hh' := (real_inner_le_norm (r+s) w).trans (mul_le_mul_of_nonneg_left hw.le (norm_nonneg _))
  rw [inner_add_left] at hh'
  linarith

private theorem nonzero_ray {A B : E →ₗ[ℝ] E} (h : Convex ℝ (tube A B))
    (q : E) (hq : A.adjoint q ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ B.adjoint q = c • A.adjoint q := by
  let r := A.adjoint q
  let s := B.adjoint q
  have he : ‖s‖ • r = ‖r‖ • s := norm_add_eq_iff_real.mp (support_eq h q)
  have hp : 0 < ‖r‖ := norm_pos_iff.mpr hq
  refine ⟨‖s‖ / ‖r‖, div_nonneg (norm_nonneg _) hp.le, ?_⟩
  change s = _ • r
  calc
    s = ‖r‖⁻¹ • (‖r‖ • s) := by rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
    _ = (‖s‖ / ‖r‖) • r := by rw [← he, smul_smul, div_eq_inv_mul]

omit [FiniteDimensional ℝ E] in
/-- Positivity of all scalar factors prevents a second map from moving a
direction killed by the first. Probe the whole line u + t • v in that direction. -/
private theorem kernel_ray (a b : E →ₗ[ℝ] E) {u : E} (hu : a u ≠ 0)
    (h : ∀ q, a q ≠ 0 → ∃ c : ℝ, 0 ≤ c ∧ b q = c • a q)
    {v : E} (hv : a v = 0) : b v = 0 := by
  obtain ⟨r, _, hr⟩ := h u hu
  obtain ⟨s, _, hs⟩ := h (u + v) (by simp [hv,hu])
  simp only [map_add, hv, add_zero, hr] at hs
  have hdiff : b v = (s-r) • a u := by rw [sub_smul, ← hs]; abel
  by_cases hd : s-r = 0
  · simp [hdiff,hd]
  let t := (-1-r)/(s-r)
  obtain ⟨c,hc,he⟩ := h (u+t • v) (by simp [hv,hu])
  simp only [map_add, map_smul, hv, smul_zero, add_zero, hr, hdiff, smul_smul,
    ← add_smul] at he
  have hcoef : r+t*(s-r) = c := smul_left_injective ℝ hu he
  have ht : t*(s-r) = -1-r := div_mul_cancel₀ _ hd
  linarith

private theorem scalar_of_rays (a b : E →ₗ[ℝ] E) {u : E} (hu : a u ≠ 0)
    (h : ∀ q, ∃ c : ℝ, 0 ≤ c ∧ b q = c • a q) :
    ∃ k : ℝ, 0 ≤ k ∧ b = k • a := by
  obtain ⟨s,hs⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
  have hinv (v : a.range) : a.rangeRestrict (s v) = v := LinearMap.congr_fun hs v
  have hinv' (v : a.range) : a (s v) = v := congrArg Subtype.val (hinv v)
  have br (v : E) : b v ∈ a.range := by
    obtain ⟨c,_,hc⟩ := h v
    rw [hc]
    exact a.range.smul_mem _ ⟨v,rfl⟩
  let F := (b.codRestrict a.range br).comp s
  have hF (v : a.range) : ∃ c : ℝ, 0 ≤ c ∧ F v = c • v := by
    obtain ⟨c,hc,he⟩ := h (s v)
    refine ⟨c,hc,Subtype.ext ?_⟩
    simpa [F, hinv'] using he
  obtain ⟨k,hk⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (f := F) (by
    intro v
    obtain ⟨c,_,he⟩ := hF v
    rw [linearIndependent_fin2]
    intro hi
    by_cases hc : c = 0
    · apply hi.1
      simp [he,hc]
    · apply hi.2 c⁻¹
      simp [he, inv_smul_smul₀ hc])
  have heq (q : E) : b q = k • a q := by
    let x := a.rangeRestrict q
    have hdiff : a (q - s x) = 0 := by simp [hinv',x]
    obtain ⟨c,_,hc⟩ := h (q - s x)
    have hbq : b q = b (s x) := sub_eq_zero.mp (by simpa [hdiff] using hc)
    rw [hbq]
    exact congrArg Subtype.val (LinearMap.congr_fun hk x)
  obtain ⟨c,hc,hu'⟩ := h u
  have hkc : k = c := smul_left_injective ℝ hu ((heq u).symm.trans hu')
  exact ⟨k,hkc ▸ hc,LinearMap.ext heq⟩

omit [FiniteDimensional ℝ E] in
private theorem sufficient (D : E →ₗ[ℝ] E) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Convex ℝ (tube (r • D) (s • D)) := by
  let g (t : ℝ) := (1-t)*r+t*s
  have ga (t : ℝ) (u : E) : (1-t) • (r • D) u + t • (s • D) u = g t • D u := by
    simp [g, add_smul, mul_smul]
  have gp {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ g t :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hr) (mul_nonneg ht.1 hs)
  rintro ⟨x,t⟩ ⟨ht,u,hu,hx⟩ ⟨y,m⟩ ⟨hm,v,hv,hy⟩ a b ha hb hab
  change (1-t) • (r • D) u + t • (s • D) u = x at hx
  change (1-m) • (r • D) v + m • (s • D) v = y at hy
  subst x
  subst y
  have hz := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1) ht hm ha hb hab
  change a*t+b*m ∈ Set.Icc (0:ℝ) 1 at hz
  have gh : g (a*t+b*m) = a*g t + b*g m := by dsimp [g]; linear_combination -r*hab
  have hA := mul_nonneg ha (gp ht)
  have hB := mul_nonneg hb (gp hm)
  by_cases hzero : g (a*t+b*m) = 0
  · have hat : a*g t = 0 := by linarith
    have hbm : b*g m = 0 := by linarith
    refine ⟨hz,0,by simp,?_⟩
    change (1-(a*t+b*m)) • (r • D) 0 + (a*t+b*m) • (s • D) 0 =
      a • ((1-t) • (r • D) u + t • (s • D) u) + b • ((1-m) • (r • D) v + m • (s • D) v)
    rw [ga,ga,ga]
    simp [smul_smul,hat,hbm]
  have hpos := lt_of_le_of_ne (gp hz) (Ne.symm hzero)
  let c := a * g t / g (a*t+b*m)
  let d := b * g m / g (a*t+b*m)
  have hc : 0 ≤ c := div_nonneg hA hpos.le
  have hd : 0 ≤ d := div_nonneg hB hpos.le
  have hcd : c + d = 1 := by
    change _ / _ + _ / _ = 1
    rw [← add_div, ← gh, div_self hzero]
  refine ⟨hz, c • u + d • v, ?_, ?_⟩
  · have hu' : u ∈ Metric.ball (0:E) 1 := by simpa using hu
    have hv' : v ∈ Metric.ball (0:E) 1 := by simpa using hv
    simpa using (convex_ball (0:E) 1) hu' hv' hc hd hcd
  · change (1-(a*t+b*m)) • (r • D) (c • u + d • v) + (a*t+b*m) • (s • D) (c • u + d • v) =
      a • ((1-t) • (r • D) u + t • (s • D) u) + b • ((1-m) • (r • D) v + m • (s • D) v)
    rw [ga, ga, ga, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul]
    congr 2 <;> dsimp [c,d] <;> field_simp [hzero]

/-- Among all pairs of linear maps, convexity occurs precisely when they
lie on a common closed ray in the space of operators. This includes the cone
with one endpoint equal to zero and makes no rank assumption. -/
theorem convex_tube_iff (A B : E →ₗ[ℝ] E) :
    Convex ℝ (tube A B) ↔ ∃ (D : E →ₗ[ℝ] E) (r s : ℝ),
      0 ≤ r ∧ 0 ≤ s ∧ A = r • D ∧ B = s • D := by
  constructor
  · intro h
    by_cases hz : A.adjoint = 0
    · have hz' : A = 0 := LinearMap.adjoint.injective (by simpa using hz)
      exact ⟨B,0,1,le_rfl,zero_le_one,by simp [hz'],by simp⟩
    obtain ⟨u,hu⟩ : ∃ u, A.adjoint u ≠ 0 := by
      by_contra! he
      exact hz (LinearMap.ext he)
    have hall (q : E) : ∃ c : ℝ, 0 ≤ c ∧ B.adjoint q = c • A.adjoint q := by
      by_cases hq : A.adjoint q = 0
      · have hb := kernel_ray _ _ hu (nonzero_ray h) hq
        exact ⟨0,le_rfl,by simp [hb]⟩
      · exact nonzero_ray h q hq
    obtain ⟨k,hk,he⟩ := scalar_of_rays _ _ hu hall
    refine ⟨A,1,k,zero_le_one,hk,by simp,LinearMap.adjoint.injective ?_⟩
    simpa [map_smulₛₗ] using he
  · rintro ⟨D,r,s,hr,hs,rfl,rfl⟩
    exact sufficient D hr hs

#print axioms convex_tube_iff
end SingularTubes

namespace SingularTubes
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translate the slice at height t by c + t • v. -/
def shifted (T : Set (E × ℝ)) (c v : E) : Set (E × ℝ) :=
  {z | (z.1 - (c + z.2 • v), z.2) ∈ T}

private theorem center_affine (c v : E) (a b t m : ℝ) (hab : a+b=1) :
    c + (a*t+b*m) • v = a • (c+t • v) + b • (c+m • v) := by
  calc
    _ = (a+b) • c + (a*t+b*m) • v := by rw [hab,one_smul]
    _ = _ := by simp only [add_smul, smul_add, smul_smul]; abel

private theorem convex_shifted {T : Set (E × ℝ)} (h : Convex ℝ T) (c v : E) :
    Convex ℝ (shifted T c v) := by
  rintro ⟨x,t⟩ hx ⟨y,m⟩ hy a b ha hb hab
  change (x - (c+t • v),t) ∈ T at hx
  change (y - (c+m • v),m) ∈ T at hy
  have hz := h hx hy ha hb hab
  change (a • (x-(c+t • v)) + b • (y-(c+m • v)),a*t+b*m) ∈ T at hz
  change (a • x+b • y - (c+(a*t+b*m) • v),a*t+b*m) ∈ T
  rw [center_affine c v a b t m hab]
  convert hz using 1
  congr 1
  simp only [smul_sub]
  abel

theorem convex_shifted_iff {T : Set (E × ℝ)} (c v : E) :
    Convex ℝ (shifted T c v) ↔ Convex ℝ T := by
  refine ⟨fun h => ?_, fun h => convex_shifted h c v⟩
  have he : shifted (shifted T c v) (-c) (-v) = T := by
    ext ⟨x,t⟩
    change (x - (-c + t • (-v)) - (c + t • v),t) ∈ T ↔ (x,t) ∈ T
    have : x - (-c + t • (-v)) - (c + t • v) = x := by rw [smul_neg]; abel
    rw [this]
  rw [← he]
  exact convex_shifted h _ _

#print axioms convex_shifted_iff
/-- An affine center path does not alter the common-ray criterion. -/
theorem convex_moving_tube_iff [FiniteDimensional ℝ E] (A B : E →ₗ[ℝ] E) (c v : E) :
    Convex ℝ (shifted (tube A B) c v) ↔ ∃ (D : E →ₗ[ℝ] E) (r s : ℝ),
      0 ≤ r ∧ 0 ≤ s ∧ A = r • D ∧ B = s • D :=
  (convex_shifted_iff c v).trans (convex_tube_iff A B)

#print axioms convex_moving_tube_iff
end SingularTubes
