import Mathlib

/-! Convexity of open ellipsoidal sections formed by linear interpolation of
two operators. Endpoint operators may rotate or shear the unit ball. -/
namespace OperatorTubes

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

omit [FiniteDimensional ℝ E] in
private theorem sufficient (A : E →ₗ[ℝ] E) {k : ℝ} (hk : 0 < k) :
    Convex ℝ (tube A (k • A)) := by
  let g (t : ℝ) := 1-t+t*k
  have ga (t : ℝ) (u : E) : (1-t) • A u + t • (k • A) u = g t • A u := by
    simp [g, add_smul, mul_smul]
  have gp {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < g t := by
    by_cases ht0 : t = 0
    · simp [g, ht0]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hk)
  rintro ⟨x,t⟩ ⟨ht,u,hu,hx⟩ ⟨y,m⟩ ⟨hm,v,hv,hy⟩ a b ha hb hab
  change (1-t) • A u + t • (k • A) u = x at hx
  change (1-m) • A v + m • (k • A) v = y at hy
  subst x
  subst y
  have hz := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1) ht hm ha hb hab
  change a*t+b*m ∈ Set.Icc (0:ℝ) 1 at hz
  have gh : g (a*t+b*m) = a*g t + b*g m := by dsimp [g]; linarith only [hab]
  let c := a * g t / g (a*t+b*m)
  let d := b * g m / g (a*t+b*m)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg ha (gp ht).le) (gp hz).le
  have hd : 0 ≤ d := div_nonneg (mul_nonneg hb (gp hm).le) (gp hz).le
  have hcd : c + d = 1 := by
    change _ / _ + _ / _ = 1
    rw [← add_div, ← gh, div_self (gp hz).ne']
  refine ⟨hz, c • u + d • v, ?_, ?_⟩
  · have hu' : u ∈ Metric.ball (0:E) 1 := by simpa using hu
    have hv' : v ∈ Metric.ball (0:E) 1 := by simpa using hv
    simpa using (convex_ball (0:E) 1) hu' hv' hc hd hcd
  · change (1-(a*t+b*m)) • A (c • u + d • v) + (a*t+b*m) • (k • A) (c • u + d • v) =
      a • ((1-t) • A u + t • (k • A) u) + b • ((1-m) • A v + m • (k • A) v)
    rw [ga, ga, ga, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul]
    congr 2 <;> dsimp [c,d] <;> field_simp [(gp hz).ne']

private theorem inv_adj (A : E ≃ₗ[ℝ] E) (v : E) :
    A.toLinearMap.adjoint (A.symm.toLinearMap.adjoint v) = v := by
  change (A.toLinearMap.adjoint.comp A.symm.toLinearMap.adjoint) v = v
  rw [← LinearMap.adjoint_comp]
  simp

private theorem adj_nonzero (A : E ≃ₗ[ℝ] E) {v : E} (hv : v ≠ 0) :
    A.toLinearMap.adjoint v ≠ 0 := by
  intro hz
  have he := inv_adj A.symm v
  apply hv
  simpa [hz] using he.symm

private theorem ray {A B : E ≃ₗ[ℝ] E} (h : Convex ℝ (tube A.toLinearMap B.toLinearMap))
    (q : E) : ∃ c : ℝ, 0 < c ∧ B.toLinearMap.adjoint q = c • A.toLinearMap.adjoint q := by
  by_cases hq : q = 0
  · exact ⟨1,one_pos,by simp [hq]⟩
  let r := A.toLinearMap.adjoint q
  let s := B.toLinearMap.adjoint q
  have he : ‖s‖ • r = ‖r‖ • s := norm_add_eq_iff_real.mp (support_eq h q)
  have hp : 0 < ‖r‖ := norm_pos_iff.mpr (adj_nonzero A hq)
  refine ⟨‖s‖ / ‖r‖, div_pos (norm_pos_iff.mpr (adj_nonzero B hq)) hp, ?_⟩
  change s = _ • r
  calc
    s = ‖r‖⁻¹ • (‖r‖ • s) := by rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
    _ = (‖s‖ / ‖r‖) • r := by rw [← he, smul_smul, div_eq_inv_mul]

/-- Convexity in space and height forces the endpoint operators to differ by
one positive scalar, including when they have unrelated principal axes. -/
theorem convex_tube_iff (A B : E ≃ₗ[ℝ] E) :
    Convex ℝ (tube A.toLinearMap B.toLinearMap) ↔
      ∃ k : ℝ, 0 < k ∧ B.toLinearMap = k • A.toLinearMap := by
  constructor
  · intro h
    let F := B.toLinearMap.adjoint.comp A.symm.toLinearMap.adjoint
    have hF (v : E) : ∃ c : ℝ, 0 < c ∧ F v = c • v := by
      obtain ⟨c,hc,he⟩ := ray h (A.symm.toLinearMap.adjoint v)
      exact ⟨c,hc,by simpa [F,inv_adj] using he⟩
    obtain ⟨k,hk⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (f := F) (by
      intro v
      obtain ⟨c,hc,he⟩ := hF v
      rw [linearIndependent_fin2]
      intro hi
      apply hi.2 c⁻¹
      simp [he, inv_smul_smul₀ hc.ne'])
    rcases subsingleton_or_nontrivial E with hsub | _
    · exact ⟨1,one_pos,by ext x; exact hsub.allEq _ _⟩
    obtain ⟨v,hv⟩ := exists_ne (0:E)
    obtain ⟨c,hc,hv'⟩ := hF v
    have hkc : k = c := smul_left_injective ℝ hv (by simpa [hk] using hv')
    refine ⟨k, hkc ▸ hc, ?_⟩
    apply LinearMap.adjoint.injective
    ext q
    have he := LinearMap.congr_fun hk (A.toLinearMap.adjoint q)
    have hinv : A.symm.toLinearMap.adjoint (A.toLinearMap.adjoint q) = q := inv_adj A.symm q
    simpa [F,hinv, map_smulₛₗ] using he
  · rintro ⟨k,hk,he⟩
    rw [he]
    exact sufficient _ hk

#print axioms convex_tube_iff
end OperatorTubes


namespace OperatorTubes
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
/-- An arbitrary affine drift c + t • v of the centers preserves the criterion. -/
theorem convex_moving_tube_iff [FiniteDimensional ℝ E] (A B : E ≃ₗ[ℝ] E) (c v : E) :
    Convex ℝ (shifted (tube A.toLinearMap B.toLinearMap) c v) ↔
      ∃ k : ℝ, 0 < k ∧ B.toLinearMap = k • A.toLinearMap :=
  (convex_shifted_iff c v).trans (convex_tube_iff A B)

#print axioms convex_moving_tube_iff
end OperatorTubes
