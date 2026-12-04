import Mathlib
import OMAStatements.S_mo_369804

/- The path algebra below uses convolution, not the pointwise Finsupp product. -/
attribute [-instance] Finsupp.instMul Finsupp.instMulZeroClass Finsupp.instSemigroupWithZero
  Finsupp.instNonUnitalNonAssocSemiring Finsupp.instNonUnitalSemiring Finsupp.instNonUnitalCommSemiring
  Finsupp.instNonUnitalNonAssocRing Finsupp.instNonUnitalRing Finsupp.instNonUnitalCommRing
attribute [-simp] Finsupp.single_mul
set_option linter.all false



/-! No signed-unit generating set exists for the two-dimensional kernel of
the specified four-branch product map under arbitrary nonzero branch
rescalings. This does not identify the quiver of every admissible
presentation of the corner. -/
namespace OMA.S_mo_369804.FourBranch

def minor (r s : Fin 4 → ℤ) (i j : Fin 4) : ℤ := r i * s j - r j * s i

private lemma minor_bound {r s : Fin 4 → ℤ}
    (hr : ∀ i, |r i| ≤ 1) (hs : ∀ i, |s i| ≤ 1) (i j : Fin 4) :
    |minor r s i j| ≤ 2 := by
  unfold minor
  calc
    |r i * s j - r j * s i| ≤ |r i * s j| + |r j * s i| := abs_sub _ _
    _ = |r i| * |s j| + |r j| * |s i| := by rw [abs_mul, abs_mul]
    _ ≤ 2 := by
      have h₁ := mul_le_mul (hr i) (hs j) (abs_nonneg _) (by decide : (0 : ℤ) ≤ 1)
      have h₂ := mul_le_mul (hr j) (hs i) (abs_nonneg _) (by decide : (0 : ℤ) ≤ 1)
      linarith only [h₁, h₂]

/-- The coefficient matrix of the four-branch corner cannot have two generating
rows with entries 0, ±1 after individual nonzero scalings of the four paths.
Nonvanishing of the last two columns' minor states the row independence
in the coordinates given by those columns. -/
lemma scaled_relation_obstruction
    (r s : Fin 4 → ℤ) (hr : ∀ i, |r i| ≤ 1) (hs : ∀ i, |s i| ≤ 1)
    (u v w z : ℚ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0)
    (hr₀ : (r 0 : ℚ)*u + (r 2 : ℚ)*w + (r 3 : ℚ)*z = 0)
    (hr₁ : (r 1 : ℚ)*v + (r 2 : ℚ)*w + 5*(r 3 : ℚ)*z = 0)
    (hs₀ : (s 0 : ℚ)*u + (s 2 : ℚ)*w + (s 3 : ℚ)*z = 0)
    (hs₁ : (s 1 : ℚ)*v + (s 2 : ℚ)*w + 5*(s 3 : ℚ)*z = 0)
    (h : minor r s 2 3 ≠ 0) : False := by
  let d : Fin 4 → Fin 4 → ℚ := fun i j => minor r s i j
  have hd : ∀ i j, d i j = (r i : ℚ)*(s j : ℚ) - (r j : ℚ)*(s i : ℚ) := by
    intro i j
    simp [d, minor]
  have h02 : u * d 0 2 = z * d 2 3 := by
    simp only [hd]
    linear_combination (s 2 : ℚ) * hr₀ - (r 2 : ℚ) * hs₀
  have h03 : u * d 0 3 = -w * d 2 3 := by
    simp only [hd]
    linear_combination (s 3 : ℚ) * hr₀ - (r 3 : ℚ) * hs₀
  have h12 : v * d 1 2 = 5*z * d 2 3 := by
    simp only [hd]
    linear_combination (s 2 : ℚ) * hr₁ - (r 2 : ℚ) * hs₁
  have h13 : v * d 1 3 = -w * d 2 3 := by
    simp only [hd]
    linear_combination (s 3 : ℚ) * hr₁ - (r 3 : ℚ) * hs₁
  have hcross : d 0 3 * d 1 2 = 5 * (d 0 2 * d 1 3) := by
    apply (mul_left_cancel₀ (mul_ne_zero hu hv))
    calc
      (u*v) * (d 0 3 * d 1 2) = (u*d 0 3) * (v*d 1 2) := by ring
      _ = 5 * ((u*d 0 2) * (v*d 1 3)) := by rw [h03,h12,h02,h13]; ring
      _ = (u*v) * (5 * (d 0 2 * d 1 3)) := by ring
  have hcrossZ : minor r s 0 3 * minor r s 1 2 =
      5 * (minor r s 0 2 * minor r s 1 3) := by
    dsimp [d] at hcross
    exact_mod_cast hcross
  have hdn : d 2 3 ≠ 0 := by dsimp [d]; exact_mod_cast h
  have hn02 : minor r s 0 2 ≠ 0 := by
    intro he
    have hdz : d 0 2 = 0 := by dsimp [d]; exact_mod_cast he
    rw [hdz, mul_zero] at h02
    exact mul_ne_zero hz hdn h02.symm
  have hn13 : minor r s 1 3 ≠ 0 := by
    intro he
    have hdz : d 1 3 = 0 := by dsimp [d]; exact_mod_cast he
    rw [hdz, mul_zero] at h13
    exact mul_ne_zero (neg_ne_zero.mpr hw) hdn h13.symm
  have hsmall : |minor r s 0 3 * minor r s 1 2| ≤ 4 := by
    rw [abs_mul]
    exact mul_le_mul (minor_bound hr hs _ _) (minor_bound hr hs _ _) (abs_nonneg _) (by decide)
  have hlarge : 5 ≤ |5 * (minor r s 0 2 * minor r s 1 3)| := by
    rw [abs_mul (5 : ℤ)]
    norm_num only [Int.reduceAbs]
    have hpos : 0 < |minor r s 0 2 * minor r s 1 3| := abs_pos.mpr (mul_ne_zero hn02 hn13)
    omega
  rw [hcrossZ] at hsmall
  omega

def scaledMap (u v w z : ℚ) : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun a := ![a 0*u + a 2*w + a 3*z, a 1*v + a 2*w + 5*a 3*z]
  map_add' a b := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' t a := by
    funext i
    fin_cases i <;> simp <;> ring

private lemma kernel_lift {u v w z : ℚ} (hu : u ≠ 0) (hv : v ≠ 0) (a b : ℚ) :
    ∃ r ∈ (scaledMap u v w z).ker, r 2 = a ∧ r 3 = b := by
  refine ⟨![-(a*w+b*z)/u, -(a*w+5*b*z)/v, a, b], ?_, by rfl, by rfl⟩
  apply LinearMap.mem_ker.mpr
  funext i
  fin_cases i <;> simp [scaledMap, hu, hv] <;> ring

private lemma draw_rows {u v w z : ℚ} (hu : u ≠ 0) (hv : v ≠ 0)
    (S : Set (Fin 4 → ℚ)) (hS : Submodule.span ℚ S = (scaledMap u v w z).ker) :
    ∃ r ∈ S, ∃ s ∈ S, r 2 * s 3 - r 3 * s 2 ≠ 0 := by
  obtain ⟨r₀, hr₀, hr02, hr03⟩ := kernel_lift hu hv 1 0
  obtain ⟨s₀, hs₀, hs02, hs03⟩ := kernel_lift hu hv 0 1
  let c₂ : (Fin 4 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj 2
  have hr : ∃ r ∈ S, r 2 ≠ 0 := by
    by_contra! h
    have hle : Submodule.span ℚ S ≤ c₂.ker :=
      Submodule.span_le.mpr (fun a ha => LinearMap.mem_ker.mpr (h a ha))
    have hzero : r₀ 2 = 0 := LinearMap.mem_ker.mp (hle (hS.symm ▸ hr₀))
    rw [hr02] at hzero
    exact one_ne_zero hzero
  obtain ⟨r, hrS, hr2⟩ := hr
  refine ⟨r, hrS, ?_⟩
  by_contra! h
  let d : (Fin 4 → ℚ) →ₗ[ℚ] ℚ := r 2 • LinearMap.proj 3 - r 3 • LinearMap.proj 2
  have hle : Submodule.span ℚ S ≤ d.ker :=
    Submodule.span_le.mpr (fun a ha => LinearMap.mem_ker.mpr (h a ha))
  have hzero : r 2 * s₀ 3 - r 3 * s₀ 2 = 0 :=
    LinearMap.mem_ker.mp (hle (hS.symm ▸ hs₀))
  rw [hs03, hs02, mul_one, mul_zero, sub_zero] at hzero
  exact hr2 hzero

private lemma int_coeff (a : ℚ) (ha : a ∈ ({-1,0,1} : Set ℚ)) :
    ∃ b : ℤ, |b| ≤ 1 ∧ (b : ℚ) = a := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨-1, by decide, by norm_num⟩
  · exact ⟨0, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩

/-- Strengthens the scalar-minor certificate to a linear-span obstruction. -/
lemma scalingObstruction (u v w z : ℚ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0) :
    ¬ ∃ S : Set (Fin 4 → ℚ),
      (∀ a ∈ S, ∀ i, a i ∈ ({-1,0,1} : Set ℚ)) ∧
      Submodule.span ℚ S = (scaledMap u v w z).ker := by
  rintro ⟨S, hc, hS⟩
  obtain ⟨r, hr, s, hs, hdet⟩ := draw_rows hu hv S hS
  choose rZ hrZ hrQ using fun i => int_coeff (r i) (hc r hr i)
  choose sZ hsZ hsQ using fun i => int_coeff (s i) (hc s hs i)
  have hkr := LinearMap.mem_ker.mp (hS ▸ Submodule.subset_span hr)
  have hks := LinearMap.mem_ker.mp (hS ▸ Submodule.subset_span hs)
  have hr₀ : r 0*u + r 2*w + r 3*z = 0 := congrFun hkr 0
  have hr₁ : r 1*v + r 2*w + 5*r 3*z = 0 := congrFun hkr 1
  have hs₀ : s 0*u + s 2*w + s 3*z = 0 := congrFun hks 0
  have hs₁ : s 1*v + s 2*w + 5*s 3*z = 0 := congrFun hks 1
  apply scaled_relation_obstruction rZ sZ hrZ hsZ u v w z hu hv hw hz
    (by simpa only [hrQ] using hr₀) (by simpa only [hrQ] using hr₁)
    (by simpa only [hsQ] using hs₀) (by simpa only [hsQ] using hs₁)
  intro h
  apply hdet
  have he : ((minor rZ sZ 2 3 : ℤ) : ℚ) = 0 := by rw [h]; norm_num
  simpa [minor, hrQ, hsQ] using he

end OMA.S_mo_369804.FourBranch



/-! Formal disproof of MathOverflow 369804.
The concrete corner has four two-arrow branches whose product lines
have cross ratio inducing a signed-unit minor obstruction. The intrinsic
first radical grade forces the same four branches in every admissible
presentation, up to permutation and nonzero product rescaling. -/
namespace OMA.S_mo_369804

variable {K V : Type} [Field K] [Fintype V] [DecidableEq V] [Quiver V]

abbrev P (V : Type) [Quiver V] := Σ u v : V, Quiver.Path u v

def len (p : P V) : ℕ := p.2.2.length

noncomputable def cut (d : ℕ) (u v : V) : PathAlgebra K V →ₗ[K] PathAlgebra K V := by
  classical
  exact
    { toFun := fun a => a.filter (fun p => len p = d ∧ p.1 = u ∧ p.2.1 = v)
      map_add' := by intro a b; ext p; by_cases h : len p = d ∧ p.1 = u ∧ p.2.1 = v <;>
                                          simp [Finsupp.filter_apply, h]
      map_smul' := by intro k a; ext p; by_cases h : len p = d ∧ p.1 = u ∧ p.2.1 = v <;>
                                           simp [Finsupp.filter_apply, h] }

def High (d : ℕ) (x : PathAlgebra K V) : Prop := ∀ p, len p < d → x p = 0

private lemma high_add {d : ℕ} {x y : PathAlgebra K V} (hx : High d x) (hy : High d y) :
    High d (x+y) := by intro p hp; simp [hx p hp, hy p hp]

private lemma high_neg {d : ℕ} {x : PathAlgebra K V} (hx : High d x) :
    High d (-x) := by intro p hp; simp [hx p hp]

private lemma high_single {d : ℕ} (p : P V) (k : K) (h : d ≤ len p) :
    High d (Finsupp.single p k) := by
  classical
  intro q hq
  apply Finsupp.single_eq_of_ne
  intro he
  subst q
  omega

private lemma cut_single (d : ℕ) (u v : V) (p : P V) (k : K) :
    cut d u v (Finsupp.single p k) =
      if len p = d ∧ p.1 = u ∧ p.2.1 = v then Finsupp.single p k else 0 := by
  classical
  unfold cut
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · exact Finsupp.filter_single_of_pos _ h
  · exact Finsupp.filter_single_of_neg _ h

private lemma single_mul_single (a b c : V) (p : Quiver.Path a b) (q : Quiver.Path b c) (x y : K) :
    (Finsupp.single (⟨a,b,p⟩ : P V) x * Finsupp.single (⟨b,c,q⟩ : P V) y : PathAlgebra K V) =
      Finsupp.single ⟨a,c,p.comp q⟩ (x*y) := by
  change pathMulLin (Finsupp.single _ x) (Finsupp.single _ y) = _
  simp [pathMulLin, pathConcat, smul_smul]

private lemma single_mul_single_mismatch (a b c e : V) (p : Quiver.Path a b) (q : Quiver.Path c e)
    (x y : K) (h : b ≠ c) :
    (Finsupp.single (⟨a,b,p⟩ : P V) x * Finsupp.single (⟨c,e,q⟩ : P V) y : PathAlgebra K V) = 0 := by
  change pathMulLin (Finsupp.single _ x) (Finsupp.single _ y) = _
  simp [pathMulLin, pathConcat, h]

private lemma left_single_step (d : ℕ) (u v a b c e : V)
    (p : Quiver.Path a b) (q : Quiver.Path c e) (x y : K) (hq : d ≤ q.length) :
    let r : PathAlgebra K V := Finsupp.single ⟨a,b,p⟩ x * Finsupp.single ⟨c,e,q⟩ y
    High d r ∧ cut d u v r =
      if p.length = 0 ∧ a = u then x • cut d u v (Finsupp.single ⟨c,e,q⟩ y) else 0 := by
  classical
  dsimp only
  by_cases h : b = c
  · subst c
    rw [single_mul_single]
    constructor
    · apply high_single
      simp only [len, Quiver.Path.length_comp]
      omega
    · rw [cut_single, cut_single]
      simp only [len, Quiver.Path.length_comp]
      cases p with
      | nil =>
        by_cases ha : a = u <;> by_cases he : e = v <;> by_cases hq₀ : q.length = d <;>
          simp [ha, he, hq₀, Quiver.Path.nil_comp, Finsupp.smul_single]
      | cons p f =>
        have hbig : p.length + 1 + q.length ≠ d := by omega
        simp [hbig, Quiver.Path.length_cons]
  · rw [single_mul_single_mismatch _ _ _ _ _ _ _ _ h, map_zero]
    constructor
    · simp [High]
    · rw [cut_single]
      cases p with
      | nil =>
        simp only [Quiver.Path.length_nil, true_and]
        by_cases ha : a = u
        · subst u
          simp [len, Ne.symm h]
        · simp [ha]
      | cons p f => simp [Quiver.Path.length_cons]

private lemma right_single_step (d : ℕ) (u v a b c e : V)
    (p : Quiver.Path a b) (q : Quiver.Path c e) (x y : K) (hp : d ≤ p.length) :
    let r : PathAlgebra K V := Finsupp.single ⟨a,b,p⟩ x * Finsupp.single ⟨c,e,q⟩ y
    High d r ∧ cut d u v r =
      if q.length = 0 ∧ e = v then y • cut d u v (Finsupp.single ⟨a,b,p⟩ x) else 0 := by
  classical
  dsimp only
  by_cases h : b = c
  · subst c
    rw [single_mul_single]
    constructor
    · apply high_single
      simp only [len, Quiver.Path.length_comp]
      omega
    · rw [cut_single, cut_single]
      simp only [len, Quiver.Path.length_comp]
      cases q with
      | nil =>
        by_cases ha : a = u <;> by_cases he : b = v <;> by_cases hp₀ : p.length = d <;>
          simp [ha, he, hp₀, Finsupp.smul_single, mul_comm]
      | cons q f =>
        have hbig : p.length + (q.length + 1) ≠ d := by omega
        simp [hbig, Quiver.Path.length_cons]
  · rw [single_mul_single_mismatch _ _ _ _ _ _ _ _ h, map_zero]
    constructor
    · simp [High]
    · rw [cut_single]
      cases q with
      | nil =>
        simp only [Quiver.Path.length_nil, true_and]
        by_cases he : c = v
        · subst v
          simp [len, h]
        · simp [he]
      | cons q f => simp [Quiver.Path.length_cons]

noncomputable def keepHigh (d : ℕ) : PathAlgebra K V →ₗ[K] PathAlgebra K V := by
  classical
  exact
    { toFun := fun a => a.filter (fun p => d ≤ len p)
      map_add' := by intro a b; ext p; by_cases h : d ≤ len p <;>
                                          simp [Finsupp.filter_apply, h]
      map_smul' := by intro k a; ext p; by_cases h : d ≤ len p <;>
                                           simp [Finsupp.filter_apply, h] }

private lemma keepHigh_eq {d : ℕ} {r : PathAlgebra K V} (hr : High d r) :
    keepHigh d r = r := by
  classical
  ext q
  change r.filter (fun p => d ≤ len p) q = r q
  by_cases h : d ≤ len q
  · simp [Finsupp.filter_apply, h]
  · simp [Finsupp.filter_apply, h, hr q (by omega)]

private lemma keepHigh_single (d : ℕ) (p : P V) (k : K) :
    keepHigh d (Finsupp.single p k) =
      if d ≤ len p then Finsupp.single p k else 0 := by
  classical
  unfold keepHigh
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · exact Finsupp.filter_single_of_pos _ h
  · exact Finsupp.filter_single_of_neg _ h

private lemma left_single (d : ℕ) (u v a b : V) (p : Quiver.Path a b)
    (x : K) (r : PathAlgebra K V) (hr : High d r) :
    let t : PathAlgebra K V := Finsupp.single ⟨a,b,p⟩ x * r
    High d t ∧ cut d u v t =
      if p.length = 0 ∧ a = u then x • cut d u v r else 0 := by
  classical
  rw [← keepHigh_eq hr]
  clear hr
  dsimp only
  induction r using Finsupp.induction_linear with
  | zero => simp [High]
  | add r s hr hs =>
    rw [map_add, mul_add, map_add, map_add, hr.2, hs.2]
    constructor
    · exact high_add hr.1 hs.1
    · split_ifs <;> simp [smul_add]
  | single q y =>
    rcases q with ⟨c,e,q⟩
    rw [keepHigh_single]
    by_cases h : d ≤ len (⟨c,e,q⟩ : P V)
    · rw [if_pos h]
      exact left_single_step d u v a b c e p q x y h
    · rw [if_neg h]
      simp [High]

private lemma right_single (d : ℕ) (u v c e : V) (q : Quiver.Path c e)
    (r : PathAlgebra K V) (y : K) (hr : High d r) :
    let t : PathAlgebra K V := r * Finsupp.single ⟨c,e,q⟩ y
    High d t ∧ cut d u v t =
      if q.length = 0 ∧ e = v then y • cut d u v r else 0 := by
  classical
  rw [← keepHigh_eq hr]
  clear hr
  dsimp only
  induction r using Finsupp.induction_linear with
  | zero => simp [High]
  | add r s hr hs =>
    rw [map_add, add_mul, map_add, map_add, hr.2, hs.2]
    constructor
    · exact high_add hr.1 hs.1
    · split_ifs <;> simp [smul_add]
  | single p x =>
    rcases p with ⟨a,b,p⟩
    rw [keepHigh_single]
    by_cases h : d ≤ len (⟨a,b,p⟩ : P V)
    · rw [if_pos h]
      exact right_single_step d u v a b c e p q x y h
    · rw [if_neg h]
      simp [High]

private lemma left_cut_mem (d : ℕ) (u v : V) (W : Submodule K (PathAlgebra K V))
    (a r : PathAlgebra K V) (hr : High d r) (hcut : cut d u v r ∈ W) :
    High d (a*r) ∧ cut d u v (a*r) ∈ W := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp [High]
  | add a b ha hb =>
    rw [add_mul, map_add]
    exact ⟨high_add ha.1 hb.1, W.add_mem ha.2 hb.2⟩
  | single p x =>
    rcases p with ⟨a,b,p⟩
    have h := left_single d u v a b p x r hr
    exact ⟨h.1, by rw [h.2]; split_ifs; exact W.smul_mem _ hcut; exact W.zero_mem⟩

private lemma right_cut_mem (d : ℕ) (u v : V) (W : Submodule K (PathAlgebra K V))
    (a r : PathAlgebra K V) (hr : High d r) (hcut : cut d u v r ∈ W) :
    High d (r*a) ∧ cut d u v (r*a) ∈ W := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp [High]
  | add a b ha hb =>
    rw [mul_add, map_add]
    exact ⟨high_add ha.1 hb.1, W.add_mem ha.2 hb.2⟩
  | single p x =>
    rcases p with ⟨a,b,p⟩
    have h := right_single d u v a b p r x hr
    exact ⟨h.1, by rw [h.2]; split_ifs; exact W.smul_mem _ hcut; exact W.zero_mem⟩

lemma span_cut_mem (d : ℕ) (u v : V) (S : Set (PathAlgebra K V)) (hS : ∀ s ∈ S, High d s)
    (r : PathAlgebra K V) (hr : r ∈ TwoSidedIdeal.span S) :
    High d r ∧ cut d u v r ∈ Submodule.span K (cut d u v '' S) := by
  induction hr using TwoSidedIdeal.span_induction with
  | mem s hs => exact ⟨hS s hs, Submodule.subset_span (Set.mem_image_of_mem _ hs)⟩
  | zero => simp [High]
  | add a b ha hb ia ib =>
    rw [map_add]
    exact ⟨high_add ia.1 ib.1, Submodule.add_mem _ ia.2 ib.2⟩
  | neg a ha ia =>
    rw [map_neg]
    exact ⟨high_neg ia.1, Submodule.neg_mem _ ia.2⟩
  | left_absorb a r hr ir => exact left_cut_mem d u v _ a r ir.1 ir.2
  | right_absorb a r hr ir => exact right_cut_mem d u v _ a r ir.1 ir.2

private lemma high_keep_mul (d e : ℕ) (a b : PathAlgebra K V) :
    High (d+e) (keepHigh d a * keepHigh e b) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp [High]
  | add a₁ a₂ h₁ h₂ => rw [map_add, add_mul]; exact high_add h₁ h₂
  | single p x =>
    rcases p with ⟨i,j,p⟩
    rw [keepHigh_single]
    split_ifs with hp
    · induction b using Finsupp.induction_linear with
      | zero => simp [High]
      | add b₁ b₂ h₁ h₂ => rw [map_add, mul_add]; exact high_add h₁ h₂
      | single q y =>
        rcases q with ⟨ℓ,k,q⟩
        rw [keepHigh_single]
        split_ifs with hq
        · by_cases h : j = ℓ
          · subst ℓ
            rw [single_mul_single]
            apply high_single
            simp only [len, Quiver.Path.length_comp] at hp hq ⊢
            omega
          · rw [single_mul_single_mismatch _ _ _ _ _ _ _ _ h]
            simp [High]
        · simp [High]
    · simp [High]

private lemma high_mul {d e : ℕ} {a b : PathAlgebra K V} (ha : High d a) (hb : High e b) :
    High (d+e) (a*b) := by
  simpa [keepHigh_eq ha, keepHigh_eq hb] using high_keep_mul d e a b

private lemma high_arrow (r : PathAlgebra K V) (hr : r ∈ arrowIdeal K V) :
    High 1 r := by
  intro p hp
  apply (span_cut_mem 1 p.1 p.2.1 _ ?_ r hr).1 p hp
  rintro s ⟨a,b,f,rfl⟩
  apply high_single
  rfl

private lemma high_idealPow (n : ℕ) (r : PathAlgebra K V)
    (hr : r ∈ idealPow (arrowIdeal K V) n) : High n r := by
  induction n generalizing r with
  | zero => intro p hp; omega
  | succ n ih =>
    intro p hp
    apply (span_cut_mem (n+1) p.1 p.2.1 _ ?_ r hr).1 p hp
    rintro z ⟨a, ha, b, hb, rfl⟩
    simpa only [Nat.add_comm] using high_mul (high_arrow a ha) (ih b hb)

private noncomputable def idealModule (I : TwoSidedIdeal (PathAlgebra K V)) :
    Submodule K (PathAlgebra K V) where
  carrier := I
  zero_mem' := I.zero_mem
  add_mem' := I.add_mem
  smul_mem' a r hr := by
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ _ hr

private lemma cut_coeff (d : ℕ) (u v : V) (r : PathAlgebra K V)
    (h : ∀ p, r p ∈ ({-1,0,1} : Set K)) :
    ∀ p, cut d u v r p ∈ ({-1,0,1} : Set K) := by
  classical
  intro p
  change r.filter (fun p => len p = d ∧ p.1 = u ∧ p.2.1 = v) p ∈ ({-1,0,1} : Set K)
  rw [Finsupp.filter_apply]
  split_ifs
  · exact h p
  · simp

private lemma cut_idem (d : ℕ) (u v : V) (r : PathAlgebra K V) :
    cut d u v (cut d u v r) = cut d u v r := by
  classical
  ext p
  let pred : P V → Prop := fun q => len q = d ∧ q.1 = u ∧ q.2.1 = v
  change (r.filter pred).filter pred p = r.filter pred p
  by_cases h : pred p <;> simp [Finsupp.filter_apply, h]

/-- In any admissible presentation generated by relations with coefficients
0, ±1, its length-two relation image at fixed endpoints is spanned by
length-two relations with the same coefficient restriction. -/
lemma degreeTwo_span (I : TwoSidedIdeal (PathAlgebra K V)) (hI : IsAdmissible I)
    (hcoeff : HasCoeffIn01Neg1 I) (u v : V) :
    ∃ S : Set (PathAlgebra K V),
      (∀ s ∈ S, cut 2 u v s = s ∧ ∀ p, s p ∈ ({-1, 0, 1} : Set K)) ∧
      (Submodule.span K S : Set (PathAlgebra K V)) = cut 2 u v '' (I : Set (PathAlgebra K V)) := by
  obtain ⟨T, hT, hcoeff⟩ := hcoeff
  obtain ⟨m, hm, hlow, hhigh⟩ := hI
  refine ⟨cut 2 u v '' T, ?_, ?_⟩
  · rintro s ⟨t, ht, rfl⟩
    exact ⟨cut_idem _ _ _ _, cut_coeff _ _ _ _ (hcoeff t ht)⟩
  · change SetLike.coe (Submodule.span K (cut 2 u v '' T)) =
        SetLike.coe ((idealModule I).map (cut 2 u v))
    apply congrArg (fun X : Submodule K (PathAlgebra K V) => SetLike.coe X)
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro s ⟨t, ht, rfl⟩
      have hmem : t ∈ I := hT ▸ TwoSidedIdeal.subset_span ht
      exact ⟨t, hmem, rfl⟩
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := hs
      have ht' : t ∈ TwoSidedIdeal.span T := hT.symm ▸ (show t ∈ I from ht)
      refine (span_cut_mem 2 u v T ?_ t ht').2
      intro z hz
      exact high_idealPow 2 z (hhigh (hT ▸ TwoSidedIdeal.subset_span hz))

private lemma long_single_mem (n : ℕ) (p : P V) (x : K) (h : n ≤ len p) :
    (Finsupp.single p x : PathAlgebra K V) ∈ idealPow (arrowIdeal K V) n := by
  induction n generalizing p with
  | zero => exact TwoSidedIdeal.mem_top _
  | succ n ih =>
    rcases p with ⟨a,b,p⟩
    change n+1 ≤ p.length at h
    obtain ⟨c, f, q, rfl, hlen⟩ :=
      (Quiver.Path.length_ne_zero_iff_eq_comp p).mp (by omega)
    apply TwoSidedIdeal.subset_span
    refine ⟨Finsupp.single ⟨a,c,f.toPath⟩ 1, ?_, Finsupp.single ⟨c,b,q⟩ x, ?_, ?_⟩
    · exact TwoSidedIdeal.subset_span ⟨a,c,f,rfl⟩
    · apply ih
      change n ≤ q.length
      omega
    · rw [single_mul_single, one_mul]

private lemma keepHigh_mem (n : ℕ) (r : PathAlgebra K V) :
    keepHigh n r ∈ idealPow (arrowIdeal K V) n := by
  classical
  induction r using Finsupp.induction_linear with
  | zero => simpa using (idealPow (arrowIdeal K V) n).zero_mem
  | add a b ha hb =>
    rw [map_add]
    exact (idealPow (arrowIdeal K V) n).add_mem ha hb
  | single p x =>
    rw [keepHigh_single]
    split_ifs with h
    · exact long_single_mem n p x h
    · exact (idealPow (arrowIdeal K V) n).zero_mem

lemma idealPow_eq_high (n : ℕ) (r : PathAlgebra K V) :
    r ∈ idealPow (arrowIdeal K V) n ↔ High n r :=
  ⟨high_idealPow n r, fun h => keepHigh_eq h ▸ keepHigh_mem n r⟩

private lemma arrow_eq_idealPow_one :
    arrowIdeal K V = idealPow (arrowIdeal K V) 1 := by
  apply le_antisymm
  · intro r hr
    exact (idealPow_eq_high 1 r).mpr (high_arrow r hr)
  · change TwoSidedIdeal.span _ ≤ arrowIdeal K V
    apply TwoSidedIdeal.span_le.mpr
    rintro r ⟨a, ha, b, hb, rfl⟩
    exact (arrowIdeal K V).mul_mem_right a b ha

private def vertex (u : V) : P V := ⟨u,u,Quiver.Path.nil⟩

private lemma cut_nil_apply (u : V) (r : PathAlgebra K V) :
    cut 0 u u r (vertex u) = r (vertex u) := by
  classical
  change r.filter (fun p => len p = 0 ∧ p.1 = u ∧ p.2.1 = u) (vertex u) = _
  rw [Finsupp.filter_apply]
  simp [vertex, len]

private lemma single_nil_coe (u v : V) (x : K) :
    Finsupp.single (vertex u) x (vertex v) = if u = v then x else 0 := by
  classical
  by_cases h : u = v
  · subst v
    simp
  · rw [if_neg h]
    apply Finsupp.single_eq_of_ne
    exact fun h' => h (congrArg (fun p : P V => p.1) h').symm

private lemma single_nil_coe_of_pos (u : V) (p : P V) (x : K) (h : 0 < len p) :
    Finsupp.single p x (vertex u) = 0 := by
  classical
  apply Finsupp.single_eq_of_ne
  intro hp
  subst p
  exact (Nat.lt_irrefl 0) h

private lemma vertex_mul (u : V) (r s : PathAlgebra K V) :
    (r * s) (vertex u) = r (vertex u) * s (vertex u) := by
  classical
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r t hr ht => simp only [add_mul, Finsupp.add_apply, hr, ht]
  | single p x =>
    rcases p with ⟨a,b,p⟩
    have hs : High 0 s := fun p hp => by omega
    have h := congrArg (fun r : PathAlgebra K V => r (vertex u))
      (left_single 0 u u a b p x s hs).2
    simp only [cut_nil_apply] at h
    cases p with
    | nil =>
      change (Finsupp.single (vertex a) x * s) (vertex u) =
        Finsupp.single (vertex a) x (vertex u) * s (vertex u)
      rw [single_nil_coe]
      simp only [Quiver.Path.length_nil, true_and] at h
      change (Finsupp.single (vertex a) x * s) (vertex u) =
        (if a = u then x • cut 0 u u s else 0) (vertex u) at h
      by_cases ha : a = u <;> simpa [ha, Finsupp.smul_apply, cut_nil_apply] using h
    | cons p f =>
      rw [single_nil_coe_of_pos _ _ _ (by simp [len]), zero_mul]
      simpa using h

noncomputable def vertexHom : PathAlgebra K V →+* (V → K) where
  toFun r u := r (vertex u)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := by
    classical
    funext u
    change (∑ v : V, Finsupp.single (vertex v) (1 : K)) (vertex u) = 1
    simp [Finsupp.finsetSum_apply, single_nil_coe]
  map_mul' r s := funext (fun u => vertex_mul u r s)

private lemma vertexHom_surj : Function.Surjective (vertexHom (K := K) (V := V)) := by
  intro a
  refine ⟨∑ u : V, Finsupp.single (vertex u) (a u), ?_⟩
  funext u
  change (∑ v : V, Finsupp.single (vertex v) (a v)) (vertex u) = a u
  simp [Finsupp.finsetSum_apply, single_nil_coe]

private lemma zero_vertex_iff_high (r : PathAlgebra K V) :
    vertexHom r = 0 ↔ High 1 r := by
  constructor
  · intro h p hp
    rcases p with ⟨a,b,p⟩
    cases p with
    | nil => exact congrFun h a
    | cons p f => simp [len] at hp
  · intro h
    exact funext (fun v => h (vertex v) Nat.zero_lt_one)

private lemma mk_eq_zero_iff (I : TwoSidedIdeal (PathAlgebra K V)) (r : PathAlgebra K V) :
    I.ringCon.mk' r = 0 ↔ r ∈ I := by
  exact (TwoSidedIdeal.mem_ker (f := I.ringCon.mk')).symm.trans
    (by rw [TwoSidedIdeal.ker_ringCon_mk'])

private lemma quotient_vertex_le (I : TwoSidedIdeal (PathAlgebra K V)) (hI : IsAdmissible I) :
    I.ringCon ≤ RingCon.ker (vertexHom (K := K) (V := V)) := by
  intro r s h
  have hrs := (I.rel_iff r s).mp h
  obtain ⟨m, hm, hlow, hhigh⟩ := hI
  have hh := high_idealPow 2 (r-s) (hhigh hrs)
  have he : vertexHom (r-s) = 0 :=
    (zero_vertex_iff_high _).2 (fun p hp => hh p (by omega))
  exact sub_eq_zero.mp (by simpa only [map_sub] using he)

noncomputable def quotientVertex (I : TwoSidedIdeal (PathAlgebra K V))
    (hI : IsAdmissible I) : QuotAlg I →+* (V → K) :=
  I.ringCon.lift vertexHom (quotient_vertex_le I hI)

private lemma quotientVertex_surj (I : TwoSidedIdeal (PathAlgebra K V))
    (hI : IsAdmissible I) : Function.Surjective (quotientVertex I hI) := by
  intro x
  obtain ⟨a, ha⟩ := vertexHom_surj x
  exact ⟨I.ringCon.mk' a, ha⟩

private lemma high_pow (r : PathAlgebra K V) (hr : High 1 r) (n : ℕ) :
    High n (r^n) := by
  induction n with
  | zero => intro p hp; omega
  | succ n ih =>
    rw [pow_succ']
    simpa [Nat.add_comm] using high_mul hr ih

lemma quotient_vertex_zero_iff_nilpotent (I : TwoSidedIdeal (PathAlgebra K V))
    (hI : IsAdmissible I) (r : QuotAlg I) :
    quotientVertex I hI r = 0 ↔ IsNilpotent r := by
  constructor
  · obtain ⟨a, rfl⟩ := I.ringCon.mk'_surjective r
    intro h
    have hr : High 1 a := (zero_vertex_iff_high a).1 h
    obtain ⟨m, hm, hlow, hhigh⟩ := hI
    refine ⟨m, ?_⟩
    rw [← map_pow, mk_eq_zero_iff]
    exact hlow ((idealPow_eq_high m _).2 (high_pow a hr m))
  · rintro ⟨n, hn⟩
    have h : (quotientVertex I hI r)^n = 0 := by rw [← map_pow, hn, map_zero]
    funext u
    have hu : (quotientVertex I hI r u)^n = 0 := congrFun h u
    exact isNilpotent_iff_eq_zero.mp ⟨n, hu⟩

lemma nilpotent_iff_arrow_image (I : TwoSidedIdeal (PathAlgebra K V))
    (hI : IsAdmissible I) (r : QuotAlg I) :
    IsNilpotent r ↔ r ∈ I.ringCon.mk' '' (arrowIdeal K V : Set (PathAlgebra K V)) := by
  rw [← quotient_vertex_zero_iff_nilpotent I hI]
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := I.ringCon.mk'_surjective r
    refine ⟨a, ?_, rfl⟩
    change a ∈ arrowIdeal K V
    rw [arrow_eq_idealPow_one]
    exact (idealPow_eq_high 1 a).2 ((zero_vertex_iff_high a).1 h)
  · rintro ⟨a, ha, rfl⟩
    exact (zero_vertex_iff_high a).2 (high_arrow a ha)

private lemma basic_of_commutative_nil_quotient {R C : Type} [Ring R] [CommRing C]
    (φ : R →+* C) (hφ : ∀ x, φ x = 0 → IsNilpotent x)
    (e : R) (he : e * e = e) (hne : e ≠ 0) : IsBasicIdempotent R e := by
  refine ⟨he, hne, ?_⟩
  rintro ⟨e₁,e₂,h₁,hn₁,h₂,hn₂,ho₁,ho₂,hc₁,hc₂,f,hadd,hmul⟩
  let a : {x : R // e₁ * x = x} := ⟨e₁,h₁⟩
  let b : {x : R // e₂ * x = x} := ⟨e₂,h₂⟩
  let u := (f a).1
  let v := (f.symm b).1
  have huv : u * v = e₂ := by
    have hh := hmul a v
    have heq : (⟨a.1 * v, by rw [← mul_assoc, a.2]⟩ : {x : R // e₁ * x = x}) = f.symm b :=
      Subtype.ext (f.symm b).2
    rw [heq, Equiv.apply_symm_apply] at hh
    exact hh.symm
  have hvu : v * u = e₁ := by
    have hh := hmul (f.symm b) u
    rw [Equiv.apply_symm_apply] at hh
    have hfu : e₂ * u = u := (f a).2
    change (f _).1 = e₂ * u at hh
    rw [hfu] at hh
    have hsub := f.injective (Subtype.ext (by exact hh) : f _ = f a)
    exact congrArg Subtype.val hsub
  have hφe : φ e₁ = φ e₂ := by
    rw [← hvu, ← huv, map_mul, map_mul, mul_comm]
  have hzero : φ e₁ = 0 := by
    calc
      φ e₁ = φ (e₁ * e₁) := by rw [h₁]
      _ = φ (e₁ * e₂) := by rw [map_mul, map_mul, hφe]
      _ = 0 := by rw [ho₁, map_zero]
  exact hn₁ ((show IsIdempotentElem e₁ from h₁).eq_zero_of_isNilpotent (hφ _ hzero))

/-- A ring-theoretic power filtration used for comparing the images of the
path-length filtration under arbitrary equivalences. -/
def ringIdealPower {R : Type*} [Ring R] (J : TwoSidedIdeal R) : ℕ → TwoSidedIdeal R
  | 0 => ⊤
  | n + 1 => TwoSidedIdeal.span { z : R | ∃ x ∈ J, ∃ y ∈ ringIdealPower J n, z = x * y }

private lemma pathPower_eq_ringPower (n : ℕ) :
    idealPow (arrowIdeal K V) n = ringIdealPower (arrowIdeal K V) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [idealPow, ringIdealPower, ih]

private lemma image_span {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (T : Set R) :
    f '' (TwoSidedIdeal.span T : Set R) = (TwoSidedIdeal.span (f '' T) : Set S) := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    induction hr using TwoSidedIdeal.span_induction with
    | mem r hr => exact TwoSidedIdeal.subset_span (Set.mem_image_of_mem f hr)
    | zero => rw [map_zero]; exact TwoSidedIdeal.zero_mem _
    | add a b ha hb ia ib => rw [map_add]; exact TwoSidedIdeal.add_mem _ ia ib
    | neg a ha ia => rw [map_neg]; exact TwoSidedIdeal.neg_mem _ ia
    | left_absorb a b hb ib => rw [map_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ ib
    | right_absorb a b hb ib => rw [map_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ ib
  · intro hy
    induction hy using TwoSidedIdeal.span_induction with
    | mem y hy => obtain ⟨r, hr, rfl⟩ := hy; exact ⟨r, TwoSidedIdeal.subset_span hr, rfl⟩
    | zero => exact ⟨0, TwoSidedIdeal.zero_mem _, map_zero f⟩
    | add a b ha hb ia ib =>
      obtain ⟨r, hr, rfl⟩ := ia
      obtain ⟨s, hs, rfl⟩ := ib
      exact ⟨r+s, TwoSidedIdeal.add_mem _ hr hs, map_add f r s⟩
    | neg a ha ia =>
      obtain ⟨r, hr, rfl⟩ := ia
      exact ⟨-r, TwoSidedIdeal.neg_mem _ hr, map_neg f r⟩
    | left_absorb a b hb ib =>
      obtain ⟨r, rfl⟩ := hf a
      obtain ⟨s, hs, rfl⟩ := ib
      exact ⟨r*s, TwoSidedIdeal.mul_mem_left _ _ _ hs, map_mul f r s⟩
    | right_absorb a b hb ib =>
      obtain ⟨s, rfl⟩ := hf a
      obtain ⟨r, hr, rfl⟩ := ib
      exact ⟨r*s, TwoSidedIdeal.mul_mem_right _ _ _ hr, map_mul f r s⟩

private lemma image_ringIdealPower {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) (J : TwoSidedIdeal R)
    (D : TwoSidedIdeal S) (hD : f '' (J : Set R) = (D : Set S)) (n : ℕ) :
    f '' (ringIdealPower J n : Set R) = (ringIdealPower D n : Set S) := by
  induction n with
  | zero =>
    ext y
    exact ⟨fun _ => TwoSidedIdeal.mem_top _, fun _ => by
      obtain ⟨r, rfl⟩ := hf y
      exact ⟨r, TwoSidedIdeal.mem_top _, rfl⟩⟩
  | succ n ih =>
    simp only [ringIdealPower, image_span f hf]
    apply congrArg (fun T : Set S => SetLike.coe (TwoSidedIdeal.span T))
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      have hx' : f x ∈ (D : Set S) := by rw [← hD]; exact Set.mem_image_of_mem f hx
      have hy' : f y ∈ (ringIdealPower D n : Set S) := by rw [← ih]; exact Set.mem_image_of_mem f hy
      exact ⟨f x, hx', f y, hy', map_mul f x y⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      change a ∈ (D : Set S) at ha
      change b ∈ (ringIdealPower D n : Set S) at hb
      rw [← hD] at ha
      rw [← ih] at hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      exact ⟨x*y, ⟨x,hx,y,hy,rfl⟩, map_mul f x y⟩

noncomputable def intrinsicIdeal (I : TwoSidedIdeal (PathAlgebra K V))
    (hI : IsAdmissible I) : TwoSidedIdeal (QuotAlg I) := TwoSidedIdeal.ker (quotientVertex I hI)

lemma intrinsicIdeal_mem (I : TwoSidedIdeal (PathAlgebra K V))
    (hI : IsAdmissible I) (x : QuotAlg I) :
    x ∈ intrinsicIdeal I hI ↔ IsNilpotent x := by
  exact (TwoSidedIdeal.mem_ker _).trans (quotient_vertex_zero_iff_nilpotent I hI x)

lemma intrinsicIdeal_power_image (I : TwoSidedIdeal (PathAlgebra K V))
    (hI : IsAdmissible I) (n : ℕ) :
    I.ringCon.mk' '' (idealPow (arrowIdeal K V) n : Set _) =
      (ringIdealPower (intrinsicIdeal I hI) n : Set _) := by
  rw [pathPower_eq_ringPower]
  apply image_ringIdealPower _ I.ringCon.mk'_surjective
  ext r
  exact (nilpotent_iff_arrow_image I hI r).symm.trans (intrinsicIdeal_mem I hI r).symm

omit [Fintype V] [DecidableEq V] in
private lemma high_two_iff_same_arrows (r s : PathAlgebra K V) (hr : High 1 r) (hs : High 1 s) :
    High 2 (r - s) ↔ ∀ u v (a : u ⟶ v),
      r ⟨u,v,a.toPath⟩ = s ⟨u,v,a.toPath⟩ := by
  constructor
  · intro h u v a
    exact sub_eq_zero.mp (h ⟨u,v,a.toPath⟩ (by simp [len]))
  · intro h p hl
    rcases p with ⟨u,v,p⟩
    cases p with
    | nil => exact sub_eq_zero.mpr ((hr (vertex u) Nat.zero_lt_one).trans (hs (vertex u) Nat.zero_lt_one).symm)
    | cons p a =>
      cases p with
      | nil => exact sub_eq_zero.mpr (h _ _ a)
      | cons p b => simp [len] at hl

/-- In any admissible presentation the elementary arrow coefficients are
exactly the surviving coordinates mod the intrinsic radical square. -/
lemma same_arrows_iff_mod_radical_square (I : TwoSidedIdeal (PathAlgebra K V))
    (hI : IsAdmissible I) (r s : PathAlgebra K V) (hr : High 1 r) (hs : High 1 s) :
    (∀ u v (a : u ⟶ v), r ⟨u,v,a.toPath⟩ = s ⟨u,v,a.toPath⟩) ↔
    I.ringCon.mk' r - I.ringCon.mk' s ∈ ringIdealPower (intrinsicIdeal I hI) 2 := by
  rw [← map_sub, ← high_two_iff_same_arrows r s hr hs]
  change High 2 (r-s) ↔ I.ringCon.mk' (r-s) ∈
    (ringIdealPower (intrinsicIdeal I hI) 2 : Set _)
  rw [← intrinsicIdeal_power_image I hI]
  constructor
  · intro h
    exact ⟨r-s,(idealPow_eq_high 2 _).2 h,rfl⟩
  · rintro ⟨t, ht, he⟩
    obtain ⟨m, hm, hlow, hhigh⟩ := hI
    have hdiff : (r-s)-t ∈ I := by
      rw [← mk_eq_zero_iff, map_sub, he, sub_self]
    have ht₂ := high_idealPow 2 t ht
    have hdiff₂ := high_idealPow 2 _ (hhigh hdiff)
    simpa only [sub_add_cancel] using high_add hdiff₂ ht₂

/-- The product of two incident elementary arrows is the corresponding
degree-two path in every admissible quotient. -/
lemma quotient_product_of_arrows (I : TwoSidedIdeal (PathAlgebra K V))
    (u v w : V) (a : u ⟶ v) (b : v ⟶ w) :
    I.ringCon.mk' (Finsupp.single ⟨u,v,a.toPath⟩ 1) *
      I.ringCon.mk' (Finsupp.single ⟨v,w,b.toPath⟩ 1) =
    I.ringCon.mk' (Finsupp.single ⟨u,w,a.toPath.comp b.toPath⟩ 1) := by
  rw [← map_mul, single_mul_single, one_mul]

lemma equiv_maps_intrinsicPowers
    {W : Type} [Fintype W] [DecidableEq W] [Quiver W]
    (I : TwoSidedIdeal (PathAlgebra K V)) (hI : IsAdmissible I)
    (J : TwoSidedIdeal (PathAlgebra K W)) (hJ : IsAdmissible J)
    (e : QuotAlg I ≃+* QuotAlg J) (n : ℕ) :
    e '' (ringIdealPower (intrinsicIdeal I hI) n : Set _) =
      (ringIdealPower (intrinsicIdeal J hJ) n : Set _) := by
  apply image_ringIdealPower e.toRingHom e.surjective
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨m, hm⟩ := (intrinsicIdeal_mem I hI a).1 ha
    apply (intrinsicIdeal_mem J hJ (e a)).2
    exact ⟨m, by rw [← map_pow, hm, map_zero]⟩
  · intro hx
    obtain ⟨m, hm⟩ := (intrinsicIdeal_mem J hJ x).1 hx
    have ha : IsNilpotent (e.symm x) := ⟨m, by rw [← map_pow, hm, map_zero]⟩
    exact ⟨e.symm x, (intrinsicIdeal_mem I hI _).2 ha, e.apply_symm_apply x⟩

noncomputable def vertexElem (u : V) : PathAlgebra K V := Finsupp.single (vertex u) 1

private lemma vertexElem_mul (u v : V) :
    vertexElem (K := K) u * vertexElem v = if u = v then vertexElem u else 0 := by
  unfold vertexElem vertex
  by_cases h : u = v
  · subst v
    rw [single_mul_single, one_mul, if_pos rfl, Quiver.Path.comp_nil]
  · rw [single_mul_single_mismatch _ _ _ _ _ _ _ _ h, if_neg h]

private lemma vertex_sum_idempotent (S : Finset V) :
    (∑ u ∈ S, vertexElem (K := K) u) * (∑ u ∈ S, vertexElem u) =
      (∑ u ∈ S, vertexElem u) := by
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mul_sum]
  simp [vertexElem_mul, hu]

/-- A nonempty set of vertices yields a basic corner idempotent in any
admissible quotient, using the original `IsBasicIdempotent` definition. -/
lemma vertex_sum_basic (I : TwoSidedIdeal (PathAlgebra K V)) (hI : IsAdmissible I)
    (S : Finset V) (hS : S.Nonempty) :
    IsBasicIdempotent (QuotAlg I) (I.ringCon.mk' (∑ u ∈ S, vertexElem u)) := by
  apply basic_of_commutative_nil_quotient (quotientVertex I hI)
    (fun r => (quotient_vertex_zero_iff_nilpotent I hI r).1)
  · rw [← map_mul, vertex_sum_idempotent]
  · intro h
    obtain ⟨u, hu⟩ := hS
    have hzero := congrArg (fun r => quotientVertex I hI r u) h
    change (∑ v ∈ S, vertexElem (K := K) v) (vertex u) = _ at hzero
    rw [map_zero] at hzero
    simpa [vertexElem, Finsupp.finsetSum_apply, single_nil_coe, hu] using hzero

/-- An elementary arrow represented as a tagged path. -/
def arrowEmbed (u v : V) : (u ⟶ v) ↪ P V where
  toFun a := ⟨u,v,a.toPath⟩
  inj' := by
    intro a b h
    have h' : a.toPath = b.toPath := by simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using h
    exact (Quiver.Path.hom_heq_of_cons_eq_cons h').eq

private lemma length_one_mem_range (u v : V) (p : P V)
    (hp : len p = 1) (hu : p.1 = u) (hv : p.2.1 = v) :
    p ∈ Set.range (arrowEmbed u v) := by
  rcases p with ⟨a,b,p⟩
  change a = u at hu
  change b = v at hv
  subst a; subst b
  change p.length = 0 + 1 at hp
  obtain ⟨c,f,q,hq,rfl⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ p hp
  obtain rfl := Quiver.Path.eq_of_length_zero q hq
  rw [Quiver.Path.eq_nil_of_length_zero q hq, Quiver.Path.comp_nil]
  exact ⟨f,rfl⟩

private lemma cut_one_support (u v : V) (r : PathAlgebra K V) :
    ↑(cut 1 u v r).support ⊆ Set.range (arrowEmbed u v) := by
  classical
  intro p hp
  have hn : cut 1 u v r p ≠ 0 := Finsupp.mem_support_iff.mp hp
  change r.filter (fun p => len p = 1 ∧ p.1 = u ∧ p.2.1 = v) p ≠ 0 at hn
  rw [Finsupp.filter_apply] at hn
  split_ifs at hn with h
  · exact length_one_mem_range u v p h.1 h.2.1 h.2.2
  · contradiction

private lemma arrow_high (u v : V) (r : (u ⟶ v) →₀ K) :
    High 1 (Finsupp.embDomain (arrowEmbed u v) r) := by
  intro p hp
  refine Finsupp.embDomain_of_notMem_range _ _ _ ?_
  rintro ⟨a,rfl⟩
  change 1 < 1 at hp
  omega

noncomputable def quotientVertexElem (I : TwoSidedIdeal (PathAlgebra K V)) (u : V) :
    QuotAlg I := I.ringCon.mk' (vertexElem u)

private lemma cut_eval_true (d : ℕ) (u v : V) (r : PathAlgebra K V) (p : P V)
    (h : len p = d ∧ p.1 = u ∧ p.2.1 = v) :
    cut d u v r p = r p := by
  classical
  change r.filter (fun p => len p = d ∧ p.1 = u ∧ p.2.1 = v) p = r p
  rw [Finsupp.filter_apply, if_pos h]

private lemma arrow_coeff_vertex_product (u v a b : V) (f : a ⟶ b)
    (r : PathAlgebra K V) (hr : High 1 r) :
    (vertexElem (K := K) u * r * vertexElem v : PathAlgebra K V) ⟨a,b,f.toPath⟩ =
      cut 1 u v r ⟨a,b,f.toPath⟩ := by
  classical
  let p : P V := ⟨a,b,f.toPath⟩
  have hp : len p = 1 ∧ p.1 = a ∧ p.2.1 = b := ⟨rfl,rfl,rfl⟩
  have hL := left_single 1 a b u u Quiver.Path.nil (1 : K) r hr
  have hR := right_single 1 a b v v Quiver.Path.nil (vertexElem u * r) (1 : K) hL.1
  have h1 : cut 1 a b (vertexElem u * r) =
      (if u = a then cut 1 a b r else 0) := by
    simpa [vertexElem, vertex] using hL.2
  have h2 : cut 1 a b (vertexElem u * r * vertexElem v) =
      (if v = b then cut 1 a b (vertexElem u * r) else 0) := by
    simpa [vertexElem, vertex] using hR.2
  have hcut := cut_eval_true 1 a b (vertexElem u * r * vertexElem v) p hp
  rw [h2, h1] at hcut
  change (vertexElem (K := K) u * r * vertexElem v : PathAlgebra K V) p = cut 1 u v r p
  rw [← hcut]
  by_cases hu : u = a <;> by_cases hv : v = b
  · subst u
    subst v
    simp
  · rw [if_neg hv]
    change 0 = r.filter (fun p => len p = 1 ∧ p.1 = u ∧ p.2.1 = v) p
    rw [Finsupp.filter_apply, if_neg (fun h => hv h.2.2.symm)]
  · rw [if_pos hv, if_neg hu]
    change 0 = r.filter (fun p => len p = 1 ∧ p.1 = u ∧ p.2.1 = v) p
    rw [Finsupp.filter_apply, if_neg (fun h => hu h.2.1.symm)]
  · rw [if_neg hv]
    change 0 = r.filter (fun p => len p = 1 ∧ p.1 = u ∧ p.2.1 = v) p
    rw [Finsupp.filter_apply, if_neg (fun h => hu h.2.1.symm)]

/-- Every vertex cut of a radical element has a unique arrow representative
modulo the intrinsic radical square. The coefficients are finitely supported. -/
lemma intrinsic_arrow_cut_existsUnique
    (I : TwoSidedIdeal (PathAlgebra K V)) (hI : IsAdmissible I)
    (u v : V) (x : QuotAlg I) (hx : x ∈ intrinsicIdeal I hI) :
    ∃! z : (u ⟶ v) →₀ K,
      quotientVertexElem I u * x * quotientVertexElem I v -
        I.ringCon.mk' (Finsupp.embDomain (arrowEmbed u v) z) ∈
          ringIdealPower (intrinsicIdeal I hI) 2 := by
  classical
  have hi := (nilpotent_iff_arrow_image I hI x).1 ((intrinsicIdeal_mem I hI x).1 hx)
  obtain ⟨r,hr,rfl⟩ := hi
  have hr1 := high_arrow r hr
  let a := vertexElem u * r * vertexElem v
  have ha : High 1 a :=
    (right_single 1 u v v v Quiver.Path.nil _ (1 : K)
      (left_single 1 u v u u Quiver.Path.nil (1 : K) r hr1).1).1
  let q := cut 1 u v r
  let z := Finsupp.comapDomain (arrowEmbed u v) q (arrowEmbed u v).injective.injOn
  have hz : Finsupp.embDomain (arrowEmbed u v) z = q :=
    Finsupp.embDomain_comapDomain (cut_one_support u v r)
  have char (y : (u ⟶ v) →₀ K) :
      quotientVertexElem I u * (I.ringCon.mk' r) * quotientVertexElem I v -
        I.ringCon.mk' (Finsupp.embDomain (arrowEmbed u v) y) ∈
          ringIdealPower (intrinsicIdeal I hI) 2 ↔
      ∀ i j (f : i ⟶ j), a ⟨i,j,f.toPath⟩ =
        (Finsupp.embDomain (arrowEmbed u v) y) ⟨i,j,f.toPath⟩ := by
    have h := same_arrows_iff_mod_radical_square I hI a
      (Finsupp.embDomain (arrowEmbed u v) y) ha (arrow_high u v y)
    simpa only [quotientVertexElem, a, map_mul] using h.symm
  refine ⟨z, (char z).2 ?_, ?_⟩
  · intro i j f
    rw [hz]
    exact arrow_coeff_vertex_product u v i j f r hr1
  · intro y hy
    have h := (char y).1 hy
    ext f
    have hyy := h u v f
    have hf := arrow_coeff_vertex_product u v u v f r hr1
    have hqy : (Finsupp.embDomain (arrowEmbed u v) y) (arrowEmbed u v f) =
        (Finsupp.embDomain (arrowEmbed u v) z) (arrowEmbed u v f) := by
      rw [hz]
      exact hyy.symm.trans hf
    simpa only [Finsupp.embDomain_apply_self] using hqy

section Diagonal
noncomputable section
local instance classicalEqDiag (α : Type) : DecidableEq α := Classical.decEq α
variable {k U T : Type} [Field k] [Fintype U] [Fintype T]

noncomputable def coord {U : Type} (i : U) : U → k := by
  classical exact Pi.single i 1

private lemma coord_apply {U : Type} (i j : U) :
    coord (k := k) i j = (if j = i then 1 else 0) := by
  classical
  simp [coord, Pi.single_apply]

private lemma coord_idempotent {U : Type} (i : U) :
    coord (k := k) i * coord i = coord i := by
  classical
  funext j
  change coord (k := k) i j * coord (k := k) i j = coord (k := k) i j
  by_cases h : j = i <;> simp [coord_apply, h]

private lemma coord_orthogonal {U : Type} (i j : U) (h : i ≠ j) :
    coord (k := k) i * coord j = 0 := by
  classical
  funext w
  change coord (k := k) i w * coord (k := k) j w = (0 : k)
  by_cases hk : w = i
  · subst w
    simp [coord_apply, h]
  · simp [coord_apply,hk]

private lemma sum_coord : ∑ i : U, coord (k := k) i = 1 := by
  classical
  funext i
  rw [Finset.sum_apply]
  simp [coord_apply, eq_comm]

private lemma choose_coord (e : (U → k) ≃+* (T → k)) (w : T) :
    ∃! v : U, e (coord v) w ≠ 0 := by
  classical
  have hs : ∑ v : U, e (coord v) w = 1 := by
    have h := congrFun (congrArg e (sum_coord (k := k) (U := U))) w
    simpa only [map_sum, map_one, Finset.sum_apply, Pi.one_apply] using h
  have hz : ∃ v : U, e (coord v) w ≠ 0 := by
    by_contra! h
    simp [h] at hs
  obtain ⟨v, hv⟩ := hz
  refine ⟨v,hv,?_⟩
  intro v' hv'
  by_contra h
  have he := congrFun (congrArg e (coord_orthogonal (k := k) _ _ h)) w
  simp only [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply] at he
  exact (mul_ne_zero hv' hv) he

private lemma chosen_target_coord (e : (U → k) ≃+* (T → k)) (v : U) (w : T)
    (h : e (coord v) w ≠ 0) : e (coord v) w = 1 := by
  have hs := congrFun (congrArg e (coord_idempotent (k := k) v)) w
  simp only [map_mul, Pi.mul_apply] at hs
  exact mul_left_cancel₀ h (by simpa only [mul_one] using hs)

private lemma choose_inverse_nonzero (e : (U → k) ≃+* (T → k)) (v : U) (w : T)
    (h : e (coord v) w ≠ 0) : e.symm (coord w) v ≠ 0 := by
  classical
  intro hz
  have heq : coord v * e.symm (coord w) = 0 := by
    funext i
    change coord v i * e.symm (coord w) i = 0
    by_cases hi : i = v
    · subst i; simp [coord_apply, hz]
    · simp [coord_apply, hi]
  have hh := congrFun (congrArg e heq) w
  simp only [map_mul, map_zero, RingEquiv.apply_symm_apply, Pi.mul_apply, Pi.zero_apply,
    coord_apply, if_true, mul_one] at hh
  exact h hh

private lemma diagonal_vertices (e : (U → k) ≃+* (T → k)) :
    ∃ p : T ≃ U, ∀ w v, e (coord v) w = if p w = v then 1 else 0 := by
  classical
  have hf' (w : T) : ∃ v, (e (coord v) w ≠ 0) ∧
      ∀ y, e (coord y) w ≠ 0 → y = v := choose_coord e w
  have hg' (v : U) : ∃ w, (e.symm (coord w) v ≠ 0) ∧
      ∀ y, e.symm (coord y) v ≠ 0 → y = w := choose_coord e.symm v
  choose f hf hu using hf'
  choose g hg hv using hg' 
  refine ⟨⟨f,g,?_,?_⟩, ?_⟩
  · intro w
    exact (hv (f w) w (choose_inverse_nonzero e (f w) w (hf w))).symm
  · intro v
    exact (hu (g v) v (choose_inverse_nonzero e.symm (g v) v (hg v))).symm
  · intro w v
    change e (coord v) w = if f w = v then 1 else 0
    by_cases h : f w = v
    · rw [if_pos h]
      exact chosen_target_coord e v w (h ▸ hf w)
    · rw [if_neg h]
      by_contra h'
      exact h (hu w v h').symm


end
end Diagonal

/-- Two indexed systems of orthogonal idempotents congruent term-by-term
modulo a nil ideal are simultaneously conjugate. Only one system needs
to be assumed complete. -/
private lemma nil_ideal_conjugacy {R V : Type*} [Ring R] [Fintype V]
    (I : TwoSidedIdeal R) (hnil : ∀ x ∈ I, IsNilpotent x)
    (e f : V → R)
    (he : ∀ i, e i * e i = e i) (hf : ∀ i, f i * f i = f i)
    (hoe : ∀ i j, i ≠ j → e i * e j = 0)
    (hof : ∀ i j, i ≠ j → f i * f j = 0)
    (hcomplete : ∑ i, e i = 1)
    (hmod : ∀ i, f i - e i ∈ I) :
    ∃ u : Rˣ, ((u : R) - 1) ∈ I ∧ ∀ i, f i = (u : R) * e i * (↑u⁻¹ : R) := by
  classical
  let a := ∑ i, f i * e i
  have ha : a - 1 ∈ I := by
    have heq : a - 1 = ∑ i, (f i - e i) * e i := by
      simp only [sub_mul, he, Finset.sum_sub_distrib, hcomplete, a]
    rw [heq]
    exact sum_mem fun i _ => I.mul_mem_right _ (e i) (hmod i)
  have hu : IsUnit a := by
    have := (hnil _ ha).isUnit_one_add
    simpa using this
  obtain ⟨u, hu⟩ := hu
  refine ⟨u, hu.symm ▸ ha, fun i => ?_⟩
  have h₁ : f i * a = f i * e i := by
    simp only [a, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_eq_single i]
    · rw [hf]
    · intro j hj hij
      rw [hof i j hij.symm, zero_mul]
    · simp
  have h₂ : a * e i = f i * e i := by
    simp only [a, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_eq_single i]
    · rw [he]
    · intro j hj hij
      rw [hoe j i hij, mul_zero]
    · simp
  calc
    f i = (f i * (u : R)) * (↑u⁻¹ : R) := by simp [mul_assoc]
    _ = ((u : R) * e i) * (↑u⁻¹ : R) := by rw [hu, h₁, h₂]


private lemma nilpotent_ringEquiv {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (r : R) : IsNilpotent (e r) ↔ IsNilpotent r := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n, e.injective (by rw [map_pow, h, map_zero])⟩
  · rintro ⟨n,h⟩
    exact ⟨n, by rw [← map_pow, h, map_zero]⟩

/-- An arbitrary ring equivalence of two admissible quotients induces an
equivalence of their split diagonal quotients. -/
lemma intrinsicDiagonalEquiv
    {W : Type} [Fintype W] [DecidableEq W] [Quiver W]
    (I : TwoSidedIdeal (PathAlgebra K V)) (hI : IsAdmissible I)
    (J : TwoSidedIdeal (PathAlgebra K W)) (hJ : IsAdmissible J)
    (e : QuotAlg I ≃+* QuotAlg J) :
    ∃ d : (V → K) ≃+* (W → K), ∀ x, d (quotientVertex I hI x) = quotientVertex J hJ (e x) := by
  let φ := quotientVertex I hI
  let ψ := (quotientVertex J hJ).comp e.toRingHom
  have hk : RingCon.ker φ = RingCon.ker ψ := by
    ext x y
    change φ x = φ y ↔ ψ x = ψ y
    have hφ : φ x = φ y ↔ φ (x-y) = 0 := by rw [map_sub, sub_eq_zero]
    have hψ : ψ x = ψ y ↔ ψ (x-y) = 0 := by rw [map_sub, sub_eq_zero]
    rw [hφ,hψ]
    change quotientVertex I hI (x-y) = 0 ↔ quotientVertex J hJ (e (x-y)) = 0
    rw [quotient_vertex_zero_iff_nilpotent I hI, quotient_vertex_zero_iff_nilpotent J hJ,
      nilpotent_ringEquiv]
  let Q := RingCon.quotientKerEquivOfSurjective φ (quotientVertex_surj I hI)
  let m := (RingCon.ker φ).lift ψ hk.le
  let F := RingEquiv.ofBijective m (RingCon.lift_bijective_iff.mpr
    ⟨hk, (quotientVertex_surj J hJ).comp e.surjective⟩)
  refine ⟨Q.symm.trans F, fun x => ?_⟩
  have hx : φ x = Q ((RingCon.ker φ).mk' x) := rfl
  change F (Q.symm (φ x)) = ψ x
  rw [hx, RingEquiv.symm_apply_apply]
  rfl

private lemma quotientVertexElem_mul (I : TwoSidedIdeal (PathAlgebra K V)) (u v : V) :
    quotientVertexElem I u * quotientVertexElem I v =
      if u = v then quotientVertexElem I u else 0 := by
  classical
  rw [quotientVertexElem, quotientVertexElem, ← map_mul, vertexElem_mul]
  split_ifs <;> simp [quotientVertexElem]

private lemma quotientVertexElem_sum (I : TwoSidedIdeal (PathAlgebra K V)) :
    ∑ u : V, quotientVertexElem I u = 1 := by
  classical
  change ∑ u : V, I.ringCon.mk' (vertexElem u) = 1
  rw [← map_sum]
  exact map_one I.ringCon.mk'

private lemma quotientVertex_quotientVertexElem (I : TwoSidedIdeal (PathAlgebra K V))
    (hI : IsAdmissible I) (u : V) :
    quotientVertex I hI (quotientVertexElem I u) = coord u := by
  classical
  funext v
  change Finsupp.single (vertex u) (1 : K) (vertex v) = coord u v
  rw [single_nil_coe, coord_apply]
  by_cases h : u = v
  · subst v
    simp
  · simp [h,Ne.symm h]

/-- Any quotient-algebra isomorphism identifies the standard vertex
idempotents up to a single inner conjugation and a permutation. -/
lemma quotientVertexElem_match
    {W : Type} [Fintype W] [DecidableEq W] [Quiver W]
    (I : TwoSidedIdeal (PathAlgebra K V)) (hI : IsAdmissible I)
    (J : TwoSidedIdeal (PathAlgebra K W)) (hJ : IsAdmissible J)
    (E : QuotAlg I ≃+* QuotAlg J) :
    ∃ (σ : V ≃ W) (u : (QuotAlg J)ˣ), ∀ i,
      E (quotientVertexElem I i) =
        (u : QuotAlg J) * quotientVertexElem J (σ i) * (↑u⁻¹ : QuotAlg J) := by
  classical
  obtain ⟨D,hD⟩ := intrinsicDiagonalEquiv I hI J hJ E
  obtain ⟨p,hp⟩ := diagonal_vertices D
  let e : V → QuotAlg J := fun i => quotientVertexElem J (p.symm i)
  let f : V → QuotAlg J := fun i => E (quotientVertexElem I i)
  have he (i : V) : e i * e i = e i := by simp [e, quotientVertexElem_mul]
  have hf (i : V) : f i * f i = f i := by simp [f, ← map_mul, quotientVertexElem_mul]
  have hoe (i j : V) (h : i ≠ j) : e i * e j = 0 := by
    simp [e, quotientVertexElem_mul, h]
  have hof (i j : V) (h : i ≠ j) : f i * f j = 0 := by
    simp [f, ← map_mul, quotientVertexElem_mul, h]
  have hsum : ∑ i, e i = 1 := by
    dsimp only [e]
    rw [Equiv.sum_comp p.symm, quotientVertexElem_sum]
  have hmod (i : V) : f i - e i ∈ intrinsicIdeal J hJ := by
    change f i - e i ∈ TwoSidedIdeal.ker (quotientVertex J hJ)
    rw [TwoSidedIdeal.mem_ker, map_sub, sub_eq_zero]
    change quotientVertex J hJ (E (quotientVertexElem I i)) =
      quotientVertex J hJ (quotientVertexElem J (p.symm i))
    rw [← hD, quotientVertex_quotientVertexElem, quotientVertex_quotientVertexElem]
    funext j
    rw [hp, coord_apply]
    by_cases he : p j = i
    · have he' : j = p.symm i := p.injective (he.trans (p.apply_symm_apply i).symm)
      simp [he,he']
    · have he' : j ≠ p.symm i := fun hh => he (by rw [hh, p.apply_symm_apply])
      simp [he,he']
  obtain ⟨u,hu,hu'⟩ := nil_ideal_conjugacy (intrinsicIdeal J hJ)
    (fun x hx => (intrinsicIdeal_mem J hJ x).1 hx) e f he hf hoe hof hsum hmod
  exact ⟨p.symm,u,hu'⟩

/-- The concrete layered quiver has eight middle vertices. Edges are
exactly the adjacent-layer pairs, with one edge per pair. -/
abbrev BranchV := Option (Option (Fin 8))

def source : BranchV := none
def sink : BranchV := some none
def middle (i : Fin 8) : BranchV := some (some i)

def height : BranchV → ℕ
  | none => 0
  | some none => 2
  | some (some _) => 1

local instance : Quiver BranchV := ⟨fun u v => PLift (height v = height u + 1)⟩

lemma path_length_height {u v : BranchV} (p : Quiver.Path u v) :
    p.length + height u = height v := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Quiver.Path.length_cons]
    have he := e.down
    omega

private lemma height_le_two (v : BranchV) : height v ≤ 2 := by
  rcases v with _ | (_ | _) <;> simp [height]

def branchPath (i : Fin 8) : Quiver.Path source sink :=
  (Quiver.Hom.toPath (PLift.up (show height (middle i) = height source + 1 from rfl) :
      source ⟶ middle i)).cons
    (PLift.up (show height sink = height (middle i) + 1 from rfl) : middle i ⟶ sink)

private lemma branchPath_injective : Function.Injective branchPath := by
  intro i j h
  unfold branchPath at h
  rw [Quiver.Path.cons.injEq] at h
  exact Option.some.inj (Option.some.inj h.1)

def branchEmbed : Fin 8 ↪ P BranchV where
  toFun i := ⟨source,sink,branchPath i⟩
  inj' := by
    intro i j h
    exact branchPath_injective (by injection h with _ h; injection h)

def rows : Fin 6 → Fin 8 → ℚ :=
  ![![-1,-1,1,0,0,0,0,0],
    ![-1,-1,0,1,-1,-1,-1,-1],
    ![0,-1,0,0,1,0,0,0],
    ![0,-1,0,0,0,1,0,0],
    ![0,-1,0,0,0,0,1,0],
    ![0,-1,0,0,0,0,0,1]]

noncomputable def sourceRel (i : Fin 6) : PathAlgebra ℚ BranchV :=
  Finsupp.embDomain branchEmbed (Finsupp.equivFunOnFinite.symm (rows i))

noncomputable def sourceIdeal : TwoSidedIdeal (PathAlgebra ℚ BranchV) :=
  TwoSidedIdeal.span (Set.range sourceRel)

private lemma sourceRel_high (i : Fin 6) : High 2 (sourceRel i) := by
  classical
  intro p hp
  by_cases h : p ∈ Set.range branchEmbed
  · obtain ⟨j, rfl⟩ := h
    change 2 < 2 at hp
    omega
  · change ¬ ∃ a, branchEmbed a = p at h
    rw [sourceRel, Finsupp.embDomain_apply, dif_neg h] <;> simp

lemma sourceIdeal_admissible : IsAdmissible sourceIdeal := by
  refine ⟨3,by decide, ?_, ?_⟩
  · intro r hr
    have hf := high_idealPow 3 r hr
    have hz : r = 0 := by
      ext p
      rcases p with ⟨u,v,p⟩
      have hp := path_length_height p
      have hv := height_le_two v
      exact hf _ (by change p.length < 3; omega)
    rw [hz]
    exact sourceIdeal.zero_mem
  · apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (idealPow_eq_high 2 _).2 (sourceRel_high i)

lemma sourceIdeal_signedUnit : HasCoeffIn01Neg1 sourceIdeal := by
  classical
  refine ⟨Set.range sourceRel, rfl, ?_⟩
  rintro _ ⟨i,rfl⟩ p
  by_cases h : p ∈ Set.range branchEmbed
  · obtain ⟨j,rfl⟩ := h
    rw [sourceRel, Finsupp.embDomain_apply_self]
    change rows i j ∈ ({-1, 0, 1} : Set ℚ)
    fin_cases i <;> fin_cases j <;> norm_num [rows, Fin.reduceFinMk]
  · change ¬ ∃ a, branchEmbed a = p at h
    rw [sourceRel, Finsupp.embDomain_apply, dif_neg h] <;> simp

def retained : Finset BranchV :=
  insert source (insert sink (Finset.univ.image (fun i : Fin 4 => middle (Fin.castLE (by decide) i))))

noncomputable def cornerIdempotent : QuotAlg sourceIdeal :=
  sourceIdeal.ringCon.mk' (∑ u ∈ retained, vertexElem u)

lemma concrete_corner_basic : IsBasicIdempotent (QuotAlg sourceIdeal) cornerIdempotent :=
  vertex_sum_basic sourceIdeal sourceIdeal_admissible retained ⟨source, Finset.mem_insert_self _ _⟩

noncomputable def branchBasis (i : Fin 8) : PathAlgebra ℚ BranchV :=
  Finsupp.single (branchEmbed i) 1

private lemma sourceRel_eq_sum (i : Fin 6) :
    sourceRel i = ∑ j : Fin 8, rows i j • branchBasis j := by
  classical
  ext p
  by_cases h : p ∈ Set.range branchEmbed
  · obtain ⟨k, rfl⟩ := h
    rw [sourceRel, Finsupp.embDomain_apply_self]
    change rows i k = _
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, branchBasis, Finsupp.single_apply,
      branchEmbed.injective.eq_iff]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk; simp [hjk]
    · simp
  · change ¬ ∃ a, branchEmbed a = p at h
    rw [sourceRel, Finsupp.embDomain_apply, dif_neg h]
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, branchBasis]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finsupp.single_eq_of_ne (fun he => h ⟨j,he.symm⟩), smul_zero]

private lemma sourceRel_zero_formula :
    sourceRel 0 = branchBasis 2 - branchBasis 0 - branchBasis 1 := by
  rw [sourceRel_eq_sum]
  simp [Fin.sum_univ_succ, rows]
  abel

private lemma sourceRel_one_formula :
    sourceRel 1 = branchBasis 3 - branchBasis 0 - branchBasis 1 -
      branchBasis 4 - branchBasis 5 - branchBasis 6 - branchBasis 7 := by
  rw [sourceRel_eq_sum]
  simp [Fin.sum_univ_succ, rows]
  abel

private lemma sourceRel_duplicate (j : Fin 4) :
    sourceRel ⟨j.val + 2, by omega⟩ = branchBasis ⟨j.val + 4, by omega⟩ - branchBasis 1 := by
  fin_cases j
  · change sourceRel 2 = branchBasis 4 - branchBasis 1
    rw [sourceRel_eq_sum]
    simp [Fin.sum_univ_succ, rows]
    abel
  · change sourceRel 3 = branchBasis 5 - branchBasis 1
    rw [sourceRel_eq_sum]
    simp [Fin.sum_univ_succ, rows]
    abel
  · change sourceRel 4 = branchBasis 6 - branchBasis 1
    rw [sourceRel_eq_sum]
    simp [Fin.sum_univ_succ, rows]
    abel
  · change sourceRel 5 = branchBasis 7 - branchBasis 1
    rw [sourceRel_eq_sum]
    simp [Fin.sum_univ_succ, rows]
    abel

noncomputable def productPath (i : Fin 8) : QuotAlg sourceIdeal :=
  sourceIdeal.ringCon.mk' (branchBasis i)

private lemma relation_zero (i : Fin 6) :
    sourceIdeal.ringCon.mk' (sourceRel i) = 0 :=
  (mk_eq_zero_iff sourceIdeal _).2 (TwoSidedIdeal.subset_span ⟨i,rfl⟩)

lemma productPath_two :
    productPath 2 = productPath 0 + productPath 1 := by
  have h := relation_zero 0
  rw [sourceRel_zero_formula, map_sub, map_sub] at h
  have h' : productPath 2 - productPath 0 - productPath 1 = 0 := h
  have h'' : productPath 2 - (productPath 0 + productPath 1) = 0 := by
    simpa only [sub_sub] using h'
  exact sub_eq_zero.mp h''

lemma productPath_duplicate (j : Fin 4) :
    productPath ⟨j.val + 4, by omega⟩ = productPath 1 := by
  have h := relation_zero ⟨j.val+2, by omega⟩
  rw [sourceRel_duplicate, map_sub] at h
  exact sub_eq_zero.mp h

lemma productPath_three :
    productPath 3 = productPath 0 + (5 : ℕ) • productPath 1 := by
  have h := relation_zero 1
  rw [sourceRel_one_formula, map_sub, map_sub, map_sub, map_sub, map_sub, map_sub] at h
  have h' : productPath 3 - productPath 0 - productPath 1 -
      productPath 4 - productPath 5 - productPath 6 - productPath 7 = 0 := h
  have h₄ : productPath 4 = productPath 1 := productPath_duplicate 0
  have h₅ : productPath 5 = productPath 1 := productPath_duplicate 1
  have h₆ : productPath 6 = productPath 1 := productPath_duplicate 2
  have h₇ : productPath 7 = productPath 1 := productPath_duplicate 3
  rw [h₄, h₅, h₆, h₇] at h'
  apply sub_eq_zero.mp
  rw [← h']
  abel

private lemma branch_coefficient_rel (i : Fin 6) (j : Fin 8) :
    sourceRel i (branchEmbed j) = rows i j := by
  rw [sourceRel, Finsupp.embDomain_apply_self]
  rfl

noncomputable def pathFunctional : PathAlgebra ℚ BranchV →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun r := ![r (branchEmbed 0) + r (branchEmbed 2) + r (branchEmbed 3),
      r (branchEmbed 1) + r (branchEmbed 2) + 5 * r (branchEmbed 3) +
        r (branchEmbed 4) + r (branchEmbed 5) + r (branchEmbed 6) + r (branchEmbed 7)]
  map_add' r s := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' a r := by
    funext i
    fin_cases i <;> simp [Finsupp.smul_apply] <;> ring

private lemma pathFunctional_sourceRel (i : Fin 6) : pathFunctional (sourceRel i) = 0 := by
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [pathFunctional, branch_coefficient_rel, rows, Fin.reduceFinMk] <;> decide +kernel

private lemma pathFunctional_cut (r : PathAlgebra ℚ BranchV) :
    pathFunctional (cut 2 source sink r) = pathFunctional r := by
  classical
  have h (i : Fin 8) : cut 2 source sink r (branchEmbed i) = r (branchEmbed i) := by
    change r.filter (fun p => len p = 2 ∧ p.1 = source ∧ p.2.1 = sink) (branchEmbed i) = _
    rw [Finsupp.filter_apply, if_pos (show len (branchEmbed i) = 2 ∧
      (branchEmbed i).1 = source ∧ (branchEmbed i).2.1 = sink from ⟨rfl,rfl,rfl⟩)]
  funext j
  fin_cases j <;> simp [pathFunctional, h]

private lemma pathFunctional_killsIdeal (r : PathAlgebra ℚ BranchV) (hr : r ∈ sourceIdeal) :
    pathFunctional r = 0 := by
  have hker : Submodule.span ℚ (cut 2 source sink '' Set.range sourceRel) ≤ pathFunctional.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact LinearMap.mem_ker.mpr ((pathFunctional_cut _).trans (pathFunctional_sourceRel i))
  have hcut := (span_cut_mem 2 source sink (Set.range sourceRel)
      (by rintro _ ⟨i,rfl⟩; exact sourceRel_high i) r hr).2
  exact (pathFunctional_cut r).symm.trans (LinearMap.mem_ker.mp (hker hcut))

private lemma branch_coefficient_basis (i j : Fin 8) :
    branchBasis i (branchEmbed j) = if i = j then 1 else 0 := by
  classical
  simp [branchBasis, Finsupp.single_apply, branchEmbed.injective.eq_iff]

private lemma pathFunctional_basis0 : pathFunctional (branchBasis 0) = ![1,0] := by
  funext i
  fin_cases i <;> norm_num [pathFunctional, branch_coefficient_basis, Fin.reduceFinMk] <;> decide +kernel

private lemma pathFunctional_basis1 : pathFunctional (branchBasis 1) = ![0,1] := by
  funext i
  fin_cases i <;> norm_num [pathFunctional, branch_coefficient_basis, Fin.reduceFinMk] <;> decide +kernel

noncomputable def sourceMk : PathAlgebra ℚ BranchV →ₐ[ℚ] QuotAlg sourceIdeal :=
  { toRingHom := sourceIdeal.ringCon.mk'
    commutes' _ := rfl }

/-- The two axes of the explicit branch product survive independently in
the exact quotient, not just in a proposed relation matrix. -/
lemma productPath_axis_independent (a b : ℚ)
    (h : a • productPath 0 + b • productPath 1 = 0) : a = 0 ∧ b = 0 := by
  let r := a • branchBasis 0 + b • branchBasis 1
  have hz : sourceIdeal.ringCon.mk' r = 0 := by
    have hsmul (q : ℚ) (s : PathAlgebra ℚ BranchV) :
        sourceIdeal.ringCon.mk' (q • s) = q • sourceIdeal.ringCon.mk' s := rfl
    dsimp only [r]
    rw [map_add, hsmul, hsmul]
    exact h
  have hr := pathFunctional_killsIdeal r ((mk_eq_zero_iff _ _).1 hz)
  have hp : a • (![1,0] : Fin 2 → ℚ) + b • (![0,1] : Fin 2 → ℚ) = 0 := by
    simpa only [r, map_add, map_smul, pathFunctional_basis0, pathFunctional_basis1] using hr
  have ha := congrFun hp 0
  have hb := congrFun hp 1
  simpa using And.intro ha hb

private lemma vertex_left_basis (u : V) (p : P V) (c : K) :
    vertexElem u * Finsupp.single p c =
      if u = p.1 then Finsupp.single p c else 0 := by
  classical
  rcases p with ⟨a,b,p⟩
  unfold vertexElem vertex
  by_cases h : u = a
  · subst a
    rw [single_mul_single, one_mul, if_pos rfl, Quiver.Path.nil_comp]
  · rw [single_mul_single_mismatch _ _ _ _ _ _ _ _ h, if_neg h]

private lemma basis_right_vertex (u : V) (p : P V) (c : K) :
    Finsupp.single p c * vertexElem u =
      if p.2.1 = u then Finsupp.single p c else 0 := by
  classical
  rcases p with ⟨a,b,p⟩
  unfold vertexElem vertex
  by_cases h : b = u
  · subst u
    rw [single_mul_single, mul_one, if_pos rfl, Quiver.Path.comp_nil]
  · rw [single_mul_single_mismatch _ _ _ _ _ _ _ _ h, if_neg h]

private lemma vertex_set_sandwich (S : Finset V) (p : P V) (c : K)
    (h₁ : p.1 ∈ S) (h₂ : p.2.1 ∈ S) :
    (∑ u ∈ S, vertexElem u) * Finsupp.single p c * (∑ u ∈ S, vertexElem u) =
      Finsupp.single p c := by
  classical
  rw [Finset.sum_mul]
  simp only [vertex_left_basis]
  rw [Finset.sum_eq_single p.1]
  · rw [if_pos rfl, Finset.mul_sum]
    simp only [basis_right_vertex]
    rw [Finset.sum_eq_single p.2.1]
    · rw [if_pos rfl]
    · intro b hb hnb; simp [Ne.symm hnb]
    · exact fun h => (h h₂).elim
  · intro b hb hnb; simp [hnb]
  · exact fun h => (h h₁).elim

private lemma vertex_set_sandwich_quotient
    (I : TwoSidedIdeal (PathAlgebra K V)) (S : Finset V) (p : P V) (c : K)
    (ha : p.1 ∈ S) (hb : p.2.1 ∈ S) :
    let e := I.ringCon.mk' (∑ u ∈ S, vertexElem u)
    let q := I.ringCon.mk' (Finsupp.single p c)
    e * q * e = q := by
  change I.ringCon.mk' (∑ u ∈ S, vertexElem u) * I.ringCon.mk' (Finsupp.single p c) *
    I.ringCon.mk' (∑ u ∈ S, vertexElem u) = I.ringCon.mk' (Finsupp.single p c)
  rw [← map_mul, ← map_mul, vertex_set_sandwich S p c ha hb]

lemma productPath_in_corner (i : Fin 8) :
    cornerIdempotent * productPath i * cornerIdempotent = productPath i := by
  exact vertex_set_sandwich_quotient sourceIdeal retained (branchEmbed i) 1
    (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

private def retainedBranch (i : Fin 4) : Fin 8 := Fin.castLE (by decide) i

private lemma retained_middle (i : Fin 4) : middle (retainedBranch i) ∈ retained := by
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))

lemma concrete_corner_branch_factorization (i : Fin 4) :
    ∃ a b : QuotAlg sourceIdeal,
      cornerIdempotent * a * cornerIdempotent = a ∧
      cornerIdempotent * b * cornerIdempotent = b ∧
      a*b = productPath (retainedBranch i) := by
  let j := retainedBranch i
  let f : source ⟶ middle j := PLift.up rfl
  let g : middle j ⟶ sink := PLift.up rfl
  let p : P BranchV := ⟨source,middle j,f.toPath⟩
  let q : P BranchV := ⟨middle j,sink,g.toPath⟩
  refine ⟨sourceIdeal.ringCon.mk' (Finsupp.single p 1),
          sourceIdeal.ringCon.mk' (Finsupp.single q 1), ?_, ?_, ?_⟩
  · exact vertex_set_sandwich_quotient sourceIdeal retained p 1
      (Finset.mem_insert_self _ _) (retained_middle i)
  · exact vertex_set_sandwich_quotient sourceIdeal retained q 1
      (retained_middle i) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  · exact quotient_product_of_arrows sourceIdeal source (middle j) sink f g

private lemma corner_pos_pow_val {R : Type} [Ring R] {e : R} {he : e * e = e}
    (x : CornerAlg R e he) (n : ℕ) : (x ^ (n+1)).1 = x.1 ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change (x ^ (n+1)).1 * x.1 = _
    rw [ih]
    exact (pow_succ _ _).symm

lemma corner_nilpotent_iff {R : Type} [Ring R] {e : R} {he : e * e = e}
    (x : CornerAlg R e he) : IsNilpotent x ↔ IsNilpotent x.1 := by
  constructor
  · rintro ⟨n, h⟩
    have hs : x ^ (n+1) = 0 := by rw [pow_succ, h, zero_mul]
    exact ⟨n+1, (corner_pos_pow_val x n).symm.trans (congrArg Subtype.val hs)⟩
  · rintro ⟨n,h⟩
    have hs : x.1 ^ (n+1) = 0 := by rw [pow_succ,h,zero_mul]
    exact ⟨n+1,Subtype.ext ((corner_pos_pow_val x n).trans hs)⟩

noncomputable def vertexSetElem (I : TwoSidedIdeal (PathAlgebra K V)) (S : Finset V) :
    QuotAlg I := I.ringCon.mk' (∑ u ∈ S, vertexElem u)

lemma vertexSetElem_idempotent (I : TwoSidedIdeal (PathAlgebra K V)) (S : Finset V) :
    vertexSetElem I S * vertexSetElem I S = vertexSetElem I S := by
  unfold vertexSetElem
  rw [← map_mul, vertex_sum_idempotent]

private lemma quotientVertex_vertexSetElem (I : TwoSidedIdeal (PathAlgebra K V))
    (hI : IsAdmissible I) (S : Finset V) (u : V) :
    quotientVertex I hI (vertexSetElem I S) u = if u ∈ S then 1 else 0 := by
  classical
  change (∑ v ∈ S, Finsupp.single (vertex v) (1 : K)) (vertex u) = _
  simp [Finsupp.finsetSum_apply, single_nil_coe]

abbrev VertexCorner (I : TwoSidedIdeal (PathAlgebra K V)) (S : Finset V) :=
  CornerAlg (QuotAlg I) (vertexSetElem I S) (vertexSetElem_idempotent I S)

noncomputable def cornerDiagonal (I : TwoSidedIdeal (PathAlgebra K V))
    (hI : IsAdmissible I) (S : Finset V) : VertexCorner I S →+* (({ u : V // u ∈ S }) → K) where
  toFun r u := quotientVertex I hI r.1 u.1
  map_one' := by
    funext u
    change quotientVertex I hI (vertexSetElem I S) u = 1
    rw [quotientVertex_vertexSetElem I hI S u, if_pos u.2]
  map_zero' := by
    funext u
    change quotientVertex I hI 0 u = 0
    rw [map_zero]; rfl
  map_add' r s := by
    funext u
    change quotientVertex I hI (r.1+s.1) u = _
    rw [map_add]; rfl
  map_mul' r s := by
    funext u
    change quotientVertex I hI (r.1*s.1) u = _
    rw [map_mul]; rfl

lemma cornerDiagonal_surj (I : TwoSidedIdeal (PathAlgebra K V))
    (hI : IsAdmissible I) (S : Finset V) :
    Function.Surjective (cornerDiagonal I hI S) := by
  classical
  intro x
  let a (i : { u : V // u ∈ S }) : VertexCorner I S :=
    ⟨I.ringCon.mk' (Finsupp.single (vertex i.1) (x i)),
      vertex_set_sandwich_quotient I S (vertex i.1) (x i) i.2 i.2⟩
  refine ⟨∑ i, a i, ?_⟩
  funext u
  rw [map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single u]
  · change Finsupp.single (vertex u.1) (x u) (vertex u.1) = x u
    simp
  · intro v hv hne
    change Finsupp.single (vertex v.1) (x v) (vertex u.1) = 0
    rw [single_nil_coe, if_neg (fun he => hne (Subtype.ext he))]
  · intro hu
    exact (hu (Finset.mem_univ u)).elim

lemma cornerDiagonal_zero_iff_nilpotent (I : TwoSidedIdeal (PathAlgebra K V))
    (hI : IsAdmissible I) (S : Finset V) (x : VertexCorner I S) :
    cornerDiagonal I hI S x = 0 ↔ IsNilpotent x := by
  rw [corner_nilpotent_iff, ← quotient_vertex_zero_iff_nilpotent I hI]
  constructor
  · intro hx
    funext u
    by_cases hu : u ∈ S
    · exact congrFun hx ⟨u,hu⟩
    · have h := congrFun (congrArg (quotientVertex I hI) x.2) u
      rw [map_mul, map_mul] at h
      change quotientVertex I hI (vertexSetElem I S) u * quotientVertex I hI x.1 u *
        quotientVertex I hI (vertexSetElem I S) u = quotientVertex I hI x.1 u at h
      rw [quotientVertex_vertexSetElem I hI S u, if_neg hu, zero_mul, zero_mul] at h
      exact h.symm
  · intro hx
    exact funext (fun u => congrFun hx u)

/-- The arrow ideal of any admissible quotient is intrinsically the set of
nilpotent elements. The same quotient map proves every nonzero idempotent
satisfies the original basic-idempotent condition. The length filtration and
unit-coefficient quadratic relation spans are checked above. -/
lemma v4Verified : ∀ (I : TwoSidedIdeal (PathAlgebra K V)), ∀ hI : IsAdmissible I,
    (∀ n r, r ∈ idealPow (arrowIdeal K V) n ↔ High n r) ∧
    Function.Surjective (quotientVertex I hI) ∧
    (∀ r : QuotAlg I,
      IsNilpotent r ↔ r ∈ I.ringCon.mk' '' (arrowIdeal K V : Set (PathAlgebra K V))) ∧
    (∀ n, I.ringCon.mk' '' (idealPow (arrowIdeal K V) n : Set _) =
      (ringIdealPower (intrinsicIdeal I hI) n : Set _)) ∧
    (∀ e : QuotAlg I, e * e = e → e ≠ 0 → IsBasicIdempotent (QuotAlg I) e) ∧
    (∀ u v (x : QuotAlg I), x ∈ intrinsicIdeal I hI → ∃! z : (u ⟶ v) →₀ K,
      quotientVertexElem I u * x * quotientVertexElem I v -
        I.ringCon.mk' (Finsupp.embDomain (arrowEmbed u v) z) ∈
          ringIdealPower (intrinsicIdeal I hI) 2) ∧
    IsAdmissible sourceIdeal ∧ HasCoeffIn01Neg1 sourceIdeal ∧
    IsBasicIdempotent (QuotAlg sourceIdeal) cornerIdempotent ∧
    productPath 2 = productPath 0 + productPath 1 ∧
    productPath 3 = productPath 0 + (5 : ℕ) • productPath 1 ∧
    (∀ a b : ℚ, a • productPath 0 + b • productPath 1 = 0 → a = 0 ∧ b = 0) := by
  intro I hI
  exact ⟨idealPow_eq_high, quotientVertex_surj I hI, nilpotent_iff_arrow_image I hI,
    intrinsicIdeal_power_image I hI,
    basic_of_commutative_nil_quotient _ (fun r => (quotient_vertex_zero_iff_nilpotent I hI r).1),
    intrinsic_arrow_cut_existsUnique I hI, sourceIdeal_admissible, sourceIdeal_signedUnit, concrete_corner_basic, productPath_two, productPath_three, productPath_axis_independent⟩

section Grades
variable (k : Type) [Field k]
variable {R S : Type*} [Ring R] [Ring S] [Algebra k R] [Algebra k S]

/-- Scalar closure of a two-sided ideal in an algebra. -/
def idealAsSubmodule (N : TwoSidedIdeal R) : Submodule k R where
  carrier := N
  zero_mem' := N.zero_mem
  add_mem' := N.add_mem
  smul_mem' c x hx := by
    rw [Algebra.smul_def]
    exact N.mul_mem_left _ _ hx

abbrev RadicalGrade (N : TwoSidedIdeal R) :=
  R ⧸ idealAsSubmodule k (ringIdealPower N 2)

/-- The first radical grade at a fixed pair of vertices. -/
def radicalGradeCut (N : TwoSidedIdeal R) (a b : R) :
    Submodule k (RadicalGrade k N) :=
  LinearMap.range ((idealAsSubmodule k (ringIdealPower N 2)).mkQ.comp
    ((LinearMap.mulLeftRight k (a,b)).comp (idealAsSubmodule k N).subtype))

lemma mem_radicalGradeCut (N : TwoSidedIdeal R) (a b : R) (y : RadicalGrade k N) :
    y ∈ radicalGradeCut k N a b ↔
      ∃ x ∈ N, Submodule.Quotient.mk (a*x*b) = y := by
  constructor
  · rintro ⟨⟨x,hx⟩,h⟩
    exact ⟨x,hx,h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨⟨x,hx⟩,h⟩

private lemma map_ringIdealPower_mem
    (N : TwoSidedIdeal R) (M : TwoSidedIdeal S) (E : R ≃ₐ[k] S)
    (h : ∀ x, x ∈ N ↔ E x ∈ M) (n : ℕ) (x : R) :
    x ∈ ringIdealPower N n ↔ E x ∈ ringIdealPower M n := by
  have he : E.toRingEquiv.toRingHom '' (N : Set R) = (M : Set S) := by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (h a).1 ha
    · intro hy
      exact ⟨E.symm y, (h (E.symm y)).2 (by simpa using hy), E.apply_symm_apply y⟩
  have hh := image_ringIdealPower E.toRingEquiv.toRingHom E.surjective N M he n
  constructor
  · intro hx
    have hi : E x ∈ E.toRingEquiv.toRingHom '' (ringIdealPower N n : Set R) := ⟨x,hx,rfl⟩
    rw [hh] at hi
    exact hi
  · intro hx
    have hi : E x ∈ (ringIdealPower M n : Set S) := hx
    rw [← hh] at hi
    obtain ⟨a,ha,heq⟩ := hi
    have heq' : E a = E x := heq
    rwa [E.injective heq'] at ha

/-- Algebra equivalences preserving the two-sided ideal induce linear
equivalences on the quotient by its square. -/
noncomputable def radicalGradeEquiv
    (N : TwoSidedIdeal R) (M : TwoSidedIdeal S) (E : R ≃ₐ[k] S)
    (h : ∀ x, x ∈ N ↔ E x ∈ M) :
    RadicalGrade k N ≃ₗ[k] RadicalGrade k M := by
  let p := idealAsSubmodule k (ringIdealPower N 2)
  let q := idealAsSubmodule k (ringIdealPower M 2)
  have h₁ : p ≤ q.comap E.toLinearMap :=
    fun x hx => (map_ringIdealPower_mem k N M E h 2 x).1 hx
  have h₂ : q ≤ p.comap E.symm.toLinearMap := by
    intro y hy
    change y ∈ ringIdealPower M 2 at hy
    exact (map_ringIdealPower_mem k N M E h 2 (E.symm y)).2 (by simpa using hy)
  let f := p.mapQ q E.toLinearMap h₁
  let g := q.mapQ p E.symm.toLinearMap h₂
  refine { f with invFun := g, left_inv := ?_, right_inv := ?_ }
  · intro x
    obtain ⟨a,rfl⟩ := p.mkQ_surjective x
    change Submodule.Quotient.mk (E.symm (E a)) = Submodule.Quotient.mk a
    rw [E.symm_apply_apply]
  · intro y
    obtain ⟨b,rfl⟩ := q.mkQ_surjective y
    change Submodule.Quotient.mk (E (E.symm b)) = Submodule.Quotient.mk b
    rw [E.apply_symm_apply]

lemma radicalGradeEquiv_mk
    (N : TwoSidedIdeal R) (M : TwoSidedIdeal S) (E : R ≃ₐ[k] S)
    (h : ∀ x, x ∈ N ↔ E x ∈ M) (x : R) :
    radicalGradeEquiv k N M E h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (E x) := rfl

/-- First radical grade cuts are invariant under algebra equivalences
carrying the labeled vertices and the radical along. -/
noncomputable def radicalGradeCutEquiv
    (N : TwoSidedIdeal R) (M : TwoSidedIdeal S) (E : R ≃ₐ[k] S)
    (h : ∀ x, x ∈ N ↔ E x ∈ M) (a b : R) :
    radicalGradeCut k N a b ≃ₗ[k] radicalGradeCut k M (E a) (E b) := by
  let F := radicalGradeEquiv k N M E h
  have H : (radicalGradeCut k N a b).map F.toLinearMap =
      radicalGradeCut k M (E a) (E b) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨r,hr,rfl⟩ := (mem_radicalGradeCut k N a b x).1 hx
      refine (mem_radicalGradeCut k M (E a) (E b) _).2 ⟨E r,(h r).1 hr,?_⟩
      change Submodule.Quotient.mk (E a * E r * E b) =
        radicalGradeEquiv k N M E h (Submodule.Quotient.mk (a*r*b))
      rw [radicalGradeEquiv_mk, map_mul, map_mul]
    · intro hy
      obtain ⟨r,hr,rfl⟩ := (mem_radicalGradeCut k M (E a) (E b) y).1 hy
      refine ⟨Submodule.Quotient.mk (a*E.symm r*b), ?_, ?_⟩
      · exact (mem_radicalGradeCut k N a b _).2
          ⟨E.symm r,(h (E.symm r)).2 (by simpa using hr),rfl⟩
      · change radicalGradeEquiv k N M E h (Submodule.Quotient.mk (a*E.symm r*b)) =
          Submodule.Quotient.mk (E a * r * E b)
        rw [radicalGradeEquiv_mk,map_mul,map_mul,E.apply_symm_apply]
  exact (F.submoduleMap (radicalGradeCut k N a b)).trans (LinearEquiv.ofEq _ _ H)

end Grades

noncomputable def mkQuotAlg (I : TwoSidedIdeal (PathAlgebra K V)) :
    PathAlgebra K V →ₐ[K] QuotAlg I :=
  { toRingHom := I.ringCon.mk'
    commutes' _ := rfl }

noncomputable def arrowGradeLinear
    (I : TwoSidedIdeal (PathAlgebra K V)) (hI : IsAdmissible I) (u v : V) :
    ((u ⟶ v) →₀ K) →ₗ[K] RadicalGrade K (intrinsicIdeal I hI) :=
  (idealAsSubmodule K (ringIdealPower (intrinsicIdeal I hI) 2)).mkQ.comp
    ((mkQuotAlg I).toLinearMap.comp (Finsupp.lmapDomain K K (arrowEmbed u v)))

lemma arrowGradeLinear_apply
    (I : TwoSidedIdeal (PathAlgebra K V)) (hI : IsAdmissible I) (u v : V)
    (a : (u ⟶ v) →₀ K) :
    arrowGradeLinear I hI u v a =
      Submodule.Quotient.mk (I.ringCon.mk' (Finsupp.embDomain (arrowEmbed u v) a)) := by
  change Submodule.Quotient.mk (I.ringCon.mk' (Finsupp.mapDomain (arrowEmbed u v) a)) = _
  rw [← Finsupp.embDomain_eq_mapDomain]

private lemma arrow_emb_sandwich (u v : V) (a : (u ⟶ v) →₀ K) :
    vertexElem u * Finsupp.embDomain (arrowEmbed u v) a * vertexElem v =
      Finsupp.embDomain (arrowEmbed u v) a := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [Finsupp.embDomain_add, mul_add, add_mul, ha, hb]
  | single p c =>
    rw [Finsupp.embDomain_single]
    change vertexElem u * Finsupp.single (⟨u,v,p.toPath⟩ : P V) c * vertexElem v =
      Finsupp.single (⟨u,v,p.toPath⟩ : P V) c
    rw [vertex_left_basis, if_pos rfl, basis_right_vertex, if_pos rfl]

lemma arrowGradeLinear_range
    (I : TwoSidedIdeal (PathAlgebra K V)) (hI : IsAdmissible I) (u v : V) :
    LinearMap.range (arrowGradeLinear I hI u v) =
      radicalGradeCut K (intrinsicIdeal I hI) (quotientVertexElem I u) (quotientVertexElem I v) := by
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    rw [arrowGradeLinear_apply]
    apply (mem_radicalGradeCut K (intrinsicIdeal I hI) _ _ _).2
    let r := Finsupp.embDomain (arrowEmbed u v) a
    let x := I.ringCon.mk' r
    have hr : r ∈ arrowIdeal K V := by
      rw [arrow_eq_idealPow_one]
      exact (idealPow_eq_high 1 r).2 (arrow_high u v a)
    have hx : x ∈ intrinsicIdeal I hI :=
      (intrinsicIdeal_mem I hI x).2 ((nilpotent_iff_arrow_image I hI x).2 ⟨r,hr,rfl⟩)
    refine ⟨x,hx,?_⟩
    have he : quotientVertexElem I u * x * quotientVertexElem I v = x := by
      change I.ringCon.mk' (vertexElem u) * I.ringCon.mk' r * I.ringCon.mk' (vertexElem v) =
        I.ringCon.mk' r
      rw [← map_mul, ← map_mul, arrow_emb_sandwich]
    rw [he]
  · intro hy
    obtain ⟨x,hx,rfl⟩ := (mem_radicalGradeCut K (intrinsicIdeal I hI) _ _ y).1 hy
    obtain ⟨z,hz,_⟩ := intrinsic_arrow_cut_existsUnique I hI u v x hx
    refine ⟨z,?_⟩
    rw [arrowGradeLinear_apply]
    exact ((Submodule.Quotient.eq _).mpr hz).symm

lemma arrowGradeLinear_injective
    (I : TwoSidedIdeal (PathAlgebra K V)) (hI : IsAdmissible I) (u v : V) :
    Function.Injective (arrowGradeLinear I hI u v) := by
  intro a b h
  rw [arrowGradeLinear_apply, arrowGradeLinear_apply] at h
  have h2 := (Submodule.Quotient.eq _).mp h
  have h1 := (same_arrows_iff_mod_radical_square I hI _ _
    (arrow_high u v a) (arrow_high u v b)).2 h2
  ext f
  have he : Finsupp.embDomain (arrowEmbed u v) a (arrowEmbed u v f) =
      Finsupp.embDomain (arrowEmbed u v) b (arrowEmbed u v f) := h1 u v f
  simpa only [Finsupp.embDomain_apply_self] using he

/-- The arrows between a specified pair form a basis of the corresponding
intrinsic first radical grade. -/
noncomputable def arrowCoeffEquiv
    (I : TwoSidedIdeal (PathAlgebra K V)) (hI : IsAdmissible I) (u v : V) :
    ((u ⟶ v) →₀ K) ≃ₗ[K]
      radicalGradeCut K (intrinsicIdeal I hI) (quotientVertexElem I u) (quotientVertexElem I v) :=
  (LinearEquiv.ofInjective _ (arrowGradeLinear_injective I hI u v)).trans
    (LinearEquiv.ofEq _ _ (arrowGradeLinear_range I hI u v))


section LabeledAlgebra
variable {k : Type} [Field k]
variable {R S : Type*} [Ring R] [Ring S] [Algebra k R] [Algebra k S]
variable {U T : Type} [Fintype U] [Fintype T] [DecidableEq U] [DecidableEq T]

private lemma diagonal_of_nil_equiv (φ : R →+* (U → k)) (ψ : S →+* (T → k))
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (nφ : ∀ x, φ x = 0 ↔ IsNilpotent x) (nψ : ∀ x, ψ x = 0 ↔ IsNilpotent x)
    (E : R ≃ₐ[k] S) :
    ∃ D : (U → k) ≃+* (T → k), ∀ x, D (φ x) = ψ (E x) := by
  let ψ' := ψ.comp E.toRingEquiv.toRingHom
  have hk : RingCon.ker φ = RingCon.ker ψ' := by
    ext x y
    change φ x = φ y ↔ ψ' x = ψ' y
    have H₁ : φ x = φ y ↔ φ (x-y) = 0 := by rw [map_sub, sub_eq_zero]
    have H₂ : ψ' x = ψ' y ↔ ψ' (x-y) = 0 := by rw [map_sub, sub_eq_zero]
    rw [H₁,H₂]
    change φ (x-y) = 0 ↔ ψ (E (x-y)) = 0
    rw [nφ,nψ]
    exact (nilpotent_ringEquiv E.toRingEquiv (x-y)).symm
  let Q := RingCon.quotientKerEquivOfSurjective φ hφ
  let f := (RingCon.ker φ).lift ψ' hk.le
  let F := RingEquiv.ofBijective f (RingCon.lift_bijective_iff.mpr
      ⟨hk,hψ.comp E.surjective⟩)
  refine ⟨Q.symm.trans F,fun x => ?_⟩
  have hx : φ x = Q ((RingCon.ker φ).mk' x) := rfl
  change F (Q.symm (φ x)) = ψ' x
  rw [hx,RingEquiv.symm_apply_apply]
  rfl

/-- Conjugation by a unit is a (k)-algebra automorphism. -/
noncomputable def unitConj (u : Sˣ) : S ≃ₐ[k] S := by
  let E := (u.mulLeftLinearEquiv k S).trans (u⁻¹.mulRightLinearEquiv k)
  refine AlgEquiv.ofLinearEquiv E ?_ ?_
  · change (u : S) * 1 * (↑u⁻¹ : S) = 1
    simp
  · intro x y
    change (u : S) * (x*y) * (↑u⁻¹ : S) =
      ((u : S)*x*(↑u⁻¹ : S))*((u : S)*y*(↑u⁻¹ : S))
    calc
      _ = (((u : S)*x)*((↑u⁻¹ : S)*u))*y*(↑u⁻¹ : S) := by simp [mul_assoc]
      _ = _ := by simp only [mul_assoc]

private lemma unitConj_apply (u : Sˣ) (x : S) :
    unitConj (k := k) u x = (u : S) * x * (↑u⁻¹ : S) := rfl

/-- Complete orthogonal vertex families over split diagonal quotients can
be matched by modifying an algebra equivalence by one inner conjugation. -/
lemma match_labeled_vertices
    (φ : R →+* (U → k)) (ψ : S →+* (T → k))
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (nφ : ∀ x, φ x = 0 ↔ IsNilpotent x) (nψ : ∀ x, ψ x = 0 ↔ IsNilpotent x)
    (a : U → R) (b : T → S)
    (ha : ∀ i j, a i * a j = if i = j then a i else 0)
    (hb : ∀ i j, b i * b j = if i = j then b i else 0)
    (hbs : ∑ i, b i = 1)
    (hav : ∀ i, φ (a i) = coord i)
    (hbv : ∀ i, ψ (b i) = coord i)
    (E : R ≃ₐ[k] S) :
    ∃ (p : U ≃ T) (E' : R ≃ₐ[k] S), ∀ i, E' (a i) = b (p i) := by
  classical
  obtain ⟨D,hD⟩ := diagonal_of_nil_equiv φ ψ hφ hψ nφ nψ E
  obtain ⟨p,hp⟩ := diagonal_vertices D
  let e : U → S := fun i => b (p.symm i)
  let f : U → S := fun i => E (a i)
  have he (i : U) : e i * e i = e i := by simp [e,hb]
  have hf (i : U) : f i * f i = f i := by simp [f,← map_mul,ha]
  have heo (i j : U) (h : i ≠ j) : e i * e j = 0 := by simp [e,hb,h]
  have hfo (i j : U) (h : i ≠ j) : f i * f j = 0 := by simp [f,← map_mul,ha,h]
  have hsum : ∑ i, e i = 1 := by
    dsimp only [e]
    rw [Equiv.sum_comp p.symm,hbs]
  have hmod (i : U) : f i - e i ∈ TwoSidedIdeal.ker ψ := by
    rw [TwoSidedIdeal.mem_ker,map_sub,sub_eq_zero]
    change ψ (E (a i)) = ψ (b (p.symm i))
    rw [← hD,hav,hbv]
    funext j
    rw [hp,coord_apply]
    by_cases h : p j = i
    · have h' : j = p.symm i := p.injective (h.trans (p.apply_symm_apply i).symm)
      simp [h,h']
    · have h' : j ≠ p.symm i := fun hh => h (by rw [hh,p.apply_symm_apply])
      simp [h,h']
  obtain ⟨u,_,hu⟩ := nil_ideal_conjugacy (TwoSidedIdeal.ker ψ)
    (fun x h => (nψ x).1 ((TwoSidedIdeal.mem_ker ψ).1 h)) e f he hf heo hfo hsum hmod
  refine ⟨p.symm,E.trans (unitConj (k := k) u⁻¹),fun i => ?_⟩
  change unitConj (k := k) u⁻¹ (f i) = e i
  rw [hu i,unitConj_apply,inv_inv]
  simp [← mul_assoc]

end LabeledAlgebra

abbrev ConcreteCorner := VertexCorner sourceIdeal retained
abbrev RetainedVertex := {u : BranchV // u ∈ retained}

def cornerSource : RetainedVertex := ⟨source, Finset.mem_insert_self _ _⟩
def cornerSink : RetainedVertex := ⟨sink, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
def cornerMiddle (i : Fin 4) : RetainedVertex := ⟨middle (retainedBranch i), retained_middle i⟩

lemma retained_cases (u : RetainedVertex) :
    u = cornerSource ∨ u = cornerSink ∨ ∃ i, u = cornerMiddle i := by
  have hu := u.2
  simp only [retained, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hu
  rcases hu with h|h|⟨i,h⟩
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr ⟨i,Subtype.ext h.symm⟩)

noncomputable def cornerV (u : RetainedVertex) : ConcreteCorner :=
  ⟨quotientVertexElem sourceIdeal u.1,
    vertex_set_sandwich_quotient sourceIdeal retained ⟨u.1,u.1,Quiver.Path.nil⟩ 1 u.2 u.2⟩

noncomputable def cornerArrow (u v : RetainedVertex) (a : u.1 ⟶ v.1) : ConcreteCorner :=
  ⟨sourceIdeal.ringCon.mk' (Finsupp.single ⟨u.1,v.1,a.toPath⟩ 1),
    vertex_set_sandwich_quotient sourceIdeal retained ⟨u.1,v.1,a.toPath⟩ 1 u.2 v.2⟩

noncomputable def cornerProduct (i : Fin 8) : ConcreteCorner :=
  ⟨productPath i, productPath_in_corner i⟩

noncomputable abbrev cornerIn : ConcreteCorner →ₙ+* QuotAlg sourceIdeal where
  toFun x := x.1
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma cornerIn_smul (c : ℚ) (x : ConcreteCorner) : cornerIn (c • x) = c • cornerIn x := by
  rw [Algebra.smul_def, map_mul]
  let e := vertexSetElem sourceIdeal retained
  have hx : e * cornerIn x = cornerIn x := by
    change e * x.1 = x.1
    calc
      e * x.1 = e * (e * x.1 * e) := by rw [x.2]
      _ = (e*e)*x.1*e := by simp only [mul_assoc]
      _ = x.1 := by rw [vertexSetElem_idempotent sourceIdeal retained, x.2]
  have hm : cornerIn (algebraMap ℚ ConcreteCorner c) = e * algebraMap ℚ (QuotAlg sourceIdeal) c := rfl
  rw [hm]
  let k := algebraMap ℚ (QuotAlg sourceIdeal) c
  change (e*k)*cornerIn x = c • cornerIn x
  calc
    (e*k)*cornerIn x = (k*e)*cornerIn x := congrArg (· * cornerIn x)
      ((Algebra.commutes c e).symm)
    _ = k*cornerIn x := by rw [mul_assoc,hx]
    _ = c • cornerIn x := by
      dsimp only [k]
      generalize cornerIn x = q
      induction q using Quotient.inductionOn' with
      | _ r =>
        change sourceIdeal.ringCon.mk' (algebraMap ℚ (PathAlgebra ℚ BranchV) c) *
          sourceIdeal.ringCon.mk' r = sourceIdeal.ringCon.mk' (c • r)
        rw [← map_mul, Algebra.smul_def]

noncomputable def cornerRadical : TwoSidedIdeal ConcreteCorner :=
  TwoSidedIdeal.ker (cornerDiagonal sourceIdeal sourceIdeal_admissible retained)

lemma cornerV_diagonal (u : RetainedVertex) :
    cornerDiagonal sourceIdeal sourceIdeal_admissible retained (cornerV u) = coord u := by
  funext v
  change quotientVertex sourceIdeal sourceIdeal_admissible (quotientVertexElem sourceIdeal u.1) v.1 = _
  rw [quotientVertex_quotientVertexElem, coord_apply, coord_apply]
  by_cases h : v = u
  · have hv : v.1 = u.1 := congrArg Subtype.val h
    rw [if_pos hv,if_pos h]
  · rw [if_neg (fun he => h (Subtype.ext he)),if_neg h]

lemma cornerV_mul (u v : RetainedVertex) :
    cornerV u * cornerV v = if u=v then cornerV u else 0 := by
  by_cases h : u=v
  · rw [if_pos h]
    subst v
    apply Subtype.ext
    change quotientVertexElem sourceIdeal u.1 * quotientVertexElem sourceIdeal u.1 = quotientVertexElem sourceIdeal u.1
    rw [quotientVertexElem_mul, if_pos rfl]
  · rw [if_neg h]
    apply Subtype.ext
    change quotientVertexElem sourceIdeal u.1 * quotientVertexElem sourceIdeal v.1 = 0
    rw [quotientVertexElem_mul, if_neg (fun he => h (Subtype.ext he))]

lemma cornerV_sum : ∑ u : RetainedVertex, cornerV u = 1 := by
  apply Subtype.ext
  change cornerIn (∑ u : RetainedVertex, cornerV u) = vertexSetElem sourceIdeal retained
  rw [map_sum]
  change ∑ u : RetainedVertex, sourceIdeal.ringCon.mk' (vertexElem u.1) =
    sourceIdeal.ringCon.mk' (∑ u ∈ retained, vertexElem u)
  rw [map_sum]
  classical
  exact Finset.sum_coe_sort retained (fun u : BranchV => sourceIdeal.ringCon.mk' (vertexElem u))

lemma cornerRadical_mem (x : ConcreteCorner) : x ∈ cornerRadical ↔ IsNilpotent x :=
  (TwoSidedIdeal.mem_ker _).trans (cornerDiagonal_zero_iff_nilpotent _ _ _ _)

lemma cornerRadical_mem_in (x : ConcreteCorner) : x ∈ cornerRadical ↔
    cornerIn x ∈ intrinsicIdeal sourceIdeal sourceIdeal_admissible := by
  rw [cornerRadical_mem, intrinsicIdeal_mem]
  exact corner_nilpotent_iff x

lemma ringIdealPower_one_eq {R : Type} [Ring R] (J : TwoSidedIdeal R) :
    ringIdealPower J 1 = J := by
  apply le_antisymm
  · apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact J.mul_mem_right x y hx
  · intro x hx
    apply TwoSidedIdeal.subset_span
    exact ⟨x,hx,1,TwoSidedIdeal.mem_top _,(mul_one x).symm⟩

lemma cornerPower_in (n : ℕ) {x : ConcreteCorner} (hx : x ∈ ringIdealPower cornerRadical n) :
    cornerIn x ∈ ringIdealPower (intrinsicIdeal sourceIdeal sourceIdeal_admissible) n := by
  have h (n : ℕ) : ringIdealPower cornerRadical n ≤
      (ringIdealPower (intrinsicIdeal sourceIdeal sourceIdeal_admissible) n).comap cornerIn := by
    induction n with
    | zero =>
      intro x hx
      exact (TwoSidedIdeal.mem_comap (f := cornerIn)).mpr (TwoSidedIdeal.mem_top _)
    | succ n ih =>
      apply TwoSidedIdeal.span_le.mpr
      rintro _ ⟨a,ha,b,hb,rfl⟩
      apply (TwoSidedIdeal.mem_comap (f := cornerIn)).mpr
      rw [map_mul]
      apply TwoSidedIdeal.subset_span
      exact ⟨_,(cornerRadical_mem_in a).mp ha,_,(TwoSidedIdeal.mem_comap (f := cornerIn)).mp (ih hb),rfl⟩
  exact (TwoSidedIdeal.mem_comap (f := cornerIn)).mp (h n hx)

lemma cornerCube_zero (x : ConcreteCorner) (hx : x ∈ ringIdealPower cornerRadical 3) : x = 0 := by
  have h := cornerPower_in 3 hx
  change cornerIn x ∈ (ringIdealPower (intrinsicIdeal sourceIdeal sourceIdeal_admissible) 3 : Set _) at h
  rw [← intrinsicIdeal_power_image] at h
  obtain ⟨r,hr,he⟩ := h
  have hl := high_idealPow 3 r hr
  have hz : r=0 := by
    ext p
    rcases p with ⟨u,v,q⟩
    exact hl _ (by change q.length < 3; have := path_length_height q; have := height_le_two v; omega)
  rw [hz, map_zero] at he
  exact Subtype.ext he.symm

lemma cornerArrow_rad (u v : RetainedVertex) (a : u.1 ⟶ v.1) : cornerArrow u v a ∈ cornerRadical := by
  apply (cornerRadical_mem _).mpr
  apply (corner_nilpotent_iff _).mpr
  apply (nilpotent_iff_arrow_image sourceIdeal sourceIdeal_admissible _).mpr
  refine ⟨_,?_,rfl⟩
  apply TwoSidedIdeal.subset_span
  exact ⟨u.1,v.1,a,rfl⟩

lemma cornerArrow_not_sq (u v : RetainedVertex) (a : u.1 ⟶ v.1) :
    cornerArrow u v a ∉ ringIdealPower cornerRadical 2 := by
  intro hm
  have hm' := cornerPower_in 2 hm
  change cornerIn (cornerArrow u v a) ∈ (ringIdealPower (intrinsicIdeal sourceIdeal sourceIdeal_admissible) 2 : Set _) at hm'
  rw [← intrinsicIdeal_power_image] at hm'
  obtain ⟨r,hr,he⟩ := hm'
  let p : P BranchV := ⟨u.1,v.1,a.toPath⟩
  have he' : sourceIdeal.ringCon.mk' r = sourceIdeal.ringCon.mk' (Finsupp.single p 1) := he
  have hd : Finsupp.single p 1 - r ∈ sourceIdeal := by
    rw [← mk_eq_zero_iff, map_sub, he', sub_self]
  obtain ⟨m,hm0,hml,hmh⟩ := sourceIdeal_admissible
  have hdeg : len p < 2 := by change 1 < 2; decide
  have hr0 := high_idealPow 2 r hr p hdeg
  have hd0 := high_idealPow 2 _ (hmh hd) p hdeg
  rw [Finsupp.sub_apply, Finsupp.single_eq_same, hr0, sub_zero] at hd0
  exact one_ne_zero hd0

lemma cornerProduct_factor (i : Fin 4) :
    cornerArrow cornerSource (cornerMiddle i) (PLift.up rfl) *
      cornerArrow (cornerMiddle i) cornerSink (PLift.up rfl) = cornerProduct (retainedBranch i) := by
  apply Subtype.ext
  exact quotient_product_of_arrows sourceIdeal source (middle (retainedBranch i)) sink
    (PLift.up rfl) (PLift.up rfl)

lemma cornerProduct_sq (i : Fin 4) : cornerProduct (retainedBranch i) ∈ ringIdealPower cornerRadical 2 := by
  rw [← cornerProduct_factor i]
  apply TwoSidedIdeal.subset_span
  have ha := cornerArrow_rad cornerSource (cornerMiddle i) (PLift.up rfl)
  have hb := cornerArrow_rad (cornerMiddle i) cornerSink (PLift.up rfl)
  exact ⟨_,ha,_,(ringIdealPower_one_eq cornerRadical).symm ▸ hb,rfl⟩

lemma cornerProduct_axis_independent (a b : ℚ)
    (h : a • cornerProduct 0 + b • cornerProduct 1 = 0) : a=0 ∧ b=0 := by
  apply productPath_axis_independent
  have hh := congrArg cornerIn h
  rw [map_add,cornerIn_smul,cornerIn_smul,map_zero] at hh
  exact hh

lemma cornerProduct_two : cornerProduct 2 = cornerProduct 0 + cornerProduct 1 :=
  Subtype.ext productPath_two
lemma cornerProduct_three : cornerProduct 3 = cornerProduct 0 + (5 : ℕ) • cornerProduct 1 :=
  Subtype.ext productPath_three
lemma cornerProduct_duplicate (i : Fin 4) :
    cornerProduct ⟨i.val+4,by omega⟩ = cornerProduct 1 :=
  Subtype.ext (productPath_duplicate i)

private lemma exists_duplicate (i : Fin 8) (h : 4 ≤ i.val) :
    ∃ j : Fin 4, i = ⟨j.val+4,by omega⟩ := by
  refine ⟨⟨i.val-4,by omega⟩,Fin.ext ?_⟩
  change i.val = i.val-4+4
  omega

private lemma exists_retained_index (i : Fin 8) (h : i.val < 4) :
    ∃ j : Fin 4, retainedBranch j = i := ⟨⟨i.val,h⟩, Fin.ext rfl⟩

lemma cornerProduct_sq_all (i : Fin 8) : cornerProduct i ∈ ringIdealPower cornerRadical 2 := by
  by_cases hi : i.val < 4
  · obtain ⟨j,rfl⟩ := exists_retained_index i hi
    exact cornerProduct_sq j
  · obtain ⟨j,hj⟩ := exists_duplicate i (le_of_not_gt hi)
    rw [hj,cornerProduct_duplicate j]
    exact cornerProduct_sq (1 : Fin 4)

private lemma sandwich_coeff (u v : BranchV) (r : PathAlgebra ℚ BranchV) (p : P BranchV) :
    (vertexElem u * r * vertexElem v : PathAlgebra ℚ BranchV) p = if u = p.1 ∧ p.2.1 = v then r p else 0 := by
  classical
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [mul_add,add_mul,Finsupp.add_apply,ha,hb]
    split <;> simp_all
  | single q c =>
    rw [vertex_left_basis]
    by_cases hqp : q=p
    · subst q
      by_cases hu : u=p.1 <;> by_cases hv : p.2.1=v <;>
        simp [hu,hv,basis_right_vertex]
    · by_cases hu : u=q.1 <;> by_cases hv : q.2.1=v <;>
        by_cases hp : u=p.1 ∧ p.2.1=v <;>
        simp [hu,hv,hp,basis_right_vertex,Finsupp.single_apply,hqp] <;> split <;> simp [Finsupp.single_apply,hqp]

private lemma branchArrow_eq {u v : BranchV} (a b : u ⟶ v) : a = b := by
  change PLift (height v = height u + 1) at a b
  cases a
  cases b
  rfl

private lemma path_eq_lift_arrow {u v : BranchV} (a : u ⟶ v) (p : Quiver.Path u v) :
    p = a.toPath := by
  have h := path_length_height p
  have ha := a.down
  have hl : p.length = 1 := by omega
  cases p with
  | nil => simp at hl
  | cons q b =>
    have hz : q.length = 0 := by rw [Quiver.Path.length_cons] at hl; omega
    obtain rfl := q.eq_of_length_zero hz
    rw [q.eq_nil_of_length_zero hz]
    have hba : b = a := branchArrow_eq b a
    exact congrArg Quiver.Hom.toPath hba

lemma branchPath_surjective : Function.Surjective branchPath := by
  intro p
  have hfull := path_length_height p
  change p.length + 0 = 2 at hfull
  have hlen : p.length = 1+1 := by omega
  obtain ⟨u,f,q,hq,hp⟩ := p.eq_toPath_comp_of_length_eq_succ hlen
  have hq' : q.length = 0+1 := hq
  obtain ⟨v,g,s,hs,hqq⟩ := q.eq_toPath_comp_of_length_eq_succ hq'
  obtain rfl := s.eq_of_length_zero hs
  rw [s.eq_nil_of_length_zero hs,Quiver.Path.comp_nil] at hqq
  have ha := f.down
  change height u = 1 at ha
  obtain ⟨i,rfl⟩ : ∃ i, u = middle i := by
    rcases u with _ | (_ | i)
    · simp [height] at ha
    · simp [height] at ha
    · exact ⟨i,rfl⟩
  refine ⟨i,?_⟩
  rw [hp,hqq]
  let f' : source ⟶ middle i := PLift.up rfl
  let g' : middle i ⟶ sink := PLift.up rfl
  rw [branchArrow_eq f f',branchArrow_eq g g'] <;> rfl

private lemma sourcePair_of_gap (u v : BranchV) (hh : height u + 2 = height v) :
    u = source ∧ v = sink := by
  rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> simp_all [height,source,sink]

private lemma rad_cut_lift (u v : RetainedVertex) (x : ConcreteCorner) (hx : x ∈ cornerRadical) :
    ∃ r : PathAlgebra ℚ BranchV, High 1 r ∧
      cornerIn (cornerV u * x * cornerV v) =
        sourceIdeal.ringCon.mk' (vertexElem u.1 * r * vertexElem v.1) := by
  have hnil := (intrinsicIdeal_mem sourceIdeal sourceIdeal_admissible _).mp
    ((cornerRadical_mem_in x).mp hx)
  obtain ⟨r,hr,he⟩ := (nilpotent_iff_arrow_image sourceIdeal sourceIdeal_admissible _).mp hnil
  refine ⟨r,high_arrow _ hr,?_⟩
  rw [map_mul,map_mul,map_mul,map_mul,he]
  rfl

lemma cornerRad_cut_zero (u v : RetainedVertex) (h : height v.1 ≤ height u.1)
    (x : ConcreteCorner) (hx : x ∈ cornerRadical) : cornerV u * x * cornerV v = 0 := by
  obtain ⟨r,hr,he⟩ := rad_cut_lift u v x hx
  apply Subtype.ext
  change cornerIn (cornerV u * x * cornerV v) = 0
  rw [he]
  have hz : (vertexElem u.1 * r * vertexElem v.1) = 0 := by
    ext p
    rw [sandwich_coeff]
    split
    · obtain ⟨ha,hb⟩ := ‹u.1 = p.1 ∧ p.2.1 = v.1›
      have hh := path_length_height p.2.2
      change len p + height p.1 = height p.2.1 at hh
      have hha := congrArg height ha
      have hhb := congrArg height hb
      exact hr _ (by omega)
    · rfl
  rw [hz,map_zero]

lemma cornerRad_cut_arrow (u v : RetainedVertex) (h : height v.1 = height u.1+1)
    (x : ConcreteCorner) (hx : x ∈ cornerRadical) :
    ∃ c : ℚ, cornerV u * x * cornerV v = c • cornerArrow u v (PLift.up h) := by
  obtain ⟨r,hr,he⟩ := rad_cut_lift u v x hx
  let a : u.1 ⟶ v.1 := PLift.up h
  let p : P BranchV := ⟨u.1,v.1,a.toPath⟩
  refine ⟨r p,?_⟩
  have hs : (vertexElem u.1 * r * vertexElem v.1) = Finsupp.single p (r p) := by
    classical
    ext q
    rw [sandwich_coeff]
    by_cases hh : u.1 = q.1 ∧ q.2.1 = v.1
    · have hpq : p = q := by
        rcases q with ⟨b,c,path⟩
        change u.1 = b ∧ c = v.1 at hh
        obtain ⟨rfl,rfl⟩ := hh
        rw [path_eq_lift_arrow a path]
      rw [if_pos hh, ← hpq, Finsupp.single_eq_same]
    · have hn : p ≠ q := by rintro rfl; exact hh ⟨rfl,rfl⟩
      rw [if_neg hh,Finsupp.single_eq_of_ne' hn]
  apply Subtype.ext
  change cornerIn (cornerV u * x * cornerV v) = cornerIn (r p • cornerArrow u v a)
  rw [he,hs,cornerIn_smul]
  change sourceIdeal.ringCon.mk' (Finsupp.single p (r p)) =
    (r p) • sourceIdeal.ringCon.mk' (Finsupp.single p 1)
  have hsm : (r p) • Finsupp.single p 1 = Finsupp.single p (r p) := by simp
  rw [← hsm]
  rfl

lemma cornerRad_cut_sink_span (x : ConcreteCorner) (hx : x ∈ cornerRadical) :
    ∃ a : Fin 8 → ℚ, cornerV cornerSource * x * cornerV cornerSink =
      ∑ i : Fin 8, a i • cornerProduct i := by
  obtain ⟨r,hr,he⟩ := rad_cut_lift cornerSource cornerSink x hx
  let a : Fin 8 → ℚ := fun i => r (branchEmbed i)
  have hs : (vertexElem source * r * vertexElem sink) =
      ∑ i : Fin 8, a i • branchBasis i := by
    classical
    ext q
    rw [sandwich_coeff]
    by_cases h : source = q.1 ∧ q.2.1 = sink
    · have hq : ∃ i, branchEmbed i = q := by
        rcases q with ⟨u,v,p⟩
        change source=u ∧ v=sink at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨i,rfl⟩ := branchPath_surjective p
        exact ⟨i,rfl⟩
      obtain ⟨i,rfl⟩ := hq
      rw [if_pos h]
      simp [Finsupp.finsetSum_apply,branchBasis,Finsupp.smul_apply,Finsupp.single_apply,branchEmbed.injective.eq_iff,a]
    · rw [if_neg h,Finsupp.finsetSum_apply]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hn : branchEmbed i ≠ q := by rintro rfl; exact h ⟨rfl,rfl⟩
      simp [branchBasis,Finsupp.single_apply,hn,Finsupp.smul_apply]
  refine ⟨a,Subtype.ext ?_⟩
  change cornerIn (cornerV cornerSource * x * cornerV cornerSink) = cornerIn (∑ i, a i • cornerProduct i)
  rw [he]
  change sourceIdeal.ringCon.mk' (vertexElem source * r * vertexElem sink) = cornerIn (∑ i, a i • cornerProduct i)
  rw [hs,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cornerIn_smul]
  rfl

lemma cornerRad_cut_nonadj_sq (u v : RetainedVertex) (h : height v.1 ≠ height u.1+1)
    (x : ConcreteCorner) (hx : x ∈ cornerRadical) :
    cornerV u * x * cornerV v ∈ ringIdealPower cornerRadical 2 := by
  by_cases hle : height v.1 ≤ height u.1
  · rw [cornerRad_cut_zero u v hle x hx]
    exact TwoSidedIdeal.zero_mem _
  · have hu := height_le_two u.1
    have hv := height_le_two v.1
    have hg : height u.1 + 2 = height v.1 := by omega
    obtain ⟨hs,ht⟩ := sourcePair_of_gap _ _ hg
    have hu' : u = cornerSource := Subtype.ext hs
    have hv' : v = cornerSink := Subtype.ext ht
    obtain ⟨a,ha⟩ := cornerRad_cut_sink_span x hx
    rw [hu',hv',ha]
    apply sum_mem
    intro i hi
    rw [Algebra.smul_def]
    exact TwoSidedIdeal.mul_mem_left _ _ _ (cornerProduct_sq_all i)

lemma cornerArrow_in_cut (u v : RetainedVertex) (a : u.1 ⟶ v.1) :
    cornerV u * cornerArrow u v a * cornerV v = cornerArrow u v a := by
  apply Subtype.ext
  change quotientVertexElem sourceIdeal u.1 * sourceIdeal.ringCon.mk' (Finsupp.single ⟨u.1,v.1,a.toPath⟩ 1) *
    quotientVertexElem sourceIdeal v.1 = _
  rw [quotientVertexElem,quotientVertexElem,← map_mul,← map_mul]
  rw [vertex_left_basis,if_pos rfl,basis_right_vertex,if_pos rfl]
  rfl

lemma cornerAdjacent_cases (u v : RetainedVertex) (h : height v.1 = height u.1+1) :
    (u = cornerSource ∧ ∃ i, v = cornerMiddle i) ∨ (v = cornerSink ∧ ∃ i, u = cornerMiddle i) := by
  rcases retained_cases u with rfl | rfl | ⟨i,rfl⟩ <;>
    rcases retained_cases v with rfl | rfl | ⟨j,rfl⟩
  all_goals try have hf : False := by simpa [cornerSource,cornerSink,cornerMiddle,source,sink,middle,height] using h
  all_goals first | exact False.elim hf | exact Or.inl ⟨rfl,⟨j,rfl⟩⟩ | exact Or.inr ⟨rfl,⟨i,rfl⟩⟩

lemma cornerMiddle_inj : Function.Injective cornerMiddle := by
  intro i j h
  have hh := congrArg Subtype.val h
  change Option.some (some (retainedBranch i)) = some (some (retainedBranch j)) at hh
  have hvals := congrArg Fin.val (Option.some.inj (Option.some.inj hh))
  exact Fin.ext hvals

section PresentedCorner
variable {W : Type} [Fintype W] [DecidableEq W] [Quiver W]

lemma actual_corner_vertex_match (J : TwoSidedIdeal (PathAlgebra ℚ W))
    (hJ : IsAdmissible J) (E : ConcreteCorner ≃ₐ[ℚ] QuotAlg J) :
    ∃ (σ : RetainedVertex ≃ W) (E' : ConcreteCorner ≃ₐ[ℚ] QuotAlg J), ∀ u,
      E' (cornerV u) = quotientVertexElem J (σ u) := by
  classical
  apply match_labeled_vertices
    (cornerDiagonal sourceIdeal sourceIdeal_admissible retained) (quotientVertex J hJ)
    (cornerDiagonal_surj sourceIdeal sourceIdeal_admissible retained) (quotientVertex_surj J hJ)
    (cornerDiagonal_zero_iff_nilpotent sourceIdeal sourceIdeal_admissible retained)
    (quotient_vertex_zero_iff_nilpotent J hJ) cornerV (quotientVertexElem J)
    cornerV_mul (quotientVertexElem_mul J) (quotientVertexElem_sum J)
    cornerV_diagonal (quotientVertex_quotientVertexElem J hJ) E

private lemma presenting_iso_radical (J : TwoSidedIdeal (PathAlgebra ℚ W))
    (hJ : IsAdmissible J) (E : ConcreteCorner ≃ₐ[ℚ] QuotAlg J) (x : ConcreteCorner) :
    x ∈ cornerRadical ↔ E x ∈ intrinsicIdeal J hJ := by
  rw [cornerRadical_mem, intrinsicIdeal_mem J hJ]
  exact (nilpotent_ringEquiv E.toRingEquiv x).symm

private lemma cut_grade_rank_is_zero
    (u v : RetainedVertex) (h : height v.1 ≠ height u.1 + 1) :
    Module.finrank ℚ (radicalGradeCut ℚ cornerRadical (cornerV u) (cornerV v)) = 0 := by
  have heq : radicalGradeCut ℚ cornerRadical (cornerV u) (cornerV v) = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (mem_radicalGradeCut ℚ cornerRadical _ _ y).1 hy
    apply (Submodule.mem_bot ℚ).2
    exact (Submodule.Quotient.mk_eq_zero _).2 (cornerRad_cut_nonadj_sq u v h x hx)
  rw [heq]
  exact finrank_bot ℚ (RadicalGrade ℚ cornerRadical)

private lemma cut_grade_rank_is_one
    (u v : RetainedVertex) (h : height v.1 = height u.1 + 1) :
    Module.finrank ℚ (radicalGradeCut ℚ cornerRadical (cornerV u) (cornerV v)) = 1 := by
  let a := cornerArrow u v (PLift.up h)
  let y : RadicalGrade ℚ cornerRadical := Submodule.Quotient.mk a
  let B := radicalGradeCut ℚ cornerRadical (cornerV u) (cornerV v)
  have hy : y ≠ 0 := fun h0 => cornerArrow_not_sq u v (PLift.up h)
    ((Submodule.Quotient.mk_eq_zero _).mp h0)
  have hm : y ∈ B := (mem_radicalGradeCut ℚ cornerRadical _ _ y).2
    ⟨a, cornerArrow_rad u v _, congrArg Submodule.Quotient.mk (cornerArrow_in_cut u v _)⟩
  have heq : B = ℚ ∙ y := by
    apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem y B).2 hm)
    intro z hz
    obtain ⟨r,hr,rfl⟩ := (mem_radicalGradeCut ℚ cornerRadical _ _ z).1 hz
    obtain ⟨c,hc⟩ := cornerRad_cut_arrow u v h r hr
    rw [hc]
    exact (Submodule.mem_span_singleton).2 ⟨c,rfl⟩
  change Module.finrank ℚ B = 1
  rw [heq,finrank_span_singleton hy]

variable [∀ a b : W, Finite (a ⟶ b)]

lemma presenting_arrow_cardinality (J : TwoSidedIdeal (PathAlgebra ℚ W))
    (hJ : IsAdmissible J) (σ : RetainedVertex ≃ W) (E : ConcreteCorner ≃ₐ[ℚ] QuotAlg J)
    (hE : ∀ u, E (cornerV u) = quotientVertexElem J (σ u)) (u v : RetainedVertex) :
    Nat.card (σ u ⟶ σ v) = if height v.1 = height u.1 + 1 then 1 else 0 := by
  classical
  letI := Fintype.ofFinite (σ u ⟶ σ v)
  have hgrade := (radicalGradeCutEquiv ℚ cornerRadical (intrinsicIdeal J hJ) E
    (presenting_iso_radical J hJ E) (cornerV u) (cornerV v)).finrank_eq
  rw [hE u,hE v] at hgrade
  have hcoeff := (arrowCoeffEquiv J hJ (σ u) (σ v)).finrank_eq
  rw [Module.finrank_finsupp_self] at hcoeff
  rw [Nat.card_eq_fintype_card, hcoeff, ← hgrade]
  split_ifs with h
  · exact cut_grade_rank_is_one u v h
  · exact cut_grade_rank_is_zero u v h

lemma presenting_arrow_rises (J : TwoSidedIdeal (PathAlgebra ℚ W))
    (hJ : IsAdmissible J) (σ : RetainedVertex ≃ W) (E : ConcreteCorner ≃ₐ[ℚ] QuotAlg J)
    (hE : ∀ u, E (cornerV u) = quotientVertexElem J (σ u))
    {u v : W} (f : u ⟶ v) :
    height (σ.symm v).1 = height (σ.symm u).1 + 1 := by
  classical
  have hn : 0 < Nat.card (u ⟶ v) := Nat.card_pos_iff.mpr ⟨⟨f⟩,inferInstance⟩
  have h := presenting_arrow_cardinality J hJ σ E hE (σ.symm u) (σ.symm v)
  rw [σ.apply_symm_apply,σ.apply_symm_apply] at h
  by_contra hz
  rw [if_neg hz] at h
  omega

noncomputable def presenting_adjacent_edge (J : TwoSidedIdeal (PathAlgebra ℚ W))
    (hJ : IsAdmissible J) (σ : RetainedVertex ≃ W) (E : ConcreteCorner ≃ₐ[ℚ] QuotAlg J)
    (hE : ∀ u, E (cornerV u) = quotientVertexElem J (σ u))
    (u v : RetainedVertex) (h : height v.1 = height u.1 + 1) : σ u ⟶ σ v := by
  classical
  have hcard := presenting_arrow_cardinality J hJ σ E hE u v
  rw [if_pos h] at hcard
  exact Classical.choice (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (σ u ⟶ σ v))).1

private lemma presenting_adjacent_unique (J : TwoSidedIdeal (PathAlgebra ℚ W))
    (hJ : IsAdmissible J) (σ : RetainedVertex ≃ W) (E : ConcreteCorner ≃ₐ[ℚ] QuotAlg J)
    (hE : ∀ u, E (cornerV u) = quotientVertexElem J (σ u))
    (u v : RetainedVertex) (h : height v.1 = height u.1 + 1) : Subsingleton (σ u ⟶ σ v) := by
  classical
  have hcard := presenting_arrow_cardinality J hJ σ E hE u v
  rw [if_pos h] at hcard
  exact (Finite.card_le_one_iff_subsingleton).mp hcard.le

end PresentedCorner

section ComparablePaths
variable {W : Type} [Fintype W] [DecidableEq W] [Quiver W]
variable [∀ a b : W, Finite (a ⟶ b)]
private lemma height_middle_exists (u : RetainedVertex) (h : height u.1 = 1) :
    ∃ i : Fin 4, u = cornerMiddle i := by
  rcases retained_cases u with h'|h'|h'
  · rw [h'] at h
    change 0 = 1 at h
    omega
  · rw [h'] at h
    change 2 = 1 at h
    omega
  · exact h'

private lemma path_length_one_as_arrow {u v : W} (p : Quiver.Path u v) (h : p.length = 1) :
    ∃ f : u ⟶ v, p = f.toPath := by
  obtain ⟨w,f,q,hq,rfl⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ p h
  obtain rfl := Quiver.Path.eq_of_length_zero q hq
  rw [Quiver.Path.eq_nil_of_length_zero q hq, Quiver.Path.comp_nil]
  exact ⟨f,rfl⟩

private lemma presenting_arrow_nonzero (J : TwoSidedIdeal (PathAlgebra ℚ W))
    (hJ : IsAdmissible J) {a b : W} (f : a ⟶ b) :
    J.ringCon.mk' (Finsupp.single ⟨a,b,f.toPath⟩ 1) ≠ 0 := by
  intro h
  have hi := (mk_eq_zero_iff J _).1 h
  obtain ⟨m,hm,hlo,hhi⟩ := hJ
  have hz := high_idealPow 2 _ (hhi hi) (⟨a,b,f.toPath⟩ : P W) (by simp [len])
  simpa using hz

variable (J : TwoSidedIdeal (PathAlgebra ℚ W)) (hJ : IsAdmissible J)
variable (σ : RetainedVertex ≃ W) (E : ConcreteCorner ≃ₐ[ℚ] QuotAlg J)
variable (hE : ∀ u, E (cornerV u) = quotientVertexElem J (σ u))
include hJ hE

private lemma presenting_path_height {u v : W} (p : Quiver.Path u v) :
    p.length + height (σ.symm u).1 = height (σ.symm v).1 := by
  induction p with
  | nil => simp
  | cons p f ih =>
    have hf := presenting_arrow_rises J hJ σ E hE f
    rw [Quiver.Path.length_cons]
    omega

lemma presenting_paths_short {u v : W} (p : Quiver.Path u v) : p.length ≤ 2 := by
  have hp := presenting_path_height J hJ σ E hE p
  have h := height_le_two (σ.symm v).1
  omega

lemma presenting_arrow_cube_le :
    idealPow (arrowIdeal ℚ W) 3 ≤ J := by
  intro r hr
  have hh := high_idealPow 3 r hr
  have hz : r = 0 := by
    ext p
    rcases p with ⟨u,v,p⟩
    have hp := presenting_paths_short J hJ σ E hE p
    exact hh _ (by change p.length < 3; omega)
  rw [hz]
  exact J.zero_mem

noncomputable def presenting_first (i : Fin 4) : σ cornerSource ⟶ σ (cornerMiddle i) :=
  presenting_adjacent_edge J hJ σ E hE cornerSource (cornerMiddle i) rfl

noncomputable def presenting_last (i : Fin 4) : σ (cornerMiddle i) ⟶ σ cornerSink :=
  presenting_adjacent_edge J hJ σ E hE (cornerMiddle i) cornerSink rfl

noncomputable def presenting_branch (i : Fin 4) : Quiver.Path (σ cornerSource) (σ cornerSink) :=
  (presenting_first J hJ σ E hE i).toPath.cons (presenting_last J hJ σ E hE i)

private lemma presenting_branch_inj : Function.Injective (presenting_branch J hJ σ E hE) := by
  intro i j hh
  unfold presenting_branch at hh
  rw [Quiver.Path.cons.injEq] at hh
  exact cornerMiddle_inj (σ.injective hh.1)

noncomputable def presenting_branchEmbed : Fin 4 ↪ P W where
  toFun i := ⟨σ cornerSource,σ cornerSink,presenting_branch J hJ σ E hE i⟩
  inj' := by
    intro i j h
    apply presenting_branch_inj J hJ σ E hE
    simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using h

private lemma presenting_branch_surj
    (p : Quiver.Path (σ cornerSource) (σ cornerSink)) (h : p.length = 2) :
    ∃ i, p = presenting_branch J hJ σ E hE i := by
  obtain ⟨w,f,q,hq,rfl⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ p h
  have hw := presenting_arrow_rises J hJ σ E hE f
  rw [σ.symm_apply_apply] at hw
  have hw1 : height (σ.symm w).1 = 1 := hw
  obtain ⟨i,hi⟩ := height_middle_exists (σ.symm w) hw1
  have hw' : w = σ (cornerMiddle i) := (σ.apply_symm_apply w).symm.trans (congrArg σ hi)
  subst w
  obtain ⟨g,rfl⟩ := path_length_one_as_arrow q hq
  letI : Subsingleton (σ cornerSource ⟶ σ (cornerMiddle i)) :=
    presenting_adjacent_unique J hJ σ E hE cornerSource (cornerMiddle i) rfl
  letI : Subsingleton (σ (cornerMiddle i) ⟶ σ cornerSink) :=
    presenting_adjacent_unique J hJ σ E hE (cornerMiddle i) cornerSink rfl
  have hf : f = presenting_first J hJ σ E hE i := Subsingleton.elim _ _
  have hg : g = presenting_last J hJ σ E hE i := Subsingleton.elim _ _
  refine ⟨i,?_⟩
  rw [hf,hg]
  rfl

lemma presenting_branchEmbed_characterization (p : P W) :
    (len p = 2 ∧ p.1 = σ cornerSource ∧ p.2.1 = σ cornerSink) ↔
       p ∈ Set.range (presenting_branchEmbed J hJ σ E hE) := by
  constructor
  · rcases p with ⟨u,v,p⟩
    rintro ⟨h,hu,hv⟩
    change u = σ cornerSource at hu
    change v = σ cornerSink at hv
    subst u; subst v
    have h' : p.length = 2 := h
    obtain ⟨i,rfl⟩ := presenting_branch_surj J hJ σ E hE p h'
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

private lemma presenting_arrow_cuts_scale (u v : RetainedVertex)
    (h : height v.1 = height u.1 + 1) (f : σ u ⟶ σ v) :
    ∃ c : ℚ, c ≠ 0 ∧
      E.symm (J.ringCon.mk' (Finsupp.single ⟨σ u,σ v,f.toPath⟩ 1)) =
        c • cornerArrow u v (PLift.up h) := by
  let r : PathAlgebra ℚ W := Finsupp.single ⟨σ u,σ v,f.toPath⟩ 1
  let q := J.ringCon.mk' r
  let x := E.symm q
  have hr : r ∈ arrowIdeal ℚ W := TwoSidedIdeal.subset_span ⟨σ u,σ v,f,rfl⟩
  have hq : q ∈ intrinsicIdeal J hJ :=
    (intrinsicIdeal_mem J hJ q).2 ((nilpotent_iff_arrow_image J hJ q).2 ⟨r,hr,rfl⟩)
  have hx : x ∈ cornerRadical := (presenting_iso_radical J hJ E x).2 (by simpa [x] using hq)
  have hfix : quotientVertexElem J (σ u) * q * quotientVertexElem J (σ v) = q := by
    change J.ringCon.mk' (vertexElem (σ u)) * J.ringCon.mk' r *
      J.ringCon.mk' (vertexElem (σ v)) = J.ringCon.mk' r
    rw [← map_mul,← map_mul]
    apply congrArg J.ringCon.mk'
    dsimp only [r]
    rw [vertex_left_basis, if_pos rfl, basis_right_vertex, if_pos rfl]
  have hxfix : cornerV u * x * cornerV v = x := by
    apply E.injective
    rw [map_mul,map_mul,hE u,hE v]
    simpa [x] using hfix
  obtain ⟨c,hc⟩ := cornerRad_cut_arrow u v h x hx
  rw [hxfix] at hc
  refine ⟨c,?_ ,hc⟩
  intro hc0
  rw [hc0,zero_smul] at hc
  have hqq : q = 0 := by simpa [x] using congrArg E hc
  exact presenting_arrow_nonzero J hJ f hqq

lemma presenting_branch_scale (i : Fin 4) :
    ∃ c : ℚ, c ≠ 0 ∧
      E.symm (J.ringCon.mk' (Finsupp.single (presenting_branchEmbed J hJ σ E hE i) 1)) =
        c • cornerProduct (retainedBranch i) := by
  let f := presenting_first J hJ σ E hE i
  let g := presenting_last J hJ σ E hE i
  obtain ⟨a,ha,h₁⟩ := presenting_arrow_cuts_scale J hJ σ E hE
    cornerSource (cornerMiddle i) rfl f
  obtain ⟨b,hb,h₂⟩ := presenting_arrow_cuts_scale J hJ σ E hE
    (cornerMiddle i) cornerSink rfl g
  refine ⟨a*b,mul_ne_zero ha hb,?_⟩
  change E.symm (J.ringCon.mk' (Finsupp.single ⟨σ cornerSource,σ cornerSink,f.toPath.comp g.toPath⟩ 1)) = _
  rw [← quotient_product_of_arrows J _ _ _ f g,map_mul,h₁,h₂]
  rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,cornerProduct_factor]

end ComparablePaths


section FourBranchObstruction

open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] [Quiver V]

/-- The coordinates at the four displayed paths. -/
def fourRead (b : Fin 4 ↪ P V) : PathAlgebra ℚ V →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun r i := r (b i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def fourWrite (b : Fin 4 ↪ P V) (a : Fin 4 → ℚ) : PathAlgebra ℚ V :=
  ∑ i, Finsupp.single (b i) (a i)

lemma fourWrite_at (b : Fin 4 ↪ P V) (a : Fin 4 → ℚ) (i : Fin 4) :
    fourWrite b a (b i) = a i := by
  classical
  simp [fourWrite,Finsupp.finset_sum_apply,Finsupp.single_apply,b.injective.eq_iff]

lemma fourWrite_off (b : Fin 4 ↪ P V) (a : Fin 4 → ℚ) (p : P V)
    (hp : p ∉ Set.range b) : fourWrite b a p = 0 := by
  classical
  have h (i : Fin 4) : b i ≠ p := fun e => hp ⟨i,e⟩
  simp [fourWrite,Finsupp.finset_sum_apply,Finsupp.single_apply,h]

private lemma fourCut_apply (u v : V) (r : PathAlgebra ℚ V) (p : P V) :
    cut 2 u v r p = if len p = 2 ∧ p.1 = u ∧ p.2.1 = v then r p else 0 := by
  classical
  change r.filter (fun p => len p = 2 ∧ p.1 = u ∧ p.2.1 = v) p = _
  rw [Finsupp.filter_apply]

lemma fourRead_write (b : Fin 4 ↪ P V) (a : Fin 4 → ℚ) :
    fourRead b (fourWrite b a) = a := funext (fourWrite_at b a)

lemma fourWrite_read_of_fixed (u v : V) (b : Fin 4 ↪ P V)
    (hb : ∀ p : P V, (len p = 2 ∧ p.1 = u ∧ p.2.1 = v) ↔ p ∈ Set.range b)
    (r : PathAlgebra ℚ V) (hr : cut 2 u v r = r) : fourWrite b (fourRead b r) = r := by
  classical
  ext p
  by_cases hp : p ∈ Set.range b
  · obtain ⟨i,rfl⟩ := hp
    exact fourWrite_at b (fourRead b r) i
  · have h := congrArg (fun a : PathAlgebra ℚ V => a p) hr
    change cut 2 u v r p = r p at h
    rw [fourCut_apply,if_neg (fun h => hp ((hb p).mp h))] at h
    rw [fourWrite_off b _ p hp, ← h]

lemma fourWrite_fixed (u v : V) (b : Fin 4 ↪ P V)
    (hb : ∀ p : P V, (len p = 2 ∧ p.1 = u ∧ p.2.1 = v) ↔ p ∈ Set.range b)
    (a : Fin 4 → ℚ) : cut 2 u v (fourWrite b a) = fourWrite b a := by
  classical
  ext p
  rw [fourCut_apply]
  split
  · rfl
  · next h => rw [fourWrite_off b a p (fun hh => h ((hb p).mpr hh))]

private lemma fourSandwichCoeff (u v : V) (r : PathAlgebra ℚ V) (p : P V) :
    (vertexElem u * r * vertexElem v : PathAlgebra ℚ V) p =
      if u = p.1 ∧ p.2.1 = v then r p else 0 := by
  classical
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [mul_add,add_mul,Finsupp.add_apply,ha,hb]
    split <;> simp_all
  | single q c =>
    rw [vertex_left_basis]
    by_cases hqp : q=p
    · subst q
      by_cases hu : u=p.1 <;> by_cases hv : p.2.1=v <;>
        simp [hu,hv,basis_right_vertex]
    · have hz : Finsupp.single q c p = 0 := by
        simp [Finsupp.single_apply,hqp,Ne.symm hqp]
      rw [hz,ite_self]
      by_cases hu : u=q.1
      · rw [if_pos hu,basis_right_vertex]
        split <;> simp [hz]
      · rw [if_neg hu,zero_mul,Finsupp.zero_apply]

/-- If the cubic arrow ideal is killed, the degree-two endpoint cut preserves
the admissible ideal: it is a vertex sandwich modulo that cubic ideal. -/
lemma degreeTwo_cut_mem_of_cube (I : TwoSidedIdeal (PathAlgebra ℚ V))
    (hI : IsAdmissible I) (h3 : idealPow (arrowIdeal ℚ V) 3 ≤ I)
    (u v : V) {r : PathAlgebra ℚ V} (hr : r ∈ I) : cut 2 u v r ∈ I := by
  classical
  let s : PathAlgebra ℚ V := vertexElem u * r * vertexElem v
  have hs : s ∈ I := I.mul_mem_right _ _ (I.mul_mem_left _ _ hr)
  have h2 : High 2 r := (idealPow_eq_high 2 r).mp (hI.choose_spec.2.2 hr)
  have hd : High 3 (s - cut 2 u v r) := by
    intro p hp
    change (vertexElem u * r * vertexElem v : PathAlgebra ℚ V) p -
      cut 2 u v r p = 0
    rw [fourSandwichCoeff, fourCut_apply]
    by_cases hlen : len p = 2
    · simp [hlen,eq_comm]
    · have hl : len p < 2 := by omega
      simp [hlen,h2 p hl]
  have hh : s - cut 2 u v r ∈ I := h3 ((idealPow_eq_high 3 _).mpr hd)
  simpa only [sub_sub_cancel] using I.sub_mem hs hh

lemma cube_le_of_path_bound (I : TwoSidedIdeal (PathAlgebra ℚ V))
    (h : ∀ p : P V, len p < 3) : idealPow (arrowIdeal ℚ V) 3 ≤ I := by
  intro r hr
  have hhigh := (idealPow_eq_high 3 r).mp hr
  have hz : r = 0 := by
    ext p
    exact hhigh p (h p)
  simpa [hz] using I.zero_mem

variable {A : Type} [AddCommGroup A] [Module ℚ A]

def fourAxis (x y : A) : Fin 4 → A := ![x,y,x+y,x+(5 : ℚ) • y]

private lemma fourWrite_map_combination (b : Fin 4 ↪ P V) (c : Fin 4 → ℚ)
    (x y : A) (F : PathAlgebra ℚ V →ₗ[ℚ] A)
    (hF : ∀ i, F (Finsupp.single (b i) 1) = c i • fourAxis x y i)
    (a : Fin 4 → ℚ) :
    F (fourWrite b a) =
      (OMA.S_mo_369804.FourBranch.scaledMap (c 0) (c 1) (c 2) (c 3) a 0) • x +
      (OMA.S_mo_369804.FourBranch.scaledMap (c 0) (c 1) (c 2) (c 3) a 1) • y := by
  have hterm (i : Fin 4) : F (Finsupp.single (b i) (a i)) = (a i * c i) • fourAxis x y i := by
    have he : Finsupp.single (b i) (a i) = a i • (Finsupp.single (b i) 1 : PathAlgebra ℚ V) := by
      simp [Finsupp.smul_single]
    rw [he,map_smul,hF,smul_smul]
  rw [fourWrite,map_sum]
  simp_rw [hterm]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (a 0*c 0) • x + ((a 1*c 1) • y +
        ((a 2*c 2) • (x+y) + ((a 3*c 3) • (x+(5:ℚ) • y) + 0))) =
    (a 0*c 0+a 2*c 2+a 3*c 3) • x +
      (a 1*c 1+a 2*c 2+5*a 3*c 3) • y
  module


/-- In an admissible signed-unit presentation with cubic arrow paths killed,
four paths with the specified independent axes and scaled products cannot
be exactly the degree-two endpoint cut. -/
lemma fourBranch_obstruction_of_linear_map
    (I : TwoSidedIdeal (PathAlgebra ℚ V)) (hI : IsAdmissible I)
    (hcoeff : HasCoeffIn01Neg1 I) (h3 : idealPow (arrowIdeal ℚ V) 3 ≤ I)
    (u v : V) (b : Fin 4 ↪ P V)
    (hb : ∀ p : P V, (len p = 2 ∧ p.1 = u ∧ p.2.1 = v) ↔ p ∈ Set.range b)
    (c : Fin 4 → ℚ) (hc : ∀ i, c i ≠ 0)
    (x y : A) (hxy : ∀ a b : ℚ, a • x + b • y = 0 → a = 0 ∧ b = 0)
    (F : PathAlgebra ℚ V →ₗ[ℚ] A) (hker : ∀ r, F r = 0 ↔ r ∈ I)
    (hF : ∀ i, F (Finsupp.single (b i) 1) = c i • fourAxis x y i) : False := by
  classical
  let M := OMA.S_mo_369804.FourBranch.scaledMap (c 0) (c 1) (c 2) (c 3)
  have hk (a : Fin 4 → ℚ) : F (fourWrite b a) = 0 ↔ a ∈ M.ker := by
    rw [LinearMap.mem_ker, fourWrite_map_combination b c x y F hF]
    change (M a 0) • x + (M a 1) • y = 0 ↔ M a = 0
    constructor
    · intro hz
      obtain ⟨h₀,h₁⟩ := hxy _ _ hz
      funext j
      fin_cases j
      · exact h₀
      · exact h₁
    · intro hz
      rw [hz]
      simp
  obtain ⟨S,hunit,hspan⟩ := degreeTwo_span I hI hcoeff u v
  refine OMA.S_mo_369804.FourBranch.scalingObstruction
    (c 0) (c 1) (c 2) (c 3) (hc 0) (hc 1) (hc 2) (hc 3) ?_
  refine ⟨fourRead b '' S, ?_, ?_⟩
  · rintro _ ⟨s,hs,rfl⟩ i
    exact (hunit s hs).2 (b i)
  · change Submodule.span ℚ (fourRead b '' S) = M.ker
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨s,hs,rfl⟩
      apply (hk _).mp
      rw [fourWrite_read_of_fixed u v b hb s ((hunit s hs).1)]
      apply (hker _).mpr
      have hs' : s ∈ (Submodule.span ℚ S : Set _) := Submodule.subset_span hs
      rw [hspan] at hs'
      obtain ⟨r,hr,rfl⟩ := hs'
      exact degreeTwo_cut_mem_of_cube I hI h3 u v hr
    · intro a ha
      have hr : fourWrite b a ∈ I := (hker _).mp ((hk _).mpr ha)
      have hmem : fourWrite b a ∈ (Submodule.span ℚ S : Set _) := by
        rw [hspan]
        exact ⟨fourWrite b a,hr,fourWrite_fixed u v b hb a⟩
      rw [← Submodule.map_span]
      exact ⟨fourWrite b a,hmem,fourRead_write b a⟩

end FourBranchObstruction

section FourBranchEquiv

variable {V : Type} [Fintype V] [DecidableEq V] [Quiver V]
variable {A : Type} [Ring A] [Algebra ℚ A]

/-- Passing through a quotient-algebra equivalence supplies the exact
vanishing criterion needed by the four-branch obstruction. -/
lemma fourBranch_obstruction_of_algEquiv
    (I : TwoSidedIdeal (PathAlgebra ℚ V)) (hI : IsAdmissible I)
    (hcoeff : HasCoeffIn01Neg1 I) (h3 : idealPow (arrowIdeal ℚ V) 3 ≤ I)
    (u v : V) (b : Fin 4 ↪ P V)
    (hb : ∀ p : P V, (len p = 2 ∧ p.1 = u ∧ p.2.1 = v) ↔ p ∈ Set.range b)
    (c : Fin 4 → ℚ) (hc : ∀ i, c i ≠ 0)
    (x y : A) (hxy : ∀ a b : ℚ, a • x + b • y = 0 → a = 0 ∧ b = 0)
    (e : QuotAlg I ≃ₐ[ℚ] A)
    (he : ∀ i, e (I.ringCon.mk' (Finsupp.single (b i) 1)) =
      c i • fourAxis x y i) : False := by
  let mk : PathAlgebra ℚ V →ₐ[ℚ] QuotAlg I :=
    { toRingHom := I.ringCon.mk'
      commutes' _ := rfl }
  let F := e.toLinearMap.comp mk.toLinearMap
  refine fourBranch_obstruction_of_linear_map I hI hcoeff h3 u v b hb c hc x y hxy F ?_ he
  intro r
  change e (I.ringCon.mk' r) = 0 ↔ r ∈ I
  rw [← mk_eq_zero_iff I r]
  constructor
  · intro h
    exact e.injective (h.trans e.map_zero.symm)
  · intro h
    rw [h,map_zero]

end FourBranchEquiv


section FourBranchConcreteCorner

variable {W : Type} [Fintype W] [DecidableEq W] [Quiver W]

lemma cornerProduct_fourAxis (i : Fin 4) :
    cornerProduct (retainedBranch i) = fourAxis (cornerProduct 0) (cornerProduct 1) i := by
  fin_cases i
  · rfl
  · rfl
  · exact cornerProduct_two
  · change cornerProduct 3 = cornerProduct 0 + (5 : ℚ) • cornerProduct 1
    calc
      cornerProduct 3 = cornerProduct 0 + (5 : ℕ) • cornerProduct 1 := cornerProduct_three
      _ = cornerProduct 0 + (5 : ℚ) • cornerProduct 1 := by
        have hs : (5 : ℚ) • cornerProduct 1 = (5 : ℕ) • cornerProduct 1 := by
          simpa only [Nat.cast_ofNat] using Nat.cast_smul_eq_nsmul ℚ 5 (cornerProduct 1)
        exact congrArg (fun z : ConcreteCorner => cornerProduct 0 + z) hs.symm

/-- The final obstruction once the four degree-two paths and their four
nonzero scaled product images have been identified. -/
lemma fourBranch_admissible_obstruction
    (J : TwoSidedIdeal (PathAlgebra ℚ W)) (hJ : IsAdmissible J)
    (hcoeff : HasCoeffIn01Neg1 J) (h3 : idealPow (arrowIdeal ℚ W) 3 ≤ J)
    (u v : W) (b : Fin 4 ↪ P W)
    (hb : ∀ p : P W, (len p = 2 ∧ p.1 = u ∧ p.2.1 = v) ↔ p ∈ Set.range b)
    (c : Fin 4 → ℚ) (hc : ∀ i, c i ≠ 0)
    (e : QuotAlg J ≃ₐ[ℚ] ConcreteCorner)
    (he : ∀ i, e (J.ringCon.mk' (Finsupp.single (b i) 1)) =
      c i • cornerProduct (retainedBranch i)) : False := by
  refine fourBranch_obstruction_of_algEquiv J hJ hcoeff h3 u v b hb c hc
    (cornerProduct 0) (cornerProduct 1) cornerProduct_axis_independent e ?_
  intro i
  rw [he i, cornerProduct_fourAxis]

end FourBranchConcreteCorner


universe u_present

theorem solution_proof : ¬ (
    ∀ (K : Type) [Field K]
      (V : Type) [Fintype V] [DecidableEq V] [Quiver V]
      [∀ u v : V, Finite (u ⟶ v)]
      (I : TwoSidedIdeal (PathAlgebra K V)),
      IsAdmissible I →
      HasCoeffIn01Neg1 I →
      ∀ (e : QuotAlg I) (he : IsBasicIdempotent (QuotAlg I) e),
        ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V') (_ : Quiver.{u_present, 0} V')
          (_ : ∀ u v : V', Finite (u ⟶ v)) (I' : TwoSidedIdeal (PathAlgebra K V')),
          IsAdmissible I' ∧ HasCoeffIn01Neg1 I' ∧
            Nonempty (CornerAlg (QuotAlg I) e he.1 ≃ₐ[K] QuotAlg I')) := by
  intro h
  letI : ∀ a b : BranchV, Finite (a ⟶ b) := fun a b => by
    letI : Subsingleton (a ⟶ b) := ⟨by
      intro x y
      change PLift (height b = height a + 1) at x y
      cases x
      cases y
      rfl⟩
    exact Finite.of_subsingleton
  obtain ⟨W, fW, dW, qW, aW, J, hJ, hc, ⟨E⟩⟩ :=
    h ℚ BranchV sourceIdeal sourceIdeal_admissible sourceIdeal_signedUnit
      cornerIdempotent concrete_corner_basic
  letI : Fintype W := fW
  letI : DecidableEq W := dW
  letI : Quiver W := qW
  letI : ∀ a b : W, Finite (a ⟶ b) := aW
  obtain ⟨σ,E',hE⟩ := actual_corner_vertex_match J hJ E
  have h₃ := presenting_arrow_cube_le J hJ σ E' hE
  let t := presenting_branchEmbed J hJ σ E' hE
  have ht := presenting_branchEmbed_characterization J hJ σ E' hE
  choose c hc₀ hc' using presenting_branch_scale J hJ σ E' hE
  exact fourBranch_admissible_obstruction J hJ hc h₃
    (σ cornerSource) (σ cornerSink) t ht c hc₀ E'.symm hc'

end OMA.S_mo_369804

open OMA.S_mo_369804 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369804.main) := by
  exact solution_proof
