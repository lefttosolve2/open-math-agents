import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2

/- Reduction of wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R2.H2.
   Credit: @rautej1

The two inputs concern only real Euclidean correlations of the selected
trace, on local sets. Neither mentions a complex continuation or a bound.
The proof gives a pointwise square bound by a product of two diagonal
Euclidean correlations. This in turn supplies local integrable domination.
See the parent reduction by @Eloitor (PR 263520) for the application.
-/


open Filter Set Metric Complex Topology Finset
open scoped ComplexOrder ComplexConjugate

namespace HankelTransfer

/-!
# Reflection positivity from a real open germ

A holomorphic matrix kernel on the right half-plane with Hankel positivity
on any nonempty open patch of positive real half-times is positive on the
*whole* half-plane (conjugating the first time). The sharp two-label bound
uses only two real diagonal values at the given real part. No growth
assumption, Fourier transform or spectral representation is used.

For related background on scalar holomorphic positive definite functions
see J. Buescu and A. C. Paixão, arXiv:1801.09537. The proof here uses
finite differences, an absolutely summable double Taylor expansion and
propagation along real diameters.
-/

lemma real_germ {P : ℂ → Prop} {a : ℝ} (h : ∀ᶠ t : ℝ in 𝓝 a, P t) :
    ∃ᶠ z : ℂ in 𝓝[≠] (a : ℂ), P z := by
  have H : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] a) (𝓝[≠] (a : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ a)
    exact fun e => ht (ofReal_injective e)
  exact H.frequently (h.filter_mono nhdsWithin_le_nhds).frequently

/-- Only the germ in the real center and real gap is used.
One identity theorem in each variable gives the whole tube. -/
lemma stationary {G : ℂ → ℂ → ℂ}
    (hu : ∀ s : ℂ, 0 < s.re → Differentiable ℂ (fun u => G u s))
    (hd : ∀ u, DifferentiableOn ℂ (G u) {z | 0 < z.re})
    {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ t : ℝ in 𝓝 a, ∀ᶠ v : ℝ in 𝓝 0, G ↑v ↑t = G 0 ↑t)
    (u s : ℂ) (hs : 0 < s.re) : G u s = G 0 s := by
  have op : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  refine ((hd u).analyticOnNhd op).eqOn_of_preconnected_of_frequently_eq
    ((hd 0).analyticOnNhd op) (convex_halfSpace_re_gt 0).isPreconnected
    (show (a : ℂ) ∈ {z : ℂ | 0 < z.re} by simpa using ha) ?_ hs
  apply real_germ
  filter_upwards [h, Ioi_mem_nhds ha] with t ht ht'
  have hc : (fun v => G v ↑t) = (fun _ => G 0 ↑t) := by
    apply ((hu t (by simpa using ht')).differentiableOn.analyticOnNhd isOpen_univ
      ).eq_of_frequently_eq analyticOnNhd_const (z₀ := ((0 : ℝ) : ℂ))
    exact real_germ ht
  exact congrFun hc u


/-- The diagonal second difference with both arguments shifted forward.
We use analytic removal at the diagonal twice, so no Taylor remainder
interchange with a Gram sum is needed. -/
lemma forward_second {f : ℂ → ℂ} {U : Set ℂ} (hop : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {x : ℂ} (hx : x ∈ U) :
    Tendsto (fun h : ℝ => (f (x + h + h) - 2 * f (x + h) + f x) / (h : ℂ)^2)
      (𝓝[>] 0) (𝓝 (deriv (deriv f) x)) := by
  let g := dslope f x
  have hxU := hop.mem_nhds hx
  have hg : DifferentiableOn ℂ g U := (Complex.differentiableOn_dslope hxU).2 hf
  have first : deriv f =ᶠ[𝓝 x] fun y => g y + (y - x) * deriv g y := by
    filter_upwards [hxU] with y hy
    have d := (((hasDerivAt_id' y).sub_const x).fun_mul
      (hg.differentiableAt (hop.mem_nhds hy)).hasDerivAt).add_const (f x)
    have eq : (fun z => (z - x) * g z + f x) = f := by
      funext z
      rw [← smul_eq_mul, show g = dslope f x from rfl, sub_smul_dslope, sub_add_cancel]
    rw [eq] at d
    simpa using d.deriv
  have hd := (hg.differentiableAt hxU).hasDerivAt
  have snd : deriv (deriv f) x = 2 * deriv g x := by
    rw [first.deriv_eq]
    have d := hd.fun_add (((hasDerivAt_id' x).sub_const x).fun_mul
      ((hg.deriv hop).differentiableAt hxU).hasDerivAt)
    simpa [two_mul] using d.deriv
  let r := dslope g x
  have hr : ContinuousAt r x := continuousAt_dslope_same.mpr (hg.differentiableAt hxU)
  have hc : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  have h1 : Tendsto (fun h : ℝ => x + (h : ℂ)) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add hc
  have h2 : Tendsto (fun h : ℝ => x + (h : ℂ) + h) (𝓝[>] 0) (𝓝 x) := by
    simpa using h1.add hc
  have lim := ((hr.tendsto.comp h2).const_mul 4).sub ((hr.tendsto.comp h1).const_mul 2)
  have er : 4 * r x - 2 * r x = deriv (deriv f) x := by
    rw [snd, show r = dslope g x from rfl, dslope_same]
    ring
  rw [er] at lim
  have expand (y : ℂ) : f y = f x + (y - x) * (g x + (y - x) * r y) := by
    have a : (y - x) * g y = f y - f x := sub_smul_dslope f x y
    have b : (y - x) * r y = g y - g x := sub_smul_dslope g x y
    rw [b, add_sub_cancel, a, add_sub_cancel]
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  simp only [Function.comp_apply]
  rw [expand (x + h + h), expand (x + h)]
  field_simp
  ring

lemma forward_first {f : ℂ → ℂ} {x : ℂ} (hf : DifferentiableAt ℂ f x) :
    Tendsto (fun h : ℝ => (f (x+h) - f x) / (h : ℂ)) (𝓝[>] 0) (𝓝 (deriv f x)) := by
  have hc : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  have h1 : Tendsto (fun h : ℝ => x + (h : ℂ)) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add hc
  have L := (continuousAt_dslope_same.mpr hf).tendsto.comp h1
  rw [dslope_same] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  simp [dslope_of_ne _ (show x + (h : ℂ) ≠ x by simpa using hn),
    slope_def_field, div_eq_mul_inv]


lemma iter_holomorphic {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.re}) (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k f) {z | 0 < z.re} := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv (isOpen_lt continuous_const continuous_re)

/-- A zeroth-order label is retained. A positive-order label uses
opposite real weights at times a step apart. -/
lemma forward_entry {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.re}) (m n : ℕ)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (c d : ℂ) :
    let W := fun (k : ℕ) (h : ℝ) (s : Bool) =>
      if k = 0 then (if s then (0 : ℂ) else 1)
      else if s then (h : ℂ)⁻¹ else -(h : ℂ)⁻¹
    Tendsto (fun h : ℝ => ∑ u : Bool, ∑ v : Bool,
      conj (c * W m h u) * (d * W n h v) *
        iteratedDeriv (m - 1 + (n - 1)) f
          (↑(a + (if u then h else 0)) + ↑(b + (if v then h else 0))))
      (𝓝[>] 0) (𝓝 (conj c * d * iteratedDeriv (m + n) f (↑a + ↑b))) := by
  intro W
  have hx : (↑a + ↑b : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    simpa using add_pos ha hb
  have hop : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have one (k : ℕ) := (forward_first
    ((iter_holomorphic hf k).differentiableAt (hop.mem_nhds hx))).const_mul (conj c * d)
  have both (k : ℕ) := (forward_second hop (iter_holomorphic hf k) hx).const_mul (conj c * d)
  have ar (h : ℝ) : (↑a + (h : ℂ)) + ↑b = ↑a + ↑b + (h : ℂ) := by ring
  have al (h : ℝ) : (↑a : ℂ) + (↑b + (h : ℂ)) = ↑a + ↑b + (h : ℂ) := by ring
  have ab (h : ℝ) : (↑a + (h : ℂ)) + (↑b + (h : ℂ)) = ↑a + ↑b + h + h := by ring
  cases m with
  | zero =>
    cases n with
    | zero =>
      simp [W]
    | succ n =>
      rw [zero_add, iteratedDeriv_succ]
      apply (one n).congr'
      filter_upwards with h
      simp [W, al, div_eq_mul_inv]
      ring
  | succ m =>
    cases n with
    | zero =>
      rw [Nat.add_zero, iteratedDeriv_succ]
      apply (one m).congr'
      filter_upwards with h
      simp [W, ar, div_eq_mul_inv]
      ring
    | succ n =>
      rw [show m.succ + n.succ = m+n+1+1 by omega, iteratedDeriv_succ, iteratedDeriv_succ]
      apply (both (m+n)).congr'
      filter_upwards with h
      simp [W, ar, al, ab, div_eq_mul_inv]
      ring


/-- Group the two independent Taylor indices by total degree. -/
lemma diagonal_sum {R : Type} [Field R] [CharZero R] (D : ℕ → R)
    (u v : R) (n : ℕ) :
    (∑ p ∈ antidiagonal n, u^p.1 / (p.1.factorial : R) *
      (v^p.2 / (p.2.factorial : R)) * D (p.1 + p.2)) =
      (n.factorial : R)⁻¹ * ((u + v)^n * D n) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => u^i / (i.factorial : R) * (v^j / (j.factorial : R)) * D (i+j)),
    add_pow, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : (n.choose i : R) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have h1 : (i.factorial : R) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have h2 : ((n-i).factorial : R) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-i)
  have h3 : (n.factorial : R) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [Nat.add_sub_of_le h]
  field_simp
  linear_combination -(u^i) * v^(n-i) * D n * he

lemma diagonal_hasSum (A : ℕ × ℕ → ℂ) {a : ℂ}
    (h : HasSum (fun n : ℕ => ∑ p ∈ antidiagonal n, A p) a)
    (hb : Summable (fun n : ℕ => ∑ p ∈ antidiagonal n, ‖A p‖)) :
    HasSum A a := by
  let e := HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hf : Summable (A ∘ e) := by
    apply Summable.of_norm
    apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    convert hb using 1
    funext n
    rw [tsum_fintype]
    exact Finset.sum_attach (antidiagonal n) (fun p => ‖A p‖)
  have hs : Summable A := e.summable_iff.mp hf
  suffices (∑' i, A i) = a by rw [← this]; exact hs.hasSum
  rw [← e.tsum_eq A]
  change ∑' i, (A ∘ e) i = a
  rw [hf.tsum_sigma' (fun _ => (hasSum_fintype _).summable), ← h.tsum_eq]
  apply tsum_congr
  intro n
  rw [tsum_fintype]
  exact Finset.sum_attach (antidiagonal n) A

lemma tendsto_squares :
    Tendsto (fun n : ℕ => (range n) ×ˢ (range n)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro s
  filter_upwards [tendsto_finset_range.eventually (eventually_ge_atTop (s.image Prod.fst)),
    tendsto_finset_range.eventually (eventually_ge_atTop (s.image Prod.snd))] with n ha hb
  intro p hp
  exact mem_product.mpr ⟨ha (mem_image_of_mem _ hp), hb (mem_image_of_mem _ hp)⟩


/-- Absolute double Taylor expansion on the diamond of convergence. -/
lemma double_taylor {f : ℂ → ℂ} {x : ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (ball x r))
    (u v : ℂ) (h : ‖u‖ + ‖v‖ < r) :
    Tendsto (fun n : ℕ => ∑ i ∈ range n, ∑ j ∈ range n,
      u^i / (i.factorial : ℂ) * (v^j / (j.factorial : ℂ)) * iteratedDeriv (i+j) f x)
      atTop (𝓝 (f (x + (u+v)))) := by
  let D (n : ℕ) := iteratedDeriv n f x
  let A (p : ℕ × ℕ) := u^p.1 / (p.1.factorial : ℂ) * (v^p.2 / (p.2.factorial : ℂ)) *
    D (p.1 + p.2)
  have he (z : ℂ) (hz : ‖z‖ < r) :
      HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * (z^n * D n)) (f (x+z)) := by
    have mem : x + z ∈ ball x r := by simpa [mem_ball, dist_eq_norm] using hz
    simpa [D, smul_eq_mul] using Complex.hasSum_taylorSeries_on_ball hf mem
  have ha : HasSum A (f (x + (u+v))) := by
    apply diagonal_hasSum
    · simp_rw [A, diagonal_sum D u v]
      exact he _ (lt_of_le_of_lt (norm_add_le u v) h)
    · have hpos := add_nonneg (norm_nonneg u) (norm_nonneg v)
      have hd := (he ↑(‖u‖ + ‖v‖) (by rwa [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hpos])).summable.norm
      convert hd using 1
      funext n
      simp only [A, norm_mul, norm_div, norm_pow, norm_inv, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
      exact diagonal_sum (fun k => ‖D k‖) ‖u‖ ‖v‖ n
  have hh : Tendsto (fun t : Finset (ℕ × ℕ) => ∑ p ∈ t, A p) atTop
      (𝓝 (f (x + (u+v)))) := ha
  simpa only [Function.comp_def, Finset.sum_product, A, D] using hh.comp tendsto_squares


/-- The order on complex numbers records vanishing imaginary part.
Four tests first give Hermitian symmetry, then the determinant gives
the sharp bound, including the case of a zero diagonal entry. -/
lemma two_square {a b c d : ℂ}
    (h : ∀ u v : ℂ, 0 ≤ (conj u * u * a + conj u * v * b) +
      (conj v * u * c + conj v * v * d)) :
    ‖b‖^2 ≤ a.re * d.re := by
  have ha := (Complex.nonneg_iff.mp (h 1 0)).2
  have hd := (Complex.nonneg_iff.mp (h 0 1)).2
  have h1 := (Complex.nonneg_iff.mp (h 1 1)).2
  have hi := (Complex.nonneg_iff.mp (h 1 I)).2
  simp at ha hd h1 hi
  have he : c = conj b := by
    apply Complex.ext <;> simp <;> linarith
  subst c
  have haa : conj a = a := by apply Complex.ext <;> simp; linarith
  have hdd : conj d = d := by apply Complex.ext <;> simp; linarith
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; conj b, d]
  have hm : M.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [M, haa, hdd]
    · intro v
      convert h (v 0) (v 1) using 1
      simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
  have H := (Complex.nonneg_iff.mp hm.det_nonneg).1
  rw [show M = !![a, b; conj b, d] from rfl, Matrix.det_fin_two_of] at H
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [mul_re] at H
  nlinarith


variable {X : Type} {F : X → X → ℂ → ℂ}
  (hf : ∀ p q, DifferentiableOn ℂ (F p q) {z | 0 < z.re})
  {S : Set ℝ} (ho : IsOpen S) (hs : ∀ t ∈ S, 0 < t)
  (hp : ∀ (A : Type) [Fintype A] (p : A → X) (t : A → ℝ) (c : A → ℂ),
    (∀ i, t i ∈ S) →
    0 ≤ ∑ i, ∑ j, conj (c i) * c j * F (p i) (p j) (↑(t i) + ↑(t j)))

include hf ho hs hp


/-- Positivity of every finite collection of jets, with independent
derivative orders and real half-times attached to the labels. -/
lemma positive_jets (N : ℕ) (A : Type) [Fintype A] (p : A → X)
    (t : A → ℝ) (c : A → ℂ) (m : A → ℕ) (ht : ∀ i, t i ∈ S) (hm : ∀ i, m i ≤ N) :
    0 ≤ ∑ i, ∑ j, conj (c i) * c j *
      iteratedDeriv (m i + m j) (F (p i) (p j)) (↑(t i) + ↑(t j)) := by
  induction N generalizing A with
  | zero =>
    have hz (i) := Nat.eq_zero_of_le_zero (hm i)
    simpa [hz] using hp A p t c ht
  | succ N ih =>
    let W := fun (k : ℕ) (h : ℝ) (s : Bool) =>
      if k = 0 then (if s then (0 : ℂ) else 1)
      else if s then (h : ℂ)⁻¹ else -(h : ℂ)⁻¹
    let P (i : A × Bool) := p i.1
    let T (h : ℝ) (i : A × Bool) := t i.1 + (if i.2 then h else 0)
    let C (h : ℝ) (i : A × Bool) := c i.1 * W (m i.1) h i.2
    let M (i : A × Bool) := m i.1 - 1
    let E (h : ℝ) (i j : A × Bool) :=
      conj (C h i) * C h j * iteratedDeriv (M i + M j)
        (F (P i) (P j)) (↑(T h i) + ↑(T h j))
    have L : Tendsto (fun h => ∑ i : A, ∑ j : A, ∑ u : Bool, ∑ v : Bool,
        E h (i,u) (j,v)) (𝓝[>] 0) (𝓝 (∑ i, ∑ j, conj (c i) * c j *
          iteratedDeriv (m i + m j) (F (p i) (p j)) (↑(t i) + ↑(t j)))) := by
      apply tendsto_finsetSum
      intro i _
      apply tendsto_finsetSum
      intro j _
      exact forward_entry (hf (p i) (p j)) (m i) (m j) (t i) (t j)
        (hs _ (ht i)) (hs _ (ht j)) (c i) (c j)
    apply ge_of_tendsto L
    have small : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, t i + h ∈ S := by
      rw [Filter.eventually_all]
      intro i
      have ht0 : t i + 0 ∈ S := by simpa using ht i
      exact ((continuous_const.add continuous_id).continuousWithinAt
        (x := (0 : ℝ)) (s := Ioi 0)).eventually (ho.mem_nhds ht0)
    filter_upwards [small] with h hh
    have hT (i) : T h i ∈ S := by
      unfold T
      split
      · exact hh _
      · simpa using ht i.1
    have hM (i) : M i ≤ N := Nat.sub_le_iff_le_add.mpr (hm i.1)
    have Q : 0 ≤ ∑ i, ∑ j, E h i j := ih (A × Bool) P (T h) (C h) M hT hM
    simp only [Fintype.sum_prod_type] at Q
    convert Q using 1
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm


/-- Continue reflection positivity from positive real half-times
to any finite set of points of a disk tangent to the imaginary axis. -/
lemma positive_disk (x : ℝ) (hx : x ∈ S)
    (A : Type) [Fintype A] (p : A → X) (u c : A → ℂ) (hu : ∀ i, ‖u i‖ < x) :
    0 ≤ ∑ i, ∑ j, conj (c i) * c j *
      F (p i) (p j) ((↑x + ↑x) + (conj (u i) + u j)) := by
  let y : ℂ := ↑x + ↑x
  have sub : ball y (x+x) ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    rw [mem_ball, dist_comm, dist_eq_norm] at hz
    have e := lt_of_le_of_lt (re_le_norm (y-z)) hz
    simp [y] at e
    change 0 < z.re
    linarith
  let W (i : A) (k : ℕ) := (u i)^k / (k.factorial : ℂ)
  let E (i j : A) (k l : ℕ) := conj (c i * W i k) * (c j * W j l) *
    iteratedDeriv (k+l) (F (p i) (p j)) y
  have L (i j : A) : Tendsto (fun n : ℕ => ∑ k ∈ range n, ∑ l ∈ range n, E i j k l)
      atTop (𝓝 (conj (c i) * c j * F (p i) (p j) (y + (conj (u i) + u j)))) := by
    have h := double_taylor ((hf (p i) (p j)).mono sub) (conj (u i)) (u j)
      (by rw [norm_conj]; exact add_lt_add (hu i) (hu j))
    apply (h.const_mul (conj (c i) * c j)).congr'
    filter_upwards with n
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    simp only [E, W, map_mul, map_div₀, map_pow, map_natCast]
    ring
  apply ge_of_tendsto (tendsto_finsetSum univ fun i _ =>
    tendsto_finsetSum univ (fun j _ => L i j))
  filter_upwards with n
  let P (i : A × Fin n) := p i.1
  let C (i : A × Fin n) := c i.1 * W i.1 i.2
  have h : 0 ≤ ∑ i : A × Fin n, ∑ j : A × Fin n, E i.1 j.1 i.2 j.2 :=
    positive_jets hf ho hs hp n _ P (fun _ => x) C (fun i => (i.2 : ℕ)) (fun _ => hx)
      (fun i => i.2.isLt.le)
  simp only [Fintype.sum_prod_type] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Fin.sum_univ_eq_sum_range]



/-- The real diameter of the disk enlarges the original test set. -/
lemma positive_diameter (x : ℝ) (hx : x ∈ S) (A : Type) [Fintype A]
    (p : A → X) (t : A → ℝ) (c : A → ℂ) (ht : ∀ i, t i ∈ Ioo 0 (x+x)) :
    0 ≤ ∑ i, ∑ j, conj (c i) * c j * F (p i) (p j) (↑(t i) + ↑(t j)) := by
  have hw (i) : ‖(↑(t i - x) : ℂ)‖ < x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [(ht i).1, (ht i).2]
  have h := positive_disk hf ho hs hp x hx A p (fun i => ↑(t i - x)) c hw
  have e (i j : A) : (↑x + ↑x) + (conj ↑(t i - x) + ↑(t j - x)) =
      (↑(t i) + ↑(t j) : ℂ) := by rw [conj_ofReal, ofReal_sub, ofReal_sub]; ring
  simpa only [e] using h

/-- An open germ of positive Hankel tests suffices. Iteratively
enlarge the real interval before taking an arbitrary complex disk. -/
theorem positive_line (hne : S.Nonempty) (A : Type) [Fintype A] (p : A → X)
    (t : A → ℝ) (c : A → ℂ) (ht : ∀ i, t i ∈ Set.Ioi 0) :
    0 ≤ ∑ i, ∑ j, conj (c i) * c j * F (p i) (p j) (↑(t i) + ↑(t j)) := by
  obtain ⟨x, hx⟩ := hne
  have hpos := hs x hx
  let R (n : ℕ) := ((n : ℝ) + 2) * x
  have G (n : ℕ) (B : Type) [Fintype B] (q : B → X) (s : B → ℝ) (w : B → ℂ)
      (h : ∀ i, s i ∈ Ioo 0 (R n)) :
      0 ≤ ∑ i, ∑ j, conj (w i) * w j * F (q i) (q j) (↑(s i) + ↑(s j)) := by
    induction n generalizing B with
    | zero =>
      apply positive_diameter hf ho hs hp x hx B q s w
      simpa [R, two_mul] using h
    | succ n ih =>
      have hn : 0 ≤ (n : ℝ) * x := by positivity
      have mid : R (n+1) / 2 ∈ Ioo 0 (R n) := by
        simp only [Set.mem_Ioo, R, Nat.cast_add, Nat.cast_one]
        constructor <;> linarith
      refine positive_diameter hf isOpen_Ioo (fun _ ht => ht.1) ih _ mid B q s w ?_
      simpa using h
  obtain ⟨b, hb⟩ := (Set.finite_range t).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt (b / x)
  rw [div_lt_iff₀ hpos] at hn
  exact G n A p t c fun i =>
    ⟨ht i, (hb (Set.mem_range_self i)).trans_lt (by unfold R; linarith)⟩

omit hf ho hs hp in
/-- Every finite subset of the right half-plane lies in such a disk. -/
lemma common_disk {A : Type} [Fintype A] (z : A → ℂ) (hz : ∀ i, 0 < (z i).re) :
    ∃ x : ℝ, 0 < x ∧ ∀ i, ‖z i - (x : ℂ)‖ < x := by
  obtain ⟨b, hb⟩ := (Set.finite_range (fun i => ‖z i‖^2 / (2 * (z i).re))).bddAbove
  let x := max b 0 + 1
  have hx : 0 < x := by unfold x; linarith [le_max_right b 0]
  refine ⟨x, hx, fun i => ?_⟩
  have bound : ‖z i‖^2 / (2 * (z i).re) < x := by
    exact lt_of_le_of_lt (hb (Set.mem_range_self i)) (by unfold x; linarith [le_max_left b 0])
  rw [div_lt_iff₀ (by linarith [hz i] : 0 < 2 * (z i).re)] at bound
  apply lt_of_pow_lt_pow_left₀ 2 hx.le
  rw [Complex.sq_norm, Complex.normSq_apply] at bound ⊢
  simp only [sub_re, sub_im, ofReal_re, ofReal_im]
  nlinarith

/-- Holomorphic continuation preserves the full matrix of Hankel
quadratic form inequalities with conjugation in the first variable. -/
theorem positive_halfPlane (hne : S.Nonempty) (A : Type) [Fintype A] (p : A → X) (z c : A → ℂ)
    (hz : ∀ i, 0 < (z i).re) :
    0 ≤ ∑ i, ∑ j, conj (c i) * c j * F (p i) (p j) (conj (z i) + z j) := by
  obtain ⟨x, hx, hd⟩ := common_disk z hz
  have h := positive_disk hf isOpen_Ioi (fun _ ht => ht) (positive_line hf ho hs hp hne) x hx A p (fun i => z i - ↑x) c hd
  have e (i j : A) : (↑x + ↑x) + (conj (z i - ↑x) + (z j - ↑x)) =
      conj (z i) + z j := by rw [map_sub, conj_ofReal]; ring
  simpa only [e] using h


/-- The diagonal controls the continuation at *all* heights of the
vertical line, with no growth assumption and no spectral representation. -/
theorem vertical_bound (hne : S.Nonempty) (p q : X) (s : ℂ) (hpos : 0 < s.re) :
    ‖F p q s‖^2 ≤ (F p p ↑s.re).re * (F q q ↑s.re).re := by
  apply two_square (c := F q p (conj s))
  intro u v
  let z : Fin 2 → ℂ := ![conj s / 2, s / 2]
  have hz : ∀ i, 0 < (z i).re := by
    intro i
    fin_cases i <;> simp [z] <;> linarith
  have H := positive_halfPlane hf ho hs hp hne (Fin 2) ![p,q] z ![u,v] hz
  have h2 : conj (2 : ℂ) = 2 := by
    rw [← one_add_one_eq_two, map_add, map_one]
  have diag0 : conj (z 0) + z 0 = ↑s.re := by
    simp [z, h2]
    apply Complex.ext <;> simp
    ring
  have diag1 : conj (z 1) + z 1 = ↑s.re := by
    simp [z, h2]
    apply Complex.ext <;> simp
    ring
  have cross : conj (z 0) + z 1 = s := by simp [z, h2]
  have back : conj (z 1) + z 0 = conj s := by simp [z, h2]
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    diag0, diag1, cross, back] using H

end HankelTransfer


open Filter Set Metric Complex Topology MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2_H2_R1


/-- Local stationarity of the Euclidean selected trace pair. No common
neighborhood or reference gap is required as the spatial points vary. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    let P := fun (p : Space) (t : ℝ) => (WithLp.toLp 2
      (Fin.snoc (α := fun _ : Fin 4 => ℝ) (fun j => p j) t) : Spacetime)
    let Q := fun (p q : Space) (a b : ℝ) =>
      T.correlation (some T.selected) (fun _ : Fin 2 => ⟨4,T.centeredTrace⟩)
        (WithLp.toLp 2 ![P p a, P q b])
    ∀ p q, ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in 𝓝 d, ∀ᶠ u : ℝ in 𝓝 0,
      Q p q (u - t/2) (u + t/2) = Q p q (0 - t/2) (0 + t/2)

/-- Reflection positivity tests on just two spatial sites and a nonempty
open patch of positive Euclidean half-times, allowed to depend on the sites.
The complex order means the sum is real and nonnegative. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    let P := fun (p : Space) (t : ℝ) => (WithLp.toLp 2
      (Fin.snoc (α := fun _ : Fin 4 => ℝ) (fun j => p j) t) : Spacetime)
    let Q := fun (p q : Space) (a b : ℝ) =>
      T.correlation (some T.selected) (fun _ : Fin 2 => ⟨4,T.centeredTrace⟩)
        (WithLp.toLp 2 ![P p a, P q b])
    ∀ p : Fin 2 → Space, ∃ S : Set ℝ, IsOpen S ∧ S.Nonempty ∧ (∀ t ∈ S, 0 < t) ∧
      ∀ (A : Type) [Fintype A] (l : A → Fin 2) (t : A → ℝ) (c : A → ℂ),
        (∀ i, t i ∈ S) → 0 ≤ ∑ i, ∑ j, conj (c i) * c j *
          Q (p (l i)) (p (l j)) (-(t i)) (t j)


/-- The diagonal bound in coordinates (complex center, complex gap). -/
lemma diagonal_control (Q : Space → Space → ℝ → ℝ → ℂ)
    (G : Space → Space → ℂ → ℂ → ℂ)
    (root : ∀ p q (u t : ℝ), 0 < t →
      G p q ↑u ↑t = Q p q (u - t/2) (u + t/2))
    (hu : ∀ p q (s : ℂ), 0 < s.re → Differentiable ℂ (fun u => G p q u s))
    (hd : ∀ p q u, DifferentiableOn ℂ (G p q u) {z | 0 < z.re})
    (hstat : ∀ p q, ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in 𝓝 d, ∀ᶠ u : ℝ in 𝓝 0,
      Q p q (u - t/2) (u + t/2) = Q p q (0 - t/2) (0 + t/2))
    (hpos : ∀ p : Fin 2 → Space, ∃ S : Set ℝ, IsOpen S ∧ S.Nonempty ∧ (∀ t ∈ S, 0 < t) ∧
      ∀ (A : Type) [Fintype A] (l : A → Fin 2) (t : A → ℝ) (c : A → ℂ),
        (∀ i, t i ∈ S) → 0 ≤ ∑ i, ∑ j, conj (c i) * c j *
          Q (p (l i)) (p (l j)) (-(t i)) (t j))
    (p q : Space) (u s : ℂ) (hs : 0 < s.re) :
    ‖G p q u s‖^2 ≤
      (Q p p (0 - s.re/2) (0 + s.re/2)).re * (Q q q (0 - s.re/2) (0 + s.re/2)).re := by
  have stationary (a b : Space) (v z : ℂ) (hz : 0 < z.re) :
      G a b v z = G a b 0 z := by
    obtain ⟨d, hd0, hx⟩ := hstat a b
    apply HankelTransfer.stationary (hu a b) (hd a b) hd0 _ v z hz
    filter_upwards [hx, Ioi_mem_nhds hd0] with t ht ht0
    filter_upwards [ht] with x he
    simpa only [ofReal_zero] using
      (root a b x t ht0).trans (he.trans (root a b 0 t ht0).symm)
  let r : Fin 2 → Space := ![p,q]
  let F (i j : Fin 2) := G (r i) (r j) 0
  obtain ⟨S, ho, hn, hS, hP⟩ := hpos r
  have E (i j : Fin 2) (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S) :
      F i j (↑a + ↑b) = Q (r i) (r j) (-a) b := by
    have hab := add_pos (hS _ ha) (hS _ hb)
    have rr := root (r i) (r j) ((b-a)/2) (a+b) hab
    rw [stationary _ _ _ _ (by simpa using hab), ofReal_add,
      show (b-a)/2 - (a+b)/2 = -a by ring, show (b-a)/2 + (a+b)/2 = b by ring] at rr
    exact rr
  have hF (A : Type) [Fintype A] (l : A → Fin 2) (t : A → ℝ) (c : A → ℂ)
      (ht : ∀ i, t i ∈ S) :
      0 ≤ ∑ i, ∑ j, conj (c i) * c j * F (l i) (l j) (↑(t i) + ↑(t j)) := by
    have he (i j : A) := E (l i) (l j) (t i) (t j) (ht i) (ht j)
    simp_rw [he]
    exact hP A l t c ht
  have hnrm := HankelTransfer.vertical_bound (F := F)
    (fun i j => hd (r i) (r j) 0) ho hS hF hn 0 1 s hs
  rw [stationary p q u s hs, ← root _ _ _ _ hs, ← root _ _ _ _ hs, ofReal_zero]
  exact hnrm


variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

lemma strict_pair {x : Fin 2 → ℝ} (h : x 0 < x 1) : StrictMono x := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)

lemma tube_pair (u s : ℂ) (hs : 0 < s.re) :
    ![(u - s/2) * I, (u + s/2) * I] ∈ Hierarchy.orderedTube 2 := by
  apply strict_pair
  simp
  linarith

lemma pair_coordinates (hr : T.Reconstructed) (v : Fin 2 → T.Tag) :
    let P := fun (p : Space) (t : ℝ) => (WithLp.toLp 2
      (Fin.snoc (α := fun _ : Fin 4 => ℝ) (fun j => p j) t) : Spacetime)
    let Q := fun (p q : Space) (a b : ℝ) =>
      T.correlation (some T.selected) v (WithLp.toLp 2 ![P p a, P q b])
    let G := fun (p q : Space) (u s : ℂ) =>
      T.continuation v ![(u - s/2) * I, (u + s/2) * I] ![p,q]
    (∀ p q (u t : ℝ), 0 < t → G p q ↑u ↑t = Q p q (u - t/2) (u + t/2)) ∧
    (∀ p q (s : ℂ), 0 < s.re → Differentiable ℂ (fun u => G p q u s)) ∧
    (∀ p q u, DifferentiableOn ℂ (G p q u) {z | 0 < z.re}) := by
  intro P Q G
  have ht (p a) : time (P p a) = a := by
    exact Fin.snoc_last (α := fun _ : Fin 4 => ℝ) a (fun j => p j)
  have hsp (p a) : spatial (P p a) = p := by
    ext j
    simp [spatial, P]
  refine ⟨?_, ?_, ?_⟩
  · intro p q u t h
    let x : Points 2 := WithLp.toLp 2 ![P p (u - t/2), P q (u + t/2)]
    have ord : StrictMono fun i => time (x i) := by
      apply strict_pair
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, ht]
      linarith
    have H := hr.root v x ord
    have sp : Hierarchy.spatialPoints x = ![p,q] := by
      funext i
      fin_cases i <;> simp [Hierarchy.spatialPoints, x, hsp]
    have tm : Hierarchy.imaginaryTimes x =
        ![((u : ℂ) - t/2) * I, ((u : ℂ) + t/2) * I] := by
      funext i
      fin_cases i <;> simp [Hierarchy.imaginaryTimes, x, ht]
    rw [sp, tm] at H
    exact H
  · intro p q s hs u
    let L (w : ℂ) : Fin 2 → ℂ := ![(w - s/2) * I, (w + s/2) * I]
    have d : Differentiable ℂ L := by
      apply differentiable_pi.2
      intro i
      fin_cases i <;> simp [L]
    have da := (hr.analytic v ![p,q]).differentiableAt
      (show Hierarchy.orderedTube 2 ∈ 𝓝 (L u) from
        (show IsOpen (Hierarchy.orderedTube 2) by
          have e : Hierarchy.orderedTube 2 = {x : Fin 2 → ℂ | (x 0).im < (x 1).im} :=
            Set.ext fun x => ⟨fun h => h (show (0 : Fin 2) < 1 by decide),
              strict_pair (x := fun i => (x i).im)⟩
          rw [e]
          exact isOpen_lt (continuous_im.comp (continuous_apply _))
            (continuous_im.comp (continuous_apply _))).mem_nhds (tube_pair u s hs))
    exact da.comp u (d u)
  · intro p q u
    let L (z : ℂ) : Fin 2 → ℂ := ![(u - z/2) * I, (u + z/2) * I]
    have d : Differentiable ℂ L := by
      apply differentiable_pi.2
      intro i
      fin_cases i <;> simp [L]
    exact (hr.analytic v ![p,q]).comp d.differentiableOn fun z hz => tube_pair u z hz


lemma diagonal_continuous (hr : T.Reconstructed) (v : Fin 2 → T.Tag) (i : Fin 2) :
    let P := fun (p : Space) (t : ℝ) => (WithLp.toLp 2
      (Fin.snoc (α := fun _ : Fin 4 => ℝ) (fun j => p j) t) : Spacetime)
    let Q := fun (p q : Space) (a b : ℝ) =>
      T.correlation (some T.selected) v (WithLp.toLp 2 ![P p a, P q b])
    ContinuousOn (fun y : ℂ × Points 2 =>
        (Q (spatial (y.2 i)) (spatial (y.2 i)) (-y.1.im) y.1.im).re)
      {y | 0 < y.1.im} := by
  intro P Q
  let L (y : ℂ × Points 2) : Points 2 := WithLp.toLp 2
    ![P (spatial (y.2 i)) (-y.1.im), P (spatial (y.2 i)) y.1.im]
  have cl : Continuous L := by
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro k
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro j
    fin_cases k <;> fin_cases j <;> simp [P, spatial] <;> fun_prop
  have ht (p a) : time (P p a) = a := by
    exact Fin.snoc_last (α := fun _ : Fin 4 => ℝ) a (fun j => p j)
  have sep : Set.MapsTo L {y | 0 < y.1.im} (WilsonFamily.separated 2) := by
    intro y hy
    have h : StrictMono fun j => time (L y j) := by
      apply strict_pair
      simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, ht]
      linarith [show 0 < y.1.im from hy]
    exact fun _ _ he => h.injective (congrArg time he)
  exact continuous_re.comp_continuousOn
    ((hr.smooth (some T.selected) v).continuousOn.comp cl.continuousOn sep)


/-- Compactness is needed only for a continuous *real diagonal* bound. -/
lemma ball_majorant {K : ℂ → Points 2 → ℂ} (D : ℂ × Points 2 → ℝ)
    (hc : ContinuousOn D {y | 0 < y.1.im})
    (hb : ∀ (w : ℂ) (x : Points 2), 0 < w.im → ‖K w x‖^2 ≤ D (w,x))
    (z : ℂ) (hz : 0 < z.im) :
    ∃ R : ℝ, 0 < R ∧ ∃ B : Points 2 → ℝ, Integrable B ∧
      ∀ᵐ x, ‖x‖ < 1 → ∀ w ∈ ball z R, ‖K w x‖ ≤ B x := by
  let V : Set (Points 2) := closedBall 0 1
  have hV : IsCompact V := isCompact_closedBall _ _
  have op : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (op.mem_nhds (show z ∈ {w : ℂ | 0 < w.im} from hz))
  have cp := (isCompact_closedBall z R).prod hV
  obtain ⟨M, hM⟩ := cp.bddAbove_image (hc.mono fun _ hy => hsub hy.1)
  have hi : IntegrableOn (fun _ : Points 2 => Real.sqrt M) V volume :=
    continuousOn_const.integrableOn_compact hV
  refine ⟨R, hR, V.indicator (fun _ => Real.sqrt M),
    (integrable_indicator_iff hV.measurableSet).mpr hi, Eventually.of_forall ?_⟩
  intro x hx w hw
  have hv : x ∈ V := by simpa [V, mem_closedBall] using hx.le
  have hw' := ball_subset_closedBall hw
  rw [Set.indicator_of_mem hv]
  exact Real.le_sqrt_of_sq_le ((hb w x (hsub hw')).trans
    (hM (Set.mem_image_of_mem D (show (w,x) ∈ closedBall z R ×ˢ V from ⟨hw',hv⟩))))


theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2.H2 := by
  intro h₁ h₂ g C order T hn hs hw ho hp hcur hstress h K
  let v : Fin 2 → T.Tag := fun _ => ⟨4,T.centeredTrace⟩
  let P := fun (p : Space) (t : ℝ) => (WithLp.toLp 2
    (Fin.snoc (α := fun _ : Fin 4 => ℝ) (fun j => p j) t) : Spacetime)
  let Q := fun (p q : Space) (a b : ℝ) =>
    T.correlation (some T.selected) v (WithLp.toLp 2 ![P p a, P q b])
  let G := fun (p q : Space) (u s : ℂ) =>
    T.continuation v ![(u - s/2) * I, (u + s/2) * I] ![p,q]
  let D (i : Fin 2) (y : ℂ × Points 2) :=
    (Q (spatial (y.2 i)) (spatial (y.2 i)) (-y.1.im) y.1.im).re
  have hr := hp.reconstruction
  have H := pair_coordinates hr v
  have H' := diagonal_control Q G H.1 H.2.1 H.2.2
    (h₁ g C order T hn hs hw ho hp hcur hstress)
    (h₂ g C order T hn hs hw ho hp hcur hstress)
  have hc (i) : ContinuousOn (D i) {y | 0 < y.1.im} := diagonal_continuous hr v i
  apply ball_majorant (K := K) (fun y => D 0 y * D 1 y) ((hc 0).mul (hc 1))
  intro w x hw'
  let a := (time (x 0) : ℂ) - w
  let b := (time (x 1) : ℂ) + w
  let u := (a+b)/2 * (-I)
  let s := (b-a) * (-I)
  have h0 : (u - s/2)*I = a := by
    calc
      _ = a * (-(I*I)) := by unfold u s; ring
      _ = _ := by rw [I_mul_I]; ring
  have h1 : (u + s/2)*I = b := by
    calc
      _ = b * (-(I*I)) := by unfold u s; ring
      _ = _ := by rw [I_mul_I]; ring
  have hgap : s.re = 2 * w.im := by simp [s, b, a, mul_re]; ring
  have hK : K w x = G (spatial (x 0)) (spatial (x 1)) u s := by
    change T.continuation v _ _ = T.continuation v _ _
    congr 1
    · rw [h0, h1]
      funext i
      fin_cases i <;> simp [h, a, b, sub_eq_add_neg]
    · funext i
      fin_cases i <;> simp [Hierarchy.spatialPoints]
  rw [hK]
  have result := H' (spatial (x 0)) (spatial (x 1)) u s (by rw [hgap]; positivity)
  rw [hgap, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), zero_sub, zero_add] at result
  exact result

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2_H2_R1

