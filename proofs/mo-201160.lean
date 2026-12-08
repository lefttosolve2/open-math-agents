import OMAStatements.S_mo_201160
namespace UniformGeometry
open OMA.S_mo_201160 Set Filter Topology
abbrev Path := ℝ → Point
abbrev ev (t : ℝ) (ps : List Path) := ps.map (fun p => p t)
inductive Recipe where
  | q (r : ℚ)
  | var
  | sub (a b : Recipe)
  | mul (a b : Recipe)
  | root (a : Recipe)
  | recip (a : Recipe) (r : {r : ℚ // 0 < r})
  deriving Countable
structure Kit (x : ℝ) where
  G : (ℝ → ℝ) → Prop
  q (r : ℚ) : G (fun _ => (r : ℝ))
  var : G Real.exp
  sub {f g} : G f → G g → G (fun y => f y - g y)
  mul {f g} : G f → G g → G (fun y => f y * g y)
  root {f} : G f → G (fun y => Real.sqrt (f y))
  inv {f} : G f → G (fun y => (f y)⁻¹)
  congr {f g} : G f → g =ᶠ[𝓝 x] f → G g
  cont {f} : G f → ∃ g, Continuous g ∧ f =ᶠ[𝓝 x] g
  stable {f} : G f → f x = 0 → ∀ᶠ y in 𝓝 x, f y = 0
  alg {f} : G f → IsAlgebraic (IntermediateField.adjoin ℚ {Real.exp x}) (f x)
lemma countable_generic {ι : Type} [Countable ι] (F : ι → ℝ → ℝ) (hf : ∀ i, Continuous (F i)) :
    ∃ x : ℝ, 0 < x ∧ ∀ i, F i x = 0 → ∀ᶠ y in 𝓝 x, F i y = 0 := by
  let Z (i : ι) : Set ℝ := {x | F i x = 0}
  have hd (i : ι) : Dense (frontier (Z i))ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl]; exact interior_frontier (isClosed_eq (hf i) continuous_const)
  obtain ⟨x, hh, hx⟩ := (dense_iInter_of_isOpen (fun i => (isClosed_frontier (s := Z i)).isOpen_compl) hd).exists_mem_open isOpen_Ioi (nonempty_Ioi (a := (0 : ℝ)))
  exact ⟨x,hx,fun i h => mem_interior_iff_mem_nhds.mp ((mem_interior_iff_notMem_frontier (s := Z i) h).mpr (mem_iInter.mp hh i))⟩
lemma kit_exists : ∃ x : ℝ, 0 < x ∧ Nonempty (Kit x) := by
  classical
  let E : Recipe → ℝ → ℝ := Recipe.rec (fun r _ => (r : ℝ)) Real.exp (fun _ _ f g y => f y - g y) (fun _ _ f g y => f y * g y) (fun _ f y => Real.sqrt (f y)) (fun _ r f y => f y / max (f y ^ 2) (r.val : ℝ))
  have con (i : Recipe) : Continuous (E i) := by
    induction i with
    | q => exact continuous_const
    | var => exact Real.continuous_exp
    | sub a b ha hb => exact ha.sub hb
    | mul a b ha hb => exact ha.mul hb
    | root a ha => exact Real.continuous_sqrt.comp ha
    | recip a r ha => exact ha.div ((ha.pow 2).max continuous_const) (fun _ => ne_of_gt (lt_of_lt_of_le (by exact_mod_cast r.prop) (le_max_right _ _)))
  obtain ⟨x,hx,hstab⟩ := countable_generic E con
  let G (f : ℝ → ℝ) := ∃ i, f =ᶠ[𝓝 x] E i
  refine ⟨x,hx,⟨{ G := G, q := fun q => ⟨.q q, .rfl⟩, var := ⟨.var, .rfl⟩, sub := ?_, mul := ?_, root := ?_, inv := ?_, congr := ?_, cont := ?_, stable := ?_, alg := ?_ }⟩⟩
  · rintro f g ⟨a, ha⟩ ⟨b,hb⟩; exact ⟨.sub a b, ha.sub hb⟩
  · rintro f g ⟨a, ha⟩ ⟨b,hb⟩; exact ⟨.mul a b, ha.mul hb⟩
  · rintro f ⟨a, ha⟩; exact ⟨.root a, ha.fun_comp Real.sqrt⟩
  · rintro f ⟨a,ha⟩
    rcases eq_or_ne (E a x) 0 with hz | hz
    · refine ⟨.q 0, ?_⟩; filter_upwards [ha, hstab a hz] with y hy hy'
      change (f y)⁻¹ = ((0 : ℚ) : ℝ); simp [hy,hy']
    · obtain ⟨r, hr, hlt⟩ := exists_rat_btwn (sq_pos_of_ne_zero hz)
      refine ⟨.recip a ⟨r, by exact_mod_cast hr⟩, ?_⟩
      have near : ∀ᶠ y in 𝓝 x, (r : ℝ) < (E a y)^2 := (isOpen_lt continuous_const ((con a).pow 2)).mem_nhds hlt
      filter_upwards [ha, near] with y hy hlt'
      change (f y)⁻¹ = E a y / max _ (r : ℝ)
      have hn : E a y ≠ 0 := by rintro he; rw [he] at hlt'; linarith
      rw [hy, max_eq_left hlt'.le, sq, div_mul_eq_div_div, div_self hn, one_div]
  · rintro f g ⟨a,ha⟩ hg; exact ⟨a,hg.trans ha⟩
  · rintro f ⟨a, ha⟩; exact ⟨E a, con a, ha⟩
  · rintro f ⟨a, ha⟩ hf; filter_upwards [ha, hstab a (ha.eq_of_nhds.symm.trans hf)] with y h1 h2; exact h1.trans h2
  · rintro f ⟨a,ha⟩; rw [ha.eq_of_nhds]; clear ha f
    let K := IntermediateField.adjoin ℚ {Real.exp x}
    change IsAlgebraic K (E a x)
    induction a with
    | q r => exact isAlgebraic_ratCast K r
    | var => exact isAlgebraic_algebraMap (R := K) (A := ℝ) (⟨Real.exp x, IntermediateField.mem_adjoin_simple_self ℚ (Real.exp x)⟩ : K)
    | sub a b ha hb => exact ha.sub hb
    | mul a b ha hb => exact ha.mul hb
    | recip a r ha =>
      change IsAlgebraic K (E a x / max _ _); rw [div_eq_mul_inv]; apply ha.mul; apply IsAlgebraic.inv
      rcases le_total (E a x ^ 2) (r.val : ℝ) with he | he
      · rw [max_eq_right he]; exact isAlgebraic_ratCast K _
      · rw [max_eq_left he]; exact ha.pow _
    | root a ha =>
      change IsAlgebraic K (Real.sqrt (E a x)); rcases le_or_gt 0 (E a x) with h | h
      · exact IsAlgebraic.of_pow (n := 2) (by decide) (by rwa [Real.sq_sqrt h])
      · rw [Real.sqrt_eq_zero_of_nonpos h.le]; exact isAlgebraic_zero
namespace Kit
variable {x : ℝ} (K : Kit x)
abbrev P (p : Path) := K.G (fun t => (p t).re) ∧ K.G (fun t => (p t).im)
lemma add {f g} (hf : K.G f) (hg : K.G g) : K.G (fun y => f y + g y) := by simpa using K.sub hf (K.sub (K.q 0) hg)
lemma div {f g} (hf : K.G f) (hg : K.G g) : K.G (fun y => f y / g y) := by simpa only [div_eq_mul_inv] using K.mul hf (K.inv hg)
lemma sqr {f} (hf : K.G f) : K.G (fun y => f y ^ 2) := by simpa only [pow_two] using K.mul hf hf
lemma one : K.G (fun _ => (1 : ℝ)) := by simpa using K.q 1
lemma zero : K.G (fun _ => (0 : ℝ)) := by simpa using K.q 0
lemma two : K.G (fun _ => (2 : ℝ)) := by simpa using K.q 2
lemma contAt {f} (hf : K.G f) : ContinuousAt f x := by obtain ⟨g,hg,e⟩ := K.cont hf; exact hg.continuousAt.congr_of_eventuallyEq e
lemma eqSt {f g} (hf : K.G f) (hg : K.G g) : ∀ᶠ y in 𝓝 x, (f y = g y ↔ f x = g x) := by
  rcases eq_or_ne (f x) (g x) with h | h
  · simpa [h,sub_eq_zero] using K.stable (K.sub hf hg) (sub_eq_zero.mpr h)
  · simpa [h,sub_ne_zero] using (K.contAt (K.sub hf hg)).eventually_ne (sub_ne_zero.mpr h)
lemma posSt {f} (hf : K.G f) : ∀ᶠ y in 𝓝 x, (0 < f y ↔ 0 < f x) := by
  rcases lt_trichotomy 0 (f x) with h | h | h
  · simpa [h] using (K.contAt hf).tendsto.eventually (lt_mem_nhds h)
  · filter_upwards [K.stable hf h.symm] with y hy; rw [hy,h]
  · simpa [h.not_gt] using ((K.contAt hf).tendsto.eventually (gt_mem_nhds h)).mono (fun y hy => hy.not_gt)
lemma pointEq {p q} (hp : K.P p) (hq : K.P q) : ∀ᶠ t in 𝓝 x, (p t = q t ↔ p x = q x) := by
  filter_upwards [K.eqSt hp.1 hq.1, K.eqSt hp.2 hq.2] with t hr hi
  exact ⟨fun e => UpperHalfPlane.ext_re_im (hr.mp (congrArg UpperHalfPlane.re e)) (hi.mp (congrArg UpperHalfPlane.im e)), fun e => UpperHalfPlane.ext_re_im (hr.mpr (congrArg UpperHalfPlane.re e)) (hi.mpr (congrArg UpperHalfPlane.im e))⟩
lemma poly {R ι : Type} [CommRing R] (φ : R →+* ℝ) (hφ : ∀ r, K.G (fun _ => φ r)) (p : MvPolynomial ι R) (f : ι → ℝ → ℝ) (hf : ∀ i, K.G (f i)) :
    K.G (fun t => MvPolynomial.eval₂ φ (fun i => f i t) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval₂_C] using hφ a
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using K.add hp hq
  | mul_X p j hp => simpa only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X] using K.mul hp (hf j)
lemma signs {n : ℕ} (p : Fin n → Path) (hp : ∀ i, K.P (p i)) (a : Bool × MvPolynomial (Fin n × Bool) ℤ) :
    ∀ᶠ t in 𝓝 x, PolynomialSign (fun i => p i t) a ↔ PolynomialSign (fun i => p i x) a := by
  let f (i : Fin n × Bool) (t : ℝ) := if i.2 = true then (p i.1 t).im else (p i.1 t).re
  have hg := K.poly (Int.castRingHom ℝ) (fun r => by simpa using K.q r) a.2 f (fun i => by rcases i with ⟨i,b⟩; cases b <;> first | exact (hp i).1 | exact (hp i).2)
  cases ha : a.1
  · simpa [PolynomialSign,ha,f] using K.posSt hg
  · simpa [PolynomialSign,ha,f] using K.eqSt hg K.zero
lemma pred {n : ℕ} {T : Set (Fin n → Point)} (ht : IsGeometricTest ⟨n,T⟩) (p : Fin n → Path) (hp : ∀ i, K.P (p i)) :
    ∀ᶠ t in 𝓝 x, ((fun i => p i t) ∈ T ↔ (fun i => p i x) ∈ T) := by
  obtain ⟨cs,hcs⟩ := ht.1
  have hh : ∀ᶠ t in 𝓝 x, ∀ c ∈ cs, ∀ a ∈ c, PolynomialSign (fun i => p i t) a ↔ PolynomialSign (fun i => p i x) a := cs.finite_toSet.eventually_all.mpr fun c _ => c.finite_toSet.eventually_all.mpr (fun a _ => K.signs p hp a)
  filter_upwards [hh] with t h; rw [hcs,hcs]
  exact exists_congr (fun c => and_congr_right (fun hc => forall_congr' (fun a => forall_congr' (fun ha => h c hc a ha))))
lemma holds {T : Test} (hT : IsGeometricTest T) (L : List Path) (hL : ∀ p ∈ L, K.P p) :
    ∀ᶠ t in 𝓝 x, TestHolds T (ev t L) ↔ TestHolds T (ev x L) := by
  rcases T with ⟨n,T⟩; by_cases hl : L.length = n
  · let p (i : Fin n) := L[i.val]'(hl ▸ i.isLt)
    have hs : List.ofFn p = L := by apply List.ext_getElem <;> simp [p, hl]
    have eqv (t : ℝ) : TestHolds ⟨n,T⟩ (ev t L) ↔ (fun i => p i t) ∈ T := by
      have he : List.ofFn (fun i => p i t) = ev t L := by rw [←hs, ev, List.map_ofFn]; rfl
      constructor
      · rintro ⟨q,hq,hqt⟩; simpa only [List.ofFn_inj.mp (hq.trans he.symm)] using hqt
      · exact fun h => ⟨_,he,h⟩
    filter_upwards [K.pred hT p (fun _ => hL _ (List.getElem_mem ..))] with t h
    exact (eqv t).trans (h.trans (eqv x).symm)
  · have hn (t : ℝ) : ¬ TestHolds ⟨n,T⟩ (ev t L) := by rintro ⟨p,he,h⟩; apply hl; simpa [ev] using congrArg List.length he.symm
    simp [hn]
lemma liftPair {f g} (hf : K.G f) (hg : K.G g) : ∃ p : Path, K.P p ∧ ∀ t, 0 < g t → (p t).re = f t ∧ (p t).im = g t := by
  classical
  let p (t : ℝ) : Point := if h : 0 < g t then ⟨⟨f t, g t⟩, h⟩ else UpperHalfPlane.I
  have hh (t : ℝ) (h : 0 < g t) : (p t).re = f t ∧ (p t).im = g t := by simp [p,h]
  refine ⟨p, ?_, hh⟩; by_cases h : 0 < g x
  · have he := (K.posSt hg).mono (fun t ht => hh t (ht.mpr h)); exact ⟨K.congr hf (he.mono (fun t ht => ht.1)), K.congr hg (he.mono (fun t ht => ht.2))⟩
  · have he : ∀ᶠ t in 𝓝 x, p t = UpperHalfPlane.I := (K.posSt hg).mono (fun t ht => dif_neg (h ∘ ht.mp))
    exact ⟨K.congr K.zero (he.mono (fun t ht => congrArg UpperHalfPlane.re ht)), K.congr K.one (he.mono (fun t ht => congrArg UpperHalfPlane.im ht))⟩
lemma cosh_gp {a b : Path} (ha : K.P a) (hb : K.P b) : K.G (fun t => Real.cosh (dist (a t) (b t))) := by
  simp only [UpperHalfPlane.cosh_dist']; exact K.div (K.add (K.add (K.sqr (K.sub ha.1 hb.1)) (K.sqr ha.2)) (K.sqr hb.2)) (K.mul (K.mul K.two ha.2) hb.2)
end Kit
inductive Shape where
  | vert (u : ℝ → ℝ)
  | circ (u v r : ℝ → ℝ)
def area : Shape → ℝ → Set Point
  | .vert u,t => {z | z.re = u t}
  | .circ u v r,t => {z | (z.re-u t)^2+(z.im-v t)^2=r t}
def Good (F : (ℝ → ℝ) → Prop) : Shape → Prop
  | .vert u => F u
  | .circ u v r => F u ∧ F v ∧ F r
lemma geo_line (a b : Point) (h : b.re = a.re) (hne : a ≠ b) : geodesic a b = {p | p.re = a.re} := by
  have hi : a.im ≠ b.im := fun hh => hne (UpperHalfPlane.ext_re_im h.symm hh)
  have hn : Complex.normSq (b : ℂ) - Complex.normSq (a : ℂ) ≠ 0 := by
    simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, h]; intro he; apply hi; apply (sq_eq_sq₀ a.im_pos.le b.im_pos.le).mp; linarith only [he]
  ext p; change (_ - _)*_ = (_ - _)*_ ↔ p.re = a.re
  rw [h, sub_self, zero_mul, eq_comm, mul_eq_zero, or_iff_left hn, sub_eq_zero]
lemma geo_circle (a b : Point) (h : b.re ≠ a.re) :
    let u := (Complex.normSq (b : ℂ) - Complex.normSq (a : ℂ)) / (2 * (b.re-a.re))
    geodesic a b = {p | (p.re-u)^2+(p.im-0)^2=(a.re-u)^2 + a.im^2} := by
  dsimp only
  let u := (Complex.normSq (b : ℂ) - Complex.normSq (a : ℂ)) / (2 * (b.re-a.re))
  have he : u * (2 * (b.re-a.re)) = Complex.normSq (b : ℂ) - Complex.normSq (a : ℂ) := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h))
  ext p; change (_-_)*_ = (_-_)*_ ↔ (p.re-u)^2+(p.im-0)^2 = (a.re-u)^2+a.im^2
  rw [← he, ← sub_eq_zero, show (b.re-a.re)*(Complex.normSq (p : ℂ)-Complex.normSq (a : ℂ))-(p.re-a.re)*(u*(2*(b.re-a.re))) = (b.re-a.re)*(Complex.normSq (p : ℂ)-Complex.normSq (a : ℂ)-2*u*(p.re-a.re)) by ring, mul_eq_zero, or_iff_right (sub_ne_zero.mpr h)]
  simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; constructor <;> intro h <;> linarith only [h]
lemma sphere_circle (o a b : Point) :
    let v := o.im * Real.cosh (dist a b)
    Metric.sphere o (dist a b) = {p | (p.re-o.re)^2+(p.im-v)^2=v^2-o.im^2} := by
  ext p; change dist p o = dist a b ↔ (p.re - o.re)^2 + (p.im-o.im*Real.cosh (dist a b))^2 = _
  rw [← Real.cosh_strictMonoOn.injOn.eq_iff (x := dist p o) (y := dist a b) dist_nonneg dist_nonneg, UpperHalfPlane.cosh_dist', div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith only [h]
lemma cc {x y u v r U V R : ℝ} (h : (x-u)^2+(y-v)^2=r) (h' : (x-U)^2+(y-V)^2=R) (hne : ¬(u=U ∧ v=V ∧ r=R)) :
    let a := U-u; let b := V-v; let d := a^2+b^2; let z := (r-R+d)/2; let k := Real.sqrt (r*d-z^2)
    (x,y) ∈ [(u+(a*z-b*k)/d,v+(b*z+a*k)/d), (u+(a*z+b*k)/d,v+(b*z-a*k)/d)] := by
  dsimp only; let a := U-u; let b := V-v; let d := a^2+b^2; let z := (r-R+d)/2
  have hd : d ≠ 0 := by
    intro hh
    have hu : U=u := sub_eq_zero.mp (sq_eq_zero_iff.mp (by dsimp [d] at hh; nlinarith [sq_nonneg a, sq_nonneg b] : a^2=0))
    have hv : V=v := sub_eq_zero.mp (sq_eq_zero_iff.mp (by dsimp [d] at hh; nlinarith [sq_nonneg a, sq_nonneg b] : b^2=0))
    subst U; subst V; exact hne ⟨rfl,rfl,h.symm.trans h'⟩
  let t := a*(y-v)-b*(x-u)
  have hz : z=a*(x-u)+b*(y-v) := by dsimp [z,d,a,b]; linarith only [h,h']
  have he : r*d-z^2=t^2 := by rw [hz,←h]; dsimp [d,t]; ring
  change (x,y) ∈ [(u+(a*z-b*Real.sqrt (r*d-z^2))/d,v+(b*z+a*Real.sqrt (r*d-z^2))/d), (u+(a*z+b*Real.sqrt (r*d-z^2))/d,v+(b*z-a*Real.sqrt (r*d-z^2))/d)]
  rw [he, Real.sqrt_sq_eq_abs]; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rcases le_or_gt 0 t with ht | ht
  · left; rw [abs_of_nonneg ht,hz]; constructor <;> field_simp [hd] <;> dsimp [d,t] <;> ring
  · right; rw [abs_of_neg ht,hz]; constructor <;> field_simp [hd] <;> dsimp [d,t] <;> ring
lemma vc {x y u v w r : ℝ} (h : x = w) (h' : (x-u)^2+(y-v)^2=r) :
    (x,y) ∈ [(w,v+Real.sqrt (r-(w-u)^2)), (w,v-Real.sqrt (r-(w-u)^2))] := by
  subst x; have e : r - (w-u)^2 = (y-v)^2 := by linarith
  rw [e, Real.sqrt_sq_eq_abs]; simp only [List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false]
  rcases le_or_gt v y with hv | hv
  · left; rw [abs_of_nonneg (sub_nonneg.mpr hv)]; ring
  · right; rw [abs_of_neg (sub_neg.mpr hv)]; ring
namespace Kit
variable {x : ℝ} (K : Kit x)
lemma double_cover (a b : Shape) {u v w z : ℝ → ℝ} (hu : K.G u) (hv : K.G v) (hw : K.G w) (hz : K.G z)
    (hc : ∀ t, area a t ≠ area b t → ∀ p ∈ area a t ∩ area b t, (p.re,p.im) ∈ [(u t,v t),(w t,z t)]) :
    ∃ L : List Path, (∀ p ∈ L, K.P p) ∧ ∀ t, area a t ≠ area b t → area a t ∩ area b t ⊆ {z | z ∈ ev t L} := by
  obtain ⟨p,hp,ep⟩ := K.liftPair hu hv; obtain ⟨q,hq,eq⟩ := K.liftPair hw hz
  refine ⟨[p,q],by simpa using And.intro hp hq,fun t h r hr => ?_⟩; have he := hc t h r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
  · have ⟨ha',hb'⟩ := ep t (hb ▸ r.im_pos); simp [ev,UpperHalfPlane.ext_re_im (ha.trans ha'.symm) (hb.trans hb'.symm)]
  · have ⟨ha',hb'⟩ := eq t (hb ▸ r.im_pos); simp [ev,UpperHalfPlane.ext_re_im (ha.trans ha'.symm) (hb.trans hb'.symm)]
lemma cover (a b : Shape) (ha : Good K.G a) (hb : Good K.G b) :
    ∃ L : List Path, (∀ p ∈ L, K.P p) ∧ ∀ t, area a t ≠ area b t → area a t ∩ area b t ⊆ {z | z ∈ ev t L} := by
  cases a with
  | vert w =>
    cases b with
    | vert v =>
      refine ⟨[],by simp, fun t h p hp => (h ?_).elim⟩; obtain ⟨hp,hq⟩ := hp; simp only [area,mem_setOf_eq] at *; rw [hp.symm.trans hq]
    | circ u v r =>
      obtain ⟨hu,hv,hr⟩ := hb; have hk := K.root (K.sub hr (K.sqr (K.sub ha hu)))
      exact K.double_cover _ _ ha (K.add hv hk) ha (K.sub hv hk) (fun t _ p hp => vc hp.1 hp.2)
  | circ u v r =>
    obtain ⟨hu,hv,hr⟩ := ha
    cases b with
    | vert w =>
      have hk := K.root (K.sub hr (K.sqr (K.sub hb hu))); exact K.double_cover _ _ hb (K.add hv hk) hb (K.sub hv hk) (fun t _ p hp => vc hp.2 hp.1)
    | circ U V R =>
      obtain ⟨hU,hV,hR⟩ := hb; have ha := K.sub hU hu; have hb := K.sub hV hv
      have hd := K.add (K.sqr ha) (K.sqr hb); have hz := K.div (K.add (K.sub hr hR) hd) K.two; have hk := K.root (K.sub (K.mul hr hd) (K.sqr hz))
      exact K.double_cover _ _ (K.add hu (K.div (K.sub (K.mul ha hz) (K.mul hb hk)) hd)) (K.add hv (K.div (K.add (K.mul hb hz) (K.mul ha hk)) hd)) (K.add hu (K.div (K.add (K.mul ha hz) (K.mul hb hk)) hd)) (K.add hv (K.div (K.sub (K.mul hb hz) (K.mul ha hk)) hd)) (fun t h p hp => cc hp.1 hp.2 (by rintro ⟨h1,h2,h3⟩; apply h; simp [area,h1,h2,h3]))
lemma member (S : Shape) (hs : Good K.G S) (p : Path) (hp : K.P p) : ∀ᶠ t in 𝓝 x, p t ∈ area S t ↔ p x ∈ area S x := by
  cases S with
  | vert u => exact K.eqSt hp.1 hs
  | circ u v r => exact K.eqSt (K.add (K.sqr (K.sub hp.1 hs.1)) (K.sqr (K.sub hp.2 hs.2.1))) hs.2.2
lemma get_path {L} {i : ℕ} {p} (hL : ∀ g ∈ L, K.P g) (h : (ev x L)[i]? = some p) :
    ∃ f : Path, K.P f ∧ f x = p ∧ ∀ t, (ev t L)[i]? = some (f t) := by
  obtain ⟨f,hf,eq⟩ : ∃ f : Path, L[i]? = some f ∧ f x = p := by simpa [ev] using h
  exact ⟨f,hL _ (List.mem_of_getElem? hf),eq,fun t => by simp [ev,hf]⟩
lemma draw {L c C} (hL : ∀ f ∈ L, K.P f) (h : Draw (ev x L) c C) :
    ∃ D : Shape, Good K.G D ∧ ∀ᶠ t in 𝓝 x, Draw (ev t L) c (area D t) := by
  unfold Draw at h; split at h
  next i j =>
    obtain ⟨p,q,hp,hq,hne,rfl⟩ := h; obtain ⟨a,ha,rfl,hia⟩ := K.get_path hL hp; obtain ⟨b,hb,rfl,hjb⟩ := K.get_path hL hq
    have hn := (K.pointEq ha hb).mono (fun _ e => hne ∘ e.mp); have hr := K.eqSt hb.1 ha.1
    rcases eq_or_ne (b x).re (a x).re with e|e
    · refine ⟨.vert (fun t => (a t).re),ha.1,?_⟩; filter_upwards [hn,hr] with t hh hr
      exact ⟨_,_,hia t,hjb t,hh,(geo_line _ _ (hr.mpr e) hh).symm⟩
    · let u (t : ℝ) := (Complex.normSq (b t : ℂ) - Complex.normSq (a t : ℂ)) / (2*((b t).re-(a t).re))
      have ns {p : Path} (hp : K.P p) : K.G (fun t => Complex.normSq (p t : ℂ)) := K.add (K.mul hp.1 hp.1) (K.mul hp.2 hp.2)
      have hu : K.G u := K.div (K.sub (ns hb) (ns ha)) (K.mul K.two (K.sub hb.1 ha.1))
      refine ⟨.circ u (fun _ => 0) (fun t => ((a t).re-u t)^2+(a t).im^2), ⟨hu,K.zero,K.add (K.sqr (K.sub ha.1 hu)) (K.sqr ha.2)⟩,?_⟩
      filter_upwards [hn,hr] with t hh hrt; exact ⟨_,_,hia t,hjb t,hh,(geo_circle _ _ (e ∘ hrt.mp)).symm⟩
  next i j k =>
    obtain ⟨o,p,q,ho,hp,hq,hne,rfl⟩ := h; obtain ⟨c,hc,rfl,hic⟩ := K.get_path hL ho
    obtain ⟨a,ha,rfl,hja⟩ := K.get_path hL hp; obtain ⟨b,hb,rfl,hkb⟩ := K.get_path hL hq
    have hv := K.mul hc.2 (K.cosh_gp ha hb)
    refine ⟨.circ (fun t => (c t).re) _ _,⟨hc.1,hv,K.sub (K.sqr hv) (K.sqr hc.2)⟩,?_⟩
    filter_upwards [K.pointEq ha hb] with t hh; exact ⟨_,_,_,hic t,hja t,hkb t,hne ∘ hh.mp,(sphere_circle _ _ _).symm⟩
  next => exact h.elim
abbrev Coord := {w : ℝ | ∃ f, K.G f ∧ f x = w}
lemma qCoord (r : ℚ) : (r : ℝ) ∈ K.Coord := ⟨_,K.q r,rfl⟩
lemma ca {u v} (hu : u ∈ K.Coord) (hv : v ∈ K.Coord) : u+v ∈ K.Coord := by rcases hu with ⟨a,ha,rfl⟩; rcases hv with ⟨b,hb,rfl⟩; exact ⟨_,K.add ha hb,rfl⟩
lemma cs {u v} (hu : u ∈ K.Coord) (hv : v ∈ K.Coord) : u-v ∈ K.Coord := by rcases hu with ⟨a,ha,rfl⟩; rcases hv with ⟨b,hb,rfl⟩; exact ⟨_,K.sub ha hb,rfl⟩
lemma cm {u v} (hu : u ∈ K.Coord) (hv : v ∈ K.Coord) : u*v ∈ K.Coord := by rcases hu with ⟨a,ha,rfl⟩; rcases hv with ⟨b,hb,rfl⟩; exact ⟨_,K.mul ha hb,rfl⟩
lemma cd {u v} (hu : u ∈ K.Coord) (hv : v ∈ K.Coord) : u/v ∈ K.Coord := by rcases hu with ⟨a,ha,rfl⟩; rcases hv with ⟨b,hb,rfl⟩; exact ⟨_,K.div ha hb,rfl⟩
lemma cr {u} (hu : u ∈ K.Coord) : Real.sqrt u ∈ K.Coord := by rcases hu with ⟨a,ha,rfl⟩; exact ⟨_,K.root ha,rfl⟩
lemma dense_circle {u v r : ℝ} (hu : u ∈ K.Coord) (hv : v ∈ K.Coord) (hr : r ∈ K.Coord) {z : ℂ}
    (hz : (z.re-u)^2+(z.im-v)^2=r) {S : Set ℂ} (hs : S ∈ 𝓝 z) :
    ∃ w ∈ S, w.re ∈ K.Coord ∧ w.im ∈ K.Coord ∧ (w.re-u)^2+(w.im-v)^2=r := by
  rcases eq_or_ne r 0 with rfl | hn
  · have hz' : z = ⟨u,v⟩ := Complex.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (z.im-v)] : (z.re-u)^2=0))) (sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (z.re-u)] : (z.im-v)^2=0)))
    exact ⟨z,mem_of_mem_nhds hs,hz' ▸ hu,hz' ▸ hv,hz⟩
  have hpos : 0 < r := lt_of_le_of_ne (hz ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)) hn.symm
  let d (q : ℝ × ℝ) := (q.1-u)^2+(q.2-v)^2; let k (q : ℝ × ℝ) := Real.sqrt (r/d q)
  let f (q : ℝ × ℝ) : ℂ := ⟨u+(q.1-u)*k q,v+(q.2-v)*k q⟩; let p := (z.re,z.im)
  have hd : d p = r := hz; have he : f p = z := by apply Complex.ext <;> simp [f,k,hd,hn,p,d]
  have hc : ContinuousAt f p := by dsimp [f,k,d]; simp only [Complex.mk_eq_add_mul_I]; fun_prop (disch := exact hd.trans_ne hn)
  have hdom : ∀ᶠ q in 𝓝 p, 0 < d q := (show Continuous d by dsimp [d]; fun_prop).continuousAt.tendsto.eventually (lt_mem_nhds (hd.trans_gt hpos))
  have hs' : ∀ᶠ q in 𝓝 p, f q ∈ S := hc.tendsto (he ▸ hs)
  obtain ⟨⟨a,b⟩,hab⟩ := (Rat.denseRange_cast.prodMap Rat.denseRange_cast : DenseRange (fun q : ℚ × ℚ => ((q.1:ℝ),(q.2:ℝ)))).mem_nhds (hs'.and hdom)
  let q : ℝ × ℝ := (a,b); change f q ∈ S ∧ 0 < d q at hab
  have h1 := K.cs (K.qCoord a) hu; have h2 := K.cs (K.qCoord b) hv
  have hk : k q ∈ K.Coord := K.cr (K.cd hr (K.ca (by simpa [sq] using K.cm h1 h1) (by simpa [sq] using K.cm h2 h2)))
  refine ⟨f q,hab.1,K.ca hu (K.cm h1 hk),K.ca hv (K.cm h2 hk),?_⟩
  have he' : k q ^ 2 = r/d q := Real.sq_sqrt (div_nonneg hpos.le hab.2.le)
  change (u+(_-u)*k q-u)^2+(v+(_-v)*k q-v)^2=r
  rw [show (u+(q.1-u)*k q-u)^2+(v+(q.2-v)*k q-v)^2 = k q ^ 2 * d q by dsimp [d]; ring,he',div_mul_cancel₀ _ hab.2.ne']
lemma sampled (A : Option Shape) (hA : ∀ a ∈ A, Good K.G a) :
    let C := A.elim univ (fun a => area a x)
    ∀ z ∈ C, ∀ S ∈ 𝓝 (z : ℂ), ∃ w ∈ S, w.re ∈ K.Coord ∧ w.im ∈ K.Coord ∧ ∀ h : 0 < w.im, (⟨w,h⟩ : Point) ∈ C := by
  intro C z hz S hS; cases A with
  | none =>
    have hd : DenseRange (fun q : ℚ × ℚ => ((q.1:ℝ),(q.2:ℝ))) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have hh : Continuous (fun q : ℝ × ℝ => (⟨q.1,q.2⟩ : ℂ)) := Complex.equivRealProdCLM.symm.continuous
    obtain ⟨⟨a,b⟩,hab⟩ := hd.mem_nhds (hh.continuousAt (x := (z.re,z.im)) hS)
    exact ⟨⟨a,b⟩,hab,K.qCoord a,K.qCoord b,fun _ => mem_univ _⟩
  | some a =>
    have ha := hA a rfl; cases a with
    | vert u =>
      change z.re = u x at hz
      have hh : Continuous (fun y : ℝ => (⟨z.re,y⟩ : ℂ)) := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
      obtain ⟨b,hb⟩ := Rat.denseRange_cast.mem_nhds (hh.continuousAt (x := z.im) hS)
      exact ⟨⟨z.re,b⟩,hb,⟨_,ha,hz.symm⟩,K.qCoord b,fun _ => hz⟩
    | circ u v r =>
      obtain ⟨hu,hv,hr⟩ := ha
      obtain ⟨w,hw,h1,h2,h3⟩ := K.dense_circle ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ ⟨r,hr,rfl⟩ hz hS
      exact ⟨w,hw,h1,h2,fun _ => h3⟩
lemma sample (A : Option Shape) (hA : ∀ a ∈ A, Good K.G a) :
    let C := A.elim univ (fun a => area a x)
    ∀ U : Set Point, IsOpen ((Subtype.val : C → Point) ⁻¹' U) → (C ∩ U).Nonempty → ∃ p, K.P p ∧ p x ∈ C ∩ U := by
  intro C U ho ⟨z,hz,hU⟩; obtain ⟨O,hO,hEq⟩ := isOpen_induced_iff.mp ho; obtain ⟨D,hD,hEq'⟩ := isOpen_induced_iff.mp hO
  have mem (p : C) : ((p.val : Point) : ℂ) ∈ D ↔ p.val ∈ U := by change p ∈ (Subtype.val ⁻¹' (UpperHalfPlane.coe ⁻¹' D)) ↔ _; rw [hEq',hEq]; rfl
  obtain ⟨w,⟨hw,hpos⟩,⟨f,hf,ef⟩,⟨g,hg,eg⟩,hwC⟩ := K.sampled A hA z hz (D ∩ {w | 0 < w.im}) (inter_mem (hD.mem_nhds ((mem ⟨z,hz⟩).mpr hU)) ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos))
  obtain ⟨p,hp,hep⟩ := K.liftPair hf hg; obtain ⟨hre,him⟩ := hep x (eg ▸ hpos)
  have he : p x = (⟨w,hpos⟩ : Point) := UpperHalfPlane.ext_re_im (hre.trans ef) (him.trans eg)
  exact ⟨p,hp,he ▸ hwC hpos,he ▸ (mem ⟨⟨w,hpos⟩,hwC hpos⟩).mp hw⟩
end Kit
abbrev Dom (s : List Point) (c : List ℕ) (C : Set Point) := (c = [] ∧ C = univ) ∨ Draw s c C
abbrev Region (T : List Test) (s : List Point) (args : List ℕ) (U : Set Point) := (args = [] ∧ U = univ) ∨ ∃ (k : ℕ) (js : List ℕ) (A : Test) (ps : List Point), args = k :: js ∧ T[k]? = some A ∧ readPoints s js = some ps ∧ U = {p | TestHolds A (ps ++ [p])}
lemma aux_iff (T : List Test) (c args : List ℕ) (s t : List Point) (r : ℕ) : Step T (1,c,args) s t r ↔ r = 0 ∧ ∃ C U, Dom s c C ∧ Region T s args U ∧ IsOpen ((Subtype.val : C → Point) ⁻¹' U) ∧ ∃ p ∈ C, p ∈ U ∧ t = s ++ [p] := by
  constructor
  · rintro ⟨rfl,C,hC,V,hm,ho,p,hp,rfl⟩; rcases hm with ⟨rfl,rfl⟩ | ⟨k,js,test,ps,rfl,hk,hr,rfl⟩
    · exact ⟨rfl,C,univ,hC,Or.inl ⟨rfl,rfl⟩,isOpen_univ,p.val,p.prop,mem_univ _,rfl⟩
    · exact ⟨rfl,C,_,hC,Or.inr ⟨k,js,test,ps,rfl,hk,hr,rfl⟩,ho,p.val,p.prop,hp,rfl⟩
  · rintro ⟨rfl,C,U,hC,hU,ho,p,hp,hu,rfl⟩; refine ⟨rfl,C,hC,Subtype.val ⁻¹' U,?_,ho,⟨p,hp⟩,hu,rfl⟩
    rcases hU with ⟨rfl,rfl⟩ | ⟨k,js,test,ps,rfl,hk,hr,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨_,_,_,_,rfl,hk,hr,rfl⟩
lemma unique_draw {s c C D} (h : Draw s c C) (h' : Draw s c D) : C = D := by unfold Draw at h h'; split at h <;> simp_all <;> grind
lemma unique_dom {s c C D} (h : Dom s c C) (h' : Dom s c D) : C = D := by
  by_cases e : c = []
  · subst c; exact (show C = univ by simpa [Dom,Draw] using h).trans (show D = univ by simpa [Dom,Draw] using h').symm
  · exact unique_draw (by simpa [Dom,e] using h) (by simpa [Dom,e] using h')
lemma unique_region {T s args U V} (h : Region T s args U) (h' : Region T s args V) : U=V := by rcases h with ⟨rfl,rfl⟩ | ⟨_,_,_,_,rfl,_,_,rfl⟩ <;> rcases h' with ⟨h,rfl⟩ | ⟨_,_,_,_,e,_,_,rfl⟩ <;> grind
lemma readLift (x : ℝ) (L : List Path) (js : List ℕ) (ps : List Point) (hr : readPoints (ev x L) js = some ps) : ∃ J : List Path, J ⊆ L ∧ ∀ t, readPoints (ev t L) js = some (ev t J) := by
  induction js generalizing ps with
  | nil => exact ⟨[],List.nil_subset _,fun _ => rfl⟩
  | cons j js ih =>
    unfold readPoints at hr; simp only [List.mapM_cons, ev,List.getElem?_map] at hr
    cases hj : L[j]? with
    | none => simp [hj] at hr
    | some p =>
      simp only [hj,Option.map_some] at hr; cases he : js.mapM (fun j => (L[j]?).map (fun p => p x)) with
      | none => simp [he] at hr
      | some qs =>
        obtain ⟨J,hJ,hread⟩ := ih qs (by simpa [readPoints,ev] using he)
        refine ⟨p :: J,List.cons_subset.mpr ⟨List.mem_of_getElem? hj,hJ⟩,fun t => ?_⟩; simp [readPoints, ev, List.mapM_cons,hj] at hread ⊢; rw [hread t]; rfl
lemma stable_mem {x : ℝ} (S : List Path) (p : Path) (h : ∀ q ∈ S, ∀ᶠ t in 𝓝 x, p t = q t ↔ p x = q x) : ∀ᶠ t in 𝓝 x, p t ∈ ev t S ↔ p x ∈ ev x S := by
  filter_upwards [S.finite_toSet.eventually_all.mpr h] with t ht; simp only [ev,List.mem_map]; constructor <;> rintro ⟨q,hq,he⟩ <;> refine ⟨q,hq,?_⟩
  · exact ((ht q hq).mp he.symm).symm
  · exact ((ht q hq).mpr he.symm).symm
lemma stable_filter (x : ℝ) (A : ℝ → Set Point) (S : List Path) (hs : ∀ p ∈ S, ∀ᶠ t in 𝓝 x, p t ∈ A t ↔ p x ∈ A x) (heq : ∀ p ∈ S, ∀ q ∈ S, ∀ᶠ t in 𝓝 x, p t = q t ↔ p x = q x) : ∃ L : List Path, L ⊆ S ∧ ∀ᶠ t in 𝓝 x, (ev t L).Nodup ∧ ∀ q, q ∈ ev t L ↔ q ∈ ev t S ∧ q ∈ A t := by
  classical
  induction S with
  | nil => exact ⟨[],List.Subset.refl _,.of_forall (fun _ => by simp [ev])⟩
  | cons p S ih =>
    obtain ⟨L,hL,ht⟩ := ih (fun q hq => hs q (by simp [hq])) (fun q hq r hr => heq q (by simp [hq]) r (by simp [hr])); have hp := hs p (by simp)
    have hmem := stable_mem L p (fun q hq => heq p (by simp) q (by simp [hL hq])); by_cases h : p x ∈ A x ∧ p x ∉ ev x L
    · refine ⟨p :: L,List.cons_subset_cons _ hL, ?_⟩; filter_upwards [ht,hp,hmem] with t ht hp hm
      refine ⟨List.nodup_cons.mpr ⟨fun a => h.2 (hm.mp a), ht.1⟩,fun q => ?_⟩; simp only [ev,List.map_cons,List.mem_cons]; rw [ht.2]; by_cases e : q = p t <;> simp [e,hp.mpr h.1]
    · refine ⟨L,fun q hq => List.mem_cons_of_mem _ (hL hq),?_⟩; filter_upwards [ht,hp,hmem] with t ht hp hm
      refine ⟨ht.1,fun q => ?_⟩; change q ∈ ev t L ↔ q ∈ p t :: ev t S ∧ q ∈ A t; rw [List.mem_cons]; constructor
      · intro hq; obtain ⟨hq₁,hq₂⟩ := (ht.2 q).mp hq; exact ⟨Or.inr hq₁,hq₂⟩
      · rintro ⟨(rfl|hq),hqt⟩
        · by_contra hn; exact h ⟨hp.mp hqt, fun b => hn (hm.mpr b)⟩
        · exact (ht.2 q).mpr ⟨hq,hqt⟩
namespace Kit
variable {x : ℝ} (K : Kit x)
lemma domains {L c C} (hL : ∀ p ∈ L, K.P p) (hd : Dom (ev x L) c C) :
    ∃ D : ℝ → Set Point, (∀ᶠ t in 𝓝 x, Dom (ev t L) c (D t)) ∧ (∀ p, K.P p → ∀ᶠ t in 𝓝 x, p t ∈ D t ↔ p x ∈ D x) ∧ (∀ (U : Set Point), IsOpen ((Subtype.val : D x → Point) ⁻¹' U) → (D x ∩ U).Nonempty → ∃ p, K.P p ∧ p x ∈ D x ∩ U) := by
  rcases hd with ⟨rfl,rfl⟩ | hd
  · exact ⟨fun _ => univ,.of_forall (fun _ => Or.inl ⟨rfl,rfl⟩),fun _ _ => .of_forall (fun _ => Iff.rfl),K.sample none (by simp)⟩
  · obtain ⟨S,hS,hs⟩ := K.draw hL hd; exact ⟨area S,hs.mono (fun _ h => Or.inr h),K.member S hS,K.sample (some S) (by simpa using hS)⟩
lemma meets {L c d} (hL : ∀ p ∈ L, K.P p) (h : ∀ᶠ t in 𝓝 x, ∃ C D, Draw (ev t L) c C ∧ Draw (ev t L) d D ∧ C ≠ D) : ∃ J : List Path, (∀ p ∈ J, K.P p) ∧ ∀ᶠ t in 𝓝 x, ∃ C D, Draw (ev t L) c C ∧ Draw (ev t L) d D ∧ C ≠ D ∧ (ev t J).Nodup ∧ ∀ p : Point, p ∈ ev t J ↔ p ∈ C ∩ D := by
  obtain ⟨C,D,hC,hD,hne⟩ := h.self_of_nhds; obtain ⟨S,hS,hds⟩ := K.draw hL hC; obtain ⟨U,hU,hdu⟩ := K.draw hL hD; obtain ⟨M,hM,hc⟩ := K.cover S U hS hU
  obtain ⟨J,hJ,hj⟩ := stable_filter x (fun t => area S t ∩ area U t) M (fun p hp => ((K.member S hS p (hM p hp)).and (K.member U hU p (hM p hp))).mono fun _ h => and_congr h.1 h.2) (fun p hp q hq => K.pointEq (hM p hp) (hM q hq))
  refine ⟨J,fun p hp => hM p (hJ hp),?_⟩; filter_upwards [h,hds,hdu,hj] with t ht hs hu hj
  obtain ⟨C,D,hs',hu',hne⟩ := ht; obtain rfl := unique_draw hs hs'; obtain rfl := unique_draw hu hu'
  exact ⟨_,_,hs,hu,hne,hj.1,fun p => (hj.2 p).trans ⟨And.right,fun hp => ⟨hc t hne hp,hp⟩⟩⟩
lemma regionLift {tests : List Test} (ht : ∀ T ∈ tests, IsGeometricTest T) {L args U} (hL : ∀ p ∈ L, K.P p) (hU : Region tests (ev x L) args U) :
    ∃ V : ℝ → Set Point, (∀ t, Region tests (ev t L) args (V t)) ∧ ∀ p, K.P p → ∀ᶠ t in 𝓝 x, p t ∈ V t ↔ p x ∈ V x := by
  rcases hU with ⟨rfl,rfl⟩ | ⟨i,js,T,ps,rfl,hi,hr,rfl⟩
  · exact ⟨fun _ => univ,fun _ => Or.inl ⟨rfl,rfl⟩,fun _ _ => .of_forall (fun _ => Iff.rfl)⟩
  · obtain ⟨J,hJ,hread⟩ := readLift x L js ps hr
    refine ⟨fun t => {p | TestHolds T (ev t J ++ [p])}, fun t => Or.inr ⟨_,_,_,_,rfl,hi,hread t,rfl⟩,?_⟩; intro p hp
    simpa [ev] using K.holds (ht T (List.mem_of_getElem? hi)) (J ++ [p]) (by intro q hq; simp only [List.mem_append,List.mem_singleton] at hq; rcases hq with hq|rfl; exact hL q (hJ hq); exact hp)
lemma replayOne {tests : List Test} (htest : ∀ T ∈ tests, IsGeometricTest T) (L : List Path) (cmd : Command) (hL : ∀ p ∈ L, K.P p) (h : ∀ᶠ t in 𝓝 x, ∃ s r, Step tests cmd (ev t L) s r) : ∃ (D : List Path) (r : ℕ), (∀ p ∈ D, K.P p) ∧ ∀ᶠ t in 𝓝 x, Step tests cmd (ev t L) (ev t D) r := by
  obtain ⟨s,r,hr⟩ := h.self_of_nhds; unfold Step at hr; split at hr
  next c args =>
    obtain ⟨_,C,U,hC,hU,ho,p,hp,hq,_⟩ := (aux_iff ..).mp (show Step _ _ _ _ _ from hr)
    obtain ⟨D,hD,hs,hdense⟩ := K.domains hL hC; obtain ⟨V,hV,hv⟩ := K.regionLift htest hL hU
    obtain rfl := unique_dom hD.self_of_nhds hC; obtain rfl := unique_region (hV x) hU
    obtain ⟨f,hf,hfD,hfV⟩ := hdense _ ho ⟨p,hp,hq⟩
    refine ⟨L ++ [f],0,by intro q hq; simp only [List.mem_append,List.mem_singleton] at hq; rcases hq with hq|rfl; exact hL q hq; exact hf,?_⟩
    filter_upwards [h,hD,hs f hf,hv f hf] with t ht hD hs hv; obtain ⟨s,r,hr⟩ := ht
    obtain ⟨_,C,U,hC,hU,ho,_⟩ := (aux_iff ..).mp hr; obtain rfl := unique_dom hD hC; obtain rfl := unique_region (hV t) hU
    exact (aux_iff ..).mpr ⟨rfl,D t,V t,hD,hV t,ho,f t,hs.mpr hfD,hv.mpr hfV,by simp [ev]⟩
  next c d =>
    obtain ⟨J,hJ,hU⟩ := K.meets (c := c) (d := d) hL (h.mono fun t ⟨s,r,C,D,ps,hC,hD,hne,_⟩ => ⟨C,D,hC,hD,hne⟩)
    refine ⟨L ++ J,J.length,fun q hq => (List.mem_append.mp hq).elim (hL q) (hJ q),?_⟩; filter_upwards [hU] with t ht
    obtain ⟨C,D,hC,hD,hne,hnd,he⟩ := ht; exact ⟨C,D,ev t J,hC,hD,hne,hnd,he,by simp [ev],by simp [ev]⟩
  next i js =>
    obtain ⟨T,ps,hT,hr,hl,_,_⟩ := hr; obtain ⟨J,hJ,hread⟩ := readLift x L js ps hr
    have hlen : ∀ t, (ev t J).length = T.1 := by have e := Option.some.inj ((hread x).symm.trans hr); rw [←e] at hl; simpa [ev] using hl
    have hb := K.holds (htest _ (List.mem_of_getElem? hT)) J (fun q hq => hL q (hJ hq)); by_cases hp : TestHolds T (ev x J)
    · exact ⟨L,1,hL,hb.mono fun t ht => ⟨T,_,hT,hread t,hlen t,rfl,Or.inl ⟨rfl,ht.mpr hp⟩⟩⟩
    · exact ⟨L,0,hL,hb.mono fun t ht => ⟨T,_,hT,hread t,hlen t,rfl,Or.inr ⟨rfl,hp ∘ ht.mp⟩⟩⟩
  next => exact ⟨L,0,hL,.of_forall (fun _ => ⟨rfl,rfl⟩)⟩
  next => exact hr.elim
lemma lift_trace {T : List Test} {C : Controller} (htest : ∀ A ∈ T, IsGeometricTest A) {a b : Path} (ha : K.P a) (hb : K.P b) (hh : ∀ᶠ t in 𝓝 x, SolvesAt T C (a t) (b t)) :
    ∃ p q : Path, K.P p ∧ K.P q ∧ ∀ᶠ t in 𝓝 x, Irrational (dist (p t) (q t) / dist (a t) (b t)) := by
  obtain ⟨ha',_⟩ := hh.self_of_nhds
  let Reach (s : State) := ∃ L : List Path, (∀ p ∈ L, K.P p) ∧ ev x L = s.2 ∧ ∀ᶠ t in 𝓝 x, Relation.ReflTransGen (Next T C) ([], [a t,b t]) (s.1,ev t L)
  have hr : Reach ([],[a x,b x]) := ⟨[a,b],by simpa using And.intro ha hb,rfl,.of_forall fun _ => .refl⟩
  generalize he : (([], [a x,b x]) : State) = s at ha' hr; clear he; induction ha' with
  | intro s _ ih =>
    obtain ⟨L,hL,he,hR⟩ := hr; have hH := (hh.and hR).mono (fun t ht => ht.1.2 _ ht.2)
    rcases s with ⟨hist,P⟩; dsimp only at he; subst P; by_cases hstop : (C hist).1 = 0
    · have hbad (t : ℝ) : ¬ ∃ z, Next T C (hist, ev t L) z := by
        rintro ⟨z,r,_,hr⟩; rcases hcmd : C hist with ⟨tag,c,d⟩; rw [hcmd] at hstop; change tag = 0 at hstop; subst tag; simpa [Step,hcmd] using hr
      have halt := hH.mono (fun t h => h.resolve_left (hbad t)); obtain ⟨i,j,p,q,cmd,hip,hjq,_⟩ := halt.self_of_nhds; dsimp only at cmd hip hjq
      obtain ⟨pf,hpf,rfl⟩ : ∃ pf, L[i]? = some pf ∧ pf x = p := by simpa [ev] using hip
      obtain ⟨qf,hqf,rfl⟩ : ∃ qf, L[j]? = some qf ∧ qf x = q := by simpa [ev] using hjq
      refine ⟨pf,qf,hL _ (List.mem_of_getElem? hpf),hL _ (List.mem_of_getElem? hqf),?_⟩
      filter_upwards [halt] with t ht; obtain ⟨i',j',p,q,hcmd,hp,hq,hI⟩ := ht; change C hist = _ at hcmd; rw [cmd] at hcmd; simp only [Prod.mk.injEq,List.cons.injEq] at hcmd
      obtain ⟨_,⟨⟨rfl,rfl,_⟩,_⟩⟩ := hcmd; simp [ev,hpf,hqf] at hp hq; simpa [←hp,←hq] using hI
    · obtain ⟨D,r,hd,hD⟩ := K.replayOne htest L (C hist) hL (hH.mono (fun t h => by
        rcases h with ⟨s,r,_,hr⟩ | ⟨_,_,_,_,hc,_⟩
        · exact ⟨_,r,hr⟩
        · exact False.elim (hstop (congrArg Prod.fst hc))))
      exact ih (hist ++ [r],ev x D) ⟨r,rfl,hD.self_of_nhds⟩ ⟨D,hd,rfl,(hR.and hD).mono fun t h => h.1.tail ⟨r,rfl,h.2⟩⟩
lemma expDist {p q : Path} (hp : K.P p) (hq : K.P q) : K.G (fun t => Real.exp (dist (p t) (q t))) := by
  have hC := K.cosh_gp hp hq; apply K.congr (K.add hC (K.root (K.sub (K.sqr hC) K.one))); apply Eventually.of_forall; intro t; dsimp only
  have h := Real.cosh_sq_sub_sinh_sq (dist (p t) (q t))
  rw [show Real.cosh (dist (p t) (q t))^2 - 1 = Real.sinh (dist (p t) (q t))^2 by linarith only [h],Real.sqrt_sq (Real.sinh_nonneg_iff.mpr dist_nonneg),add_comm,Real.sinh_add_cosh]
lemma initial {tests : List Test} {C : Controller} (hx : 0 < x) (ht : ∀ T ∈ tests, IsGeometricTest T) (H : ∀ a b : Point, a ≠ b → SolvesAt tests C a b) :
    ∃ p q : Path, K.P p ∧ K.P q ∧ ∀ᶠ t in 𝓝 x, Irrational (dist (p t) (q t) / t) := by
  let a (t : ℝ) := UpperHalfPlane.I; let b (t : ℝ) : Point := ⟨⟨0, Real.exp t⟩,Real.exp_pos t⟩
  have he (t : ℝ) (ht : 0 < t) : dist (a t) (b t) = t := by
    rw [UpperHalfPlane.dist_of_re_eq (show (a t).re = (b t).re from rfl)]; change dist (Real.log 1) (Real.log (Real.exp t)) = t; simp [Real.dist_eq,ht.le]
  obtain ⟨p,q,hp,hq,hI⟩ := K.lift_trace (C := C) (a := a) (b := b) ht ⟨K.zero,K.one⟩ ⟨K.zero,K.var⟩ ((lt_mem_nhds hx).mono fun t ht => H _ _ (dist_pos.mp (by rwa [he t ht])))
  exact ⟨p,q,hp,hq,(hI.and (lt_mem_nhds hx)).mono fun t h => by simpa only [he t h.2] using h.1⟩
lemma local_ratio {g : ℝ → ℝ} (hx : 0 < x) (hg : K.G (fun t => Real.exp (g t))) (hi : ∀ᶠ t in 𝓝 x, Irrational (g t / t)) : ∃ c : ℝ, Irrational c ∧ ∀ᶠ t in 𝓝 x, g t = c*t := by
  obtain ⟨h,hh,hr⟩ := K.cont hg; obtain ⟨u,v,hm,he⟩ := (hr.and (hi.and (lt_mem_nhds hx))).exists_Ioo_subset
  let f (t : ℝ) := Real.log (h t) / t
  have hlog {t} (ht : t ∈ Ioo u v) : Real.log (h t) = g t := by rw [←(he ht).1,Real.log_exp]
  have hf : ContinuousOn f (Ioo u v) := (hh.continuousOn.log (fun t ht => (he ht).1 ▸ Real.exp_ne_zero (g t))).div continuousOn_id (fun t ht => (he ht).2.2.ne')
  have irr (t : ℝ) (ht : t ∈ Ioo u v) : Irrational (f t) := by simpa only [f,hlog ht] using (he ht).2.1
  refine ⟨f x,irr x hm,?_⟩; filter_upwards [Ioo_mem_nhds hm.1 hm.2] with y hy
  have e : f y = f x := by
    apply le_antisymm <;> by_contra! hn
    all_goals
      obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hn
      obtain ⟨z,hz,hzq⟩ := isPreconnected_Ioo.intermediate_value (by assumption) (by assumption) hf (show (q : ℝ) ∈ Icc _ _ from ⟨h₁.le,h₂.le⟩)
      exact irr z hz ⟨q,hzq.symm⟩
  rw [← hlog hy]; exact (div_eq_iff (he hy).2.2.ne').mp e
end Kit
lemma exp_independent {ι : Type} (S : Finset ι) (a b : ι → ℝ) {u v : ℝ} (huv : u < v) (hinj : Function.Injective a) (hz : ∀ x ∈ Ioo u v, ∑ i ∈ S, b i * Real.exp (a i * x) = 0) : ∀ i ∈ S, b i = 0 := by
  classical
  induction S using Finset.induction_on generalizing b with
  | empty => simp
  | @insert j S hj ih =>
    have hder (x : ℝ) (hx : x ∈ Ioo u v) : ∑ i ∈ insert j S, b i * (Real.exp (a i * x) * a i) = 0 := by
      have hd (i : ι) : HasDerivAt (fun y : ℝ => b i * Real.exp (a i * y)) (b i * (Real.exp (a i * x) * a i)) x := by simpa using (((hasDerivAt_id x).const_mul (a i)).exp.const_mul (b i))
      have hd' := HasDerivAt.fun_sum (u := insert j S) (fun i _ => hd i)
      have heq : (fun y : ℝ => ∑ i ∈ insert j S, b i * Real.exp (a i * y)) =ᶠ[𝓝 x] fun _ => 0 := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun y hy => hz y hy)
      exact hd'.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq)
    have hsub (x : ℝ) (hx : x ∈ Ioo u v) : ∑ i ∈ S, b i * (a i - a j) * Real.exp (a i * x) = 0 := by
      have e : ∑ i ∈ insert j S, b i * (a i - a j) * Real.exp (a i * x) = 0 := by
        calc
          _ = (∑ i ∈ insert j S, b i * (Real.exp (a i * x) * a i)) - (∑ i ∈ insert j S, b i * Real.exp (a i * x)) * a j := by rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intros; ring
          _ = 0 := by rw [hder x hx, hz x hx]; ring
      simpa [Finset.sum_insert hj] using e
    have hs (i : ι) (hi : i ∈ S) : b i = 0 := by
      have hh := ih (fun i => b i * (a i - a j)) hsub i hi
      exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (hinj.ne (fun h => hj (h ▸ hi))))
    intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi
    · obtain ⟨x, hx⟩ := nonempty_Ioo.mpr huv
      have hs' : ∑ k ∈ S, b k * Real.exp (a k * x) = 0 := Finset.sum_eq_zero (fun k hk => by rw [hs k hk, zero_mul])
      simpa [Finset.sum_insert hj, hs', Real.exp_ne_zero] using hz x hx
    · exact hs i hi
lemma obstruction {x : ℝ} (K : Kit x) {g : ℝ → ℝ} (hg : K.G (fun t => Real.exp (g t))) (hc : ∃ c : ℝ, Irrational c ∧ ∀ᶠ t in 𝓝 x, g t = c*t) : False := by
  classical
  obtain ⟨c,hi,hc⟩ := hc; let A (b : Bool) := if b then Real.exp (g x) else Real.exp x
  have nind : ¬ AlgebraicIndependent ℚ A := by
    intro hind; have htr := hind.transcendental_adjoin (s := {false}) (i := true) (by simp)
    have hset : A '' {false} = {Real.exp x} := image_singleton
    change Transcendental (Algebra.adjoin ℚ (A '' {false})) (Real.exp (g x)) at htr; rw [hset] at htr; exact htr (IntermediateField.isAlgebraic_adjoin_iff.mp (K.alg hg))
  rw [algebraicIndependent_iff] at nind; push_neg at nind; obtain ⟨p,hp0,hpne⟩ := nind
  let a (d : Bool →₀ ℕ) := (d false : ℝ) + d true * c
  have hinj : Function.Injective a := by
    intro i j h; change (i false : ℝ) + i true * c = (j false : ℝ) + j true * c at h
    rcases eq_or_ne (i true) (j true) with e|e
    · rw [e] at h; have ef : i false = j false := by exact_mod_cast add_right_cancel h
      exact Finsupp.ext (fun b => by cases b <;> assumption)
    · exfalso; apply hi.ne_rational ((j false : ℤ)-i false) ((i true : ℤ)-j true); push_cast; apply (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast e))).mpr; linarith only [h]
  have hP := K.poly (algebraMap ℚ ℝ) (fun r => K.q r) p (fun (b : Bool) (t : ℝ) => if b then Real.exp (g t) else Real.exp t) (fun b => by cases b <;> first | exact hg | exact K.var)
  have hs : ∀ᶠ t in 𝓝 x, ∑ i ∈ p.support, (algebraMap ℚ ℝ (MvPolynomial.coeff i p)) * Real.exp (a i * t) = 0 := by
    filter_upwards [K.stable hP hp0,hc] with t he hc; change MvPolynomial.eval₂ _ _ p = 0 at he; rw [MvPolynomial.eval₂_eq'] at he
    simp only [Fintype.prod_bool,hc,Bool.false_eq_true,if_false,if_true,← Real.exp_nat_mul,← Real.exp_add] at he
    convert he using 2 with d; dsimp [a]; ring_nf
  obtain ⟨u,v,hm,he⟩ := hs.exists_Ioo_subset
  have hall := exp_independent p.support a (fun i => algebraMap ℚ ℝ (MvPolynomial.coeff i p)) (hm.1.trans hm.2) hinj (fun _ ht => he ht)
  obtain ⟨i,hmem⟩ := Finset.nonempty_of_ne_empty (by simpa using hpne : p.support ≠ ∅)
  exact (MvPolynomial.mem_support_iff.mp hmem) ((map_eq_zero_iff (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective).mp (hall i hmem))
end UniformGeometry

theorem OMA.solution : type_of% @OMA.S_mo_201160.main := by
  rintro ⟨tests,c,ht,_,h⟩
  obtain ⟨x,hx,⟨K⟩⟩ := UniformGeometry.kit_exists
  obtain ⟨p,q,hp,hq,hr⟩ := K.initial hx ht h
  exact UniformGeometry.obstruction K (K.expDist hp hq) (K.local_ratio hx (K.expDist hp hq) hr)
