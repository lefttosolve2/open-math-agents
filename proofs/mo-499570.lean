import OMAStatements.S_mo_499570

namespace Counter
open OMA.S_mo_499570
noncomputable section
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S := Metric.sphere (0 : E 4) 1
abbrev X := V 3
abbrev anti := antipodal 3

def vec {n : ℕ} (a : Fin n → ℝ) : E n := WithLp.toLp 2 a
lemma dot {n : ℕ} (u v : E n) : inner ℝ u v = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]
lemma norm3 (u : E 3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, dot, Fin.sum_univ_three]; ring
lemma norm4 (u : E 4) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, dot, Fin.sum_univ_four]; ring

def A (s : E 4) : ℂ := ⟨s 0,s 1⟩
def B (s : E 4) : ℂ := ⟨s 2,s 3⟩
def Z (a b : ℂ) : Fin 3 → ℂ := ![a^2-b^2, Complex.I*(a^2+b^2), 2*a*b]
def U (s : E 4) : E 3 := vec fun i => (Z (A s) (B s) i).re
def W (s : E 4) : E 3 := vec fun i => (Z (A s) (B s) i).im
lemma uw (s : E 4) : ‖U s‖^2 = (‖s‖^2)^2 ∧ ‖W s‖^2 = (‖s‖^2)^2 ∧ inner ℝ (U s) (W s) = 0 := by
  simp only [norm3, norm4, dot, Fin.sum_univ_three]
  refine ⟨?_,?_,?_⟩ <;> simp [U,W,vec,Z,A,B,pow_two,Complex.mul_re,Complex.mul_im] <;> ring

def spin : C(S, X) where
  toFun s := ⟨(U s, W s), by
    have h : ‖s.val‖ = 1 := by simp
    obtain ⟨h₁,h₂,h₃⟩ := uw s
    rw [h] at h₁ h₂
    exact ⟨by nlinarith [norm_nonneg (U s)], by nlinarith [norm_nonneg (W s)], h₃⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    all_goals apply (PiLp.continuous_toLp 2 _).comp; apply continuous_pi; intro i; fin_cases i <;> simp [U,W,vec,Z,A,B,pow_two,Complex.mul_re,Complex.mul_im] <;> fun_prop
lemma Zsurj (x y z : ℂ) (h : x^2+y^2+z^2=0) : ∃ a b : ℂ, Z a b = ![x,y,z] := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq ((x-Complex.I*y)/2) (n := 2) (by decide)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq ((-x-Complex.I*y)/2) (n := 2) (by decide)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have h₁ : a^2-b^2=x := by linear_combination ha-hb
  have h₂ : Complex.I*(a^2+b^2)=y := by linear_combination Complex.I * ha + Complex.I * hb - y * hI
  have h₃ : (2*a*b)^2=z^2 := by
    calc
      _ = 4*a^2*b^2 := by ring
      _ = _ := by rw [ha,hb]; linear_combination -h + y^2 * hI
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₃ with e|e
  · exact ⟨a,b, by simp [Z,h₁,h₂,e]⟩
  · exact ⟨a,-b, by simp [Z,h₁,h₂,e]⟩
lemma spinSurj : Function.Surjective spin := by
  rintro ⟨⟨u,v⟩, hu,hv,ho⟩
  change ‖u‖ = 1 at hu
  change ‖v‖ = 1 at hv
  change inner ℝ u v = 0 at ho
  let z (i : Fin 3) : ℂ := ⟨u i, v i⟩
  have hz : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 0 := by
    rw [dot, Fin.sum_univ_three] at ho
    apply Complex.ext <;> simp [z,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith [norm3 u,norm3 v]
  obtain ⟨a,b,hab⟩ := Zsurj _ _ _ hz
  let s := vec ![a.re,a.im,b.re,b.im]
  have ha : A s = a := rfl
  have hb : B s = b := rfl
  have eqz : Z (A s) (B s) = z := by rw [ha,hb,hab]; funext i; fin_cases i <;> rfl
  have eu : U s = u := by ext i; exact congrArg Complex.re (congrFun eqz i)
  have ev : W s = v := by ext i; exact congrArg Complex.im (congrFun eqz i)
  have h := (uw s).1
  rw [eu,hu] at h
  have hn : ‖s‖^2 = 1 := by nlinarith [sq_nonneg ‖s‖, sq_nonneg (‖s‖^2-1)]
  refine ⟨⟨s, by rw [Metric.mem_sphere,dist_zero_right]; nlinarith [norm_nonneg s]⟩, Subtype.ext (Prod.ext eu ev)⟩
lemma Zfiber {a b c d : ℂ} (h : Z a b = Z c d) : (a=c ∧ b=d) ∨ (a= -c ∧ b= -d) := by
  have h0 : a^2-b^2 = c^2-d^2 := congrFun h 0
  have h1 : Complex.I*(a^2+b^2) = Complex.I*(c^2+d^2) := congrFun h 1
  have hs := mul_left_cancel₀ Complex.I_ne_zero h1
  have h2 : 2*a*b=2*c*d := congrFun h 2
  have ha : a^2=c^2 := by linear_combination (hs+h0)/2
  have hb : b^2=d^2 := by linear_combination (hs-h0)/2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with rfl|rfl <;> rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with rfl|rfl <;> simp_all <;> grind
lemma ABext {s t : E 4} (ha : A s = A t) (hb : B s = B t) : s = t := by
  ext i
  fin_cases i
  · exact congrArg Complex.re ha
  · exact congrArg Complex.im ha
  · exact congrArg Complex.re hb
  · exact congrArg Complex.im hb
lemma spinFiber (s t : S) : spin s = spin t ↔ s = t ∨ s = -t := by
  have na : A (-t.val) = -A t := rfl
  have nb : B (-t.val) = -B t := rfl
  constructor
  · intro h
    have hz : Z (A s) (B s) = Z (A t) (B t) := by
      funext i; apply Complex.ext
      · exact congrArg (fun x : X => x.val.1 i) h
      · exact congrArg (fun x : X => x.val.2 i) h
    rcases Zfiber hz with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Or.inl (Subtype.ext (ABext ha hb))
    · exact Or.inr (Subtype.ext (ABext (ha.trans na.symm) (hb.trans nb.symm)))
  · rintro (rfl|rfl)
    · rfl
    · have hz : Z (A (-t.val)) (B (-t.val)) = Z (A t) (B t) := by simp [na,nb,Z]
      exact Subtype.ext (Prod.ext (by ext i; exact congrArg Complex.re (congrFun hz i)) (by ext i; exact congrArg Complex.im (congrFun hz i)))

abbrev G := Metric.sphere (0 : ℝ) 1
lemma sign (g : G) : g = 1 ∨ g = -1 := by
  have h : |(g : ℝ)| = 1 := norm_eq_of_mem_sphere g
  rcases abs_choice (g : ℝ) with hh|hh
  · left; apply Subtype.ext; dsimp; linarith
  · right; apply Subtype.ext; change (g : ℝ) = -1; linarith
lemma signact (s : S) : (-1 : G) • s = -s := by
  apply Subtype.ext
  change (-1 : ℝ) • (s : E 4) = -s.val
  simp
lemma nosign (s : S) : s ≠ -s := ne_neg_of_mem_unit_sphere ℝ s
lemma cover : IsCoveringMap spin := by
  have hq := spin.continuous.isClosedMap.isQuotientMap spin.continuous spinSurj
  have hd : ∀ s : S, ∃ U ∈ nhds s, ∀ g : G, ((fun x : S => g • x) '' U ∩ U).Nonempty → g = 1 := by
    intro s
    obtain ⟨u,v,hu,hv,hsu,hsv,hdis⟩ := t2_separation (nosign s)
    refine ⟨u ∩ Neg.neg ⁻¹' v, (hu.inter (hv.preimage continuous_neg)).mem_nhds ⟨hsu,hsv⟩, ?_⟩
    intro g h
    rcases sign g with h'|rfl
    · exact h'
    · rcases h with ⟨y,⟨x,hx,rfl⟩,hy⟩
      exact (Set.disjoint_left.mp hdis (signact x ▸ hy.1) hx.2).elim
  have hh : IsQuotientCoveringMap spin G := {toIsQuotientMap := hq, apply_eq_iff_mem_orbit := by
                                                intro s t
                                                rw [spinFiber]; constructor
                                                · rintro (rfl|rfl)
                                                  · exact MulAction.mem_orbit_self _
                                                  · exact ⟨-1, signact t⟩
                                                · rintro ⟨g,rfl⟩
                                                  rcases sign g with rfl|rfl <;> simp [signact]
                                             disjoint := hd}
  exact hh.isCoveringMap
instance : ConnectedSpace X := by
  have : PathConnectedSpace S := by
    apply isPathConnected_iff_pathConnectedSpace.mp
    apply isPathConnected_sphere
    · rw [← Module.finrank_eq_rank]; norm_num [E]
    · norm_num
  exact spinSurj.connectedSpace spin.continuous
instance : CompactSpace X := ⟨spinSurj.range_eq ▸ isCompact_range spin.continuous⟩

lemma anti2 (x : X) : anti (anti x) = x := by apply Subtype.ext; change (- -x.val.1,- -x.val.2) = _; simp
lemma antiNe (x : X) : x ≠ anti x := by
  intro h
  let u : Metric.sphere (0 : E 3) 1 := ⟨x.val.1,by simpa only [Metric.mem_sphere,dist_zero_right] using x.property.1⟩
  exact ne_neg_of_mem_unit_sphere ℝ u (Subtype.ext (congrArg (fun y : X => y.val.1) h))
lemma orbit {x y : X} (h : p 3 x = p 3 y) : x = y ∨ x = anti y := by
  let orb : PV 3 → Set X := Quot.lift (fun t : X => {t,anti t}) (by
    rintro a b rfl
    rw [anti2]; ext; simp [or_comm])
  have eh := congrArg orb h
  change ({x,anti x} : Set X) = {y,anti y} at eh
  have : x ∈ ({x,anti x} : Set X) := by simp
  simpa using (eh ▸ this : x ∈ ({y,anti y} : Set X))
lemma persist {T Y : Type*} [TopologicalSpace T] [PreconnectedSpace T] [TopologicalSpace Y] [T2Space Y]
    {f g k : T → Y} (hf : Continuous f) (hg : Continuous g) (hk : Continuous k)
    (hn : ∀ t, g t ≠ k t) (h : ∀ t, f t = g t ∨ f t = k t) (a : T) (ha : f a = g a) (t : T) : f t = g t := by
  let s := {x | f x = g x}
  have hc : IsClosed s := isClosed_eq hf hg
  have he : sᶜ = {x | f x = k x} := by ext x; change (¬f x = g x) ↔ f x = k x; specialize h x; specialize hn x; grind
  have hd : IsClosed sᶜ := he ▸ isClosed_eq hf hk
  have hu := (show IsClopen s from ⟨hc,isClosed_compl_iff.mp hd⟩).eq_univ ⟨a,ha⟩
  exact (Set.eq_univ_iff_forall.mp hu) t
lemma obstruct (l : C(X,S)) (hl : ∀ x, l (anti x) = -l x) (v : X)
    (f g : F 3) (h₀ : f.val = spin.comp l) (h₁ : g.val = .const X v) : component f ≠ component g := by
  intro he
  obtain ⟨q⟩ : Joined f g := Quotient.exact he
  let H : C(unitInterval × X, X) := ⟨fun z => (q z.1).val z.2, by fun_prop⟩
  have h0 (x : X) : H (0,x) = spin (l x) := by change (q 0).val x = _; rw [q.source,h₀]; rfl
  have h1 (x : X) : H (1,x) = v := by change (q 1).val x = _; rw [q.target,h₁]; rfl
  let L := cover.liftHomotopy H l h0
  have hlift (t : unitInterval) (x : X) : spin (L (t,x)) = H (t,x) := congrFun (cover.liftHomotopy_lifts H l h0) (t,x)
  have hzero (x : X) : L (0,x) = l x := cover.liftHomotopy_zero H l h0 x
  let x := v
  have same (t : unitInterval) : H (t,anti x) = H (t,x) := by
    apply persist (f := fun t => H (t,anti x)) (g := fun t => H (t,x)) (k := fun t => anti (H (t,x))) (by fun_prop) (by fun_prop) (by fun_prop) (fun t => antiNe _) (fun t => orbit ((q t).property x)) 0 _ t
    rw [h0,h0,hl]
    exact (spinFiber _ _).2 (Or.inr rfl)
  have opp (t : unitInterval) : L (t,anti x) = -L (t,x) := by
    apply persist (f := fun t => L (t,anti x)) (g := fun t => -L (t,x)) (k := fun t => L (t,x)) (by fun_prop) (by fun_prop) (by fun_prop) (fun t => (nosign _).symm) _ 0 _ t
    · intro t
      exact ((spinFiber _ _).mp (by rw [hlift,hlift,same])).symm
    · rw [hzero,hzero,hl]
  have sameEnd : L (1,anti x) = L (1,x) := by
    apply persist (f := fun y => L (1,y)) (g := fun _ => L (1,x)) (k := fun _ => -L (1,x)) (by fun_prop) continuous_const continuous_const (fun _ => nosign _) _ x rfl (anti x)
    intro y; apply (spinFiber _ _).mp; rw [hlift,hlift,h1,h1]
  exact nosign _ (sameEnd.symm.trans (opp 1))

def cap (t : unitInterval) (u : E 3) : E 4 :=
  let a := Real.cos (t.val * (Real.pi / 2))
  vec ![Real.sin (t.val * (Real.pi / 2)), a * u 0, a * u 1, a * u 2]
lemma capNorm (t : unitInterval) (u : E 3) (hu : ‖u‖ = 1) : ‖cap t u‖ = 1 := by
  have h := norm3 u
  rw [hu] at h
  have e' : ‖cap t u‖^2 = 1 := by
    rw [norm4]; simp [cap,vec]
    linear_combination (Real.sin_sq_add_cos_sq (t.val * (Real.pi/2))) - Real.cos (t.val * (Real.pi/2)) ^ 2 * h
  nlinarith [norm_nonneg (cap t u)]
def liftCap : C(unitInterval × X, S) where
  toFun z := ⟨cap z.1 z.2.val.1, by simpa only [Metric.mem_sphere, dist_zero_right] using capNorm z.1 _ z.2.property.1⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp; apply continuous_pi; intro i; fin_cases i <;> simp [cap,vec] <;> fun_prop
def pole : S := ⟨vec ![1,0,0,0], by
  rw [Metric.mem_sphere,dist_zero_right]
  have h : ‖vec ![1,0,0,0]‖ ^ 2 = 1 := by rw [norm4]; change (1:ℝ)^2 + 0^2 + 0^2 + 0^2 = 1; norm_num
  nlinarith [norm_nonneg (vec ![1,0,0,0])]⟩
lemma capOdd (x : X) : liftCap (0,anti x) = -liftCap (0,x) := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [liftCap,cap,vec,anti,antipodal]
lemma capEnd (x : X) : liftCap (1,x) = pole := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [liftCap,cap,vec,pole]
lemma slices {Y : Type*} [TopologicalSpace Y] (H : C(unitInterval × X,Y)) (t : unitInterval) : (H.curry t).Homotopic (H.curry 1) := by
  let q : Path t 1 := { toFun := fun s => unitInterval.symm (unitInterval.symm t * unitInterval.symm s)
                        continuous_toFun := by fun_prop
                        source' := by simp
                        target' := by simp }
  exact ⟨{toFun := fun z => H (q z.1,z.2)
          continuous_toFun := by fun_prop
          map_zero_left := by intro x; change H (q 0,x) = H (t,x); rw [q.source]
          map_one_left := by intro x; change H (q 1,x) = H (1,x); rw [q.target]}⟩
lemma collapse (a b : Fhat 3)
    (ha : a.val = (spin.comp liftCap).curry 0) (hb : b.val = .const X (spin pole)) : component a = component b := by
  let H := spin.comp liftCap
  have hend : H.curry 1 = .const X (spin pole) := by ext1 x; change spin (liftCap (1,x)) = spin pole; rw [capEnd]
  have hh (t : unitInterval) : H.curry t ∈ Fhat 3 := by
    have hn := slices H t
    rw [hend] at hn
    left
    exact (hn.comp (.refl anti)).trans hn.symm
  apply ZerothHomotopy.sound
  exact { toFun := fun t => ⟨H.curry t,hh t⟩
          continuous_toFun := H.curry.continuous.subtype_mk _
          source' := Subtype.ext ha.symm
          target' := Subtype.ext (hend.trans hb.symm) }
lemma examplePair : ∃ f g : F 3, component f ≠ component g ∧ ∀ a b : Fhat 3, a.val = f.val → b.val = g.val → component a = component b := by
  let l := liftCap.curry 0
  let f : F 3 := ⟨spin.comp l,fun x => congrArg (p 3) ((spinFiber _ _).2 (Or.inr (capOdd x)))⟩
  let g : F 3 := ⟨.const X (spin pole),fun x => rfl⟩
  exact ⟨f,g,obstruct l capOdd _ f g rfl rfl,fun a b ha hb => collapse a b ha hb⟩
end
end Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499570.main) := by
  intro h
  obtain ⟨e,he,-⟩ := h 3 (by decide)
  obtain ⟨f,g,hfg,hh⟩ := Counter.examplePair
  obtain ⟨a,ha,ha'⟩ := he f
  obtain ⟨b,hb,hb'⟩ := he g
  exact hfg (e.injective (ha'.trans ((hh a b ha hb).trans hb'.symm)))