import OMAStatements.S_mo_357028

/-!
Sharp square Poincaré constant for horizontal Dirichlet sides and a global zero mean.
Credit: DiegoG7 (MO357028), xor2k (statement), and Nate Eldredge's suggestion
of one-dimensional inequalities. The ground-state, primitive, reflection,
and averaging arguments below prove the full registered C¹ target.
-/
open Set MeasureTheory Filter intervalIntegral
open scoped Topology
noncomputable section
namespace Poincare357028

def a (k x : ℝ) : ℝ := -k * Real.sin (k*(x-1/2))/Real.cos (k*(x-1/2))

lemma cos_pos {k : ℝ} (hk : 0<k) (hπ : k<Real.pi) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    0<Real.cos (k*(x-1/2)) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [mul_nonneg hk.le hx.1,mul_nonneg hk.le (sub_nonneg.mpr hx.2)]

lemma deriv_a {k x : ℝ} (hcos : Real.cos (k*(x-1/2))≠0) :
    HasDerivAt (a k) (-k^2-(a k x)^2) x := by
  have ht : HasDerivAt (fun y : ℝ => k*(y-1/2)) k x := by
    simpa using ((hasDerivAt_id' x).sub_const (1/2:ℝ)).const_mul k
  have h := (ht.sin.const_mul (-k)).div ht.cos hcos
  apply h.congr_deriv
  dsimp [a]
  simp only [one_div] at hcos ⊢
  generalize hcc : Real.cos (k*(x-(2:ℝ)⁻¹))=c at hcos ⊢
  generalize hss : Real.sin (k*(x-(2:ℝ)⁻¹))=s
  field_simp [hcos] <;> ring

lemma dirichlet_low (f f' : ℝ → ℝ) (hf : ∀ x,HasDerivAt f (f' x) x)
    (hc : Continuous f') (h0 : f 0=0) (h1 : f 1=0)
    {k : ℝ} (hk : 0<k) (hπ : k<Real.pi) :
    k^2*(∫ x in (0:ℝ)..1,f x^2) ≤ ∫ x in (0:ℝ)..1,f' x^2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hac : ContinuousOn (a k) (Icc (0:ℝ) 1) := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    exact (deriv_a (ne_of_gt (cos_pos hk hπ hx))).continuousAt
  let D : ℝ → ℝ := fun x => (-k^2-(a k x)^2)*f x^2+2*a k x*f x*f' x
  have hDc : ContinuousOn D (Icc (0:ℝ) 1) := by dsimp[D];fun_prop
  have hDi : IntervalIntegrable D volume 0 1 := hDc.intervalIntegrable_of_Icc (by norm_num)
  have hEi : IntervalIntegrable (fun x => f' x^2-k^2*f x^2) volume 0 1 :=
    (by fun_prop : Continuous (fun x => f' x^2-k^2*f x^2)).intervalIntegrable _ _
  have hFTC : (∫ x in (0:ℝ)..1,D x)=0 := by
    have hder (x : ℝ) (hx : x∈uIcc (0:ℝ) 1) :
        HasDerivAt (fun y => a k y*f y^2) (D x) x := by
      have hh := (deriv_a (ne_of_gt (cos_pos hk hπ (by simpa using hx)))).mul ((hf x).pow 2)
      exact hh.congr_deriv (by dsimp[D];ring)
    rw [integral_eq_sub_of_hasDerivAt hder hDi]
    simp [h0,h1]
  have hm := integral_mono_on (a:=0) (b:=1) (by norm_num) hDi hEi (fun x hx => ?_)
  · rw [hFTC,intervalIntegral.integral_sub (f:=fun x => f' x^2) (g:=fun x => k^2*f x^2)
      ((hc.pow 2).intervalIntegrable 0 1)
      (((hfc.pow 2).const_mul (k^2)).intervalIntegrable 0 1),intervalIntegral.integral_const_mul] at hm
    linarith
  · dsimp[D]
    nlinarith [sq_nonneg (f' x-a k x*f x)]

lemma dirichlet_unit (f f' : ℝ → ℝ) (hf : ∀ x,HasDerivAt f (f' x) x)
    (hc : Continuous f') (h0 : f 0=0) (h1 : f 1=0) :
    Real.pi^2*(∫ x in (0:ℝ)..1,f x^2) ≤ ∫ x in (0:ℝ)..1,f' x^2 := by
  have hs : Ioo (0:ℝ) Real.pi ⊆ {k : ℝ | k^2*(∫ x in (0:ℝ)..1,f x^2) ≤ ∫ x in (0:ℝ)..1,f' x^2} :=
    fun k hk => dirichlet_low f f' hf hc h0 h1 hk.1 hk.2
  have hclosed : IsClosed {k : ℝ | k^2*(∫ x in (0:ℝ)..1,f x^2) ≤ ∫ x in (0:ℝ)..1,f' x^2} :=
    isClosed_le (by fun_prop) continuous_const
  apply closure_minimal hs hclosed
  rw [closure_Ioo (ne_of_lt Real.pi_pos)]
  exact ⟨Real.pi_pos.le,le_rfl⟩


lemma neumann_unit (f f' : ℝ → ℝ) (hf : ∀ x,HasDerivAt f (f' x) x)
    (hc : Continuous f') (hmean : (∫ x in (0:ℝ)..1,f x)=0) :
    Real.pi^2*(∫ x in (0:ℝ)..1,f x^2) ≤ ∫ x in (0:ℝ)..1,f' x^2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  let F : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x,f t
  have hF (x : ℝ) : HasDerivAt F (f x) x :=
    integral_hasDerivAt_right (hfc.intervalIntegrable _ _)
      hfc.aestronglyMeasurable.stronglyMeasurableAtFilter hfc.continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  have hF0 : F 0=0 := by simp[F]
  have hF1 : F 1=0 := hmean
  have hdir := dirichlet_unit F f hF hfc hF0 hF1
  have hfi : IntervalIntegrable (fun x => f x^2) volume 0 1 :=
    (by fun_prop : Continuous (fun x => f x^2)).intervalIntegrable _ _
  have hcrossi : IntervalIntegrable (fun x => F x*f' x) volume 0 1 :=
    (by fun_prop : Continuous (fun x => F x*f' x)).intervalIntegrable _ _
  have hcross : (∫ x in (0:ℝ)..1,F x*f' x) = -(∫ x in (0:ℝ)..1,f x^2) := by
    have hprod (x : ℝ) : HasDerivAt (fun y => F y*f y) (f x^2+F x*f' x) x :=
      ((hF x).mul (hf x)).congr_deriv (by ring)
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hprod x) (hfi.add hcrossi)
    rw [intervalIntegral.integral_add hfi hcrossi] at hft
    simp only [hF0,hF1,zero_mul,sub_zero] at hft
    linarith
  have hpos : 0≤∫ x in (0:ℝ)..1,(f' x+Real.pi^2*F x)^2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x hx => sq_nonneg _)
  have hexp : (fun x => (f' x+Real.pi^2*F x)^2)=
      (fun x => (f' x^2+2*Real.pi^2*(F x*f' x))+Real.pi^4*F x^2) := by
    funext x;ring
  have h1i : IntervalIntegrable (fun x => f' x^2) volume 0 1 :=
    (by fun_prop : Continuous (fun x => f' x^2)).intervalIntegrable _ _
  have h2i : IntervalIntegrable (fun x => 2*Real.pi^2*(F x*f' x)) volume 0 1 :=
    (by fun_prop : Continuous (fun x => 2*Real.pi^2*(F x*f' x))).intervalIntegrable _ _
  have h3i : IntervalIntegrable (fun x => Real.pi^4*F x^2) volume 0 1 :=
    (by fun_prop : Continuous (fun x => Real.pi^4*F x^2)).intervalIntegrable _ _
  rw [hexp,intervalIntegral.integral_add (h1i.add h2i) h3i,
    intervalIntegral.integral_add h1i h2i,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hcross] at hpos
  have hscaled := mul_le_mul_of_nonneg_left hdir (sq_nonneg Real.pi)
  nlinarith

lemma affine_sq (f : ℝ → ℝ) {c : ℝ} (hc : c≠0) (d : ℝ) :
    (∫ x in (0:ℝ)..1,f (c*x+d)^2)=c⁻¹*(∫ x in d..c+d,f x^2) := by
  simpa only [mul_zero,mul_one,zero_add,smul_eq_mul] using
    intervalIntegral.integral_comp_mul_add (fun x : ℝ => f x^2) hc d (a:=0) (b:=1)

lemma affine_int (f : ℝ → ℝ) {c : ℝ} (hc : c≠0) (d : ℝ) :
    (∫ x in (0:ℝ)..1,f (c*x+d))=c⁻¹*(∫ x in d..c+d,f x) := by
  simpa only [mul_zero,mul_one,zero_add,smul_eq_mul] using
    intervalIntegral.integral_comp_mul_add f hc d (a:=0) (b:=1)

lemma dirichlet_interval (f f' : ℝ → ℝ) (hf : ∀ x,HasDerivAt f (f' x) x)
    (hc : Continuous f') {l r : ℝ} (hlr : l<r) (hl : f l=0) (hr : f r=0) :
    Real.pi^2*(∫ x in l..r,f x^2) ≤ (r-l)^2*(∫ x in l..r,f' x^2) := by
  let c := r-l
  have hcpos : 0<c := sub_pos.mpr hlr
  let F : ℝ → ℝ := fun x => f (c*x+l)
  let G : ℝ → ℝ := fun x => c*f' (c*x+l)
  have hF (x : ℝ) : HasDerivAt F (G x) x := by
    have hlin : HasDerivAt (fun y : ℝ => c*y+l) c x := by
      simpa using ((hasDerivAt_id' x).const_mul c).add_const l
    exact ((hf _).comp x hlin).congr_deriv (by dsimp[G];ring)
  have hG : Continuous G := by dsimp[G];fun_prop
  have hF0 : F 0=0 := by simpa[F] using hl
  have hF1 : F 1=0 := by simpa[F,c] using hr
  have h := dirichlet_unit F G hF hG hF0 hF1
  have hleft : (∫ x in (0:ℝ)..1,F x^2)=c⁻¹*(∫ x in l..r,f x^2) := by
    simpa [F,c] using affine_sq f hcpos.ne' l
  have hright : (∫ x in (0:ℝ)..1,G x^2)=c*(∫ x in l..r,f' x^2) := by
    simp only [G,mul_pow]
    rw [intervalIntegral.integral_const_mul,affine_sq f' hcpos.ne' l]
    have he : c+l=r := by dsimp[c];ring
    rw [he]
    field_simp
    <;> ring
  rw [hleft,hright] at h
  have hh := mul_le_mul_of_nonneg_left h hcpos.le
  have he : c*(Real.pi^2*(c⁻¹*(∫ x in l..r,f x^2)))=Real.pi^2*(∫ x in l..r,f x^2) := by
    field_simp
  rw [he] at hh
  simpa only [c,pow_two,mul_assoc] using hh

lemma neumann_interval (f f' : ℝ → ℝ) (hf : ∀ x,HasDerivAt f (f' x) x)
    (hc : Continuous f') {l r : ℝ} (hlr : l<r) (hm : (∫ x in l..r,f x)=0) :
    Real.pi^2*(∫ x in l..r,f x^2) ≤ (r-l)^2*(∫ x in l..r,f' x^2) := by
  let c := r-l
  have hcpos : 0<c := sub_pos.mpr hlr
  let F : ℝ → ℝ := fun x => f (c*x+l)
  let G : ℝ → ℝ := fun x => c*f' (c*x+l)
  have hF (x : ℝ) : HasDerivAt F (G x) x := by
    have hlin : HasDerivAt (fun y : ℝ => c*y+l) c x := by
      simpa using ((hasDerivAt_id' x).const_mul c).add_const l
    exact ((hf _).comp x hlin).congr_deriv (by dsimp[G];ring)
  have hG : Continuous G := by dsimp[G];fun_prop
  have hFm : (∫ x in (0:ℝ)..1,F x)=0 := by
    rw [show (fun x => F x)=(fun x => f (c*x+l)) from rfl,affine_int f hcpos.ne' l]
    have he : c+l=r := by dsimp[c];ring
    rw [he,hm,mul_zero]
  have h := neumann_unit F G hF hG hFm
  have hleft : (∫ x in (0:ℝ)..1,F x^2)=c⁻¹*(∫ x in l..r,f x^2) := by
    simpa [F,c] using affine_sq f hcpos.ne' l
  have hright : (∫ x in (0:ℝ)..1,G x^2)=c*(∫ x in l..r,f' x^2) := by
    simp only [G,mul_pow]
    rw [intervalIntegral.integral_const_mul,affine_sq f' hcpos.ne' l]
    have he : c+l=r := by dsimp[c];ring
    rw [he]
    field_simp <;> ring
  rw [hleft,hright] at h
  have hh := mul_le_mul_of_nonneg_left h hcpos.le
  have he : c*(Real.pi^2*(c⁻¹*(∫ x in l..r,f x^2)))=Real.pi^2*(∫ x in l..r,f x^2) := by
    field_simp
  rw [he] at hh
  simpa only [c,pow_two,mul_assoc] using hh

lemma half_pair_integral (q : ℝ → ℝ) (hq : Continuous q) :
    (∫ x in (0:ℝ)..(1/2:ℝ),(q x+q (1-x))/2)=(∫ x in (0:ℝ)..1,q x)/2 := by
  have heq : (fun x => (q x+q (1-x))/2)=(fun x => (q x+q (1-x))*(1/2:ℝ)) := by
    funext x;ring
  have hrev : (∫ x in (0:ℝ)..(1/2:ℝ),q (1-x))=(∫ x in (1/2:ℝ)..1,q x) := by
    have h := intervalIntegral.integral_comp_sub_left q (1:ℝ) (a:=0) (b:=1/2)
    norm_num only [sub_zero,show (1:ℝ)-1/2=1/2 by norm_num] at h
    exact h
  have hqr : Continuous (fun x : ℝ => q (1-x)) := by fun_prop
  rw [heq,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (hq.intervalIntegrable _ _) (hqr.intervalIntegrable _ _),hrev,
    intervalIntegral.integral_add_adjacent_intervals (hq.intervalIntegrable 0 (1/2))
      (hq.intervalIntegrable (1/2) 1)]
  ring

lemma mean_zero_dirichlet_unit (f f' : ℝ → ℝ) (hf : ∀ x,HasDerivAt f (f' x) x)
    (hc : Continuous f') (h0 : f 0=0) (h1 : f 1=0)
    (hmean : (∫ x in (0:ℝ)..1,f x)=0) :
    4*Real.pi^2*(∫ x in (0:ℝ)..1,f x^2) ≤ ∫ x in (0:ℝ)..1,f' x^2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  let S : ℝ → ℝ := fun x => (f x+f (1-x))/2
  let A : ℝ → ℝ := fun x => (f x-f (1-x))/2
  let S' : ℝ → ℝ := fun x => (f' x-f' (1-x))/2
  let A' : ℝ → ℝ := fun x => (f' x+f' (1-x))/2
  have hS (x : ℝ) : HasDerivAt S (S' x) x := by
    have hr := (hf (1-x)).comp x ((hasDerivAt_id' x).const_sub 1)
    exact (((hf x).add hr).div_const 2).congr_deriv (by dsimp[S'];ring)
  have hA (x : ℝ) : HasDerivAt A (A' x) x := by
    have hr := (hf (1-x)).comp x ((hasDerivAt_id' x).const_sub 1)
    exact (((hf x).sub hr).div_const 2).congr_deriv (by dsimp[A'];ring)
  have hSc : Continuous S := by dsimp[S];fun_prop
  have hAc : Continuous A := by dsimp[A];fun_prop
  have hS'c : Continuous S' := by dsimp[S'];fun_prop
  have hA'c : Continuous A' := by dsimp[A'];fun_prop
  have hSm : (∫ x in (0:ℝ)..(1/2:ℝ),S x)=0 := by
    have h := half_pair_integral f hfc
    change (∫ x in (0:ℝ)..(1/2:ℝ),S x)=(∫ x in (0:ℝ)..1,f x)/2 at h
    rw [h,hmean];norm_num
  have hA0 : A 0=0 := by simp [A,h0,h1]
  have hAh : A (1/2)=0 := by dsimp[A];norm_num
  have hNs := neumann_interval S S' hS hS'c (l:=0) (r:=1/2) (by norm_num) hSm
  have hDa := dirichlet_interval A A' hA hA'c (l:=0) (r:=1/2) (by norm_num) hA0 hAh
  have hnorm : (∫ x in (0:ℝ)..(1/2:ℝ),S x^2)+(∫ x in (0:ℝ)..(1/2:ℝ),A x^2)=
      (∫ x in (0:ℝ)..1,f x^2)/2 := by
    rw [←intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun x => S x^2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun x => A x^2)).intervalIntegrable _ _)]
    calc
      _ = ∫ x in (0:ℝ)..(1/2:ℝ),(f x^2+f (1-x)^2)/2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp[S,A];ring
      _ = _ := half_pair_integral (fun x => f x^2) (by fun_prop)
  have henergy : (∫ x in (0:ℝ)..(1/2:ℝ),S' x^2)+(∫ x in (0:ℝ)..(1/2:ℝ),A' x^2)=
      (∫ x in (0:ℝ)..1,f' x^2)/2 := by
    rw [←intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun x => S' x^2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun x => A' x^2)).intervalIntegrable _ _)]
    calc
      _ = ∫ x in (0:ℝ)..(1/2:ℝ),(f' x^2+f' (1-x)^2)/2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp[S',A'];ring
      _ = _ := half_pair_integral (fun x => f' x^2) (by fun_prop)
  norm_num at hNs hDa
  have hnorm_scaled := congrArg (fun z : ℝ => Real.pi^2*z) hnorm
  nlinarith


def ave (u : ℝ×ℝ → ℝ) (y : ℝ) : ℝ := ∫ x in (0:ℝ)..1,u (x,y)
lemma ave_cont (u : ℝ×ℝ → ℝ) (hu : Continuous u) : Continuous (ave u) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop : Continuous (fun p : ℝ×ℝ => u (p.2,p.1))) 0 1

lemma swap_integrals (u : ℝ×ℝ → ℝ) (hu : Continuous u) :
    (∫ x in (0:ℝ)..1,∫ y in (0:ℝ)..1,u (x,y))=
      (∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..1,u (x,y)) := by
  have hi : Integrable u ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    apply (ContinuousOn.integrableOn_compact (μ:=volume.prod volume)
      (isCompact_Icc.prod isCompact_Icc) hu.continuousOn).mono_set
    exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  simpa only [intervalIntegral.integral_of_le zero_le_one,Function.uncurry] using
    (MeasureTheory.integral_integral_swap (f:=fun x y : ℝ => u (x,y)) hi)

lemma ave_deriv (u v : ℝ×ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
    (hd : ∀ x y,HasDerivAt (fun t => u (x,t)) (v (x,y)) y) (y₀ : ℝ) :
    HasDerivAt (ave u) (ave v y₀) y₀ := by
  let K := (Icc (0:ℝ) 1) ×ˢ (Icc (y₀-1) (y₀+1))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hK.bddAbove_image hv.norm.continuousOn
  have hmeas : ∀ᶠ y in 𝓝 y₀,AEStronglyMeasurable (fun x : ℝ => u (x,y)) (volume.restrict (uIoc (0:ℝ) 1)) := by
    apply Filter.Eventually.of_forall
    intro y
    exact (by fun_prop : Continuous (fun x : ℝ => u (x,y))).aestronglyMeasurable
  have hi : IntervalIntegrable (fun x : ℝ => u (x,y₀)) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => u (x,y₀))).intervalIntegrable _ _
  have hvm : AEStronglyMeasurable (fun x : ℝ => v (x,y₀)) (volume.restrict (uIoc (0:ℝ) 1)) :=
    (by fun_prop : Continuous (fun x : ℝ => v (x,y₀))).aestronglyMeasurable
  have hb : ∀ᵐ x : ℝ ∂volume,x∈uIoc (0:ℝ) 1 → ∀ y∈Icc (y₀-1) (y₀+1),‖v (x,y)‖≤M := by
    filter_upwards [] with x
    intro hx y hy
    have hx' : x∈Ioc (0:ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using hx
    exact hM ⟨(x,y),⟨Ioc_subset_Icc_self hx',hy⟩,rfl⟩
  have hdc : ∀ᵐ x : ℝ ∂volume,x∈uIoc (0:ℝ) 1 → ∀ y∈Icc (y₀-1) (y₀+1),
      HasDerivAt (fun t => u (x,t)) (v (x,y)) y := by
    filter_upwards [] with x
    intro hx y hy
    exact hd x y
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (a:=0) (b:=1) (F:=fun y x => u (x,y)) (F':=fun y x => v (x,y))
    (bound:=fun _ : ℝ => M)
    (Icc_mem_nhds (by linarith : y₀-1<y₀) (by linarith : y₀<y₀+1))
    hmeas hi hvm hb intervalIntegrable_const hdc
  exact h.2

lemma slice_dx (u : ℝ×ℝ → ℝ) (hu : ContDiff ℝ 1 u) (x y : ℝ) :
    HasDerivAt (fun t => u (t,y)) (fderiv ℝ u (x,y) (1,0)) x := by
  exact (hu.differentiable (by norm_num) (x,y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
lemma slice_dy (u : ℝ×ℝ → ℝ) (hu : ContDiff ℝ 1 u) (x y : ℝ) :
    HasDerivAt (fun t => u (x,t)) (fderiv ℝ u (x,y) (0,1)) y := by
  exact (hu.differentiable (by norm_num) (x,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
lemma partial_cont (u : ℝ×ℝ → ℝ) (hu : ContDiff ℝ 1 u) (v : ℝ×ℝ) :
    Continuous (fun p => fderiv ℝ u p v) :=
  (hu.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const)


lemma ave_sq_sub (f : ℝ → ℝ) (hf : Continuous f) (m : ℝ) :
    (∫ x in (0:ℝ)..1,(f x-m)^2)=
      (∫ x in (0:ℝ)..1,f x^2)-2*m*(∫ x in (0:ℝ)..1,f x)+m^2 := by
  have he : (fun x => (f x-m)^2)=(fun x => (f x^2-2*m*f x)+m^2) := by
    funext x;ring
  rw [he,intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun x => f x^2-2*m*f x)).intervalIntegrable _ _)
    intervalIntegrable_const,
    intervalIntegral.integral_sub (f:=fun x => f x^2) (g:=fun x => 2*m*f x) ((hf.pow 2).intervalIntegrable _ _)
      ((hf.const_mul (2*m)).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  simp

lemma tensor_ineq (u ux uy : ℝ×ℝ → ℝ) (hu : Continuous u)
    (hux : Continuous ux) (huy : Continuous uy)
    (hdx : ∀ x y,HasDerivAt (fun t => u (t,y)) (ux (x,y)) x)
    (hdy : ∀ x y,HasDerivAt (fun t => u (x,t)) (uy (x,y)) y)
    (hb : ∀ x∈Icc (0:ℝ) 1,u (x,0)=0 ∧ u (x,1)=0)
    (hm : (∫ y in (0:ℝ)..1,ave u y)=0) :
    2*Real.pi^2*(∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..1,u (x,y)^2) ≤
      ∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..1,ux (x,y)^2+uy (x,y)^2 := by
  let v := ave u
  let p := ave uy
  let w : ℝ×ℝ → ℝ := fun z => u z-v z.2
  let wy : ℝ×ℝ → ℝ := fun z => uy z-p z.2
  have hv : Continuous v := ave_cont u hu
  have hp : Continuous p := ave_cont uy huy
  have hw : Continuous w := by dsimp[w];fun_prop
  have hwy : Continuous wy := by dsimp[wy];fun_prop
  have hvd (y : ℝ) : HasDerivAt v (p y) y := ave_deriv u uy hu huy hdy y
  have hv0 : v 0=0 := by
    change (∫ x in (0:ℝ)..1,u (x,0))=0
    calc
      _ = ∫ x in (0:ℝ)..1,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact (hb x (by simpa using hx)).1
      _ = 0 := by simp
  have hv1 : v 1=0 := by
    change (∫ x in (0:ℝ)..1,u (x,1))=0
    calc
      _ = ∫ x in (0:ℝ)..1,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact (hb x (by simpa using hx)).2
      _ = 0 := by simp
  have hwdx (x y : ℝ) : HasDerivAt (fun t => w (t,y)) (ux (x,y)) x :=
    (hdx x y).sub_const (v y)
  have hwdy (x y : ℝ) : HasDerivAt (fun t => w (x,t)) (wy (x,y)) y :=
    (hdy x y).sub (hvd y)
  have hwm (y : ℝ) : (∫ x in (0:ℝ)..1,w (x,y))=0 := by
    dsimp[w,v,ave]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun x : ℝ => u (x,y))).intervalIntegrable _ _)
      intervalIntegrable_const]
    simp
  have hw0 (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : w (x,0)=0 := by
    dsimp[w];rw [(hb x hx).1,hv0];ring
  have hw1 (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : w (x,1)=0 := by
    dsimp[w];rw [(hb x hx).2,hv1];ring
  have hEx : Real.pi^2*(∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..1,w (x,y)^2) ≤
      ∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..1,ux (x,y)^2 := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one
      (((ave_cont (fun z => w z^2) (by fun_prop)).const_mul _).intervalIntegrable _ _)
      ((ave_cont (fun z => ux z^2) (by fun_prop)).intervalIntegrable _ _)
    intro y hy
    exact neumann_unit (fun x => w (x,y)) (fun x => ux (x,y))
      (fun x => hwdx x y) (by fun_prop) (hwm y)
  have hEy : Real.pi^2*(∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..1,w (x,y)^2) ≤
      ∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..1,wy (x,y)^2 := by
    rw [←swap_integrals (fun z => w z^2) (by fun_prop),
      ←swap_integrals (fun z => wy z^2) (by fun_prop),←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one
      (((ave_cont (fun z : ℝ×ℝ => w (z.2,z.1)^2) (by fun_prop)).const_mul _).intervalIntegrable _ _)
      ((ave_cont (fun z : ℝ×ℝ => wy (z.2,z.1)^2) (by fun_prop)).intervalIntegrable _ _)
    intro x hx
    exact dirichlet_unit (fun y => w (x,y)) (fun y => wy (x,y))
      (fun y => hwdy x y) (by fun_prop) (hw0 x hx) (hw1 x hx)
  have hEv := mean_zero_dirichlet_unit v p hvd hp hv0 hv1 hm
  have hnorm : (∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..1,u (x,y)^2)=
      (∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..1,w (x,y)^2)+(∫ y in (0:ℝ)..1,v y^2) := by
    rw [←intervalIntegral.integral_add (f:=fun y => ∫ x in (0:ℝ)..1,w (x,y)^2) (g:=fun y => v y^2)
      ((ave_cont (fun z => w z^2) (by fun_prop)).intervalIntegrable _ _)
      ((hv.pow 2).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro y hy
    have hh := ave_sq_sub (fun x => u (x,y)) (by fun_prop) (v y)
    change (∫ x in (0:ℝ)..1,w (x,y)^2)=
      (∫ x in (0:ℝ)..1,u (x,y)^2)-2*v y*v y+(v y)^2 at hh
    nlinarith
  have hener : (∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..1,uy (x,y)^2)=
      (∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..1,wy (x,y)^2)+(∫ y in (0:ℝ)..1,p y^2) := by
    rw [←intervalIntegral.integral_add (f:=fun y => ∫ x in (0:ℝ)..1,wy (x,y)^2) (g:=fun y => p y^2)
      ((ave_cont (fun z => wy z^2) (by fun_prop)).intervalIntegrable _ _)
      ((hp.pow 2).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro y hy
    have hh := ave_sq_sub (fun x => uy (x,y)) (by fun_prop) (p y)
    change (∫ x in (0:ℝ)..1,wy (x,y)^2)=
      (∫ x in (0:ℝ)..1,uy (x,y)^2)-2*p y*p y+(p y)^2 at hh
    nlinarith
  have hsplit : (∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..1,ux (x,y)^2+uy (x,y)^2)=
      (∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..1,ux (x,y)^2)+
      (∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..1,uy (x,y)^2) := by
    calc
      _ = ∫ y in (0:ℝ)..1,(∫ x in (0:ℝ)..1,ux (x,y)^2)+(∫ x in (0:ℝ)..1,uy (x,y)^2) := by
        apply intervalIntegral.integral_congr
        intro y hy
        exact intervalIntegral.integral_add
          ((by fun_prop : Continuous (fun x : ℝ => ux (x,y)^2)).intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun x : ℝ => uy (x,y)^2)).intervalIntegrable _ _)
      _ = _ := intervalIntegral.integral_add
        ((ave_cont (fun z => ux z^2) (by fun_prop)).intervalIntegrable _ _)
        ((ave_cont (fun z => uy z^2) (by fun_prop)).intervalIntegrable _ _)
  have hNv : 0≤∫ y in (0:ℝ)..1,v y^2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun y hy => sq_nonneg _)
  rw [hsplit,hnorm,hener]
  nlinarith [mul_nonneg (sq_nonneg Real.pi) hNv]


def extremal (p : ℝ×ℝ) : ℝ := Real.cos (Real.pi*p.1)*Real.sin (Real.pi*p.2)

lemma ext_contDiff : ContDiff ℝ 1 extremal := by unfold extremal;fun_prop
lemma ext_dx (x y : ℝ) : fderiv ℝ extremal (x,y) (1,0) =
    -Real.pi*Real.sin (Real.pi*x)*Real.sin (Real.pi*y) := by
  have h := ((hasFDerivAt_fst (𝕜:=ℝ) (p:=(x,y))).const_mul Real.pi).cos |>.mul
    (((hasFDerivAt_snd (𝕜:=ℝ) (p:=(x,y))).const_mul Real.pi).sin)
  change HasFDerivAt extremal _ (x,y) at h
  rw [h.fderiv]
  simp
  ring
lemma ext_dy (x y : ℝ) : fderiv ℝ extremal (x,y) (0,1) =
    Real.pi*Real.cos (Real.pi*x)*Real.cos (Real.pi*y) := by
  have h := ((hasFDerivAt_fst (𝕜:=ℝ) (p:=(x,y))).const_mul Real.pi).cos |>.mul
    (((hasFDerivAt_snd (𝕜:=ℝ) (p:=(x,y))).const_mul Real.pi).sin)
  change HasFDerivAt extremal _ (x,y) at h
  rw [h.fderiv]
  simp
  ring

lemma int_sin_sq : (∫ x in (0:ℝ)..1,Real.sin (Real.pi*x)^2)=1/2 := by
  rw [integral_comp_mul_left (fun t : ℝ => Real.sin t^2) Real.pi_ne_zero,integral_sin_sq]
  simp <;> field_simp [Real.pi_ne_zero]
lemma int_cos_sq : (∫ x in (0:ℝ)..1,Real.cos (Real.pi*x)^2)=1/2 := by
  rw [integral_comp_mul_left (fun t : ℝ => Real.cos t^2) Real.pi_ne_zero,integral_cos_sq]
  simp <;> field_simp [Real.pi_ne_zero]
lemma int_cos : (∫ x in (0:ℝ)..1,Real.cos (Real.pi*x))=0 := by
  rw [integral_comp_mul_left _ Real.pi_ne_zero,integral_cos]
  simp

lemma ext_mean : (∫ x in (0:ℝ)..1,∫ y in (0:ℝ)..1,extremal (x,y))=0 := by
  simp only [extremal,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const,int_cos,zero_mul]
lemma ext_sq : (∫ x in (0:ℝ)..1,∫ y in (0:ℝ)..1,extremal (x,y)^2)=1/4 := by
  simp only [extremal,mul_pow,intervalIntegral.integral_const_mul]
  rw [int_sin_sq,intervalIntegral.integral_mul_const,int_cos_sq]
  norm_num
lemma ext_energy : (∫ x in (0:ℝ)..1,∫ y in (0:ℝ)..1,
    (fderiv ℝ extremal (x,y) (1,0))^2+(fderiv ℝ extremal (x,y) (0,1))^2)=Real.pi^2/2 := by
  simp_rw [ext_dx,ext_dy,mul_pow,neg_sq]
  have hs (x : ℝ) : IntervalIntegrable (fun y => Real.pi^2*Real.sin (Real.pi*x)^2*Real.sin (Real.pi*y)^2) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc (x : ℝ) : IntervalIntegrable (fun y => Real.pi^2*Real.cos (Real.pi*x)^2*Real.cos (Real.pi*y)^2) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  simp_rw [intervalIntegral.integral_add (hs _) (hc _),intervalIntegral.integral_const_mul,int_sin_sq,int_cos_sq]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun x : ℝ => Real.pi^2*Real.sin (Real.pi*x)^2*(1/2))).intervalIntegrable 0 1)
    ((by fun_prop : Continuous (fun x : ℝ => Real.pi^2*Real.cos (Real.pi*x)^2*(1/2))).intervalIntegrable 0 1)]
  simp only [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,int_sin_sq,int_cos_sq]
  ring


open OMA.S_mo_357028

lemma sharp_bound (u : ℝ×ℝ → ℝ) (hu : Admissible u) :
    sqNorm u ≤ 1/(2*Real.pi^2)*energy u := by
  let ux : ℝ×ℝ → ℝ := fun z => fderiv ℝ u z (1,0)
  let uy : ℝ×ℝ → ℝ := fun z => fderiv ℝ u z (0,1)
  have hux : Continuous ux := partial_cont u hu.1 (1,0)
  have huy : Continuous uy := partial_cont u hu.1 (0,1)
  have hm : (∫ y in (0:ℝ)..1,ave u y)=0 := by
    change (∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..1,u (x,y))=0
    rw [←swap_integrals u hu.1.continuous]
    exact hu.2.2
  have h := tensor_ineq u ux uy hu.1.continuous hux huy
    (slice_dx u hu.1) (slice_dy u hu.1) hu.2.1 hm
  rw [←swap_integrals (fun z => u z^2) (hu.1.continuous.pow 2),
    ←swap_integrals (fun z => ux z^2+uy z^2) (by fun_prop)] at h
  change 2*Real.pi^2*sqNorm u≤energy u at h
  have hp : 0<2*Real.pi^2 := mul_pos (by norm_num) (sq_pos_of_ne_zero Real.pi_ne_zero)
  have hh : sqNorm u≤energy u/(2*Real.pi^2) :=
    (le_div_iff₀ hp).mpr (by nlinarith)
  convert hh using 1 <;> ring

end Poincare357028

open OMA.S_mo_357028

theorem OMA.solution : type_of% @OMA.S_mo_357028.main := by
  have ha : Admissible extremal := by
    refine ⟨Poincare357028.ext_contDiff,?_,Poincare357028.ext_mean⟩
    intro x hx
    simp [extremal]
  have hn : sqNorm extremal=1/4 := Poincare357028.ext_sq
  have he : energy extremal=Real.pi^2/2 := Poincare357028.ext_energy
  refine ⟨⟨fun u hu => Poincare357028.sharp_bound u hu,?_⟩,ha,?_⟩
  · intro C hC
    have h := hC extremal ha
    rw [hn,he] at h
    have hp : 0<Real.pi^2 := sq_pos_of_ne_zero Real.pi_ne_zero
    apply (div_le_iff₀ (by positivity : 0<2*Real.pi^2)).mpr
    nlinarith
  · rw [hn,he]
    field_simp [Real.pi_ne_zero]
    <;> ring

