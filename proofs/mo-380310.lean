import OMAStatements.S_mo_380310

open Set Filter
open scoped Topology

namespace OMA.S_mo_380310

variable {X G : Type*} [MetricSpace X] [MetricSpace G]

lemma kernel_abs (o x w : X) : |kernel o x w| ≤ dist w o := by
  unfold kernel
  exact abs_dist_sub_le w o x

lemma kernel_lip (o x w z : X) : |kernel o x w - kernel o x z| ≤ dist w z := by
  unfold kernel
  rw [sub_sub_sub_cancel_right]
  exact abs_dist_sub_le w z x

lemma bound_box (o : X) (n : ℕ) :
    closure (tails o n) ⊆ {f | ∀ w : X, f w ∈ Icc (-dist w o) (dist w o)} := by
  have hc : IsClosed {f : X → ℝ | ∀ w : X, f w ∈ Icc (-dist w o) (dist w o)} := by
    have hp (w : X) : IsClosed ((fun f : X → ℝ => f w) ⁻¹' Icc (-dist w o) (dist w o)) :=
      isClosed_Icc.preimage (continuous_apply w)
    convert isClosed_iInter hp using 1
    ext f
    simp
  apply closure_minimal ?_ hc
  rintro _ ⟨x,_,rfl⟩
  exact fun w => abs_le.mp (kernel_abs o x w)

lemma compact_tails (o : X) (n : ℕ) : IsCompact (closure (tails o n)) :=
  (isCompact_pi_infinite fun _ : X => isCompact_Icc).of_isClosed_subset isClosed_closure (bound_box o n)

lemma compact_boundary (o : X) : IsCompact (Horoboundary o) := by
  apply (compact_tails o 0).of_isClosed_subset (isClosed_iInter fun _ => isClosed_closure)
  exact iInter_subset _ 0

lemma ray_radial_dist {o : X} {r : ℝ → X} (hr : UnitRay o r) {t : ℝ} (ht : 0 ≤ t) :
    dist o (r t) = t := by
  rw [← hr.1, hr.2 _ _ le_rfl ht, zero_sub, abs_neg, abs_of_nonneg ht]

lemma horo_Lipschitz {o : X} {h : X → ℝ} (hh : h ∈ Horoboundary o) (w z : X) :
    |h w - h z| ≤ dist w z := by
  have hc : IsClosed {f : X → ℝ | |f w - f z| ≤ dist w z} :=
    isClosed_le (((continuous_apply w).sub (continuous_apply z)).abs) continuous_const
  have ht : closure (tails o 0) ⊆ {f : X → ℝ | |f w - f z| ≤ dist w z} :=
    closure_minimal (by rintro _ ⟨x,_,rfl⟩; exact kernel_lip o x w z) hc
  exact ht (mem_iInter.mp hh 0)

lemma nearby_kernel {o : X} (D : CAT0RayData X o) {x y : X} (w : X) {R : ℝ}
    (hxy : dist x y ≤ R) (hx : 0 < dist o x) :
    |kernel o x w - kernel o y w| ≤ (4 * dist w o * R + 2 * dist w o ^ 2) / (2 * dist o x) := by
  let a := dist o x
  let b := dist o y
  let p := kernel o x w
  let q := kernel o y w
  let c := dist w o
  have H := (D.quadrilateral w x y).trans
    (mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ 2 * dist w o))
  have Hp : |p| ≤ c := kernel_abs o x w
  have Hq : |q| ≤ c := kernel_abs o y w
  have Hab : |a-b| ≤ R := by
    have h := abs_dist_sub_le x y o
    simp only [dist_comm x o, dist_comm y o] at h
    exact h.trans hxy
  have Hprod : |(a-b)*q| ≤ R*c := by
    rw [abs_mul]
    exact mul_le_mul Hab Hq (abs_nonneg _) (dist_nonneg.trans hxy)
  have Hpsq : p^2 ≤ c^2 := by
    rw [← sq_abs p]
    exact (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mpr Hp
  have Hqsq : q^2 ≤ c^2 := by
    rw [← sq_abs q]
    exact (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mpr Hq
  have Halg : 2*a*(p-q) =
      dist w x^2 - a^2 - (dist w y^2 - b^2) - p^2 + q^2 - 2*((a-b)*q) := by
    dsimp [a,b,p,q,kernel]
    ring
  apply (le_div_iff₀ (by positivity : 0 < 2 * dist o x)).2
  change |p-q| * (2*a) ≤ 4*c*R + 2*c^2
  rw [mul_comm, ← abs_of_pos (show 0 < 2*a by positivity), ← abs_mul, Halg]
  apply abs_le.mpr
  have H' := abs_le.mp H
  have Hprod' := abs_le.mp Hprod
  constructor <;> linarith only [H'.1, H'.2, Hprod'.1, Hprod'.2, Hpsq, Hqsq, sq_nonneg p, sq_nonneg q]

lemma ray_own_value {o : X} {r : ℝ → X} (hr : UnitRay o r) {h : X → ℝ}
    (hh : ∀ w, Tendsto (fun t : ℝ => dist w (r t) - t) atTop (𝓝 (h w)))
    {s : ℝ} (hs : 0 ≤ s) : h (r s) = -s := by
  apply tendsto_nhds_unique (hh (r s))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [hr.2 _ _ hs (hs.trans ht), abs_of_nonpos (sub_nonpos.mpr ht)]
  ring

lemma ray_separation_bound {o : X} (D : CAT0RayData X o) {r : ℝ → X} (hr : UnitRay o r)
    {h : X → ℝ} (hh : ∀ w, Tendsto (fun t : ℝ => dist w (r t) - t) atTop (𝓝 (h w)))
    (w : X) {s : ℝ} (hs : 0 < s) :
    dist w (r s)^2 ≤ s^2 + 2*s*h w + dist w o^2 := by
  have hlim : Tendsto (fun t : ℝ => s^2 + 2*s*(dist w (r t) - t) + dist w o^2) atTop
      (𝓝 (s^2 + 2*s*h w + dist w o^2)) :=
    (tendsto_const_nhds.add ((hh w).const_mul (2*s))).add tendsto_const_nhds
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop s] with t ht
  have ht₀ : 0 < t := hs.trans_le ht
  have hq := D.quadratic r hr w s t hs.le ht ht₀
  have hb : |dist w (r t) - t| ≤ dist w o := by
    simpa [kernel, ray_radial_dist hr ht₀.le] using kernel_abs o (r t) w
  have hb₂ : (dist w (r t) - t)^2 ≤ dist w o^2 := by
    rw [← sq_abs (dist w (r t) - t)]
    exact (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mpr hb
  have he : (1 - s/t)*dist w o^2 + (s/t)*dist w (r t)^2 - (s/t)*(1-s/t)*t^2 =
      s^2 + 2*s*(dist w (r t)-t) + dist w o^2 + (s/t)*((dist w (r t)-t)^2-dist w o^2) := by
    field_simp [ht₀.ne']
    ring
  rw [he] at hq
  exact hq.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg hs.le ht₀.le) (sub_nonpos.mpr hb₂)))

end OMA.S_mo_380310

namespace OMA.S_mo_380310

variable {X G : Type*} [MetricSpace X] [MetricSpace G]

def restriction (orbit : G → X) (h : X → ℝ) : G → ℝ := fun g => h (orbit g)

lemma continuous_restriction (orbit : G → X) : Continuous (restriction orbit) :=
  continuous_pi fun g => continuous_apply (orbit g)

lemma restrict_kernel (orbit : G → X) (hIso : Isometry orbit) (o g : G) :
    restriction orbit (kernel (orbit o) (orbit g)) = kernel o g := by
  funext w
  simp only [restriction, kernel, hIso.dist_eq]

lemma restriction_lifts (orbit : G → X) (hIso : Isometry orbit) (o : G) {k : G → ℝ}
    (hk : k ∈ Horoboundary o) :
    ∃ h ∈ Horoboundary (orbit o), restriction orbit h = k := by
  let S (n : ℕ) := (fun g => kernel (orbit o) (orbit g)) '' {g : G | (n : ℝ) ≤ dist o g}
  let A (n : ℕ) := closure (S n)
  let B (n : ℕ) := A n ∩ (restriction orbit) ⁻¹' {k}
  have hA (n : ℕ) : A n ⊆ closure (tails (orbit o) n) := by
    apply closure_mono
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨orbit g, by simpa only [mem_setOf_eq, hIso.dist_eq] using hg, rfl⟩
  have hAc (n : ℕ) : IsCompact (A n) :=
    (compact_tails (orbit o) n).of_isClosed_subset isClosed_closure (hA n)
  have hcl : IsClosed ((restriction orbit) ⁻¹' {k}) :=
    isClosed_singleton.preimage (continuous_restriction orbit)
  have hBne (n : ℕ) : (B n).Nonempty := by
    have hsub : closure (tails o n) ⊆ restriction orbit '' A n := by
      apply closure_minimal ?_ ((hAc n).image (continuous_restriction orbit)).isClosed
      rintro _ ⟨g,hg,rfl⟩
      exact ⟨kernel (orbit o) (orbit g), subset_closure ⟨g,hg,rfl⟩,
        restrict_kernel orbit hIso o g⟩
    obtain ⟨h,hh,hEq⟩ := hsub (mem_iInter.mp hk n)
    exact ⟨h, hh, hEq⟩
  have hd (n : ℕ) : B (n+1) ⊆ B n := by
    apply inter_subset_inter_left
    apply closure_mono
    apply image_mono
    intro g hg
    have h : (n : ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast Nat.le_succ n
    exact h.trans hg
  have hBC : IsCompact (B 0) := (hAc 0).inter_right hcl
  have hBcl (n : ℕ) : IsClosed (B n) := isClosed_closure.inter hcl
  obtain ⟨h,hh⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B hd hBne hBC hBcl
  refine ⟨h, mem_iInter.mpr (fun n => hA n ((mem_iInter.mp hh n).1)), (mem_iInter.mp hh 0).2⟩

lemma ray_orbit_convergence (orbit : G → X) (hIso : Isometry orbit) (o : G)
    (D : CAT0RayData X (orbit o)) {r : ℝ → X} (hr : UnitRay (orbit o) r)
    {h : X → ℝ} (hh : ∀ w, Tendsto (fun t : ℝ => dist w (r t)-t) atTop (𝓝 (h w)))
    {R : ℝ} (g : ℕ → G) (hg : ∀ n : ℕ, dist (r n) (orbit (g n)) ≤ R) :
    Tendsto (fun n => kernel o (g n)) atTop (𝓝 (restriction orbit h)) := by
  apply tendsto_pi_nhds.mpr
  intro w
  let c := 4 * dist (orbit w) (orbit o) * R + 2 * dist (orbit w) (orbit o)^2
  have hsmall : Tendsto (fun n : ℕ => c / (2 * (n : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    have ht := tendsto_const_div_pow (c/2) 1 one_ne_zero
    simpa only [pow_one, div_div] using ht
  have hdiff : Tendsto
      (fun n : ℕ => kernel (orbit o) (orbit (g n)) (orbit w) - kernel (orbit o) (r n) (orbit w))
      atTop (𝓝 (0 : ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hsmall.eventually_lt_const hε, eventually_ge_atTop (1 : ℕ)] with n hn hp
    have hp' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hdist := ray_radial_dist hr hp'.le
    have H := nearby_kernel D (orbit w) (hg n) (hdist.symm ▸ hp')
    rw [hdist, abs_sub_comm] at H
    rw [Real.dist_eq, sub_zero]
    exact H.trans_lt hn
  have hray : Tendsto (fun n : ℕ => kernel (orbit o) (r n) (orbit w)) atTop (𝓝 (h (orbit w))) := by
    have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, kernel, ray_radial_dist hr (Nat.cast_nonneg _)] using
      (hh (orbit w)).comp hcast
  have hlim := hray.add hdiff
  simp only [add_zero, add_sub_cancel] at hlim
  simpa only [kernel, restriction, hIso.dist_eq] using hlim

lemma restriction_maps (orbit : G → X) (hIso : Isometry orbit) (o : G)
    (D : CAT0RayData X (orbit o)) {R : ℝ} (hnet : ∀ x : X, ∃ g : G, dist x (orbit g) ≤ R)
    {h : X → ℝ} (hH : h ∈ Horoboundary (orbit o)) : restriction orbit h ∈ Horoboundary o := by
  obtain ⟨r,hr,hh⟩ := D.ray_representation h hH
  choose g hg using (fun n : ℕ => hnet (r n))
  have ht := ray_orbit_convergence orbit hIso o D hr hh g hg
  apply mem_iInter.mpr
  intro n
  apply mem_closure_of_tendsto ht
  obtain ⟨N,hN⟩ := exists_nat_gt ((n : ℝ) + R)
  filter_upwards [eventually_ge_atTop N] with m hm
  have hmR : (N : ℝ) ≤ m := by exact_mod_cast hm
  have htri := dist_triangle (orbit o) (orbit (g m)) (r m)
  rw [ray_radial_dist hr (Nat.cast_nonneg _), hIso.dist_eq, dist_comm (orbit (g m)) (r m)] at htri
  exact ⟨g m, by change (n : ℝ) ≤ dist o (g m); linarith [hg m], rfl⟩

lemma ray_agreement {o : X} (D : CAT0RayData X o)
    {r s : ℝ → X} (hr : UnitRay o r) (hs : UnitRay o s)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ t : ℝ, 0 < t → dist (r t) (s t)^2 ≤ C*t) :
    ∀ t : ℝ, 0 ≤ t → r t = s t := by
  intro t ht
  rcases ht.eq_or_lt with ht' | ht'
  · subst t
    exact hr.1.trans hs.1.symm
  by_contra hne
  let d := dist (r t) (s t)
  have hd : 0 < d := dist_pos.mpr hne
  let T := t + 1 + C * t^2 / d^2
  have hCT : 0 ≤ C * t^2 / d^2 := div_nonneg (mul_nonneg hC (sq_nonneg _)) (sq_nonneg _)
  have htT : t < T := by dsimp [T]; linarith
  have hT : 0 < T := ht'.trans htT
  have hrad := D.radial r s hr hs t T ht htT.le hT
  have hMul : d * T ≤ t * dist (r T) (s T) := by
    simpa only [div_mul_eq_mul_div] using (le_div_iff₀ hT).mp
      (show d ≤ (t * dist (r T) (s T)) / T by simpa only [div_mul_eq_mul_div] using hrad)
  have hsq := (sq_le_sq₀ (mul_nonneg hd.le hT.le) (mul_nonneg ht dist_nonneg)).mpr hMul
  rw [mul_pow, mul_pow] at hsq
  have hle : d^2 * T ≤ C * t^2 := by
    apply le_of_mul_le_mul_right _ hT
    have H := hsq.trans (mul_le_mul_of_nonneg_left (h T hT) (sq_nonneg t))
    nlinarith only [H]
  have hiden : d^2 * T = d^2 * (t+1) + C*t^2 := by
    dsimp [T]
    field_simp [hd.ne']
    <;> ring
  linarith only [hle,hiden,mul_pos (pow_pos hd 2) (show 0 < t+1 by linarith)]

lemma restriction_injective_on (orbit : G → X) (o : G) (D : CAT0RayData X (orbit o))
    {R : ℝ} (hR : 0 ≤ R) (hnet : ∀ x : X, ∃ g : G, dist x (orbit g) ≤ R) :
    InjOn (restriction orbit) (Horoboundary (orbit o)) := by
  intro h hh k hk heq
  obtain ⟨r,hr,htr⟩ := D.ray_representation h hh
  obtain ⟨s,hs,hts⟩ := D.ray_representation k hk
  have hdiff (x : X) : k x - h x ≤ 2*R := by
    obtain ⟨g,hg⟩ := hnet x
    have hEg : h (orbit g) = k (orbit g) := congrFun heq g
    have h1 := (abs_le.mp ((horo_Lipschitz hh x (orbit g)).trans hg)).1
    have h2 := (abs_le.mp ((horo_Lipschitz hk x (orbit g)).trans hg)).2
    linarith
  have hd (t : ℝ) (ht : 0 < t) : dist (r t) (s t)^2 ≤ (4*R)*t := by
    have H := ray_separation_bound D hs hts (r t) ht
    have hown := ray_own_value hr htr ht.le
    have hbase : dist (r t) (orbit o) = t := (dist_comm _ _).trans (ray_radial_dist hr ht.le)
    rw [hbase] at H
    have h' := hdiff (r t)
    rw [hown] at h'
    nlinarith only [H, mul_le_mul_of_nonneg_left h' (show 0 ≤ 2*t by positivity)]
  have hf := ray_agreement D hr hs (by positivity : 0 ≤ 4*R) hd
  funext w
  apply tendsto_nhds_unique (htr w)
  apply (hts w).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hf t ht]

end OMA.S_mo_380310

open OMA.S_mo_380310

theorem OMA.solution : type_of% @OMA.S_mo_380310.main := by
  classical
  intro X G _ _ _ _ orbit hIso D hnet
  obtain ⟨R,hR,hnet⟩ := hnet
  let f : Horoboundary (orbit 1) → Horoboundary (1 : G) :=
    fun h => ⟨restriction orbit h.val, restriction_maps orbit hIso 1 D hnet h.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro h k he
      exact Subtype.ext ((restriction_injective_on orbit 1 D hR hnet)
        h.property k.property (congrArg Subtype.val he))
    · intro k
      obtain ⟨h,hh,hk⟩ := restriction_lifts orbit hIso 1 k.property
      exact ⟨⟨h,hh⟩, Subtype.ext hk⟩
  let E₀ := Equiv.ofBijective f hf
  letI : CompactSpace (Horoboundary (orbit 1)) := isCompact_iff_compactSpace.mp (compact_boundary _)
  have hcont : Continuous E₀ :=
    ((continuous_restriction orbit).comp continuous_subtype_val).subtype_mk _
  exact ⟨hcont.homeoOfEquivCompactToT2, fun _ _ => rfl, fun _ _ => rfl⟩
