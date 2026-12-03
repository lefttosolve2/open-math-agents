import OMAStatements.S_mo_429333

open MeasureTheory Bornology
open scoped ENNReal NNReal
open Filter Set
open scoped Topology BigOperators
namespace SlitBarrier
abbrev V := Fin 2 → ℝ
def poly (p : V) (Q : Fin 2 → Fin 2 → ℝ) (h : V) : ℝ :=
  (∑ i, p i*h i)+∑ i,∑ j,Q i j*h i*h j
noncomputable def W (x y : ℝ) : ℝ := (1-|y|)*(x^2+|y|)
noncomputable def rad (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
lemma rad_pos (n : ℕ) : 0 < rad n := by unfold rad;positivity
lemma rad_zero : Tendsto rad atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
def delta (i : Fin 2) (t : ℝ) : V := fun j => if j=i then t else 0
lemma delta_zero (i : Fin 2) (a : ℝ) :
    Tendsto (fun n=>delta i (a*rad n)) atTop (𝓝 0) := by
  have hc : Continuous (delta i) := by
    apply continuous_pi
    intro j
    by_cases h:j=i
    · simp only [delta,h,ite_true]
      exact continuous_id
    · simp only [delta,h,ite_false]
      exact continuous_const
  have ht : Tendsto (fun n=>a*rad n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul rad_zero
  have hdz : delta i 0 = 0 := by ext j;simp [delta]
  simpa only [Function.comp_def,hdz] using (hc.tendsto 0).comp ht
lemma poly_delta (p : V) (Q : Fin 2 → Fin 2 → ℝ) (i : Fin 2) (t : ℝ) :
    poly p Q (delta i t)=p i*t+Q i i*t^2 := by
  fin_cases i <;> simp [poly,delta,Fin.sum_univ_two] <;> ring
lemma coefficient_le (A B : ℝ)
    (H : ∀ᶠ n:ℕ in atTop, A*(rad n)^2  ≤  B*(rad n)^2) : A  ≤  B := by
  obtain ⟨n,hn⟩:=H.exists
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos (rad_pos n))).1 hn
lemma trace_bound (x y : ℝ) (p : V) (Q : Fin 2 → Fin 2 → ℝ)
    (hcut : y  ≠  0 ∨ 1 <  |x|)
    (H : ∀ᶠ h:V in 𝓝 0, W x y+poly p Q h  ≤  W (x+h 0) (y+h 1)) :
    ∑ i:Fin 2,Q i i  ≤  0 := by
  have hp0 : ∀ᶠ n:ℕ in atTop,
      W x y+p 0*rad n+Q 0 0*(rad n)^2  ≤  W (x+rad n) y := by
    filter_upwards [(delta_zero 0 1).eventually H] with n hn
    convert! hn using 1 <;> simp [poly_delta,delta,add_assoc] <;> ring
  have hm0 : ∀ᶠ n:ℕ in atTop,
      W x y-p 0*rad n+Q 0 0*(rad n)^2  ≤  W (x-rad n) y := by
    filter_upwards [(delta_zero 0 (-1)).eventually H] with n hn
    convert! hn using 1 <;> simp [poly_delta,delta] <;> ring
  have hp1 : ∀ᶠ n:ℕ in atTop,
      W x y+p 1*rad n+Q 1 1*(rad n)^2  ≤  W x (y+rad n) := by
    filter_upwards [(delta_zero 1 1).eventually H] with n hn
    convert! hn using 1 <;> simp [poly_delta,delta,add_assoc] <;> ring
  have hm1 : ∀ᶠ n:ℕ in atTop,
      W x y-p 1*rad n+Q 1 1*(rad n)^2  ≤  W x (y-rad n) := by
    filter_upwards [(delta_zero 1 (-1)).eventually H] with n hn
    convert! hn using 1 <;> simp [poly_delta,delta] <;> ring
  have hq0 : Q 0 0  ≤  1-|y| := by
    apply coefficient_le
    filter_upwards [hp0,hm0] with n hp hm
    dsimp [W] at hp hm
    nlinarith
  by_cases hy:y=0
  · have hx : 1 <  |x| := hcut.resolve_left (not_not_intro hy)
    have hx2 : 1 < x^2 := by nlinarith [sq_abs x,sq_nonneg (|x|-1)]
    have he : ∀ᶠ n:ℕ in atTop, (Q 1 1+1)*rad n  ≤  1-x^2 := by
      filter_upwards [hp1,hm1] with n hp hm
      have hr:=rad_pos n
      simp only [hy,W,abs_zero,sub_zero,add_zero,zero_add,abs_of_pos hr,zero_sub,abs_neg] at hp hm
      have hraw : ((Q 1 1+1)*rad n)*rad n  ≤  (1-x^2)*rad n := by nlinarith [hp,hm]
      exact (mul_le_mul_iff_left₀ hr).1 hraw
    have hl : Tendsto (fun n=>(Q 1 1+1)*rad n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul rad_zero
    have hc : 0  ≤  1-x^2 := le_of_tendsto hl he
    linarith
  · have hsmall : ∀ᶠ n:ℕ in atTop, rad n <  |y| :=
      rad_zero.eventually (gt_mem_nhds (abs_pos.mpr hy))
    have hq1 : Q 1 1  ≤  -1 := by
      apply coefficient_le
      filter_upwards [hp1,hm1,hsmall] with n hp hm hn
      have hr:=rad_pos n
      rcases lt_or_gt_of_ne hy with hneg|hpos
      · have ha : |y|=-y := abs_of_neg hneg
        have hb : |y+rad n|=-(y+rad n) := abs_of_neg (by rw [ha] at hn;linarith)
        have hc : |y-rad n|=-(y-rad n) := abs_of_neg (by linarith)
        dsimp [W] at hp hm
        rw [ha,hb] at hp
        rw [ha,hc] at hm
        nlinarith
      · have ha : |y|=y := abs_of_pos hpos
        have hb : |y+rad n|=y+rad n := abs_of_pos (by linarith)
        have hc : |y-rad n|=y-rad n := abs_of_pos (by rw [ha] at hn;linarith)
        dsimp [W] at hp hm
        rw [ha,hb] at hp
        rw [ha,hc] at hm
        nlinarith
    simp only [Fin.sum_univ_two]
    linarith [abs_nonneg y]

def pair (x y : ℝ) : V := fun i=>if i=0 then x else y
def rect (a b c d : ℝ) : Set V := {z|a < z 0 ∧ z 0 < b ∧ c < z 1 ∧ z 1 < d}
def dom : Set V :=
  ((rect 1 2 (-1/2) (1/2) ∪ rect (-2) 2 0 (1/2)) ∪ rect (-2) 2 (-1/2) 0) ∪
    rect (-2) (-1) (-1/2) (1/2)
lemma rect_open (a b c d : ℝ) : IsOpen (rect a b c d) := by
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt (continuous_apply 0) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt (continuous_apply 1) continuous_const)))
lemma rect_convex (a b c d : ℝ) : Convex ℝ (rect a b c d) := by
  have heq : rect a b c d =
      (fun z:V=>z 0) ⁻¹' Ioo a b ∩ (fun z:V=>z 1) ⁻¹' Ioo c d := by
    ext z
    change (a  <  z 0 ∧ z 0  <  b ∧ c  <  z 1 ∧ z 1  <  d) ↔
      (a  <  z 0 ∧ z 0  <  b) ∧ (c  <  z 1 ∧ z 1  <  d)
    simp only [and_assoc]
  rw [heq]
  exact ((convex_Ioo a b).linear_preimage
    (LinearMap.proj (0:Fin 2) : V →ₗ[ℝ] ℝ)).inter
    ((convex_Ioo c d).linear_preimage (LinearMap.proj (1:Fin 2) : V →ₗ[ℝ] ℝ))
lemma dom_open : IsOpen dom := by
  exact (((rect_open _ _ _ _).union (rect_open _ _ _ _)).union
    (rect_open _ _ _ _)).union (rect_open _ _ _ _)
lemma mem_dom (z : V) : z∈dom ↔
    |z 0|  <  2 ∧ |z 1|  <  1/2 ∧ (z 1  ≠  0 ∨ 1  <  |z 0|) := by
  constructor
  · intro hz
    rcases hz with ((hr|hu)|hl)|hleft
    · rcases hr with ⟨ha,hb,hc,hd⟩
      refine ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,
        abs_lt.mpr ⟨by linarith,by linarith⟩,?_⟩
      right
      linarith [le_abs_self (z 0)]
    · rcases hu with ⟨ha,hb,hc,hd⟩
      refine ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,
        abs_lt.mpr ⟨by linarith,by linarith⟩,?_⟩
      left
      linarith
    · rcases hl with ⟨ha,hb,hc,hd⟩
      refine ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,
        abs_lt.mpr ⟨by linarith,by linarith⟩,?_⟩
      left
      linarith
    · rcases hleft with ⟨ha,hb,hc,hd⟩
      refine ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,
        abs_lt.mpr ⟨by linarith,by linarith⟩,?_⟩
      right
      linarith [neg_le_abs (z 0)]
  · rintro ⟨hx,hy,hcut⟩
    rw [abs_lt] at hx hy
    rcases lt_trichotomy (z 1) 0 with hn|hz|hp
    · exact Or.inl (Or.inr ⟨by linarith,by linarith,by linarith,by linarith⟩)
    · have hxabs : 1  <  |z 0| := hcut.resolve_left (by simp [hz])
      rcases lt_or_ge (z 0) 0 with hn|hp
      · rw [abs_of_neg hn] at hxabs
        exact Or.inr ⟨by linarith,by linarith,by linarith,by linarith⟩
      · rw [abs_of_nonneg hp] at hxabs
        exact Or.inl (Or.inl (Or.inl ⟨by linarith,by linarith,by linarith,by linarith⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨by linarith,by linarith,by linarith,by linarith⟩))
lemma dom_connected : IsConnected dom := by
  have hR : IsConnected (rect 1 2 (-1/2) (1/2)) :=
    (rect_convex _ _ _ _).isConnected ⟨pair (3/2) 0,by norm_num [rect,pair]⟩
  have hU : IsConnected (rect (-2) 2 0 (1/2)) :=
    (rect_convex _ _ _ _).isConnected ⟨pair 0 (1/4),by norm_num [rect,pair]⟩
  have hL : IsConnected (rect (-2) 2 (-1/2) 0) :=
    (rect_convex _ _ _ _).isConnected ⟨pair 0 (-1/4),by norm_num [rect,pair]⟩
  have hA : IsConnected (rect (-2) (-1) (-1/2) (1/2)) :=
    (rect_convex _ _ _ _).isConnected ⟨pair (-3/2) 0,by norm_num [rect,pair]⟩
  have hRU := IsConnected.union
    (show (rect 1 2 (-1/2) (1/2) ∩ rect (-2) 2 0 (1/2)).Nonempty from
      ⟨pair (3/2) (1/4),by norm_num [rect,pair]⟩) hR hU
  have hRUL := IsConnected.union
    (show ((rect 1 2 (-1/2) (1/2) ∪ rect (-2) 2 0 (1/2)) ∩
      rect (-2) 2 (-1/2) 0).Nonempty from
      ⟨pair (3/2) (-1/4),⟨Or.inl (by norm_num [rect,pair]),by norm_num [rect,pair]⟩⟩) hRU hL
  exact IsConnected.union
    (show (((rect 1 2 (-1/2) (1/2) ∪ rect (-2) 2 0 (1/2)) ∪
      rect (-2) 2 (-1/2) 0) ∩ rect (-2) (-1) (-1/2) (1/2)).Nonempty from
      ⟨pair (-3/2) (1/4),⟨Or.inl (Or.inr (by norm_num [rect,pair])),by norm_num [rect,pair]⟩⟩)
    hRUL hA
lemma dom_bounded : IsBounded dom := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨3,fun z hz=>?_⟩
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)  ≤  3)).mpr
  intro i
  have hb:=(mem_dom z).1 hz
  fin_cases i
  · rw [Real.norm_eq_abs]
    change |z 0|  ≤  3
    linarith [hb.1]
  · rw [Real.norm_eq_abs]
    change |z 1|  ≤  3
    linarith [hb.2.1]
lemma origin_frontier : (0:V)∈frontier dom := by
  have hcl : (0:V)∈closure dom := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let t:=min (ε/2) (1/4:ℝ)
    have ht:0 < t := lt_min (by linarith) (by norm_num)
    have ht1:t < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have htε:t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨pair 0 t,(mem_dom _).mpr ?_,?_⟩
    · change |(0:ℝ)|  <  2 ∧ |t|  <  1/2 ∧ (t  ≠  0 ∨ 1  <  |(0:ℝ)|)
      exact ⟨by norm_num,by simpa only [abs_of_pos ht] using ht1,Or.inl ht.ne'⟩
    · apply (dist_pi_lt_iff hε).mpr
      intro i
      fin_cases i <;> simp [pair,Real.dist_eq,abs_of_pos ht,htε,hε]
  change (0:V)∈closure dom ∧ (0:V)∉interior dom
  refine ⟨hcl,?_⟩
  intro hi
  have h:=(mem_dom 0).1 (interior_subset hi)
  norm_num at h
noncomputable def cap (i : Fin 2) (C : ℝ) (z : V) : ℝ := min |z i| C
noncomputable def w (z : V) : ℝ := (1-cap 1 (1/2) z)*((cap 0 2 z)^2+cap 1 (1/2) z)
lemma cap_bounds (i : Fin 2) (C : ℝ) (hC:0  ≤  C) (z : V) : 0  ≤  cap i C z ∧ cap i C z  ≤  C :=
  ⟨le_min (abs_nonneg _) hC,min_le_right _ _⟩
lemma cap_lip (i : Fin 2) (C : ℝ) : LipschitzWith 1 (cap i C) := by
  have he : LipschitzWith 1 (fun z:V=>z i) :=
    LipschitzWith.of_dist_le_mul fun z z' => by
      simpa only [NNReal.coe_one,one_mul] using dist_le_pi_dist z z' i
  have ha : LipschitzWith 1 (fun z:V=>|z i|) := by
    simpa [Function.comp_def,Real.norm_eq_abs] using
      (lipschitzWith_one_norm : LipschitzWith 1 (fun x:ℝ=>‖x‖)).comp he
  exact ha.min_const C
lemma w_lip : LipschitzWith 10 w := by
  apply LipschitzWith.of_dist_le_mul
  intro z z'
  let p:=cap 0 2 z
  let q:=cap 0 2 z'
  let u:=cap 1 (1/2) z
  let v:=cap 1 (1/2) z'
  let d:=dist z z'
  have hp:0  ≤  p ∧ p  ≤  2 := cap_bounds 0 2 (by norm_num) z
  have hq:0  ≤  q ∧ q  ≤  2 := cap_bounds 0 2 (by norm_num) z'
  have hu:0  ≤  u ∧ u  ≤  1/2 := cap_bounds 1 (1/2) (by norm_num) z
  have hv:0  ≤  v ∧ v  ≤  1/2 := cap_bounds 1 (1/2) (by norm_num) z'
  have hdp:|p-q|  ≤  d := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (cap_lip 0 2).dist_le_mul z z'
  have hdu:|u-v|  ≤  d := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (cap_lip 1 (1/2)).dist_le_mul z z'
  have hA:|(1-u)*(p+q)|  ≤  4 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    calc
      _   ≤   (1:ℝ)*4 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      _ = _ := by norm_num
  have hq2:q^2  ≤  4 := by nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr hq.2)]
  have hB:|1-u-v-q^2|  ≤  5 := abs_le.mpr ⟨by nlinarith,by nlinarith [sq_nonneg q]⟩
  change |(1-u)*(p^2+u)-(1-v)*(q^2+v)|  ≤  (10:ℝ)*d
  calc
    _ = |((1-u)*(p+q))*(p-q)+(1-u-v-q^2)*(u-v)| := by congr 1;ring
    _   ≤   |(1-u)*(p+q)| * |p-q|+|1-u-v-q^2| * |u-v| := by
      have ha : |((1-u)*(p+q))*(p-q)| = |(1-u)*(p+q)| * |p-q| := abs_mul _ _
      have hb : |(1-u-v-q^2)*(u-v)| = |1-u-v-q^2| * |u-v| := abs_mul _ _
      apply abs_le.mpr
      constructor
      · nlinarith [neg_abs_le (((1-u)*(p+q))*(p-q)),neg_abs_le ((1-u-v-q^2)*(u-v))]
      · nlinarith [le_abs_self (((1-u)*(p+q))*(p-q)),le_abs_self ((1-u-v-q^2)*(u-v))]
    _   ≤   4*d+5*d := add_le_add
      (mul_le_mul hA hdp (abs_nonneg _) (by norm_num))
      (mul_le_mul hB hdu (abs_nonneg _) (by norm_num))
    _   ≤   _ := by nlinarith [show 0  ≤  d from dist_nonneg]
lemma w_zero : w 0=0 := by norm_num [w,cap]
lemma w_pos (z : V) (hz:z  ≠  0) : 0 < w z := by
  have hu:=cap_bounds 1 (1/2) (by norm_num) z
  have hp:=cap_bounds 0 2 (by norm_num) z
  have hs:0 < (cap 0 2 z)^2+cap 1 (1/2) z := by
    by_cases h0:z 0=0
    · have h1:z 1  ≠  0 := by
        intro h1
        apply hz
        ext i
        fin_cases i <;> simp [h0,h1]
      have hpos:0 < cap 1 (1/2) z := lt_min (abs_pos.mpr h1) (by norm_num)
      nlinarith [sq_nonneg (cap 0 2 z)]
    · have hpos:0 < cap 0 2 z := lt_min (abs_pos.mpr h0) (by norm_num)
      nlinarith
  exact mul_pos (by linarith) hs
lemma exterior_zero (r : ℝ) (hr:0 < r) (hr':r < 1/2) :
    volume (Metric.ball (0:V) r \ dom)=0 := by
  apply measure_mono_null (t:={z:V|z 1=0})
  · intro z hz
    by_contra hnot
    have hd:dist z 0 < r := hz.1
    have hcoord (i:Fin 2) : |z i| < r := by
      have h:=lt_of_le_of_lt (dist_le_pi_dist z 0 i) hd
      simpa only [Pi.zero_apply,Real.dist_eq,sub_zero] using h
    apply hz.2
    exact (mem_dom z).mpr ⟨lt_trans (hcoord 0) (by linarith),lt_trans (hcoord 1) hr',Or.inl hnot⟩
  · exact Measure.pi_hyperplane (fun _:Fin 2=>(volume:Measure ℝ)) 1 0


lemma w_eq (z : V) (hx:|z 0| ≤ 2) (hy:|z 1| ≤ 1/2) : w z=W (z 0) (z 1) := by
  dsimp [w,cap,W]
  rw [min_eq_left hx,min_eq_left hy,sq_abs]
lemma superharmonic : ∀ z∈dom,∀ (p:V) (Q:Fin 2→Fin 2→ℝ),
    (∀ᶠ h:V in 𝓝 0,w z+poly p Q h ≤ w (z+h)) → ∑ i:Fin 2,Q i i ≤ 0 := by
  intro z hz p Q H
  have hb:=(mem_dom z).1 hz
  apply trace_bound (z 0) (z 1) p Q hb.2.2
  have hcont : Continuous (fun h:V=>z+h) := continuous_const.add continuous_id
  have ht : Tendsto (fun h:V=>z+h) (𝓝 0) (𝓝 z) := by
    simpa only [add_zero] using hcont.tendsto (0:V)
  have he : ∀ᶠ h:V in 𝓝 0,z+h∈dom := ht.eventually (dom_open.mem_nhds hz)
  filter_upwards [H,he] with h hH hh
  have hb':=(mem_dom (z+h)).1 hh
  rw [w_eq z hb.1.le hb.2.1.le,w_eq (z+h) hb'.1.le hb'.2.1.le] at hH
  exact hH
lemma no_density : ¬ (∃ c > (0:ℝ),∃ r0 > (0:ℝ),∀ r:ℝ,0 < r → r < r0 →
    ENNReal.ofReal c*volume (Metric.ball (0:V) r) ≤ volume (Metric.ball (0:V) r \ dom)) := by
  rintro ⟨c,hc,r0,hr0,H⟩
  let r:=min (r0/2) (1/4:ℝ)
  have hr:0 < r := lt_min (by linarith) (by norm_num)
  have hrr:r < r0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrh:r < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h:=H r hr hrr
  rw [exterior_zero r hr hrh] at h
  have hp:0 < ENNReal.ofReal c*volume (Metric.ball (0:V) r) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' (Metric.measure_ball_pos volume 0 hr).ne'
  exact (not_lt_of_ge h) hp

end SlitBarrier

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429333.main) := by
  intro h
  apply SlitBarrier.no_density
  have hs : OMA.S_mo_429333.Superharmonic SlitBarrier.dom SlitBarrier.w := by
    intro z hz p Q H
    exact SlitBarrier.superharmonic z hz p Q H
  exact h 2 (by norm_num) SlitBarrier.dom (0:SlitBarrier.V) SlitBarrier.w
    SlitBarrier.dom_open SlitBarrier.dom_connected SlitBarrier.dom_bounded
    SlitBarrier.origin_frontier SlitBarrier.w_lip.continuous.continuousOn
    ⟨10,SlitBarrier.w_lip.lipschitzOnWith⟩ hs SlitBarrier.w_zero
    (fun z _ hz=>SlitBarrier.w_pos z hz)
