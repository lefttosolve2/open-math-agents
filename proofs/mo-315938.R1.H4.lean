import OMAReductions.R_mo_315938_R1

/-!
# Joint smoothness from locally bounded pure derivatives

Apply an elementary interpolation estimate to successive dyadic difference
quotients in one direction, differentiating only in a second direction.
All orders of the unscaled differences are locally bounded, and the
zeroth difference is quadratic in the mesh. A discrete convexity argument
propagates this decay to any fixed order, with a summable error after
dividing by the mesh. Locally uniform convergence then shows that taking
one partial derivative preserves the hypotheses.
-/

open Set Filter Topology OMA.S_mo_315938
open scoped ContDiff
namespace PureDirections
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def Along (f g : E → ℝ) (d x : E) : Prop :=
  HasDerivAt (fun t : ℝ => f (x+t • d)) (g x) 0

private lemma along_at {f g : E → ℝ} {d x : E} {r : ℝ} (h : Along f g d (x+r • d)) :
    HasDerivAt (fun t : ℝ => f (x+t • d)) (g (x+r • d)) r := by
  unfold Along at h
  have h' := h.comp_of_eq r ((hasDerivAt_id' r).sub_const r) (sub_self r).symm
  simpa only [Function.comp_def,← add_assoc,add_assoc x,← add_smul,add_sub_cancel,mul_one]
    using h'

private lemma mean {f g : E → ℝ} {d x : E} {r : ℝ} (hr : 0 < r)
    (h : ∀ t ∈ Icc 0 r, Along f g d (x+t • d)) :
    ∃ t ∈ Ioo 0 r, f (x+r • d) - f x = r*g (x+t • d) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => f (x+u • d))
    (fun u : ℝ => g (x+u • d)) hr
    (fun _ hu => (along_at (h _ hu)).continuousAt.continuousWithinAt)
    (fun _ hu => along_at (h _ (Ioo_subset_Icc_self hu)))
  rw [zero_smul,add_zero,sub_zero] at he
  exact ⟨t,ht,by rw [he,mul_div_cancel₀ _ hr.ne']⟩

private lemma estimate {f g b : E → ℝ} {d x : E} {r C : ℝ} (hr : 0 < r)
    (h : ∀ t ∈ Icc 0 r, Along f g d (x+t • d) ∧ Along g b d (x+t • d) ∧
      |b (x+t • d)| ≤ C) :
    |f (x+r • d)-f x-r*g x| ≤ r^2*C := by
  obtain ⟨t,ht,he⟩ := mean hr (fun t ht => (h t ht).1)
  obtain ⟨u,hu,he'⟩ := mean ht.1 (fun u hu =>
    (h u ⟨hu.1,hu.2.trans ht.2.le⟩).2.1)
  have hb := (h u ⟨hu.1.le,(hu.2.trans ht.2).le⟩).2.2
  rw [he,← mul_sub,he',abs_mul,abs_mul,abs_of_pos hr,abs_of_pos ht.1,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ht.2.le hb (abs_nonneg _) hr.le) hr.le

private lemma interp {f g b : E → ℝ} {d x : E} {r A B : ℝ} (hr : 0 < r)
    (h : ∀ t ∈ Icc 0 r, Along f g d (x+t • d) ∧ Along g b d (x+t • d) ∧
      |f (x+t • d)| ≤ A ∧ |b (x+t • d)| ≤ B) :
    r*|g x| ≤ 2*A+r^2*B := by
  have h₀ : |f x| ≤ A := by simpa using (h 0 (left_mem_Icc.mpr hr.le)).2.2.1
  have h₁ := (h r (right_mem_Icc.mpr hr.le)).2.2.1
  have he := estimate hr (fun t ht => ⟨(h t ht).1,(h t ht).2.1,(h t ht).2.2.2⟩)
  rw [abs_le] at h₀ h₁ he
  rw [← abs_of_pos hr,← abs_mul,abs_of_pos hr,abs_le]
  constructor <;> linarith

private abbrev L (x : E) : Filter (ℕ × E) := atTop ×ˢ 𝓝 x

private lemma segment_eventually {x : E} {P : ℕ → E → Prop}
    (h : ∀ᶠ z in L x, P z.1 z.2)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (d : E) :
    ∀ᶠ z in L x, ∀ t ∈ Icc 0 (u z.1), P z.1 (z.2+t • d) := by
  obtain ⟨p,hp,q,hq,hall⟩ := eventually_prod_iff.mp h
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp hq
  have hu' : Tendsto (fun n => u n * ‖d‖) atTop (𝓝 0) := by
    simpa using hu.mul_const ‖d‖
  filter_upwards [(hp.and (hu'.eventually (gt_mem_nhds (half_pos hδ)))).prod_mk
    (show ∀ᶠ y in 𝓝 x, dist y x < δ/2 from Metric.ball_mem_nhds x (half_pos hδ))] with z hz t ht
  apply hall hz.1.1 (y := z.2+t • d)
  apply hb
  refine lt_of_le_of_lt (dist_triangle _ z.2 _) ?_
  rw [dist_self_add_left, norm_smul, Real.norm_eq_abs,abs_of_nonneg ht.1]
  have h₁ : u z.1 * ‖d‖ < δ/2 := hz.1.2
  linarith [hz.2,mul_le_mul_of_nonneg_right ht.2 (norm_nonneg d)]

private def Rate (x : E) (r : ℕ → ℝ) (f : ℕ → E → ℝ) (b : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in L x, |f z.1 z.2| ≤ C * (r z.1)^b

variable {x d : E} {r : ℕ → ℝ} {f g b : ℕ → E → ℝ}

omit [NormedSpace ℝ E] in
private lemma Rate.weaken (hr : ∀ n, 0 < r n ∧ r n ≤ 1)
    {i j : ℕ} (h : Rate x r f i) (hj : j ≤ i) : Rate x r f j := by
  obtain ⟨C,hC,hf⟩ := h
  exact ⟨C,hC,hf.mono fun z hz => hz.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (hr z.1).1.le (hr z.1).2 hj) hC.le)⟩

private lemma rate_step (hr : ∀ n, 0 < r n ∧ r n ≤ 1) (hr' : Tendsto r atTop (𝓝 0))
    (hfg : ∀ᶠ z in L x, Along (f z.1) (g z.1) d z.2)
    (hgb : ∀ᶠ z in L x, Along (g z.1) (b z.1) d z.2)
    {i j k t : ℕ} (hf : Rate x r f i) (hb : Rate x r b k)
    (ht : 0 < t) (hi : t+j ≤ i) (hk : t+j ≤ t*2+k) : Rate x r g j := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hb⟩ := hb
  have hu : Tendsto (fun n => (r n)^t) atTop (𝓝 0) := by
    simpa only [zero_pow ht.ne'] using hr'.pow t
  have h := segment_eventually (P := fun n y => Along (f n) (g n) d y ∧
      Along (g n) (b n) d y ∧ |f n y| ≤ A * (r n)^i ∧ |b n y| ≤ B * (r n)^k)
    (hfg.and (hgb.and (hf.and hb))) hu d
  refine ⟨2*A+B,by positivity,h.mono fun z hz => ?_⟩
  obtain ⟨h₀,h₁⟩ := hr z.1
  apply le_of_mul_le_mul_left _ (pow_pos h₀ t)
  refine (interp (pow_pos h₀ t) hz).trans ?_
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h₀.le h₁ hi)
    (show 0 ≤ 2*A by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h₀.le h₁ hk) hB.le
  rw [pow_add] at h₂
  rw [pow_add,pow_mul,pow_add] at h₃
  linarith only [h₂,h₃]

private lemma rates_arith {N m j : ℕ} (h : m < (N-(j+1))^2) :
    let t := 2*(N-(j+1))
    0 < t ∧ t + ((N-(j+1))^2-m) ≤ (N-j)^2-(m+1) ∧
      t + ((N-(j+1))^2-m) ≤ t*2 + ((N-(j+2))^2-(m+1)) := by
  have h₁ : j+1 < N := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn] at h
    simp at h
  have he : N-(j+1) = N-(j+2)+1 := by omega
  have he' : N-j = N-(j+2)+2 := by omega
  dsimp
  rw [he,he',show (N-(j+2)+1)^2 = (N-(j+2))^2+2*(N-(j+2))+1 by ring,
    show (N-(j+2)+2)^2 = (N-(j+2))^2+4*(N-(j+2))+4 by ring]
  rw [he,show (N-(j+2)+1)^2 = (N-(j+2))^2+2*(N-(j+2))+1 by ring] at h
  omega

/-- The profile at derivative order j is (N-j)².
Starting from the zero rate, shift this profile upwards one unit at a
time. The strict discrete convexity pays for the two neighboring bounds. -/
private lemma bootstrap (G : ℕ → ℕ → E → ℝ) (hr : ∀ n, 0 < r n ∧ r n ≤ 1)
    (hr' : Tendsto r atTop (𝓝 0))
    (hd : ∀ j, ∀ᶠ z in L x, Along (G j z.1) (G (j+1) z.1) d z.2)
    (hrough : ∀ j, Rate x r (G j) 0)
    (N : ℕ) (h₀ : Rate x r (G 0) (N^2)) (j : ℕ) : Rate x r (G j) ((N-j)^2) := by
  have hstep : ∀ m ≤ N^2, ∀ i, Rate x r (G i) ((N-i)^2-m) := by
    intro m hm
    induction hm using Nat.decreasingInduction with
    | self =>
      intro i
      rw [Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left (Nat.sub_le N i) 2)]
      exact hrough i
    | of_succ m _ ih =>
      rintro (_ | i)
      · exact h₀.weaken hr (by simp)
      by_cases hh : m < (N-(i+1))^2
      · obtain ⟨ht,h₁,h₂⟩ := rates_arith hh
        exact rate_step hr hr' (hd i) (hd (i+1)) (ih i) (ih (i+2)) ht h₁ h₂
      · rw [Nat.sub_eq_zero_of_le (not_lt.mp hh)]
        exact hrough _
  exact hstep 0 (Nat.zero_le _) j

private def Bounded (f : E → ℝ) (x : E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, |f y| ≤ C

private def Tower (S : Set E) (d : E) (F : ℕ → E → ℝ) : Prop :=
  ∀ x ∈ S, ∀ j, Along (F j) (F (j+1)) d x ∧ Bounded (F j) x

private def h (n : ℕ) : ℝ := (1/2:ℝ)^n
private def Q (d : E) (f : E → ℝ) (n : ℕ) (x : E) : ℝ :=
  (f (x+h n • d) - f x) / h n
private def G (d : E) (f : E → ℝ) (n : ℕ) (x : E) : ℝ :=
  2*f (x+h (n+1) • d) - f (x+h n • d) - f x

private lemma hpos (n : ℕ) : 0 < h n := by unfold h; positivity
private lemma hstep (n : ℕ) : h (n+1) = h n/2 := by unfold h; rw [pow_succ]; ring
private lemma htend : Tendsto h atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma hshift (x e : E) :
    Tendsto (fun z : ℕ × E => z.2 + h z.1 • e) (L x) (𝓝 x) := by
  simpa using (show Tendsto Prod.snd (L x) (𝓝 x) from tendsto_snd).add
    ((htend.comp tendsto_fst).smul_const e)

private lemma hshift' (x e : E) :
    Tendsto (fun z : ℕ × E => z.2 + h (z.1+1) • e) (L x) (𝓝 x) := by
  simpa using (show Tendsto Prod.snd (L x) (𝓝 x) from tendsto_snd).add
    (((htend.comp (tendsto_add_atTop_nat 1)).comp tendsto_fst).smul_const e)

private lemma Along.shift {f g : E → ℝ} {a : E} (h : Along f g d (x+a)) :
    Along (fun y => f (y+a)) (fun y => g (y+a)) d x := by
  unfold Along
  simp only [add_right_comm x _ a]
  exact h

variable {S : Set E} {F U : ℕ → E → ℝ} {e : E}

private lemma gder (ho : IsOpen S) (hx : x ∈ S) (hf : Tower S d F) (e : E) (j : ℕ) :
    ∀ᶠ z in L x, Along (G e (F j) z.1) (G e (F (j+1)) z.1) d z.2 := by
  filter_upwards [(hshift x e).eventually (ho.eventually_mem hx),
    (hshift' x e).eventually (ho.eventually_mem hx),
    (show Tendsto Prod.snd (L x) (𝓝 x) from tendsto_snd).eventually (ho.eventually_mem hx)]
    with z h₁ h₂ h₀
  have hd₁ := (hf _ h₁ j).1.shift
  have hd₂ := (hf _ h₂ j).1.shift
  have hd₀ := (hf _ h₀ j).1
  unfold Along at *
  exact ((hd₂.const_mul 2).sub hd₁).sub hd₀

private lemma rough (hx : x ∈ S) (hf : Tower S d F) (e : E) (j : ℕ) :
    Rate x r (G e (F j)) 0 := by
  obtain ⟨C,hC,hb⟩ := (hf x hx j).2
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [(hshift x e).eventually hb,(hshift' x e).eventually hb,
    (show Tendsto Prod.snd (L x) (𝓝 x) from tendsto_snd).eventually hb] with z h₁ h₂ h₀
  unfold G
  rw [pow_zero,mul_one]
  rw [abs_le] at h₀ h₁ h₂ ⊢
  constructor <;> linarith

private lemma local_taylor (ho : IsOpen S) (hx : x ∈ S) (hf : Tower S e U) :
    ∃ C > (0:ℝ), ∀ᶠ z in L x, ∀ t ∈ Ioc 0 (h z.1),
      |U 0 (z.2+t • e)-U 0 z.2-t * U 1 z.2| ≤ t^2*C := by
  obtain ⟨C,hC,hb⟩ := (hf x hx 2).2
  refine ⟨C,hC,?_⟩
  have he := (ho.eventually_mem hx).and hb
  have ht : ∀ᶠ z in L x, z.2 ∈ S ∧ |U 2 z.2| ≤ C :=
    (show Tendsto Prod.snd (L x) (𝓝 x) from tendsto_snd).eventually he
  filter_upwards [segment_eventually (P := fun _ y => y ∈ S ∧ |U 2 y| ≤ C) ht htend e]
    with z hz t ht
  apply estimate (b := U 2) ht.1
  intro u hu
  obtain ⟨hs,hc⟩ := hz u ⟨hu.1,hu.2.trans ht.2⟩
  exact ⟨(hf _ hs 0).1,(hf _ hs 1).1,hc⟩

private lemma seed (ho : IsOpen S) (hx : x ∈ S) (hf : Tower S e U) {K : ℕ}
    (hr : ∀ n, (r n)^K = h n) : Rate x r (G e (U 0)) (K*2) := by
  obtain ⟨C,hC,hb⟩ := local_taylor ho hx hf
  refine ⟨2*C,by positivity,hb.mono fun z hz => ?_⟩
  have hh := hpos z.1
  have h₁ := hz (h z.1) ⟨hh,le_rfl⟩
  have h₂ := hz (h (z.1+1)) ⟨hpos _,by rw [hstep]; linarith⟩
  rw [hstep] at h₂
  rw [G,pow_mul,hr,hstep]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> nlinarith [mul_pos (sq_pos_of_pos hh) hC]

/-- Write the mesh h as r^K and set N² = 2K. At order j choose
N = 4(j+1), so (N-j)² ≥ K+1. Thus interpolation bounds the numerator
of the successive quotient difference by O(h r), leaving a geometric
bound O(r) for the quotient difference itself. -/
private lemma differences (ho : IsOpen S) (hx : x ∈ S) (hf : Tower S d F)
    (hu : Tower S e U) (he : F 0 = U 0) (j : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ z in L x, |Q e (F j) (z.1+1) z.2 - Q e (F j) z.1 z.2| ≤ C*c^z.1 := by
  let N := 4*(j+1)
  let K := 8*(j+1)^2
  let c := (1/2:ℝ)^((K:ℝ)⁻¹)
  have hk : 0 < K := by unfold K; positivity
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1 := Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by positivity)
  let r := fun n : ℕ => c^n
  have h₁ (n : ℕ) : 0 < r n ∧ r n ≤ 1 := ⟨pow_pos hc _,pow_le_one₀ hc.le hc'.le⟩
  have h₂ : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc'
  have h₃ (n : ℕ) : (r n)^K = h n := by
    unfold r c h
    rw [← pow_mul,Nat.mul_comm,pow_mul,Real.rpow_inv_natCast_pow (by norm_num) hk.ne']
  have h₄ : Rate x r (G e (F 0)) (N^2) := by
    rw [he,show N^2 = K*2 by unfold N K; ring]
    exact seed ho hx hu h₃
  have h₅ := bootstrap (fun k => G e (F k)) h₁ h₂ (gder ho hx hf e)
    (rough hx hf e) N h₄ j
  have h₆ : K+1 ≤ (N-j)^2 := by
    rw [show N-j = 3*j+4 by unfold N;omega]
    unfold K
    nlinarith [Nat.zero_le j,Nat.zero_le (j^2)]
  obtain ⟨C,hC,hb⟩ := h₅.weaken h₁ h₆
  refine ⟨c,hc,hc',C,hC,hb.mono fun z hz => ?_⟩
  have hp := hpos z.1
  have hq : Q e (F j) (z.1+1) z.2 - Q e (F j) z.1 z.2 =
      G e (F j) z.1 z.2 / h z.1 := by
    unfold Q G
    rw [hstep]
    field_simp
    ring
  rw [hq,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [pow_succ,h₃] at hz
  rwa [mul_right_comm,mul_assoc]

private def limit (d : E) (f : E → ℝ) (x : E) : ℝ :=
  limUnder atTop fun n => Q d f n x

private lemma geometric {a : ℕ → ℝ} {c C : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hC : 0 < C) {N : ℕ} (ha : ∀ n ≥ N, |a (n+1) - a n| ≤ C*c^n)
    {n : ℕ} (hn : N ≤ n) :
    dist (limUnder atTop a) (a n) ≤ (C/(1-c))*c^n := by
  let B := C/(1-c)
  have hB : 0 < B := div_pos hC (sub_pos.mpr hc')
  have h₀ : Tendsto (fun k : ℕ => B*c^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').const_mul B
  have hs {u v : ℕ} (hu : N ≤ u) (hv : u ≤ v) :
      dist (a v) (a u) ≤ B*c^u - B*c^v := by
    induction v, hv using Nat.le_induction with
    | base => simp
    | succ v hv ih =>
      refine le_trans (dist_triangle _ (a v) _) ?_
      have hcB : C*c^v = B*c^v - B*c^(v+1) := by
        rw [pow_succ]
        have he : B*(1-c) = C := div_mul_cancel₀ _ (sub_pos.mpr hc').ne'
        linear_combination -c^v * he
      have hb := ha v (hu.trans hv)
      rw [hcB,← Real.dist_eq] at hb
      linarith
  have hlim : Tendsto a atTop (𝓝 (limUnder atTop a)) := by
    apply tendsto_nhds_limUnder
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨u,hu,hε'⟩ := ((eventually_ge_atTop N).and (h₀.eventually (gt_mem_nhds hε))).exists
    exact ⟨u,fun v hv => (hs hu hv).trans_lt ((sub_le_self _ (by positivity)).trans_lt hε')⟩
  exact le_of_tendsto (hlim.dist tendsto_const_nhds)
    ((eventually_ge_atTop n).mono fun m hm => (hs hn hm).trans (sub_le_self _ (by positivity)))

private lemma uniform (ho : IsOpen S) (hx : x ∈ S) (hf : Tower S d F)
    (hu : Tower S e U) (he : F 0 = U 0) (j : ℕ) :
    TendstoUniformlyOnFilter (Q e (F j)) (limit e (F j)) atTop (𝓝 x) := by
  obtain ⟨c,hc,hc',C,hC,hb⟩ := differences ho hx hf hu he j
  obtain ⟨p,hp,q,hq,hall⟩ := eventually_prod_iff.mp hb
  obtain ⟨N,hN⟩ := eventually_atTop.1 hp
  have ht : Tendsto (fun n : ℕ => (C/(1-c))*c^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').const_mul (C/(1-c))
  refine Metric.tendstoUniformlyOnFilter_iff.mpr fun ε hε => ?_
  filter_upwards [((eventually_ge_atTop N).and (ht.eventually (gt_mem_nhds hε))).prod_mk hq]
    with z hz
  exact (geometric (a := fun n => Q e (F j) n z.2) hc hc' hC
    (fun n hn => hall (hN n hn) hz.2) hz.1.1).trans_lt hz.1.2

private lemma limitBound {f : E → ℝ} (hf : Bounded f x)
    (hl : TendstoUniformlyOnFilter (Q e f) (limit e f) atTop (𝓝 x)) :
    Bounded (limit e f) x := by
  obtain ⟨C,hC,hb⟩ := hf
  obtain ⟨n,hn,h₁⟩ := (((Metric.tendstoUniformlyOnFilter_iff.mp hl) 1 zero_lt_one).curry.and
    ((hshift x e).eventually hb).curry).exists
  refine ⟨1+2*C/h n,by have := hpos n; positivity,?_⟩
  filter_upwards [hn,h₁,hb] with y hy hb' hc
  change dist (limit e f y) (Q e f n y) < 1 at hy
  rw [Real.dist_eq,abs_lt] at hy
  have hq : |Q e f n y| ≤ 2*C/h n := by
    rw [Q,abs_div,abs_of_pos (hpos n)]
    have h₁' : |f (y+h n • e)| ≤ C := hb'
    refine div_le_div_of_nonneg_right ?_ (hpos n).le
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_le] at hq ⊢
  constructor <;> linarith

private lemma limitContinuous {f : E → ℝ} (ho : IsOpen S) (hx : x ∈ S)
    (hf : ContinuousOn f S) (hl : TendstoUniformlyOnFilter (Q e f) (limit e f) atTop (𝓝 x)) :
    ContinuousAt (limit e f) x := by
  refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨n,hn,h₁⟩ := (((Metric.tendstoUniformlyOnFilter_iff.mp hl) _ hε').curry.and
    ((hshift x e).eventually (ho.eventually_mem hx)).curry).exists
  have h₁' : x+h n • e ∈ S := h₁.self_of_nhds
  have hc' : ContinuousAt (fun y : E => y + h n • e) x := by fun_prop
  have hc : ContinuousAt (Q e f n) x :=
    (((hf.continuousAt (ho.mem_nhds h₁')).comp (f := fun y => y+h n • e) hc').sub
      (hf.continuousAt (ho.mem_nhds hx))).div_const _
  filter_upwards [hn,Metric.continuousAt_iff'.mp hc _ hε'] with y hy hy'
  have h₀ : dist (limit e f x) (Q e f n x) < ε/3 := hn.self_of_nhds
  have h₂ : dist (limit e f y) (Q e f n y) < ε/3 := hy
  rw [Real.dist_eq,abs_lt] at h₀ h₂ hy' ⊢
  constructor <;> linarith

private lemma limit_eq {f g : E → ℝ} (hd : Along f g e x) :
    limit e f x = g x := by
  have ht : Tendsto h atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend,Eventually.of_forall fun n => (hpos n).ne'⟩
  apply Tendsto.limUnder_eq
  unfold Along at hd
  simpa only [Q,Function.comp_def,zero_add,zero_smul,add_zero,smul_eq_mul,
    div_eq_inv_mul] using hd.tendsto_slope_zero.comp ht

private lemma qder (ho : IsOpen S) (hx : x ∈ S) (hf : Tower S d F) (e : E) (j : ℕ) :
    ∀ᶠ z in L x, Along (Q e (F j) z.1) (Q e (F (j+1)) z.1) d z.2 := by
  filter_upwards [(hshift x e).eventually (ho.eventually_mem hx),
    (show Tendsto Prod.snd (L x) (𝓝 x) from tendsto_snd).eventually (ho.eventually_mem hx)]
    with z h₁ h₀
  have hd₁ := (hf _ h₁ j).1.shift
  have hd₀ := (hf _ h₀ j).1
  unfold Along at *
  exact (hd₁.sub hd₀).div_const _

/-- Take the limit of the difference quotients along e at every
level of the tower in direction d. Local uniform convergence permits
differentiation in d after taking this limit. -/
private lemma tower_limit (ho : IsOpen S) (hf : Tower S d F)
    (hu : Tower S e U) (he : F 0 = U 0) : Tower S d (fun j => limit e (F j)) := by
  intro y hy j
  refine ⟨?_,limitBound (hf y hy j).2 (uniform ho hy hf hu he j)⟩
  let a := fun t : ℝ => y+t • d
  have ha : Tendsto a (𝓝 0) (𝓝 y) := by
    simpa [a] using (show Continuous a by unfold a; fun_prop).tendsto 0
  have hc : TendstoUniformlyOnFilter (fun n => Q e (F (j+1)) n ∘ a)
      (limit e (F (j+1)) ∘ a) atTop (𝓝 0) :=
    ((uniform ho hy hf hu he (j+1)).comp a).mono_right ha.le_comap
  have hd : ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 0,
      HasDerivAt (Q e (F j) p.1 ∘ a) ((Q e (F (j+1)) p.1 ∘ a) p.2) p.2 := by
    have ht : Tendsto (Prod.map (id : ℕ → ℕ) a) (atTop ×ˢ 𝓝 0) (L y) :=
      tendsto_id.prodMap ha
    filter_upwards [ht.eventually (qder ho hy hf e j)] with z hz
    exact along_at (x := y) (r := z.2) (d := d) (f := Q e (F j) z.1)
      (g := Q e (F (j+1)) z.1) hz
  have hfg : ∀ᶠ t : ℝ in 𝓝 0, Tendsto (fun n => (Q e (F j) n ∘ a) t) atTop
      (𝓝 ((limit e (F j) ∘ a) t)) := by
    filter_upwards [ha.eventually (ho.eventually_mem hy)] with t ht
    exact (uniform ho ht hf hu he j).tendsto_at (by simp)
  have hh := hasDerivAt_of_tendstoUniformlyOnFilter (f := fun n => Q e (F j) n ∘ a)
    (g := limit e (F j) ∘ a) hc hd hfg
  simpa only [a,Function.comp_def,zero_smul,add_zero,Along] using hh

/-- Continuous functions with locally bounded towers of derivatives in
each of the specified directions. -/
private def Pure (S D : Set E) (f : E → ℝ) : Prop :=
  ContinuousOn f S ∧ ∀ d ∈ D, ∃ F, Tower S d F ∧ F 0 = f

variable {D : Set E}

private lemma Pure.diff {f : E → ℝ} (hp : Pure S D f) (ho : IsOpen S) (he : e ∈ D) :
    Pure S D (limit e f) := by
  obtain ⟨U,hu,rfl⟩ := hp.2 e he
  refine ⟨fun x hx => (limitContinuous ho hx hp.1
    (uniform ho hx hu hu rfl 0)).continuousWithinAt, ?_⟩
  intro d hd
  obtain ⟨F,hf,heq⟩ := hp.2 d hd
  exact ⟨_,tower_limit ho hf hu heq,by rw [heq]⟩

private lemma Pure.has {f : E → ℝ} (hp : Pure S D f) (he : e ∈ D) (hx : x ∈ S) :
    Along f (limit e f) e x := by
  obtain ⟨U,hu,rfl⟩ := hp.2 e he
  have h := (hu x hx 0).1
  unfold Along
  rwa [limit_eq h]

private abbrev T := ℝ × ℝ × ℝ
private def a₁ : T := (1,0,0)
private def a₂ : T := (0,1,0)
private def a₃ : T := (0,0,1)
private def axes : Set T := {a₁,a₂,a₃}
private def span (a : ℝ) : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ a
private def both (b c : ℝ) := (span b).coprod (span c)
private def grad (a b c : ℝ) := (span a).coprod (both b c)

private lemma span_smooth {S : Set E} {f : E → ℝ} {n : ℕ∞ω} (hf : ContDiffOn ℝ n f S) :
    ContDiffOn ℝ n (fun x => span (f x)) S := by
  apply contDiffOn_clm_apply.mpr
  intro y
  change ContDiffOn ℝ n (fun x => y * f x) S
  exact contDiffOn_const.mul hf

private lemma both_smooth {S : Set E} {f g : E → ℝ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f S) (hg : ContDiffOn ℝ n g S) :
    ContDiffOn ℝ n (fun x => both (f x) (g x)) S := by
  apply contDiffOn_clm_apply.mpr
  intro y
  change ContDiffOn ℝ n (fun x => y.1 * f x + y.2 * g x) S
  exact (contDiffOn_const.mul hf).add (contDiffOn_const.mul hg)

private lemma grad_smooth {S : Set T} {f g k : T → ℝ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f S) (hg : ContDiffOn ℝ n g S) (hk : ContDiffOn ℝ n k S) :
    ContDiffOn ℝ n (fun x => grad (f x) (g x) (k x)) S := by
  apply contDiffOn_clm_apply.mpr
  intro y
  change ContDiffOn ℝ n (fun x => y.1 * f x + (y.2.1 * g x + y.2.2 * k x)) S
  exact (contDiffOn_const.mul hf).add ((contDiffOn_const.mul hg).add (contDiffOn_const.mul hk))

private lemma axis₁ {f g : T → ℝ} {x : T} (h : Along f g a₁ x) :
    HasFDerivAt (fun t => f (t,x.2)) (span (g x)) x.1 := by
  rcases x with ⟨p,q,r⟩
  unfold Along at h
  rw [span,← hasDerivAt_iff_hasFDerivAt]
  have h' := h.comp_of_eq p ((hasDerivAt_id' p).sub_const p) (sub_self p).symm
  simpa [Function.comp_def,a₁,Prod.mk_add_mk,add_sub_cancel] using h'

private lemma axis₂ {f g : T → ℝ} {x : T} (h : Along f g a₂ x) :
    HasFDerivAt (fun t => f (x.1,t,x.2.2)) (span (g x)) x.2.1 := by
  rcases x with ⟨p,q,r⟩
  unfold Along at h
  rw [span,← hasDerivAt_iff_hasFDerivAt]
  have h' := h.comp_of_eq q ((hasDerivAt_id' q).sub_const q) (sub_self q).symm
  simpa [Function.comp_def,a₂,Prod.mk_add_mk,add_sub_cancel] using h'

private lemma axis₃ {f g : T → ℝ} {x : T} (h : Along f g a₃ x) :
    HasFDerivAt (fun t => f (x.1,x.2.1,t)) (span (g x)) x.2.2 := by
  rcases x with ⟨p,q,r⟩
  unfold Along at h
  rw [span,← hasDerivAt_iff_hasFDerivAt]
  have h' := h.comp_of_eq r ((hasDerivAt_id' r).sub_const r) (sub_self r).symm
  simpa [Function.comp_def,a₃,Prod.mk_add_mk,add_sub_cancel] using h'

private lemma grad_deriv {S : Set T} {f : T → ℝ} (ho : IsOpen S)
    (h : Pure S axes f) {x : T} (hx : x ∈ S) :
    HasFDerivAt f (grad (limit a₁ f x) (limit a₂ f x) (limit a₃ f x)) x := by
  have h₁ : a₁ ∈ axes := by simp [axes]
  have h₂ : a₂ ∈ axes := by simp [axes]
  have h₃ : a₃ ∈ axes := by simp [axes]
  have hc (d : T) (hd : d ∈ axes) : ContDiffOn ℝ 0 (limit d f) S :=
    contDiffOn_zero.mpr (h.diff ho hd).1
  have spatial (z : T) (hz : z ∈ S) :
      HasFDerivAt (fun y => f (z.1,y)) (both (limit a₂ f z) (limit a₃ f z)) z.2 := by
    let I := fun y : ℝ × ℝ => (z.1,y)
    have hi : ContinuousAt I z.2 := by unfold I; fun_prop
    have hh : ∀ᶠ y in 𝓝 z.2, I y ∈ S := hi.eventually (ho.eventually_mem hz)
    refine (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := z.2)
      (f := fun p q => f (z.1,p,q))
      (f₁ := fun p q => span (limit a₂ f (z.1,p,q)))
      (f₂ := fun p q => span (limit a₃ f (z.1,p,q))) ?_ ?_ ?_ ?_).hasFDerivAt
    · exact hh.mono fun _ hy => axis₂ (h.has h₂ hy)
    · exact hh.mono fun _ hy => axis₃ (h.has h₃ hy)
    · exact ((span_smooth (hc _ h₂)).continuousOn.continuousAt (ho.mem_nhds hz)).comp (f := I) hi
    · exact ((span_smooth (hc _ h₃)).continuousOn.continuousAt (ho.mem_nhds hz)).comp (f := I) hi
  refine (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := x)
    (f := fun p y => f (p,y))
    (f₁ := fun p y => span (limit a₁ f (p,y)))
    (f₂ := fun p y => both (limit a₂ f (p,y)) (limit a₃ f (p,y))) ?_ ?_ ?_ ?_).hasFDerivAt
  · exact (ho.eventually_mem hx).mono fun _ hy => axis₁ (h.has h₁ hy)
  · exact (ho.eventually_mem hx).mono spatial
  · exact (span_smooth (hc _ h₁)).continuousOn.continuousAt (ho.mem_nhds hx)
  · exact (both_smooth (hc _ h₂) (hc _ h₃)).continuousOn.continuousAt (ho.mem_nhds hx)

private theorem smooth {S : Set T} {f : T → ℝ} (ho : IsOpen S)
    (h : Pure S axes f) : ContDiffOn ℝ ∞ f S := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero => simpa using h.1
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun _ hy => (grad_deriv ho h hy).differentiableAt.differentiableWithinAt,
      fun h => False.elim (by simp at h),?_⟩
    exact (grad_smooth (ih (h.diff ho (show a₁ ∈ axes by simp [axes])))
      (ih (h.diff ho (show a₂ ∈ axes by simp [axes])))
      (ih (h.diff ho (show a₃ ∈ axes by simp [axes])))).congr
        fun _ hy => (grad_deriv ho h hy).fderiv

private def jet (f : E → ℝ) (v : E) (j : ℕ) (x : E) : ℝ :=
  iteratedFDeriv ℝ j f x (fun _ => v)

private lemma jetBound (f : E → ℝ) (v : E) (j : ℕ) (x : E) :
    |jet f v j x| ≤ ‖iteratedFDeriv ℝ j f x‖ * ‖v‖^j := by
  simpa only [jet,Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ j f x).le_opNorm (fun _ => v)

private lemma jetDeriv {f : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) (v : E) (j : ℕ) :
    Along (jet f v j) (jet f v (j+1)) v x := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x :=
    hf.differentiableAt_iteratedFDeriv (by
      exact WithTop.coe_lt_coe.mpr (show (j:ℕ∞) < ⊤ from ENat.natCast_lt_top j))
  let a := fun t : ℝ => x+t • v
  have ha : HasDerivAt a v 0 := by
    simpa [a] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h₁ := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha (by simp [a])
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℝ (fun _ => v)
  unfold Along jet
  rw [iteratedFDeriv_succ_apply_left]
  exact L.hasFDerivAt.comp_hasDerivAt 0 h₁

private def coord : Plane ≃L[ℝ] ℝ × ℝ :=
  (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv

private def unpack (z : T) : ℝ × Plane := (z.1,coord.symm z.2)
private def pack (z : ℝ × Plane) : T := (z.1,coord z.2)

private theorem joint : OMA.R_mo_315938_R1.H4 := by
  intro U V w ho hv hc hw ht hb
  let S := unpack ⁻¹' (U ×ˢ V)
  let f : T → ℝ := fun z => w z.1 (coord.symm z.2)
  have cu : Continuous unpack := by unfold unpack; fun_prop
  have hs : IsOpen S := (ho.prod hv).preimage cu
  have cf : ContinuousOn f S :=
    hc.comp cu.continuousOn (fun _ hz => hz)
  have space (v : ℝ × ℝ) : ∃ F, Tower S (0,v) F ∧ F 0 = f := by
    let a := coord.symm v
    let F : ℕ → T → ℝ := fun j z => jet (w z.1) a j (coord.symm z.2)
    refine ⟨F,?_,?_⟩
    · intro z hz j
      have hz' : z.1 ∈ U ∧ coord.symm z.2 ∈ V := hz
      constructor
      · have h := jetDeriv ((hw _ hz'.1).contDiffAt (hv.mem_nhds hz'.2)) a j
        simpa [F,Along,a,Prod.smul_mk] using h
      · obtain ⟨C,hC⟩ := hb j
        refine ⟨(|C|+1) * ‖a‖^j + 1,by positivity,?_⟩
        filter_upwards [hs.mem_nhds hz] with y hy
        have hy' : y.1 ∈ U ∧ coord.symm y.2 ∈ V := hy
        have hy'' := hC _ hy'.1 _ hy'.2
        refine (jetBound _ _ _ _).trans (le_trans ?_ (le_add_of_nonneg_right zero_le_one))
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (le_trans (le_add_of_nonneg_left (norm_nonneg _)) hy'').trans
          ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    · ext z
      simp [F,jet,iteratedFDeriv_zero_apply,f]
  have time : ∃ F, Tower S a₁ F ∧ F 0 = f := by
    let F : ℕ → T → ℝ := fun j z => iteratedDeriv j (fun t => w t (coord.symm z.2)) z.1
    refine ⟨F,?_,?_⟩
    · intro z hz j
      have hz' : z.1 ∈ U ∧ coord.symm z.2 ∈ V := hz
      constructor
      · have h := jetDeriv ((ht _ hz'.2).contDiffAt (ho.mem_nhds hz'.1)) 1 j
        simpa [F,Along,jet,iteratedDeriv_eq_iteratedFDeriv,a₁,Prod.smul_mk,
          show coord.symm (0,0) = 0 from map_zero coord.symm] using h
      · obtain ⟨C,hC⟩ := hb j
        refine ⟨|C|+1,by positivity,?_⟩
        filter_upwards [hs.mem_nhds hz] with y hy
        have hy' : y.1 ∈ U ∧ coord.symm y.2 ∈ V := hy
        have hy'' := hC _ hy'.1 _ hy'.2
        unfold F
        rw [← Real.norm_eq_abs]
        exact (le_trans (le_add_of_nonneg_right (norm_nonneg _)) hy'').trans
          ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    · ext z
      simp [F,f]
  have hp : Pure S axes f := by
    refine ⟨cf,?_⟩
    intro d hd
    rcases hd with hd | hd | hd <;> change d = _ at hd <;> subst d
    · exact time
    · exact space (1,0)
    · exact space (0,1)
  have cp : ContDiff ℝ ∞ pack := by unfold pack; fun_prop
  have hmap : MapsTo pack (U ×ˢ V) S := by
    intro z hz
    simpa [S,pack,unpack] using hz
  exact ((smooth hs hp).comp cp.contDiffOn hmap).congr (fun z _ => by simp [f,pack])

end
end PureDirections

theorem OMA.solution : OMA.R_mo_315938_R1.H4 := PureDirections.joint
