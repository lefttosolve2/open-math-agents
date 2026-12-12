import OMAStatements.S_mo_280110
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Order.IntermediateValue

open OMA.S_mo_280110 Set Metric MeasureTheory Real

/-!
Pick a point p in the seam and a point x farthest from p. Suppose the
seam is contained in the closed δ-ball about p. Any segment from x to
the opposite copy must cross this ball. At distance dist p x − δ along
the segment one is therefore within 3δ of p, unless the whole space
was already very small. Toponogov now makes every shell of thickness
δ about x in the opposite copy have diameter at most Wδ.

Set K = exp(3kD), W = 1 + 24K² and choose a natural N larger than both
W and 3πK²W²D²/A. We take δ = D/N. The opposite copy has at most
2N + 1 shells, each of area at most πK²W²δ². Their sum is strictly
less than A. Hence there is a point of the seam farther than δ from
p, and the distance function from p detects at least δ in length.
-/

namespace SeamBound

noncomputable section

variable {Z : Type} [MetricSpace Z] [MeasurableSpace Z]
  {μ : Measure Z} {k D δ : ℝ}

lemma hyp {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) : sinh u ≤ exp v * u := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-2*u)) (exp_pos u).le
  rw [← Real.exp_add, show u + -2 * u = -u by ring] at hh
  rw [Real.sinh_eq]
  linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv) hu]

def scale (k D : ℝ) := exp (3*k*D)
def width (k D : ℝ) := 1 + 24 * scale k D ^ 2

/-- A bound on radial expansion when the outer radius is at most four
times the inner one. The inner and outer chord lengths are a and b. -/
lemma expand {a b r t : ℝ} (hk : 0 < k) (hr : 0 < r) (hrt : r ≤ t)
    (ht : t ≤ 4*r) (htD : t ≤ 2*D) (hd : δ ≤ D) (ha : 0 ≤ a)
    (ha' : a ≤ 6*δ) (hb : 0 ≤ b)
    (h : sinh (k*b/2) * sinh (k*r) ≤ sinh (k*a/2) * sinh (k*t)) :
    b ≤ 24 * scale k D ^ 2 * δ := by
  have hδ : 0 ≤ δ := by linarith
  have ht0 := hr.trans_le hrt
  have hD : 0 < D := by linarith
  have hx : k*a/2 ≤ 3*k*D := by nlinarith [mul_le_mul_of_nonneg_left (ha'.trans
    (mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ 6 by norm_num))) hk.le]
  have hy : k*t ≤ 3*k*D := by nlinarith
  have hK : 0 ≤ scale k D := (exp_pos _).le
  have bb : (k*b/2)*(k*r) ≤ (k*(24 * scale k D ^ 2 * δ)/2)*(k*r) := by
    calc
      _ ≤ sinh (k*b/2)*sinh (k*r) := by
        exact mul_le_mul (self_le_sinh_iff.mpr (by positivity))
          (self_le_sinh_iff.mpr (by positivity)) (by positivity) (by positivity)
      _ ≤ _ := h
      _ ≤ scale k D * (k*a/2) * (scale k D * (k*t)) :=
        mul_le_mul (hyp (by positivity) hx) (hyp (by positivity) hy)
          (by positivity) (by positivity)
      _ ≤ scale k D * (k*(6*δ)/2) * (scale k D * (k*(4*r))) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left ((div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp
    (le_of_mul_le_mul_right bb (by positivity))) hk

lemma diskBound (cmp : Comparison μ k) (hk : 0 < k)
    {R : ℝ} (hr : 0 < R) (hR : R ≤ D) (y : Z) :
    μ.real (closedBall y R) ≤ π * scale k D ^ 2 * R^2 := by
  have hD := hr.trans_le hR
  have hh : sinh (k*R/2) ≤ scale k D * (k*R/2) := hyp (by positivity) (by nlinarith)
  apply (cmp.disk y R hr).trans
  apply (div_le_iff₀ (by positivity : 0 < k^2)).mpr
  calc
    _ ≤ 4*π*(scale k D * (k*R/2))^2 := by gcongr
    _ = _ := by ring

variable [BorelSpace Z]

lemma length {C : Set Z} {a b : Z} (hc : IsConnected C) (ha : a ∈ C) (hb : b ∈ C) :
    ENNReal.ofReal (dist a b) ≤ μH[1] C := by
  let f := fun z : Z => dist a z
  have ht : Icc (f a) (f b) ⊆ f '' C :=
    hc.isPreconnected.intermediate_value ha hb (continuous_const.dist continuous_id).continuousOn
  have hf : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [f, Real.dist_eq,dist_comm x a,dist_comm y a] using abs_dist_sub_le x y a
  have hh := (measure_mono ht).trans (hf.hausdorffMeasure_image_le (d:=1) zero_le_one C)
  simpa [f, MeasureTheory.hausdorffMeasure_real, Real.volume_Icc] using hh


variable {U V : Set Z} {x y z p : Z}

omit [MeasurableSpace Z] [BorelSpace Z] in
lemma cross (hU : IsClosed U) (hV : IsClosed V) (cov : U ∪ V = univ)
    (hx : x ∈ U) (hy : y ∈ V) (small : ∀ w ∈ U ∩ V, dist p w ≤ δ)
    {f : ℝ → Z} (hf : Ray x y f) (far : 2*δ < dist p x) (hd : 0 < δ) :
    dist p x - δ ≤ dist x y ∧ dist p (f (dist p x - δ)) ≤ 3*δ := by
  have hc : IsPreconnected (f '' Icc 0 (dist x y)) :=
    isPreconnected_Icc.image f hf.2.2.1.continuousOn
  obtain ⟨_, ⟨u, hu, rfl⟩, hc'⟩ := isPreconnected_closed_iff.mp hc U V hU hV
    (by rw [cov]; exact subset_univ _)
    ⟨x, ⟨0, ⟨le_rfl,dist_nonneg⟩, hf.1⟩, hx⟩
    ⟨y, ⟨dist x y, ⟨dist_nonneg,le_rfl⟩, hf.2.1⟩, hy⟩
  have he := hf.2.2.2 0 u le_rfl hu.1 hu.2
  rw [hf.1, sub_zero] at he
  have hcδ := small (f u) hc'
  have hlo : dist p x - δ ≤ u := by
    have ht := dist_triangle p (f u) x
    rw [dist_comm (f u) x, he] at ht
    linarith
  have hup : u ≤ dist p x + δ := by
    have ht := dist_triangle x p (f u)
    rw [dist_comm x p, he] at ht
    linarith
  refine ⟨hlo.trans hu.2, ?_⟩
  have ht := dist_triangle p (f u) (f (dist p x - δ))
  rw [dist_comm (f u) _, hf.2.2.2 _ _ (by linarith) hlo hu.2] at ht
  linarith

omit [MeasurableSpace Z] [BorelSpace Z] in
lemma radius (mx : ∀ w, dist p w ≤ dist p x) (y : Z) :
    dist x y ≤ 2 * dist p x := by
  linarith [dist_triangle x p y, dist_comm p x, mx y]

omit [BorelSpace Z] in
lemma oneWay (cmp : Comparison μ k) (hk : 0 < k) (hd : 0 < δ)
    (hdD : δ ≤ D) (hU : IsClosed U) (hV : IsClosed V) (cov : U ∪ V = univ)
    (hx : x ∈ U) (hy : y ∈ V) (hz : z ∈ V)
    (small : ∀ w ∈ U ∩ V, dist p w ≤ δ) (mx : ∀ w, dist p w ≤ dist p x)
    (hD : dist p x ≤ D) (hs : dist x y ≤ dist x z) (ht : dist x z ≤ dist x y + δ) :
    dist y z ≤ width k D * δ := by
  unfold width
  by_cases near : dist p x ≤ 2*δ
  · have h1 : 1 ≤ scale k D := Real.one_le_exp_iff.mpr (by
      have : 0 < D := hd.trans_le hdD
      positivity)
    have h2 : 1 ≤ scale k D ^ 2 := by nlinarith
    nlinarith [dist_triangle y p z, dist_comm p y, mx y, mx z]
  obtain ⟨f,hf⟩ := cmp.segments x y
  obtain ⟨g,hg⟩ := cmp.segments x z
  have far := lt_of_not_ge near
  obtain ⟨hr, hf'⟩ := cross hU hV cov hx hy small hf far hd
  have hg' := (cross hU hV cov hx hz small hg far hd).2
  let r := dist p x - δ
  have hr0 : 0 < r := by unfold r; linarith
  have hinner : dist (f r) (g r) ≤ 6*δ := by
    have tri := dist_triangle (f r) p (g r)
    rw [dist_comm (f r) p] at tri
    change dist p (f r) ≤ 3*δ at hf'
    change dist p (g r) ≤ 3*δ at hg'
    linarith
  have hy' := radius mx y
  have ht4 : dist x y ≤ 4*r := by unfold r; linarith
  have he := expand hk hr0 hr ht4 (by linarith) hdD dist_nonneg hinner dist_nonneg
    (cmp.triangle x y z f g hf hg r (dist x y) hr0 hr le_rfl hs)
  rw [hf.2.1] at he
  have hg'' := hg.2.2.2 (dist x y) (dist x z) dist_nonneg hs le_rfl
  rw [hg.2.1] at hg''
  linarith [dist_triangle y (g (dist x y)) z]


def cost (k D : ℝ) := π * scale k D ^ 2 * width k D ^ 2

omit [BorelSpace Z] in
lemma pack [IsFiniteMeasure μ] (cmp : Comparison μ k) (hk : 0 < k)
    (hd : 0 < δ) (hdD : δ ≤ D) (hwd : width k D * δ ≤ D)
    (hU : IsClosed U) (hV : IsClosed V) (cov : U ∪ V = univ)
    (hx : x ∈ U) (small : ∀ w ∈ U ∩ V, dist p w ≤ δ) (mx : ∀ w, dist p w ≤ dist p x)
    (hD : dist p x ≤ D) (N : ℕ) (hN : 1 ≤ (N:ℝ)) (hNδ : (N:ℝ) * δ = D) :
    μ.real V ≤ 3 * N * (cost k D * δ^2) := by
  let F : ℕ → Set Z := fun i => {y | y ∈ V ∧
    (i:ℝ) * δ ≤ dist x y ∧ dist x y < ((i:ℝ) + 1)*δ}
  have cover : V ⊆ ⋃ i ∈ Finset.range (2*N+1), F i := by
    intro w hw
    let i := ⌊dist x w / δ⌋₊
    have hlo : (i:ℝ)*δ ≤ dist x w := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
    have hhi : dist x w < ((i:ℝ)+1)*δ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
    have hi : (i:ℝ) ≤ 2*N := le_of_mul_le_mul_right (by
      linarith [radius mx w]) hd
    have hi' : i ≤ 2*N := by exact_mod_cast hi
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi'), hw, hlo, hhi⟩
  have hpos : 0 < width k D * δ := by unfold width; positivity
  have hcost : 0 ≤ cost k D * δ^2 := by unfold cost; positivity
  have shell (i : ℕ) : μ.real (F i) ≤ cost k D * δ^2 := by
    rcases (F i).eq_empty_or_nonempty with hi | ⟨w,hw⟩
    · rw [hi, measureReal_empty]
      exact hcost
    have sub : F i ⊆ closedBall w (width k D * δ) := by
      intro v hv
      obtain ⟨hwV,hw1,hw2⟩ := hw
      obtain ⟨hvV,hv1,hv2⟩ := hv
      rw [mem_closedBall]
      rcases le_total (dist x v) (dist x w) with hvw | hwv
      · exact oneWay cmp hk hd hdD hU hV cov hx hvV hwV small mx hD hvw (by linarith)
      · rw [dist_comm v w]
        exact oneWay cmp hk hd hdD hU hV cov hx hwV hvV small mx hD hwv (by linarith)
    apply (measureReal_mono sub).trans
    apply (diskBound cmp hk hpos hwd w).trans
    unfold cost
    exact le_of_eq (by ring)
  calc
    μ.real V ≤ μ.real (⋃ i ∈ Finset.range (2*N+1), F i) := measureReal_mono cover (measure_ne_top μ _)
    _ ≤ ∑ i ∈ Finset.range (2*N+1), μ.real (F i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range (2*N+1), cost k D * δ^2 := Finset.sum_le_sum fun i _ => shell i
    _ = (2*(N:ℝ)+1) * (cost k D * δ^2) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hcost


/-- A uniform lower length bound for the connected intersection of
two closed pieces of bounded diameter and positive area. -/
lemma separator :
  ∀ κ D A : ℝ, 0 < D → 0 < A → ∃ c : ℝ, 0 < c ∧
  ∀ (Z : Type) [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ], Comparison μ (1+|κ|) →
  ∀ (U V : Set Z), IsClosed U → IsClosed V → U ∪ V = univ →
    IsConnected (U ∩ V) →
    diam U ≤ D → diam V ≤ D → A ≤ μ.real U → A ≤ μ.real V →
    ENNReal.ofReal c ≤ μH[1] (U ∩ V) := by
  intro κ D A hD hA
  let k := 1 + |κ|
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (width k D) (3 * cost k D * D^2 / A))
  obtain ⟨hNW,hNA⟩ := max_lt_iff.mp hN
  have hN1 : 1 ≤ (N:ℝ) := by
    unfold width at hNW
    nlinarith [sq_nonneg (scale k D)]
  have hN0 : 0 < (N:ℝ) := lt_of_lt_of_le zero_lt_one hN1
  let δ := D / N
  have hd : 0 < δ := by unfold δ; positivity
  have hNd : (N:ℝ) * δ = D := by unfold δ; field_simp
  have hdD : δ ≤ D := by nlinarith
  have hw : width k D * δ ≤ D := by nlinarith
  have cheap : 3 * N * (cost k D * δ^2) < A := by
    calc
      _ = 3 * cost k D * D^2 / N := by unfold δ; field_simp
      _ < A := (div_lt_iff₀ hN0).mpr (by rw [mul_comm A]; exact (div_lt_iff₀ hA).mp hNA)
  refine ⟨δ, hd, ?_⟩
  intro X _ _ _ _ ν _ cmp S T hS hT cov hC dS dT aS aT
  obtain ⟨q,hq⟩ := hC.nonempty
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn ⟨q, mem_univ q⟩
    (continuous_const.dist (continuous_id : Continuous (id : X → X)) :
      Continuous (fun w : X => dist q w)).continuousOn
  have mx : ∀ w : X, dist q w ≤ dist q z := fun w => hz (mem_univ w)
  have long : ∃ w ∈ S ∩ T, δ < dist q w := by
    by_contra! small
    have hz' : z ∈ S ∪ T := by rw [cov]; exact mem_univ z
    rcases hz' with hs | ht
    · have hqz := (dist_le_diam_of_mem hS.isCompact.isBounded hq.1 hs).trans dS
      exact cheap.not_ge (aT.trans (pack cmp hk hd hdD hw hS hT cov hs small mx hqz N hN1 hNd))
    · have hqz := (dist_le_diam_of_mem hT.isCompact.isBounded hq.2 ht).trans dT
      have small' : ∀ w ∈ T ∩ S, dist q w ≤ δ := fun w hw' => small w ⟨hw'.2,hw'.1⟩
      exact cheap.not_ge (aS.trans (pack cmp hk hd hdD hw hT hS
        ((union_comm T S).trans cov) ht small' mx hqz N hN1 hNd))
  obtain ⟨w,hw',hqw⟩ := long
  exact (ENNReal.ofReal_le_ofReal hqw.le).trans (length hC hq hw')


lemma area_range {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {i : Z → Y} (hi : Isometry i) :
    (area Y).real (range i) = (area Z).real univ := by
  unfold area Measure.real
  rw [Measure.smul_apply, Measure.smul_apply, ← image_univ,
    hi.hausdorffMeasure_image (Or.inl (by norm_num))]

end

end SeamBound

theorem OMA.solution : type_of% @OMA.S_mo_280110.main := by
  intro κ D A hD hA
  obtain ⟨c,hc,sep⟩ := SeamBound.separator κ D A hD hA
  refine ⟨c,hc,?_⟩
  intro X _ _ _ _ B hB hd ha doubles
  have each (p : X) (hp : p ∈ B) :
      ENNReal.ofReal c ≤ μH[1] (connectedComponentIn B p) := by
    obtain ⟨Y, _m, _s, _b, _finite, cmp, i, j, hi, hj, cov, seam⟩ := doubles p hp
    have ci := isCompact_range hi.continuous
    have cj := isCompact_range hj.continuous
    let _ : CompactSpace Y := isCompact_univ_iff.mp (cov ▸ ci.union cj)
    have hc' : IsConnected (range i ∩ range j) := by
      rw [seam]
      exact (isConnected_connectedComponentIn_iff.mpr hp).image i hi.continuous.continuousOn
    have hs := sep Y (area Y) cmp (range i) (range j) ci.isClosed cj.isClosed cov hc'
      (by rw [hi.diam_range]; exact hd) (by rw [hj.diam_range]; exact hd)
      (by rw [SeamBound.area_range hi]; exact ha) (by rw [SeamBound.area_range hj]; exact ha)
    rw [seam, hi.hausdorffMeasure_image (Or.inl zero_le_one)] at hs
    exact hs
  obtain ⟨p,hp⟩ := hB
  exact ⟨(each p hp).trans (measure_mono (connectedComponentIn_subset B p)), each⟩
