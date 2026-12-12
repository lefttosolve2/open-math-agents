import OMAStatements.S_mo_145404

open OMA.S_mo_145404
open scoped ENNReal NNReal BigOperators Topology
open Filter Metric

instance : Fact ((1 : ENNReal) ≤ 1) := ⟨le_rfl⟩

def ix : ℕ ≃ PNat where
  toFun n := ⟨n+1, Nat.succ_pos n⟩
  invFun i := i.val - 1
  left_inv n := by simp
  right_inv i := Subtype.ext (Nat.sub_add_cancel i.property)
@[simp] lemma ix_val (n : ℕ) : (ix n).val = n+1 := rfl

@[simp] lemma ee (i j : PNat) : e i j = if j = i then 1 else 0 := by
  change (Pi.single i (1 : ℝ) : PNat → ℝ) j = _
  by_cases h : j = i
  · subst j; simp
  · rw [if_neg h]
    exact @Pi.single_eq_of_ne PNat (fun _ => ℝ) _ _ i j h 1

lemma zz1 (c : ℝ) (i : PNat) : c • e i = lp.single 1 i c := by
  ext j
  simp only [lp.coeFn_smul, Pi.smul_apply, ee, lp.coeFn_single]
  by_cases h : j = i <;> simp [h]

lemma zz2 (a : EllOne) (i : PNat) : ‖a - a i • e i‖ = ‖a‖ - ‖a i‖ := by
  have hp : 0 < (1 : ENNReal).toReal := by simp
  simpa [zz1] using lp.norm_compl_sum_single hp a {i}

lemma zz3 (a : EllOne) (i : PNat) (t : ℝ) (h : a i = 0) :
    ‖a + t • e i‖ = ‖a‖ + ‖t‖ := by
  have hh : (a + t • e i) i = t := by change a i + t * e i i = t; simp [h]
  have hr := zz2 (a + t • e i) i
  rw [hh, add_sub_cancel_right] at hr
  linarith

lemma zz4 (i : PNat) : ‖e i‖ = 1 := by
  simpa using zz3 (0 : EllOne) i 1 (by simp)

lemma zz5 (i : PNat) : ((2 * i + 1 : PNat) : ℕ) = 2 * (i : ℕ) + 1 := by norm_cast
lemma zz6 (i : PNat) : ((2 * i + 2 : PNat) : ℕ) = 2 * (i : ℕ) + 2 := by norm_cast

lemma zz7 (i : PNat) : 2 * i + 1 ≠ i := by
  intro h
  have hh := congrArg PNat.val h
  rw [zz5] at hh
  omega

lemma zz8 (i : PNat) : 2 * i + 2 ≠ i := by
  intro h
  have hh := congrArg PNat.val h
  rw [zz6] at hh
  omega

noncomputable def pu (i : PNat) : EllOne →ₗ[ℝ] EllOne where
  toFun a := a - a i • x i
  map_add' a b := by
    change a + b - (a i + b i) • x i = (a - a i • x i) + (b - b i • x i)
    rw [add_smul]; abel
  map_smul' c a := by
    change c • a - (c • a i) • x i = c • (a - a i • x i)
    rw [smul_sub, smul_smul]; rfl

lemma zz9 (i : PNat) (a : EllOne) : pu i a = a - a i • x i := rfl

lemma zz10 (i : PNat) (a : EllOne) : pu i a =
    a - a i • e i + (a i / 2) • e (2 * i + 1) + (a i / 2) • e (2 * i + 2) := by
  rw [zz9, x, smul_sub, smul_smul, smul_add, show a i * (1 / 2 : ℝ) = a i / 2 by ring]
  abel

lemma zz11 (i : PNat) (a : EllOne) : ‖pu i a‖ ≤ ‖a‖ := by
  rw [zz10]
  calc
    _ ≤ ‖a - a i • e i‖ + ‖(a i / 2) • e (2 * i + 1)‖ + ‖(a i / 2) • e (2 * i + 2)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = _ := by simp [zz2, norm_smul, zz4, Real.norm_eq_abs]; ring

lemma zz12 (i : PNat) (a : EllOne) (h₁ : a (2 * i + 1) = 0)
    (h₂ : a (2 * i + 2) = 0) : ‖pu i a‖ = ‖a‖ := by
  have g₁ : (a - a i • e i) (2 * i + 1) = 0 := by
    change a _ - a i * e i _ = 0
    simp [h₁, zz7]
  have g₂ : (a - a i • e i + (a i / 2) • e (2 * i + 1)) (2 * i + 2) = 0 := by
    change a _ - a i * e i _ + (a i / 2) * e (2 * i + 1) _ = 0
    simp [h₂, zz8]
  rw [zz10, zz3 _ _ _ g₂, zz3 _ _ _ g₁, zz2]
  simp [Real.norm_eq_abs]
  ring

lemma zz13 (i j : PNat) (h₀ : j ≠ i) (h₁ : j ≠ 2*i+1) (h₂ : j ≠ 2*i+2) (a : EllOne) :
    pu i a j = a j := by
  rw [zz10]
  change a j - a i * e i j + a i / 2 * e (2*i+1) j + a i / 2 * e (2*i+2) j = a j
  simp [h₀, h₁, h₂]

lemma zz14 (i : PNat) : x i i = 1 := by
  change e i i - (1/2:ℝ) * (e (2*i+1) i + e (2*i+2) i) = 1
  simp [(zz7 i).symm, (zz8 i).symm]

lemma zz15 (i j : PNat) (h : i.val < j.val) : pu i (x j) = x j := by
  have h₀ : i ≠ j := fun he => by rw [he] at h; exact (lt_irrefl _) h
  have h₁ : i ≠ 2*j+1 := fun he => by rw [he, zz5] at h; omega
  have h₂ : i ≠ 2*j+2 := fun he => by rw [he, zz6] at h; omega
  have hz : x j i = 0 := by
    change e j i - (1/2:ℝ) * (e (2*j+1) i + e (2*j+2) i) = 0
    simp [h₀, h₁, h₂]
  simp [zz9, hz]

noncomputable def M : ℕ → EllOne →ₗ[ℝ] EllOne
  | 0 => LinearMap.id
  | n+1 => (pu (ix n)).comp (M n)

lemma zz16 (n : ℕ) (a : EllOne) : M (n+1) a = pu (ix n) (M n a) := rfl

lemma zz17 (n : ℕ) (a : EllOne) : ‖M n a‖ ≤ ‖a‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (zz11 _ _).trans ih

lemma zz18 (n k : ℕ) : M n (x (ix k)) = if k < n then 0 else x (ix k) := by
  induction n with
  | zero => simp [M]
  | succ n ih =>
    rw [zz16, ih]
    rcases lt_trichotomy k n with h | rfl | h
    · simp [h, h.trans (Nat.lt_succ_self n)]
    · simp [zz9, zz14]
    · rw [if_neg (by omega), if_neg (by omega)]
      apply zz15
      simp [h]

lemma zz19 (a : EllOne) (ha : a ∈ Submodule.span ℝ (Set.range x)) :
    ∃ n : ℕ, ∀ m ≥ n, M m a = 0 := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨i, rfl⟩ := h
    obtain ⟨k, rfl⟩ := ix.surjective i
    exact ⟨k+1, fun m hm => by rw [zz18, if_pos (by omega)]⟩
  | zero => exact ⟨0, fun m _ => map_zero (M m)⟩
  | add a b ha hb ia ib =>
    obtain ⟨n, hn⟩ := ia
    obtain ⟨k, hk⟩ := ib
    exact ⟨max n k, fun m hm => by rw [map_add, hn m (le_max_left .. |>.trans hm), hk m (le_max_right .. |>.trans hm), add_zero]⟩
  | smul c a ha ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, fun m hm => by rw [map_smul, hn m hm, smul_zero]⟩

lemma zz20 (a : EllOne) (n N : ℕ) (h : ∀ j : PNat, N < j.val → a j = 0) :
    ∀ j : PNat, max N (2*n+2) < j.val → M n a j = 0 := by
  induction n with
  | zero => exact fun j hj => h j (by omega)
  | succ n ih =>
    intro j hj
    rw [zz16, zz13]
    · exact ih j (by omega)
    · intro he; rw [he, ix_val] at hj; omega
    · intro he; rw [he, zz5, ix_val] at hj; omega
    · intro he; rw [he, zz6, ix_val] at hj; omega

lemma zz21 (a : EllOne) (n N : ℕ) (hn : N ≤ n)
    (ha : ∀ j : PNat, N < j.val → a j = 0) : ‖M (n+1) a‖ = ‖M n a‖ := by
  rw [zz16]
  apply zz12
  · apply zz20 a n N ha
    rw [zz5, ix_val]; omega
  · apply zz20 a n N ha
    rw [zz6, ix_val]; omega

lemma zz22 (a : EllOne) (n m : ℕ) (hnm : n ≤ m)
    (ha : ∀ j : PNat, n < j.val → a j = 0) : ‖M m a‖ = ‖M n a‖ := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [zz21 a m n hm ha, ih]

lemma zz23 (i : PNat) : x i ∈ U₀ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))

lemma zz24 (n : ℕ) (a : EllOne) : a - M n a ∈ U₀ := by
  induction n with
  | zero => change a - a ∈ U₀; simp
  | succ n ih =>
    rw [zz16, zz9, sub_sub_eq_add_sub, add_sub_right_comm]
    exact U₀.add_mem ih (U₀.smul_mem _ (zz23 _))

noncomputable def ma (a : EllOne) : ℕ → ℝ := (fun i : PNat => ‖a i‖) ∘ ix
lemma zz25 (a : EllOne) (n : ℕ) : 0 ≤ ma a n := norm_nonneg _
lemma zz26 (a : EllOne) : HasSum (ma a) ‖a‖ := by
  unfold ma
  apply ix.hasSum_iff.mpr
  have h : 0 < (1 : ENNReal).toReal := by simp
  simpa only [ENNReal.toReal_one, Real.rpow_one] using lp.hasSum_norm h a

noncomputable def ta (a : EllOne) (n : ℕ) : ℝ := ∑' k : ℕ, ma a (k+n)
lemma zz27 (a : EllOne) (n : ℕ) : Summable (fun k : ℕ => ma a (k+n)) :=
  (summable_nat_add_iff n).mpr (zz26 a).summable
lemma zz28 (a : EllOne) (n : ℕ) : (∑ k ∈ Finset.range n, ma a k) + ta a n = ‖a‖ := by
  rw [ta, (zz26 a).summable.sum_add_tsum_nat_add, (zz26 a).tsum_eq]
lemma zz29 (a : EllOne) : ta a 0 = ‖a‖ := by simpa using zz28 a 0
lemma zz30 (a : EllOne) (n : ℕ) : ta a n = ma a n + ta a (n+1) := by
  have h := zz28 a n
  have h' := zz28 a (n+1)
  rw [Finset.sum_range_succ] at h'
  linarith
lemma zz31 (a : EllOne) (n : ℕ) : 0 ≤ ta a n := tsum_nonneg (fun k => zz25 a (k+n))
lemma zz32 (a : EllOne) : Antitone (ta a) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [zz30 a n]
  exact le_add_of_nonneg_left (zz25 _ _)
lemma zz33 (a : EllOne) (n : ℕ) : ta a n ≤ ‖a‖ := (zz32 a (Nat.zero_le n)).trans_eq (zz29 a)
lemma zz34 (a : EllOne) : Tendsto (ta a) atTop (𝓝 0) := by
  rw [show ta a = fun n => ‖a‖ - ∑ k ∈ Finset.range n, ma a k from funext fun n => by linarith [zz28 a n]]
  simpa only [sub_self] using (tendsto_const_nhds (x := ‖a‖)).sub ((zz26 a).tendsto_sum_nat)
lemma zz35 (a b : EllOne) (n : ℕ) : |ma a n - ma b n| ≤ ma (a-b) n :=
  abs_norm_sub_norm_le _ _
lemma zz36 (a b : EllOne) (n : ℕ) : |ta a n - ta b n| ≤ ‖a-b‖ := by
  rw [ta, ta, ← (zz27 a n).tsum_sub (zz27 b n)]
  have h : Summable (fun k : ℕ => ‖ma a (k+n) - ma b (k+n)‖) :=
    (zz27 (a-b) n).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact zz35 a b (k+n))
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm h).trans <| (h.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact zz35 a b (k+n)) (zz27 (a-b) n)).trans (zz33 (a-b) n)

noncomputable def tr (a : EllOne) (n : ℕ) : EllOne :=
  ∑ i ∈ (Finset.range n).map ix.toEmbedding, lp.single 1 i (a i)
lemma zz37 (a : EllOne) (n : ℕ) (i : PNat) (hi : n < i.val) : tr a n i = 0 := by
  rw [tr, lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
  have hk' := Finset.mem_range.mp hk
  have hn : i ≠ ix k := by intro h; rw [h, ix_val] at hi; omega
  simp only [lp.coeFn_single]
  exact @Pi.single_eq_of_ne PNat (fun _ => ℝ) _ _ (ix k) i hn _
lemma zz38 (a : EllOne) (n : ℕ) : ‖a - tr a n‖ = ta a n := by
  have h : 0 < (1 : ENNReal).toReal := by simp
  have hh := lp.norm_compl_sum_single h a ((Finset.range n).map ix.toEmbedding)
  simp only [ENNReal.toReal_one, Real.rpow_one] at hh
  rw [tr, hh]
  simp only [Finset.sum_map, Equiv.coe_toEmbedding]
  change ‖a‖ - ∑ k ∈ Finset.range n, ma a k = ta a n
  linarith [zz28 a n]

noncomputable def dl (a : EllOne) : ℝ := Metric.infDist a (U₀ : Set EllOne)
lemma zz39 : IsClosed (U₀ : Set EllOne) := isClosed_closure
lemma zz40 (a : EllOne) : 0 ≤ dl a := Metric.infDist_nonneg
lemma zz41 (a : EllOne) : dl a ≤ ‖a‖ := by
  simpa only [dl, dist_eq_norm, sub_zero] using Metric.infDist_le_dist_of_mem (x := a) (U₀.zero_mem)
lemma zz42 (a : EllOne) : dl a = 0 ↔ a ∈ U₀ :=
  (zz39.mem_iff_infDist_zero ⟨0, U₀.zero_mem⟩).symm
lemma zz43 (a b : EllOne) : |dl a - dl b| ≤ ‖a-b‖ := by
  have h : dl a ≤ dl b + dist a b := Metric.infDist_le_infDist_add_dist
  have h' : dl b ≤ dl a + dist b a := Metric.infDist_le_infDist_add_dist
  rw [dist_comm b a] at h'
  rw [abs_le, ← dist_eq_norm]
  constructor <;> linarith

lemma zz44 (a : EllOne) (n : ℕ) : ‖M n a‖ ≤ dl a + 2 * ta a n := by
  let z := tr a n
  have hc : ∀ u ∈ U₀, ‖M n z‖ ≤ dist z u := by
    have hc₁ : IsClosed {u : EllOne | ‖M n z‖ ≤ dist z u} := isClosed_le continuous_const (continuous_const.dist continuous_id)
    apply closure_minimal _ hc₁
    intro v hv
    obtain ⟨k, hk⟩ := zz19 v hv
    change ‖M n z‖ ≤ dist z v
    rw [← zz22 z n (max n k) (le_max_left n k) (zz37 a n), dist_eq_norm]
    simpa [map_sub, hk (max n k) (le_max_right n k)] using zz17 (max n k) (z-v)
  have hh : ‖M n a‖ - 2 * ta a n ≤ dl a := by
    apply (Metric.le_infDist ⟨0, U₀.zero_mem⟩).mpr
    intro u hu
    have ht : ‖a - z‖ = ta a n := zz38 _ _
    have hb := norm_add_le (M n (a-z)) (M n z)
    rw [← map_add, sub_add_cancel] at hb
    have hma := zz17 n (a-z)
    have hd := dist_triangle z a u
    rw [dist_comm z a, dist_eq_norm a z, ht] at hd
    linarith [hc u hu]
  linarith

lemma zz45 (a b : ℝ) : |max a 0 - max b 0| ≤ |a-b| := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm (max a 0), abs_sub_comm a]
    exact this b a (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max_right 0 h)), abs_of_nonneg (sub_nonneg.mpr h)]
  rcases le_total 0 b with hb | hb
  · rw [max_eq_left hb, max_eq_left (hb.trans h)]
  · rw [max_eq_right hb]
    by_cases ha : 0 ≤ a
    · rw [max_eq_left ha]; linarith
    · rw [max_eq_right (le_of_not_ge ha)]; linarith

noncomputable def ct (t : ℝ) := (max (1-t) 0)^2

lemma zz46 : Antitone ct := by
  intro a b h
  have h₁ : max (1-b) 0 ≤ max (1-a) 0 := max_le_max_right _ (by linarith)
  unfold ct
  exact pow_le_pow_left₀ (le_max_right _ _) h₁ 2

lemma zz47 (a : ℝ) (ha : 1 ≤ a) : ct a = 0 := by
  simp [ct, max_eq_right (show 1-a ≤ 0 by linarith)]

lemma zz48 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |ct a-ct b| ≤ 2*|a-b| := by
  let u := max (1-a) 0
  let v := max (1-b) 0
  have hu : 0 ≤ u := le_max_right _ _
  have hv : 0 ≤ v := le_max_right _ _
  have hu' : u ≤ 1 := max_le (by linarith) zero_le_one
  have hv' : v ≤ 1 := max_le (by linarith) zero_le_one
  change |u^2-v^2| ≤ _
  rw [show u^2-v^2 = (u-v)*(u+v) by ring, abs_mul, abs_of_nonneg (add_nonneg hu hv)]
  have huv : |u-v| ≤ |a-b| := by
    have hh := zz45 (1-a) (1-b)
    convert hh using 1
    rw [show 1-a-(1-b) = b-a by ring, abs_sub_comm]
  calc
    _ ≤ |a-b| * (u+v) := mul_le_mul_of_nonneg_right huv (add_nonneg hu hv)
    _ ≤ |a-b| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = _ := by ring

noncomputable def zz68 (u w : ℝ) := u^2 - (max (u-w) 0)^2

lemma zz49 (w u v : ℝ) (hw : 0 ≤ w) (hu : 0 ≤ u) (huv : u ≤ v) :
    0 ≤ zz68 v w - zz68 u w ∧ zz68 v w - zz68 u w ≤ 2*w*(v-u) := by
  unfold zz68
  by_cases h₁ : w ≤ u
  · rw [max_eq_left (sub_nonneg.mpr (h₁.trans huv)), max_eq_left (sub_nonneg.mpr h₁)]
    constructor
    · nlinarith [mul_nonneg hw (sub_nonneg.mpr huv)]
    · ring_nf; exact le_rfl
  · have huw : u ≤ w := le_of_not_ge h₁
    rw [max_eq_right (sub_nonpos.mpr huw)]
    by_cases h₂ : w ≤ v
    · rw [max_eq_left (sub_nonneg.mpr h₂)]
      constructor
      · nlinarith [mul_nonneg hw (sub_nonneg.mpr h₂), mul_nonneg (sub_nonneg.mpr huw) (add_nonneg hw hu)]
      · nlinarith [sq_nonneg (w-u)]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h₂))]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ v+u by linarith)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ 2*w-v-u by linarith)]

lemma zz50 (w u v : ℝ) (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |zz68 u w - zz68 v w| ≤ 2*w*|u-v| := by
  wlog h : v ≤ u generalizing u v
  · rw [abs_sub_comm (zz68 u w), abs_sub_comm u]
    exact this v u hv hu (le_of_not_ge h)
  obtain ⟨hh, hh'⟩ := zz49 w v u hw hv h
  rw [abs_of_nonneg hh, abs_of_nonneg (sub_nonneg.mpr h)]
  exact hh'

lemma zz51 (b w : ℝ) (hw : 0 ≤ w) : ct b - ct (b+w) = zz68 (max (1-b) 0) w := by
  have h : max (1-(b+w)) 0 = max (max (1-b) 0-w) 0 := by
    by_cases hb : 0 ≤ 1-b
    · rw [max_eq_left hb, show 1-(b+w) = 1-b-w by ring]
    · rw [max_eq_right (le_of_not_ge hb), max_eq_right (show (0:ℝ)-w ≤ 0 by linarith), max_eq_right (show 1-(b+w) ≤ 0 by linarith)]
  simp only [ct, zz68, h]

lemma zz52 (b d u v : ℝ) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |(ct b-ct (b+u))-(ct d-ct (d+v))| ≤ 2*|u-v| + 2*v*|b-d| := by
  calc
    _ ≤ |(ct b-ct (b+u))-(ct b-ct (b+v))| + |(ct b-ct (b+v))-(ct d-ct (d+v))| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (by
      rw [show ct b-ct (b+u)-(ct b-ct (b+v)) = ct (b+v)-ct (b+u) by ring]
      have h := zz48 (b+v) (b+u) (by positivity) (by positivity)
      rw [show b+v-(b+u) = v-u by ring, abs_sub_comm v u] at h
      exact h) (by
      rw [zz51 b v hv, zz51 d v hv]
      refine (zz50 v _ _ hv (le_max_right _ _) (le_max_right _ _)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [show 1-b-(1-d) = d-b by ring, abs_sub_comm d b] using zz45 (1-b) (1-d))

lemma zz53 (A B p q s D : ℝ) (hs : 0 < s) (hp : s ≤ p) (hq : s ≤ q)
    (hB : 0 ≤ B) (hD : |p-q| ≤ D) :
    |A/p-B/q| ≤ |A-B|/s + (D/s)*(B/s) := by
  have hp' := hs.trans_le hp
  have hq' := hs.trans_le hq
  have hD' := (abs_nonneg _).trans hD
  rw [show A/p-B/q = (A-B)/p + ((q-p)/p)*(B/q) by field_simp <;> ring]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_div, abs_of_pos hp', abs_of_pos hq', abs_of_nonneg hB, abs_sub_comm q p]
  apply add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hs hp)
  apply mul_le_mul
  · exact (div_le_div_of_nonneg_right hD hp'.le).trans (div_le_div_of_nonneg_left hD' hs hp)
  · exact div_le_div_of_nonneg_left hB hs hq
  · positivity
  · positivity

noncomputable def qt (a : EllOne) (n : ℕ) : ℝ := ct (ta a n / dl a)
noncomputable def wt (a : EllOne) (n : ℕ) : ℝ := qt a (n+1) - qt a n
lemma zz54 (a : EllOne) (ha : 0 < dl a) (n : ℕ) (h : dl a ≤ ta a n) :
    qt a n = 0 := zz47 _ ((le_div_iff₀ ha).mpr (by simpa using h))
lemma zz55 (a : EllOne) (ha : 0 < dl a) : qt a 0 = 0 :=
  zz54 a ha 0 ((zz41 a).trans_eq (zz29 a).symm)
lemma zz56 (a : EllOne) (ha : 0 < dl a) (n : ℕ) (h : dl a ≤ ta a (n+1)) :
    wt a n = 0 := by
  rw [wt, zz54 a ha _ h, zz54 a ha _ (h.trans (zz32 a (Nat.le_succ n))), sub_self]
lemma zz57 (a : EllOne) (n : ℕ) : 0 ≤ wt a n :=
  sub_nonneg.mpr (zz46 (div_le_div_of_nonneg_right (zz32 a (Nat.le_succ n)) (zz40 a)))
lemma zz58 (a : EllOne) (ha : 0 < dl a) : HasSum (wt a) 1 := by
  have hh (n : ℕ) : (∑ k ∈ Finset.range n, wt a k) = qt a n := by
    induction n with
    | zero => simp [zz55 a ha]
    | succ n ih => rw [Finset.sum_range_succ, ih, wt, add_sub_cancel]
  apply (hasSum_iff_tendsto_nat_of_nonneg (zz57 a) 1).mpr
  simp_rw [hh]
  have hc : Continuous ct := by unfold ct; fun_prop
  have ht : Tendsto (fun n => ta a n / dl a) atTop (𝓝 0) := by simpa using (zz34 a).div_const (dl a)
  change Tendsto (ct ∘ (fun n => ta a n / dl a)) atTop (𝓝 1)
  have h0 : ct 0 = 1 := by norm_num [ct]
  rw [← h0]
  exact (hc.continuousAt (x := 0)).tendsto.comp ht

lemma zz59 (a b : EllOne) (ha : 0 < dl a) (hb : 0 < dl b) :
    Summable (fun n => |wt a n - wt b n|) := by
  simpa only [Real.norm_eq_abs] using (((zz58 a ha).summable.sub (zz58 b hb).summable).norm)

lemma zz60 (a b : EllOne) (h : ‖a-b‖ < min (dl a) (dl b)) :
    dl a ≤ 2*min (dl a) (dl b) ∧ dl b ≤ 2*min (dl a) (dl b) := by
  have hdd := abs_le.mp (zz43 a b)
  rcases le_total (dl a) (dl b) with hh | hh
  · rw [min_eq_left hh] at h ⊢
    constructor <;> linarith [zz40 a]
  · rw [min_eq_right hh] at h ⊢
    constructor <;> linarith [zz40 b]

set_option maxHeartbeats 2000000 in
lemma zz61 (a b : EllOne) (hclose : ‖a-b‖ < min (dl a) (dl b)) :
    (∑' n, |wt a n - wt b n|) ≤ 40 * (‖a-b‖ / min (dl a) (dl b)) := by
  classical
  let D := ‖a-b‖
  let s := min (dl a) (dl b)
  let rho := D/s
  have hD : 0 ≤ D := norm_nonneg _
  have hs : 0 < s := hD.trans_lt hclose
  have hsa : s ≤ dl a := min_le_left _ _
  have hsb : s ≤ dl b := min_le_right _ _
  have ha := hs.trans_le hsa
  have hb := hs.trans_le hsb
  have hrho : 0 ≤ rho := div_nonneg hD hs.le
  have hdd : |dl a - dl b| ≤ D := zz43 a b
  obtain ⟨hda,hdb⟩ := zz60 a b hclose
  have hex : ∃ n : ℕ, ta a (n+1) ≤ dl a ∨ ta b (n+1) ≤ dl b := by
    obtain ⟨n, hn⟩ := (Filter.Tendsto.eventually_lt_const ha (zz34 a)).exists
    exact ⟨n, Or.inl ((zz32 a (Nat.le_succ n)).trans hn.le)⟩
  let N := Nat.find hex
  have htN : ta a (N+1) ≤ dl a ∨ ta b (N+1) ≤ dl b := Nat.find_spec hex
  have hsmall (n : ℕ) (hn : N+1 ≤ n) : ta a n ≤ 3*s ∧ ta b n ≤ 3*s := by
    have h := abs_le.mp (zz36 a b n)
    rcases htN with ht | ht
    · have ht' := (zz32 a hn).trans ht
      constructor <;> linarith
    · have ht' := (zz32 b hn).trans ht
      constructor <;> linarith
  have hnormed (n : ℕ) (hn : N+1 ≤ n) : |ta a n / dl a-ta b n / dl b| ≤ 4*rho := by
    have h := zz53 (ta a n) (ta b n) _ _ s D hs hsa hsb (zz31 b n) hdd
    have h₁ : |ta a n-ta b n| / s ≤ rho := div_le_div_of_nonneg_right (zz36 a b n) hs.le
    have h₂ : ta b n / s ≤ 3 := (div_le_iff₀ hs).mpr (by linarith [(hsmall n hn).2])
    have h₃ := mul_le_mul_of_nonneg_left h₂ hrho
    linarith
  have hoff (n : ℕ) (hn : n < N) : wt a n = 0 ∧ wt b n = 0 := by
    have h := not_or.mp (Nat.find_min hex hn)
    exact ⟨zz56 a ha n (le_of_not_ge h.1), zz56 b hb n (le_of_not_ge h.2)⟩
  have hNzero : qt a N = 0 ∧ qt b N = 0 := by
    by_cases hn : N = 0
    · rw [hn]; exact ⟨zz55 a ha, zz55 b hb⟩
    · have h := not_or.mp (Nat.find_min hex (m := N-1) (by omega))
      rw [show N-1+1 = N by omega] at h
      exact ⟨zz54 a ha _ (le_of_not_ge h.1), zz54 b hb _ (le_of_not_ge h.2)⟩
  have hfirst : |wt a N - wt b N| ≤ 8*rho := by
    rw [wt, wt, hNzero.1, hNzero.2, sub_zero, sub_zero]
    have h := zz48 (ta a (N+1)/dl a) (ta b (N+1)/dl b)
      (div_nonneg (zz31 a _) ha.le) (div_nonneg (zz31 b _) hb.le)
    exact h.trans (by linarith [hnormed (N+1) le_rfl])
  have hrest (n : ℕ) (hn : N+1 ≤ n) :
      |wt a n - wt b n| ≤ (2/s)*ma (a-b) n + (10*rho/s)*ma b n := by
    have hh := zz52 (ta a (n+1)/dl a) (ta b (n+1)/dl b)
      (ma a n/dl a) (ma b n/dl b) (div_nonneg (zz31 a _) ha.le)
      (div_nonneg (zz25 a n) ha.le) (div_nonneg (zz25 b n) hb.le)
    have hwa : ct (ta a (n+1)/dl a)-ct (ta a (n+1)/dl a+ma a n/dl a) = wt a n := by
      rw [← add_div, add_comm (ta a (n+1)), ← zz30]
      rfl
    have hwb : ct (ta b (n+1)/dl b)-ct (ta b (n+1)/dl b+ma b n/dl b) = wt b n := by
      rw [← add_div, add_comm (ta b (n+1)), ← zz30]
      rfl
    rw [hwa, hwb] at hh
    have h₁ := zz53 (ma a n) (ma b n) _ _ s D hs hsa hsb (zz25 b n) hdd
    have h₂ := div_le_div_of_nonneg_right (zz35 a b n) hs.le
    have h₃ := div_le_div_of_nonneg_left (zz25 b n) hs hsb
    have h₄ := mul_le_mul (show 2*(ma b n/dl b) ≤ 2*(ma b n/s) by linarith)
      (hnormed (n+1) (by omega)) (abs_nonneg _) (mul_nonneg (by norm_num) (div_nonneg (zz25 b n) hs.le))
    have h₅ : (2/s)*ma (a-b) n + (10*rho/s)*ma b n =
        2*(ma (a-b) n/s) + 2*(rho*(ma b n/s)) + (2*(ma b n/s))*(4*rho) := by ring
    rw [h₅]
    linarith
  let F := fun n => |wt a n - wt b n|
  have hF : Summable F := zz59 a b ha hb
  have hFs : Summable (fun k : ℕ => F (k+(N+1))) := (summable_nat_add_iff (N+1)).mpr hF
  have hsum := hF.sum_add_tsum_nat_add (N+1)
  have hvanish : ∑ n ∈ Finset.range N, F n = 0 := Finset.sum_eq_zero (fun n hn => by
    obtain ⟨h₁,h₂⟩ := hoff n (Finset.mem_range.mp hn)
    simp [F,h₁,h₂])
  rw [Finset.sum_range_succ, hvanish, zero_add] at hsum
  have hconst : (∑' k : ℕ, F (k+(N+1))) ≤ (2/s)*ta (a-b) (N+1) + (10*rho/s)*ta b (N+1) := by
    have hh := hFs.tsum_le_tsum (fun k => hrest (k+(N+1)) (by omega))
      (((zz27 (a-b) (N+1)).mul_left (2/s)).add ((zz27 b (N+1)).mul_left (10*rho/s)))
    rw [Summable.tsum_add ((zz27 (a-b) (N+1)).mul_left (2/s))
      ((zz27 b (N+1)).mul_left (10*rho/s)), tsum_mul_left, tsum_mul_left] at hh
    exact hh
  have h1 := mul_le_mul_of_nonneg_left (zz33 (a-b) (N+1)) (show 0 ≤ 2/s by positivity)
  have h2 := mul_le_mul_of_nonneg_left ((hsmall (N+1) le_rfl).2) (show 0 ≤ 10*rho/s by positivity)
  have h3 : (2/s)*D = 2*rho := by dsimp [rho]; ring
  have h4 : (10*rho/s)*(3*s) = 30*rho := by field_simp <;> ring
  change (∑' n, F n) ≤ _
  rw [← hsum]
  change F N ≤ 8*rho at hfirst
  linarith

lemma zz62 {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E} {g : ℕ → ℝ}
    (hg : Summable g) (h : ∀ n, ‖f n‖ ≤ g n) : ‖∑' n, f n‖ ≤ ∑' n, g n := by
  have hh := hg.of_nonneg_of_le (fun n => norm_nonneg (f n)) h
  exact (norm_tsum_le_tsum_norm hh).trans (hh.tsum_le_tsum h hg)

noncomputable def re (a : EllOne) : EllOne :=
  if 0 < dl a then ∑' n, wt a n • M (n+1) a else 0

lemma zz63 (a : EllOne) (ha : 0 < dl a) : Summable (fun n => wt a n • M (n+1) a) := by
  apply Summable.of_norm
  apply ((zz58 a ha).summable.mul_left ‖a‖).of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zz57 a n), mul_comm ‖a‖]
  exact mul_le_mul_of_nonneg_left (zz17 _ _) (zz57 _ _)

lemma zz64 (a : EllOne) : ‖re a‖ ≤ 3*dl a := by
  by_cases ha : 0 < dl a
  · rw [re, if_pos ha]
    refine (zz62 ((zz58 a ha).summable.mul_left (3*dl a)) (fun n => ?_)).trans_eq ?_
    · by_cases hw : wt a n = 0
      · simp [hw]
      · have hh : ta a (n+1) < dl a := lt_of_not_ge fun h => hw (zz56 a ha n h)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zz57 a n), mul_comm (3*dl a)]
        exact mul_le_mul_of_nonneg_left ((zz44 a (n+1)).trans (by linarith)) (zz57 _ _)
    · rw [tsum_mul_left, (zz58 a ha).tsum_eq, mul_one]
  · rw [re, if_neg ha, norm_zero]
    linarith [zz40 a]

set_option maxHeartbeats 1000000 in
lemma zz65 (a b : EllOne) (hclose : ‖a-b‖ < min (dl a) (dl b)) :
    ‖re a - re b‖ ≤ 321*‖a-b‖ := by
  let D := ‖a-b‖
  let s := min (dl a) (dl b)
  have hD : 0 ≤ D := norm_nonneg _
  have hs : 0 < s := hD.trans_lt hclose
  have ha : 0 < dl a := hs.trans_le (min_le_left _ _)
  have hb : 0 < dl b := hs.trans_le (min_le_right _ _)
  obtain ⟨hda,hdb⟩ := zz60 a b hclose
  have hw := zz59 a b ha hb
  rw [re, re, if_pos ha, if_pos hb, ← (zz63 a ha).tsum_sub (zz63 b hb)]
  have hpt (n : ℕ) : ‖wt a n • M (n+1) a - wt b n • M (n+1) b‖ ≤
      D*wt a n + (8*s)*|wt a n - wt b n| := by
    rw [show wt a n • M (n+1) a - wt b n • M (n+1) b =
        wt a n • M (n+1) (a-b) + (wt a n - wt b n) • M (n+1) b by
      rw [map_sub, smul_sub, sub_smul]; abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zz57 _ _), mul_comm D]
      exact mul_le_mul_of_nonneg_left (zz17 _ _) (zz57 _ _)
    · by_cases h : wt a n - wt b n = 0
      · simp [h]
      · have hit : ta b (n+1) ≤ 3*s := by
          by_cases hn : wt b n = 0
          · have hn' : wt a n ≠ 0 := by intro he; apply h; simp [he,hn]
            have haa : ta a (n+1) < dl a := lt_of_not_ge (fun hh => hn' (zz56 a ha n hh))
            have he := (abs_le.mp (zz36 a b (n+1))).1
            linarith
          · have hh : ta b (n+1) < dl b := lt_of_not_ge (fun hh => hn (zz56 b hb n hh))
            linarith
        rw [norm_smul, Real.norm_eq_abs, mul_comm (8*s)]
        exact mul_le_mul_of_nonneg_left ((zz44 b (n+1)).trans (by linarith)) (abs_nonneg _)
  refine (zz62 (((zz58 a ha).summable.mul_left D).add (hw.mul_left (8*s))) hpt).trans ?_
  rw [Summable.tsum_add ((zz58 a ha).summable.mul_left D) (hw.mul_left (8*s)),
    tsum_mul_left, tsum_mul_left, (zz58 a ha).tsum_eq, mul_one]
  have hl := mul_le_mul_of_nonneg_left (zz61 a b hclose) (show 0 ≤ 8*s by positivity)
  have hh : (8*s)*(40*(D/s)) = 320*D := by field_simp <;> ring
  change (8*s) * (∑' n, |wt a n - wt b n|) ≤ (8*s)*(40*(D/s)) at hl
  rw [hh] at hl
  linarith

lemma zz66 (a b : EllOne) : ‖re a - re b‖ ≤ 321*‖a-b‖ := by
  by_cases h : ‖a-b‖ < min (dl a) (dl b)
  · exact zz65 a b h
  have hmin := le_of_not_gt h
  have hdiff := abs_le.mp (zz43 a b)
  have h₁ := zz64 a
  have h₂ := zz64 b
  refine (norm_sub_le _ _).trans ?_
  rcases le_total (dl a) (dl b) with hh | hh
  · rw [min_eq_left hh] at hmin
    linarith [norm_nonneg (a-b)]
  · rw [min_eq_right hh] at hmin
    linarith [norm_nonneg (a-b)]

lemma zz67 (a : EllOne) : a - re a ∈ U₀ := by
  by_cases ha : 0 < dl a
  · have hs := (zz58 a ha).summable
    have hconst : (∑' n, wt a n • a) = a := by rw [hs.tsum_smul_const, (zz58 a ha).tsum_eq, one_smul]
    have hh := (hs.smul_const a).sub (zz63 a ha)
    have he : (∑' n, (wt a n • a - wt a n • M (n+1) a)) = a - re a := by
      rw [(hs.smul_const a).tsum_sub (zz63 a ha), hconst, re, if_pos ha]
    rw [← he]
    apply zz39.mem_of_tendsto hh.hasSum.tendsto_sum_nat
    exact Filter.Eventually.of_forall (fun n => U₀.sum_mem (fun k hk => by
      rw [← smul_sub]
      exact U₀.smul_mem _ (zz24 _ _)))
  · rw [re, if_neg ha, sub_zero]
    exact (zz42 a).mp (le_antisymm (le_of_not_gt ha) (zz40 a))



theorem OMA.solution : type_of% @OMA.S_mo_145404.main := by
  let r : EllOne → U₀ := fun a => ⟨a-re a, zz67 a⟩
  refine ⟨322, r, lipschitzWith_iff_dist_le_mul.mpr ?_, ?_⟩
  · intro a b
    change dist (a-re a) (b-re b) ≤ (322 : NNReal).val * dist a b
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_comm]
    have hh := zz66 a b
    have he := norm_sub_le (a-b) (re a-re b)
    norm_num at *
    linarith
  · intro u
    apply Subtype.ext
    change (u : EllOne) - re u = u
    rw [re, if_neg, sub_zero]
    rw [(zz42 _).mpr u.property]
    exact lt_irrefl _
