import OMAStatements.S_mo_483107

/-!
# Everywhere differentiable strictly contracting eikonal functions

Nate River asked whether every Euclidean space of dimension at least two admits a real-valued,
everywhere differentiable function with gradient of norm one almost everywhere that strictly
contracts every pair of distinct points. We construct such a function in every dimension in question.

The winning-tactic method for pointwise convergence of gradients and the eikonal construction
are due to Robert Deville and Étienne Matheron, *Infinite games, Banach space geometry and the
Eikonal equation*, Proc. London Math. Soc. 95 (2007), 49–68, especially Theorem 4.2.
Here we give a finite-dimensional construction with smooth localized sine waves, a quantized
gradient approximation and an integrated energy estimate. We freeze larger and larger finite
families of rational coordinate hyperplanes. Every nondegenerate segment crosses one where the
limiting gradient has norm strictly below one. Equality in that segment's Lipschitz inequality
would force a unit directional derivative there.

Source: https://mathoverflow.net/questions/483107
Prior construction: https://doi.org/10.1112/plms/pdm005
Statement registration: @chalu72
Credit: @jh005479-sudo
-/

/-! A quantitative exposed cap containing a point at prescribed distance from a convex core. -/

section
open Set Metric
open scoped InnerProductSpace

namespace StrictEikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A quantitative cap cut. The explicit bound on the normal is uniform whenever
the current outer convex body still has a point at distance at least `d` from the core. -/
theorem cap_cut {K L : Set E} (hK : IsCompact K) (hC : Convex ℝ K) (hN : K.Nonempty)
    (hL : IsCompact L) (hKL : K ⊆ L) {R d : ℝ} (_hR : 0 ≤ R) (hd : 0 < d)
    (hB : ∀ x ∈ L, ‖x‖ ≤ R) {p : E} (hp : p ∈ L) (hfar : d ≤ infDist p K) :
    ∃ z ∈ L, ∃ v : E,
      ‖v‖ ≤ 2 * R + (4 * R ^ 2 + 2) / d ^ 2 * (2 * R) ∧
      (∀ w ∈ K, 1 ≤ ⟪v, z - w⟫_ℝ) ∧
      (∀ w ∈ L, ‖w - z‖ ^ 2 ≤ 2 * ⟪v, z - w⟫_ℝ) := by
  obtain ⟨k, hk, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hN hK.isComplete hC p
  have hn := (norm_eq_iInf_iff_real_inner_le_zero hC hk).mp hmin
  have hdist : d ≤ ‖p - k‖ := by
    rw [infDist_eq_iInf] at hfar
    simpa only [dist_eq_norm, ← hmin] using hfar
  let t := (4 * R ^ 2 + 2) / d ^ 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htd : t * d ^ 2 = 4 * R ^ 2 + 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne')
  have hpn : d ^ 2 ≤ ‖p - k‖ ^ 2 := by nlinarith
  have htp := mul_le_mul_of_nonneg_left hpn ht
  let a := k - t • (p - k)
  obtain ⟨z, hz, hm⟩ := hL.exists_isMaxOn ⟨p, hp⟩ (f := fun x => ‖x - a‖)
    (by fun_prop)
  have hcore (w : E) (hw : w ∈ L) : ‖w - k‖ ≤ 2 * R :=
    (norm_sub_le w k).trans (by linarith [hB w hw, hB k (hKL hk)])
  refine ⟨z, hz, z - a, ?_, ?_, ?_⟩
  · have hzid : z - a = (z - k) + t • (p - k) := by dsimp [a]; abel
    rw [hzid]
    calc
      _ ≤ ‖z - k‖ + ‖t • (p - k)‖ := norm_add_le _ _
      _ ≤ 2 * R + t * (2 * R) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
        exact add_le_add (hcore z hz) (mul_le_mul_of_nonneg_left (hcore p hp) ht)
  · intro w hw
    have hpa : p - a = (p - k) + t • (p - k) := by dsimp [a]; abel
    have hwa : w - a = (w - k) + t • (p - k) := by dsimp [a]; abel
    have hwz : w - a = (z - a) - (z - w) := by abel
    have hww : ‖w - k‖ ^ 2 ≤ (2 * R) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (hcore w (hKL hw)) 2
    have hwp : 2 * (t * ⟪w - k, p - k⟫_ℝ) ≤ 0 := by
      rw [real_inner_comm]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos ht (hn w hw))
    have hpz : ‖p - a‖ ^ 2 ≤ ‖z - a‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hm hp) 2
    have hdiff : ‖w - a‖ ^ 2 + 2 ≤ ‖p - a‖ ^ 2 := by
      rw [hwa, hpa, norm_add_sq_real, norm_add_sq_real, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖p - k‖]
    rw [hwz, norm_sub_sq_real] at hdiff
    nlinarith [sq_nonneg ‖z - w‖]
  · intro w hw
    have hm' : ‖w - a‖ ^ 2 ≤ ‖z - a‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hm hw) 2
    have hwz : w - a = (z - a) - (z - w) := by abel
    rw [hwz, norm_sub_sq_real] at hm'
    rw [norm_sub_rev]
    linarith

end StrictEikonal
end

/-! Remove a thin cap. Compactness controls how many successive cuts can remain far from the core. -/

section
open Set Metric Filter
open scoped InnerProductSpace

noncomputable section

namespace StrictEikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def width (ε : ℝ) := min 1 (ε ^ 2 / 32)

def normalBound (R d : ℝ) := 1 + (2 * R + (4 * R ^ 2 + 2) / d ^ 2 * (2 * R))

set_option maxHeartbeats 120000 in
theorem peel (K L : ConvexBody E) (hKL : K ≤ L) {R ε : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) (hb : ∀ (x : E), x ∈ L → ‖x‖ ≤ R) :
    ∃ L' : ConvexBody E, K ≤ L' ∧ L' ≤ L ∧
      (∀ (x : E), x ∈ L → x ∉ L' → ∀ (y : E), y ∈ L → y ∉ L' → dist x y < ε) ∧
      ∃ (z : E), z ∈ L ∧ ∀ (w : E), w ∈ L' → ∀ (p : E), p ∈ L → p ∉ K →
        width ε ≤ normalBound R (infDist p K) * dist z w := by
  classical
  by_cases h : L ≤ K
  · obtain ⟨z, hz⟩ := L.nonempty
    exact ⟨L, hKL, le_rfl, fun _ hx hno => (hno hx).elim, z, hz,
      fun _ _ _ hp hno => (hno (h hp)).elim⟩
  have hdiff : ∃ x : E, x ∈ L ∧ x ∉ K := by
    by_contra! h'
    exact h h'
  obtain ⟨x₀, hx₀, hxK⟩ := hdiff
  obtain ⟨p, hp, hpmax⟩ := L.isCompact.exists_isMaxOn L.nonempty
    (f := fun x : E => infDist x (K : Set E)) (continuous_infDist_pt (s := (K : Set E))).continuousOn
  have hd : 0 < infDist x₀ (K : Set E) := (K.isClosed.notMem_iff_infDist_pos K.nonempty).mp hxK
  have hpd : 0 < infDist p K := lt_of_lt_of_le hd (hpmax hx₀)
  obtain ⟨z, hz, v, hv, hsep, hcap⟩ := cap_cut K.isCompact K.convex K.nonempty
    L.isCompact hKL hR hpd hb hp le_rfl
  let H := {w : E | ⟪v, w⟫_ℝ ≤ ⟪v, z⟫_ℝ - width ε}
  have hclosed : IsClosed H := isClosed_le (by exact (innerSL ℝ v).continuous) continuous_const
  have hconv : Convex ℝ H := convex_halfSpace_le (innerSL ℝ v).toLinearMap.isLinear _
  have hsmall : 0 < width ε := lt_min zero_lt_one (by positivity)
  have hin (w : E) (hw : w ∈ K) : w ∈ H := by
    have hw' := hsep w hw
    rw [inner_sub_right] at hw'
    dsimp [H]
    linarith [show width ε ≤ 1 from min_le_left ..]
  let B : ConvexBody E := ⟨(L : Set E) ∩ H, L.convex.inter hconv,
    L.isCompact.inter_right hclosed, K.nonempty.mono (fun _ hw => ⟨hKL hw, hin _ hw⟩)⟩
  refine ⟨B, fun w hw => ⟨hKL hw, hin _ hw⟩, fun _ hw => hw.1, ?_, z, hz, ?_⟩
  · have rad (w : E) (hw : w ∈ L) (hn : w ∉ B) : dist w z < ε / 2 := by
      have hnh : w ∉ H := fun hh => hn ⟨hw, hh⟩
      change ¬ ⟪v, w⟫_ℝ ≤ ⟪v, z⟫_ℝ - width ε at hnh
      have hsmall' := lt_of_not_ge hnh
      have hsq := hcap w hw
      rw [inner_sub_right] at hsq
      rw [dist_eq_norm]
      nlinarith [show width ε ≤ ε ^ 2 / 32 from min_le_right .., norm_nonneg (w-z)]
    intro x hx hnx y hy hny
    calc
      dist x y ≤ dist x z + dist y z := dist_triangle_right x y z
      _ < ε := by linarith [rad x hx hnx, rad y hy hny]
  · intro w hw b hb' hbk
    have hw' : w ∈ H := hw.2
    change ⟪v, w⟫_ℝ ≤ ⟪v, z⟫_ℝ - width ε at hw'
    have hbpos : 0 < infDist b (K : Set E) := (K.isClosed.notMem_iff_infDist_pos K.nonempty).mp hbk
    have hbd : infDist b K ≤ infDist p K := hpmax hb'
    have hsize : ‖v‖ ≤ normalBound R (infDist b K) := by
      unfold normalBound
      apply hv.trans
      apply le_add_of_nonneg_of_le zero_le_one
      gcongr
    calc
      width ε ≤ ⟪v,z-w⟫_ℝ := by rw [inner_sub_right]; linarith
      _ ≤ ‖v‖ * ‖z - w‖ := real_inner_le_norm _ _
      _ ≤ normalBound R (infDist b K) * dist z w := by rw [dist_eq_norm]; gcongr

end StrictEikonal
end
end

/-! Repeat the cuts so that the shells are small and the decreasing bodies exhaust the prescribed core. -/

section
open Set Metric Filter

noncomputable section
namespace StrictEikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem chain_between (K L : ConvexBody E) (hKL : K ≤ L) {R ε : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) (hb : ∀ (x : E), x ∈ L → ‖x‖ ≤ R) :
    ∃ c : ℕ → ConvexBody E, c 0 = L ∧ Antitone c ∧
      (∀ n, K ≤ c n) ∧
      (∀ n (x y : E), x ∈ c n → x ∉ c (n+1) → y ∈ c n → y ∉ c (n+1) → dist x y < ε) ∧
      ∀ (x : E), x ∉ K → ∃ n, x ∉ c n := by
  classical
  let S := {B : ConvexBody E // K ≤ B ∧ B ≤ L}
  have step (B : S) := peel K B.1 B.2.1 hR hε (fun x hx => hb x (B.2.2 hx))
  let next (B : S) : S := ⟨(step B).choose, (step B).choose_spec.1,
    (step B).choose_spec.2.1.trans B.2.2⟩
  let seq : ℕ → S := Nat.rec ⟨L, hKL, le_rfl⟩ (fun _ B => next B)
  let c := fun n => (seq n).1
  have anti : Antitone c := antitone_nat_of_succ_le (fun n => (step (seq n)).choose_spec.2.1)
  have sm (n : ℕ) := (step (seq n)).choose_spec.2.2.1
  have sep (n : ℕ) := (step (seq n)).choose_spec.2.2.2
  refine ⟨c, rfl, anti, fun n => (seq n).2.1,
    fun n x y hx hxn hy hyn => sm n x hx hxn y hy hyn, ?_⟩
  intro x hx
  by_contra! hall
  choose z hz hsep using sep
  have hzL (n : ℕ) : z n ∈ L := (seq n).2.2 (hz n)
  obtain ⟨b, _, φ, hφ, conv⟩ := L.isCompact.tendsto_subseq hzL
  have hδ : 0 < infDist x (K : Set E) := (K.isClosed.notMem_iff_infDist_pos K.nonempty).mp hx
  let A := normalBound R (infDist x K)
  have hA : 0 < A := by dsimp [A,normalBound]; positivity
  have hW : 0 < width ε := lt_min zero_lt_one (by positivity)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp conv.cauchySeq (width ε / A) (div_pos hW hA)
  let n := φ N
  let m := φ (N+1)
  have hnm : n+1 ≤ m := hφ (Nat.lt_succ_self N)
  have hzm : z m ∈ c (n+1) := anti hnm (hz m)
  have hlow : width ε ≤ A * dist (z n) (z m) := hsep n (z m) hzm x (hall n) hx
  have hu : dist (z n) (z m) < width ε / A := hN N le_rfl (N+1) (Nat.le_succ N)
  rw [lt_div_iff₀ hA] at hu
  linarith [mul_comm A (dist (z n) (z m))]

end StrictEikonal
end
end

/-! Lexicographic stabilization of finite prefixes of the addresses of successive plays. -/

section
open Set Filter

namespace StrictEikonal

/-- Lexicographically nonincreasing addresses stabilize at each finite depth,
even when only the first n coordinates are protected at the nth move. -/
theorem addresses_stabilize (a : ℕ → ℕ → ℕ)
    (hstep : ∀ n k, k ≤ n → (∀ j < k, a (n+1) j = a n j) → a (n+1) k ≤ a n k) :
    ∀ k, ∃ N : ℕ, ∀ n ≥ N, ∀ j < k, a n j = a N j := by
  classical
  intro k
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    let M := max N k
    have hM : N ≤ M := le_max_left .. 
    have hkM : k ≤ M := le_max_right ..
    have halt : Antitone (fun t : ℕ => a (M+t) k) := by
      apply antitone_nat_of_succ_le
      intro t
      apply hstep (M+t) k (by omega)
      intro j hj
      exact (hN _ (by omega) j hj).trans (hN _ (by omega) j hj).symm
    let pred := fun v : ℕ => ∃ t : ℕ, a (M+t) k = v
    have hex : ∃ v, pred v := ⟨_, 0, rfl⟩
    obtain ⟨u, hu⟩ := Nat.find_spec hex
    refine ⟨M+u, ?_⟩
    intro n hn j hj
    by_cases he : j = k
    · subst j
      obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hn
      have hle := halt (show u ≤ u + w by omega)
      have hge := Nat.find_min' hex (show pred (a (M + (u + w)) k) from ⟨u+w, rfl⟩)
      rw [← hu] at hge
      exact (Nat.add_assoc M u w) ▸ (le_antisymm hle hge)
    · exact (hN _ (by omega) j (by omega)).trans (hN _ (by omega) j (by omega)).symm

end StrictEikonal
end

/-! Organize the nested convex shells into a family indexed by addresses. -/

section
open Set Metric Filter
open scoped InnerProductSpace

noncomputable section
namespace StrictEikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Frame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  innerBody : ConvexBody E
  outerBody : ConvexBody E
  nested : innerBody ≤ outerBody

namespace Frame

def contains (F : Frame E) (x : E) : Prop := x ∈ F.outerBody ∧ x ∉ F.innerBody

private theorem hasCuts (F : Frame E) (k : ℕ) :
    ∃ c : ℕ → ConvexBody E, c 0 = F.outerBody ∧ Antitone c ∧
      (∀ n, F.innerBody ≤ c n) ∧
      (∀ n (x y : E), x ∈ c n → x ∉ c (n+1) → y ∈ c n → y ∉ c (n+1) →
        dist x y < 1 / ((k : ℝ) + 1)) ∧
      ∀ (x : E), x ∉ F.innerBody → ∃ n, x ∉ c n := by
  obtain ⟨z, _, hz⟩ := F.outerBody.isCompact.exists_isMaxOn F.outerBody.nonempty
    (f := fun x : E => ‖x‖) continuous_norm.continuousOn
  exact chain_between _ _ F.nested (norm_nonneg z) (by positivity) (fun _ hx => hz hx)

def cuts (F : Frame E) (k : ℕ) := (F.hasCuts k).choose
theorem cuts_zero (F : Frame E) (k : ℕ) : F.cuts k 0 = F.outerBody := (F.hasCuts k).choose_spec.1
theorem cuts_anti (F : Frame E) (k : ℕ) : Antitone (F.cuts k) := (F.hasCuts k).choose_spec.2.1
theorem inner_le_cut (F : Frame E) (k i : ℕ) : F.innerBody ≤ F.cuts k i :=
  (F.hasCuts k).choose_spec.2.2.1 i

private theorem exists_cut (F : Frame E) (k : ℕ) (x : E) (h : F.contains x) :
    ∃ i, x ∉ F.cuts k (i+1) := by
  obtain ⟨n, hn⟩ := (F.hasCuts k).choose_spec.2.2.2.2 x h.2
  exact ⟨n,fun hx => hn (F.cuts_anti k (Nat.le_succ n) hx)⟩

def index (F : Frame E) (k : ℕ) (x : E) : ℕ := by
  classical
  exact if h : F.contains x then Nat.find (F.exists_cut k x h) else 0

def child (F : Frame E) (k i : ℕ) : Frame E :=
  ⟨F.cuts k (i+1), F.cuts k i, F.cuts_anti k (Nat.le_succ i)⟩

theorem index_child (F : Frame E) (k : ℕ) (x : E) (h : F.contains x) :
    (F.child k (F.index k x)).contains x := by
  classical
  change x ∈ F.cuts k (F.index k x) ∧ x ∉ F.cuts k (F.index k x + 1)
  rw [show F.index k x = Nat.find (F.exists_cut k x h) from dif_pos h]
  refine ⟨?_,Nat.find_spec (F.exists_cut k x h)⟩
  generalize hi : Nat.find (F.exists_cut k x h) = i
  cases i with
  | zero => simpa only [cuts_zero] using h.1
  | succ i =>
    by_contra hh
    exact (Nat.find_min' (F.exists_cut k x h) hh).not_gt (by omega)

theorem index_le (F : Frame E) (k : ℕ) (x : E) (hx : F.contains x) {i : ℕ}
    (hh : x ∉ (F.child k i).innerBody) : F.index k x ≤ i := by
  classical
  simpa only [index, dif_pos hx] using Nat.find_min' (F.exists_cut k x hx) hh

theorem child_small (F : Frame E) (k i : ℕ) {x y : E}
    (hx : (F.child k i).contains x) (hy : (F.child k i).contains y) :
    dist x y < 1 / ((k : ℝ) + 1) :=
  (F.hasCuts k).choose_spec.2.2.2.1 i x y hx.1 hx.2 hy.1 hy.2

def atDepth (F : Frame E) (x : E) : ℕ → Frame E
  | 0 => F
  | k+1 => (F.atDepth x k).child k ((F.atDepth x k).index k x)

def address (F : Frame E) (x : E) (k : ℕ) := (F.atDepth x k).index k x

theorem contains_depth (F : Frame E) {x : E} (h : F.contains x) :
    ∀ k, (F.atDepth x k).contains x
  | 0 => h
  | k+1 => (F.atDepth x k).index_child k x (F.contains_depth h k)

theorem inner_mono (F : Frame E) (x : E) : Monotone (fun k => (F.atDepth x k).innerBody) := by
  apply monotone_nat_of_le_succ
  intro k
  apply (F.atDepth x k).inner_le_cut

theorem eq_depth (F : Frame E) {x y : E} {k : ℕ}
    (h : ∀ j < k, F.address x j = F.address y j) : F.atDepth x k = F.atDepth y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    change (F.atDepth x k).child k (F.address x k) = (F.atDepth y k).child k (F.address y k)
    rw [he,h k (Nat.lt_succ_self k)]

end Frame
end StrictEikonal
end
end

/-! Separate a played point from the next inner body. A legal sequence of moves is Cauchy. -/

section
open Set Metric Filter
open scoped InnerProductSpace

noncomputable section
namespace StrictEikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem separator (K : ConvexBody E) (x : E) (hx : x ∉ K) :
    ∃ v : E, ∀ (y : E), y ∈ K → ⟪v, y-x⟫_ℝ < 0 := by
  obtain ⟨k, hk, he⟩ := exists_norm_eq_iInf_of_complete_convex K.nonempty K.isCompact.isComplete K.convex x
  have hse := (norm_eq_iInf_iff_real_inner_le_zero K.convex hk).mp he
  have hne : x ≠ k := by rintro rfl; exact hx hk
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine ⟨x-k,?_⟩
  intro y hy
  rw [show y-x = (y-k)-(x-k) by abel, inner_sub_right, real_inner_self_eq_norm_sq]
  nlinarith [hse y hy]

namespace Frame

def tactic (F : Frame E) (n : ℕ) (x : E) : E := by
  classical
  exact if hx : F.contains x then
    (separator (F.atDepth x (n+1)).innerBody x (F.contains_depth hx (n+1)).2).choose else 0

theorem tactic_wins (F : Frame E) (x : ℕ → E) (hin : ∀ n, F.contains (x n))
    (hmove : ∀ n, 0 ≤ ⟪F.tactic n (x n), x (n+1) - x n⟫_ℝ) : CauchySeq x := by
  classical
  have hout (n : ℕ) : x (n+1) ∉ (F.atDepth (x n) (n+1)).innerBody := by
    intro hy
    have h := (separator (F.atDepth (x n) (n+1)).innerBody (x n)
      (F.contains_depth (hin n) (n+1)).2).choose_spec (x (n+1)) hy
    have hm := hmove n
    simp only [tactic, dif_pos (hin n)] at hm
    exact h.not_ge hm
  have step (n k : ℕ) (hk : k ≤ n)
      (ha : ∀ j < k, F.address (x (n+1)) j = F.address (x n) j) :
      F.address (x (n+1)) k ≤ F.address (x n) k := by
    have heq := F.eq_depth ha
    apply (F.atDepth (x (n+1)) k).index_le k _ (F.contains_depth (hin (n+1)) k)
    rw [heq]
    intro hm
    exact hout n (F.inner_mono (x n) (show k+1 ≤ n+1 by omega) hm)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N,hN⟩ := addresses_stabilize (fun n => F.address (x n)) step (k+1)
  refine ⟨N, ?_⟩
  intro p hp q hq
  have heq : F.atDepth (x q) (k+1) = F.atDepth (x p) (k+1) :=
    F.eq_depth (fun j hj => (hN q hq j hj).trans (hN p hp j hj).symm)
  have hxq := F.contains_depth (hin q) (k+1)
  rw [heq] at hxq
  exact lt_trans ((F.atDepth (x p) k).child_small k _ (F.contains_depth (hin p) (k+1)) hxq) hk

end Frame
end StrictEikonal
end
end

/-! Equality in a Lipschitz secant forces an extremal derivative along its entire open segment. -/

section
open Set Filter

namespace StrictEikonal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem one_sided {f : E → ℝ} (hd : Differentiable ℝ f)
    (hbound : ∀ x, ‖fderiv ℝ f x‖ ≤ 1) (x y : E) (hxy : x ≠ y)
    (hw : ∃ t ∈ Ioo (0 : ℝ) 1, ‖fderiv ℝ f (x + t • (y - x))‖ < 1) :
    f y - f x < ‖y - x‖ := by
  have hl : ∀ a b, f b - f a ≤ ‖b - a‖ := by
    intro a b
    have h := (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
      (f := f) (fun p _ => hd p) (fun p _ => hbound p) (mem_univ a) (mem_univ b)
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)
  by_contra! hbad
  obtain ⟨t, ht, hsmall⟩ := hw
  let v := y - x
  let seg := fun s : ℝ => x + s • v
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hseg : ∀ s ∈ Ioo (0 : ℝ) 1, f (seg s) = f x + s * ‖v‖ := by
    intro s hs
    have hx := hl x (seg s)
    have hy := hl (seg s) y
    have ha : seg s - x = s • v := by dsimp [seg]; abel
    have hb : y - seg s = (1 - s) • v := by dsimp [seg,v]; rw [sub_smul, one_smul]; abel
    rw [ha, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1] at hx
    rw [hb, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs.2)] at hy
    change ‖v‖ ≤ f y - f x at hbad
    linarith
  have ha : HasDerivAt seg v t := by
    simpa [seg] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hb : HasDerivAt (fun s => f (seg s)) ((fderiv ℝ f (seg t)) v) t :=
    (hd (seg t)).hasFDerivAt.comp_hasDerivAt t ha
  have hc : HasDerivAt (fun s : ℝ => f x + s * ‖v‖) ‖v‖ t := by
    simpa using ((hasDerivAt_id' t).mul_const ‖v‖).const_add (f x)
  have heq : (fun s => f (seg s)) =ᶠ[nhds t] fun s => f x + s * ‖v‖ :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hseg
  have hvv := hb.unique (hc.congr_of_eventuallyEq heq)
  have hop := (fderiv ℝ f (seg t)).le_opNorm v
  change ‖fderiv ℝ f (seg t)‖ < 1 at hsmall
  rw [hvv, Real.norm_eq_abs, abs_of_pos hv] at hop
  nlinarith

theorem strict_of_interior_witness {f : E → ℝ} (hd : Differentiable ℝ f)
    (hbound : ∀ x, ‖fderiv ℝ f x‖ ≤ 1)
    (hw : ∀ x y, x ≠ y → ∃ t ∈ Ioo (0 : ℝ) 1,
      ‖fderiv ℝ f (x + t • (y - x))‖ < 1) :
    ∀ x y, x ≠ y → |f x - f y| < dist x y := by
  intro x y hxy
  have hab := one_sided hd hbound x y hxy (hw x y hxy)
  have hba := one_sided hd hbound y x hxy.symm (hw y x hxy.symm)
  rw [norm_sub_rev] at hab
  rw [dist_eq_norm]
  exact abs_lt.mpr ⟨by linarith, hba⟩

end StrictEikonal
end

/-! Rational coordinate hyperplanes meet every nondegenerate segment in its relative interior. -/

section
open Set

namespace StrictEikonal

private theorem rational_strictly_between {a b : ℝ} (h : a ≠ b) :
    ∃ q : ℚ, ∃ s ∈ Ioo (0 : ℝ) 1, a + s * (b - a) = q := by
  rcases lt_or_gt_of_ne h with h | h
  · obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
    refine ⟨q, (q - a) / (b - a), ⟨div_pos (sub_pos.mpr h₁) (sub_pos.mpr h), ?_⟩, ?_⟩
    · rw [div_lt_one (sub_pos.mpr h)]
      linarith
    · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')]
      ring
  · obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
    refine ⟨q, (a - q) / (a - b), ⟨div_pos (sub_pos.mpr h₂) (sub_pos.mpr h), ?_⟩, ?_⟩
    · rw [div_lt_one (sub_pos.mpr h)]
      linarith
    · rw [show b - a = -(a - b) by ring, mul_neg, div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')]
      ring

theorem strict_of_rational_faces {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : Differentiable ℝ f) (hb : ∀ x, ‖fderiv ℝ f x‖ ≤ 1)
    (hface : ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (q : ℚ), x i = (q : ℝ) → ‖fderiv ℝ f x‖ < 1) :
    ∀ x y, x ≠ y → |f x - f y| < dist x y := by
  apply strict_of_interior_witness hd hb
  intro x y hxy
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (PiLp.ext h)
  obtain ⟨q, s, hs, hq⟩ := rational_strictly_between hi
  refine ⟨s, hs, hface _ i q ?_⟩
  simpa only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using hq

end StrictEikonal
end

/-! Compactly supported smooth cutoffs and their scalar, oscillatory perturbations. -/

section
open Set Metric Filter MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace ContDiff Manifold

noncomputable section
namespace StrictEikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem norm_grad (f : E → ℝ) (x : E) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ :=
  (toDual ℝ E).symm.norm_map _

theorem continuous_grad {f : E → ℝ} (h : ContDiff ℝ 1 f) : Continuous (gradient f) :=
  (toDual ℝ E).symm.continuous.comp (h.continuous_fderiv one_ne_zero)

theorem grad_add {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun w => f w + g w) x = gradient f x + gradient g x := by
  simp [gradient, fderiv_fun_add hf hg]

theorem grad_neg {f : E → ℝ} (x : E) :
    gradient (fun y => -f y) x = -gradient f x := by simp [gradient]

theorem grad_zero_off_support {f : E → ℝ} {x : E} (hx : x ∉ tsupport f) :
    gradient f x = 0 := by
  have h := notMem_tsupport_iff_eventuallyEq.mp hx
  have he := h.fderiv_eq (𝕜 := ℝ)
  simp [gradient,he]

omit [CompleteSpace E] in
theorem exists_cutoff [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f,h1,h0,hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ,E))
    (n := 1) hK.isClosed hKL
  have hs : tsupport (f : E → ℝ) ⊆ L := closure_minimal
    (fun _ hx => Classical.byContradiction (fun hn => hx (h0 _ hn))) hL.isClosed
  refine ⟨f,f.contMDiff.contDiff,hL.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hLU,hb,?_⟩
  intro x hx
  exact h1.filter_mono (nhds_le_nhdsSet hx)

def wave (χ : E → ℝ) (δ m θ : ℝ) (v : E) (x : E) : ℝ :=
  (δ / m) * (χ x * Real.sin (m * ⟪v, x⟫_ℝ + θ))

def amplitude (χ : E → ℝ) (δ m θ : ℝ) (v : E) (x : E) : ℝ :=
  δ * χ x * Real.cos (m * ⟪v, x⟫_ℝ + θ)

theorem wave_smooth {χ : E → ℝ} (h : ContDiff ℝ 1 χ) (δ m θ : ℝ) (v : E) :
    ContDiff ℝ 1 (wave χ δ m θ v) := by
  have hlin : ContDiff ℝ 1 (fun x : E => ⟪v,x⟫_ℝ) := ((toDual ℝ E) v).contDiff
  unfold wave
  fun_prop

omit [CompleteSpace E] in
theorem amplitude_continuous {χ : E → ℝ} (h : Continuous χ) (δ m θ : ℝ) (v : E) :
    Continuous (amplitude χ δ m θ v) := by unfold amplitude; fun_prop

theorem wave_grad {χ : E → ℝ} {x : E} (h : DifferentiableAt ℝ χ x)
    (δ m θ : ℝ) (hm : m ≠ 0) (v : E) :
    gradient (wave χ δ m θ v) x = amplitude χ δ m θ v x • v +
      ((δ / m) * Real.sin (m * ⟪v, x⟫_ℝ + θ)) • gradient χ x := by
  have hv : HasFDerivAt (fun y => ⟪v,y⟫_ℝ) ((toDual ℝ E) v) x :=
    ((toDual ℝ E) v).hasFDerivAt
  have hang := (hv.const_mul m).add_const θ
  have htotal := (h.hasFDerivAt.mul hang.sin).const_mul (δ/m)
  apply (toDual ℝ E).injective
  rw [toDual_gradient]
  change fderiv ℝ (fun y => (δ/m) * (χ y * Real.sin (m * ⟪v,y⟫_ℝ+θ))) x = _
  apply htotal.fderiv.trans
  ext w
  simp [amplitude, toDual_apply_apply]
  field_simp

end StrictEikonal
end
end

/-! A high frequency makes the value small and the gradient close to a single prescribed direction. -/

section
open Set Metric Filter MeasureTheory InnerProductSpace
open scoped InnerProductSpace Topology

noncomputable section
namespace StrictEikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem frequency {δ A η G : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hη : 0 < η) (_hG : 0 ≤ G) :
    ∃ m : ℝ, 0 < m ∧ δ / m ≤ A ∧ δ / m * G ≤ η := by
  obtain ⟨m,hm⟩ := exists_gt (max (δ/A) (δ*G/η))
  have hm₁ := (le_max_left (δ/A) (δ*G/η)).trans_lt hm
  have hm₂ := (le_max_right (δ/A) (δ*G/η)).trans_lt hm
  have hm0 := (div_pos hδ hA).trans hm₁
  refine ⟨m,hm0,(div_le_iff₀ hm0).mpr (by linarith [(div_lt_iff₀ hA).mp hm₁]),?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hm0]
  linarith [(div_lt_iff₀ hη).mp hm₂]

omit [CompleteSpace E] in
theorem wave_bound {χ : E → ℝ} (hχ : ∀ x, χ x ∈ Icc 0 1) {δ m : ℝ}
    (hδ : 0 ≤ δ) (hm : 0 < m) (θ : ℝ) (v : E) (x : E) :
    |wave χ δ m θ v x| ≤ δ / m := by
  rw [wave,abs_mul,abs_mul,abs_of_nonneg (div_nonneg hδ hm.le),abs_of_nonneg (hχ x).1]
  calc
    _ ≤ (δ/m) * (1 * 1) := by gcongr; exact (hχ x).2; exact Real.abs_sin_le_one _
    _ = δ/m := by ring

omit [CompleteSpace E] in
theorem amplitude_bound {χ : E → ℝ} (hχ : ∀ x, χ x ∈ Icc 0 1) {δ : ℝ}
    (hδ : 0 ≤ δ) (m θ : ℝ) (v : E) (x : E) : |amplitude χ δ m θ v x| ≤ δ := by
  rw [amplitude,abs_mul,abs_mul,abs_of_nonneg hδ,abs_of_nonneg (hχ x).1]
  calc
    _ ≤ (δ*1)*1 := by gcongr; exact (hχ x).2; exact Real.abs_cos_le_one _
    _ = δ := by ring

omit [CompleteSpace E] in
theorem wave_tsupport (χ : E → ℝ) (δ m θ : ℝ) (v : E) :
    tsupport (wave χ δ m θ v) ⊆ tsupport χ := by
  apply closure_mono
  intro x hx hz
  apply hx
  simp [wave,hz]

theorem wave_error {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) {δ m : ℝ} (hδ : 0 ≤ δ)
    (hm : 0 < m) (θ : ℝ) (v : E) (x : E) :
    ‖gradient (wave χ δ m θ v) x - amplitude χ δ m θ v x • v‖ ≤ (δ / m) * ‖gradient χ x‖ := by
  rw [wave_grad (hχ.differentiable one_ne_zero x) _ _ _ hm.ne', add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg hδ hm.le)]
  calc
    _ ≤ ((δ/m)*1)*‖gradient χ x‖ := by gcongr; exact Real.abs_sin_le_one _
    _ = _ := by ring

theorem core_energy {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) {x : E}
    (hcore : χ =ᶠ[𝓝 x] fun _ => 1) (δ m : ℝ) (hm : m ≠ 0) (v : E) (hv : ‖v‖ = 1) :
    ‖gradient (wave χ δ m 0 v) x‖^2 +
    ‖gradient (wave χ δ m (Real.pi / 2) v) x‖^2 = δ^2 := by
  have hc : χ x = 1 := hcore.eq_of_nhds
  have hg : gradient χ x = 0 := by simp [gradient,hcore.fderiv_eq (𝕜 := ℝ)]
  rw [wave_grad (hχ.differentiable one_ne_zero x) _ _ _ hm v,
    wave_grad (hχ.differentiable one_ne_zero x) _ _ _ hm v]
  simp [hg,amplitude,hc,hv,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.cos_add_pi_div_two]
  nlinarith [Real.sin_sq_add_cos_sq (m * ⟪v,x⟫_ℝ)]

end StrictEikonal
end
end

/-! Find disjoint open regions for the current approximate gradient and smooth cutoffs on a compact core. -/

section
open Set Metric Filter MeasureTheory
open scoped Topology

noncomputable section
namespace StrictEikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem compact_half (μ : Measure E) [IsFiniteMeasure μ] {U : Set E} (hu : IsOpen U) :
    ∃ K : Set E, K ⊆ U ∧ IsCompact K ∧ μ.real U / 2 ≤ μ.real K := by
  by_cases h : μ.real U = 0
  · exact ⟨∅,empty_subset _,isCompact_empty,by simp [h]⟩
  have hp : 0 < μ.real U := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
  have hr : ENNReal.ofReal (μ.real U / 2) < μ U := by
    rw [← ofReal_measureReal (μ := μ) (s := U)]
    exact ENNReal.ofReal_lt_ofReal_iff hp |>.mpr (by linarith)
  obtain ⟨K,hKU,hK,hM⟩ := hu.exists_lt_isCompact hr
  refine ⟨K,hKU,hK,?_⟩
  have ht := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ K)).mpr hM
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ μ.real U / 2)] at ht
  exact ht.le

theorem open_region_cutoffs {ι : Type*} [Fintype ι] (μ : Measure E) [IsFiniteMeasure μ]
    (U : ι → Set E) (ho : ∀ i, IsOpen (U i)) (hd : Pairwise (fun i j => Disjoint (U i) (U j))) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ ⋃ i,U i ∧ μ.real (⋃ i,U i) / 2 ≤ μ.real K ∧
      ∃ χ : ι → E → ℝ, ∀ i, ContDiff ℝ 1 (χ i) ∧ HasCompactSupport (χ i) ∧
        tsupport (χ i) ⊆ U i ∧ (∀ x, χ i x ∈ Icc 0 1) ∧
        ∀ x ∈ K, x ∈ U i → χ i =ᶠ[𝓝 x] fun _ => 1 := by
  classical
  obtain ⟨K, hKU, hK, hm⟩ := compact_half μ (isOpen_iUnion ho)
  let piece := fun i : ι => K \ (⋃ (j : ι) (_ : j ≠ i), U j)
  have hc (i : ι) : IsCompact (piece i) :=
    hK.diff (isOpen_iUnion (fun j => isOpen_iUnion (fun _ => ho j)))
  have hUi (i : ι) : piece i ⊆ U i := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hKU hx.1)
    by_cases he : j = i
    · simpa [he] using hj
    · exact (hx.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨he,hj⟩⟩)).elim
  have hh (i : ι) (x : E) (hx : x ∈ K) (hi : x ∈ U i) : x ∈ piece i := by
    refine ⟨hx,?_⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨hji,hxj⟩ := mem_iUnion.mp hj
    exact Set.disjoint_left.mp (hd hji) hxj hi
  choose χ hχ using fun i => exists_cutoff (hc i) (ho i) (hUi i)
  exact ⟨K,hK,hKU,hm,χ,fun i => ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1,
    (hχ i).2.2.2.1,fun x hx hi => (hχ i).2.2.2.2 x (hh i x hx hi)⟩⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem proxy_regions {P : Type*} (p : E → P) (μ : Measure E)
    (hloc : ∀ᵐ x ∂μ, ∀ᶠ y in 𝓝 x, p y = p x) (V F : Set E) (hV : IsOpen V)
    (hF : IsClosed F) (hnull : μ F = 0) :
    let U := fun i : range p => (interior {x | p x = i.val} ∩ V) \ F
    (∀ i, IsOpen (U i)) ∧ (Pairwise (fun i j => Disjoint (U i) (U j))) ∧
      (⋃ i, U i) =ᵐ[μ] V := by
  dsimp only
  refine ⟨fun _ => (isOpen_interior.inter hV).sdiff hF, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hj
    have ha : p x = i.val := interior_subset (s := {w | p w = i.val}) hx.1.1
    have hb : p x = j.val := interior_subset (s := {w | p w = j.val}) hj.1.1
    exact hij (Subtype.ext (ha.symm.trans hb))
  · filter_upwards [hloc,compl_mem_ae_iff.mpr hnull] with x hlocx hout
    apply propext
    constructor
    · rintro hi
      obtain ⟨i,h⟩ := mem_iUnion.mp hi
      exact h.1.2
    · intro hv
      refine mem_iUnion.mpr ⟨⟨p x,mem_range_self _⟩,⟨⟨?_,hv⟩,hout⟩⟩
      exact mem_interior_iff_mem_nhds.mpr hlocx

end StrictEikonal
end
end

/-! Glue the local oscillations. Their supports avoid the frozen faces even at cutoffs and region boundaries. -/

section
open Set Metric Filter MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace

noncomputable section
namespace StrictEikonal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

structure Corrugations (μ : Measure E) (v : E → E) (V F : Set E) (δ A η : ℝ) where
  core : Set E
  compact : IsCompact core
  mass : μ.real V / 2 ≤ μ.real core
  W : ℝ → E → ℝ
  r : ℝ → E → ℝ
  smooth : ∀ θ, ContDiff ℝ 1 (W θ)
  support : ∀ θ, HasCompactSupport (W θ)
  continuous : ∀ θ, Continuous (r θ)
  small : ∀ θ x, |W θ x| ≤ A
  scalar : ∀ θ x, |r θ x| ≤ δ
  error : ∀ θ x, ‖gradient (W θ) x - r θ x • v x‖ ≤ η
  frozen : ∀ θ x, (x ∉ V ∨ x ∈ F) → gradient (W θ) x = 0
  energy : ∀ x ∈ core, ‖gradient (W 0) x‖^2 + ‖gradient (W (Real.pi/2)) x‖^2 = δ^2

theorem choose_corrugations (μ : Measure E) [IsFiniteMeasure μ] (p : E → E)
    (hp : (range p).Finite) (hloc : ∀ᵐ x ∂μ, ∀ᶠ y in 𝓝 x, p y = p x)
    (v : E → E) (hv : ∀ y, ‖v y‖ = 1)
    (V F : Set E) (hV : IsOpen V) (hF : IsClosed F) (hn : μ F = 0)
    {δ A η : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hη : 0 < η) :
    Nonempty (Corrugations μ (fun x => v (p x)) V F δ A η) := by
  classical
  let : Fintype (range p) := hp.fintype
  let I := fun x : E => (⟨p x,mem_range_self _⟩ : range p)
  let U := fun i : range p => (interior {x | p x = i.val} ∩ V) \ F
  obtain ⟨ho,hd,he⟩ := proxy_regions p μ hloc V F hV hF hn
  obtain ⟨K,hK,hKU,hm,χ,hχ⟩ := open_region_cutoffs μ U ho hd
  have freqs (i : range p) : ∃ m : ℝ, 0 < m ∧ δ/m ≤ A ∧ ∀ x, δ/m * ‖gradient (χ i) x‖ ≤ η := by
    obtain ⟨G,hG⟩ := ((hχ i).2.1.fderiv ℝ).exists_bound_of_continuous
      ((hχ i).1.continuous_fderiv one_ne_zero)
    obtain ⟨m,hmp,hma,hme⟩ := frequency hδ hA hη ((norm_nonneg _).trans (hG 0))
    refine ⟨m,hmp,hma,fun x => le_trans ?_ hme⟩
    exact mul_le_mul_of_nonneg_left (by rw [norm_grad];exact hG x) (div_nonneg hδ.le hmp.le)
  choose m hmpos hmA hmη using freqs
  let w := fun θ (i : range p) => wave (χ i) δ (m i) θ (v i)
  let a := fun θ (i : range p) => amplitude (χ i) δ (m i) θ (v i)
  let W := fun θ (x : E) => ∑ i, w θ i x
  let r := fun θ (x : E) => ∑ i, a θ i x
  have hws (θ : ℝ) (i : range p) : ContDiff ℝ 1 (w θ i) := wave_smooth (hχ i).1 _ _ _ _
  have supp (θ : ℝ) (i : range p) : tsupport (w θ i) ⊆ tsupport (χ i) := wave_tsupport _ _ _ _ _
  have hi {x : E} {j : range p} (h : x ∈ U j) : I x = j := by
    apply Subtype.ext
    exact interior_subset (s := {w | p w = j.val}) h.1.1
  have hout (x : E) (j : range p) (hne : j ≠ I x) : x ∉ tsupport (χ j) :=
    fun hx => hne (hi ((hχ j).2.2.1 hx)).symm
  have hW (θ : ℝ) (x : E) : W θ x = w θ (I x) x := by
    apply Finset.sum_eq_single (I x)
    · intro j _ hj
      exact image_eq_zero_of_notMem_tsupport (fun h => hout x j hj (supp θ j h))
    · simp
  have hr (θ : ℝ) (x : E) : r θ x = a θ (I x) x := by
    apply Finset.sum_eq_single (I x)
    · intro j _ hj
      simp [a,amplitude,image_eq_zero_of_notMem_tsupport (hout x j hj)]
    · simp
  have hgrad (θ : ℝ) (x : E) : gradient (W θ) x = gradient (w θ (I x)) x := by
    change (toDual ℝ E).symm (fderiv ℝ (fun y => ∑ i, w θ i y) x) = _
    rw [fderiv_fun_sum (fun i _ => (hws θ i).differentiable one_ne_zero x),map_sum]
    apply Finset.sum_eq_single (I x)
    · intro j _ hj
      exact grad_zero_off_support (fun h => hout x j hj (supp θ j h))
    · simp
  refine ⟨⟨K,hK,?_,W,r,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · have hset : (⋃ i, U i) =ᵐ[μ] V := he
    rwa [measureReal_congr hset] at hm
  · intro θ
    exact ContDiff.sum (fun i _ => hws θ i)
  · intro θ
    have hs (i : range p) : HasCompactSupport (w θ i) :=
      (hχ i).2.1.of_isClosed_subset (isClosed_tsupport _) (supp θ i)
    simpa only [W, ← Finset.sum_apply] using
      (HasCompactSupport.finset_sum (s := Finset.univ) (fun i _ => hs i))
  · intro θ
    exact continuous_finsetSum _ (fun i _ => amplitude_continuous (hχ i).1.continuous _ _ _ _)
  · intro θ x
    rw [hW]; exact (wave_bound (hχ _).2.2.2.1 hδ.le (hmpos _) θ _ _).trans (hmA _)
  · intro θ x
    rw [hr]; exact amplitude_bound (hχ _).2.2.2.1 hδ.le _ _ _ _
  · intro θ x
    rw [hgrad,hr]; exact (wave_error (hχ _).1 hδ.le (hmpos _) _ _ _).trans (hmη _ _)
  · intro θ x hx
    rw [hgrad]
    apply grad_zero_off_support
    intro hs
    have hu := (hχ _).2.2.1 (supp θ (I x) hs)
    exact hx.elim (fun hnV => hnV hu.1.2) (fun hinF => hu.2 hinF)
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hKU hx)
    rw [hgrad,hgrad,hi hj]
    exact core_energy (hχ j).1 ((hχ j).2.2.2.2 _ hx hj) _ _ (hmpos j).ne' _ (hv _)
end StrictEikonal
end
end

/-! The parallelogram identity selects an energy-increasing sign and phase. -/

section
open Set Metric Filter MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace StrictEikonal

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem phase_energy (μ : Measure X) {g u v : X → E} {K : Set X} {D : ℝ}
    (hK : MeasurableSet K)
    (hgood : ∀ x ∈ K, D ≤ ‖u x‖ ^ 2 + ‖v x‖ ^ 2)
    (hg : Integrable (fun x => ‖g x‖ ^ 2) μ)
    (hu₁ : Integrable (fun x => ‖g x + u x‖ ^ 2) μ)
    (hu₂ : Integrable (fun x => ‖g x - u x‖ ^ 2) μ)
    (hv₁ : Integrable (fun x => ‖g x + v x‖ ^ 2) μ)
    (hv₂ : Integrable (fun x => ‖g x - v x‖ ^ 2) μ) [IsFiniteMeasure μ] :
    (∫ x, ‖g x‖ ^ 2 ∂μ) + D * μ.real K / 2 ≤
      max (max (∫ x, ‖g x + u x‖^2 ∂μ) (∫ x, ‖g x - u x‖^2 ∂μ))
        (max (∫ x, ‖g x + v x‖^2 ∂μ) (∫ x, ‖g x - v x‖^2 ∂μ)) := by
  let ff := fun x => ‖g x + u x‖^2 + ‖g x - u x‖^2 +
    (‖g x + v x‖^2 + ‖g x - v x‖^2)
  let ind := K.indicator (fun _ : X => (2 * D))
  have hi : Integrable ind μ := (integrable_const _).indicator hK
  have hr : (∫ x, 4 * ‖g x‖^2 + ind x ∂μ) ≤ ∫ x, ff x ∂μ := by
    apply integral_mono ((hg.const_mul _).add hi) ((hu₁.add hu₂).add (hv₁.add hv₂))
    intro x
    have hh : ind x ≤ 2 * (‖u x‖ ^ 2 + ‖v x‖ ^ 2) := by
      by_cases hx : x ∈ K
      · simpa [ind, hx] using mul_le_mul_of_nonneg_left (hgood x hx) (show 0 ≤ (2:ℝ) by norm_num)
      · simpa [ind, hx] using (show (0:ℝ) ≤ 2 * (‖u x‖^2 + ‖v x‖^2) by positivity)
    dsimp [ff]
    rw [norm_add_sq_real, norm_sub_sq_real, norm_add_sq_real, norm_sub_sq_real]
    linarith
  have ix : (∫ x, ind x ∂μ) = μ.real K * (2*D) := by
    exact integral_indicator_const _ hK
  rw [integral_add (hg.const_mul _) hi, integral_const_mul, ix] at hr
  dsimp [ff] at hr
  have hfun := integral_add (hu₁.add hu₂) (hv₁.add hv₂)
  simp only [Pi.add_apply] at hfun
  rw [hfun, integral_add hu₁ hu₂, integral_add hv₁ hv₂] at hr
  generalize (∫ x, ‖g x + u x‖^2 ∂μ) = a at *
  generalize (∫ x, ‖g x - u x‖^2 ∂μ) = b at *
  generalize (∫ x, ‖g x + v x‖^2 ∂μ) = c at *
  generalize (∫ x, ‖g x - v x‖^2 ∂μ) = d at *
  have A := (le_max_left a b).trans (le_max_left (max a b) (max c d))
  have B := (le_max_right a b).trans (le_max_left (max a b) (max c d))
  have C := (le_max_left c d).trans (le_max_right (max a b) (max c d))
  have D' := (le_max_right c d).trans (le_max_right (max a b) (max c d))
  nlinarith

end StrictEikonal
end
end

/-! Shift the bins of a scalar quantizer to avoid all atoms. Its finite-valued output is locally constant almost everywhere. -/

section
open Set MeasureTheory Filter
open scoped Topology

namespace StrictEikonal

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

theorem quantize (μ : Measure X) [SFinite μ] {h : X → ℝ} (hc : Continuous h)
    {B δ : ℝ} (hb : ∀ x, |h x| ≤ B) (hδ : 0 < δ) :
    ∃ q : ℝ → ℝ, q 0 = 0 ∧ (∀ r, |q r - r| < δ) ∧
      (range (fun x => q (h x))).Finite ∧
      ∀ᵐ x ∂μ, ∀ᶠ y in 𝓝 x, q (h y) = q (h x) := by
  classical
  let atoms := {r : ℝ | 0 < μ {x | h x = r}}
  have hA : atoms.Countable := Measure.countable_meas_level_set_pos hc.measurable
  let bad : Set ℝ := ⋃ k : ℤ, (fun r : ℝ => (k : ℝ) * δ - r) '' atoms
  have hbad : bad.Countable := countable_iUnion (fun k => hA.image _)
  obtain ⟨s, hs, hsbad⟩ := (hbad.dense_compl ℝ).inter_open_nonempty (Ioo (0 : ℝ) δ)
    isOpen_Ioo (nonempty_Ioo.mpr hδ)
  have hs0 : 0 < s := hs.1
  have hsδ : s < δ := hs.2
  let g := fun r : ℝ => (r+s)/δ
  let q := fun r : ℝ => (⌊g r⌋ : ℝ) * δ
  refine ⟨q,?_,?_,?_,?_⟩
  · have ht : ⌊g 0⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨by dsimp [g]; positivity, by simp [g, div_lt_one hδ, hsδ]⟩
    simp [q,ht]
  · intro r
    have hl := (le_div_iff₀ hδ).mp (Int.floor_le (g r))
    have hu := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (g r))
    apply abs_lt.mpr
    dsimp [q]
    constructor <;> linarith
  · refine ((finite_Icc ⌊g (-B)⌋ ⌊g B⌋).image (fun k : ℤ => (k : ℝ)*δ)).subset ?_
    rintro _ ⟨x,rfl⟩
    refine ⟨⌊g (h x)⌋, ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩, rfl⟩
    · exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hb x)).1]) hδ.le
    · exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hb x)).2]) hδ.le
  · have hn (k : ℤ) : ∀ᵐ x ∂μ, h x ≠ k*δ-s := by
      rw [ae_iff]
      simp only [not_not]
      apply nonpos_iff_eq_zero.mp
      by_contra! hpos
      apply hsbad
      exact mem_iUnion.mpr ⟨k, (k : ℝ)*δ-s, hpos, by ring⟩
    filter_upwards [ae_all_iff.mpr hn] with x hx
    let k := ⌊g (h x)⌋
    have hvlo : (k : ℝ) < g (h x) := by
      refine lt_of_le_of_ne (Int.floor_le _) ?_
      intro he
      have hmul := (eq_div_iff hδ.ne').mp he
      exact hx k (by linarith)
    have hvhi : g (h x) < k+1 := Int.lt_floor_add_one _
    have hgc : Continuous (fun y => g (h y)) := by dsimp [g]; fun_prop
    filter_upwards [hgc.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨hvlo,hvhi⟩)] with y hy
    have hyk : ⌊g (h y)⌋ = k := Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩
    simp only [q,hyk,k]

end StrictEikonal
end

/-! Choose one sign and phase with the required energy increment. -/

section
open Set Metric Filter MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace

noncomputable section
namespace StrictEikonal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def oriented {X : Type*} [Neg X] (b : Bool) (z : X) : X := if b then z else -z

structure Change (μ : Measure E) (g v : E → E) (V F : Set E) (δ A η : ℝ) where
  w : E → ℝ
  r : E → ℝ
  smooth : ContDiff ℝ 1 w
  compact : HasCompactSupport w
  continuous : Continuous r
  small : ∀ x, |w x| ≤ A
  scalar : ∀ x, |r x| ≤ δ
  error : ∀ x, ‖gradient w x - r x • v x‖ ≤ η
  frozen : ∀ x, (x ∉ V ∨ x ∈ F) → gradient w x = 0
  energy : (∫ x, ‖g x‖^2 ∂μ) + δ^2 * μ.real V / 4 ≤ ∫ x, ‖g x + gradient w x‖^2 ∂μ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem bounded_square (μ : Measure E) [IsFiniteMeasure μ] {h : E → E}
    (hc : Continuous h) {C : ℝ} (hb : ∀ x, ‖h x‖ ≤ C) :
    Integrable (fun x => ‖h x‖^2) μ := by
  apply memLp_one_iff_integrable.mp
  apply MemLp.of_bound ((hc.norm.pow 2).aestronglyMeasurable) (C^2)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb x) _

theorem choose_change (μ : Measure E) [IsFiniteMeasure μ] (g v : E → E) (hc : Continuous g)
    (hb : ∀ x, ‖g x‖ ≤ 1) (hv : ∀ x, ‖v x‖ = 1) (V F : Set E) {δ A η : ℝ}
    (C : Corrugations μ v V F δ A η) : Nonempty (Change μ g v V F δ A η) := by
  have bound (θ : ℝ) (x : E) : ‖gradient (C.W θ) x‖ ≤ δ+η := by
    calc
      _ ≤ ‖gradient (C.W θ) x - C.r θ x • v x‖ + ‖C.r θ x • v x‖ := norm_le_norm_sub_add _ _
      _ ≤ η+δ := by
        rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
        exact add_le_add (C.error _ _) (C.scalar _ _)
      _ = _ := add_comm _ _
  have addInt (θ : ℝ) : Integrable (fun x => ‖g x + gradient (C.W θ) x‖^2) μ :=
    bounded_square μ (hc.add (continuous_grad (C.smooth _))) (fun x =>
      (norm_add_le _ _).trans (add_le_add (hb x) (bound _ _)))
  have subInt (θ : ℝ) : Integrable (fun x => ‖g x - gradient (C.W θ) x‖^2) μ :=
    bounded_square μ (hc.sub (continuous_grad (C.smooth _))) (fun x =>
      (norm_sub_le _ _).trans (add_le_add (hb x) (bound _ _)))
  have hh := phase_energy μ C.compact.measurableSet (fun x hx => (C.energy x hx).ge)
    (bounded_square μ hc hb) (addInt 0) (subInt 0) (addInt (Real.pi/2)) (subInt (Real.pi/2))
  let e := (∫ x, ‖g x‖^2 ∂μ) + δ^2 * μ.real V / 4
  have he : e ≤ (∫ x, ‖g x‖^2 ∂μ) + δ^2 * μ.real C.core / 2 := by
    dsimp [e]
    linarith [mul_le_mul_of_nonneg_left C.mass (sq_nonneg δ)]
  have select : ∃ (θ : ℝ) (b : Bool), e ≤ ∫ x, ‖g x + oriented b (gradient (C.W θ) x)‖^2 ∂μ := by
    rcases (le_max_iff.mp (he.trans hh)) with h|h
    · rcases le_max_iff.mp h with h|h
      · exact ⟨0,true,by simpa [oriented] using h⟩
      · exact ⟨0,false,by simpa [oriented,sub_eq_add_neg] using h⟩
    · rcases le_max_iff.mp h with h|h
      · exact ⟨Real.pi/2,true,by simpa [oriented] using h⟩
      · exact ⟨Real.pi/2,false,by simpa [oriented,sub_eq_add_neg] using h⟩
  obtain ⟨θ,b,hs⟩ := select
  let w := fun x => oriented b (C.W θ x)
  let r := fun x => oriented b (C.r θ x)
  have hg (x : E) : gradient w x = oriented b (gradient (C.W θ) x) := by
    cases b
    · exact grad_neg x
    · rfl
  refine ⟨⟨w,r,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · cases b
    · exact (C.smooth θ).neg
    · exact C.smooth θ
  · cases b
    · exact (C.support θ).neg
    · exact C.support θ
  · cases b
    · exact (C.continuous θ).neg
    · exact C.continuous θ
  · intro x; cases b <;> simpa [w,oriented] using C.small θ x
  · intro x; cases b <;> simpa [r,oriented] using C.scalar θ x
  · intro x
    rw [hg]
    cases b
    · change ‖-gradient (C.W θ) x - (-C.r θ x) • v x‖ ≤ η
      rw [neg_smul, show -gradient (C.W θ) x - -(C.r θ x • v x) = -(gradient (C.W θ) x - C.r θ x • v x) by abel, norm_neg]
      exact C.error θ x
    · exact C.error θ x
  · intro x hx
    rw [hg,C.frozen θ x hx];cases b <;> simp [oriented]
  · simpa only [hg] using hs

end StrictEikonal
end
end

/-! Advance the smooth function and its finite-valued gradient approximation in an orthogonal direction. -/

section
open Set Metric Filter MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace

noncomputable section
namespace StrictEikonal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

structure Stage (μ : Measure E) where
  f : E → ℝ
  p : E → E
  smooth : ContDiff ℝ 1 f
  compact : HasCompactSupport f
  short : ∀ x, ‖gradient f x‖ < 1
  finite : (range p).Finite
  localConst : ∀ᵐ x ∂μ, ∀ᶠ y in 𝓝 x, p y = p x

namespace Stage
def g {μ : Measure E} (s : Stage μ) := gradient s.f
def energy {μ : Measure E} (s : Stage μ) := ∫ x, ‖s.g x‖^2 ∂μ
def active {μ : Measure E} (s : Stage μ) (δ : ℝ) := {x | ‖s.g x‖ < 1-2*δ}

structure Advances {μ : Measure E} (s t : Stage μ) (direction : E → E) (F : Set E) (δ A η : ℝ) : Prop where
  values : ∀ x, |t.f x - s.f x| ≤ A
  gradients : ∀ x, ‖t.g x - s.g x‖ ≤ 2*δ
  track : ∀ x, ‖(t.g x - t.p x) - (s.g x - s.p x)‖ ≤ 2*η
  orthogonal : ∀ x, ⟪direction (s.p x), t.p x - s.p x⟫_ℝ = 0
  frozen : ∀ x ∈ F, t.g x = s.g x
  increase : s.energy + δ^2 * μ.real (s.active δ) / 4 ≤ t.energy

theorem step {μ : Measure E} [IsFiniteMeasure μ] (s : Stage μ)
    (direction v : E → E) (hv : ∀ x, ‖v x‖ = 1) (ho : ∀ x, ⟪direction x,v x⟫_ℝ = 0)
    (F : Set E) (hF : IsClosed F) (hn : μ F = 0)
    {δ A η : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hη : 0 < η) (hle : η ≤ δ) :
    ∃ t : Stage μ, s.Advances t direction F δ A η := by
  classical
  let V := s.active δ
  have hV : IsOpen V := isOpen_lt (continuous_grad s.smooth).norm continuous_const
  obtain ⟨C⟩ := choose_corrugations μ s.p s.finite s.localConst v hv V F hV hF hn hδ hA hη
  obtain ⟨D⟩ := choose_change μ s.g (fun x => v (s.p x)) (continuous_grad s.smooth)
    (fun x => (s.short x).le) (fun x => hv _) V F C
  obtain ⟨q,_,hq,hfin,hloc⟩ := quantize μ D.continuous D.scalar hη
  let f := fun x => s.f x + D.w x
  let p := fun x => s.p x + q (D.r x) • v (s.p x)
  have hg (x : E) : gradient f x = s.g x + gradient D.w x :=
    grad_add (s.smooth.differentiable one_ne_zero x) (D.smooth.differentiable one_ne_zero x)
  have hgw (x : E) : ‖gradient D.w x‖ ≤ 2*δ := by
    calc
      _ ≤ ‖gradient D.w x - D.r x • v (s.p x)‖ + ‖D.r x • v (s.p x)‖ := norm_le_norm_sub_add _ _
      _ ≤ η+δ := by
        rw [norm_smul,Real.norm_eq_abs,hv,mul_one]
        exact add_le_add (D.error _) (D.scalar _)
      _ ≤ _ := by linarith
  have hshort (x : E) : ‖gradient f x‖ < 1 := by
    rw [hg]
    by_cases hx : x ∈ V
    · have hh : ‖s.g x‖ < 1-2*δ := hx
      exact (norm_add_le _ _).trans_lt (by linarith [hgw x])
    · simpa only [D.frozen x (Or.inl hx),add_zero,g] using s.short x
  have hp : (range p).Finite := by
    refine (s.finite.image2 (fun z (a : ℝ) => z+a • v z) hfin).subset ?_
    rintro _ ⟨x,rfl⟩
    exact mem_image2_of_mem (mem_range_self x) (mem_range_self x)
  have hl : ∀ᵐ x ∂μ, ∀ᶠ y in 𝓝 x, p y = p x := by
    filter_upwards [s.localConst,hloc] with x hx hy
    filter_upwards [hx,hy] with y he hq'
    simp [p,he,hq']
  let t : Stage μ := ⟨f,p,s.smooth.add D.smooth,s.compact.add D.compact,hshort,hp,hl⟩
  refine ⟨t,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro x
    simpa [t,f] using D.small x
  · intro x
    change ‖gradient f x - s.g x‖ ≤ _
    rw [hg,add_sub_cancel_left]
    exact hgw x
  · intro x
    change ‖(gradient f x - p x) - (s.g x - s.p x)‖ ≤ _
    rw [hg]
    have he : (s.g x + gradient D.w x - p x) - (s.g x - s.p x) =
        (gradient D.w x - D.r x • v (s.p x)) + (D.r x - q (D.r x)) • v (s.p x) := by
      dsimp [p];rw [sub_smul];abel
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs, hv,mul_one, abs_sub_comm]
    linarith [D.error x,hq (D.r x)]
  · intro x
    change ⟪direction (s.p x), s.p x + q (D.r x) • v (s.p x) - s.p x⟫_ℝ = 0
    rw [add_sub_cancel_left,real_inner_smul_right,ho,mul_zero]
  · intro x hx
    change gradient f x = s.g x
    rw [hg,D.frozen x (Or.inr hx),add_zero]
  · change s.energy + δ^2 * μ.real V / 4 ≤ ∫ x, ‖gradient f x‖^2 ∂μ
    simpa only [hg,energy] using D.energy

end Stage
end StrictEikonal
end
end

/-! Fast convergence of values on shrinking scales implies differentiability everywhere when the gradients converge pointwise. -/

section
open Set Metric Filter MeasureTheory Asymptotics
open scoped Topology

noncomputable section
namespace StrictEikonal

def decay (n : ℕ) : ℝ := (1/2 : ℝ)^n
theorem decay_pos (n : ℕ) : 0 < decay n := by unfold decay;positivity
theorem decay_next (n : ℕ) : decay (n+1) = decay n / 2 := by simp [decay,pow_succ,div_eq_mul_inv]
theorem decay_mono : Antitone decay := antitone_nat_of_succ_le (fun n => by rw [decay_next];linarith [decay_pos n])
theorem decay_lim : Tendsto decay atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem value_limit {X : Type*} (f : ℕ → X → ℝ) (R : ℕ → ℝ) (hm : Antitone R)
    (hb : ∀ n x, |f (n+1) x - f n x| ≤ R n * decay n/2) :
    ∃ g : X → ℝ, ∀ n x, |g x-f n x| ≤ R n*decay n := by
  have hi (n k : ℕ) (x : X) : dist (f (n+k) x) (f (n+(k+1)) x) ≤ (R n*decay n/2) * (1/2:ℝ)^k := by
    rw [dist_comm,Real.dist_eq]
    calc
      _ ≤ R (n+k) * decay (n+k)/2 := hb (n+k) x
      _ ≤ R n * decay (n+k)/2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hm (Nat.le_add_right n k)) (decay_pos _).le) (by norm_num)
      _ = _ := by rw [decay, pow_add];unfold decay;ring
  have hc (x : X) : CauchySeq (fun n => f n x) :=
    cauchySeq_of_le_geometric (1/2) _ (by norm_num) (by simpa only [Nat.zero_add] using fun k => hi 0 k x)
  let g := fun x => limUnder atTop (fun n => f n x)
  have hlim (x : X) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) := (hc x).tendsto_limUnder
  refine ⟨g,fun n x => ?_⟩
  have hl : Tendsto (fun k => f (n+k) x) atTop (𝓝 (g x)) :=
    by simpa only [Nat.add_comm n] using (tendsto_add_atTop_iff_nat n).2 (hlim x)
  have hh := dist_le_of_le_geometric_of_tendsto₀ (1/2) _ (by norm_num) (hi n · x) hl
  rw [Nat.add_zero,dist_comm,Real.dist_eq] at hh
  convert hh using 1;ring

theorem bracket (R : ℕ → ℝ) (hm : Antitone R) (hR : Tendsto R atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) (N : ℕ) (hN : a < R N) :
    ∃ n ≥ N, R (n+1) ≤ a ∧ a < R n := by
  obtain ⟨m,hm'⟩ := (hR.eventually_lt_const ha).exists
  have hex : ∃ i, R i ≤ a := ⟨m,hm'.le⟩
  let k := Nat.find hex
  have hk : R k ≤ a := Nat.find_spec hex
  have hNk : N < k := by
    by_contra! hn
    exact hN.not_ge (le_trans (hm hn) hk)
  have hp : k - 1 < k := by omega
  have hprev := Nat.find_min hex hp
  refine ⟨k-1,by omega,?_,lt_of_not_ge hprev⟩
  rwa [show k-1+1 = k by omega]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem glue_derivative (f : ℕ → E → ℝ) (F : E → ℝ) (L : E → E →L[ℝ] ℝ)
    (R b : ℕ → ℝ) (hp : ∀ n, 0 < R n) (hm : Antitone R) (hR : Tendsto R atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) (hd : ∀ n, Differentiable ℝ (f n))
    (hder : ∀ x, Tendsto (fun n => fderiv ℝ (f n) x) atTop (𝓝 (L x)))
    (hsmall : ∀ n x y, dist y x < R n → ‖fderiv ℝ (f n) y - fderiv ℝ (f n) x‖ ≤ decay n)
    (hstep : ∀ n x, ‖fderiv ℝ (f (n+1)) x - fderiv ℝ (f n) x‖ ≤ b n)
    (hval : ∀ n x, |F x - f n x| ≤ R n*decay n) : ∀ x, HasFDerivAt F (L x) x := by
  intro x
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  have hloc : Tendsto (fun n => ‖fderiv ℝ (f n) x - L x‖) atTop (𝓝 0) := by
    simpa using ((hder x).sub_const (L x)).norm
  have ht : Tendsto (fun n => 3*decay n + b n + ‖fderiv ℝ (f n) x - L x‖) atTop (𝓝 0) := by
    simpa using (((decay_lim.const_mul 3).add hb).add hloc)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  filter_upwards [Metric.ball_mem_nhds (0:E) (hp N)] with h hh
  by_cases hz : h = 0
  · simp [hz]
  have hpos := norm_pos_iff.mpr hz
  have hlt : ‖h‖ < R N := by simpa [Metric.mem_ball] using hh
  obtain ⟨n,hn,hlo,hhi⟩ := bracket R hm hR hpos N hlt
  let y := x+h
  have hxy : y-x = h := by dsimp [y];abel
  have hy : y ∈ Metric.ball x (R n) := by simpa [Metric.mem_ball,dist_eq_norm,hxy] using hhi
  have hlin := (convex_ball x (R n)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hd n z) (fun z hz => hsmall n x z hz) (Metric.mem_ball_self (hp n)) hy
  rw [hxy,Real.norm_eq_abs] at hlin
  have hdiff (z : E) := (hd (n+1) z).sub (hd n z)
  have hincr := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (f := fun z => f (n+1) z-f n z) (fun z _ => hdiff z) (fun z _ => by
      rw [fderiv_fun_sub (hd (n+1) z) (hd n z)];exact hstep n z) (mem_univ x) (mem_univ y)
  rw [hxy,Real.norm_eq_abs] at hincr
  have hop : |fderiv ℝ (f n) x h - L x h| ≤ ‖fderiv ℝ (f n) x - L x‖ * ‖h‖ :=
    (fderiv ℝ (f n) x - L x).le_opNorm h
  have htail : R (n+1)*decay (n+1) ≤ ‖h‖ * decay n :=
    mul_le_mul hlo (decay_mono (Nat.le_succ n)) (decay_pos _).le (norm_nonneg _)
  change |F y - F x - L x h| ≤ ε * ‖h‖
  have ea := abs_le.mp ((hval (n+1) x).trans htail)
  have eb := abs_le.mp ((hval (n+1) y).trans htail)
  have ec := abs_le.mp hlin
  have ed := abs_le.mp hincr
  have ee := abs_le.mp hop
  have ef := mul_le_mul_of_nonneg_right (hN n hn).le (norm_nonneg h)
  apply abs_le.mpr
  constructor <;> linarith
end StrictEikonal
end
end

/-! Divergence of the harmonic series forces unit norm almost everywhere in the limiting gradient. -/

section
open Set Filter MeasureTheory
open scoped Topology

noncomputable section
namespace StrictEikonal

private theorem bounded_growth {e : ℕ → ℝ} {B c : ℝ} {N : ℕ} (hc : 0 < c)
    (hb : ∀ n, e n ≤ B) (h : ∀ n ≥ N, e n + c / (n+1) ≤ e (n+1)) : False := by
  let H := fun n : ℕ => ∑ i ∈ Finset.range n, (1 / ((i : ℝ)+1))
  have hH : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hs (n : ℕ) : H (n+1) = H n + 1 / (n+1) := Finset.sum_range_succ ..
  have hi (n : ℕ) (hn : N ≤ n) : e N + c*(H n - H N) ≤ e n := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [hs]
      have hw := h n hn
      rw [div_eq_mul_one_div] at hw
      linarith
  have hev := (hH.eventually_gt_atTop ((B-e N)/c + H N)).and (eventually_ge_atTop N)
  obtain ⟨n, hn, hn'⟩ := hev.exists
  have hh : (B-e N)/c < H n-H N := by linarith
  have hh' := (div_lt_iff₀ hc).mp hh
  linarith [hi n hn',hb n]

theorem energy_excludes_eventual {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (bad : ℕ → Set X) (e : ℕ → ℝ) (B : ℝ)
    (hb : ∀ n, e n ≤ B)
    (hg : ∀ n, e n + μ.real (bad n) / (4 * (n+1)) ≤ e (n+1)) :
    ∀ᵐ x ∂μ, ¬ (∀ᶠ n in atTop, x ∈ bad n) := by
  let tails := fun N : ℕ => {x | ∀ n ≥ N, x ∈ bad n}
  have hz (N : ℕ) : μ (tails N) = 0 := by
    by_contra hno
    have hr : 0 < μ.real (tails N) := ENNReal.toReal_pos hno (measure_ne_top _ _)
    apply bounded_growth (e := e) (N := N) (c := μ.real (tails N)/4) (by positivity) hb
    intro n hn
    have hm : μ.real (tails N) ≤ μ.real (bad n) :=
      measureReal_mono fun x hx => hx n hn
    have hden : 0 < (n : ℝ)+1 := by positivity
    calc
      e n + μ.real (tails N) / 4 / (n+1) = e n + μ.real (tails N) / (4*(n+1)) := by rw [div_div]
      _ ≤ e n + μ.real (bad n) / (4 * (n+1)) := by gcongr
      _ ≤ e (n+1) := hg n
  have hu : μ (⋃ N, tails N) = 0 := measure_iUnion_null hz
  filter_upwards [compl_mem_ae_iff.mpr hu] with x hx he
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  exact hx (mem_iUnion.mpr ⟨N,hN⟩)

def stepSize (n : ℕ) : ℝ := (Real.sqrt ((n : ℝ)+1))⁻¹

theorem stepSize_pos (n : ℕ) : 0 < stepSize n := by unfold stepSize; positivity

theorem stepSize_sq (n : ℕ) : stepSize n ^ 2 = 1 / ((n : ℝ) + 1) := by
  simp [stepSize, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1)]

theorem stepSize_tendsto : Tendsto stepSize atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  apply Real.tendsto_sqrt_atTop.comp
  exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

theorem saturate {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) [IsFiniteMeasure μ] (G : ℕ → X → E) (g : X → E) (e : ℕ → ℝ) (B : ℝ)
    (hlim : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x)))
    (hball : ∀ n x, ‖G n x‖ ≤ 1) (he : ∀ n, e n ≤ B)
    (hg : ∀ n, e n + μ.real {x | ‖G n x‖ < 1-2*stepSize n} / (4*(n+1)) ≤ e (n+1)) :
    ∀ᵐ x ∂μ, ‖g x‖ = 1 := by
  filter_upwards [energy_excludes_eventual μ _ e B he hg] with x hx
  have hle : ‖g x‖ ≤ 1 := le_of_tendsto ((hlim x).norm) (.of_forall (fun n => hball n x))
  by_contra hne
  have hlt := lt_of_le_of_ne hle hne
  have hl : Tendsto (fun n => ‖G n x‖ + 2*stepSize n) atTop (𝓝 (‖g x‖)) := by
    simpa using ((hlim x).norm.add (stepSize_tendsto.const_mul 2))
  apply hx
  filter_upwards [hl.eventually_lt_const hlt] with n hn
  linarith

end StrictEikonal
end
end

/-! Euclidean perpendicular directions, a frame enclosing all plays, and a sequence of null coordinate faces. -/

section
open Set Metric Filter MeasureTheory Module
open scoped Topology InnerProductSpace

noncomputable section
namespace StrictEikonal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem perpendicular_unit (h : 2 ≤ finrank ℝ E) (u : E) :
    ∃ v : E, ‖v‖ = 1 ∧ ⟪u,v⟫_ℝ = 0 := by
  let K := ℝ ∙ u
  classical
  have hk : finrank ℝ K ≤ 1 := (finrank_span_le_card ({u} : Set E)).trans (by simp)
  have hd := K.finrank_add_finrank_orthogonal
  let : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨w,hw⟩ := exists_norm_eq Kᗮ (zero_le_one : (0:ℝ) ≤ 1)
  exact ⟨w,hw,Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property⟩

theorem enclosing_frame (h : 2 ≤ finrank ℝ E) : ∃ T : Frame E, ∀ x, ‖x‖ ≤ 2 → T.contains x := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨a,ha⟩ := exists_norm_eq E (by norm_num : (0:ℝ) ≤ 3)
  let K : ConvexBody E := ⟨{a},convex_singleton a,isCompact_singleton,singleton_nonempty a⟩
  let L : ConvexBody E := ⟨closedBall 0 4,convex_closedBall _ _,isCompact_closedBall _ _,
    ⟨0,mem_closedBall_self (by norm_num)⟩⟩
  have hKL : K ≤ L := by
    rintro x (hx : x ∈ ({a} : Set E))
    change dist x 0 ≤ 4
    simpa [mem_singleton_iff.mp hx,ha] using (by norm_num : (3:ℝ) ≤ 4)
  refine ⟨⟨K,L,hKL⟩,fun x hx => ⟨?_,?_⟩⟩
  · change dist x 0 ≤ 4
    simpa using (by linarith : ‖x‖ ≤ 4)
  · intro ha'
    change x ∈ ({a} : Set E) at ha'
    rw [mem_singleton_iff.mp ha',ha] at hx
    norm_num at hx

theorem coordinate_null {n : ℕ} (i : Fin n) (q : ℚ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) {x | x i = (q:ℝ)} = 0 := by
  let S := {x : Fin n → ℝ | x i = (q:ℝ)}
  have hm : MeasurableSet S := isClosed_eq (continuous_apply i) continuous_const |>.measurableSet
  have he : volume S = 0 := Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i (q:ℝ)
  have h := (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hm.nullMeasurableSet
  exact h.trans he

theorem frozen_sets {n : ℕ} (h : 2 ≤ n) :
    ∃ F : ℕ → Set (EuclideanSpace ℝ (Fin n)), (∀ k, IsClosed (F k)) ∧
    (∀ k, volume (F k) = 0) ∧ Monotone F ∧
    ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (q : ℚ), x i = (q:ℝ) → ∃ k, x ∈ F k := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (Fin n × ℚ)
  let H := fun k : ℕ => {x : EuclideanSpace ℝ (Fin n) | x (e k).1 = ((e k).2:ℝ)}
  let F := fun k : ℕ => ⋃ i : Fin k, H i.val
  have hl (k : ℕ) : IsClosed (H k) := isClosed_eq (PiLp.continuous_apply _ _ _) continuous_const
  refine ⟨F,fun k => isClosed_iUnion_of_finite fun i => hl _,fun k => measure_iUnion_null
    (fun i : Fin k => coordinate_null (e i.val).1 (e i.val).2),?_,?_⟩
  · intro j k hjk x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨i.val,lt_of_lt_of_le i.isLt hjk⟩,hi⟩
  · intro x i q hx
    obtain ⟨k,hk⟩ := he (i,q)
    exact ⟨k+1,mem_iUnion.mpr ⟨⟨k,Nat.lt_succ_self _⟩,by simpa [H,hk] using hx⟩⟩
end StrictEikonal
end
end

/-! Iterate, choosing a uniform derivative-continuity scale after each new smooth function is built. -/

section
open Set Metric Filter MeasureTheory
open scoped Topology InnerProductSpace

noncomputable section
namespace StrictEikonal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def tolerance (n : ℕ) := min (decay n / 8) (stepSize n)
theorem tolerance_pos (n : ℕ) : 0 < tolerance n := lt_min (by linarith [decay_pos n]) (stepSize_pos n)

structure Scaled (μ : Measure E) (n : ℕ) extends Stage μ where
  R : ℝ
  pos : 0 < R
  cap : R ≤ decay n
  modulus : ∀ x y, dist y x < R → ‖fderiv ℝ f y-fderiv ℝ f x‖ ≤ decay n

namespace Scaled
def start (μ : Measure E) : Scaled μ 0 where
  f := fun _ => 0
  p := fun _ => 0
  smooth := contDiff_const
  compact := HasCompactSupport.zero
  short := by simp [gradient]
  finite := by simp
  localConst := by simp
  R := 1
  pos := zero_lt_one
  cap := by simp [decay]
  modulus := by simp [decay]

theorem successor {μ : Measure E} [IsFiniteMeasure μ] {n : ℕ} (s : Scaled μ n)
    (direction v : E → E) (hv : ∀ x, ‖v x‖ = 1) (ho : ∀ x, ⟪direction x,v x⟫_ℝ = 0)
    (F : Set E) (hF : IsClosed F) (hn : μ F = 0) :
    ∃ t : Scaled μ (n+1), t.R ≤ s.R ∧
      s.toStage.Advances t.toStage direction F (stepSize n) (s.R * decay n/2) (tolerance n) := by
  obtain ⟨t,ht⟩ := s.toStage.step (A := s.R*decay n/2) direction v hv ho F hF hn (stepSize_pos n)
    (div_pos (mul_pos s.pos (decay_pos _)) (by norm_num)) (tolerance_pos n) (min_le_right _ _)
  have hu := (t.compact.fderiv ℝ).uniformContinuous_of_continuous (t.smooth.continuous_fderiv one_ne_zero)
  obtain ⟨r,hr,hmod⟩ := Metric.uniformContinuous_iff.mp hu (decay (n+1)) (decay_pos _)
  let R := min r (min s.R (decay (n+1)))
  have hm (x y : E) (hxy : dist y x < R) :
      ‖fderiv ℝ t.f y - fderiv ℝ t.f x‖ ≤ decay (n+1) := by
    exact (by simpa only [dist_eq_norm] using (hmod (lt_of_lt_of_le hxy (min_le_left _ _))).le)
  exact ⟨⟨t,R,lt_min hr (lt_min s.pos (decay_pos _)),(min_le_right _ _).trans (min_le_right _ _),hm⟩,
    (min_le_right _ _).trans (min_le_left _ _),ht⟩

theorem build (μ : Measure E) [IsFiniteMeasure μ] (D V : ℕ → E → E) (hv : ∀ n x, ‖V n x‖ = 1)
    (ho : ∀ n x, ⟪D n x,V n x⟫_ℝ = 0) (F : ℕ → Set E) (hF : ∀ n, IsClosed (F n))
    (hn : ∀ n, μ (F n) = 0) :
    ∃ s : (n : ℕ) → Scaled μ n, s 0 = start μ ∧ Antitone (fun n => (s n).R) ∧
      ∀ n, (s n).toStage.Advances (s (n+1)).toStage (D n) (F n)
        (stepSize n) ((s n).R * decay n/2) (tolerance n) := by
  let next := fun (n : ℕ) (s : Scaled μ n) => s.successor (D n) (V n) (hv n) (ho n) (F n) (hF n) (hn n)
  let s : (n : ℕ) → Scaled μ n := fun n => Nat.recOn n (start μ) (fun k t => (next k t).choose)
  exact ⟨s,rfl,antitone_nat_of_succ_le (fun n => (next n (s n)).choose_spec.1),
    fun n => (next n (s n)).choose_spec.2⟩

end Scaled
end StrictEikonal
end
end

/-! Control the approximation error, identify the limiting derivative, and keep gradients strictly short on the frozen faces. -/

section
open Set Metric Filter MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace

noncomputable section
namespace StrictEikonal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
theorem track_limit {μ : Measure E} (T : Frame E) (hT : ∀ x, ‖x‖ ≤ 2 → T.contains x)
    (s : (n : ℕ) → Scaled μ n) (hz : s 0 = Scaled.start μ) (F : ℕ → Set E)
    (step : ∀ n, (s n).toStage.Advances (s (n+1)).toStage (T.tactic n) (F n)
       (stepSize n) ((s n).R*decay n/2) (tolerance n)) :
    ∃ g : E → E, ∀ x, Tendsto (fun n => (s n).toStage.g x) atTop (𝓝 (g x)) := by
  let err := fun n x => (s n).toStage.g x - (s n).p x
  have hinc (n : ℕ) (x : E) : ‖err (n+1) x - err n x‖ ≤ decay n/4 := by
    apply (step n).track x |>.trans
    linarith [show tolerance n ≤ decay n/8 from min_le_left _ _]
  have hbound (n : ℕ) (x : E) : ‖err n x‖ ≤ (1-decay n)/2 := by
    induction n with
    | zero => simp [err,hz,Scaled.start,Stage.g,gradient,decay]
    | succ n ih =>
      rw [decay_next]
      linarith [norm_le_norm_sub_add (err (n+1) x) (err n x),hinc n x]
  have hc (x : E) : CauchySeq (fun n => err n x) := by
    apply cauchySeq_of_le_geometric (1/2) (1/4) (by norm_num)
    intro n
    rw [dist_comm,dist_eq_norm]
    calc
      _ ≤ decay n/4 := hinc n x
      _ = _ := by unfold decay;ring
  have hp (x : E) : CauchySeq (fun n => (s n).p x) := by
    apply T.tactic_wins
    · intro n
      apply hT
      have h := norm_le_norm_sub_add ((s n).p x) ((s n).toStage.g x)
      rw [norm_sub_rev] at h
      have hb := hbound n x
      change ‖(s n).toStage.g x - (s n).p x‖ ≤ _ at hb
      have hs : ‖(s n).toStage.g x‖ < 1 := (s n).short x
      linarith [decay_pos n]
    · intro n
      exact (step n).orthogonal x |>.ge
  let g := fun x => limUnder atTop (fun n => err n x) + limUnder atTop (fun n => (s n).p x)
  refine ⟨g,fun x => ?_⟩
  simpa only [err,sub_add_cancel] using (hc x).tendsto_limUnder.add (hp x).tendsto_limUnder

omit [BorelSpace E] in
theorem realize {μ : Measure E} [IsFiniteMeasure μ] (s : (n : ℕ) → Scaled μ n)
    (hR : Antitone (fun n => (s n).R)) (D : ℕ → E → E) (F : ℕ → Set E) (hmF : Monotone F)
    (step : ∀ n, (s n).toStage.Advances (s (n+1)).toStage (D n) (F n)
       (stepSize n) ((s n).R*decay n/2) (tolerance n))
    (g : E → E) (hl : ∀ x, Tendsto (fun n => (s n).toStage.g x) atTop (𝓝 (g x))) :
    ∃ f : E → ℝ, Differentiable ℝ f ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ 1) ∧
      (∀ᵐ x ∂μ, ‖fderiv ℝ f x‖ = 1) ∧
      ∀ x, (∃ n, x ∈ F n) → ‖fderiv ℝ f x‖ < 1 := by
  obtain ⟨f,hval⟩ := value_limit (fun n => (s n).f) _ hR (fun n => (step n).values)
  have hRlim : Tendsto (fun n => (s n).R) atTop (𝓝 0) :=
    squeeze_zero (fun n => (s n).pos.le) (fun n => (s n).cap) decay_lim
  have hmap (n : ℕ) (x : E) : (toDual ℝ E) ((s n).toStage.g x) = fderiv ℝ (s n).f x :=
    toDual_gradient
  have hdf (x : E) : Tendsto (fun n => fderiv ℝ (s n).f x) atTop (𝓝 (toDual ℝ E (g x))) := by
    simpa only [← hmap,Function.comp_apply,Function.comp_def] using (toDual ℝ E).continuous.continuousAt.tendsto.comp (hl x)
  have hdelta (n : ℕ) (x : E) :
       ‖fderiv ℝ (s (n+1)).f x - fderiv ℝ (s n).f x‖ ≤ 2*stepSize n := by
    rw [← hmap,← hmap,← map_sub,(toDual ℝ E).norm_map]
    exact (step n).gradients x
  have hd := glue_derivative (fun n => (s n).f) f (fun x => (toDual ℝ E) (g x))
    _ (fun n => 2*stepSize n) (fun n => (s n).pos) hR hRlim (by simpa using stepSize_tendsto.const_mul 2)
    (fun n => (s n).smooth.differentiable one_ne_zero) hdf (fun n => (s n).modulus) hdelta hval
  have hn (x : E) : ‖fderiv ℝ f x‖ = ‖g x‖ := by rw [(hd x).fderiv,(toDual ℝ E).norm_map]
  have he (n : ℕ) : (s n).toStage.energy ≤ μ.real univ := by
    have ht := integral_mono_of_nonneg (μ := μ) (f := fun x => ‖(s n).toStage.g x‖^2)
      (g := fun _ => (1:ℝ)) (.of_forall (fun _ => sq_nonneg _)) (integrable_const 1)
      (.of_forall (fun x => by
        have hs : ‖(s n).toStage.g x‖ < 1 := (s n).short x
        nlinarith [norm_nonneg ((s n).toStage.g x)]))
    simpa [Stage.energy] using ht
  have hs := saturate μ (fun n => (s n).toStage.g) g (fun n => (s n).toStage.energy)
    (μ.real univ) hl (fun n x => ((s n).short x).le) he (fun n => by
      have hi := (step n).increase
      rw [stepSize_sq] at hi
      convert hi using 1
      unfold Stage.active
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring)
  refine ⟨f,fun x => (hd x).differentiableAt,fun x => ?_,?_,?_⟩
  · rw [hn]
    exact le_of_tendsto (hl x).norm (.of_forall (fun n => ((s n).short x).le))
  · simpa only [hn] using hs
  · rintro x ⟨N,hN⟩
    have const (n : ℕ) (hn : N ≤ n) : (s n).toStage.g x = (s N).toStage.g x := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ k hk ih => exact ((step k).frozen x (hmF hk hN)).trans ih
    have hlim : Tendsto (fun n => (s n).toStage.g x) atTop (𝓝 ((s N).toStage.g x)) :=
      Filter.EventuallyEq.tendsto (f := fun n => (s n).toStage.g x) ((eventually_ge_atTop N).mono const)
    rw [hn,tendsto_nhds_unique (hl x) hlim]
    exact (s N).short x
end StrictEikonal
end
end

/-! Apply the construction with a finite measure equivalent to Lebesgue measure. -/

section
open Set Metric Filter MeasureTheory Module
open scoped Topology InnerProductSpace

namespace StrictEikonal
theorem exists_strict_eikonal (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, Differentiable ℝ f ∧
      (∀ᵐ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ f x‖ = 1) ∧
      ∀ x y : EuclideanSpace ℝ (Fin n), x ≠ y → |f x - f y| < dist x y := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ := (volume : Measure E).toFinite
  have hdim : 2 ≤ finrank ℝ E := by simpa [E] using hn
  obtain ⟨T,hT⟩ := enclosing_frame hdim
  choose V hv ho using fun (k : ℕ) (z : E) => perpendicular_unit hdim (T.tactic k z)
  obtain ⟨F,hcl,hnull,hmF,hfaces⟩ := frozen_sets hn
  have hnμ (k : ℕ) : μ (F k) = 0 := toFinite_absolutelyContinuous volume (hnull k)
  obtain ⟨s,hzero,hR,hstep⟩ := Scaled.build μ T.tactic V hv ho F hcl hnμ
  obtain ⟨g,hg⟩ := track_limit T hT s hzero F hstep
  obtain ⟨f,hf,hb,ha,hfr⟩ := realize s hR T.tactic F hmF hstep g hg
  refine ⟨f,hf,(absolutelyContinuous_toFinite volume).ae_le ha,strict_of_rational_faces hf hb ?_⟩
  exact fun x i q hx => hfr x (hfaces x i q hx)
end StrictEikonal
end

theorem OMA.solution : type_of% @OMA.S_mo_483107.main :=
  StrictEikonal.exists_strict_eikonal
