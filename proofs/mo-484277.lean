import OMAStatements.S_mo_484277
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Ring

open OMA.S_mo_484277 Finset
namespace DiskPath
variable {n : ℕ}

lemma orders_ne (n : ℕ) : (orders n).Nonempty :=
  ⟨List.finRange n, List.mem_toFinset.mpr (List.mem_permutations.mpr (.refl _))⟩

lemma continuity (l : List (Fin n)) :
    Continuous fun p : Config n => travel (l.map p) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    cases l with
    | nil => exact continuous_const
    | cons b l =>
      exact ((continuous_apply a).dist (continuous_apply b)).add ih

lemma cost_cont : Continuous (cost (n := n)) := by
  exact Continuous.finset_inf'_apply (f := fun l (p : Config n) => travel (l.map p))
    (orders_ne n) (fun l _ => continuity l)

lemma detour {a z b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hz : ‖z‖ = 1) (hna : z ≠ a) (hnb : z ≠ b) :
    dist a b < dist a z + dist z b := by
  apply dist_lt_dist_add_dist_iff.mpr
  intro h
  have h' : Sbtw ℝ a z b := ⟨h,hna,hnb⟩
  have hs := h'.dist_lt_max_dist 0
  simp only [dist_zero_right,hz] at hs
  exact (not_lt_of_ge (max_le ha hb)) hs

lemma optimum (n : ℕ) : ∃ p : Config n, best p := by
  let S : Set (Config n) := Set.pi Set.univ (fun _ => Metric.closedBall (0:ℂ) 1)
  have hc : IsCompact S := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  have he (p : Config n) : p ∈ S ↔ valid p := by
    simp [S,Set.mem_pi,Metric.mem_closedBall,valid]
  obtain ⟨p,hp,h⟩ := hc.exists_isMaxOn
    ⟨fun _ => 0,(he _).mpr (fun _ => by simp)⟩ cost_cont.continuousOn
  exact ⟨p,(he p).mp hp,fun q hq => h ((he q).mpr hq)⟩

lemma unused (p : Config n) : ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ i, z ≠ p i := by
  obtain ⟨x,hx,hn⟩ := (Set.Ioo_infinite (zero_lt_one : (0:ℝ) < 1)).exists_notMem_finite
    (Set.finite_range fun i => (p i).re)
  let z : ℂ := ⟨x,Real.sqrt (1-x^2)⟩
  have hs : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  have he : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change x*x + Real.sqrt (1-x^2)*Real.sqrt (1-x^2) = 1
    rw [Real.mul_self_sqrt hs]
    ring
  exact ⟨z,by nlinarith [norm_nonneg z],fun i hi => hn ⟨i,congrArg Complex.re hi.symm⟩⟩

lemma duplicate (x : ℂ) (l r : List ℂ) :
    travel (l ++ x :: x :: r) = travel (l ++ x :: r) := by
  induction l with
  | nil => simp [travel]
  | cons a l ih =>
    cases l with
    | nil => simp [travel]
    | cons b l =>
      exact congrArg (dist a b + ·) ih

lemma skip {z : ℂ} (hz : ‖z‖ = 1) (l r : List ℂ)
    (hv : ∀ x ∈ l ++ r, ‖x‖ ≤ 1 ∧ z ≠ x) (hne : l ++ r ≠ []) :
    travel (l ++ r) < travel (l ++ z :: r) := by
  induction l with
  | nil =>
    cases r with
    | nil => exact False.elim (hne rfl)
    | cons a r =>
      have h := (hv a (by simp)).2
      exact lt_add_of_pos_left _ (dist_pos.mpr h)
  | cons a l ih =>
    have ha := hv a (by simp)
    cases l with
    | nil =>
      cases r with
      | nil => simpa [travel] using dist_pos.mpr ha.2.symm
      | cons b r =>
        have hb := hv b (by simp)
        have h := detour ha.1 hb.1 hz ha.2 hb.2
        change dist a b + travel (b :: r) < dist a z + (dist z b + travel (b :: r))
        linarith
    | cons b l =>
      exact add_lt_add_right (ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) (by simp)) _


lemma tour (p : Config n) : ∃ l ∈ orders n, cost p = travel (l.map p) :=
  exists_mem_eq_inf' (orders_ne n) fun l => travel (l.map p)

lemma minTour (p : Config n) {l : List ℂ} (h : l.Perm ((List.finRange n).map p)) :
    cost p ≤ travel l := by
  have he := List.mem_permutations.mpr h
  rw [← List.map_permutations] at he
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp he
  exact inf'_le (fun m : List (Fin n) => travel (m.map p)) (List.mem_toFinset.mpr hm)

lemma distinct {p : Config n} (hp : best p) : Function.Injective p := by
  intro i j hij
  by_contra hne
  obtain ⟨z,hz,hn⟩ := unused p
  let q : Config n := Function.update p i z
  have hq : valid q := by
    intro t
    by_cases ht : t = i
    · simp [q,ht,hz]
    · simpa [q,ht] using hp.1 t
  obtain ⟨l,hl,hcost⟩ := tour q
  have hperm := List.mem_permutations.mp (List.mem_toFinset.mp hl)
  have hi : i ∈ l := hperm.mem_iff.mpr (by simp)
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hi
  have h : (i :: (a ++ b)).Perm (List.finRange n) :=
    List.perm_middle.symm.trans hperm
  have hd : i ∉ a ++ b :=
    (List.nodup_cons.mp (h.nodup_iff.mpr (List.nodup_finRange n))).1
  have hj : j ∈ a ++ b := (List.mem_cons.mp (h.mem_iff.mpr (by simp))).resolve_left (Ne.symm hne)
  have hmap : (a ++ b).map q = (a ++ b).map p := by
    apply List.map_congr_left
    intro t ht
    have e : t ≠ i := fun e => hd (e ▸ ht)
    exact Function.update_of_ne e _ _
  simp only [List.map_append] at hmap
  obtain ⟨ha,hb⟩ : a.map q = a.map p ∧ b.map q = b.map p := by
    apply List.append_inj hmap
    simp
  rw [List.map_append,List.map_cons,ha,hb,show q i = z by simp [q]] at hcost
  have hm : p i ∈ a.map p ++ b.map p := by
    rw [← List.map_append]
    exact List.mem_map.mpr ⟨j,hj,hij.symm⟩
  have hv : ∀ x ∈ a.map p ++ b.map p, ‖x‖ ≤ 1 ∧ z ≠ x := by
    rw [← List.map_append]
    intro x hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨hp.1 t,hn t⟩
  have hlt := skip hz _ _ hv (List.ne_nil_of_mem hm)
  have hle : cost p ≤ travel (a.map p ++ b.map p) := by
    obtain ⟨u,v,he⟩ := List.append_of_mem hm
    rw [he, ← duplicate]
    apply minTour
    apply List.perm_middle.trans
    rw [← he,← List.map_append]
    exact h.map p
  exact (not_lt_of_ge (hp.2 q hq)) (hcost.symm ▸ hle.trans_lt hlt)


lemma roundCoord {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ a : Digit k, |coord k a| ≤ |x| ∧ |x - coord k a| ≤ 1 / (k : ℝ) := by
  have h : 0 < (k : ℝ) := by exact_mod_cast hk
  let t : Fin (k+1) := ⟨⌊|x| * k⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
    (by simpa using mul_le_mul_of_nonneg_right hx h.le))⟩
  have ht : (t.val : ℝ) / k ≤ |x| := (div_le_iff₀ h).mpr
    (Nat.floor_le (mul_nonneg (abs_nonneg x) h.le))
  have hn : 0 ≤ (t.val : ℝ) / k := div_nonneg (Nat.cast_nonneg _) h.le
  have hlt : |x| - (t.val : ℝ) / k ≤ 1 / k := by
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ h,add_comm]
    exact (Nat.lt_floor_add_one _).le
  rcases le_total 0 x with hp|hp
  · refine ⟨(false,t),?_⟩
    rw [abs_of_nonneg hp] at *
    simpa [coord,abs_of_nonneg hn,abs_of_nonneg (sub_nonneg.mpr ht)] using And.intro ht hlt
  refine ⟨(true,t),?_⟩
  rw [abs_of_nonpos hp] at ht hlt ⊢
  simp only [coord,if_true,neg_div,abs_neg,abs_of_nonneg hn]
  exact ⟨ht,abs_le.mpr ⟨by linarith,by linarith [one_div_pos.mpr h]⟩⟩

lemma roundPoint {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ a, dist z (point k a) ≤ 2 / k := by
  obtain ⟨x,hx,hx'⟩ := roundCoord hk ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨y,hy,hy'⟩ := roundCoord hk ((Complex.abs_im_le_norm z).trans hz)
  let w : ℂ := ⟨coord k x, coord k y⟩
  have hle : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    exact add_le_add (by simpa [w,sq] using (sq_le_sq.mpr hx))
      (by simpa [w,sq] using (sq_le_sq.mpr hy))
  have hw : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg z]
  refine ⟨(x,y),?_⟩
  rw [show point k (x,y) = w from if_pos hw,dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,w]
  exact (add_le_add hx' hy').trans (by rw [← add_div,one_add_one_eq_two])

lemma perturb (p q : Config n) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ i, dist (p i) (q i) ≤ ε) (l : List (Fin n)) :
    travel (l.map p) ≤ travel (l.map q) + 2 * l.length * ε := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp [travel,he]
    | cons b l =>
      have hd := dist_triangle4 (p a) (q a) (q b) (p b)
      rw [dist_comm (q b)] at hd
      simp only [List.map_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
      rw [travel]
      conv_rhs => lhs; rw [travel]
      linarith [h a,h b]


lemma estimate {p : Config n} (hp : best p) (k : ℕ) (hk : 0 < k) :
    grid n k ≤ cost p ∧ cost p ≤ grid n k + 4 * n / k := by
  constructor
  · apply Finset.sup'_le
    intro f _
    apply hp.2
    intro i
    simp only [Function.comp_apply, point]
    split
    · assumption
    · simp
  choose f hf using fun i => roundPoint hk (hp.1 i)
  let q : Config n := point k ∘ f
  have hq : cost q ≤ grid n k :=
    Finset.le_sup' (fun g => cost (point k ∘ g)) (mem_univ f)
  obtain ⟨l,hl,he⟩ := tour q
  have hp' : cost p ≤ travel (l.map p) :=
    inf'_le (fun m : List (Fin n) => travel (m.map p)) hl
  have len := (List.mem_permutations.mp (List.mem_toFinset.mp hl)).length_eq
  rw [List.length_finRange] at len
  have ht := perturb p q (ε := 2 / k) (by positivity) hf l
  rw [len,← he] at ht
  apply (hp'.trans ht).trans
  rw [show 2 * (n : ℝ) * (2 / k) = 4 * n / k by ring]
  exact add_le_add_left hq _

end DiskPath

theorem OMA.solution : type_of% @OMA.S_mo_484277.main := by
  intro n _
  exact ⟨DiskPath.optimum n,fun _ hp => ⟨DiskPath.distinct hp,DiskPath.estimate hp⟩⟩

