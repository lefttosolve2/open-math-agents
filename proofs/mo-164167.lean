import OMAStatements.S_mo_164167
import Mathlib

-- Problem: mo-164167
-- Upstream: https://mathoverflow.net/questions/164167
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Matrix


open OMA.S_mo_164167
namespace OMA.Aux_mo_164167
open Metric
open scoped Matrix.Norms.Elementwise Pointwise

lemma compactU : IsCompact (unitaryGroup (Fin 2) ℂ : Set Mat) := by
  have hc : IsClosed (unitary Mat : Set Mat) := isClosed_unitary
  apply (isCompact_closedBall (0 : Mat) 1).of_isClosed_subset hc
  intro x hx
  simpa using entrywise_sup_norm_bound_of_unitary hx

lemma decomp (Z : Mat) : ∃! P : Mat × Mat, star P.1 = -P.1 ∧ star P.2 = -P.2 ∧
      Z = P.1 + Complex.I • P.2 := by
  refine ⟨((2⁻¹ : ℂ) • (Z - star Z), (-Complex.I / 2) • (Z + star Z)), ?_, ?_⟩
  · dsimp
    refine ⟨?_, ?_, ?_⟩
    · simp [star_smul]; module
    · simp [star_smul, add_comm]; module
    · rw [smul_smul, ← mul_div_assoc, mul_neg, Complex.I_mul_I]
      module
  · rintro ⟨a,b⟩ ⟨ha,hb,h⟩
    dsimp at *
    subst Z
    rw [star_add, star_smul, ha, hb, Complex.star_def, Complex.conj_I, neg_smul, smul_neg,
      neg_neg]
    apply Prod.ext
    · dsimp
      module
    · dsimp
      rw [show a + Complex.I • b + (-a + Complex.I • b) =
        (2 * Complex.I) • b by module, smul_smul,
        show -Complex.I / 2 * (2 * Complex.I) = 1 by
          linear_combination -Complex.I_mul_I, one_smul]

lemma localG : LocallyCompactSpace G := by
  let : LocallyCompactSpace Mat := locallyCompact_of_proper (α := Mat)
  apply Topology.IsClosedEmbedding.locallyCompactSpace
    (f := Units.embedProduct Mat)
  refine ⟨Units.isEmbedding_embedProduct, ?_⟩
  rw [Units.range_embedProduct]
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)

def U (x : ℂ) : G :=
  ⟨!![1,x;0,1], !![1,-x;0,1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

noncomputable def D (x : ℂ) : G :=
  if h : x = 0 then 1 else
  ⟨!![x,0;0,1], !![x⁻¹,0;0,1], by simp [Matrix.one_fin_two,h], by simp [Matrix.one_fin_two,h]⟩

lemma conjD (x t : ℂ) (h : x ≠ 0) : D x * U t * (D x)⁻¹ = U (x*t) := by
  apply Units.ext
  simp [D,h,U]

lemma diffU (x y : ℂ) : (U x)⁻¹ * U y = U (y-x) := by
  apply Units.ext
  simp [U,sub_eq_add_neg,add_comm]

variable {M : Type} [MetricSpace M] (e : G ≃ₜ M)
  (inv : ∀ a x y : G, dist (e (a * x)) (e (a * y)) = dist (e x) (e y))
  (seg : ∀ x y : M, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        ∃ p : M, dist x p = t * dist x y ∧ dist p y = (1 - t) * dist x y)

noncomputable def L (a : G) := dist (e 1) (e a)

include inv in
lemma shift (a b : G) : L e (a⁻¹ * b) = dist (e a) (e b) := by
  simpa [L] using inv a⁻¹ a b

include inv in
lemma subadd (a b : G) : L e (a * b) ≤ L e a + L e b := by
  unfold L
  have h := inv a 1 b
  rw [mul_one] at h
  rw [← h]
  exact dist_triangle _ _ _

include inv seg in
lemma large (r : ℝ) (hr : 0 < r) (hc : IsCompact (closedBall (e 1) r))
    (B : ℝ) : ∃ t : ℂ, B < L e (U t) := by
  have cover (n : ℕ) : ∃ K : Set G, IsCompact K ∧ ∀ a, L e a ≤ n*r → a ∈ K := by
    induction n with
    | zero =>
      refine ⟨{1}, isCompact_singleton, fun a ha => ?_⟩
      simp [L, dist_le_zero] at ha
      exact Set.mem_singleton_iff.mpr ha.symm
    | succ n ih =>
      obtain ⟨K,hK,hs⟩ := ih
      refine ⟨K * (e.symm '' closedBall (e 1) r), hK.mul (hc.image e.symm.continuous), ?_⟩
      intro a ha
      let s : ℝ := n / ((n : ℝ)+1)
      have ht : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by unfold s; positivity,
        (div_le_one (by positivity)).mpr (by linarith)⟩
      obtain ⟨p,hp,hq⟩ := seg (e 1) (e a) s ht
      let b := e.symm p
      have hb : e b = p := e.apply_symm_apply _
      rw [Nat.cast_succ] at ha
      have eq : s * (↑n + 1) = n := div_mul_cancel₀ _ (by positivity)
      refine ⟨b,hs b ?_, b⁻¹*a, ⟨e (b⁻¹*a), ?_, e.symm_apply_apply _⟩, by group⟩
      · unfold L
        rw [hb,hp]
        exact (mul_le_mul_of_nonneg_left ha ht.1).trans_eq (by rw [← mul_assoc,eq])
      · rw [mem_closedBall,dist_comm]
        change L e _ ≤ r
        rw [shift e inv,hb,hq]
        exact (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2)).trans_eq
          (by rw [← mul_assoc,sub_mul,eq]; ring)
  obtain ⟨n,hn⟩ := exists_nat_gt (B/r)
  obtain ⟨K,hK,hs⟩ := cover n
  by_contra! h
  have hu (t : ℂ) := hs (U t) ((h t).trans ((div_lt_iff₀ hr).mp hn).le)
  let f : G → ℝ := fun a => ((a.val 0 1)).re
  have hf : Continuous f := Complex.continuous_re.comp (Units.continuous_val.matrix_elem 0 1)
  obtain ⟨x,_,hx⟩ := hK.exists_isMaxOn ⟨_,hu 0⟩ hf.continuousOn
  have hh : f (U (↑(f x + 1 : ℝ))) ≤ f x := hx (hu _)
  change Complex.re (↑(f x + 1 : ℝ)) ≤ f x at hh
  rw [Complex.ofReal_re] at hh
  linarith

include inv in
lemma compareU (x t : ℂ) (hx : x ≠ 0) :
    |L e (U (x*t)) - L e (U t)| ≤ L e (D x) + L e (D x)⁻¹ := by
  let a := D x
  let b := U t
  rw [← conjD x t hx,abs_le]
  have h := subadd e inv (a⁻¹ * (a*b*a⁻¹)) a
  rw [show a⁻¹ * (a*b*a⁻¹) * a = b by group] at h
  change -(L e a + L e a⁻¹) ≤ L e (a*b*a⁻¹) - L e b ∧
    L e (a*b*a⁻¹) - L e b ≤ L e a + L e a⁻¹
  constructor
  · linarith [subadd e inv a⁻¹ (a*b*a⁻¹)]
  · linarith [subadd e inv (a*b) a⁻¹, subadd e inv a b]

include inv seg in
lemma packing (r : ℝ) (hr : 0 < r) (hc : IsCompact (closedBall (e 1) r))
    (n : ℕ) : ∃ R : ℝ, r ≤ R ∧ ∃ f : Fin n → M,
    (∀ i, dist (e 1) (f i) ≤ R) ∧ ∀ i j, i ≠ j → R / 3 ≤ dist (f i) (f j) := by
  let c (i : Fin n) : ℂ := ↑(i.val + 1 : ℕ)
  have cn (i) : c i ≠ 0 := by unfold c; exact_mod_cast Nat.succ_ne_zero i.val
  have ci : Function.Injective c := by
    intro i j h
    unfold c at h
    apply Fin.ext
    exact Nat.add_right_cancel (Nat.cast_injective (R := ℂ) h)
  let cost (x : ℂ) := L e (D x) + L e (D x)⁻¹
  obtain ⟨B,hB⟩ := ((Set.finite_range (fun i => cost (c i))).union
    (Set.finite_range (fun p : Fin n × Fin n => cost (c p.2 - c p.1)))).bddAbove
  obtain ⟨t,ht⟩ := large e inv seg r hr hc (r + 2 * |B|)
  refine ⟨L e (U t) + |B|, by linarith [abs_nonneg B], fun i => e (U (c i*t)), ?_, ?_⟩
  · intro i
    have h : cost (c i) ≤ B := hB (Or.inl ⟨i,rfl⟩)
    have hh := (abs_le.mp (compareU e inv (c i) t (cn i))).2
    change L e _ ≤ _
    unfold cost at h
    linarith [le_abs_self B]
  · intro i j hij
    rw [← shift e inv,diffU,← sub_mul]
    have h : cost (c j - c i) ≤ B := hB (Or.inr ⟨(i,j),rfl⟩)
    have hh := (abs_le.mp (compareU e inv (c j - c i) t
      (sub_ne_zero.mpr (ci.ne hij.symm)))).1
    unfold cost at h
    linarith [le_abs_self B]

end OMA.Aux_mo_164167
open OMA.Aux_mo_164167 Metric

theorem OMA.solution : type_of% @OMA.S_mo_164167.main := by
  classical
  refine ⟨compactU,decomp,?_⟩
  intro M inst e inv seg cmp
  let : LocallyCompactSpace G := localG
  let : LocallyCompactSpace M := e.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨r,hr,hc⟩ := exists_isCompact_closedBall (e 1)
  obtain ⟨s,_,hs,cover⟩ := hc.finite_cover_balls (show 0 < r/6 by positivity)
  let := hs.fintype
  obtain ⟨R,hR,f,hf,sep⟩ := packing e inv seg r hr hc (Fintype.card s + 1)
  have pos := hr.trans_le hR
  let t := r/R
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hr.le pos.le, (div_le_one pos).mpr hR⟩
  have et : t * R = r := div_mul_cancel₀ _ pos.ne'
  let o := e 1
  choose p hp hq using fun i => seg o (f i) t ht
  have close (i) : ∃ a : s, dist (p i) a.val < r/6 := by
    have hi : p i ∈ closedBall (e 1) r := by
      rw [mem_closedBall,dist_comm]
      change dist o _ ≤ _
      rw [hp]
      exact (mul_le_mul_of_nonneg_left (hf i) ht.1).trans_eq et
    obtain ⟨a,ha,ha'⟩ := Set.mem_iUnion₂.mp (cover hi)
    exact ⟨⟨a,ha⟩,ha'⟩
  choose a ha using close
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by simp)
  have small : dist (p i) (p j) < r/3 := by
    have hi := ha i
    rw [he] at hi
    linarith [ha j,dist_triangle_right (p i) (p j) (a j).val]
  have h₁ := cmp o (f i) (p j) (p i) t ht (hp i) (hq i)
  have h₂ := cmp o (f j) (f i) (p j) t ht (hp j) (hq j)
  rw [dist_comm (p j) o,hp,dist_comm (p j) (f i),dist_comm (p j) (p i)] at h₁
  rw [dist_comm (f i) o] at h₂
  have bound : (t * dist (f i) (f j))^2 ≤ dist (p i) (p j)^2 := by
    linear_combination h₁ + t * h₂
  have lower := mul_le_mul_of_nonneg_left (sep i j hij) ht.1
  rw [← mul_div_assoc,et] at lower
  nlinarith [dist_nonneg (x := p i) (y := p j)]
