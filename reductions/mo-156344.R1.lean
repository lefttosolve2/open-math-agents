import OMAStatements.S_mo_156344
import Mathlib

/-!
# Finite-horizon criterion for trapping rays

The legal next collision is unique. An earlier collision with a different
mirror must be counted first. Equal collision times give the same index by
pairwise disjointness. At a smooth regular boundary every supporting normal
is perpendicular to the nonzero tangent, so all unit supporting normals
produce the same reflected direction. Thus finite histories of a ray agree
on their common domain. A single fixed mirror family traps a ray exactly when
it realizes histories of arbitrarily many reflections for that ray.
-/

namespace OMA.R_mo_156344_R1

open OMA.S_mo_156344 Set
open scoped ContDiff

private structure Forest where
  n : ℕ
  mirror : Fin n → Set Plane
  body : ∀ i, IsCompact (mirror i) ∧ Convex ℝ (mirror i) ∧
    (interior (mirror i)).Nonempty ∧ HasSmoothBoundary (mirror i) ∧ 0 ∉ mirror i
  disjoint : ∀ i j, i ≠ j → Disjoint (mirror i) (mirror j)

private structure State (F : Forest) where
  point : Plane
  direction : Plane
  previous : Option (Fin F.n)

private def Start (F : Forest) (v : Plane) : State F := ⟨0, v, none⟩

private def Supports (K : Set Plane) (p n : Plane) : Prop :=
  ‖n‖ = 1 ∧ ∀ y ∈ K, inner ℝ n (y - p) ≤ 0

private def Step (F : Forest) (a b : State F) : Prop :=
  ∃ (i : Fin F.n) (t : ℝ) (n : Plane), 0 < t ∧ a.previous ≠ some i ∧
    b.previous = some i ∧ b.point = a.point + t • a.direction ∧
    b.point ∈ frontier (F.mirror i) ∧
    (∀ j s, a.previous ≠ some j → 0 < s → s < t →
      a.point + s • a.direction ∉ F.mirror j) ∧
    Supports (F.mirror i) b.point n ∧
    b.direction = a.direction - (2 * inner ℝ a.direction n) • n

private theorem normal_perpendicular {K : Set Plane} (hK : IsClosed K)
    {γ : ℝ → Plane} (hγ : range γ = frontier K) {t : ℝ}
    (hd : DifferentiableAt ℝ γ t) {n : Plane} (h : Supports K (γ t) n) :
    inner ℝ n (deriv γ t) = 0 := by
  have hmax : IsMaxOn (fun s => inner ℝ n (γ s - γ t)) univ t := by
    intro s _
    have hs : γ s ∈ frontier K := hγ ▸ mem_range_self s
    have hmem : γ s ∈ K := hK.frontier_subset hs
    simpa using h.2 (γ s) hmem
  have hderiv : HasDerivAt (fun s => inner ℝ n (γ s - γ t))
      (inner ℝ n (deriv γ t)) t := by
    simpa using (hasDerivAt_const t n).inner (𝕜 := ℝ) (hd.hasDerivAt.sub_const (γ t))
  exact hderiv.deriv.symm.trans (hmax.isLocalMax Filter.univ_mem).deriv_eq_zero

private theorem reflected_eq {K : Set Plane} (hc : IsClosed K) (hs : HasSmoothBoundary K)
    {p n₁ n₂ v : Plane} (hp : p ∈ frontier K) (h₁ : Supports K p n₁)
    (h₂ : Supports K p n₂) :
    v - (2 * inner ℝ v n₁) • n₁ = v - (2 * inner ℝ v n₂) • n₂ := by
  obtain ⟨γ, hd, _, _, htne, hγ⟩ := hs
  obtain ⟨t, rfl⟩ : p ∈ range γ := hγ.symm ▸ hp
  have hdiff := (hd.differentiable (by simp)).differentiableAt (x := t)
  have hh₁ := normal_perpendicular hc hγ hdiff h₁
  have hh₂ := normal_perpendicular hc hγ hdiff h₂
  have hn₂ : n₂ ≠ 0 := by
    intro hz
    simpa [hz] using h₂.1
  let : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨c, hc₁⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero (htne t) hn₂
      ((real_inner_comm n₁ (deriv γ t)).trans hh₁)
      ((real_inner_comm n₂ (deriv γ t)).trans hh₂))
  have habs : |c| = 1 := by
    have hn₁ := h₁.1
    rwa [← hc₁, norm_smul, Real.norm_eq_abs, h₂.1, mul_one] at hn₁
  have hsq : c * c = 1 := by
    rcases abs_choice c with h | h <;> nlinarith
  rw [← hc₁, real_inner_smul_right, smul_smul]
  congr 2
  calc
    (2 * (c * inner ℝ v n₂)) * c = 2 * inner ℝ v n₂ * (c * c) := by ring
    _ = 2 * inner ℝ v n₂ := by rw [hsq, mul_one]

/-- A legal ray state has at most one legal successor, including grazing hits. -/
private theorem nextUnique (F : Forest) {a b c : State F} (hb : Step F a b) (hc : Step F a c) : b = c := by
  obtain ⟨i, t, ni, ht, hpi, hbi, hbp, hbfr, hba, hbn, hbd⟩ := hb
  obtain ⟨j, s, nj, hs, hpj, hcj, hcp, hcfr, hca, hcn, hcd⟩ := hc
  have hbi_mem := (F.body i).1.isClosed.frontier_subset hbfr
  have hcj_mem := (F.body j).1.isClosed.frontier_subset hcfr
  have hts : t = s := le_antisymm
    (le_of_not_gt fun h => hba j s hpj hs h (hcp ▸ hcj_mem))
    (le_of_not_gt fun h => hca i t hpi ht h (hbp ▸ hbi_mem))
  subst s
  have hbc := hbp.trans hcp.symm
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (F.disjoint i j hne) hbi_mem (hbc.symm ▸ hcj_mem)
  subst j
  have hdir : b.direction = c.direction := hbd.trans
    ((reflected_eq (F.body i).1.isClosed (F.body i).2.2.2.1 hbfr hbn
      (hbc.symm ▸ hcn)).trans hcd.symm)
  cases b
  cases c
  simp_all

/-- A finite history imposes only the first `N` transitions. -/
private def History (F : Forest) (v : Plane) (N : ℕ) : Prop :=
  ∃ σ : ℕ → State F, σ 0 = Start F v ∧ ∀ k < N, Step F (σ k) (σ (k + 1))

private theorem agreement (F : Forest) {σ τ : ℕ → State F} {N M : ℕ}
    (h₀ : σ 0 = τ 0) (hσ : ∀ k < N, Step F (σ k) (σ (k + 1)))
    (hτ : ∀ k < M, Step F (τ k) (τ (k + 1))) :
    ∀ k ≤ N, k ≤ M → σ k = τ k := by
  intro k
  induction k with
  | zero => intros; exact h₀
  | succ k ih =>
    intro hN hM
    have hk := ih (by omega) (by omega)
    apply nextUnique F (hσ k (by omega))
    rw [hk]
    exact hτ k (by omega)

private theorem infiniteOfHistories (F : Forest) (v : Plane) (h : ∀ N, History F v N) :
    ∃ σ : ℕ → State F, σ 0 = Start F v ∧ ∀ k, Step F (σ k) (σ (k + 1)) := by
  classical
  choose τ h₀ hstep using h
  let σ k := τ k k
  refine ⟨σ, h₀ 0, fun k => ?_⟩
  have heq : σ k = τ (k + 1) k :=
    agreement F ((h₀ k).trans (h₀ (k + 1)).symm) (hstep k) (hstep (k + 1)) k (by omega) (by omega)
  change Step F (σ k) (τ (k + 1) (k + 1))
  rw [heq]
  exact hstep (k + 1) k (by omega)

private theorem trappedOfInfinite (F : Forest) (v : Plane) {σ : ℕ → State F}
    (h₀ : σ 0 = Start F v) (h : ∀ k, Step F (σ k) (σ (k + 1))) :
    IsTrapped F.mirror v := by
  classical
  choose hit length normal hlen hprev hnext hpoint hfr havoid hnormal hreflect using h
  refine ⟨fun k => (σ k).point, fun k => (σ k).direction, hit, length,
    congrArg State.point h₀, congrArg State.direction h₀, fun k => ?_⟩
  have hp (hk : k ≠ 0) : (σ k).previous = some (hit (k - 1)) := by
    have hindex : k - 1 + 1 = k := by omega
    simpa only [hindex] using hnext (k - 1)
  refine ⟨hlen k, fun hk he => hprev k ((hp hk).trans (congrArg some he.symm)),
    hpoint k, hfr k, ?_, normal k, (hnormal k).1, (hnormal k).2, hreflect k⟩
  intro i t hi ht hlt
  apply havoid k i t _ ht hlt
  rcases hi with rfl | hi
  · have hnone : (σ 0).previous = none := congrArg State.previous h₀
    rw [hnone]
    simp
  · intro hsame
    have hk : k ≠ 0 := by
      intro hk
      subst k
      have hnone : (σ 0).previous = none := congrArg State.previous h₀
      simp [hnone] at hsame
    exact hi (Option.some.inj (hsame.symm.trans (hp hk)))

private theorem historiesOfTrapped (F : Forest) (v : Plane) (h : IsTrapped F.mirror v) :
    ∀ N, History F v N := by
  classical
  obtain ⟨point, dir, hit, length, hp, hv, h⟩ := h
  let σ k : State F := ⟨point k, dir k, if k = 0 then none else some (hit (k - 1))⟩
  intro N
  refine ⟨σ, by simp [σ, Start, hp, hv], fun k _ => ?_⟩
  obtain ⟨hlen, hdiff, hpoint, hfr, havoid, normal, hnorm, hsup, href⟩ := h k
  refine ⟨hit k, length k, normal, hlen, ?_, by simp [σ], hpoint, hfr, ?_, ⟨hnorm, hsup⟩, href⟩
  · by_cases hk : k = 0
    · simp [σ, hk]
    · simpa [σ, hk, ne_comm] using hdiff hk
  · intro i t hi ht hlt
    apply havoid i t _ ht hlt
    by_cases hk : k = 0
    · exact Or.inl hk
    · exact Or.inr (by simpa [σ, hk, ne_comm] using hi)

/-- For each fixed forest, trapping and arbitrary finite survival are equivalent. -/
private theorem trapped_iff_histories (F : Forest) (v : Plane) :
    IsTrapped F.mirror v ↔ ∀ N, History F v N := by
  refine ⟨historiesOfTrapped F v, fun h => ?_⟩
  obtain ⟨σ, h₀, hs⟩ := infiniteOfHistories F v h
  exact trappedOfInfinite F v h₀ hs

private def FirstHitCover (F : Forest) : Prop :=
  ∀ v : Plane, ‖v‖ = 1 → ∃ (i : Fin F.n) (t : ℝ), 0 < t ∧ t • v ∈ F.mirror i

private theorem support_at_boundary {K : Set Plane} (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) {p : Plane} (hp : p ∉ interior K) :
    ∃ n, Supports K p n := by
  obtain ⟨f, hf, hs⟩ := geometric_hahn_banach_of_nonempty_interior_point hc hp hi
  let w := (InnerProductSpace.toDual ℝ Plane).symm f
  have hw : w ≠ 0 := by
    intro hz
    apply hf
    have he := congrArg (InnerProductSpace.toDual ℝ Plane) hz
    simpa [w] using he
  refine ⟨‖w‖⁻¹ • w, ?_, fun y hy => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  · rw [real_inner_smul_left, show inner ℝ w (y - p) = f (y - p) from
      InnerProductSpace.toDual_symm_apply, map_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg w)) (sub_nonpos.mpr (hs y hy))

/-- For a point outside all eligible mirrors, intersection with any eligible
mirror gives a legal next collision, by taking the earliest positive hit. -/
private theorem nextOfIntersection (F : Forest) (a : State F)
    (hout : ∀ i, a.previous ≠ some i → a.point ∉ F.mirror i)
    (h : ∃ (i : Fin F.n) (T : ℝ),
      a.previous ≠ some i ∧ 0 < T ∧ a.point + T • a.direction ∈ F.mirror i) :
    ∃ b, Step F a b := by
  obtain ⟨i₀, T, hi₀, hT, hhit⟩ := h
  let ray (t : ℝ) := a.point + t • a.direction
  have hray : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  let eligible : Set Plane := ⋃ i : {i : Fin F.n // a.previous ≠ some i}, F.mirror i.val
  have heligible : IsClosed eligible := isClosed_iUnion_of_finite fun i => (F.body i.val).1.isClosed
  let S : Set ℝ := Icc 0 T ∩ ray ⁻¹' eligible
  have hS : IsCompact S := isCompact_Icc.inter_right (heligible.preimage hray)
  have hSne : S.Nonempty := ⟨T, ⟨hT.le, le_rfl⟩, mem_iUnion.mpr ⟨⟨i₀, hi₀⟩, hhit⟩⟩
  obtain ⟨t, ht, hmin⟩ := hS.exists_isMinOn hSne continuous_id.continuousOn
  obtain ⟨i, hi⟩ := mem_iUnion.mp ht.2
  have htpos : 0 < t := by
    refine lt_of_le_of_ne ht.1.1 (fun hz => hout i.val i.property ?_)
    simpa [← hz, ray] using hi
  have no_earlier (s : ℝ) (hs : 0 < s) (hst : s < t) (j : Fin F.n)
      (hj : a.previous ≠ some j) : ray s ∉ F.mirror j := by
    intro hsj
    have hsS : s ∈ S := ⟨⟨hs.le, hst.le.trans ht.1.2⟩, mem_iUnion.mpr ⟨⟨j, hj⟩, hsj⟩⟩
    exact (not_le_of_gt hst) (hmin hsS)
  have hnotint : ray t ∉ interior (F.mirror i.val) := by
    intro hit
    have hcl : t ∈ closure (Ioo (0 : ℝ) t) := by
      rw [closure_Ioo htpos.ne]
      exact ⟨htpos.le, le_rfl⟩
    obtain ⟨s, hs, hst⟩ := mem_closure_iff.mp hcl _ (isOpen_interior.preimage hray) hit
    exact no_earlier s hst.1 hst.2 i.val i.property (interior_subset hs)
  have hfr := (mem_frontier_iff_notMem_interior hi).mpr hnotint
  obtain ⟨n, hn⟩ := support_at_boundary (F.body i.val).2.1 (F.body i.val).2.2.1 hnotint
  refine ⟨⟨ray t, a.direction - (2 * inner ℝ a.direction n) • n, some i.val⟩,
    i.val, t, n, htpos, i.property, rfl, rfl, hfr, ?_, hn, rfl⟩
  exact fun j s hj hs hst => no_earlier s hs hst j hj

private theorem legalFirstHit (F : Forest) (h : FirstHitCover F)
    (v : Plane) (hv : ‖v‖ = 1) : ∃ b, Step F (Start F v) b := by
  obtain ⟨i, t, ht, hi⟩ := h v hv
  refine nextOfIntersection F (Start F v) (fun j _ => (F.body j).2.2.2.2) ?_
  exact ⟨i, t, by simp [Start], ht, by simpa [Start] using hi⟩

/-- A smooth disjoint convex forest intersecting every ray from the origin. -/
def H1 : Prop := ∃ F : Forest, FirstHitCover F

/-- Given existence of a forest covering first hits, there is one fixed forest
whose reflected rays survive every finite test horizon. -/
def H2 : Prop :=
  ∀ F : Forest, (∀ v : Plane, ‖v‖ = 1 → ∃ b, Step F (Start F v) b) →
    ∃ G : Forest, ∀ v : Plane, ‖v‖ = 1 → ∀ N : ℕ, 2 ≤ N → History G v N

theorem main : H1 → H2 → type_of% @OMA.S_mo_156344.main := by
  rintro ⟨F, hF⟩ hs
  obtain ⟨G, hG⟩ := hs F (legalFirstHit F hF)
  refine ⟨G.n, G.mirror, G.body, G.disjoint, fun v hv => (trapped_iff_histories G v).mpr ?_⟩
  intro N
  obtain ⟨σ, h₀, hstep⟩ := hG v hv (max N 2) (le_max_right _ _)
  exact ⟨σ, h₀, fun k hk => hstep k (hk.trans_le (le_max_left _ _))⟩

end OMA.R_mo_156344_R1
