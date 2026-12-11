import OMAStatements.S_mo_389307

namespace OMA.R_mo_389307_R2

open Set
open OMA.S_mo_389307

private theorem lineOpenSegment {n : ℕ} (x u : E n) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) :
    x + b • u ∈ openSegment ℝ (x + a • u) (x + c • u) := by
  have hc : 0 < c - a := sub_pos.mpr (hab.trans hbc)
  have hr : (b - a) / (c - a) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hab) hc, (div_lt_one hc).2 (by linarith)⟩
  have heq : (1 - (b - a) / (c - a)) * a + ((b - a) / (c - a)) * c = b := by
    field_simp; ring
  have hm := lineMap_mem_openSegment ℝ (x + a • u) (x + c • u) hr
  convert hm using 1
  rw [AffineMap.lineMap_apply_module]
  calc
    x + b • u = x + ((1 - (b - a) / (c - a)) * a + ((b - a) / (c - a)) * c) • u := by
      rw [heq]
    _ = _ := by module

private theorem existsOtherEndpoint {n : ℕ} {K : Set (E n)} (hK : IsCompact K)
    {x u : E n} (hu : u ≠ 0) {t : ℝ} (ht : t ≠ 0)
    (hz : x + t • u ∈ K) :
    ∃ z ∈ frontier K, (∃ r : ℝ, z = x + r • u) ∧ z ≠ x := by
  let f : ℝ → E n := fun r => x + r • u
  have hf : Continuous f := by dsimp [f]; fun_prop
  let S : Set ℝ := f ⁻¹' K
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall x).mp hK.isBounded
  have hS : IsCompact S := by
    refine (isCompact_closedBall (0 : ℝ) (R / ‖u‖)).of_isClosed_subset
      (hK.isClosed.preimage hf) ?_
    intro r hr
    have h := Metric.mem_closedBall.mp (hR hr)
    change dist (x + r • u) x ≤ R at h
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (le_div_iff₀ (norm_pos_iff.mpr hu)).2 h
  obtain ⟨r, hr, hmax⟩ := hS.exists_isMaxOn ⟨t, hz⟩ continuous_abs.continuousOn
  have hrne : r ≠ 0 := by
    have hm : |t| ≤ |r| := hmax hz
    exact fun he => (abs_pos.mpr ht).not_ge (by simpa [he] using hm)
  have hout : f r ∉ interior K := by
    intro hi
    have hpre : IsOpen ((fun a : ℝ => f (a * r)) ⁻¹' interior K) :=
      isOpen_interior.preimage (hf.comp (continuous_id.mul continuous_const))
    have h1 : (1 : ℝ) ∈ (fun a : ℝ => f (a * r)) ⁻¹' interior K := by simpa using hi
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre 1 h1
    have hpoint : 1 + ε / 2 ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    have hs : (1 + ε / 2) * r ∈ S := interior_subset (s := K) (hball hpoint)
    have hm : |(1 + ε / 2) * r| ≤ |r| := hmax hs
    rw [abs_mul, abs_of_pos (by positivity)] at hm
    have := mul_pos (show 0 < ε / 2 by positivity) (abs_pos.mpr hrne)
    linarith
  refine ⟨f r, ⟨subset_closure hr, hout⟩, ⟨r, rfl⟩, ?_⟩
  intro he
  have hzero : r • u = 0 := add_left_cancel (show x + r • u = x + 0 by simpa [f] using he)
  exact (smul_ne_zero hrne hu) hzero

private theorem thetaConditions {n : ℕ} {K : Set (E n)} (hK : IsCompact K)
    (hC : Convex ℝ K) {u x y : E n} (hu : u ≠ 0) (hx : x ∈ frontier K)
    (h : Theta K u x y) :
    ‖u‖ ^ 2 • (y - x) = inner ℝ u (y - x) • u ∧
    ∀ t : ℝ, x + t • u ∈ interior K → t ^ 2 * ‖u‖ ^ 2 ≤ t * inner ℝ u (y - x) := by
  rcases h with ⟨hy, ⟨b, rfl⟩, hne⟩
  have hxK : x ∈ K := hK.isClosed.closure_eq ▸ hx.1
  have hyK : x + b • u ∈ K := hK.isClosed.closure_eq ▸ hy.1
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  refine ⟨by rw [smul_smul, mul_comm], ?_⟩
  intro t ht
  have htn : t ≠ 0 := fun e => hx.2 (by simpa [e] using ht)
  have hbn : b ≠ 0 := by
    intro e
    have hh := hne.resolve_left (by simp [e])
    obtain ⟨z, hz, hline, hzx⟩ := existsOtherEndpoint hK hu htn (interior_subset ht)
    exact hzx (hh z hz hline)
  have horder : t * t ≤ t * b := by
    rcases lt_or_gt_of_ne htn with htt | htt
    · have hbt : b ≤ t := by
        by_contra! htb
        rcases lt_or_gt_of_ne hbn with hb | hb
        · have hbseg := lineOpenSegment x u htb hb
          exact hy.2 (hC.openSegment_interior_self_subset_interior ht hxK (by simpa using hbseg))
        · have hxseg := lineOpenSegment x u htt hb
          exact hx.2 (hC.openSegment_interior_self_subset_interior ht hyK (by simpa using hxseg))
      exact mul_le_mul_of_nonpos_left hbt htt.le
    · have htb : t ≤ b := by
        by_contra! hbt
        rcases lt_or_gt_of_ne hbn with hb | hb
        · have hxseg := lineOpenSegment x u hb htt
          exact hx.2 (hC.openSegment_self_interior_subset_interior hyK ht (by simpa using hxseg))
        · have hbseg := lineOpenSegment x u hb hbt
          exact hy.2 (hC.openSegment_self_interior_subset_interior hxK ht (by simpa using hbseg))
      exact mul_le_mul_of_nonneg_left htb htt.le
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right horder (sq_nonneg _)

private theorem perturbDirections {n m : ℕ} {K : Set (E n)} (hK : IsCompact K)
    (hd : Dense {u : E n | Admissible K u}) {v : Fin m → E n}
    (hv : ∀ x : Fin (m + 1) → E n, (∀ j, x j ∈ frontier K) →
      (∀ i : Fin m,
        ‖v i‖ ^ 2 • (x i.succ - x i.castSucc) =
          inner ℝ (v i) (x i.succ - x i.castSucc) • v i ∧
        ∀ t : ℝ, x i.castSucc + t • v i ∈ interior K →
          t ^ 2 * ‖v i‖ ^ 2 ≤ t * inner ℝ (v i) (x i.succ - x i.castSucc)) →
      x (Fin.last m) ≠ x 0) :
    ∃ u : Fin m → E n, (∀ i, Admissible K (u i)) ∧
      ∀ x : Fin (m + 1) → E n, (∀ j, x j ∈ frontier K) →
        (∀ i : Fin m,
          ‖u i‖ ^ 2 • (x i.succ - x i.castSucc) =
            inner ℝ (u i) (x i.succ - x i.castSucc) • u i ∧
          ∀ t : ℝ, x i.castSucc + t • u i ∈ interior K →
            t ^ 2 * ‖u i‖ ^ 2 ≤ t * inner ℝ (u i) (x i.succ - x i.castSucc)) →
        x (Fin.last m) ≠ x 0 := by
  let X := Fin (m + 1) → (frontier K : Set (E n))
  let V := Fin m → E n
  have hcompact : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans (by rw [hK.isClosed.closure_eq]))
  let : CompactSpace (frontier K : Set (E n)) := isCompact_iff_compactSpace.mp hcompact
  let B : Set (X × V) := {p |
    ((p.1 (Fin.last m) : E n) = (p.1 0 : E n)) ∧ ∀ i : Fin m,
      ‖p.2 i‖ ^ 2 • ((p.1 i.succ : E n) - (p.1 i.castSucc : E n)) =
        inner ℝ (p.2 i) ((p.1 i.succ : E n) - (p.1 i.castSucc : E n)) • p.2 i ∧
      ∀ t : ℝ, (p.1 i.castSucc : E n) + t • p.2 i ∈ interior K →
        t ^ 2 * ‖p.2 i‖ ^ 2 ≤
          t * inner ℝ (p.2 i) ((p.1 i.succ : E n) - (p.1 i.castSucc : E n))}
  have hB : IsClosed B := by
    dsimp only [B]
    rw [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq (by fun_prop) (by fun_prop)).inter ?_
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine isClosed_iInter fun i => (isClosed_eq (by fun_prop) (by fun_prop)).inter ?_
    refine isClosed_iInter fun t => ?_
    simp only [imp_iff_not_or, Set.ofPred_or]
    exact (isOpen_interior.preimage (by fun_prop)).isClosed_compl.union
      (isClosed_le (by fun_prop) (by fun_prop))
  have hproj : IsClosed (Prod.snd '' B) := isClosedMap_snd_of_compactSpace B hB
  have hv' : v ∈ (Prod.snd '' B)ᶜ := by
    rintro ⟨⟨x, u⟩, ⟨heq, hcond⟩, rfl⟩
    exact hv (fun j => x j) (fun j => (x j).property) hcond heq
  obtain ⟨u, hu, hup⟩ :=
    (dense_pi univ (fun (_ : Fin m) _ => hd)).exists_mem_open
      hproj.isOpen_compl ⟨v, hv'⟩
  refine ⟨u, fun i => hu i (mem_univ i), ?_⟩
  intro x hx hcond heq
  exact hup ⟨⟨fun j => ⟨x j, hx j⟩, u⟩, ⟨heq, hcond⟩, rfl⟩

/-- The admissible directions are dense in the ambient vector space. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Set (E n)), 2 ≤ n → Convex ℝ K → IsCompact K →
    (interior K).Nonempty → Dense {u : E n | Admissible K u}

/-- A word of nonzero directions rules out every cyclic boundary itinerary satisfying two
necessary chord conditions. Each displacement is parallel to the chosen direction, and all
interior points of its line have parameters between the two endpoint parameters. Directions
parallel to boundary segments are allowed in this formulation. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Set (E n)), 2 ≤ n → Convex ℝ K → IsCompact K →
    (interior K).Nonempty → (∀ x ∈ K, -x ∈ K) →
    ∃ (m : ℕ) (u : Fin m → E n), 1 ≤ m ∧ (∀ i, u i ≠ 0) ∧
      ∀ x : Fin (m + 1) → E n, (∀ j, x j ∈ frontier K) →
        (∀ i : Fin m,
          ‖u i‖ ^ 2 • (x i.succ - x i.castSucc) =
            inner ℝ (u i) (x i.succ - x i.castSucc) • u i ∧
          ∀ t : ℝ, x i.castSucc + t • u i ∈ interior K →
            t ^ 2 * ‖u i‖ ^ 2 ≤ t * inner ℝ (u i) (x i.succ - x i.castSucc)) →
        x (Fin.last m) ≠ x 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_389307.main := by
  intro h1 h2 n K hn hC hK hI hSymm
  obtain ⟨m, v, hm, _, hv⟩ := h2 n K hn hC hK hI hSymm
  obtain ⟨u, hu, hgood⟩ := perturbDirections hK (h1 n K hn hC hK hI) hv
  refine ⟨m, u, hm, hu, ?_⟩
  intro x hx hstep
  have hfrontier (j : Fin (m + 1)) : x j ∈ frontier K := by
    refine Fin.cases hx (fun i => (hstep i).1) j
  exact hgood x hfrontier fun i => thetaConditions hK hC (hu i).1 (hfrontier _) (hstep i)

end OMA.R_mo_389307_R2
