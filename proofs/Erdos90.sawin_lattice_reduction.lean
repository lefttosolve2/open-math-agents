import FormalConjectures.ErdosProblems.«90»
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Shorter proof of `Erdos90.sawin_lattice_reduction` (Sawin's Lemma 2, arXiv:2605.20579).
Credit: @ohaventura
-/

open MeasureTheory Metric Set Finset Filter EuclideanGeometry
open scoped EuclideanGeometry

namespace OMASawin90

section UnitDistCounting

/-- The number of ordered pairs `(u₁, u₂) ∈ U × U` at distance `1` is at most
`2 * unitDistNum U`. -/
lemma card_ordered_unit_pairs_le_two_mul_unitDistNum {X : Type*} [MetricSpace X]
    (U : Finset X) :
    letI := Classical.decEq X
    letI := Classical.decPred (fun p : X × X => dist p.1 p.2 = 1)
    ((U ×ˢ U).filter (fun p => dist p.1 p.2 = 1)).card ≤ 2 * unitDistNum U := by
  classical
  let P : Finset (X × X) := (U ×ˢ U).filter (fun p => dist p.1 p.2 = 1)
  let Q : Finset (Sym2 X) := U.sym2.filter (fun q => dist q.out.1 q.out.2 = 1)
  change P.card ≤ 2 * Q.card
  let f : X × X → Sym2 X := fun p => s(p.1, p.2)
  have hf_maps : ∀ p ∈ P, f p ∈ Q := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    simp only [Q, Finset.mem_filter, Finset.mem_sym2_iff, f]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hp.1.1
      · exact hp.1.2
    · have hout : s((s(p.1, p.2) : Sym2 X).out.1, (s(p.1, p.2) : Sym2 X).out.2) = s(p.1, p.2) :=
        Quot.out_eq s(p.1, p.2)
      rw [Sym2.eq_iff] at hout
      rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hp.2
      · rw [h1, h2, dist_comm]; exact hp.2
  have hfiber : ∀ q ∈ Q, (P.filter (fun p => f p = q)).card ≤ 2 := by
    intro q _
    have hsub : P.filter (fun p => f p = q) ⊆ {q.out, q.out.swap} := by
      intro p hp
      simp only [Finset.mem_filter, f] at hp
      have heq : s(p.1, p.2) = s(q.out.1, q.out.2) :=
        hp.2.trans (Quot.out_eq q).symm
      rw [Sym2.eq_iff] at heq
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact Prod.ext h1 h2
      · right; exact Prod.ext h1 h2
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  calc P.card
      = ∑ q ∈ Q, (P.filter (fun p => f p = q)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hp => ⟨f p, hf_maps p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
        · intro q₁ _ q₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact hne (hp₁.2.symm.trans hp₂.2)
    _ ≤ ∑ _q ∈ Q, 2 := Finset.sum_le_sum hfiber
    _ = Q.card * 2 := by simp
    _ = 2 * Q.card := Nat.mul_comm _ _

end UnitDistCounting

section LatticeBallPacking

variable {d : ℕ}

/-- Real Lebesgue volume of an open ball in `ℝ^(2d)` scales as `r^(2d)`. -/
lemma volume_real_ball_eq (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin (2 * d)))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) =
      r ^ (2 * d) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * d))) 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (2 * d))) := by
    have hpos : 0 < 2 * d := by omega
    have : Nonempty (Fin (2 * d)) := ⟨⟨0, hpos⟩⟩
    exact inferInstance
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * d))) = 2 * d := by
    simp [finrank_euclideanSpace]
  rw [Measure.real, Measure.addHaar_ball volume x hr, hfin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]
  rfl

/-- The unit open ball in `ℝ^(2d)` has strictly positive real Lebesgue volume. -/
lemma volume_real_unit_ball_pos :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * d))) 1) := by
  rw [Measure.real]
  exact ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
    measure_ball_lt_top.ne

/-- Ball-packing upper bound: any finite subset `F` of `Λ ∩ ball x r` has
`(F.card : ℝ) ≤ (2 * r / ρ + 1) ^ (2 * d)`. -/
lemma card_finset_ball_le (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d))))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (x : EuclideanSpace ℝ (Fin (2 * d))) {r : ℝ} (hr : 0 ≤ r)
    (F : Finset Λ) (hF : ∀ v ∈ F, (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball x r) :
    (F.card : ℝ) ≤ (2 * r / ρ + 1) ^ (2 * d) := by
  let E := EuclideanSpace ℝ (Fin (2 * d))
  have hdisj : (F : Set Λ).PairwiseDisjoint (fun v => Metric.ball (v : E) (ρ / 2)) := by
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [Metric.mem_ball, dist_eq_norm] at hy₁ hy₂
    have hdiff : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
    have hge : ρ ≤ ‖((v₁ - v₂ : Λ) : E)‖ := hΛ (v₁ - v₂) hdiff
    have htri : ‖((v₁ - v₂ : Λ) : E)‖ < ρ := by
      have heq : ((v₁ - v₂ : Λ) : E) = ((v₁ : E) - y) + (y - (v₂ : E)) := by
        simp [sub_add_sub_cancel]
      rw [heq]
      calc ‖((v₁ : E) - y) + (y - (v₂ : E))‖
          ≤ ‖(v₁ : E) - y‖ + ‖y - (v₂ : E)‖ := norm_add_le _ _
        _ = ‖y - (v₁ : E)‖ + ‖y - (v₂ : E)‖ := by rw [norm_sub_rev]
        _ < ρ / 2 + ρ / 2 := add_lt_add hy₁ hy₂
        _ = ρ := add_halves ρ
    linarith
  have hsub : (⋃ v ∈ F, Metric.ball (v : E) (ρ / 2)) ⊆ Metric.ball x (r + ρ / 2) := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    rcases hy with ⟨v, hvF, hy⟩
    rw [Metric.mem_ball] at hy ⊢
    have hvx : dist (v : E) x < r := Metric.mem_ball.mp (hF v hvF)
    calc dist y x ≤ dist y (v : E) + dist (v : E) x := dist_triangle y (v : E) x
      _ < ρ / 2 + r := add_lt_add hy hvx
      _ = r + ρ / 2 := add_comm _ _
  have hmeas_union :
      volume (⋃ v ∈ F, Metric.ball (v : E) (ρ / 2)) =
        ∑ v ∈ F, volume (Metric.ball (v : E) (ρ / 2)) :=
    measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
  have hle_enn :
      ∑ v ∈ F, volume (Metric.ball (v : E) (ρ / 2)) ≤ volume (Metric.ball x (r + ρ / 2)) := by
    rw [← hmeas_union]
    exact measure_mono hsub
  have hle_real :
      ∑ v ∈ F, volume.real (Metric.ball (v : E) (ρ / 2)) ≤
        volume.real (Metric.ball x (r + ρ / 2)) := by
    have hfin : ∀ v ∈ F, volume (Metric.ball (v : E) (ρ / 2)) ≠ ⊤ :=
      fun _ _ => measure_ball_lt_top.ne
    have hsum : (∑ v ∈ F, volume (Metric.ball (v : E) (ρ / 2))).toReal =
        ∑ v ∈ F, (volume (Metric.ball (v : E) (ρ / 2))).toReal :=
      ENNReal.toReal_sum hfin
    simp_rw [Measure.real]
    rw [← hsum]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne hle_enn
  have hhalf_nn : 0 ≤ ρ / 2 := by positivity
  have hrad_nn : 0 ≤ r + ρ / 2 := by positivity
  simp_rw [volume_real_ball_eq hd _ hhalf_nn] at hle_real
  rw [volume_real_ball_eq hd x hrad_nn, Finset.sum_const, nsmul_eq_mul] at hle_real
  have hVpos : 0 < volume.real (Metric.ball (0 : E) 1) := volume_real_unit_ball_pos
  have hmul : (F.card : ℝ) * (ρ / 2) ^ (2 * d) ≤ (r + ρ / 2) ^ (2 * d) := by
    have h1 : (F.card : ℝ) * ((ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) ≤
        (r + ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) := hle_real
    nlinarith [hVpos]
  have hden_pos : 0 < (ρ / 2) ^ (2 * d) := by positivity
  have hdiv : (r + ρ / 2) / (ρ / 2) = 2 * r / ρ + 1 := by
    field_simp
  calc (F.card : ℝ)
      ≤ (r + ρ / 2) ^ (2 * d) / (ρ / 2) ^ (2 * d) := (le_div_iff₀ hden_pos).mpr hmul
    _ = ((r + ρ / 2) / (ρ / 2)) ^ (2 * d) := (div_pow _ _ _).symm
    _ = (2 * r / ρ + 1) ^ (2 * d) := by rw [hdiv]

/-- The set of lattice points inside any open ball `Metric.ball x r` is finite. -/
lemma lattice_ball_finite (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d))))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (x : EuclideanSpace ℝ (Fin (2 * d))) {r : ℝ} (hr : 0 ≤ r) :
    ({v : Λ | (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball x r}).Finite := by
  by_contra hinf
  have hInf : ({v : Λ | (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball x r}).Infinite := hinf
  set K : ℕ := Nat.floor ((2 * r / ρ + 1) ^ (2 * d)) + 1
  obtain ⟨F, hFsub, hFcard⟩ := hInf.exists_subset_card_eq K
  have hbound := card_finset_ball_le hd Λ ρ hρ hΛ x hr F (fun v hv => hFsub hv)
  rw [hFcard] at hbound
  have hlt : (2 * r / ρ + 1) ^ (2 * d) < (K : ℝ) := by
    simp only [K, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  linarith

/-- The finite set of lattice points in `Λ ∩ Metric.ball x r`. -/
noncomputable def latticeBall (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d))))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (x : EuclideanSpace ℝ (Fin (2 * d))) {r : ℝ} (hr : 0 ≤ r) : Finset Λ :=
  (lattice_ball_finite hd Λ ρ hρ hΛ x hr).toFinset

lemma mem_latticeBall_iff (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d))))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (x : EuclideanSpace ℝ (Fin (2 * d))) {r : ℝ} (hr : 0 ≤ r) (v : Λ) :
    v ∈ latticeBall hd Λ ρ hρ hΛ x hr ↔
      (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball x r := by
  simp [latticeBall]

lemma card_latticeBall_le (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d))))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (x : EuclideanSpace ℝ (Fin (2 * d))) {r : ℝ} (hr : 0 ≤ r) :
    ((latticeBall hd Λ ρ hρ hΛ x hr).card : ℝ) ≤ (2 * r / ρ + 1) ^ (2 * d) :=
  card_finset_ball_le hd Λ ρ hρ hΛ x hr _ (fun v hv => (mem_latticeBall_iff hd Λ ρ hρ hΛ x hr v).mp hv)

/-- Center selection via finite-gap averaging and polynomial growth:
there exists `x ∈ ℝ^(2d)` such that `Λ ∩ ball x R` is nonempty and
`(1 - 1/R)^(2d) * #(Λ ∩ ball x R) ≤ #(Λ ∩ ball x (R - 1))`. -/
lemma exists_center_good_ratio (hd : 1 ≤ d) {R : ℝ} (hR : 1 < R)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d))))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖) :
    ∃ x : EuclideanSpace ℝ (Fin (2 * d)),
      0 < (latticeBall hd Λ ρ hρ hΛ x (by linarith : 0 ≤ R)).card ∧
      ((1 : ℝ) - 1 / R) ^ (2 * d) *
          ((latticeBall hd Λ ρ hρ hΛ x (by linarith : 0 ≤ R)).card : ℝ) ≤
        ((latticeBall hd Λ ρ hρ hΛ x (by linarith : 0 ≤ R - 1)).card : ℝ) := by
  classical
  set E := EuclideanSpace ℝ (Fin (2 * d))
  have hR_nn : (0 : ℝ) ≤ R := by linarith
  have hR1_nn : (0 : ℝ) ≤ R - 1 := by linarith
  have hR_pos : (0 : ℝ) < R := by linarith
  have hR1_pos : (0 : ℝ) < R - 1 := by linarith
  set α : ℝ := ((1 : ℝ) - 1 / R) ^ (2 * d)
  have h1sub : (1 : ℝ) - 1 / R = (R - 1) / R := by field_simp
  have hα_pos : 0 < α := by
    rw [show α = ((R - 1) / R) ^ (2 * d) by rw [← h1sub]]
    positivity
  let a : E → ℕ := fun x => (latticeBall hd Λ ρ hρ hΛ x hR1_nn).card
  let b : E → ℕ := fun x => (latticeBall hd Λ ρ hρ hΛ x hR_nn).card
  by_contra hnone
  push Not at hnone
  -- Every `x` with `b x > 0` satisfies `(a x : ℝ) < α * (b x : ℝ)`.
  have hstrict : ∀ x : E, 0 < b x → (a x : ℝ) < α * (b x : ℝ) := hnone
  -- Both `a x` and `b x` are uniformly bounded by `K`.
  set K : ℕ := Nat.floor ((2 * R / ρ + 1) ^ (2 * d))
  have hb_le_K : ∀ x : E, b x ≤ K := fun x =>
    Nat.le_floor (card_latticeBall_le hd Λ ρ hρ hΛ x hR_nn)
  have ha_le_b : ∀ x : E, a x ≤ b x := by
    intro x
    refine Finset.card_le_card fun v hv => ?_
    rw [mem_latticeBall_iff] at hv ⊢
    exact Metric.ball_subset_ball (by linarith) hv
  have ha_le_K : ∀ x : E, a x ≤ K := fun x => (ha_le_b x).trans (hb_le_K x)
  -- Since `(a x, b x)` ranges over a finite set of integer pairs, there is a uniform gap `δ > 0`.
  let Bad : Finset (ℕ × ℕ) :=
    ((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
      (fun p => 0 < p.2 ∧ (p.1 : ℝ) < α * (p.2 : ℝ))
  have hb0_pos : 0 < b 0 := by
    refine Finset.card_pos.mpr ⟨0, ?_⟩
    rw [mem_latticeBall_iff]
    exact Metric.mem_ball_self hR_pos
  have hBad_ne : Bad.Nonempty := by
    refine ⟨(a 0, b 0), ?_⟩
    simp only [Bad, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨Nat.lt_succ_of_le (ha_le_K 0), Nat.lt_succ_of_le (hb_le_K 0)⟩,
      hb0_pos, hstrict 0 hb0_pos⟩
  let δ₀ : ℝ := Bad.inf' hBad_ne (fun p => α - (p.1 : ℝ) / (p.2 : ℝ))
  have hδ₀_pos : 0 < δ₀ := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    simp only [Bad, Finset.mem_filter] at hp
    have hp2_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr hp.2.1
    have hlt : (p.1 : ℝ) / (p.2 : ℝ) < α := (div_lt_iff₀ hp2_pos).mpr hp.2.2
    linarith
  set δ : ℝ := min δ₀ (α / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hα_pos)
  have hδ_lt : δ < α := (min_le_right _ _).trans_lt (half_lt_self hα_pos)
  -- Uniform pointwise inequality for ALL `x : E`:
  have hpointwise : ∀ x : E, (a x : ℝ) ≤ (α - δ) * (b x : ℝ) := by
    intro x
    by_cases hbx : b x = 0
    · have hax : a x = 0 := Nat.eq_zero_of_le_zero (hbx ▸ ha_le_b x)
      simp [hax, hbx]
    · have hbx_pos : 0 < b x := Nat.pos_of_ne_zero hbx
      have hmem : (a x, b x) ∈ Bad := by
        simp only [Bad, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨Nat.lt_succ_of_le (ha_le_K x), Nat.lt_succ_of_le (hb_le_K x)⟩,
          hbx_pos, hstrict x hbx_pos⟩
      have hle_gap : δ ≤ α - (a x : ℝ) / (b x : ℝ) :=
        (min_le_left _ _).trans (Finset.inf'_le _ hmem)
      have hbx_rpos : (0 : ℝ) < (b x : ℝ) := Nat.cast_pos.mpr hbx_pos
      have hdiv : (a x : ℝ) / (b x : ℝ) ≤ α - δ := by linarith
      exact (div_le_iff₀ hbx_rpos).mp hdiv
  -- Integrate over `Metric.ball (0 : E) M` for any `M > R` to deduce exponential growth.
  set c : ℝ := α / (α - δ)
  have hαδ_pos : 0 < α - δ := by linarith
  have hc_gt_one : 1 < c := (one_lt_div hαδ_pos).mpr (by linarith)
  have hstep_growth : ∀ (M : ℝ) (hMR : R < M),
      c * ((latticeBall hd Λ ρ hρ hΛ 0 (by linarith : 0 ≤ M - R)).card : ℝ) ≤
        ((latticeBall hd Λ ρ hρ hΛ 0 (by linarith : 0 ≤ M + R)).card : ℝ) := by
    intro M hMR
    have hMR_nn : 0 ≤ M - R := by linarith
    have hMpR_nn : 0 ≤ M + R := by linarith
    let Fm : Finset Λ := latticeBall hd Λ ρ hρ hΛ 0 hMpR_nn
    let Fin_in : Finset Λ := latticeBall hd Λ ρ hρ hΛ 0 hMR_nn
    let B : Set E := Metric.ball (0 : E) M
    -- On `B`, `a x` and `b x` equal finite sums of indicator functions over `Fm`.
    have ha_eq_sum : ∀ x ∈ B,
        (a x : ℝ) = ∑ w ∈ Fm, (Metric.ball (w : E) (R - 1)).indicator (fun _ => (1 : ℝ)) x := by
      intro x hx
      have hsub : latticeBall hd Λ ρ hρ hΛ x hR1_nn ⊆ Fm := by
        intro w hw
        rw [mem_latticeBall_iff] at hw ⊢
        rw [Metric.mem_ball] at hw hx ⊢
        calc dist (w : E) 0 ≤ dist (w : E) x + dist x 0 := dist_triangle _ _ _
          _ < (R - 1) + M := add_lt_add hw hx
          _ < M + R := by linarith
      have hfilt : Fm.filter (fun w : Λ => x ∈ Metric.ball (w : E) (R - 1)) =
          latticeBall hd Λ ρ hρ hΛ x hR1_nn := by
        ext w
        simp only [Finset.mem_filter, mem_latticeBall_iff, Metric.mem_ball, dist_comm]
        exact ⟨fun h => h.2, fun h => ⟨hsub (by rwa [mem_latticeBall_iff, Metric.mem_ball, dist_comm]), h⟩⟩
      simp only [Set.indicator_apply, Finset.sum_boole, hfilt]
      rfl
    have hb_eq_sum : ∀ x ∈ B,
        (b x : ℝ) = ∑ w ∈ Fm, (Metric.ball (w : E) R).indicator (fun _ => (1 : ℝ)) x := by
      intro x hx
      have hsub : latticeBall hd Λ ρ hρ hΛ x hR_nn ⊆ Fm := by
        intro w hw
        rw [mem_latticeBall_iff] at hw ⊢
        rw [Metric.mem_ball] at hw hx ⊢
        calc dist (w : E) 0 ≤ dist (w : E) x + dist x 0 := dist_triangle _ _ _
          _ < R + M := add_lt_add hw hx
          _ = M + R := add_comm _ _
      have hfilt : Fm.filter (fun w : Λ => x ∈ Metric.ball (w : E) R) =
          latticeBall hd Λ ρ hρ hΛ x hR_nn := by
        ext w
        simp only [Finset.mem_filter, mem_latticeBall_iff, Metric.mem_ball, dist_comm]
        exact ⟨fun h => h.2, fun h => ⟨hsub (by rwa [mem_latticeBall_iff, Metric.mem_ball, dist_comm]), h⟩⟩
      simp only [Set.indicator_apply, Finset.sum_boole, hfilt]
      rfl
    -- Integrability of `(ball w rad).indicator 1` on `B` (since `volume B < ⊤`).
    have hint_ind' : ∀ (w : Λ) (rad : ℝ),
        Integrable ((Metric.ball (w : E) rad).indicator (fun _ => (1 : ℝ))) (volume.restrict B) := by
      intro w rad
      rw [integrable_indicator_iff measurableSet_ball]
      refine integrableOn_const (hs := ?_)
      rw [Measure.restrict_apply measurableSet_ball]
      exact ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
    -- Integrate pointwise inequality `(a x : ℝ) ≤ (α - δ) * (b x : ℝ)` over `B`.
    have hint_a : Integrable (fun x => ∑ w ∈ Fm,
        (Metric.ball (w : E) (R - 1)).indicator (fun _ => (1 : ℝ)) x) (volume.restrict B) :=
      integrable_finsetSum Fm fun w _ => hint_ind' w (R - 1)
    have hint_b : Integrable (fun x => ∑ w ∈ Fm,
        (Metric.ball (w : E) R).indicator (fun _ => (1 : ℝ)) x) (volume.restrict B) :=
      integrable_finsetSum Fm fun w _ => hint_ind' w R
    have hint_ineq :
        ∫ x in B, (∑ w ∈ Fm, (Metric.ball (w : E) (R - 1)).indicator (fun _ => (1 : ℝ)) x) ∂volume ≤
          (α - δ) * ∫ x in B, (∑ w ∈ Fm, (Metric.ball (w : E) R).indicator (fun _ => (1 : ℝ)) x) ∂volume := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_a (hint_b.const_mul (α - δ)) measurableSet_ball ?_
      intro x hx
      rw [← ha_eq_sum x hx, ← hb_eq_sum x hx]
      exact hpointwise x
    -- Evaluate both integrals of finite sums of indicator functions!
    have heval_ind : ∀ (w : Λ) (rad : ℝ),
        ∫ x in B, (Metric.ball (w : E) rad).indicator (fun _ => (1 : ℝ)) x ∂volume =
          volume.real (Metric.ball (w : E) rad ∩ B) := by
      intro w rad
      rw [setIntegral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
        Set.inter_comm]
    rw [integral_finsetSum Fm (fun w _ => hint_ind' w (R - 1)),
      integral_finsetSum Fm (fun w _ => hint_ind' w R)] at hint_ineq
    rw [Finset.sum_congr rfl (fun w _ => heval_ind w (R - 1)),
      Finset.sum_congr rfl (fun w _ => heval_ind w R)] at hint_ineq
    -- Lower bound the LHS using `Fin_in ⊆ Fm` and `ball w (R - 1) ⊆ B` for `w ∈ Fin_in`.
    have hFin_sub : Fin_in ⊆ Fm := by
      intro w hw
      rw [mem_latticeBall_iff] at hw ⊢
      exact Metric.ball_subset_ball (by linarith) hw
    have hlhs :
        (Fin_in.card : ℝ) * volume.real (Metric.ball (0 : E) (R - 1)) ≤
          ∑ w ∈ Fm, volume.real (Metric.ball (w : E) (R - 1) ∩ B) := by
      calc (Fin_in.card : ℝ) * volume.real (Metric.ball (0 : E) (R - 1))
          = ∑ w ∈ Fin_in, volume.real (Metric.ball (w : E) (R - 1)) := by
            simp_rw [volume_real_ball_eq hd _ hR1_nn, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ w ∈ Fin_in, volume.real (Metric.ball (w : E) (R - 1) ∩ B) := by
            refine Finset.sum_congr rfl fun w hw => ?_
            have hsub_B : Metric.ball (w : E) (R - 1) ⊆ B := by
              intro x hx
              rw [mem_latticeBall_iff, Metric.mem_ball] at hw
              rw [Metric.mem_ball] at hx ⊢
              calc dist x 0 ≤ dist x (w : E) + dist (w : E) 0 := dist_triangle _ _ _
                _ < (R - 1) + (M - R) := add_lt_add hx hw
                _ < M := by linarith
            rw [Set.inter_eq_left.mpr hsub_B]
        _ ≤ ∑ w ∈ Fm, volume.real (Metric.ball (w : E) (R - 1) ∩ B) :=
            Finset.sum_le_sum_of_subset_of_nonneg hFin_sub (fun _ _ _ => measureReal_nonneg)
    -- Upper bound the RHS using `ball w R ∩ B ⊆ ball w R`.
    have hrhs :
        ∑ w ∈ Fm, volume.real (Metric.ball (w : E) R ∩ B) ≤
          (Fm.card : ℝ) * volume.real (Metric.ball (0 : E) R) := by
      calc ∑ w ∈ Fm, volume.real (Metric.ball (w : E) R ∩ B)
          ≤ ∑ w ∈ Fm, volume.real (Metric.ball (w : E) R) := by
            refine Finset.sum_le_sum fun w _ => ?_
            exact measureReal_mono Set.inter_subset_left measure_ball_lt_top.ne
        _ = (Fm.card : ℝ) * volume.real (Metric.ball (0 : E) R) := by
            simp_rw [volume_real_ball_eq hd _ hR_nn, Finset.sum_const, nsmul_eq_mul]
    -- Combine and cancel `volume.real (ball 0 R) > 0`!
    have hcomb :
        (Fin_in.card : ℝ) * volume.real (Metric.ball (0 : E) (R - 1)) ≤
          (α - δ) * ((Fm.card : ℝ) * volume.real (Metric.ball (0 : E) R)) :=
      hlhs.trans (hint_ineq.trans (mul_le_mul_of_nonneg_left hrhs hαδ_pos.le))
    rw [volume_real_ball_eq hd 0 hR1_nn, volume_real_ball_eq hd 0 hR_nn] at hcomb
    have hVpos : 0 < volume.real (Metric.ball (0 : E) 1) := volume_real_unit_ball_pos
    have hRpow_pos : 0 < R ^ (2 * d) := pow_pos hR_pos _
    have hα_rel : (R - 1) ^ (2 * d) = α * R ^ (2 * d) := by
      rw [show α = ((R - 1) / R) ^ (2 * d) by rw [← h1sub], div_pow]
      field_simp
    have hcancel : α * (Fin_in.card : ℝ) ≤ (α - δ) * (Fm.card : ℝ) := by
      have h1 : (Fin_in.card : ℝ) * (α * R ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) ≤
          (α - δ) * ((Fm.card : ℝ) * (R ^ (2 * d) * volume.real (Metric.ball (0 : E) 1))) := by
        simpa [hα_rel] using hcomb
      have hpos : 0 < R ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) := mul_pos hRpow_pos hVpos
      nlinarith
    calc c * (Fin_in.card : ℝ)
        = (α * (Fin_in.card : ℝ)) / (α - δ) := by simp [c, div_mul_eq_mul_div]
      _ ≤ ((α - δ) * (Fm.card : ℝ)) / (α - δ) := div_le_div_of_nonneg_right hcancel hαδ_pos.le
      _ = (Fm.card : ℝ) := mul_div_cancel_left₀ _ hαδ_pos.ne'
  -- Iterate `hstep_growth` to obtain `c ^ k ≤ #(Λ ∩ ball 0 ((2k + 1) R))` for all `k : ℕ`.
  have hexp : ∀ k : ℕ,
      c ^ k ≤ ((latticeBall hd Λ ρ hρ hΛ 0 (by positivity : 0 ≤ (2 * (k : ℝ) + 1) * R)).card : ℝ) := by
    intro k
    induction k with
    | zero =>
      have h1 : (1 : ℕ) ≤
          (latticeBall hd Λ ρ hρ hΛ 0 (by positivity : 0 ≤ (2 * ((0 : ℕ) : ℝ) + 1) * R)).card := by
        refine Finset.card_pos.mpr ⟨0, ?_⟩
        rw [mem_latticeBall_iff]
        exact Metric.mem_ball_self (by positivity)
      rw [pow_zero]
      exact Nat.one_le_cast.mpr h1
    | succ k ih =>
      have hM : R < (2 * (k : ℝ) + 2) * R := by nlinarith
      have hstep := hstep_growth ((2 * (k : ℝ) + 2) * R) hM
      have hsub_eq : (2 * (k : ℝ) + 2) * R - R = (2 * (k : ℝ) + 1) * R := by ring
      have hadd_eq : (2 * (k : ℝ) + 2) * R + R = (2 * ((k + 1 : ℕ) : ℝ) + 1) * R := by
        push_cast; ring
      have hcard_eq₁ :
          (latticeBall hd Λ ρ hρ hΛ 0 (by linarith : 0 ≤ (2 * (k : ℝ) + 2) * R - R)).card =
          (latticeBall hd Λ ρ hρ hΛ 0 (by positivity : 0 ≤ (2 * (k : ℝ) + 1) * R)).card := by
        congr 1; ext v; simp [mem_latticeBall_iff, hsub_eq]
      have hcard_eq₂ :
          (latticeBall hd Λ ρ hρ hΛ 0 (by linarith : 0 ≤ (2 * (k : ℝ) + 2) * R + R)).card =
          (latticeBall hd Λ ρ hρ hΛ 0 (by positivity : 0 ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) * R)).card := by
        congr 1; ext v; simp [mem_latticeBall_iff, hadd_eq]
      rw [hcard_eq₁, hcard_eq₂] at hstep
      calc c ^ (k + 1) = c * c ^ k := by rw [pow_succ']
        _ ≤ c * ((latticeBall hd Λ ρ hρ hΛ 0 (by positivity : 0 ≤ (2 * (k : ℝ) + 1) * R)).card : ℝ) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ _ := hstep
  -- Contradict polynomial upper bound from `card_latticeBall_le`!
  set A : ℝ := 4 * R / ρ + 2 * R / ρ + 1
  have hA_pos : 0 < A := by positivity
  have hpoly : ∀ k : ℕ, 1 ≤ k → c ^ k ≤ A ^ (2 * d) * (k : ℝ) ^ (2 * d) := by
    intro k hk
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hpack := card_latticeBall_le hd Λ ρ hρ hΛ 0 (by positivity : 0 ≤ (2 * (k : ℝ) + 1) * R)
    have hlin : 2 * ((2 * (k : ℝ) + 1) * R) / ρ + 1 ≤ A * (k : ℝ) := by
      have h1 : 2 * ((2 * (k : ℝ) + 1) * R) / ρ + 1 =
          (4 * R / ρ) * (k : ℝ) + (2 * R / ρ + 1) := by ring
      rw [h1]
      have h2 : 0 ≤ 2 * R / ρ + 1 := by positivity
      nlinarith
    have hpow_le : (2 * ((2 * (k : ℝ) + 1) * R) / ρ + 1) ^ (2 * d) ≤ (A * (k : ℝ)) ^ (2 * d) :=
      pow_le_pow_left₀ (by positivity) hlin (2 * d)
    rw [mul_pow] at hpow_le
    exact (hexp k).trans (hpack.trans hpow_le)
  -- Since `c > 1`, `(k : ℝ) ^ (2 * d) / c ^ k → 0`, contradicting `1 / A ^ (2 * d) ≤ (k : ℝ) ^ (2 * d) / c ^ k`.
  have htend : Tendsto (fun k : ℕ => (k : ℝ) ^ (2 * d) / c ^ k) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt (2 * d) hc_gt_one
  have hev := htend.eventually (gt_mem_nhds (inv_pos.mpr (pow_pos hA_pos (2 * d))))
  obtain ⟨k, hk_lt, hk1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hbound := hpoly k hk1
  have hck_pos : 0 < c ^ k := pow_pos (by linarith) k
  have hApow_pos : 0 < A ^ (2 * d) := pow_pos hA_pos (2 * d)
  have hge : (A ^ (2 * d))⁻¹ ≤ (k : ℝ) ^ (2 * d) / c ^ k := by
    rw [inv_eq_one_div, div_le_div_iff₀ hApow_pos hck_pos, one_mul, mul_comm]
    exact hbound
  linarith

end LatticeBallPacking

end OMASawin90

open MeasureTheory Metric Set Finset Filter EuclideanGeometry OMASawin90 in
open scoped EuclideanGeometry in
theorem OMA.solution : type_of% @Erdos90.sawin_lattice_reduction := by
  intro d hd R hR Λ ρ hρ hΛ π hπ S hS_norm hS_proj
  classical
  have hR_nn : (0 : ℝ) ≤ R := by linarith
  have hR1_nn : (0 : ℝ) ≤ R - 1 := by linarith
  obtain ⟨x, hx_pos, hx_ratio⟩ := exists_center_good_ratio hd hR Λ ρ hρ hΛ
  let U₀ : Finset Λ := latticeBall hd Λ ρ hρ hΛ x hR_nn
  let A₀ : Finset Λ := latticeBall hd Λ ρ hρ hΛ x hR1_nn
  let U : Finset ℝ² := U₀.image π
  have hU_card : U.card = U₀.card := Finset.card_image_of_injective U₀ hπ
  refine ⟨U, hU_card ▸ hx_pos, ?_, ?_⟩
  · rw [hU_card]
    exact card_latticeBall_le hd Λ ρ hρ hΛ x hR_nn
  · -- Inject `A₀ ×ˢ S` into ordered unit-distance pairs of `U` via `(w, v) ↦ (π w, π (w + v))`.
    let P : Finset (ℝ² × ℝ²) := (U ×ˢ U).filter (fun p => dist p.1 p.2 = 1)
    let g : Λ × Λ → ℝ² × ℝ² := fun p => (π p.1, π (p.1 + p.2))
    have hg_maps : ∀ p ∈ A₀ ×ˢ S, g p ∈ P := by
      rintro ⟨w, v⟩ hp
      simp only [Finset.mem_product] at hp
      rcases hp with ⟨hw, hv⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, g]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · refine Finset.mem_image_of_mem π ?_
        rw [mem_latticeBall_iff] at hw ⊢
        exact Metric.ball_subset_ball (by linarith) hw
      · refine Finset.mem_image_of_mem π ?_
        rw [mem_latticeBall_iff] at hw ⊢
        rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
        have hadd : ((w + v : Λ) : EuclideanSpace ℝ (Fin (2 * d))) - x =
            ((w : EuclideanSpace ℝ (Fin (2 * d))) - x) + (v : EuclideanSpace ℝ (Fin (2 * d))) := by
          simp [add_sub_right_comm]
        rw [hadd]
        calc ‖((w : EuclideanSpace ℝ (Fin (2 * d))) - x) + (v : EuclideanSpace ℝ (Fin (2 * d)))‖
            ≤ ‖(w : EuclideanSpace ℝ (Fin (2 * d))) - x‖ +
                ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖ := norm_add_le _ _
          _ < (R - 1) + 1 := add_lt_add_of_lt_of_le hw (hS_norm v hv)
          _ = R := sub_add_cancel R 1
      · rw [dist_eq_norm, map_add, sub_add_cancel_left, norm_neg]
        exact hS_proj v hv
    have hg_inj : Set.InjOn g ↑(A₀ ×ˢ S) := by
      rintro ⟨w₁, v₁⟩ _ ⟨w₂, v₂⟩ _ heq
      simp only [g, Prod.mk.injEq] at heq
      have hw : w₁ = w₂ := hπ heq.1
      subst hw
      have hv : v₁ = v₂ := add_left_cancel (hπ heq.2)
      rw [hv]
    have hcard_pairs : A₀.card * S.card ≤ P.card := by
      have h1 : (A₀ ×ˢ S).card = ((A₀ ×ˢ S).image g).card :=
        (Finset.card_image_of_injOn hg_inj).symm
      rw [← Finset.card_product, h1]
      exact Finset.card_le_card (Finset.image_subset_iff.mpr hg_maps)
    have hP_le : P.card ≤ 2 * unitDistNum U :=
      card_ordered_unit_pairs_le_two_mul_unitDistNum U
    have hnat : (A₀.card : ℝ) * (S.card : ℝ) ≤ 2 * (unitDistNum U : ℝ) := by
      exact_mod_cast (hcard_pairs.trans hP_le)
    calc ((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ) * (U.card : ℝ)
        = (((1 : ℝ) - 1 / R) ^ (2 * d) * (U₀.card : ℝ)) * (S.card : ℝ) := by
          rw [hU_card]; ring
      _ ≤ (A₀.card : ℝ) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right hx_ratio (Nat.cast_nonneg _)
      _ ≤ 2 * (unitDistNum U : ℝ) := hnat

