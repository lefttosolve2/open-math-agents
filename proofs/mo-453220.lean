import OMAStatements.S_mo_453220

namespace OMA.P_mo_453220

open OMA.S_mo_453220

/-! ### Section 1: Pairing & Cone Linearity Helpers -/

private lemma dotQ_cast {d : ℕ} (m u : Fin d → ℤ) :
    dotQ m (fun i => (u i : ℚ)) = (dotZ m u : ℚ) := by
  unfold dotQ dotZ
  push_cast
  rfl

private lemma dotQ_add {d : ℕ} (m : Fin d → ℤ) (v w : Fin d → ℚ) :
    dotQ m (v + w) = dotQ m v + dotQ m w := by
  unfold dotQ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.add_apply, mul_add]

private lemma dotQ_neg {d : ℕ} (m : Fin d → ℤ) (v : Fin d → ℚ) :
    dotQ m (-v) = -dotQ m v := by
  unfold dotQ
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.neg_apply]

private lemma dotQ_smul {d : ℕ} (m : Fin d → ℤ) (c : ℚ) (v : Fin d → ℚ) :
    dotQ m (fun i => c * v i) = c * dotQ m v := by
  unfold dotQ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma dotQ_add_smul_u {d : ℕ} (m u : Fin d → ℤ) (v : Fin d → ℚ) (t : ℚ) :
    dotQ m (fun i => v i + t * (u i : ℚ)) = dotQ m v + t * (dotZ m u : ℚ) := by
  unfold dotQ dotZ
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma dotQ_modRay {d : ℕ} {m u : Fin d → ℤ} {v w : Fin d → ℚ}
    (hmod : ModRay u v w) (h0 : dotZ m u = 0) :
    dotQ m v = dotQ m w := by
  rcases hmod with ⟨t, ht⟩
  have hv : v = fun i => w i + t * (u i : ℚ) := by
    funext i
    have hi := ht i
    calc v i = (v i - w i) + w i := (sub_add_cancel (v i) (w i)).symm
      _ = t * (u i : ℚ) + w i := by rw [hi]
      _ = w i + t * (u i : ℚ) := add_comm _ _
  rw [hv, dotQ_add_smul_u, h0]
  simp

private lemma dotZ_sub {d : ℕ} (q p u : Fin d → ℤ) :
    dotZ (q - p) u = dotZ q u - dotZ p u := by
  unfold dotZ
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.sub_apply, sub_mul]

private lemma dotZ_add_left {d : ℕ} (m₁ m₂ u : Fin d → ℤ) :
    dotZ (m₁ + m₂) u = dotZ m₁ u + dotZ m₂ u := by
  unfold dotZ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.add_apply, add_mul]

private lemma memCone_add {d : ℕ} {σ : RatCone d} {v w : Fin d → ℚ}
    (hv : memCone σ v) (hw : memCone σ w) : memCone σ (v + w) := by
  intro m hm
  rw [dotQ_add]
  exact add_nonneg (hv m hm) (hw m hm)

private lemma memCone_smul {d : ℕ} {σ : RatCone d} {c : ℚ} {v : Fin d → ℚ}
    (hc : 0 ≤ c) (hv : memCone σ v) : memCone σ (fun i => c * v i) := by
  intro m hm
  rw [dotQ_smul]
  exact mul_nonneg hc (hv m hm)

private lemma u_mem_ray {d : ℕ} {ρ : RatCone d} {u : Fin d → ℤ} (hray : IsRay ρ u) :
    memCone ρ (fun i => (u i : ℚ)) := by
  rw [hray.2]
  exact ⟨1, zero_le_one, by funext i; simp⟩

private lemma u_mem_of_face {d : ℕ} {ρ σ : RatCone d} {u : Fin d → ℤ}
    (hray : IsRay ρ u) (hface : IsFace ρ σ) :
    memCone σ (fun i => (u i : ℚ)) := by
  rcases hface with ⟨m, _, hm⟩
  exact ((hm _).mp (u_mem_ray hray)).1

private lemma dotZ_nonneg_of_inDual {d : ℕ} {ρ σ : RatCone d} {u : Fin d → ℤ}
    (hray : IsRay ρ u) (hface : IsFace ρ σ) {m : Fin d → ℤ} (hm : InDualCone σ m) :
    0 ≤ dotZ m u := by
  have hu := u_mem_of_face hray hface
  have hq : (0 : ℚ) ≤ (dotZ m u : ℚ) := by
    rw [← dotQ_cast]
    exact hm _ hu
  exact_mod_cast hq

private lemma dotZ_nonneg_of_mem_ineqs {d : ℕ} {ρ σ : RatCone d} {u : Fin d → ℤ}
    (hray : IsRay ρ u) (hface : IsFace ρ σ) {m : Fin d → ℤ} (hm : m ∈ σ.ineqs) :
    0 ≤ dotZ m u := by
  have hu := u_mem_of_face hray hface
  have hq : (0 : ℚ) ≤ (dotZ m u : ℚ) := by
    rw [← dotQ_cast]
    exact hu m hm
  exact_mod_cast hq

private lemma memCone_interCone {d : ℕ} (σ₁ σ₂ : RatCone d) (v : Fin d → ℚ) :
    memCone (interCone σ₁ σ₂) v ↔ memCone σ₁ v ∧ memCone σ₂ v := by
  unfold memCone interCone
  simp only [List.mem_append]
  constructor
  · intro h
    exact ⟨fun m hm => h m (Or.inl hm), fun m hm => h m (Or.inr hm)⟩
  · rintro ⟨h₁, h₂⟩ m (hm | hm)
    · exact h₁ m hm
    · exact h₂ m hm

/-! ### Section 2: Part (1) — Quotient Projection & Strong Convexity -/

private lemma exists_shift {d : ℕ} (u : Fin d → ℤ) (v : Fin d → ℚ) :
    ∀ (L : List (Fin d → ℤ)),
      (∀ m ∈ L, 0 ≤ dotZ m u) →
      (∀ m ∈ L, dotZ m u = 0 → 0 ≤ dotQ m v) →
      ∃ t : ℚ, ∀ m ∈ L, 0 ≤ dotQ m v + t * (dotZ m u : ℚ)
  | [], _, _ => ⟨0, by simp⟩
  | m :: L, hpos, hv => by
    have hposL : ∀ m' ∈ L, 0 ≤ dotZ m' u := fun m' hm' => hpos m' (List.mem_cons_of_mem m hm')
    have hvL : ∀ m' ∈ L, dotZ m' u = 0 → 0 ≤ dotQ m' v :=
      fun m' hm' h0 => hv m' (List.mem_cons_of_mem m hm') h0
    rcases exists_shift u v L hposL hvL with ⟨t₀, ht₀⟩
    by_cases h0 : dotZ m u = 0
    · refine ⟨t₀, ?_⟩
      intro m' hm'
      rcases List.mem_cons.mp hm' with rfl | hmL
      · rw [h0]
        simpa using hv m' List.mem_cons_self h0
      · exact ht₀ m' hmL
    · have hm_nonneg : 0 ≤ dotZ m u := hpos m List.mem_cons_self
      have hm_pos_z : 0 < dotZ m u := lt_of_le_of_ne hm_nonneg (Ne.symm h0)
      have hm_pos : (0 : ℚ) < (dotZ m u : ℚ) := by exact_mod_cast hm_pos_z
      let t₁ : ℚ := -dotQ m v / (dotZ m u : ℚ)
      refine ⟨max t₀ t₁, ?_⟩
      intro m' hm'
      rcases List.mem_cons.mp hm' with rfl | hmL
      · have hle : t₁ ≤ max t₀ t₁ := le_max_right t₀ t₁
        have hmul : t₁ * (dotZ m' u : ℚ) ≤ max t₀ t₁ * (dotZ m' u : ℚ) :=
          mul_le_mul_of_nonneg_right hle (le_of_lt hm_pos)
        have hcalc : dotQ m' v + t₁ * (dotZ m' u : ℚ) = 0 := by
          dsimp [t₁]
          rw [div_mul_cancel₀ _ (ne_of_gt hm_pos)]
          ring
        calc (0 : ℚ) = dotQ m' v + t₁ * (dotZ m' u : ℚ) := hcalc.symm
          _ ≤ dotQ m' v + max t₀ t₁ * (dotZ m' u : ℚ) := add_le_add_right hmul _
      · have hle : t₀ ≤ max t₀ t₁ := le_max_left t₀ t₁
        have hm'_nonneg : (0 : ℚ) ≤ (dotZ m' u : ℚ) := by exact_mod_cast hposL m' hmL
        have hmul : t₀ * (dotZ m' u : ℚ) ≤ max t₀ t₁ * (dotZ m' u : ℚ) :=
          mul_le_mul_of_nonneg_right hle hm'_nonneg
        exact le_trans (ht₀ m' hmL) (add_le_add_right hmul _)

private lemma starCone_mem_iff {d : ℕ} {ρ σ : RatCone d} {u : Fin d → ℤ}
    (hray : IsRay ρ u) (hface : IsFace ρ σ) (v : Fin d → ℚ) :
    memCone (starCone u σ) v ↔ ∃ w : Fin d → ℚ, memCone σ w ∧ ModRay u v w := by
  constructor
  · intro hv
    have hpos : ∀ m ∈ σ.ineqs, 0 ≤ dotZ m u := fun m hm => dotZ_nonneg_of_mem_ineqs hray hface hm
    have hv0 : ∀ m ∈ σ.ineqs, dotZ m u = 0 → 0 ≤ dotQ m v := by
      intro m hm h0
      apply hv m
      unfold starCone
      exact List.mem_filter.mpr ⟨hm, decide_eq_true h0⟩
    rcases exists_shift u v σ.ineqs hpos hv0 with ⟨t, ht⟩
    refine ⟨fun i => v i + t * (u i : ℚ), ?_, ⟨-t, ?_⟩⟩
    · intro m hm
      rw [dotQ_add_smul_u]
      exact ht m hm
    · intro i
      ring
  · rintro ⟨w, hw, hmod⟩ m hm
    unfold starCone at hm
    rcases List.mem_filter.mp hm with ⟨hmσ, h0b⟩
    have h0 : dotZ m u = 0 := of_decide_eq_true h0b
    rw [dotQ_modRay hmod h0]
    exact hw m hmσ

private lemma starCone_strongly_convex {d : ℕ} {ρ σ : RatCone d} {u : Fin d → ℤ}
    (hray : IsRay ρ u) (hface : IsFace ρ σ) (v : Fin d → ℚ)
    (hv : memCone (starCone u σ) v) (hnv : memCone (starCone u σ) (-v)) :
    ModRay u v 0 := by
  rcases (starCone_mem_iff hray hface v).mp hv with ⟨w₁, hw₁, t₁, ht₁⟩
  rcases (starCone_mem_iff hray hface (-v)).mp hnv with ⟨w₂, hw₂, t₂, ht₂⟩
  rcases hface with ⟨m, hm_dual, hm_eq⟩
  have hmu : dotQ m (fun i => (u i : ℚ)) = 0 := ((hm_eq _).mp (u_mem_ray hray)).2
  have hsum_w : w₁ + w₂ = fun i => -(t₁ + t₂) * (u i : ℚ) := by
    funext i
    have h1 := ht₁ i
    have h2 := ht₂ i
    simp only [Pi.add_apply, Pi.neg_apply] at h2 ⊢
    have : (v i - w₁ i) + (-v i - w₂ i) = t₁ * (u i : ℚ) + t₂ * (u i : ℚ) := by
      rw [h1, h2]
    have hneg : -(w₁ i + w₂ i) = (t₁ + t₂) * (u i : ℚ) := by
      calc -(w₁ i + w₂ i) = (v i - w₁ i) + (-v i - w₂ i) := by ring
        _ = t₁ * (u i : ℚ) + t₂ * (u i : ℚ) := this
        _ = (t₁ + t₂) * (u i : ℚ) := by ring
    calc w₁ i + w₂ i = -(-(w₁ i + w₂ i)) := (neg_neg _).symm
      _ = -((t₁ + t₂) * (u i : ℚ)) := by rw [hneg]
      _ = -(t₁ + t₂) * (u i : ℚ) := by ring
  have hdot_sum : dotQ m w₁ + dotQ m w₂ = 0 := by
    rw [← dotQ_add, hsum_w, dotQ_smul, hmu, mul_zero]
  have hw₁_nonneg : 0 ≤ dotQ m w₁ := hm_dual w₁ hw₁
  have hw₂_nonneg : 0 ≤ dotQ m w₂ := hm_dual w₂ hw₂
  have hdot_w₁ : dotQ m w₁ = 0 := by
    have hle : dotQ m w₁ ≤ 0 := by
      have : dotQ m w₁ = -dotQ m w₂ := eq_neg_of_add_eq_zero_left hdot_sum
      rw [this]
      exact neg_nonpos.mpr hw₂_nonneg
    exact le_antisymm hle hw₁_nonneg
  have hw₁_rho : memCone ρ w₁ := (hm_eq w₁).mpr ⟨hw₁, hdot_w₁⟩
  rcases (hray.2 w₁).mp hw₁_rho with ⟨c, _, hwc⟩
  refine ⟨c + t₁, ?_⟩
  intro i
  have h1 := ht₁ i
  have hwci : w₁ i = c * (u i : ℚ) := congrFun hwc i
  simp only [Pi.zero_apply, sub_zero]
  calc v i = (v i - w₁ i) + w₁ i := (sub_add_cancel (v i) (w₁ i)).symm
    _ = t₁ * (u i : ℚ) + c * (u i : ℚ) := by rw [h1, hwci]
    _ = (c + t₁) * (u i : ℚ) := by ring

/-! ### Section 3: Part (2a) & (2b) — Faces and Intersections of Star(ρ) -/

private lemma isFace_of_sameCone_left {d : ℕ} {τ₁ τ₂ σ : RatCone d}
    (hsame : SameCone τ₁ τ₂) (hface : IsFace τ₁ σ) : IsFace τ₂ σ := by
  rcases hface with ⟨m, hm, heq⟩
  exact ⟨m, hm, fun v => (hsame v).symm.trans (heq v)⟩

private lemma isFace_sub_face {d : ℕ} {ρ τ σ : RatCone d}
    (hρσ : IsFace ρ σ) (hτσ : IsFace τ σ) (hsub : ∀ v, memCone ρ v → memCone τ v) :
    IsFace ρ τ := by
  rcases hρσ with ⟨m, hm, hmeq⟩
  rcases hτσ with ⟨_, _, hτeq⟩
  refine ⟨m, ?_, ?_⟩
  · intro v hv
    exact hm v ((hτeq v).mp hv).1
  · intro v
    constructor
    · intro hv
      exact ⟨hsub v hv, ((hmeq v).mp hv).2⟩
    · rintro ⟨hvτ, hmv⟩
      exact (hmeq v).mpr ⟨((hτeq v).mp hvτ).1, hmv⟩

private lemma starCone_quotFace_of_face {d : ℕ} {ρ τ σ : RatCone d} {u : Fin d → ℤ}
    (hray : IsRay ρ u) (hρσ : IsFace ρ σ) (hτσ : IsFace τ σ) (hρτ : IsFace ρ τ) :
    IsQuotFace u (starCone u τ) (starCone u σ) := by
  rcases hτσ with ⟨m, hm, hmeq⟩
  have huτ : memCone τ (fun i => (u i : ℚ)) := u_mem_of_face hray hρτ
  have hmu_q : dotQ m (fun i => (u i : ℚ)) = 0 := ((hmeq _).mp huτ).2
  have hmu : dotZ m u = 0 := by
    rw [dotQ_cast] at hmu_q
    exact_mod_cast hmu_q
  refine ⟨m, hmu, ?_, ?_⟩
  · intro v hv
    rcases (starCone_mem_iff hray hρσ v).mp hv with ⟨w, hw, hmod⟩
    rw [dotQ_modRay hmod hmu]
    exact hm w hw
  · intro v
    rw [starCone_mem_iff hray hρτ v, starCone_mem_iff hray hρσ v]
    constructor
    · rintro ⟨w, hwτ, hmod⟩
      have hw := (hmeq w).mp hwτ
      exact ⟨⟨w, hw.1, hmod⟩, by rw [dotQ_modRay hmod hmu, hw.2]⟩
    · rintro ⟨⟨w, hwσ, hmod⟩, hmv⟩
      refine ⟨w, (hmeq w).mpr ⟨hwσ, ?_⟩, hmod⟩
      rw [← dotQ_modRay hmod hmu]
      exact hmv

private lemma starCone_face_closed {d : ℕ} (Δ : Fan d) {ρ σ : RatCone d} {u : Fin d → ℤ}
    (hray : IsRay ρ u) (hσ : σ ∈ Δ.cones) (hρσ : IsFace ρ σ)
    (τ : RatCone d) (hτ : IsQuotFace u τ (starCone u σ)) :
    ∃ τ' ∈ Δ.cones, IsFace ρ τ' ∧ SameCone τ (starCone u τ') := by
  rcases hτ with ⟨m, hmu, hm_dual, hmeq⟩
  let τ₀ : RatCone d := ⟨m :: (-m) :: σ.ineqs⟩
  have hτ₀_mem : ∀ v : Fin d → ℚ, memCone τ₀ v ↔ memCone σ v ∧ dotQ m v = 0 := by
    intro v
    constructor
    · intro hv
      have h1 : 0 ≤ dotQ m v := hv m List.mem_cons_self
      have h2 : 0 ≤ dotQ (-m) v := hv (-m) (List.mem_cons_of_mem _ List.mem_cons_self)
      have hneg : dotQ (-m) v = -dotQ m v := by
        unfold dotQ
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Pi.neg_apply]
      rw [hneg] at h2
      have hzero : dotQ m v = 0 := le_antisymm (neg_nonneg.mp h2) h1
      exact ⟨fun m' hm' => hv m' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm')), hzero⟩
    · rintro ⟨hvσ, hmv⟩ m' hm'
      rcases List.mem_cons.mp hm' with rfl | hm'
      · rw [hmv]
      · rcases List.mem_cons.mp hm' with rfl | hm'
        · have hneg : dotQ (-m) v = -dotQ m v := by
            unfold dotQ
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Pi.neg_apply]
          rw [hneg, hmv, neg_zero]
        · exact hvσ m' hm'
  have hm_dual_σ : InDualCone σ m := by
    intro v hv
    apply hm_dual v
    exact (starCone_mem_iff hray hρσ v).mpr ⟨v, hv, 0, fun i => by simp⟩
  have hτ₀_face : IsFace τ₀ σ := ⟨m, hm_dual_σ, hτ₀_mem⟩
  rcases Δ.face_closed σ hσ τ₀ hτ₀_face with ⟨τ', hτ'mem, hsame⟩
  have hρ_sub_τ' : ∀ v, memCone ρ v → memCone τ' v := by
    intro v hvρ
    apply (hsame v).mp
    apply (hτ₀_mem v).mpr
    rcases hρσ with ⟨_, _, hρeq⟩
    refine ⟨((hρeq v).mp hvρ).1, ?_⟩
    rcases (hray.2 v).mp hvρ with ⟨c, _, rfl⟩
    rw [dotQ_smul, dotQ_cast, hmu]
    simp
  have hτ'_face : IsFace τ' σ := isFace_of_sameCone_left hsame hτ₀_face
  have hρτ' : IsFace ρ τ' := isFace_sub_face hρσ hτ'_face hρ_sub_τ'
  refine ⟨τ', hτ'mem, hρτ', ?_⟩
  intro v
  rw [hmeq v, starCone_mem_iff hray hρτ' v, starCone_mem_iff hray hρσ v]
  constructor
  · rintro ⟨⟨w, hwσ, hmod⟩, hmv⟩
    refine ⟨w, (hsame w).mp ((hτ₀_mem w).mpr ⟨hwσ, ?_⟩), hmod⟩
    rw [← dotQ_modRay hmod hmu]
    exact hmv
  · rintro ⟨w, hwτ', hmod⟩
    have hw := (hτ₀_mem w).mp ((hsame w).mpr hwτ')
    exact ⟨⟨w, hw.1, hmod⟩, by rw [dotQ_modRay hmod hmu, hw.2]⟩

private lemma starCone_inter_same {d : ℕ} {ρ σ₁ σ₂ : RatCone d} {u : Fin d → ℤ}
    (hray : IsRay ρ u) (hρσ₁ : IsFace ρ σ₁) (hρσ₂ : IsFace ρ σ₂)
    (hρinter : IsFace ρ (interCone σ₁ σ₂)) :
    SameCone (interCone (starCone u σ₁) (starCone u σ₂)) (starCone u (interCone σ₁ σ₂)) := by
  intro v
  rw [memCone_interCone, starCone_mem_iff hray hρσ₁ v, starCone_mem_iff hray hρσ₂ v,
      starCone_mem_iff hray hρinter v]
  constructor
  · rintro ⟨⟨w₁, hw₁, t₁, ht₁⟩, ⟨w₂, hw₂, t₂, ht₂⟩⟩
    have hu₁ : memCone σ₁ (fun i => (u i : ℚ)) := u_mem_of_face hray hρσ₁
    have hu₂ : memCone σ₂ (fun i => (u i : ℚ)) := u_mem_of_face hray hρσ₂
    by_cases hle : t₁ ≤ t₂
    · have hw₁_eq : w₁ = w₂ + fun i => (t₂ - t₁) * (u i : ℚ) := by
        funext i
        have h1 := ht₁ i
        have h2 := ht₂ i
        simp only [Pi.add_apply]
        calc w₁ i = v i - (v i - w₁ i) := by ring
          _ = v i - t₁ * (u i : ℚ) := by rw [h1]
          _ = (v i - w₂ i) + w₂ i - t₁ * (u i : ℚ) := by ring
          _ = t₂ * (u i : ℚ) + w₂ i - t₁ * (u i : ℚ) := by rw [h2]
          _ = w₂ i + (t₂ - t₁) * (u i : ℚ) := by ring
      have hw₁_in₂ : memCone σ₂ w₁ := by
        rw [hw₁_eq]
        exact memCone_add hw₂ (memCone_smul (sub_nonneg.mpr hle) hu₂)
      exact ⟨w₁, (memCone_interCone σ₁ σ₂ w₁).mpr ⟨hw₁, hw₁_in₂⟩, ⟨t₁, ht₁⟩⟩
    · have hge : t₂ ≤ t₁ := le_of_not_ge hle
      have hw₂_eq : w₂ = w₁ + fun i => (t₁ - t₂) * (u i : ℚ) := by
        funext i
        have h1 := ht₁ i
        have h2 := ht₂ i
        simp only [Pi.add_apply]
        calc w₂ i = v i - (v i - w₂ i) := by ring
          _ = v i - t₂ * (u i : ℚ) := by rw [h2]
          _ = (v i - w₁ i) + w₁ i - t₂ * (u i : ℚ) := by ring
          _ = t₁ * (u i : ℚ) + w₁ i - t₂ * (u i : ℚ) := by rw [h1]
          _ = w₁ i + (t₁ - t₂) * (u i : ℚ) := by ring
      have hw₂_in₁ : memCone σ₁ w₂ := by
        rw [hw₂_eq]
        exact memCone_add hw₁ (memCone_smul (sub_nonneg.mpr hge) hu₁)
      exact ⟨w₂, (memCone_interCone σ₁ σ₂ w₂).mpr ⟨hw₂_in₁, hw₂⟩, ⟨t₂, ht₂⟩⟩
  · rintro ⟨w, hw, hmod⟩
    rcases (memCone_interCone σ₁ σ₂ w).mp hw with ⟨hw₁, hw₂⟩
    exact ⟨⟨w, hw₁, hmod⟩, ⟨w, hw₂, hmod⟩⟩

/-! ### Section 4: Part (2c) — Completeness of Star(ρ) -/

private lemma rat_exists_nat_gt (q : ℚ) : ∃ N : ℕ, q < (N : ℚ) := by
  let k : ℕ := q.num.natAbs
  refine ⟨k + 1, ?_⟩
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hden_ge : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hnum_le : (q.num : ℚ) ≤ (k : ℚ) := by
    have hle : q.num ≤ (k : ℤ) := Int.le_natAbs
    have hq : (q.num : ℚ) ≤ ((k : ℤ) : ℚ) := Int.cast_le.mpr hle
    simpa using hq
  have h1 : (k : ℚ) < ((k + 1 : ℕ) : ℚ) := by
    push_cast
    exact lt_add_one _
  have h2 : ((k + 1 : ℕ) : ℚ) ≤ ((k + 1 : ℕ) : ℚ) * (q.den : ℚ) := by
    have hnn : (0 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
    calc ((k + 1 : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) * 1 := (mul_one _).symm
      _ ≤ ((k + 1 : ℕ) : ℚ) * (q.den : ℚ) := mul_le_mul_of_nonneg_left hden_ge hnn
  have hlt : (q.num : ℚ) < ((k + 1 : ℕ) : ℚ) * (q.den : ℚ) :=
    lt_of_le_of_lt hnum_le (lt_of_lt_of_le h1 h2)
  calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    _ < ((k + 1 : ℕ) : ℚ) := (div_lt_iff₀ hden_pos).mpr hlt

private lemma exists_unbounded_of_list_cover {α : Type*} :
    ∀ (L : List α) (P : α → ℕ → Prop),
      (∀ n : ℕ, ∃ a ∈ L, P a n) →
      ∃ a ∈ L, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ P a n
  | [], _, h => by
    rcases h 0 with ⟨_, ha, _⟩
    exact nomatch ha
  | a :: L, P, h => by
    by_cases ha : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ P a n
    · exact ⟨a, List.mem_cons_self, ha⟩
    · push Not at ha
      rcases ha with ⟨N₀, hN₀⟩
      have hL : ∀ k : ℕ, ∃ b ∈ L, P b (N₀ + k) := by
        intro k
        rcases h (N₀ + k) with ⟨b, hb, hPb⟩
        rcases List.mem_cons.mp hb with rfl | hbL
        · exact absurd hPb (hN₀ (N₀ + k) (Nat.le_add_right N₀ k))
        · exact ⟨b, hbL, hPb⟩
      rcases exists_unbounded_of_list_cover L (fun b k => P b (N₀ + k)) hL with ⟨b, hbL, hbunb⟩
      refine ⟨b, List.mem_cons_of_mem a hbL, ?_⟩
      intro N
      rcases hbunb N with ⟨k, hkN, hPb⟩
      exact ⟨N₀ + k, le_trans hkN (Nat.le_add_left k N₀), hPb⟩

private lemma starCone_complete {d : ℕ} (Δ : Fan d) (hcomp : Δ.IsComplete)
    (ρ : RatCone d) (hρ : ρ ∈ Δ.cones) (u : Fin d → ℤ) (hray : IsRay ρ u)
    (v : Fin d → ℚ) :
    ∃ σ ∈ Δ.cones, IsFace ρ σ ∧ memCone (starCone u σ) v := by
  let P : RatCone d → ℕ → Prop := fun σ n => memCone σ (fun i => v i + (n : ℚ) * (u i : ℚ))
  have hcover : ∀ n : ℕ, ∃ σ ∈ Δ.cones, P σ n :=
    fun n => hcomp (fun i => v i + (n : ℚ) * (u i : ℚ))
  rcases exists_unbounded_of_list_cover Δ.cones P hcover with ⟨σ, hσ, hunb⟩
  have huσ : memCone σ (fun i => (u i : ℚ)) := by
    intro m hm
    by_contra hneg
    have hlt : dotQ m (fun i => (u i : ℚ)) < 0 := lt_of_not_ge hneg
    have hpos : 0 < -dotQ m (fun i => (u i : ℚ)) := neg_pos.mpr hlt
    rcases rat_exists_nat_gt (dotQ m v / (-dotQ m (fun i => (u i : ℚ)))) with ⟨N, hN⟩
    rcases hunb N with ⟨n, hNn, hPn⟩
    have hn_ge : (N : ℚ) ≤ (n : ℚ) := by exact_mod_cast hNn
    have hgt : dotQ m v / (-dotQ m (fun i => (u i : ℚ))) < (n : ℚ) := lt_of_lt_of_le hN hn_ge
    have hmul : dotQ m v < (n : ℚ) * (-dotQ m (fun i => (u i : ℚ))) :=
      (div_lt_iff₀ hpos).mp hgt
    have hge0 : 0 ≤ dotQ m (fun i => v i + (n : ℚ) * (u i : ℚ)) := hPn m hm
    rw [dotQ_add_smul_u, ← dotQ_cast] at hge0
    have hcontr : dotQ m v + (n : ℚ) * dotQ m (fun i => (u i : ℚ)) < 0 := by
      have : dotQ m v + (n : ℚ) * dotQ m (fun i => (u i : ℚ)) =
          dotQ m v - (n : ℚ) * (-dotQ m (fun i => (u i : ℚ))) := by ring
      rw [this]
      exact sub_neg.mpr hmul
    exact not_lt_of_ge hge0 hcontr
  have hinter := Δ.inter_face ρ hρ σ hσ
  have hsame : SameCone (interCone ρ σ) ρ := by
    rcases hinter.1 with ⟨m, _, hmeq⟩
    have hu_inter : memCone (interCone ρ σ) (fun i => (u i : ℚ)) :=
      (memCone_interCone ρ σ _).mpr ⟨u_mem_ray hray, huσ⟩
    have hmu : dotQ m (fun i => (u i : ℚ)) = 0 := ((hmeq _).mp hu_inter).2
    intro x
    constructor
    · intro hx
      exact ((memCone_interCone ρ σ x).mp hx).1
    · intro hxρ
      apply (hmeq x).mpr
      refine ⟨hxρ, ?_⟩
      rcases (hray.2 x).mp hxρ with ⟨c, _, rfl⟩
      rw [dotQ_smul, hmu, mul_zero]
  have hρσ : IsFace ρ σ := isFace_of_sameCone_left hsame hinter.2
  rcases hunb 0 with ⟨n, _, hPn⟩
  refine ⟨σ, hσ, hρσ, ?_⟩
  exact (starCone_mem_iff hray hρσ v).mpr ⟨fun i => v i + (n : ℚ) * (u i : ℚ), hPn,
    ⟨-(n : ℚ), fun i => by ring⟩⟩

/-! ### Section 5: Part (3a) & (3b) — Dual Monoid & Closed Embedding Ring Homomorphisms -/

private lemma dual_starCone_iff {d : ℕ} {ρ σ : RatCone d} {u : Fin d → ℤ}
    (hray : IsRay ρ u) (hρσ : IsFace ρ σ) (m : Fin d → ℤ) :
    InDualCone (starCone u σ) m ↔ InDualCone σ m ∧ dotZ m u = 0 := by
  constructor
  · intro hm
    have hmσ : InDualCone σ m := fun v hv =>
      hm v ((starCone_mem_iff hray hρσ v).mpr ⟨v, hv, 0, fun i => by simp⟩)
    have hu_mem : memCone (starCone u σ) (fun i => (u i : ℚ)) := by
      intro m' hm'
      rcases List.mem_filter.mp hm' with ⟨_, h0b⟩
      have h0 : dotZ m' u = 0 := of_decide_eq_true h0b
      rw [dotQ_cast, h0]
      simp
    have hnu_mem : memCone (starCone u σ) (-(fun i => (u i : ℚ))) := by
      intro m' hm'
      rcases List.mem_filter.mp hm' with ⟨_, h0b⟩
      have h0 : dotZ m' u = 0 := of_decide_eq_true h0b
      rw [dotQ_neg, dotQ_cast, h0]
      simp
    have h1 : 0 ≤ dotQ m (fun i => (u i : ℚ)) := hm _ hu_mem
    have h2 : 0 ≤ dotQ m (-(fun i => (u i : ℚ))) := hm _ hnu_mem
    rw [dotQ_neg] at h2
    have hq0 : dotQ m (fun i => (u i : ℚ)) = 0 := le_antisymm (neg_nonneg.mp h2) h1
    rw [dotQ_cast] at hq0
    exact ⟨hmσ, by exact_mod_cast hq0⟩
  · rintro ⟨hmσ, h0⟩ v hv
    rcases (starCone_mem_iff hray hρσ v).mp hv with ⟨w, hw, hmod⟩
    rw [dotQ_modRay hmod h0]
    exact hmσ w hw

private noncomputable def starEmb {d : ℕ} {ρ σ : RatCone d} {u : Fin d → ℤ}
    (hray : IsRay ρ u) (hρσ : IsFace ρ σ) :
    DualMonoid (starCone u σ) →+ DualMonoid σ where
  toFun m' := ⟨m'.1, ((dual_starCone_iff hray hρσ m'.1).mp m'.2).1⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

private lemma starEmb_injective {d : ℕ} {ρ σ : RatCone d} {u : Fin d → ℤ}
    (hray : IsRay ρ u) (hρσ : IsFace ρ σ) :
    Function.Injective (starEmb hray hρσ) := by
  intro a b hab
  exact Subtype.ext (congrArg (fun x : DualMonoid σ => x.1) hab)

private noncomputable def starProjFun {d : ℕ} {R : Type} [CommRing R]
    {ρ σ : RatCone d} {u : Fin d → ℤ} (hray : IsRay ρ u) (hρσ : IsFace ρ σ)
    (f : AddMonoidAlgebra R (DualMonoid σ)) :
    AddMonoidAlgebra R (DualMonoid (starCone u σ)) :=
  f.coeff.sum fun m r =>
    if h : dotZ m.1 u = 0 then
      AddMonoidAlgebra.single ⟨m.1, (dual_starCone_iff hray hρσ m.1).mpr ⟨m.2, h⟩⟩ r
    else 0

private lemma starProjFun_coeff {d : ℕ} {R : Type} [CommRing R]
    {ρ σ : RatCone d} {u : Fin d → ℤ} (hray : IsRay ρ u) (hρσ : IsFace ρ σ)
    (f : AddMonoidAlgebra R (DualMonoid σ)) (m' : DualMonoid (starCone u σ)) :
    (starProjFun hray hρσ f).coeff m' = f.coeff (starEmb hray hρσ m') := by
  classical
  unfold starProjFun
  rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  trans (∑ m ∈ f.coeff.support, if m = starEmb hray hρσ m' then f.coeff m else 0)
  · refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h0 : dotZ m.1 u = 0
    · rw [dif_pos h0]
      let m₀ : DualMonoid (starCone u σ) := ⟨m.1, (dual_starCone_iff hray hρσ m.1).mpr ⟨m.2, h0⟩⟩
      change (AddMonoidAlgebra.single m₀ (f.coeff m)).coeff m' = _
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      have heq : m₀ = m' ↔ m = starEmb hray hρσ m' := by
        constructor
        · intro h
          exact Subtype.ext (congrArg (fun x : DualMonoid (starCone u σ) => x.1) h)
        · intro h
          exact Subtype.ext (congrArg (fun x : DualMonoid σ => x.1) h)
      by_cases h1 : m₀ = m'
      · rw [if_pos h1, if_pos (heq.mp h1)]
      · rw [if_neg h1, if_neg (fun h2 => h1 (heq.mpr h2))]
    · rw [dif_neg h0]
      have hne : m ≠ starEmb hray hρσ m' := by
        intro h
        have hm'0 : dotZ m'.1 u = 0 := ((dual_starCone_iff hray hρσ m'.1).mp m'.2).2
        have hval : m.1 = m'.1 := congrArg (fun x : DualMonoid σ => x.1) h
        rw [hval] at h0
        exact h0 hm'0
      rw [if_neg hne]
      change (0 : AddMonoidAlgebra R (DualMonoid (starCone u σ))).coeff m' = 0
      simp [AddMonoidAlgebra.coeff_zero]
  · rw [Finset.sum_ite_eq']
    by_cases hmem : starEmb hray hρσ m' ∈ f.coeff.support
    · rw [if_pos hmem]
    · rw [if_neg hmem]
      exact (Finsupp.notMem_support_iff.mp hmem).symm

private noncomputable def starProjHom {d : ℕ} {R : Type} [CommRing R]
    {ρ σ : RatCone d} {u : Fin d → ℤ} (hray : IsRay ρ u) (hρσ : IsFace ρ σ) :
    AddMonoidAlgebra R (DualMonoid σ) →+* AddMonoidAlgebra R (DualMonoid (starCone u σ)) where
  toFun := starProjFun hray hρσ
  map_one' := by
    classical
    ext m'
    rw [starProjFun_coeff, AddMonoidAlgebra.one_def, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, Finsupp.single_apply]
    have hiff : (0 : DualMonoid σ) = starEmb hray hρσ m' ↔ (0 : DualMonoid (starCone u σ)) = m' := by
      constructor
      · intro h
        exact Subtype.ext (congrArg (fun x : DualMonoid σ => x.1) h)
      · intro h
        exact Subtype.ext (congrArg (fun x : DualMonoid (starCone u σ) => x.1) h)
    by_cases h0 : (0 : DualMonoid (starCone u σ)) = m'
    · rw [if_pos (hiff.mpr h0), if_pos h0]
    · rw [if_neg (fun h => h0 (hiff.mp h)), if_neg h0]
  map_zero' := by
    ext m'
    simp [starProjFun_coeff, AddMonoidAlgebra.coeff_zero]
  map_add' f g := by
    ext m'
    simp [starProjFun_coeff, AddMonoidAlgebra.coeff_add]
  map_mul' f g := by
    classical
    ext m'
    rw [starProjFun_coeff, AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul]
    have hcoeff_f : ∀ a : DualMonoid (starCone u σ),
        (starProjFun hray hρσ f).coeff a = f.coeff (starEmb hray hρσ a) :=
      starProjFun_coeff hray hρσ f
    have hcoeff_g : ∀ b : DualMonoid (starCone u σ),
        (starProjFun hray hρσ g).coeff b = g.coeff (starEmb hray hρσ b) :=
      starProjFun_coeff hray hρσ g
    let sf := f.coeff.support
    let sg := g.coeff.support
    let sfp := (starProjFun hray hρσ f).coeff.support
    let sgp := (starProjFun hray hρσ g).coeff.support
    show ∑ a ∈ sf, ∑ b ∈ sg, (if a + b = starEmb hray hρσ m' then f.coeff a * g.coeff b else 0) =
         ∑ a' ∈ sfp, ∑ b' ∈ sgp,
           (if a' + b' = m' then (starProjFun hray hρσ f).coeff a' * (starProjFun hray hρσ g).coeff b' else 0)
    have hsub_f : sfp.image (starEmb hray hρσ) ⊆ sf := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rw [Finsupp.mem_support_iff] at ha' ⊢
      rw [← hcoeff_f a']
      exact ha'
    have hsub_g : sgp.image (starEmb hray hρσ) ⊆ sg := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      rw [Finsupp.mem_support_iff] at hb' ⊢
      rw [← hcoeff_g b']
      exact hb'
    have hrhs : ∑ a' ∈ sfp, ∑ b' ∈ sgp,
        (if a' + b' = m' then (starProjFun hray hρσ f).coeff a' * (starProjFun hray hρσ g).coeff b' else 0) =
        ∑ a ∈ sfp.image (starEmb hray hρσ), ∑ b ∈ sgp.image (starEmb hray hρσ),
          (if a + b = starEmb hray hρσ m' then f.coeff a * g.coeff b else 0) := by
      rw [Finset.sum_image (fun x _ y _ h => starEmb_injective hray hρσ h)]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_image (fun x _ y _ h => starEmb_injective hray hρσ h)]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [hcoeff_f a', hcoeff_g b']
      have hiff : a' + b' = m' ↔ starEmb hray hρσ a' + starEmb hray hρσ b' = starEmb hray hρσ m' := by
        rw [← map_add (starEmb hray hρσ)]
        exact ⟨fun h => congrArg _ h, fun h => starEmb_injective hray hρσ h⟩
      by_cases h : a' + b' = m'
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    rw [hrhs]
    have hinner : ∀ a ∈ sf,
        ∑ b ∈ sg, (if a + b = starEmb hray hρσ m' then f.coeff a * g.coeff b else 0) =
        ∑ b ∈ sgp.image (starEmb hray hρσ),
          (if a + b = starEmb hray hρσ m' then f.coeff a * g.coeff b else 0) := by
      intro a _
      symm
      refine Finset.sum_subset hsub_g ?_
      intro b hbg hbnot
      by_cases hab : a + b = starEmb hray hρσ m'
      · exfalso
        have hm'0 : dotZ m'.1 u = 0 := ((dual_starCone_iff hray hρσ m'.1).mp m'.2).2
        have hsum0 : dotZ a.1 u + dotZ b.1 u = 0 := by
          rw [← dotZ_add_left]
          have hval : a.1 + b.1 = m'.1 := congrArg (fun x : DualMonoid σ => x.1) hab
          rw [hval, hm'0]
        have ha_nn : 0 ≤ dotZ a.1 u := dotZ_nonneg_of_inDual hray hρσ a.2
        have hb_nn : 0 ≤ dotZ b.1 u := dotZ_nonneg_of_inDual hray hρσ b.2
        have hb0 : dotZ b.1 u = 0 := by
          have : dotZ b.1 u ≤ 0 := by
            have he : dotZ b.1 u = -dotZ a.1 u := eq_neg_of_add_eq_zero_right hsum0
            rw [he]
            exact neg_nonpos.mpr ha_nn
          exact le_antisymm this hb_nn
        let b' : DualMonoid (starCone u σ) :=
          ⟨b.1, (dual_starCone_iff hray hρσ b.1).mpr ⟨b.2, hb0⟩⟩
        have hb'_mem : b' ∈ sgp := by
          rw [Finsupp.mem_support_iff, hcoeff_g b']
          exact Finsupp.mem_support_iff.mp hbg
        exact hbnot (Finset.mem_image.mpr ⟨b', hb'_mem, Subtype.ext rfl⟩)
      · rw [if_neg hab]
    rw [Finset.sum_congr rfl hinner]
    symm
    refine Finset.sum_subset hsub_f ?_
    intro a haf hanot
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : a + b = starEmb hray hρσ m'
    · exfalso
      have hm'0 : dotZ m'.1 u = 0 := ((dual_starCone_iff hray hρσ m'.1).mp m'.2).2
      have hsum0 : dotZ a.1 u + dotZ b.1 u = 0 := by
        rw [← dotZ_add_left]
        have hval : a.1 + b.1 = m'.1 := congrArg (fun x : DualMonoid σ => x.1) hab
        rw [hval, hm'0]
      have ha_nn : 0 ≤ dotZ a.1 u := dotZ_nonneg_of_inDual hray hρσ a.2
      have hb_nn : 0 ≤ dotZ b.1 u := dotZ_nonneg_of_inDual hray hρσ b.2
      have ha0 : dotZ a.1 u = 0 := by
        have : dotZ a.1 u ≤ 0 := by
          have he : dotZ a.1 u = -dotZ b.1 u := eq_neg_of_add_eq_zero_left hsum0
          rw [he]
          exact neg_nonpos.mpr hb_nn
        exact le_antisymm this ha_nn
      let a' : DualMonoid (starCone u σ) :=
        ⟨a.1, (dual_starCone_iff hray hρσ a.1).mpr ⟨a.2, ha0⟩⟩
      have ha'_mem : a' ∈ sfp := by
        rw [Finsupp.mem_support_iff, hcoeff_f a']
        exact Finsupp.mem_support_iff.mp haf
      exact hanot (Finset.mem_image.mpr ⟨a', ha'_mem, Subtype.ext rfl⟩)
    · rw [if_neg hab]

private lemma starProjHom_surjective {d : ℕ} {R : Type} [CommRing R]
    {ρ σ : RatCone d} {u : Fin d → ℤ} (hray : IsRay ρ u) (hρσ : IsFace ρ σ) :
    Function.Surjective (starProjHom (R := R) hray hρσ) := by
  classical
  intro g
  let f : AddMonoidAlgebra R (DualMonoid σ) :=
    g.coeff.sum fun m' r => AddMonoidAlgebra.single (starEmb hray hρσ m') r
  refine ⟨f, ?_⟩
  ext m'
  change (starProjFun hray hρσ f).coeff m' = g.coeff m'
  rw [starProjFun_coeff]
  dsimp [f]
  rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ a' : DualMonoid (starCone u σ),
      (AddMonoidAlgebra.single (starEmb hray hρσ a') (g.coeff a')).coeff (starEmb hray hρσ m') =
      if a' = m' then g.coeff a' else 0 := by
    intro a'
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : a' = m'
    · rw [if_pos (congrArg _ h), if_pos h]
    · rw [if_neg (fun h' => h (starEmb_injective hray hρσ h')), if_neg h]
  rw [Finset.sum_congr rfl fun a' _ => hterm a', Finset.sum_ite_eq']
  by_cases hmem : m' ∈ g.coeff.support
  · rw [if_pos hmem]
  · rw [if_neg hmem]
    exact (Finsupp.notMem_support_iff.mp hmem).symm

private lemma starProjHom_single_eq {d : ℕ} {R : Type} [CommRing R]
    {ρ σ : RatCone d} {u : Fin d → ℤ} (hray : IsRay ρ u) (hρσ : IsFace ρ σ)
    (m : DualMonoid σ) (r : R) (m' : DualMonoid (starCone u σ)) (hm : m'.1 = m.1) :
    starProjHom hray hρσ (AddMonoidAlgebra.single m r) = AddMonoidAlgebra.single m' r := by
  classical
  ext a'
  change (starProjFun hray hρσ (AddMonoidAlgebra.single m r)).coeff a' =
    (AddMonoidAlgebra.single m' r).coeff a'
  rw [starProjFun_coeff, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
  have hiff : m = starEmb hray hρσ a' ↔ m' = a' := by
    constructor
    · intro h
      exact Subtype.ext (hm.trans (congrArg (fun x : DualMonoid σ => x.1) h))
    · intro h
      exact Subtype.ext (hm.symm.trans (congrArg (fun x : DualMonoid (starCone u σ) => x.1) h))
  by_cases h : m' = a'
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private lemma starProjHom_single_zero {d : ℕ} {R : Type} [CommRing R]
    {ρ σ : RatCone d} {u : Fin d → ℤ} (hray : IsRay ρ u) (hρσ : IsFace ρ σ)
    (m : DualMonoid σ) (r : R) (hne : dotZ m.1 u ≠ 0) :
    starProjHom hray hρσ (AddMonoidAlgebra.single m r) = 0 := by
  classical
  ext a'
  change (starProjFun hray hρσ (AddMonoidAlgebra.single m r)).coeff a' =
    (0 : AddMonoidAlgebra R _).coeff a'
  rw [starProjFun_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hneq : m ≠ starEmb hray hρσ a' := by
    intro h
    have ha'0 : dotZ a'.1 u = 0 := ((dual_starCone_iff hray hρσ a'.1).mp a'.2).2
    have hval : m.1 = a'.1 := congrArg (fun x : DualMonoid σ => x.1) h
    rw [hval] at hne
    exact hne ha'0
  rw [if_neg hneq]

private lemma starProjHom_eq_zero_iff {d : ℕ} {R : Type} [CommRing R]
    {ρ σ : RatCone d} {u : Fin d → ℤ} (hray : IsRay ρ u) (hρσ : IsFace ρ σ)
    (f : AddMonoidAlgebra R (DualMonoid σ)) :
    starProjHom hray hρσ f = 0 ↔ ∀ m : DualMonoid σ, dotZ m.1 u = 0 → f.coeff m = 0 := by
  constructor
  · intro hf m h0
    let m' : DualMonoid (starCone u σ) :=
      ⟨m.1, (dual_starCone_iff hray hρσ m.1).mpr ⟨m.2, h0⟩⟩
    have h := congrArg (fun g : AddMonoidAlgebra R (DualMonoid (starCone u σ)) => g.coeff m') hf
    change (starProjFun hray hρσ f).coeff m' = (0 : AddMonoidAlgebra R _).coeff m' at h
    rw [starProjFun_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
    have heq : starEmb hray hρσ m' = m := Subtype.ext rfl
    rw [heq] at h
    exact h
  · intro hf
    ext m'
    change (starProjFun hray hρσ f).coeff m' = (0 : AddMonoidAlgebra R _).coeff m'
    rw [starProjFun_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact hf (starEmb hray hρσ m') ((dual_starCone_iff hray hρσ m'.1).mp m'.2).2

/-! ### Section 6: Part (4) — Polytope / Normal Fan Description -/

private lemma polytope_starCone_eq {d : ℕ} (u : Fin d → ℤ) (V F : List (Fin d → ℤ))
    (hF : ∀ p ∈ F, p ∈ minFacet V u) :
    SameCone (starCone u (normalCone V F)) (normalCone (minFacet V u) F) := by
  have hineq : ∀ m : Fin d → ℤ,
      m ∈ (starCone u (normalCone V F)).ineqs ↔ m ∈ (normalCone (minFacet V u) F).ineqs := by
    intro m
    unfold starCone normalCone
    simp only [List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨p, hpF, q, hqV, rfl⟩, h0⟩
      refine ⟨p, hpF, q, ?_, rfl⟩
      unfold minFacet
      rw [List.mem_filter, decide_eq_true_eq]
      refine ⟨hqV, ?_⟩
      have hp_min := hF p hpF
      unfold minFacet at hp_min
      rw [List.mem_filter, decide_eq_true_eq] at hp_min
      have hqp : dotZ q u = dotZ p u := by
        rw [dotZ_sub] at h0
        exact sub_eq_zero.mp h0
      intro r hrV
      rw [hqp]
      exact hp_min.2 r hrV
    · rintro ⟨p, hpF, q, hqmin, rfl⟩
      have hp_min := hF p hpF
      unfold minFacet at hp_min hqmin
      rw [List.mem_filter, decide_eq_true_eq] at hp_min hqmin
      refine ⟨⟨p, hpF, q, hqmin.1, rfl⟩, ?_⟩
      rw [dotZ_sub]
      have h1 : dotZ p u ≤ dotZ q u := hp_min.2 q hqmin.1
      have h2 : dotZ q u ≤ dotZ p u := hqmin.2 p hp_min.1
      exact sub_eq_zero.mpr (le_antisymm h2 h1)
  intro v
  unfold memCone
  constructor
  · intro hv m hm
    exact hv m ((hineq m).mpr hm)
  · intro hv m hm
    exact hv m ((hineq m).mp hm)

/-! ### Section 7: Assembly of Main Theorem -/

private theorem main_proof {d : ℕ} (Δ : Fan d) (hcomp : Δ.IsComplete)
    (ρ : RatCone d) (hρ : ρ ∈ Δ.cones) (u : Fin d → ℤ) (hray : IsRay ρ u) :
    (∀ σ ∈ Δ.cones, IsFace ρ σ →
      (∀ v : Fin d → ℚ, memCone (starCone u σ) v ↔ ∃ w : Fin d → ℚ, memCone σ w ∧ ModRay u v w) ∧
      (∀ v : Fin d → ℚ, memCone (starCone u σ) v → memCone (starCone u σ) (-v) → ModRay u v 0)) ∧
    (∀ σ ∈ Δ.cones, IsFace ρ σ →
      (∀ τ : RatCone d, IsQuotFace u τ (starCone u σ) →
        ∃ τ' ∈ Δ.cones, IsFace ρ τ' ∧ SameCone τ (starCone u τ')) ∧
      (∀ τ : RatCone d, IsFace τ σ → IsFace ρ τ →
        IsQuotFace u (starCone u τ) (starCone u σ))) ∧
    (∀ σ₁ ∈ Δ.cones, IsFace ρ σ₁ → ∀ σ₂ ∈ Δ.cones, IsFace ρ σ₂ →
      SameCone (interCone (starCone u σ₁) (starCone u σ₂)) (starCone u (interCone σ₁ σ₂)) ∧
      IsQuotFace u (starCone u (interCone σ₁ σ₂)) (starCone u σ₁) ∧
      IsQuotFace u (starCone u (interCone σ₁ σ₂)) (starCone u σ₂)) ∧
    (∀ v : Fin d → ℚ, ∃ σ ∈ Δ.cones, IsFace ρ σ ∧ memCone (starCone u σ) v) ∧
    (∀ σ ∈ Δ.cones, IsFace ρ σ → ∀ m : Fin d → ℤ,
      InDualCone (starCone u σ) m ↔ InDualCone σ m ∧ dotZ m u = 0) ∧
    (∀ (R : Type) [CommRing R],
      ∃ φ : ∀ (σ : RatCone d), σ ∈ Δ.cones → IsFace ρ σ →
        AddMonoidAlgebra R (DualMonoid σ) →+* AddMonoidAlgebra R (DualMonoid (starCone u σ)),
      (∀ σ (hσ : σ ∈ Δ.cones) (hρσ : IsFace ρ σ),
        Function.Surjective (φ σ hσ hρσ) ∧
        (∀ (m : DualMonoid σ) (r : R),
          (∀ (m' : DualMonoid (starCone u σ)), m'.1 = m.1 →
            φ σ hσ hρσ (AddMonoidAlgebra.single m r) = AddMonoidAlgebra.single m' r) ∧
          (dotZ m.1 u ≠ 0 → φ σ hσ hρσ (AddMonoidAlgebra.single m r) = 0)) ∧
        (∀ f : AddMonoidAlgebra R (DualMonoid σ),
          φ σ hσ hρσ f = 0 ↔ ∀ m : DualMonoid σ, dotZ m.1 u = 0 → f.coeff m = 0)) ∧
      (∀ σ (hσ : σ ∈ Δ.cones) (hρσ : IsFace ρ σ)
         τ (hτ : τ ∈ Δ.cones) (hρτ : IsFace ρ τ) (_hτσ : IsFace τ σ)
         (m : DualMonoid σ) (mτ : DualMonoid τ) (_hm : mτ.1 = m.1) (r : R)
         (ι : AddMonoidAlgebra R (DualMonoid (starCone u σ)) →+*
              AddMonoidAlgebra R (DualMonoid (starCone u τ))),
        (∀ (a : DualMonoid (starCone u σ)) (a' : DualMonoid (starCone u τ)) (c : R),
          a'.1 = a.1 → ι (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single a' c) →
        φ τ hτ hρτ (AddMonoidAlgebra.single mτ r) =
          ι (φ σ hσ hρσ (AddMonoidAlgebra.single m r)))) ∧
    (∀ (V F : List (Fin d → ℤ)),
      (∀ p ∈ F, p ∈ minFacet V u) →
      SameCone (starCone u (normalCone V F)) (normalCone (minFacet V u) F)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ _ hρσ
    exact ⟨starCone_mem_iff hray hρσ, starCone_strongly_convex hray hρσ⟩
  · intro σ hσ hρσ
    exact ⟨starCone_face_closed Δ hray hσ hρσ,
      fun τ hτσ hρτ => starCone_quotFace_of_face hray hρσ hτσ hρτ⟩
  · intro σ₁ hσ₁ hρσ₁ σ₂ hσ₂ hρσ₂
    have hinter := Δ.inter_face σ₁ hσ₁ σ₂ hσ₂
    have hρ_sub : ∀ v, memCone ρ v → memCone (interCone σ₁ σ₂) v := by
      intro v hv
      rcases hρσ₁ with ⟨_, _, h1⟩
      rcases hρσ₂ with ⟨_, _, h2⟩
      exact (memCone_interCone σ₁ σ₂ v).mpr ⟨((h1 v).mp hv).1, ((h2 v).mp hv).1⟩
    have hρinter : IsFace ρ (interCone σ₁ σ₂) := isFace_sub_face hρσ₁ hinter.1 hρ_sub
    exact ⟨starCone_inter_same hray hρσ₁ hρσ₂ hρinter,
      starCone_quotFace_of_face hray hρσ₁ hinter.1 hρinter,
      starCone_quotFace_of_face hray hρσ₂ hinter.2 hρinter⟩
  · exact starCone_complete Δ hcomp ρ hρ u hray
  · intro σ _ hρσ m
    exact dual_starCone_iff hray hρσ m
  · intro R _
    refine ⟨fun σ _ hρσ => starProjHom hray hρσ, ?_, ?_⟩
    · intro σ _ hρσ
      refine ⟨starProjHom_surjective hray hρσ, ?_, starProjHom_eq_zero_iff hray hρσ⟩
      intro m r
      exact ⟨fun m' hm => starProjHom_single_eq hray hρσ m r m' hm,
        fun hne => starProjHom_single_zero hray hρσ m r hne⟩
    · intro σ _ hρσ τ _ hρτ _ m mτ hm r ι hι
      by_cases h0 : dotZ m.1 u = 0
      · let a : DualMonoid (starCone u σ) :=
          ⟨m.1, (dual_starCone_iff hray hρσ m.1).mpr ⟨m.2, h0⟩⟩
        have h0τ : dotZ mτ.1 u = 0 := by rw [hm]; exact h0
        let a' : DualMonoid (starCone u τ) :=
          ⟨mτ.1, (dual_starCone_iff hray hρτ mτ.1).mpr ⟨mτ.2, h0τ⟩⟩
        rw [starProjHom_single_eq hray hρτ mτ r a' rfl]
        rw [starProjHom_single_eq hray hρσ m r a rfl]
        exact (hι a a' r hm).symm
      · have h0τ : dotZ mτ.1 u ≠ 0 := by rw [hm]; exact h0
        rw [starProjHom_single_zero hray hρτ mτ r h0τ]
        rw [starProjHom_single_zero hray hρσ m r h0]
        rw [map_zero]
  · intro V F hF
    exact polytope_starCone_eq u V F hF

end OMA.P_mo_453220

theorem OMA.solution : type_of% @OMA.S_mo_453220.main :=
  fun {_d} Δ hcomp ρ hρ u hray => OMA.P_mo_453220.main_proof Δ hcomp ρ hρ u hray
