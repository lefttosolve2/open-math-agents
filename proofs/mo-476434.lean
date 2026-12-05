import OMAStatements.S_mo_476434
import Mathlib

/-!
# Superlinear and sublinear moduli of continuity on convex sets (MathOverflow 476434)

Using a uniform subdivision of the segment `[x, y] ⊆ s` into `N` steps of size `dist x y / N ≤ δ`
along `s`, we prove `dist (f x) (f y) ≤ N * B` whenever `scaleBound s f δ B` holds. This yields
both equivalences on any convex subset `s` of a real normed space:
* superlinear decay (`∀ K > 0, ∃ ε > 0, ∀ δ ∈ (0, ε), scaleBound s f δ (K * δ)`) iff `f` is
  constant on `s`;
* sublinear blowup (`∀ K > 0, ∃ ε > 0, ∀ δ ∈ (0, ε), ¬ scaleBound s f δ (K * δ)`) iff `f` is
  not Lipschitz on `s`.
-/

open scoped NNReal

namespace OMA.P476434

private lemma convex_segment_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} (hs : Convex ℝ s) {f : X → ℝ} {δ B : ℝ}
    (hscale : OMA.S_mo_476434.scaleBound s f δ B)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) {N : ℕ} (hN : 0 < N)
    (hstep : dist x y ≤ (N : ℝ) * δ) :
    dist (f x) (f y) ≤ (N : ℝ) * B := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let z : ℕ → X := fun i => (1 - (i : ℝ) / (N : ℝ)) • x + ((i : ℝ) / (N : ℝ)) • y
  have hz_mem : ∀ i ≤ N, z i ∈ s := by
    intro i hi
    have hiR : (i : ℝ) ≤ N := Nat.cast_le.mpr hi
    have hb : 0 ≤ (i : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg i) hNpos.le
    have ha : 0 ≤ 1 - (i : ℝ) / (N : ℝ) := sub_nonneg.mpr ((div_le_one hNpos).mpr hiR)
    have hab : (1 - (i : ℝ) / (N : ℝ)) + (i : ℝ) / (N : ℝ) = 1 := sub_add_cancel _ _
    exact hs hx hy ha hb hab
  have hz0 : z 0 = x := by simp [z]
  have hzN : z N = y := by simp [z, div_self hNpos.ne']
  have hstep_dist : ∀ i : ℕ, dist (z i) (z (i + 1)) = dist x y / (N : ℝ) := by
    intro i
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : z i - z (i + 1) = (1 / (N : ℝ)) • (x - y) := by
      dsimp [z]
      have h1 : (1 - (i : ℝ) / (N : ℝ)) - (1 - ((i + 1 : ℕ) : ℝ) / (N : ℝ)) = 1 / (N : ℝ) := by
        push_cast; ring
      have h2 : (i : ℝ) / (N : ℝ) - ((i + 1 : ℕ) : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) := by
        push_cast; ring
      calc ((1 - (i : ℝ) / (N : ℝ)) • x + ((i : ℝ) / (N : ℝ)) • y) -
            ((1 - ((i + 1 : ℕ) : ℝ) / (N : ℝ)) • x + (((i + 1 : ℕ) : ℝ) / (N : ℝ)) • y)
          = ((1 - (i : ℝ) / (N : ℝ)) - (1 - ((i + 1 : ℕ) : ℝ) / (N : ℝ))) • x +
              ((i : ℝ) / (N : ℝ) - ((i + 1 : ℕ) : ℝ) / (N : ℝ)) • y := by module
        _ = (1 / (N : ℝ)) • x + (-(1 / (N : ℝ))) • y := by rw [h1, h2]
        _ = (1 / (N : ℝ)) • (x - y) := by module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hNpos.le), one_div,
      inv_mul_eq_div]
  have hstep_le : dist x y / (N : ℝ) ≤ δ :=
    (div_le_iff₀ hNpos).mpr (hstep.trans_eq (mul_comm _ _))
  have hind : ∀ k ≤ N, dist (f (z 0)) (f (z k)) ≤ (k : ℝ) * B := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      have htri := dist_triangle (f (z 0)) (f (z k)) (f (z (k + 1)))
      have hloc : dist (f (z k)) (f (z (k + 1))) ≤ B :=
        hscale (z k) (hz_mem k hk_le) (z (k + 1)) (hz_mem (k + 1) hk)
          ((hstep_dist k).le.trans hstep_le)
      have hih := ih hk_le
      calc dist (f (z 0)) (f (z (k + 1)))
          ≤ dist (f (z 0)) (f (z k)) + dist (f (z k)) (f (z (k + 1))) := htri
        _ ≤ (k : ℝ) * B + B := add_le_add hih hloc
        _ = ((k + 1 : ℕ) : ℝ) * B := by push_cast; ring
  simpa only [hz0, hzN] using hind N le_rfl

end OMA.P476434

theorem OMA.solution : type_of% @OMA.S_mo_476434.main := by
  intro X _ _ s f hs
  constructor
  · constructor
    · intro hlim x hx y hy
      by_cases hxy : x = y
      · subst hxy; rfl
      · have hd : 0 < dist x y := dist_pos.mpr hxy
        by_contra hne
        have hfd : 0 < dist (f x) (f y) := dist_pos.mpr hne
        let K : ℝ := dist (f x) (f y) / (2 * dist x y)
        have hK : 0 < K := by positivity
        obtain ⟨ε, hε, hδ⟩ := hlim K hK
        obtain ⟨m, hm⟩ := exists_nat_gt (dist x y / ε)
        let N : ℕ := m + 1
        have hN : 0 < N := Nat.succ_pos m
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hNgt : dist x y / ε < N := lt_of_lt_of_le hm (Nat.cast_le.mpr (Nat.le_succ m))
        let δ : ℝ := dist x y / (N : ℝ)
        have hδ_pos : 0 < δ := div_pos hd hNpos
        have hδ_lt : δ < ε := by
          rw [div_lt_iff₀ hNpos]
          rw [div_lt_iff₀ hε] at hNgt
          linarith
        have hbound := OMA.P476434.convex_segment_bound hs (hδ δ hδ_pos hδ_lt) hx hy hN
          (le_of_eq (by dsimp [δ]; field_simp [hNpos.ne']))
        have hcalc : (N : ℝ) * (K * δ) = dist (f x) (f y) / 2 := by
          dsimp [K, δ]
          field_simp [hNpos.ne', hd.ne']
        rw [hcalc] at hbound
        linarith
    · intro hconst K hK
      refine ⟨1, one_pos, fun δ hδ _ x hx y hy _ => ?_⟩
      rw [hconst x hx y hy, dist_self]
      positivity
  · constructor
    · intro hlim ⟨K, hLip⟩
      have hK' : 0 < (K : ℝ) + 1 := by positivity
      obtain ⟨ε, hε, hnot⟩ := hlim ((K : ℝ) + 1) hK'
      have hhalf_pos : 0 < ε / 2 := half_pos hε
      have hhalf_lt : ε / 2 < ε := half_lt_self hε
      have hfail := hnot (ε / 2) hhalf_pos hhalf_lt
      simp only [OMA.S_mo_476434.scaleBound, not_forall, not_le] at hfail
      obtain ⟨x, hx, y, hy, hxy, hlt⟩ := hfail
      have hle : dist (f x) (f y) ≤ (K : ℝ) * dist x y := hLip.dist_le_mul x hx y hy
      have hmul : (K : ℝ) * dist x y ≤ ((K : ℝ) + 1) * (ε / 2) := by
        calc (K : ℝ) * dist x y ≤ (K : ℝ) * (ε / 2) :=
              mul_le_mul_of_nonneg_left hxy K.coe_nonneg
          _ ≤ ((K : ℝ) + 1) * (ε / 2) :=
              mul_le_mul_of_nonneg_right (by linarith) hhalf_pos.le
      linarith
    · intro hno
      by_contra hnot
      push Not at hnot
      obtain ⟨K, hK, hε⟩ := hnot
      apply hno
      refine ⟨⟨K, hK.le⟩, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_⟩
      change dist (f x) (f y) ≤ K * dist x y
      by_cases hxy : x = y
      · subst hxy; simp
      · by_contra hgt
        push Not at hgt
        let ε : ℝ := (dist (f x) (f y) - K * dist x y) / (2 * K)
        have hε_pos : 0 < ε := by positivity
        obtain ⟨δ, hδ_pos, hδ_lt, hscale⟩ := hε ε hε_pos
        let N : ℕ := Nat.ceil (dist x y / δ)
        have hd_pos : 0 < dist x y := dist_pos.mpr hxy
        have hdiv_pos : 0 < dist x y / δ := div_pos hd_pos hδ_pos
        have hN : 0 < N := Nat.ceil_pos.mpr hdiv_pos
        have hstep : dist x y ≤ (N : ℝ) * δ := (div_le_iff₀ hδ_pos).mp (Nat.le_ceil _)
        have hN_lt : (N : ℝ) < dist x y / δ + 1 := Nat.ceil_lt_add_one hdiv_pos.le
        have hNδ_lt : (N : ℝ) * δ < dist x y + ε := by
          have h1 : (N : ℝ) * δ < (dist x y / δ + 1) * δ :=
            mul_lt_mul_of_pos_right hN_lt hδ_pos
          have h2 : (dist x y / δ + 1) * δ = dist x y + δ := by
            field_simp [hδ_pos.ne']
          linarith
        have hbound := OMA.P476434.convex_segment_bound hs hscale hx hy hN hstep
        have hlt_K : K * ((N : ℝ) * δ) < K * (dist x y + ε) := mul_lt_mul_of_pos_left hNδ_lt hK
        have hKε : K * (dist x y + ε) = K * dist x y + (dist (f x) (f y) - K * dist x y) / 2 := by
          dsimp [ε]
          field_simp [hK.ne']
        linarith
