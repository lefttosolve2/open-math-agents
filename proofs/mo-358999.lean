import OMAStatements.S_mo_358999
import Mathlib

open Polynomial

open scoped Matrix.Norms.L2Operator in
lemma key_matrix (n : ℕ) (y : Matrix (Fin n) (Fin n) ℂ) (hy : IsStarNormal y) :
    ∃ (s : Matrix (Fin n) (Fin n) ℂ) (r : Polynomial ℂ),
      IsSelfAdjoint s ∧ y = s * aeval s r := by
  letI : CStarAlgebra (Matrix (Fin n) (Fin n) ℂ) := {}
  have hS : (insert 0 (spectrum ℂ y)).Finite := (Matrix.finite_spectrum y).insert 0
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_injOn.mp hS.countable
  let q : ℂ → ℂ := fun z => (((g z : ℝ) - (g 0 : ℝ) : ℝ) : ℂ)
  have hq : Set.InjOn q (insert 0 (spectrum ℂ y)) := by
    intro a ha b hb h
    apply hg ha hb
    have h' := sub_left_inj.mp (Complex.ofReal_injective h)
    exact_mod_cast h'
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℂ, ∀ z ∈ insert 0 (spectrum ℂ y), p.eval (q z) = z := by
    refine ⟨Lagrange.interpolate hS.toFinset q id, fun z hz => ?_⟩
    refine Lagrange.eval_interpolate_at_node _ ?_ (hS.mem_toFinset.mpr hz)
    rw [hS.coe_toFinset]
    exact hq
  have h0 : p.coeff 0 = 0 := by
    have h := hp 0 (Set.mem_insert _ _)
    have hq0 : q 0 = 0 := by simp [q]
    rw [hq0] at h
    rw [coeff_zero_eq_eval_zero]
    exact h
  have hs : IsSelfAdjoint (cfc q y) :=
    (cfc_star q y).symm.trans (cfc_congr fun z _ => Complex.conj_ofReal _)
  have hf : ContinuousOn q (spectrum ℂ y) := by
    rw [continuousOn_iff_continuous_restrict]
    haveI := (Matrix.finite_spectrum y).to_subtype
    exact continuous_of_discreteTopology
  have hy' : y = aeval (cfc q y) p :=
    calc y = cfc (id : ℂ → ℂ) y := (cfc_id ℂ y hy).symm
      _ = cfc ((fun z => p.eval z) ∘ q) y :=
        cfc_congr fun z hz => (hp z (Set.mem_insert_of_mem _ hz)).symm
      _ = cfc (fun z => p.eval z) (cfc q y) :=
        cfc_comp (fun z => p.eval z) q y (ha := hy) (hg := p.continuous.continuousOn) (hf := hf)
      _ = aeval (cfc q y) p := cfc_polynomial p (cfc q y) hs.isStarNormal
  have hX := X_mul_divX_add p
  rw [h0, C_0, add_zero] at hX
  refine ⟨cfc q y, p.divX, hs, ?_⟩
  calc y = aeval (cfc q y) p := hy'
    _ = aeval (cfc q y) (X * p.divX) := by rw [hX]
    _ = cfc q y * aeval (cfc q y) p.divX := by rw [map_mul, aeval_X]

theorem OMA.solution : type_of% @OMA.S_mo_358999.main := by
  intro n B _ φ hφ y hy
  obtain ⟨s, r, hs, hyr⟩ := key_matrix n y hy
  obtain ⟨x, hx⟩ := hφ s
  obtain ⟨t, ht, hts⟩ : ∃ t : B, IsSelfAdjoint t ∧ φ t = s := by
    refine ⟨(1 / 2 : ℂ) • (x + star x), ?_, ?_⟩
    · rw [isSelfAdjoint_iff, star_smul, star_add, star_star, add_comm (star x)]
      simp
    · rw [map_smul, map_add, map_star, hx, hs.star_eq, ← two_smul ℂ s, smul_smul]
      norm_num
  have lift : ∀ r : Polynomial ℂ, ∃ b : B, φ b = s * aeval s r ∧
      ∀ c, Commute c t → Commute c b := by
    intro r
    refine Polynomial.induction_on r ?_ ?_ ?_
    · intro a
      refine ⟨a • t, ?_, fun c hc => hc.smul_right a⟩
      rw [map_smul, hts, aeval_C, ← Algebra.commutes, ← Algebra.smul_def]
    · rintro p q ⟨b, hb, hb'⟩ ⟨d, hd, hd'⟩
      refine ⟨b + d, ?_, fun c hc => (hb' c hc).add_right (hd' c hc)⟩
      rw [map_add, map_add, mul_add, hb, hd]
    · rintro k a ⟨b, hb, hb'⟩
      refine ⟨b * t, ?_, fun c hc => (hb' c hc).mul_right hc⟩
      rw [map_mul, hb, hts]
      simp only [pow_succ, map_mul, aeval_X, mul_assoc]
  obtain ⟨b, hb, hb'⟩ := lift r
  have h1 : Commute (star b) t := by
    have h := (hb' t (Commute.refl t)).symm.star_star
    rwa [ht.star_eq] at h
  exact ⟨b, ⟨hb' _ h1⟩, hb.trans hyr.symm⟩
