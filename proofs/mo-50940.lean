import OMAStatements.S_mo_50940
open OMA.S_mo_50940
namespace OMAAux_S_mo_50940

theorem main_aux : ¬ (∀ a b c : ℚ, a ≠ b → a ≠ c → b ≠ c → (fixedBranchClasses a b c).Finite) := by
  intro h
  have hfin := h 0 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  have hc4 : ∀ t : ℚˣ, (branchModel 0 1 (-1) t).c₄ = 48 * (t:ℚ)^2 := by
    intro t
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, branchModel]
    ring
  have hΔ : ∀ t : ℚˣ, (branchModel 0 1 (-1) t).Δ = 64 * (t:ℚ)^6 := by
    intro t
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, branchModel]
    ring
  have hell : ∀ t : ℚˣ, (branchModel 0 1 (-1) t).IsElliptic := by
    intro t
    refine ⟨?_⟩
    rw [hΔ]
    exact (isUnit_iff_ne_zero).2 (mul_ne_zero (by norm_num) (pow_ne_zero _ t.ne_zero))
  let tp : Nat.Primes → ℚˣ := fun p => Units.mk0 ((p:ℕ):ℚ) (Nat.cast_ne_zero.2 p.2.ne_zero)
  let F : Nat.Primes → CurveClass := fun p => curveClass (branchModel 0 1 (-1) (tp p))
  have hF : Set.range F ⊆ fixedBranchClasses 0 1 (-1) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨tp p, hell _, rfl⟩
  have hinj : Function.Injective F := by
    intro p q hpq
    have h1 := Quotient.exact hpq
    obtain ⟨C, hC⟩ := h1
    have hC' : C • branchModel 0 1 (-1) (tp q) = branchModel 0 1 (-1) (tp p) := hC
    have h2 := congrArg WeierstrassCurve.c₄ hC'
    rw [WeierstrassCurve.variableChange_c₄, hc4, hc4] at h2
    set w : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ) with hw
    have h3 : (w^2 * ((q:ℕ):ℚ))^2 = (((p:ℕ):ℚ))^2 := by
      have e : w^4 * (48 * ((q:ℕ):ℚ)^2) = 48 * ((p:ℕ):ℚ)^2 := h2
      linear_combination (1/48 : ℚ) * e
    have h4 : w^2 * ((q:ℕ):ℚ) = ((p:ℕ):ℚ) :=
      (sq_eq_sq₀ (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).1 h3
    by_contra hne
    have hpqn : (p:ℕ) ≠ (q:ℕ) := fun e => hne (Subtype.ext e)
    have h5 : IsSquare (((p:ℕ) * (q:ℕ) : ℕ) : ℚ) := by
      refine ⟨w * ((q:ℕ):ℚ), ?_⟩
      push_cast
      rw [← h4]
      ring
    rw [Rat.isSquare_natCast_iff] at h5
    obtain ⟨m, hm⟩ := h5
    have hpm : (p:ℕ) ∣ m := by
      have : (p:ℕ) ∣ m * m := ⟨q, hm.symm⟩
      rcases (Nat.Prime.dvd_mul p.2).1 this with h | h <;> exact h
    obtain ⟨k, hk⟩ := hpm
    have h6 : (q:ℕ) = (p:ℕ) * (k * k) := by
      have : (p:ℕ) * (q:ℕ) = (p:ℕ) * ((p:ℕ) * (k * k)) := by
        rw [hm, hk]; ring
      exact Nat.eq_of_mul_eq_mul_left p.2.pos this
    have h7 : (p:ℕ) ∣ (q:ℕ) := ⟨_, h6⟩
    exact hpqn ((Nat.prime_dvd_prime_iff_eq p.2 q.2).1 h7)
  haveI : Infinite Nat.Primes := Nat.Primes.infinite
  exact (Set.infinite_range_of_injective hinj) (hfin.subset hF)
end OMAAux_S_mo_50940

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50940.main) := by exact @OMAAux_S_mo_50940.main_aux
