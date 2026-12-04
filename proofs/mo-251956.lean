import OMAStatements.S_mo_251956
import Mathlib

-- Problem: When a complex representation which is free on the nonzero vectors is cyclic
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- Commuting complex matrices have a common eigenvector v (take an invariant subspace of least
-- dimension: every matrix acts on it as a scalar). Sending a group element to its eigenvalue on v is
-- a homomorphism to the complex numbers. It is injective: eigenvalue 1 means (A - 1) v = 0, which
-- forces A = 1 because A - 1 is invertible otherwise. A finite group that embeds into the units of
-- a field is cyclic.

namespace MO251956

open Matrix

lemma common_eigen {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) ℂ))
    (hS : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A) :
    ∀ (d : ℕ) (W : Submodule ℂ (Fin n → ℂ)), Module.finrank ℂ W = d → W ≠ ⊥ →
      (∀ A ∈ S, ∀ w ∈ W, A.mulVec w ∈ W) →
      ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ A ∈ S, ∃ c : ℂ, A.mulVec v = c • v := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro W hd hW hinv
    by_cases hsc : ∀ A ∈ S, ∃ c : ℂ, ∀ w ∈ W, A.mulVec w = c • w
    · obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hW
      exact ⟨w, hw0, fun A hA => (hsc A hA).imp fun c hc => hc w hwW⟩
    · push_neg at hsc
      obtain ⟨A, hA, hAns⟩ := hsc
      let f : W →ₗ[ℂ] W := (A.mulVecLin).restrict (fun w hw => hinv A hA w hw)
      have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
      obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
      have hwe : A.mulVec (w : Fin n → ℂ) = c • (w : Fin n → ℂ) := by
        have h1 := Module.End.mem_eigenspace_iff.mp hw.1
        have h2 : ((f w : W) : Fin n → ℂ) = ((c • w : W) : Fin n → ℂ) := congrArg Subtype.val h1
        rw [Submodule.coe_smul] at h2
        exact h2
      have hw0 : (w : Fin n → ℂ) ≠ 0 := fun h => hw.2 (Subtype.ext h)
      let W' : Submodule ℂ (Fin n → ℂ) := W ⊓ LinearMap.ker (A.mulVecLin - c • LinearMap.id)
      have hmem : ∀ x, x ∈ W' ↔ x ∈ W ∧ A.mulVec x = c • x := by
        intro x
        simp only [W', Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
          Matrix.mulVecLin_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      have hW'ne : W' ≠ ⊥ := by
        intro h
        have h1 : (w : Fin n → ℂ) ∈ W' := (hmem _).mpr ⟨w.2, hwe⟩
        rw [h, Submodule.mem_bot] at h1
        exact hw0 h1
      have hW'inv : ∀ B ∈ S, ∀ x ∈ W', B.mulVec x ∈ W' := by
        intro B hB x hx
        obtain ⟨hxW, hxe⟩ := (hmem x).mp hx
        refine (hmem _).mpr ⟨hinv B hB x hxW, ?_⟩
        rw [Matrix.mulVec_mulVec, hS A hA B hB, ← Matrix.mulVec_mulVec, hxe, Matrix.mulVec_smul]
      have hlt : W' < W := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro h
        obtain ⟨x, hxW, hx⟩ := hAns c
        apply hx
        have h1 : x ∈ W' := by rw [h]; exact hxW
        exact ((hmem x).mp h1).2
      have hfr : Module.finrank ℂ W' < d := by
        rw [← hd]; exact Submodule.finrank_lt_finrank_of_lt hlt
      exact ih _ hfr W' rfl hW'ne hW'inv

end MO251956

theorem OMA.solution : type_of% @OMA.S_mo_251956.main := by
  intro n hn G hfin hcomm hfree
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let S : Set (Matrix (Fin n) (Fin n) ℂ) := {M | ∃ g ∈ G, (g : Matrix (Fin n) (Fin n) ℂ) = M}
  have hS : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A := by
    rintro A ⟨a, ha, rfl⟩ B ⟨b, hb, rfl⟩
    have h1 := hcomm a ha b hb
    have h2 := congrArg
      (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ)) h1
    simpa using h2
  obtain ⟨v, hv0, hv⟩ := MO251956.common_eigen S hS _ ⊤ rfl top_ne_bot
    (fun A _ w _ => Submodule.mem_top)
  have hex : ∀ g : G, ∃ c : ℂ,
      ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).mulVec v = c • v :=
    fun g => hv _ ⟨g.1, g.2, rfl⟩
  choose c hc using hex
  have hsm : ∀ a b : ℂ, a • v = b • v → a = b := fun a b h => smul_left_injective ℂ hv0 h
  let φ : G →* ℂ :=
    { toFun := c
      map_one' := by
        have h1 := hc 1
        rw [OneMemClass.coe_one, Units.val_one, Matrix.one_mulVec] at h1
        apply hsm
        rw [one_smul]
        exact h1.symm
      map_mul' := by
        intro a b
        have h1 : (((a * b : G) : Matrix.GeneralLinearGroup (Fin n) ℂ) :
            Matrix (Fin n) (Fin n) ℂ).mulVec v = (c a * c b) • v := by
          rw [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hc b, Matrix.mulVec_smul,
            hc a, smul_smul, mul_comm]
        rw [hc (a * b)] at h1
        exact hsm _ _ h1 }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hne
    have hg1 : (g : Matrix.GeneralLinearGroup (Fin n) ℂ) ≠ 1 := fun h => hne (Subtype.ext h)
    obtain ⟨u, hu⟩ := hfree g.1 g.2 hg1
    have h1 := hc g
    have hg' : c g = 1 := hg
    rw [hg', one_smul] at h1
    have h2 : (((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1).mulVec v
        = 0 := by
      rw [Matrix.sub_mulVec, h1, Matrix.one_mulVec, sub_self]
    have h3 : v = (((u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
        (u : Matrix (Fin n) (Fin n) ℂ)).mulVec v := by
      rw [Units.inv_mul, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, hu, h2, Matrix.mulVec_zero] at h3
    exact hv0 h3
  have := hfin
  exact isCyclic_of_injective_ringHom φ hinj
