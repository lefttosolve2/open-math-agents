import OMAStatements.S_mo_440201
import Mathlib

namespace OMA.P440201
open OMA.S_mo_440201

section general
variable {𝕜 X : Type*} [RCLike 𝕜]

theorem adj_le (H : Submodule 𝕜 (X → 𝕜)) (S : Set (X → 𝕜)) (hP : ProductsIn H S) :
    ∀ f ∈ Algebra.adjoin 𝕜 S, f ∈ H := by
  intro f hf
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hf
  refine (Submodule.span_le.mpr ?_) hf
  intro m hm
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hm
  exact hP l hl

theorem part_i (H : Submodule 𝕜 (X → 𝕜)) (S : Set (X → 𝕜)) :
    Algebra.adjoin 𝕜 S ∈ AlgebrasIn H ↔ ProductsIn H S := by
  constructor
  · intro hA l hl
    exact hA _ (Subalgebra.list_prod_mem _ (fun x hx => Algebra.subset_adjoin (hl x hx)))
  · intro hP
    exact adj_le H S hP

def multAlg (H : Submodule 𝕜 (X → 𝕜)) : Subalgebra 𝕜 (X → 𝕜) where
  carrier := {f | Multiplies H f}
  mul_mem' {a b} ha hb g hg := by
    rw [mul_assoc]; exact ha _ (hb g hg)
  one_mem' g hg := by rw [one_mul]; exact hg
  add_mem' {a b} ha hb g hg := by
    rw [add_mul]; exact H.add_mem (ha g hg) (hb g hg)
  zero_mem' g hg := by rw [zero_mul]; exact H.zero_mem
  algebraMap_mem' c g hg := by
    rw [← Algebra.smul_def]; exact H.smul_mem c hg

end general

def ab (p : Bool × Bool) : ℝ := if p.1 = false then 1 else 0
def bc (p : Bool × Bool) : ℝ := if p.1 ≠ p.2 then 1 else 0

noncomputable def J0 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ((Bool × Bool) → ℝ) where
  toFun u := fun p => u 0 + u 1 * ab p + u 2 * bc p
  map_add' u v := by
    funext p
    simp only [PiLp.add_apply, Pi.add_apply]
    ring
  map_smul' c u := by
    funext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
    ring

theorem J0_apply (u : EuclideanSpace ℝ (Fin 3)) (p : Bool × Bool) :
    J0 u p = u 0 + u 1 * ab p + u 2 * bc p := rfl

theorem J0_inj : Function.Injective J0 := by
  intro u v h
  have hd := congrFun h (true, true)
  have ha := congrFun h (false, false)
  have hc := congrFun h (true, false)
  simp only [J0_apply, ab, bc] at hd ha hc
  norm_num at hd ha hc
  ext i
  fin_cases i
  · exact hd
  · show u 1 = v 1; linarith
  · show u 2 = v 2; linarith

noncomputable def k0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

theorem J0_k0 : J0 k0 = 1 := by
  funext p
  simp [J0_apply, k0]

theorem norm0 : Normalized J0 := by
  refine ⟨J0_inj, fun x => ?_, (true, true), k0, J0_k0, fun u => ?_⟩
  · let ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (LinearMap.proj x).comp J0
    exact ℓ.continuous_of_finiteDimensional
  · rw [k0, EuclideanSpace.inner_single_left]
    simp [J0_apply, ab, bc]

noncomputable def e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
noncomputable def g0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

theorem J0_e0 : J0 e0 = ab := by
  funext p; simp [J0_apply, e0]

theorem J0_g0 : J0 g0 = bc := by
  funext p; simp [J0_apply, g0]

theorem ab_idem : ab * ab = ab := by
  funext p; simp only [Pi.mul_apply, ab]; split_ifs <;> norm_num

theorem ab_pow (n : ℕ) : ab ^ n = if n = 0 then 1 else ab := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, if_neg (Nat.succ_ne_zero n)]
    split_ifs
    · exact one_mul ab
    · exact ab_idem

theorem not_mult : ¬ Multiplies (LinearMap.range J0) ab := by
  intro h
  obtain ⟨u, hu⟩ := h bc ⟨g0, J0_g0⟩
  have hd := congrFun hu (true, true)
  have ha := congrFun hu (false, false)
  have hc := congrFun hu (true, false)
  have hb := congrFun hu (false, true)
  simp only [J0_apply, ab, bc, Pi.mul_apply] at hd ha hc hb
  norm_num at hd ha hc hb
  linarith

end OMA.P440201

open OMA.P440201 OMA.S_mo_440201 in
theorem OMA.solution : type_of% @OMA.S_mo_440201.main := by
  refine ⟨?_, ?_⟩
  · intro 𝕜 X E _ _ _ _ J hJ
    obtain ⟨-, -, x₀, k, hk, -⟩ := hJ
    have h1 : (1 : X → 𝕜) ∈ LinearMap.range J := ⟨k, hk⟩
    refine ⟨fun S => part_i _ S, ?_, multAlg (LinearMap.range J), ?_, fun f => Iff.rfl⟩
    · ext A
      constructor
      · intro hA
        refine ⟨A, ?_, (Algebra.adjoin_eq A).symm⟩
        intro l hl
        exact hA _ (Subalgebra.list_prod_mem _ hl)
      · rintro ⟨S, hS, rfl⟩
        exact (part_i _ S).mpr hS
    · intro f hf
      have := hf 1 h1
      rwa [mul_one] at this
  · refine ⟨J0, norm0, Algebra.adjoin ℝ {ab}, ?_, ab, Algebra.subset_adjoin rfl, not_mult⟩
    rw [part_i]
    intro l hl
    have hl' : l = List.replicate l.length ab := List.eq_replicate_iff.mpr ⟨rfl, hl⟩
    rw [hl', List.prod_replicate, ab_pow]
    split_ifs
    · exact ⟨k0, J0_k0⟩
    · exact ⟨e0, J0_e0⟩
