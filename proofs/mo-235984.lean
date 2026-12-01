import OMAStatements.S_mo_235984
import Mathlib

open OMA.S_mo_235984

namespace MO235984Proof

/-- The circle `t ↦ (t ^ (N ^ i))_i` in the torus. -/
noncomputable def circ (n N : ℕ) : Circle →* (Fin n → Circle) where
  toFun t := fun i => t ^ (N ^ (i : ℕ))
  map_one' := by funext i; simp
  map_mul' a b := by funext i; simp [mul_pow]

lemma circ_cont (n N : ℕ) : Continuous (circ n N) :=
  continuous_pi fun i => continuous_pow (N ^ (i : ℕ))

lemma circ_sub (n N : ℕ) (hn : 0 < n) : IsSubcircle (circ n N).range := by
  refine ⟨circ n N, circ_cont n N, fun a b h => ?_, rfl⟩
  have := congrFun h ⟨0, hn⟩
  simpa [circ] using this

lemma circ_conn (n N : ℕ) : IsPreconnected ((circ n N).range : Set (Fin n → Circle)) := by
  rw [MonoidHom.coe_range]
  exact isPreconnected_range (circ_cont n N)

lemma exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ j ∈ s, f j) = ∏ j ∈ s, Circle.exp (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]

/-- Circles along `n` distinct Vandermonde directions generate the torus. -/
lemma generate (n : ℕ) (e : Fin n → ℕ) (he : Function.Injective e)
    (H : Subgroup (Fin n → Circle)) (hH : ∀ j, (circ n (e j)).range ≤ H) :
    ∀ y : Fin n → Circle, y ∈ H := by
  intro y
  choose θ hy using fun i => Circle.exp_surjective (y i)
  set V : Matrix (Fin n) (Fin n) ℝ := Matrix.vandermonde (fun j => (e j : ℝ))
  have hdet : IsUnit V.det := by
    rw [isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.2 (fun a b h => he (by exact_mod_cast h))
  set φ : Fin n → ℝ := Matrix.vecMul θ V⁻¹
  have hφ : Matrix.vecMul φ V = θ := by
    simp only [φ, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
  have key : y = ∏ j, circ n (e j) (Circle.exp (φ j)) := by
    funext i
    rw [Finset.prod_apply]
    simp only [circ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← hy i]
    have h2 : ∀ j, Circle.exp (φ j) ^ (e j ^ (i : ℕ)) =
        Circle.exp (φ j * V j i) := by
      intro j
      rw [← Circle.exp_natCast_mul]
      congr 1
      simp only [V, Matrix.vandermonde_apply]
      push_cast; ring
    simp only [h2]
    rw [← exp_sum]
    congr 1
    exact (congrFun hφ i).symm
  rw [key]
  exact Subgroup.prod_mem H fun j _ => hH j ⟨_, rfl⟩

end MO235984Proof

open MO235984Proof in
theorem OMA.solution : type_of% @OMA.S_mo_235984.main := by
  intro n hn X _ _ _ hfin
  by_contra hcon
  push Not at hcon
  have hbad : ∀ N : ℕ, ∃ x : X, (∀ g ∈ (circ n N).range, g • x = x) ∧
      ¬ ∀ g : Fin n → Circle, g • x = x := by
    intro N
    by_contra h
    push Not at h
    apply hcon _ (circ_sub n N hn)
    ext x
    rw [MulAction.mem_fixedPoints]
    constructor
    · intro hx; exact h x hx
    · intro hx g _; exact hx g
  choose xs hxs hnot using hbad
  have : Finite (Set.range fun x : X =>
      connectedComponentIn (MulAction.stabilizer (Fin n → Circle) x : Set (Fin n → Circle)) 1) :=
    hfin.to_subtype
  obtain ⟨C, hC⟩ := Finite.exists_infinite_fiber (fun N : ℕ =>
    (⟨_, xs N, rfl⟩ : Set.range fun x : X =>
      connectedComponentIn (MulAction.stabilizer (Fin n → Circle) x : Set (Fin n → Circle)) 1))
  rw [Set.infinite_coe_iff] at hC
  obtain ⟨t, hts, htc⟩ := hC.exists_subset_card_eq n
  set e := t.orderEmbOfFin htc
  have hes : ∀ j, connectedComponentIn
      (MulAction.stabilizer (Fin n → Circle) (xs (e j)) : Set (Fin n → Circle)) 1 = C.1 := by
    intro j
    have := hts (t.orderEmbOfFin_mem htc j)
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
    rw [← this]
  set x := xs (e ⟨0, hn⟩)
  have hsub : ∀ j, (circ n (e j)).range ≤ MulAction.stabilizer (Fin n → Circle) x := by
    intro j g hg
    have h1 : ((circ n (e j)).range : Set (Fin n → Circle)) ⊆
        connectedComponentIn
          (MulAction.stabilizer (Fin n → Circle) (xs (e j)) : Set (Fin n → Circle)) 1 :=
      (circ_conn n (e j)).subset_connectedComponentIn (one_mem _)
        (fun g hg => MulAction.mem_stabilizer_iff.2 (hxs _ g hg))
    have h2 := h1 hg
    rw [hes j, ← hes ⟨0, hn⟩] at h2
    exact connectedComponentIn_subset _ _ h2
  apply hnot (e ⟨0, hn⟩)
  intro g
  exact MulAction.mem_stabilizer_iff.1 (generate n e e.injective _ hsub g)
