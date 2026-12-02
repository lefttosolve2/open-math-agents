import OMAStatements.S_mo_235984
import Mathlib

namespace OMA.S_mo_235984.Sol

theorem exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Circle.exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]

theorem key {n : ℕ} (H : Subgroup (Fin n → Circle)) (D : Set ℕ) (hD : D.Infinite)
    (hH : ∀ N ∈ D, ∀ z : Circle, (fun j : Fin n => z ^ (N ^ (j : ℕ))) ∈ H) : H = ⊤ := by
  let e := hD.natEmbedding
  let v : Fin n → ℝ := fun i => (((e i : D) : ℕ) : ℝ)
  have hv : Function.Injective v := by
    intro i j hij
    simp only [v, Nat.cast_inj] at hij
    exact Fin.ext (e.injective (Subtype.ext hij))
  let V := Matrix.vandermonde v
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hU : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  rw [eq_top_iff]
  intro y _
  let θ : Fin n → ℝ := fun j => Complex.arg (y j)
  let s : Fin n → ℝ := Matrix.vecMul θ V⁻¹
  have hs : Matrix.vecMul s V = θ := by
    simp only [s, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hU, Matrix.vecMul_one]
  have hy : y = ∏ i, (fun j : Fin n => Circle.exp (s i) ^ (((e i : D) : ℕ) ^ (j : ℕ))) := by
    funext j
    rw [Finset.prod_apply]
    have h1 : y j = Circle.exp (θ j) := (Circle.exp_arg (y j)).symm
    rw [h1, ← hs]
    simp only [Matrix.vecMul, dotProduct, V, Matrix.vandermonde_apply, v]
    rw [exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Circle.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hy]
  exact H.prod_mem fun i _ => hH _ (e i).2 _

noncomputable def circ (n N : ℕ) : Circle →* (Fin n → Circle) :=
  MonoidHom.pi fun j : Fin n => powMonoidHom (N ^ (j : ℕ))

theorem circ_apply (n N : ℕ) (z : Circle) :
    circ n N z = fun j : Fin n => z ^ (N ^ (j : ℕ)) := rfl

theorem circ_cont (n N : ℕ) : Continuous (circ n N) := by
  refine continuous_pi fun j => ?_
  show Continuous fun z : Circle => z ^ (N ^ (j : ℕ))
  exact continuous_pow _

theorem circ_inj (n N : ℕ) (hn : 0 < n) : Function.Injective (circ n N) := by
  intro z w h
  have := congrFun h ⟨0, hn⟩
  simpa [circ_apply] using this

end OMA.S_mo_235984.Sol

open OMA.S_mo_235984.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_235984.main := by
  intro n hn X _ _ _ hfin
  let C : X → Set (Fin n → Circle) := fun x =>
    connectedComponentIn (MulAction.stabilizer (Fin n → Circle) x : Set (Fin n → Circle)) 1
  let S := Set.range C
  let B : Set (Fin n → Circle) → Set ℕ := fun c => {N | ∀ z : Circle, circ n N z ∈ c}
  let Bad : Set ℕ := ⋃ c ∈ S ∩ {c | (B c).Finite}, B c
  have hBad : Bad.Finite :=
    Set.Finite.biUnion (hfin.subset Set.inter_subset_left) fun c hc => hc.2
  obtain ⟨N, hN⟩ := hBad.exists_notMem
  refine ⟨(circ n N).range, ⟨circ n N, circ_cont n N, circ_inj n N hn, rfl⟩, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, MulAction.mem_fixedPoints]
  constructor
  · intro hx
    have hsub : ((circ n N).range : Set (Fin n → Circle)) ⊆
        (MulAction.stabilizer (Fin n → Circle) x : Set (Fin n → Circle)) := by
      intro g hg
      exact hx g hg
    have hconn : IsPreconnected ((circ n N).range : Set (Fin n → Circle)) := by
      rw [MonoidHom.coe_range]
      exact (isConnected_range (circ_cont n N)).isPreconnected
    have h1 : (1 : Fin n → Circle) ∈ ((circ n N).range : Set (Fin n → Circle)) :=
      (circ n N).range.one_mem
    have hC : ((circ n N).range : Set (Fin n → Circle)) ⊆ C x :=
      hconn.subset_connectedComponentIn h1 hsub
    have hNB : N ∈ B (C x) := fun z => hC ⟨z, rfl⟩
    have hinf : (B (C x)).Infinite := by
      intro hfin'
      apply hN
      exact Set.mem_biUnion (x := C x) ⟨⟨x, rfl⟩, hfin'⟩ hNB
    have htop : MulAction.stabilizer (Fin n → Circle) x = ⊤ := by
      apply key _ (B (C x)) hinf
      intro M hM z
      have := hM z
      exact connectedComponentIn_subset _ _ this
    intro g
    have : g ∈ MulAction.stabilizer (Fin n → Circle) x := by rw [htop]; trivial
    exact this
  · intro hx g _
    exact hx g
