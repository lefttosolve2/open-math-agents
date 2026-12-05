import OMAStatements.S_mo_476235
import Mathlib

open scoped InnerProductSpace
open Filter Topology

namespace OMAaux476235

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The diagonal sum over a finite set `A` in the basis `b` equals `∑ₖ ⟪y k, P_A (x k)⟫`. -/
lemma sum_eq (T : H →L[ℂ] H) (x y : ℕ → H)
    (hT : ∀ v : H, HasSum (fun k => ⟪y k, v⟫_ℂ • x k) (T v))
    {L : SummationFilter ℕ} (b : GeneralSchauderBasis ℕ ℂ H L) (A : Finset ℕ) :
    ∑ n ∈ A, b.coord n (T (b n)) = ∑' k, ⟪y k, b.proj A (x k)⟫_ℂ := by
  have h1 : ∀ n, HasSum (fun k => ⟪y k, b n⟫_ℂ * b.coord n (x k)) (b.coord n (T (b n))) := by
    intro n
    have := (hT (b n)).mapL (b.coord n)
    simpa using this
  have h2 : HasSum (fun k => ∑ n ∈ A, ⟪y k, b n⟫_ℂ * b.coord n (x k))
      (∑ n ∈ A, b.coord n (T (b n))) := hasSum_sum (fun n _ => h1 n)
  rw [← h2.tsum_eq]
  congr 1
  funext k
  rw [GeneralSchauderBasis.proj_apply, inner_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [inner_smul_right, mul_comm]

/-- Dominated convergence: if the projections `P_{S a}` are uniformly bounded and converge
strongly to the identity along `F`, the diagonal sums converge to `∑ₖ ⟪y k, x k⟫`. -/
lemma key (T : H →L[ℂ] H) (x y : ℕ → H)
    (hsum : Summable (fun k => ‖x k‖ * ‖y k‖))
    (hT : ∀ v : H, HasSum (fun k => ⟪y k, v⟫_ℂ • x k) (T v))
    {L : SummationFilter ℕ} (b : GeneralSchauderBasis ℕ ℂ H L)
    {α : Type} (F : Filter α) (S : α → Finset ℕ) (C : ℝ)
    (hC : ∀ a, ‖b.proj (S a)‖ ≤ C)
    (hconv : ∀ v, Tendsto (fun a => b.proj (S a) v) F (𝓝 v)) :
    Tendsto (fun a => ∑ n ∈ S a, b.coord n (T (b n))) F (𝓝 (∑' k, ⟪y k, x k⟫_ℂ)) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := F)
    (f := fun a k => ⟪y k, b.proj (S a) (x k)⟫_ℂ) (g := fun k => ⟪y k, x k⟫_ℂ)
    (bound := fun k => C * (‖x k‖ * ‖y k‖)) (hsum.mul_left C)
    (fun k => (tendsto_const_nhds (x := y k)).inner (hconv (x k)))
    (Eventually.of_forall fun a k => by
      calc ‖⟪y k, b.proj (S a) (x k)⟫_ℂ‖ ≤ ‖y k‖ * ‖b.proj (S a) (x k)‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖y k‖ * (C * ‖x k‖) := by
            gcongr
            exact (b.proj (S a)).le_of_opNorm_le (hC a) _
        _ = C * (‖x k‖ * ‖y k‖) := by ring)
  refine h.congr fun a => ?_
  exact (sum_eq T x y hT b (S a)).symm

end OMAaux476235

theorem OMA.solution : type_of% @OMA.S_mo_476235.main := by
  intro H _ _ _ e T hT
  obtain ⟨x, y, hsum, hT⟩ := hT
  have htr : OMA.S_mo_476235.hilbertTrace e T = ∑' k, ⟪y k, x k⟫_ℂ := by
    obtain ⟨C, hC⟩ :=
      UnconditionalSchauderBasis.exists_norm_proj_le e.toUnconditionalSchauderBasis
    have h := OMAaux476235.key T x y hsum hT e.toUnconditionalSchauderBasis atTop id C hC
      (fun v => by
        simpa using GeneralSchauderBasis.tendsto_proj e.toUnconditionalSchauderBasis v)
    have h' : HasSum (fun n => ⟪e n, T (e n)⟫_ℂ) (∑' k, ⟪y k, x k⟫_ℂ) := by
      simpa [HasSum] using h
    exact h'.tsum_eq
  rw [htr]
  constructor
  · intro b
    obtain ⟨C, hC⟩ := SchauderBasis.exists_norm_proj_le b
    exact OMAaux476235.key T x y hsum hT b atTop Finset.range C hC
      (fun v => SchauderBasis.tendsto_proj b v)
  · intro b
    obtain ⟨C, hC⟩ := UnconditionalSchauderBasis.exists_norm_proj_le b
    have h := OMAaux476235.key T x y hsum hT b atTop id C hC
      (fun v => by simpa using GeneralSchauderBasis.tendsto_proj b v)
    simpa [HasSum] using h
