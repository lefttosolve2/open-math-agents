import OMAStatements.S_mo_159374

namespace OMA.R_mo_159374_R1

open OMA.S_mo_159374

private theorem finite_approximation {A ι : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [Fintype ι] (T : A →ₗ[ℂ] (ι → A)) (f : ι → A)
    (h : ∀ φ : ι → A →L[ℂ] ℂ, (∀ x, ∑ i, φ i (T x i) = 0) → ∑ i, φ i (f i) = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ x, ∀ i, ‖T x i - f i‖ < ε := by
  classical
  let S := (LinearMap.range T).topologicalClosure
  let _ : IsClosed (S : Set (ι → A)) := (LinearMap.range T).isClosed_topologicalClosure
  have hf : f ∈ S := by
    by_contra hf
    let q := S.mkQL
    have hq : q f ≠ 0 := fun hz => hf ((Submodule.Quotient.mk_eq_zero S).mp hz)
    obtain ⟨d, _, hd⟩ := exists_dual_vector ℂ (q f) (norm_ne_zero_iff.mpr hq)
    let L := d.comp q
    have hL (x : A) : L (T x) = 0 := by
      have hx : T x ∈ S := (LinearMap.range T).le_topologicalClosure ⟨x, rfl⟩
      change d (q (T x)) = 0
      rw [show q (T x) = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hx, map_zero]
    let φ (i : ι) := L.comp (ContinuousLinearMap.single ℂ (fun _ : ι => A) i)
    have hz := h φ fun x => (ContinuousLinearMap.sum_comp_single ℂ (fun _ : ι => A) L (T x)).trans (hL x)
    rw [show (∑ i, φ i (f i)) = L f from ContinuousLinearMap.sum_comp_single ℂ (fun _ : ι => A) L f] at hz
    change d (q f) = 0 at hz
    rw [hd] at hz
    exact hq (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hz))
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp hf ε hε
  rw [dist_comm, dist_eq_norm] at hx
  exact ⟨x, (pi_norm_lt_iff hε).mp hx⟩

private def Realizes {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (j : A →ₗ[ℂ] (SL3Z → ℂ)) (m : A →ₗ[ℂ] A →ₗ[ℂ] A) : Prop :=
  Function.Injective j ∧
    (∀ f : SL3Z → ℂ, (∃ ξ η, f = coefficient ξ η) ↔ ∃ x, j x = f) ∧
    (∀ x ε, coefficientBound (j x) ε ↔ ‖x‖ < ε) ∧
    ∀ x y g, j (m x y) g = j x g * j y g

/-- Realize the single-coefficient Fourier norm and pointwise multiplication on SL(3,ℤ). -/
def H1 : Prop :=
  ∃ (A : Type) (grp : NormedAddCommGroup A),
    letI := grp
    ∃ (sp : NormedSpace ℂ A),
      letI := sp
      ∃ (j : A →ₗ[ℂ] (SL3Z → ℂ)) (m : A →ₗ[ℂ] A →ₗ[ℂ] A), Realizes j m

/-- Every relation among dual Fourier module products cancels on the original family. -/
def H2 : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℂ A]
    (j : A →ₗ[ℂ] (SL3Z → ℂ)) (m : A →ₗ[ℂ] A →ₗ[ℂ] A), Realizes j m →
    ∀ (ι : Type) [Fintype ι] (f : ι → A) (φ : ι → A →L[ℂ] ℂ),
      (∀ x, ∑ i, φ i (m x (f i)) = 0) → ∑ i, φ i (f i) = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_159374.main := by
  intro hModel hDual s hs ε hε
  classical
  obtain ⟨A, grp, sp, j, m, h⟩ := hModel
  let _ := grp
  let _ := sp
  have hd := hDual A j m h (↥s)
  obtain ⟨_, hmember, hnorm, hmul⟩ := h
  choose x hx using fun i : ↥s => (hmember i.val).mp (hs i.val i.property)
  let T : A →ₗ[ℂ] (↥s → A) := LinearMap.pi fun i => LinearMap.applyₗ (x i) ∘ₗ m
  obtain ⟨y, hy⟩ := finite_approximation T x (hd x) hε
  obtain ⟨ξ, η, hξη⟩ := (hmember (j y)).mpr ⟨y, rfl⟩
  refine ⟨ξ, η, ?_⟩
  intro a ha
  let i : ↥s := ⟨a, ha⟩
  have heq : (fun g => a g * coefficient ξ η g - a g) = j (T y i - x i) := by
    rw [map_sub, ← hξη]
    funext g
    change a g * j y g - a g = j (m y (x i)) g - j (x i) g
    rw [hmul, hx i]
    exact congrArg (fun t : ℂ => t - a g) (mul_comm _ _)
  rw [heq]
  exact (hnorm _ _).mpr (hy i)

end OMA.R_mo_159374_R1
