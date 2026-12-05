import OMAStatements.S_mo_509270
import Mathlib

namespace Aux509

open MvPolynomial
open scoped ContDiff

noncomputable def f : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun x => ![x 0 ^ 2 - x 0 * x 1 ^ 2, x 1 ^ 2 - x 0]

noncomputable def p : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![X 0 ^ 2, X 1 ^ 2 - X 0]

lemma krull : ringKrullDim (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span (Set.range p)) ≤
    ((0 : ℕ) : WithBot ℕ∞) := by
  have h0 : (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) ∈ Ideal.span (Set.range p) :=
    Ideal.subset_span ⟨0, rfl⟩
  have h1 : (X 1 ^ 2 - X 0 : MvPolynomial (Fin 2) ℝ) ∈ Ideal.span (Set.range p) :=
    Ideal.subset_span ⟨1, rfl⟩
  refine Ring.krullDimLE_iff.mp (Ring.krullDimLE_zero_iff.mpr fun P hP => ?_)
  set π := Ideal.Quotient.mk (Ideal.span (Set.range p)) with hπ
  have e0 : π (X 0) ∈ P := by
    have : π (X 0) ^ 2 = 0 := by
      rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h0
    exact hP.mem_of_pow_mem 2 (this ▸ P.zero_mem)
  have e1 : π (X 1) ∈ P := by
    have : π (X 1) ^ 2 = π (X 0) := by
      rw [← map_pow, ← sub_eq_zero, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h1
    exact hP.mem_of_pow_mem 2 (this ▸ e0)
  have key : ∀ q : MvPolynomial (Fin 2) ℝ, π q - π (C (eval 0 q)) ∈ P := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb =>
      have := P.add_mem ha hb
      simp only [map_add]
      convert this using 1
      ring
    | mul_X a i ha =>
      have hi : π (X i) ∈ P := by fin_cases i <;> assumption
      simpa using P.mul_mem_left (π a) hi
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => hP.ne_top ((Ideal.eq_top_iff_one _).mpr h), fun J x hPJ hx hxJ => ?_⟩
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hc : eval 0 q ≠ 0 := by
    intro h
    have := key q
    rw [h, map_zero, map_zero, sub_zero] at this
    exact hx this
  have h1 : π (C (eval 0 q)) ∈ J := by
    have h2 : π q - (π q - π (C (eval 0 q))) ∈ J := J.sub_mem hxJ (hPJ (key q))
    rwa [sub_sub_cancel] at h2
  have : π (C (eval 0 q)⁻¹) * π (C (eval 0 q)) = 1 := by
    rw [← map_mul, ← C_mul, inv_mul_cancel₀ hc, C_1, map_one]
  exact this ▸ J.mul_mem_left _ h1

lemma taylor : ∀ i, OMA.S_mo_509270.TaylorTruncation 2 (fun x => f x i) (p i) := by
  refine Fin.forall_fin_two.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2
    rw [totalDegree_X_pow]
  · refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => ?_)
    have hx : f x 0 - eval x (p 0) = -(x 0 * x 1 ^ 2) := by simp [f, p]
    show ‖f x 0 - eval x (p 0)‖ ≤ 1 * ‖‖x‖ ^ (2 + 1)‖
    rw [hx, norm_neg, norm_mul, norm_pow, one_mul, norm_pow, norm_norm]
    calc ‖x 0‖ * ‖x 1‖ ^ 2 ≤ ‖x‖ * ‖x‖ ^ 2 := by gcongr <;> exact norm_le_pi_norm x _
      _ = ‖x‖ ^ (2 + 1) := by ring
  · show (X 1 ^ 2 - X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X_pow]
    · rw [totalDegree_X]; norm_num
  · refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => ?_)
    have hx : f x 1 - eval x (p 1) = 0 := by simp [f, p]
    show ‖f x 1 - eval x (p 1)‖ ≤ 1 * ‖‖x‖ ^ (2 + 1)‖
    rw [hx, norm_zero]; positivity

lemma smooth : ContDiff ℝ ∞ f := by
  refine contDiff_pi.2 (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · show ContDiff ℝ ∞ (fun x : Fin 2 → ℝ => x 0 ^ 2 - x 0 * x 1 ^ 2)
    fun_prop
  · show ContDiff ℝ ∞ (fun x : Fin 2 → ℝ => x 1 ^ 2 - x 0)
    fun_prop

lemma piece_countable {s : Set (Fin 2 → ℝ)} (h : OMA.S_mo_509270.SmoothPiece 0 s) :
    s.Countable := by
  obtain ⟨c, -⟩ := h
  let _ := c
  have hd : DiscreteTopology s := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hsub : (chartAt (Fin 0 → ℝ) x).source = {x} := by
      ext y
      constructor
      · intro hy
        exact (chartAt (Fin 0 → ℝ) x).injOn hy (mem_chart_source _ x) (Subsingleton.elim _ _)
      · rintro rfl; exact mem_chart_source _ _
    rw [← hsub]; exact (chartAt (Fin 0 → ℝ) x).open_source
  exact (HereditarilyLindelofSpace.isLindelof s).countable hd

end Aux509

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509270.main) := by
  intro h
  obtain ⟨U, hUo, h0U, pieces, dims, hEq, hp⟩ :=
    h 2 2 2 Aux509.f Aux509.p le_rfl (by norm_num) Aux509.smooth Aux509.taylor Aux509.krull
  have hcount : ({x | Aux509.f x = 0} ∩ U).Countable := by
    rw [hEq]
    refine Set.countable_iUnion fun i => ?_
    obtain ⟨hd, hs⟩ := hp i
    have hd0 : dims i = 0 := by omega
    rw [hd0] at hs
    exact Aux509.piece_countable hs
  let γ : ℝ → (Fin 2 → ℝ) := fun t => ![t ^ 2, t]
  have hγc : Continuous γ := by
    refine continuous_pi (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · show Continuous (fun t : ℝ => t ^ 2)
      fun_prop
    · show Continuous (fun t : ℝ => t)
      fun_prop
  have hT : IsOpen (γ ⁻¹' U) := hUo.preimage hγc
  have h0T : (0:ℝ) ∈ γ ⁻¹' U := by
    show γ 0 ∈ U
    have : γ 0 = 0 := by ext i; fin_cases i <;> simp [γ]
    rw [this]; exact h0U
  have hTc : (γ ⁻¹' U).Countable := by
    refine Set.MapsTo.countable_of_injOn (f := γ) (t := {x | Aux509.f x = 0} ∩ U) ?_ ?_ hcount
    · intro t ht
      refine ⟨?_, ht⟩
      show Aux509.f (γ t) = 0
      ext i; fin_cases i <;> simp [Aux509.f, γ] <;> ring
    · intro a _ b _ hab
      have := congrFun hab 1
      simpa [γ] using this
  have hpos : 0 < MeasureTheory.volume (γ ⁻¹' U) := hT.measure_pos _ ⟨0, h0T⟩
  exact hpos.ne' (hTc.measure_zero _)
