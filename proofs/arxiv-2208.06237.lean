import OMAStatements.S_arxiv_2208_06237
import Mathlib

namespace OMA.X_arxiv_2208_06237
open OMA.S_arxiv_2208_06237

theorem val_eq {K : Type*} [Field K] {k : ℕ} (v : AddValuation K (Value k)) (f : Kˣ) :
    v (f : K) = ((toLex (eval v f) : Lex (Fin k → ℝ)) : Value k) := by
  have h : v (f : K) ≠ ⊤ := (AddValuation.ne_top_iff v).mpr f.ne_zero
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp h
  unfold eval
  rw [← hb]
  simp

theorem main' {K : Type*} [Field K] {k : ℕ}
    (S : Set (AddValuation K (Value k))) (f : Kˣ) :
    @IsClosed S (tropicalTopology S) {v | v.val (f : K) ≤ 0} := by
  let _ := tropicalTopology S
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro v hv
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hv
  have h1 : (1 + (f : K)) ≠ 0 := by
    intro h
    have : (f : K) = -1 := by linear_combination h
    have h2 : v.val (f : K) = 0 := by rw [this, AddValuation.map_neg, AddValuation.map_one]
    rw [h2] at hv; exact lt_irrefl _ hv
  set u : Kˣ := Units.mk0 (1 + (f : K)) h1 with hu
  set a := eval v.val f with ha
  have ha0 : a ≠ 0 := by
    intro h
    have := val_eq v.val f
    rw [← ha, h] at this
    rw [this] at hv
    exact lt_irrefl _ hv
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  set r := ‖a‖ / 2 with hr
  set O : Set (Kˣ → Fin k → ℝ) := {φ | dist (φ f) a < r ∧ ‖φ u‖ < r} with hO
  have hOopen : IsOpen O := by
    apply IsOpen.inter
    · exact isOpen_lt ((continuous_apply f).dist continuous_const) continuous_const
    · exact isOpen_lt ((continuous_apply u).norm) continuous_const
  refine ⟨(fun w : S => fun g : Kˣ => eval w.val g) ⁻¹' O, ?_, isOpen_induced hOopen, ?_⟩
  · intro w hw
    simp only [Set.mem_preimage, hO, Set.mem_ofPred_eq] at hw
    obtain ⟨hw1, hw2⟩ := hw
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    intro hle
    rcases hle.lt_or_eq with hlt | heq
    · -- w f < 0 = w 1, so w (1 + f) = w f
      have e : w.val ((u : Kˣ) : K) = w.val (f : K) := by
        rw [hu, Units.val_mk0]
        exact AddValuation.map_add_eq_of_lt_right w.val (by rw [AddValuation.map_one]; exact hlt)
      have e2 : eval w.val u = eval w.val f := by
        unfold eval; rw [e]
      rw [e2] at hw2
      have := norm_sub_norm_le a (eval w.val f)
      rw [← dist_eq_norm, dist_comm] at this
      linarith
    · have e : eval w.val f = 0 := by
        unfold eval; rw [heq]; rfl
      rw [e, dist_comm, dist_zero_right] at hw1
      linarith
  · simp only [Set.mem_preimage, hO, Set.mem_ofPred_eq]
    refine ⟨by rw [← ha, dist_self]; positivity, ?_⟩
    have e : v.val ((u : Kˣ) : K) = 0 := by
      rw [hu, Units.val_mk0]
      have := AddValuation.map_add_eq_of_lt_left v.val (x := 1) (y := (f : K)) (by rw [AddValuation.map_one]; exact hv)
      rw [this, AddValuation.map_one]
    have e2 : eval v.val u = 0 := by unfold eval; rw [e]; rfl
    rw [e2, norm_zero]; positivity

end OMA.X_arxiv_2208_06237

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_06237.main :=
  fun S f => OMA.X_arxiv_2208_06237.main' S f
