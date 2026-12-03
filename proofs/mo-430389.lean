import OMAStatements.S_mo_430389
import Mathlib

open OMA.S_mo_430389 in
theorem OMA.solution : type_of% @OMA.S_mo_430389.main := by
  intro u f hu hf
  classical
  let P : ℕ → I × I → Prop := fun N p =>
    ∀ m ≥ N, ∀ k ≥ N, 2 * dist (u m p.1) (u k p.1) ≤ p.2.val
  have hex : ∀ p : I × I, 0 < p.2.val → ∃ N, P N p := by
    intro p hp
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hf p.1) (p.2.val / 4) (by positivity)
    refine ⟨N, fun m hm k hk => ?_⟩
    have h1 := hN m hm
    have h2 := hN k hk
    have := dist_triangle_right (u m p.1) (u k p.1) (f p.1)
    linarith
  have hmono : ∀ p N M, N ≤ M → P N p → P M p :=
    fun p N M hNM h m hm k hk => h m (le_trans hNM hm) k (le_trans hNM hk)
  have hclosed : ∀ N, IsClosed {p : I × I | P N p} := by
    intro N
    simp only [P, Set.setOf_forall]
    refine isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun k =>
      isClosed_iInter fun _ => ?_
    exact isClosed_le (continuous_const.mul (((hu m).comp continuous_fst).dist
      ((hu k).comp continuous_fst))) (continuous_subtype_val.comp continuous_snd)
  let Ψ : I × I → ℕ := fun p => if h : 0 < p.2.val then Nat.find (hex p h) else 0
  refine ⟨Ψ, ?_, ?_⟩
  · rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro n
    have e : Ψ ⁻¹' Set.Ioi n = {p : I × I | 0 < p.2.val} ∩ {p | P n p}ᶜ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_setOf_eq,
        Set.mem_compl_iff, Ψ]
      by_cases hp : 0 < p.2.val
      · rw [dif_pos hp, Nat.lt_find_iff]
        constructor
        · intro h
          exact ⟨hp, h n le_rfl⟩
        · rintro ⟨_, h⟩ m hm hPm
          exact h (hmono p m n hm hPm)
      · rw [dif_neg hp]
        simp [hp]
    rw [e]
    exact (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (hclosed n).isOpen_compl
  · intro x ε hε m hm
    have hP : P (Ψ (x, ε)) (x, ε) := by
      simp only [Ψ, dif_pos (show 0 < (x, ε).2.val from hε)]
      exact Nat.find_spec (hex (x, ε) hε)
    have hlim : Filter.Tendsto (fun k => 2 * dist (u m x) (u k x)) Filter.atTop
        (nhds (2 * dist (u m x) (f x))) :=
      (tendsto_const_nhds.dist (hf x)).const_mul 2
    have h2 : 2 * dist (u m x) (f x) ≤ ε.val :=
      le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨Ψ (x, ε), fun k hk => hP m hm k hk⟩)
    have h0 := dist_nonneg (x := u m x) (y := f x)
    linarith
