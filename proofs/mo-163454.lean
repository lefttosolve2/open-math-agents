-- Upstream: statements/mo-163454.lean (declaration OMA.S_mo_163454.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_163454
import Mathlib

open OMA.S_mo_163454

theorem OMA.solution : type_of% @OMA.S_mo_163454.main := by
  have hns : ∀ {A : Type} [AddCommGroup A] (n : Nat) (x : A), natSmul n x = n • x := by
    intro A _ n x
    induction n with
    | zero => simp [natSmul]
    | succ n ih => simp [natSmul, ih, succ_nsmul]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩, ?_, ?_, ⟨by decide, by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro h; have := congrArg Mat2Z.a h; revert this; decide
  · intro h; have := congrArg Mat2Z.a h; revert this; decide
  · intro h; have := congrArg Mat2Z.a h; revert this; decide
  · intro A _
    constructor
    · rintro s u ⟨h4, h6, h23⟩
      simp only [hns] at h4 h6 h23 ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [smul_sub]
        have e1 : (12 : Nat) • u = (2 : Nat) • ((6 : Nat) • u) := by rw [smul_smul]; norm_num
        have e2 : (12 : Nat) • s = (3 : Nat) • ((4 : Nat) • s) := by rw [smul_smul]; norm_num
        rw [e1, e2, h6, h4]; simp
      · rw [smul_sub]
        have e1 : (3 : Nat) • s = (2 : Nat) • s + s := by rw [succ_nsmul]
        rw [e1, h23]; abel
      · rw [smul_sub]
        have e1 : (3 : Nat) • u = (2 : Nat) • u + u := by rw [succ_nsmul]
        have e2 : (2 : Nat) • s = (3 : Nat) • u := h23
        rw [e2, e1]; abel
    · intro g hg
      simp only [hns] at hg
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hns, hns, smul_neg, smul_smul, neg_eq_zero]; exact hg
      · rw [hns, hns, smul_neg, smul_smul, neg_eq_zero]; exact hg
      · rw [hns, hns, hns, hns, smul_neg, smul_neg, smul_smul, smul_smul, mul_comm]
      · rw [hns, hns]; abel
  · intro s u h; omega
  · intro A _ t
    simp only [hns]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have e : (30 : Nat) • t = (3 : Nat) • ((10 : Nat) • t) := by rw [smul_smul]; norm_num
      rw [e, h]; simp
  · intro m hm
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · rcases mul_eq_zero.mp hx with h | h
      · omega
      · exact h
    · have hm' : (0 : Int) < m := by exact_mod_cast hm
      have h1 := Int.emod_nonneg x (ne_of_gt hm')
      have h2 := Int.emod_lt_of_pos x hm'
      have h3 := Int.emod_def x m
      refine ⟨⟨(x % m).toNat, by omega⟩, ⟨x / m, by simp only; omega⟩, ?_⟩
      rintro r' ⟨q, hq⟩
      have hr := r'.isLt
      have h0 : (0 : Int) ≤ r'.val := by positivity
      have h4 : x % m = r'.val := by
        rw [hq, Int.add_comm, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt h0 (by exact_mod_cast hr)
      apply Fin.ext
      simp only
      omega
