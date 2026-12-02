import OMAStatements.S_arxiv_2410_07261
import Mathlib

namespace OMA.W295A
open OMA.S_arxiv_2410_07261

theorem pos : ∀ n : ℕ, ∀ r ∈ resistances n, 0 < r := by
  intro n
  induction n with
  | zero => intro r hr; simp [resistances] at hr; subst hr; norm_num
  | succ n ih =>
    intro r hr
    simp only [resistances, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have := ih s hs; simp only [series]; linarith
    · have := ih s hs; simp only [parallel]; positivity

theorem len : ∀ n : ℕ, (resistances n).length = 2 ^ n := by
  intro n
  induction n with
  | zero => simp [resistances]
  | succ n ih => simp [resistances, ih, pow_succ]; ring

theorem perm_inv : ∀ n : ℕ, ((resistances n).map (fun r => r⁻¹)).Perm (resistances n) := by
  intro n
  induction n with
  | zero => simp [resistances]
  | succ n ih =>
    have hp := pos n
    have h1 : ((resistances n).map series).map (fun r => r⁻¹) =
        ((resistances n).map (fun r => r⁻¹)).map parallel := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro r hr
      have := hp r hr
      simp only [Function.comp, series, parallel]
      field_simp
      ring
    have h2 : ((resistances n).map parallel).map (fun r => r⁻¹) =
        ((resistances n).map (fun r => r⁻¹)).map series := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro r hr
      have := hp r hr
      simp only [Function.comp, series, parallel]
      field_simp
      ring
    simp only [resistances, List.map_append]
    rw [h1, h2]
    refine List.perm_append_comm.trans ?_
    exact List.Perm.append (ih.map series) (ih.map parallel)

theorem par_sum (n : ℕ) :
    2 * ((resistances n).map parallel).sum = (resistances n).length := by
  have hp := pos n
  have e1 : ((resistances n).map parallel).sum =
      (((resistances n).map (fun r => r⁻¹)).map parallel).sum :=
    ((perm_inv n).map parallel).sum_eq.symm
  have e2 : ((resistances n).map parallel).sum +
      (((resistances n).map (fun r => r⁻¹)).map parallel).sum =
      ((resistances n).map (fun _ => (1 : ℚ))).sum := by
    rw [List.map_map, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro r hr
    have := hp r hr
    simp only [Function.comp, parallel]
    field_simp
    ring
  rw [List.map_const', List.sum_replicate] at e2
  simp only [List.map_map] at e1
  simp at e2
  linarith

end OMA.W295A

namespace OMA.W295A
open OMA.S_arxiv_2410_07261

theorem ser_sum (n : ℕ) : ((resistances n).map series).sum =
    (resistances n).sum + (resistances n).length := by
  have hs : series = fun r => r + 1 := rfl
  rw [hs, List.sum_map_add]
  simp only [List.map_id', List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one]

theorem tot_sum : ∀ n : ℕ, (resistances n).sum = (3 / 2 - 1 / (2 : ℚ)^(n + 1)) * 2 ^ n := by
  intro n
  induction n with
  | zero => simp [resistances]; norm_num
  | succ m ih =>
    have hpar := par_sum m
    rw [len m] at hpar
    have := ser_sum m
    rw [len m] at this
    push_cast at this
    simp only [resistances, List.sum_append]
    rw [this, ih]
    push_cast at hpar
    have h2 : ((resistances m).map parallel).sum = 2 ^ m / 2 := by linarith
    rw [h2]
    field_simp
    ring

end OMA.W295A

open OMA.S_arxiv_2410_07261 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_07261.main := by
  intro n
  have hl := OMA.W295A.len n
  have hpar := OMA.W295A.par_sum n
  have hser := OMA.W295A.ser_sum n
  have htot := OMA.W295A.tot_sum n
  rw [hl] at hpar hser ⊢
  push_cast at hpar hser ⊢
  have hL : (2 : ℚ) ^ n ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [htot]; field_simp
  · rw [hser, htot]; field_simp; ring
  · field_simp; linarith
