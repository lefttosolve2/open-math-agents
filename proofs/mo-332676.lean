import OMAStatements.S_mo_332676
import Mathlib

/-!
# Proof of mo-332676: Singular locus of the rank-three quadric and its hyperplane sections

For `q(x) = x₀ x₁ - x₂²` on `ℂ⁵`, polarizing `q(x + y) - q(x) - q(y)` gives
`x₀ y₁ + x₁ y₀ - 2 x₂ y₂`. Testing coordinate basis vectors proves `Sing Q = {x₀ = x₁ = x₂ = 0}`,
exhibiting nonzero vectors in `{x₀ = x₁ = x₂ = 0} ∩ {hyper h = 0}` rules out smooth sections,
and on `h₄ ≠ 0` testing `h₄ eᵢ - hᵢ e₄` (`i = 0, 1, 2`) forces `x` to be a nonzero multiple of
`![0, 0, 0, h₄, -h₃]`.
-/

namespace OMA.P_mo_332676

open OMA.S_mo_332676

private lemma q_polar (x y : V) :
    q (x + y) - q x - q y = x 0 * y 1 + x 1 * y 0 - 2 * x 2 * y 2 := by
  dsimp [q]
  change (x 0 + y 0) * (x 1 + y 1) - (x 2 + y 2) ^ 2 - (x 0 * x 1 - x 2 ^ 2) -
      (y 0 * y 1 - y 2 ^ 2) = x 0 * y 1 + x 1 * y 0 - 2 * x 2 * y 2
  ring

private lemma sing_univ_iff (x : V) :
    singularOn Set.univ x ↔ x ≠ 0 ∧ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  constructor
  · rintro ⟨hne, -, -, hpol⟩
    refine ⟨hne, ?_, ?_, ?_⟩
    · have h := hpol ![0, 1, 0, 0, 0] trivial
      rw [q_polar] at h
      simpa using h
    · have h := hpol ![1, 0, 0, 0, 0] trivial
      rw [q_polar] at h
      simpa using h
    · have h := hpol ![0, 0, 1, 0, 0] trivial
      rw [q_polar] at h
      have h2 : (-2 : ℂ) * x 2 = 0 := by simpa using h
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · rintro ⟨hne, h0, h1, h2⟩
    refine ⟨hne, trivial, ?_, fun y _ => ?_⟩
    · simp [q, h0, h1, h2]
    · rw [q_polar]
      simp [h0, h1, h2]

theorem main_proof : type_of% @OMA.S_mo_332676.main := by
  refine ⟨sing_univ_iff, ?_, ?_⟩
  · intro h _
    by_cases h4 : h 4 = 0
    · by_cases h3 : h 3 = 0
      · refine ⟨![0, 0, 0, 1, 0], ?_, ?_, ?_, ?_⟩
        · intro h0; have := congrFun h0 3; simp at this
        · simp [hyper, Fin.sum_univ_five, h3, h4]
        · simp [q]
        · intro y _
          rw [q_polar]
          simp
      · refine ⟨![0, 0, 0, 0, 1], ?_, ?_, ?_, ?_⟩
        · intro h0; have := congrFun h0 4; simp at this
        · simp [hyper, Fin.sum_univ_five, h4]
        · simp [q]
        · intro y _
          rw [q_polar]
          simp
    · refine ⟨![0, 0, 0, h 4, -h 3], ?_, ?_, ?_, ?_⟩
      · intro h0; have := congrFun h0 3; simp [h4] at this
      · simp [hyper, Fin.sum_univ_five]
        ring
      · simp [q]
      · intro y _
        rw [q_polar]
        simp
  · intro h h4
    let p : V := ![0, 0, 0, h 4, -h 3]
    have hp_ne : p ≠ 0 := by
      intro h0
      have := congrFun h0 3
      simp [p, h4] at this
    refine ⟨p, hp_ne, fun x => ?_⟩
    constructor
    · rintro ⟨hne, hx_hyp, -, hpol⟩
      have hx_h : hyper h x = 0 := hx_hyp
      have hy0 : hyper h ![h 4, 0, 0, 0, -h 0] = 0 := by
        simp [hyper, Fin.sum_univ_five]; ring
      have hy1 : hyper h ![0, h 4, 0, 0, -h 1] = 0 := by
        simp [hyper, Fin.sum_univ_five]; ring
      have hy2 : hyper h ![0, 0, h 4, 0, -h 2] = 0 := by
        simp [hyper, Fin.sum_univ_five]; ring
      have hx1 : x 1 = 0 := by
        have hp := hpol ![h 4, 0, 0, 0, -h 0] hy0
        rw [q_polar] at hp
        have hmul : x 1 * h 4 = 0 := by simpa using hp
        exact (mul_eq_zero.mp hmul).resolve_right h4
      have hx0 : x 0 = 0 := by
        have hp := hpol ![0, h 4, 0, 0, -h 1] hy1
        rw [q_polar] at hp
        have hmul : x 0 * h 4 = 0 := by simpa using hp
        exact (mul_eq_zero.mp hmul).resolve_right h4
      have hx2 : x 2 = 0 := by
        have hp := hpol ![0, 0, h 4, 0, -h 2] hy2
        rw [q_polar] at hp
        have hmul0 : -(2 * x 2 * h 4) = 0 := by simpa using hp
        have hmul : (-2 * h 4) * x 2 = 0 := by
          calc (-2 * h 4) * x 2 = -(2 * x 2 * h 4) := by ring
            _ = 0 := hmul0
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) h4)
      have hx34 : h 3 * x 3 + h 4 * x 4 = 0 := by
        simpa [hyper, Fin.sum_univ_five, hx0, hx1, hx2] using hx_h
      let c : ℂ := x 3 / h 4
      have hc_ne : c ≠ 0 := by
        intro hc0
        have hx3 : x 3 = 0 := by
          dsimp [c] at hc0
          exact (div_eq_zero_iff.mp hc0).resolve_right h4
        have hx4 : x 4 = 0 := by
          rw [hx3, mul_zero, zero_add] at hx34
          exact (mul_eq_zero.mp hx34).resolve_left h4
        apply hne
        ext i
        fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4]
      refine ⟨c, hc_ne, ?_⟩
      ext i
      fin_cases i
      · simp [p, hx0]
      · simp [p, hx1]
      · simp [p, hx2]
      · dsimp [c, p]
        simp [h4]
      · dsimp [c, p]
        have hx4 : x 4 = -(x 3 / h 4) * h 3 := by
          field_simp [h4]
          calc x 4 * h 4 = (h 3 * x 3 + h 4 * x 4) - h 3 * x 3 := by ring
            _ = -(x 3 * h 3) := by rw [hx34]; ring
        simpa [mul_comm, neg_mul] using hx4
    · rintro ⟨c, hc_ne, rfl⟩
      refine ⟨smul_ne_zero hc_ne hp_ne, ?_, ?_, ?_⟩
      · simp [hyper, Fin.sum_univ_five, p]
        ring
      · simp [q, p]
      · intro y _
        rw [q_polar]
        simp [p]

end OMA.P_mo_332676

theorem OMA.solution : type_of% @OMA.S_mo_332676.main := OMA.P_mo_332676.main_proof
