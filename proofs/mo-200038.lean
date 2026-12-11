import OMAStatements.S_mo_200038
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open OMA.S_mo_200038

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_200038.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q E N a b hq hn he hd
    dsimp only
    have hp : 0 < (N 0) ^ (2 / q) := Real.rpow_pos_of_pos hn _
    have hexp : (2 - q) / q = 2 / q - 1 := by
      field_simp [ne_of_gt hq]
    constructor
    · have hd' := hd.rpow_const (p := 2 / q) (Or.inl (ne_of_gt hn))
      have hv := he.fun_div hd' (ne_of_gt hp)
      change HasDerivAt (fun t => E t / (N t) ^ (2 / q)) _ 0
      have hval : (a * N 0 ^ (2 / q) - E 0 * (b * (2 / q) * N 0 ^ (2 / q - 1))) / (N 0 ^ (2 / q)) ^ 2 =
          (a - (2 / q) * (E 0 / N 0 ^ (2 / q)) * N 0 ^ ((2 - q) / q) * b) / N 0 ^ (2 / q) := by
        rw [hexp]
        field_simp [ne_of_gt hp]
        <;> ring
      rw [hval] at hv
      exact hv
    · rw [div_eq_zero_iff, or_iff_left (ne_of_gt hp), sub_eq_zero]
  · intro Ω B V D
    dsimp only
    let k := D.E0 / D.N0 ^ (2 / D.q) * D.N0 ^ ((2 - D.q) / D.q)
    let f : Ω → ℝ := fun x => D.lapU x + k * D.uPow x
    let g : B → ℝ := fun y => D.dnuU y + D.α * D.trU y
    change D.IsStationary ↔ (∀ x, f x = 0) ∧ (∀ y, g y = 0)
    have hf (φ : V) : D.laplacianPair f φ =
        D.laplacianPair D.lapU φ + k * D.lqPair φ := by
      dsimp only [f]
      rw [D.laplacianPair_add, D.laplacianPair_smul, D.lqPair_eq]
    have hg (φ : V) : D.normalPair g φ =
        D.normalPair D.dnuU φ + D.α * D.bdryPair φ := by
      dsimp only [g]
      rw [D.normalPair_add, D.normalPair_smul, D.bdryPair_eq]
    have hscale (φ : V) :
        (2 / D.q) * (D.E0 / D.N0 ^ (2 / D.q)) *
            D.N0 ^ ((2 - D.q) / D.q) * (D.q * D.lqPair φ) =
          2 * (k * D.lqPair φ) := by
      dsimp only [k]
      field_simp [ne_of_gt D.hq]
      <;> ring
    have hs : D.IsStationary ↔ ∀ φ, -D.laplacianPair f φ + D.normalPair g φ = 0 := by
      unfold RobinVariationalData.IsStationary
      dsimp only
      constructor
      · intro h φ
        have hh := h φ
        rw [hscale, D.green_identity] at hh
        rw [hf, hg]
        linarith
      · intro h φ
        have hh := h φ
        rw [hf, hg] at hh
        rw [hscale, D.green_identity]
        linarith
    rw [hs]
    constructor
    · intro h
      have hfi : ∀ x, f x = 0 := D.fundamental_interior f (by
        intro φ hv
        have hh := h φ
        rw [D.normalPair_vanishes g φ hv, add_zero, neg_eq_zero] at hh
        exact hh)
      have hf0 : f = fun _ => 0 := funext hfi
      refine ⟨hfi, D.fundamental_boundary g ?_⟩
      intro φ
      have hh := h φ
      rw [hf0, D.laplacianPair_zero, neg_zero, zero_add] at hh
      exact hh
    · rintro ⟨hfi, hgi⟩ φ
      rw [show f = (fun _ => 0) from funext hfi,
        show g = (fun _ => 0) from funext hgi,
        D.laplacianPair_zero, D.normalPair_zero]
      ring
  · intro q c E N hq hc hn
    have hq0 := ne_of_gt hq
    have hcq := Real.rpow_pos_of_pos hc q
    have hn2 := Real.rpow_pos_of_pos hn (2 / q)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Real.mul_rpow hcq.le hn.le, ← Real.rpow_mul hc.le,
        show q * (2 / q) = 2 by field_simp, Real.rpow_two]
      field_simp [ne_of_gt hc, ne_of_gt hn2]
    · rw [Real.mul_rpow hcq.le hn.le, ← Real.rpow_mul hc.le,
        show q * ((2 - q) / q) = 2 - q by field_simp]
      calc
        c ^ (2 - q) * N ^ ((2 - q) / q) * c ^ (q - 1) =
            (c ^ (2 - q) * c ^ (q - 1)) * N ^ ((2 - q) / q) := by ring
        _ = c * N ^ ((2 - q) / q) := by
          rw [← Real.rpow_add hc, show 2 - q + (q - 1) = 1 by ring, Real.rpow_one]
    · rintro (rfl | rfl)
      · simp
      · norm_num
    · intro hl hq2 hE
      have hE0 : E ≠ 0 := by
        intro h
        apply hl
        simp [h]
      have hpow : N ^ (2 / q) = N := by
        have hh : E * N ^ (2 / q) = E * N := by
          calc
            E * N ^ (2 / q) = ((E / N ^ (2 / q)) * N) * N ^ (2 / q) :=
              congrArg (fun x => x * N ^ (2 / q)) hE
            _ = E * N := by field_simp [ne_of_gt hn2]
        exact mul_left_cancel₀ hE0 hh
      by_contra hN1
      have hh : 2 / q = 1 := (Real.rpow_right_inj hn hN1).mp
        (by simpa only [Real.rpow_one] using hpow)
      apply hq2
      field_simp [hq0] at hh
      linarith
  · intro ω α hω h
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      have hlin : HasDerivAt (fun t : ℝ => ω * t) ω x := by
        simpa only [mul_one] using (hasDerivAt_id' (x := x)).const_mul ω
      refine ⟨?_, ?_, by ring⟩
      · have hd := hlin.cos
        rw [show -Real.sin (ω * x) * ω = -ω * Real.sin (ω * x) by ring] at hd
        exact hd
      · have hd := hlin.sin.const_mul (-ω)
        rw [show -ω * (Real.cos (ω * x) * ω) = -(ω ^ 2) * Real.cos (ω * x) by ring] at hd
        exact hd
    · simp
    · simp only [mul_one]
      linarith
    · simp only [mul_one, Real.sin_two_mul]
      field_simp [ne_of_gt hω]
      linear_combination - (2 * Real.cos ω) * h
