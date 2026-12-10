import OMAStatements.S_arxiv_2409_00805

open OMA.S_arxiv_2409_00805

namespace OMA.P_arxiv_2409_00805

lemma inv_eq_of_sq {a : ℂˣ} (h : a ^ 2 = 1) : a⁻¹ = a := by
  rw [inv_eq_iff_mul_eq_one, ← pow_two, h]

lemma mem_aux {r : ℕ} (z : SpinCenter r) :
    (z.val.1, z.val.2 * z.val.1⁻¹) ∈ SpinCenter r := by
  obtain ⟨h1, h2⟩ := (z.property : z.val.1 ^ 2 = 1 ∧ z.val.2 ^ 2 = z.val.1 ^ r)
  refine ⟨h1, ?_⟩
  show (z.val.2 * z.val.1⁻¹) ^ 2 = z.val.1 ^ r
  rw [inv_eq_of_sq h1, mul_pow, h1, mul_one, h2]

def th (r : ℕ) : SpinCenter r ≃* SpinCenter r where
  toFun z := ⟨(z.val.1, z.val.2 * z.val.1⁻¹), mem_aux z⟩
  invFun z := ⟨(z.val.1, z.val.2 * z.val.1⁻¹), mem_aux z⟩
  left_inv z := by
    have h1 : z.val.1 ^ 2 = 1 := z.property.1
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · show z.val.2 * z.val.1⁻¹ * z.val.1⁻¹ = z.val.2
      rw [inv_eq_of_sq h1, mul_assoc, ← pow_two, h1, mul_one]
  right_inv z := by
    have h1 : z.val.1 ^ 2 = 1 := z.property.1
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · show z.val.2 * z.val.1⁻¹ * z.val.1⁻¹ = z.val.2
      rw [inv_eq_of_sq h1, mul_assoc, ← pow_two, h1, mul_one]
  map_mul' x y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · show x.val.2 * y.val.2 * (x.val.1 * y.val.1)⁻¹
          = x.val.2 * x.val.1⁻¹ * (y.val.2 * y.val.1⁻¹)
      rw [mul_inv, mul_mul_mul_comm]

end OMA.P_arxiv_2409_00805

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_00805.main := by
  intro r _
  refine ⟨OMA.P_arxiv_2409_00805.th r, fun z => rfl, ?_, ?_⟩
  · intro z hz
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · show z.val.2 * z.val.1⁻¹ = z.val.2
      rw [hz, inv_one, mul_one]
  · let u : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    have hu : u ^ 2 = -1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Complex.I_sq, Units.val_neg, Units.val_one])
    have hmem : ((-1 : ℂˣ), u ^ r) ∈ SpinCenter r := by
      refine ⟨neg_one_sq, ?_⟩
      show (u ^ r) ^ 2 = (-1 : ℂˣ) ^ r
      rw [← pow_mul, mul_comm, pow_mul, hu]
    refine ⟨⟨_, hmem⟩, rfl, ?_⟩
    intro h
    have h2 : u ^ r * (-1 : ℂˣ)⁻¹ = u ^ r := congrArg (fun w : SpinCenter r => w.val.2) h
    have h3 : (-1 : ℂˣ)⁻¹ = 1 := mul_left_cancel (h2.trans (mul_one _).symm)
    have h4 : (-1 : ℂˣ) = 1 := inv_eq_one.mp h3
    have h5 : (-1 : ℂ) = 1 := by
      have := congrArg Units.val h4
      rwa [Units.val_neg, Units.val_one] at this
    have h6 := congrArg Complex.re h5
    rw [Complex.neg_re, Complex.one_re] at h6
    exact (neg_one_lt_zero.trans zero_lt_one).ne h6
