import OMAStatements.S_mo_480512
import Mathlib

namespace OMA.Sol480512
open OMA.S_mo_480512

def fZ : DihedralGroup 4 → Matrix (Fin 2) (Fin 2) ℤ
  | .r i => match i.val with
    | 0 => Matrix.of ![![(1 : ℤ), 0], ![0, 1]]
    | 1 => Matrix.of ![![0, -1], ![1, 0]]
    | 2 => Matrix.of ![![-1, 0], ![0, -1]]
    | _ => Matrix.of ![![0, 1], ![-1, 0]]
  | .sr i => match i.val with
    | 0 => Matrix.of ![![(1 : ℤ), 0], ![0, -1]]
    | 1 => Matrix.of ![![0, -1], ![-1, 0]]
    | 2 => Matrix.of ![![-1, 0], ![0, 1]]
    | _ => Matrix.of ![![0, 1], ![1, 0]]

theorem std_eq (g : DihedralGroup 4) : stdRepD4 g = (fZ g).map (Int.castRingHom ℂ) := by
  rcases g with i | i <;> fin_cases i <;> rfl

theorem fZ_r2 : fZ (DihedralGroup.r 2) = !![-1, 0; 0, -1] := rfl
theorem fZ_r1 : fZ (DihedralGroup.r 1) = !![0, -1; 1, 0] := rfl
theorem fZ_s0 : fZ (DihedralGroup.sr 0) = !![1, 0; 0, -1] := rfl

theorem fZ_inj : ∀ x y : DihedralGroup 4, fZ x = fZ y → x = y := by decide

theorem inj : Function.Injective stdRepD4 := by
  intro x y h
  rw [std_eq, std_eq] at h
  apply fZ_inj
  ext i j
  have := congrFun (congrFun h i) j
  simpa using this

theorem std_r2 : stdRepD4 (DihedralGroup.r 2) = -1 := by
  rw [std_eq]
  rw [fZ_r2]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem chi_r2 (χ : DihedralGroup 4 →* ℂˣ) : χ (DihedralGroup.r 2) = 1 := by
  have h : (DihedralGroup.r 2 : DihedralGroup 4) =
      DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ * (DihedralGroup.sr 0)⁻¹ := by
    decide
  rw [h, map_mul, map_mul, map_mul, map_inv, map_inv]
  rw [mul_comm (χ (DihedralGroup.r 1)) (χ (DihedralGroup.sr 0)), mul_assoc, mul_assoc,
    mul_inv_cancel_left, mul_inv_cancel]

theorem u9 : unit9 = unit5 ^ 2 := by decide
theorem u5 : unit5 ^ 4 = 1 := by decide

theorem chi_facts (χ : (ZMod 16)ˣ →* ℂˣ) :
    (χ unit9 ≠ 1 ↔ χ unit9 = -1) ∧
      (χ unit9 = -1 ↔ (χ unit5 : ℂ) = Complex.I ∨ (χ unit5 : ℂ) = -Complex.I) := by
  have h4 : (χ unit5 : ℂ) ^ 4 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, u5, map_one, Units.val_one]
  have h9 : (χ unit9 : ℂ) = (χ unit5 : ℂ) ^ 2 := by
    rw [u9, map_pow, Units.val_pow_eq_pow_val]
  have e1 : χ unit9 ≠ 1 ↔ (χ unit9 : ℂ) ≠ 1 := by
    rw [ne_eq, ne_eq, Units.val_eq_one]
  have e2 : χ unit9 = -1 ↔ (χ unit9 : ℂ) = -1 := by
    rw [Units.ext_iff, Units.val_neg, Units.val_one]
  rw [e1, e2, h9]
  set z := (χ unit5 : ℂ)
  constructor
  · constructor
    · intro h
      have : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination h4
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd (sub_eq_zero.mp h') h
      · linear_combination h'
    · intro h h'; rw [h'] at h; norm_num at h
  · constructor
    · intro h
      have : (z - Complex.I) * (z + Complex.I) = 0 := by
        linear_combination h - Complex.I_sq
      rcases mul_eq_zero.mp this with h' | h'
      · exact Or.inl (sub_eq_zero.mp h')
      · exact Or.inr (by linear_combination h')
    · rintro (h | h) <;> rw [h] <;> simp

instance decComp : DecidablePred (fun p => p ∈ compositumGal) := fun p =>
  inferInstanceAs (Decidable (piG p.1 = piH' p.2))

instance decRam : DecidablePred (fun p => p ∈ ramSubgroup3) := fun p =>
  inferInstanceAs (Decidable (p.1 = (1, 1) ∨ p.1 = (DihedralGroup.r 2, unit9)))

theorem mem9 : piG (DihedralGroup.r 2) = piH' unit9 := by decide

theorem ram_iff (χ : (ZMod 16)ˣ →* ℂˣ) :
    (∀ p : compositumGal, p ∈ ramSubgroup3 → (χ p.1.2 : ℂ) • stdRepD4 p.1.1 = 1) ↔
      χ unit9 ≠ 1 := by
  rw [(chi_facts χ).1]
  constructor
  · intro h
    have := h ⟨(DihedralGroup.r 2, unit9), mem9⟩ (Or.inr rfl)
    simp only [std_r2] at this
    have h00 := congrFun (congrFun this 0) 0
    simp at h00
    rw [Units.ext_iff, Units.val_neg, Units.val_one]
    linear_combination -h00
  · intro h p hp
    rcases hp with hp | hp
    · have h1 : p.1.1 = 1 := congrArg Prod.fst hp
      have h2 : p.1.2 = 1 := congrArg Prod.snd hp
      rw [h1, h2, map_one, map_one]; simp
    · have h1 : p.1.1 = DihedralGroup.r 2 := congrArg Prod.fst hp
      have h2 : p.1.2 = unit9 := congrArg Prod.snd hp
      rw [h1, h2, h, std_r2]; simp

end OMA.Sol480512

/-- Finite group facts by `decide`; `stdRepD4` is the integer table cast to ℂ; characters of
`D₄` kill the commutator `r²`; characters of `(ℤ/16)ˣ` have `χ(9) = χ(5)²` with `χ(5)⁴ = 1`, and
one with `χ(9) ≠ 1` exists by duality of finite abelian groups. -/
theorem OMA.solution : type_of% @OMA.S_mo_480512.main := by
  open OMA.S_mo_480512 OMA.Sol480512 in
  refine ⟨⟨inj, ?_, by decide, by decide, std_r2, ?_⟩, ⟨by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_⟩, ⟨?_, fun χ => ⟨ram_iff χ, chi_facts χ⟩, ?_, ?_⟩⟩
  · rintro v ⟨c1, h1⟩ ⟨c2, h2⟩
    rw [std_eq, fZ_r1] at h1
    rw [std_eq, fZ_s0] at h2
    have a1 := congrFun h1 0
    have a2 := congrFun h1 1
    have b1 := congrFun h2 0
    have b2 := congrFun h2 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a1 a2 b1 b2
    have hv0 : v 0 = 0 := by
      by_contra hv
      have hc : c2 = 1 := by
        have : (c2 - 1) * v 0 = 0 := by linear_combination -b1
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hv)
      subst hc
      have hv1 : v 1 = 0 := by linear_combination -b2 / 2
      apply hv
      linear_combination a2 + c1 * hv1
    funext i; fin_cases i
    · exact hv0
    · simp only [Fin.mk_one, Fin.isValue, Pi.zero_apply]
      linear_combination -a1 - c1 * hv0
  · intro χ
    refine ⟨chi_r2 χ, ?_⟩
    rw [chi_r2, std_r2]
    intro h
    have := congrFun (congrFun h 0) 0
    norm_num at this
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · intro p hp
    rw [Subgroup.mem_center_iff]
    intro q
    rcases hp with hp | hp
    · have : p = 1 := Subtype.ext hp
      rw [this, one_mul, mul_one]
    · apply Subtype.ext
      change (q.1.1 * p.1.1, q.1.2 * p.1.2) = (p.1.1 * q.1.1, p.1.2 * q.1.2)
      rw [hp]
      have hc : ∀ g : DihedralGroup 4, g * DihedralGroup.r 2 = DihedralGroup.r 2 * g := by decide
      rw [hc, mul_comm q.1.2]
  · intro K ⟨a, ha1, hK⟩ ⟨p, hpK, hp⟩ ⟨p', hp'K, hp'⟩
    have hpa : p = a := by
      rcases (hK p).mp hpK with h | h
      · subst h; exact absurd hp (by decide)
      · exact h
    have hp'a : p' = a := by
      rcases (hK p').mp hp'K with h | h
      · subst h; exact absurd hp' (by decide)
      · exact h
    rw [hpa] at hp
    rw [hp'a] at hp'
    have hpv : (a : DihedralGroup 4 × (ZMod 16)ˣ) = (DihedralGroup.r 2, unit9) := Prod.ext hp hp'
    ext x
    rw [hK x]
    constructor
    · rintro (h | h)
      · subst h; exact Or.inl rfl
      · subst h; exact Or.inr hpv
    · rintro (h | h)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext (h.trans hpv.symm))
  · have hne : unit9 ≠ 1 := by decide
    have : NeZero (Monoid.exponent (ZMod 16)ˣ) :=
      ⟨Monoid.exponent_ne_zero_of_finite⟩
    exact CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod 16)ˣ ℂ hne
  · rintro ⟨χ, hχ⟩
    have h9 : (χ unit9 : ℝ) = (χ unit5 : ℝ) ^ 2 := by
      rw [u9, map_pow, Units.val_pow_eq_pow_val]
    rw [hχ, Units.val_neg, Units.val_one] at h9
    nlinarith [sq_nonneg (χ unit5 : ℝ)]
  · intro W _ q W3 hW χ
    rw [← ram_iff χ, ← hW]
    constructor
    · intro h p hp
      obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.mp hp
      exact h w hw
    · intro h w hw
      exact h (q w) (Subgroup.mem_map_of_mem q hw)
