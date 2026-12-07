import OMAStatements.S_mo_138446
import Mathlib

private theorem residue_square (n : ℕ) :
    Squarefree n → ∀ u v : ZMod n, v ^ 2 = u ^ 3 → IsSquare u := by
  induction n using induction_on_primes with
  | zero => simp
  | one => exact fun _ u _ _ => ⟨0, Subsingleton.elim u _⟩
  | prime_mul p m hp ih =>
    intro hs u v h
    obtain ⟨hcop, _, hm⟩ := Nat.squarefree_mul_iff.mp hs
    let e := ZMod.chineseRemainder hcop
    letI : Fact p.Prime := ⟨hp⟩
    have h' : (e v) ^ 2 = (e u) ^ 3 := by simpa using congrArg e h
    have h₁ : (e v).1 ^ 2 = (e u).1 ^ 3 := by simpa using congrArg Prod.fst h'
    have h₂ : (e v).2 ^ 2 = (e u).2 ^ 3 := by simpa using congrArg Prod.snd h'
    obtain ⟨s, hS⟩ := ih hm (e u).2 (e v).2 h₂
    have hs₁ : IsSquare (e u).1 := by
      by_cases hz : (e u).1 = 0
      · simp [hz]
      · refine (isSquare_iff_exists_sq _).2 ⟨(e v).1 / (e u).1, ?_⟩
        rw [div_pow, h₁]
        field_simp
    obtain ⟨r, hR⟩ := hs₁
    refine ⟨e.symm (r, s), e.injective ?_⟩
    rw [map_mul, e.apply_symm_apply]
    exact Prod.ext hR hS

/-- Clearing denominators: `y * x.den ^ 2` is an integer. -/
lemma OMA.int_sq (x y : ℚ) (k : ℤ) (h : y ^ 2 = x ^ 3 + (k : ℚ)) :
    ∃ c : ℤ, c ^ 2 = x.num ^ 3 * (x.den : ℤ) + k * (x.den : ℤ) ^ 4 := by
  have hx : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
  have hr : (y * (x.den : ℚ) ^ 2) ^ 2
      = ((x.num ^ 3 * (x.den : ℤ) + k * (x.den : ℤ) ^ 4 : ℤ) : ℚ) := by
    push_cast
    rw [← hx, mul_pow, h]
    ring
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := ℤ) (x := y * (x.den : ℚ) ^ 2) (n := 2) (by decide)
    (by rw [hr]; exact isIntegral_algebraMap)
  refine ⟨c, ?_⟩
  change (c : ℚ) = _ at hc
  rw [← hc] at hr
  exact_mod_cast hr

theorem OMA.solution : type_of% @OMA.S_mo_138446.main := by
  intro k x y hsq _ heq hcop
  obtain ⟨c, hc⟩ := OMA.int_sq x y k heq
  apply residue_square k.natAbs hsq _ ((c : ZMod k.natAbs) * ((x.den : ZMod k.natAbs)⁻¹) ^ 2)
  have hD : (x.den : ZMod k.natAbs) * (x.den : ZMod k.natAbs)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one x.den hcop
  have hk0 : ((k : ℤ) : ZMod k.natAbs) = 0 :=
    (CharP.intCast_eq_zero_iff (ZMod k.natAbs) k.natAbs k).2 (Int.natAbs_dvd.2 dvd_rfl)
  have hC : (c : ZMod k.natAbs) ^ 2
      = (x.num : ZMod k.natAbs) ^ 3 * (x.den : ZMod k.natAbs) := by
    have h5 := congrArg (Int.cast : ℤ → ZMod k.natAbs) hc
    push_cast at h5
    rw [h5, hk0]
    ring
  calc ((c : ZMod k.natAbs) * ((x.den : ZMod k.natAbs)⁻¹) ^ 2) ^ 2
      = (c : ZMod k.natAbs) ^ 2 * ((x.den : ZMod k.natAbs)⁻¹) ^ 4 := by ring
    _ = (x.num : ZMod k.natAbs) ^ 3 * ((x.den : ZMod k.natAbs)⁻¹) ^ 3
          * ((x.den : ZMod k.natAbs) * (x.den : ZMod k.natAbs)⁻¹) := by rw [hC]; ring
    _ = ((x.num : ZMod k.natAbs) * (x.den : ZMod k.natAbs)⁻¹) ^ 3 := by rw [hD]; ring
