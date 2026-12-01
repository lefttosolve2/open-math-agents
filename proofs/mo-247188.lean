import OMAStatements.S_mo_247188
import Mathlib

open OMA.S_mo_247188

private def seqRing : Subring (ℤ × (ℕ → ℤ)) where
  carrier := {x | ∃ N : ℕ, ∀ i ≥ N, x.2 i = x.1}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  one_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, fun i hi => congrArg₂ (· + ·) (hm i ((le_max_left ..).trans hi)) (hn i ((le_max_right ..).trans hi))⟩
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, fun i hi => congrArg₂ (· * ·) (hm i ((le_max_left ..).trans hi)) (hn i ((le_max_right ..).trans hi))⟩
  neg_mem' := by
    rintro x ⟨m, hm⟩
    exact ⟨m, fun i hi => congrArg Neg.neg (hm i hi)⟩

private abbrev Rr := ↥seqRing
private abbrev Mm := (i : ℕ) → ZMod (2^i)
private def limitHom : Rr →+* ℤ := (RingHom.fst _ _).comp seqRing.subtype
private def actionHom : Rr →+* Mm where
  toFun r i := (r.val.2 i : ZMod (2^i))
  map_zero' := by ext i; change ((0 : ℤ) : ZMod (2^i)) = 0; simp
  map_one' := by ext i; change ((1 : ℤ) : ZMod (2^i)) = 1; simp
  map_add' r s := by funext i; exact Int.cast_add ..
  map_mul' r s := by funext i; exact Int.cast_mul ..

private instance : Module Rr Mm := Module.compHom Mm actionHom
private def twoR : Rr := ⟨(2, fun _ => 2), 0, fun _ _ => rfl⟩
private abbrev aa := Ideal.span ({twoR} : Set Rr)
private abbrev pp := RingHom.ker limitHom

private theorem torsionCrit (x : Mm) : x ∈ torsion aa Mm ↔ ∃ n : ℕ, twoR ^ n • x = 0 := by
  constructor
  · rintro ⟨n, h⟩
    exact ⟨n, h _ (by rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)⟩
  · rintro ⟨n, h⟩
    refine ⟨n, fun r hr => ?_⟩
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hr
    obtain ⟨s, rfl⟩ := hr
    rw [mul_smul, h, smul_zero]

private theorem annCrit (r : Rr) : r • (1 : Mm) ∈ torsion aa Mm ↔ r ∈ pp := by
  rw [torsionCrit]
  change _ ↔ r.val.1 = 0
  obtain ⟨N, hN⟩ := r.property
  have coord (n i : ℕ) : (twoR ^ n • (r • (1 : Mm))) i = (((2 : ℤ)^n * r.val.2 i : ℤ) : ZMod (2^i)) := by
    change (actionHom (twoR ^ n)) i * ((actionHom r) i * 1) = _
    rw [map_pow, Pi.pow_apply, mul_one, Int.cast_mul, Int.cast_pow]
    rfl
  constructor
  · rintro ⟨n, hn⟩
    by_contra he
    let b := (2 : ℤ)^n * r.val.1
    let i := N + b.natAbs + 1
    have hi := congrFun hn i
    rw [coord, hN i (by dsimp [i]; omega)] at hi
    have hd : (2^i : ℕ) ∣ b.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hi)
    have hb : b ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) he
    have hs := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hd
    have hl : i < 2^i := Nat.lt_two_pow_self
    dsimp [i] at hl hs
    omega
  · intro hz
    refine ⟨N, funext fun i => ?_⟩
    rw [coord, Int.cast_mul, Int.cast_pow]
    by_cases hi : N ≤ i
    · rw [hN i hi, hz]; simp
    · have hz' := ZMod.natCast_pow_eq_zero_of_le 2 (show i ≤ N by omega)
      simpa using mul_eq_zero_of_left hz' ((r.val.2 i : ℤ) : ZMod (2^i))

private def spike (j : ℕ) : Rr := ⟨(0, fun i => if i = j then 1 else 0), j+1, fun i hi => if_neg (by omega)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247188.main) := by
  intro H
  have hq : pp ∈ Ass Rr (Mm ⧸ torsion aa Mm) := by
    refine ⟨RingHom.ker_isPrime _, Submodule.Quotient.mk (1 : Mm), fun r => ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, annCrit]
  rw [← H Rr aa Mm (Submodule.fg_span_singleton _)] at hq
  obtain ⟨x, hx⟩ := hq.1.2
  have hx0 : x = 0 := by
    funext i
    have he := congrFun ((hx (spike i)).mp (show spike i ∈ pp from rfl)) i
    change (((if i = i then 1 else 0 : ℤ) : ZMod (2^i))) * x i = 0 at he
    simpa using he
  have hone := (hx 1).mpr (by rw [hx0, smul_zero])
  exact Int.one_ne_zero (show (1 : ℤ) = 0 from hone)
