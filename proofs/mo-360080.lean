import OMAStatements.S_mo_360080
import Mathlib

/-!
Let `x = (a⁻¹, 0)`. Then `f a * x * f a = f a` and `x * f a * x = x`, so for two ring maps `u v`
agreeing on the image of `f`, both `u x` and `v x` are group inverses of the same element of a
commutative ring, hence equal. Every element of `S × Q` is `f r * x ^ n * e + f r' * (1 - e)` with
`e = f a * x`, so `u = v`. For surjectivity: a preimage `r` of `(1, 0)` lies in the maximal ideal,
so `1 - r` is a unit, and `a ^ n * r = a ^ n` forces `a ^ n = 0`, making `S` trivial.
-/

theorem OMA.solution : type_of% @OMA.S_mo_360080.main := by
  intro R _ a S Q f
  have ha0 : (Ideal.Quotient.mk (Ideal.span {a}) a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
  have hinv : algebraMap R S a * IsLocalization.Away.invSelf a = 1 :=
    IsLocalization.Away.mul_invSelf a
  refine ⟨?_, ?_⟩
  · intro T _ u v huv
    set x : S × Q := (IsLocalization.Away.invSelf a, 0) with hxdef
    have hf : ∀ r : R, u (f r) = v (f r) := fun r => RingHom.congr_fun huv r
    have h1 : f a * x * f a = f a := by
      refine Prod.ext ?_ ?_
      · simp only [f, x, Prod.fst_mul, RingHom.prod_apply, hinv, one_mul]
      · simp only [f, x, Prod.snd_mul, RingHom.prod_apply, ha0, zero_mul]
    have h2 : x * f a * x = x := by
      refine Prod.ext ?_ ?_
      · simp only [f, x, Prod.fst_mul, RingHom.prod_apply]
        rw [mul_comm (IsLocalization.Away.invSelf a), hinv, one_mul]
      · simp only [x, Prod.snd_mul, mul_zero]
    have E1 : u x = u x * u (f a) * u x := by rw [← map_mul, ← map_mul, h2]
    have E3 : v x = v x * v (f a) * v x := by rw [← map_mul, ← map_mul, h2]
    have E2 : v (f a) = v (f a) * v x * v (f a) := by rw [← map_mul, ← map_mul, h1]
    have E4 : u (f a) = u (f a) * u x * u (f a) := by rw [← map_mul, ← map_mul, h1]
    rw [← hf a] at E2 E3
    have hx : u x = v x := by
      linear_combination E1 - E3 + (u x ^ 2 + u x * v x) * E2 - (v x * u x + v x ^ 2) * E4
    ext1 ⟨s, q⟩
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj a s
    obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective q
    have hdec : ((s, Ideal.Quotient.mk (Ideal.span {a}) r') : S × Q) =
        f r * x ^ n * (f a * x) + f r' * (1 - f a * x) := by
      refine Prod.ext ?_ ?_
      · simp only [f, x, Prod.fst_mul, Prod.fst_add, Prod.pow_fst, Prod.fst_sub, Prod.fst_one,
          RingHom.prod_apply, hinv, mul_one, sub_self, mul_zero, add_zero]
        rw [← hr, mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
      · simp [f, x]
    rw [hdec]
    simp only [map_add, map_mul, map_pow, map_sub, map_one, hf, hx]
  · intro _ _ _ hsurj
    obtain ⟨r, hr⟩ := hsurj (1, 0)
    have hr1 : algebraMap R S r = algebraMap R S 1 := by
      rw [map_one]; exact congrArg Prod.fst hr
    have hr2 : Ideal.Quotient.mk (Ideal.span {a}) r = 0 := congrArg Prod.snd hr
    have hne : Ideal.span {a} ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hr2)
    have hrnu : ¬ IsUnit r := by
      intro hu
      rw [← hb] at hu
      exact hne (Ideal.span_singleton_eq_top.mpr (isUnit_of_mul_isUnit_right hu))
    have hu1 : IsUnit (1 - r) := (IsLocalRing.isUnit_or_isUnit_one_sub_self r).resolve_left hrnu
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers a) S).mp hr1
    have hc0 : (c : R) = 0 := by
      have : (c : R) * (1 - r) = 0 := by rw [mul_sub, hc]; ring
      exact (hu1.mul_left_eq_zero).mp this
    have h0 : (0 : R) ∈ Submonoid.powers a := hc0 ▸ c.2
    exact not_subsingleton S (IsLocalization.subsingleton (M := Submonoid.powers a) h0)
