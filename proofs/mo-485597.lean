import OMAStatements.S_mo_485597
import Mathlib

/-!
Characters of `ℂ[C₄]`: `ch z` evaluates `g ↦ z` for `z ∈ {1, i, -1, -i}`; these four algebra maps
separate points. `e = (1 - i g - g² + i g³)/4` has character values `(0,1,0,0)`, `bar e` has
`(0,0,0,1)`, so `(e + bar e)/2` has value `1/2` at `i` and is not idempotent. `E = (1 - g²)/2` in
`ℝ[C₄]` maps to `e + bar e`; an idempotent summand `a` of `E` has values `0` at `±1` and conjugate
values in `{0,1}` at `±i` (real coefficients), so `a = 0` or `a = E`.
-/

open OMA.S_mo_485597
open MonoidAlgebra Complex

lemma pow_mod4 (z : ℂ) (hz : z ^ 4 = 1) (n : ℕ) : z ^ (n % 4) = z ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, hz, one_pow, mul_one]

noncomputable def chi (z : ℂ) (hz : z ^ 4 = 1) : G →* ℂ where
  toFun x := z ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' := by
    intro x y
    simp only [toAdd_mul]
    rw [ZMod.val_add, pow_mod4 z hz, pow_add]

noncomputable def ch (z : ℂ) (hz : z ^ 4 = 1) : MonoidAlgebra ℂ G →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ G (chi z hz)

lemma ch_single (z : ℂ) (hz : z ^ 4 = 1) (k : ZMod 4) (c : ℂ) :
    ch z hz (single (Multiplicative.ofAdd k) c) = c * z ^ k.val := by
  simp [ch, chi]

lemma univG : (Finset.univ : Finset G) =
    {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2,
      Multiplicative.ofAdd 3} := by decide

lemma ch_expand (z : ℂ) (hz : z ^ 4 = 1) (x : MonoidAlgebra ℂ G) :
    ch z hz x = x.coeff (Multiplicative.ofAdd 0) + x.coeff (Multiplicative.ofAdd 1) * z
      + x.coeff (Multiplicative.ofAdd 2) * z ^ 2 + x.coeff (Multiplicative.ofAdd 3) * z ^ 3 := by
  rw [ch, MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp), univG]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  simp [chi, v1, v2, v3]
  ring

lemma hI4 : I ^ 4 = 1 := by simp
lemma hm14 : (-1 : ℂ) ^ 4 = 1 := by ring
lemma hmI4 : (-I) ^ 4 = 1 := by rw [show (-I) ^ 4 = I ^ 4 by ring]; simp
lemma h14 : (1 : ℂ) ^ 4 = 1 := by ring

lemma eq_of_ch (x y : MonoidAlgebra ℂ G)
    (h1 : ch 1 h14 x = ch 1 h14 y) (h2 : ch I hI4 x = ch I hI4 y)
    (h3 : ch (-1) hm14 x = ch (-1) hm14 y) (h4 : ch (-I) hmI4 x = ch (-I) hmI4 y) : x = y := by
  rw [ch_expand, ch_expand] at h1 h2 h3 h4
  have hI2 : I ^ 2 = -1 := I_sq
  have hI3 : I ^ 3 = -I := by rw [pow_succ, hI2]; ring
  have hm3 : (-1 : ℂ) ^ 3 = -1 := by ring
  have hmI2 : (-I) ^ 2 = -1 := by rw [neg_sq, hI2]
  have hmI3 : (-I) ^ 3 = I := by rw [pow_succ, hmI2]; ring
  have hm2 : (-1 : ℂ) ^ 2 = 1 := by ring
  simp only [one_pow, hI2, hI3, hm3, hmI2, hmI3, hm2, mul_one] at h1 h2 h3 h4
  apply MonoidAlgebra.ext
  ext g
  rcases (by decide : ∀ g : G, g = Multiplicative.ofAdd 0 ∨ g = Multiplicative.ofAdd 1 ∨
    g = Multiplicative.ofAdd 2 ∨ g = Multiplicative.ofAdd 3) g with rfl | rfl | rfl | rfl
  · linear_combination (1/4 : ℂ) * (h1 + h2 + h3 + h4)
  · linear_combination (1/4 : ℂ) * (h1 - I * h2 - h3 + I * h4) + (1/2 : ℂ) * (x.coeff (Multiplicative.ofAdd 1) - y.coeff (Multiplicative.ofAdd 1) - x.coeff (Multiplicative.ofAdd 3) + y.coeff (Multiplicative.ofAdd 3)) * I_sq
  · linear_combination (1/4 : ℂ) * (h1 - h2 + h3 - h4)
  · linear_combination (1/4 : ℂ) * (h1 + I * h2 - h3 - I * h4) - (1/2 : ℂ) * (x.coeff (Multiplicative.ofAdd 1) - y.coeff (Multiplicative.ofAdd 1) - x.coeff (Multiplicative.ofAdd 3) + y.coeff (Multiplicative.ofAdd 3)) * I_sq

lemma v1 : (1 : ZMod 4).val = 1 := rfl
lemma v2 : (2 : ZMod 4).val = 2 := rfl
lemma v3 : (3 : ZMod 4).val = 3 := rfl

noncomputable def e : MonoidAlgebra ℂ G :=
  single (Multiplicative.ofAdd 0) (1/4) + single (Multiplicative.ofAdd 1) (-I/4) +
    single (Multiplicative.ofAdd 2) (-1/4) + single (Multiplicative.ofAdd 3) (I/4)

noncomputable def eb : MonoidAlgebra ℂ G :=
  single (Multiplicative.ofAdd 0) (1/4) + single (Multiplicative.ofAdd 1) (I/4) +
    single (Multiplicative.ofAdd 2) (-1/4) + single (Multiplicative.ofAdd 3) (-I/4)

noncomputable def E : MonoidAlgebra ℝ G :=
  single (Multiplicative.ofAdd 0) (1/2) + single (Multiplicative.ofAdd 2) (-1/2)

lemma che (z : ℂ) (hz : z ^ 4 = 1) : ch z hz e = 1/4 - I/4 * z - 1/4 * z^2 + I/4 * z^3 := by
  simp only [e, map_add, ch_single, v1, v2, v3, ZMod.val_zero, pow_zero, pow_one]; ring

lemma cheb (z : ℂ) (hz : z ^ 4 = 1) : ch z hz eb = 1/4 + I/4 * z - 1/4 * z^2 - I/4 * z^3 := by
  simp only [eb, map_add, ch_single, v1, v2, v3, ZMod.val_zero, pow_zero, pow_one]; ring

lemma chE (z : ℂ) (hz : z ^ 4 = 1) :
    ch z hz (MonoidAlgebra.mapRingHom G Complex.ofRealHom E) = 1/2 - 1/2 * z^2 := by
  simp only [E, map_add, MonoidAlgebra.mapRingHom_single, ch_single, v2, ZMod.val_zero,
    pow_zero, Complex.ofRealHom_eq_coe]
  push_cast; ring

lemma e1 : ch 1 h14 e = 0 := by rw [che]; norm_num
lemma eI : ch I hI4 e = 1 := by rw [che]; simp [Complex.ext_iff, pow_succ]; norm_num
lemma em1 : ch (-1) hm14 e = 0 := by rw [che]; norm_num
lemma emI : ch (-I) hmI4 e = 0 := by rw [che]; simp [Complex.ext_iff, pow_succ]
lemma eb1 : ch 1 h14 eb = 0 := by rw [cheb]; norm_num
lemma ebI : ch I hI4 eb = 0 := by rw [cheb]; simp [Complex.ext_iff, pow_succ]
lemma ebm1 : ch (-1) hm14 eb = 0 := by rw [cheb]; norm_num
lemma ebmI : ch (-I) hmI4 eb = 1 := by rw [cheb]; simp [Complex.ext_iff, pow_succ]; norm_num
lemma E1 : ch 1 h14 (MonoidAlgebra.mapRingHom G Complex.ofRealHom E) = 0 := by rw [chE]; norm_num
lemma EI : ch I hI4 (MonoidAlgebra.mapRingHom G Complex.ofRealHom E) = 1 := by
  rw [chE]; simp [Complex.ext_iff, pow_succ]; norm_num
lemma Em1 : ch (-1) hm14 (MonoidAlgebra.mapRingHom G Complex.ofRealHom E) = 0 := by
  rw [chE]; norm_num
lemma EmI : ch (-I) hmI4 (MonoidAlgebra.mapRingHom G Complex.ofRealHom E) = 1 := by
  rw [chE]; simp [Complex.ext_iff, pow_succ]; norm_num

lemma bar_e : MonoidAlgebra.mapRingHom G (starRingEnd ℂ) e = eb := by
  simp only [e, eb, map_add, MonoidAlgebra.mapRingHom_single]
  have h4 : (starRingEnd ℂ) 4 = 4 := map_ofNat (starRingEnd ℂ) 4
  simp [map_div₀, map_neg, Complex.conj_I, h4]

noncomputable abbrev φ : MonoidAlgebra ℝ G →+* MonoidAlgebra ℂ G :=
  MonoidAlgebra.mapRingHom G Complex.ofRealHom

lemma ch_cases (z : ℂ) (hz : z ^ 4 = 1) (x : MonoidAlgebra ℂ G) (hx : IsIdempotentElem x) :
    ch z hz x = 0 ∨ ch z hz x = 1 := by
  have h := congrArg (ch z hz) hx.eq
  rw [map_mul] at h
  have : ch z hz x * (ch z hz x - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linear_combination h1)

lemma e_idem : IsIdempotentElem e := by
  show e * e = e
  apply eq_of_ch <;> simp only [map_mul, e1, eI, em1, emI] <;> norm_num

lemma e_ne : e ≠ 0 := by
  intro h
  have := eI
  rw [h, map_zero] at this
  norm_num at this

lemma e_prim : IsPrimitiveIdempotent e := by
  refine ⟨e_idem, e_ne, ?_⟩
  intro a b ha hb hab hba hsum
  have hae : a * e = a := by rw [← hsum, mul_add, ha.eq, hab, add_zero]
  have c : ∀ z hz, ch z hz a = ch z hz a * ch z hz e := fun z hz => by rw [← map_mul, hae]
  have a1 := c 1 h14
  rw [e1, mul_zero] at a1
  have am1 := c (-1) hm14
  rw [em1, mul_zero] at am1
  have amI := c (-I) hmI4
  rw [emI, mul_zero] at amI
  have hb' : b = e - a := by rw [← hsum]; abel
  rcases ch_cases I hI4 a ha with h | h
  · left
    apply eq_of_ch <;> simp [a1, h, am1, amI]
  · right
    rw [hb']
    apply eq_of_ch <;> simp [map_sub, a1, h, am1, amI, e1, eI, em1, emI]

lemma phi_inj : Function.Injective φ := by
  intro x y h
  apply MonoidAlgebra.ext
  ext g
  have := congrArg (fun t => t.coeff g) h
  simpa [MonoidAlgebra.coeff_mapRingHom] using this

lemma ch_real (a : MonoidAlgebra ℝ G) :
    ch (-I) hmI4 (φ a) = (starRingEnd ℂ) (ch I hI4 (φ a)) := by
  have hmI3 : (-I) ^ 3 = I := by rw [pow_succ, neg_sq, I_sq]; ring
  rw [ch_expand, ch_expand]
  simp [MonoidAlgebra.coeff_mapRingHom, map_add, map_mul, Complex.conj_I,
    Complex.conj_ofReal, hmI3]

lemma phiE : φ E = e + eb := by
  apply eq_of_ch <;> simp only [map_add, E1, EI, Em1, EmI, e1, eI, em1, emI, eb1, ebI, ebm1, ebmI]
    <;> norm_num

lemma E_idem : IsIdempotentElem E := by
  show E * E = E
  apply phi_inj
  rw [map_mul]
  apply eq_of_ch <;> simp only [map_mul, E1, EI, Em1, EmI] <;> norm_num

lemma E_prim : IsPrimitiveIdempotent E := by
  refine ⟨E_idem, ?_, ?_⟩
  · intro h
    have := EI
    rw [h, map_zero, map_zero] at this
    norm_num at this
  intro a b ha hb hab hba hsum
  have hae : φ a * φ E = φ a := by rw [← map_mul, ← hsum, mul_add, ha.eq, hab, add_zero]
  have hai : IsIdempotentElem (φ a) := by
    show φ a * φ a = φ a
    rw [← map_mul, ha.eq]
  have c : ∀ z hz, ch z hz (φ a) = ch z hz (φ a) * ch z hz (φ E) :=
    fun z hz => by rw [← map_mul, hae]
  have a1 := c 1 h14
  rw [E1, mul_zero] at a1
  have am1 := c (-1) hm14
  rw [Em1, mul_zero] at am1
  have hb' : φ b = φ E - φ a := by rw [← hsum, map_add]; abel
  rcases ch_cases I hI4 (φ a) hai with h | h
  · left
    have amI : ch (-I) hmI4 (φ a) = 0 := by rw [ch_real, h, map_zero]
    apply phi_inj
    rw [map_zero]
    apply eq_of_ch <;> simp [a1, h, am1, amI]
  · right
    have amI : ch (-I) hmI4 (φ a) = 1 := by rw [ch_real, h, map_one]
    apply phi_inj
    rw [map_zero, hb']
    apply eq_of_ch <;> simp [map_sub, a1, h, am1, amI, E1, EI, Em1, EmI]

theorem OMA.solution : type_of% @OMA.S_mo_485597.main := by
  refine ⟨e, e_prim, ?_, E, E_prim, ?_⟩
  · intro h
    have := congrArg (ch I hI4) h.eq
    simp only [bar, bar_e, map_mul, map_smul, map_add, eI, ebI, smul_eq_mul] at this
    norm_num at this
  · rw [bar, bar_e]
    exact phiE
