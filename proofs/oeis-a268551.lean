import OMAStatements.S_oeis_a268551

-- Problem: A268551 Mathar recurrence via sign change to a symmetric denominator and an Euler-operator certificate
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a268551.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A268551

noncomputable section
open MvPowerSeries

abbrev S := MvPowerSeries (Fin 3) ℚ
def co (i : Fin 3) : S := if i = 0 then X i else -(X i)
abbrev x : S := co 0
abbrev y : S := co 1
abbrev z : S := co 2

def s : S := x + y + z
def q : S := x*y+y*z+z*x
def t : S := x*y*z
def den : S := 1-s-q+t
def eu (i : Fin 3) (f : S) : S := X i * pderiv ℚ i f
def e (f : S) : S := eu 0 f + eu 1 f + eu 2 f
def vert (i j : Fin 3) (f : S) : S := eu i f - eu j f

def ea (i : Fin 3) : Derivation ℚ S S := (X i : S) • (pderiv ℚ i : Derivation ℚ S S)
def et : Derivation ℚ S S := ea 0 + ea 1 + ea 2
def ev (i j : Fin 3) : Derivation ℚ S S := ea i - ea j

theorem d_const (a : Derivation ℚ S S) (n : ℕ) [n.AtLeastTwo] :
    a (OfNat.ofNat n : S) = 0 := a.map_natCast n

theorem ea_X (i j : Fin 3) : ea i (X j) = if i = j then X i else 0 := by
  by_cases h : i = j
  · subst j
    simp [ea]
  · simp [ea, h, pderiv_X_of_ne, Ne.symm h]

theorem ea_co (i j : Fin 3) : ea i (co j) = if i = j then co j else 0 := by
  by_cases hj : j = 0
  · subst j
    by_cases hi : i = 0
    · subst i
      simp [co, ea_X]
    · simp [co, hi, ea_X]
  · by_cases hij : i = j
    · subst i
      simp [co, hj, ea_X]
    · simp [co, hj, hij, ea_X]

def l0 (u : S) := 594*u + 594*u^2 - 1134*u^3 + 162*u^4
def l1 (u : S) := 702*u - 522*u^2 - 1962*u^3 + 126*u^4
def l2 (u : S) := -12 - 6*u - 918*u^2 - 894*u^3 + 30*u^4
def l3 (u : S) := 2 - 100*u - 204*u^2 - 100*u^3 + 2*u^4

def f0 (u : S) := -5 - 214*u - 1814*u^2 - 1454*u^3 + 191*u^4 + 40*u^5
def f1 (u : S) := 7 + 187*u - 453*u^2 - 413*u^3 + 4*u^4
def f2 (u : S) := 21 + 543*u + 711*u^2 + 327*u^3 - 78*u^4
def f3 (u : S) := -72*u - 72*u^2
def f4 (u : S) := -216*u - 216*u^2
def f5 (u : S) := 12 + 12*u - 12*u^2 - 12*u^3
def g0 (u : S) := -40 + 25*u + 1670*u^2 + 1598*u^3 - 2*u^4 + 5*u^5
def g1 (u : S) := 42 - 399*u - 711*u^2 - 471*u^3 + 15*u^4
def g2 (u : S) := 140 + 557*u + 309*u^2 - 331*u^3 - 7*u^4
def g4 (u : S) := 12 + 228*u + 204*u^2 - 12*u^3
def g5 (u : S) := 72*u + 72*u^2

def ff (v w u : S) := f0 u + v*f1 u + w*f2 u + v^2*f3 u + v*w*f4 u + w^2*f5 u
def gg (v w u : S) := g0 u + v*g1 u + w*g2 u + v*w*g4 u + w^2*g5 u
def fs (v w u : S) := f1 u + 2*v*f3 u + w*f4 u
def fq (v w u : S) := f2 u + v*f4 u + 2*w*f5 u
def gs (_v w u : S) := g1 u + w*g4 u
def gq (v w u : S) := g2 u + v*g4 u + 2*w*g5 u

theorem d_cert (a : Derivation ℚ S S) (v w u : S) (hu : a u = 0) :
    a (ff v w u) = a v * fs v w u + a w * fq v w u ∧
    a (gg v w u) = a v * gs v w u + a w * gq v w u := by
  have ho : a (1:S) = 0 := by simp
  constructor <;>
    simp only [ff,gg,fs,fq,gs,gq,f0,f1,f2,f3,f4,f5,g0,g1,g2,g4,g5,
      pow_succ, pow_zero, Derivation.leibniz, smul_eq_mul, map_add, map_sub,
      map_neg, hu, ho,
      d_const a 5, d_const a 214, d_const a 1814, d_const a 1454, d_const a 191,
      d_const a 40, d_const a 7, d_const a 187, d_const a 453, d_const a 413,
      d_const a 4, d_const a 21, d_const a 543, d_const a 711, d_const a 327,
      d_const a 78, d_const a 72, d_const a 216, d_const a 12, d_const a 25,
      d_const a 1670, d_const a 1598, d_const a 2, d_const a 42, d_const a 399,
      d_const a 471, d_const a 15, d_const a 140, d_const a 557, d_const a 309,
      d_const a 331, d_const a 228, d_const a 204] <;> ring

theorem d_recip (a : Derivation ℚ S S) (f : S) (hf : den*f=1) :
    a f = -(a den)*f^2 := by
  have h := congrArg (fun v : S => a v) hf
  simp [Derivation.leibniz, smul_eq_mul] at h
  linear_combination f*h - (a f)*hf

theorem e_coord : et s = s ∧ et q = 2*q ∧ et t = 3*t := by
  have h (i : Fin 3) : et (X i) = X i := by
    fin_cases i <;> norm_num [et, ea_X, Derivation.add_apply, Fin.ext_iff]
    rfl
  have hc (i : Fin 3) : et (co i) = co i := by
    by_cases hi : i = 0 <;> simp [co, hi, h]
  refine ⟨?_, ?_, ?_⟩
  · simp [s,x,y,z,hc]
  · simp [q,x,y,z,hc,Derivation.leibniz,smul_eq_mul]
    ring
  · simp [t,x,y,z,hc,Derivation.leibniz,smul_eq_mul]
    ring

theorem e_derivs (f : S) (hf : den*f=1) :
    et f = (s+2*q-3*t)*f^2 ∧
    et (et f) = (s+4*q-9*t)*f^2 + 2*(s+2*q-3*t)^2*f^3 ∧
    et (et (et f)) = (s+8*q-27*t)*f^2+6*(s+2*q-3*t)*(s+4*q-9*t)*f^3+6*(s+2*q-3*t)^3*f^4 := by
  have es := e_coord.1
  have eq := e_coord.2.1
  have et₃ := e_coord.2.2
  have ho : et (1:S) = 0 := by simp
  have h1 : et f = (s+2*q-3*t)*f^2 := by
    rw [d_recip et f hf]
    simp only [den,map_sub,map_add,ho,es,eq,et₃]
    ring
  have h2 : et (et f) = (s+4*q-9*t)*f^2 + 2*(s+2*q-3*t)^2*f^3 := by
    conv_lhs => rw [h1]
    simp only [es,eq,et₃,map_sub,Derivation.leibniz,smul_eq_mul,pow_succ,pow_zero,h1,ho,
      map_add,d_const et 2,d_const et 3]
    ring
  refine ⟨h1,h2,?_⟩
  conv_lhs => rw [h2]
  simp only [es,eq,et₃,map_sub,Derivation.leibniz,smul_eq_mul,pow_succ,pow_zero,h1,ho,
    map_add,d_const et 2,d_const et 3,d_const et 4,d_const et 9]
  ring

def flux (a b c f : S) := (a-b)*(ff s q t+c*gg s q t)*f^3
def fl3 (a b c : S) := (a+b)*(ff s q t+c*gg s q t) +
  (a-b)^2*(fs s q t+c*fq s q t+c*gs s q t+c^2*gq s q t)
def fl4 (a b c : S) := 3*(a-b)^2*(1+c)*(ff s q t+c*gg s q t)

theorem v_flux (a : Derivation ℚ S S) (v w u f : S)
    (hv : a v=v) (hw : a w= -w) (hu : a u=0)
    (hs : a s=v-w) (hq : a q=u*(v-w)) (ht : a t=0) (hf : den*f=1) :
    a (flux v w u f) = fl3 v w u*f^3 + fl4 v w u*f^4 := by
  have hd := d_recip a f hf
  simp [den,hs,hq,ht] at hd
  have hh := d_cert a s q t ht
  have ho : a (1:S) = 0 := by simp
  simp only [flux,fl3,fl4,pow_succ,pow_zero,Derivation.leibniz,smul_eq_mul,map_add,map_sub,
    hv,hw,hu,hh.1,hh.2,hs,hq,hd,ho]
  ring

theorem v_coord (i j k : Fin 3) (h : i ≠ j ∧ j ≠ k ∧ k ≠ i)
    (hsum : s=co i+co j+co k) (hpair : q=co i*co j+co j*co k+co k*co i)
    (hprod : t=co i*co j*co k) :
    ev i j (co i)=co i ∧ ev i j (co j)= -co j ∧ ev i j (co k)=0 ∧
    ev i j s=co i-co j ∧ ev i j q=co k*(co i-co j) ∧ ev i j t=0 := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have v₁ : ev i j (co i)=co i := by simp [ev,ea_co,Ne.symm h₁]
  have v₂ : ev i j (co j)= -co j := by simp [ev,ea_co,h₁]
  have v₃ : ev i j (co k)=0 := by simp [ev,ea_co,h₂,Ne.symm h₃]
  refine ⟨v₁,v₂,v₃,?_,?_,?_⟩ <;>
    simp only [hsum,hpair,hprod,v₁,v₂,v₃,Derivation.leibniz,smul_eq_mul,map_add] <;> ring

def sym3 (v w u : S) :=
  2*v*ff v w u + 2*w*gg v w u +
  (2*(v^2-3*w))*fs v w u + (v*w-9*u)*(fq v w u+gs v w u) +
  2*(w^2-3*v*u)*gq v w u
def sym4 (v w u : S) := 3*((2*(v^2-3*w)+(v*w-9*u))*ff v w u +
    ((v*w-9*u)+2*(w^2-3*v*u))*gg v w u)

theorem flux_sym :
    fl3 x y z + fl3 y z x + fl3 z x y = sym3 s q t ∧
    fl4 x y z + fl4 y z x + fl4 z x y = sym4 s q t := by
  constructor <;> simp only [fl3,fl4,sym3,sym4] <;>
    generalize ff s q t = F <;> generalize gg s q t = G <;>
    generalize fs s q t = A <;> generalize fq s q t = B <;>
    generalize gs s q t = C <;> generalize gq s q t = D <;> unfold s q t <;> ring

theorem sym_poly (v w u : S) :
    l0 u * (1-v-w+u)^3 +
    (l1 u*(v+2*w-3*u)+l2 u*(v+4*w-9*u)+l3 u*(v+8*w-27*u))*(1-v-w+u)^2 +
    (l2 u*2*(v+2*w-3*u)^2+l3 u*6*(v+2*w-3*u)*(v+4*w-9*u))*(1-v-w+u) +
    l3 u*6*(v+2*w-3*u)^3 = sym3 v w u*(1-v-w+u)+sym4 v w u := by
  unfold l0 l1 l2 l3 sym3 sym4 ff gg fs fq gs gq f0 f1 f2 f3 f4 f5 g0 g1 g2 g4 g5
  ring

theorem cert_eq (f : S) (hf : den*f=1) :
    l0 t * f + l1 t * e f + l2 t * e (e f) + l3 t * e (e (e f)) =
    vert 0 1 (flux x y z f) + vert 1 2 (flux y z x f) + vert 2 0 (flux z x y f) := by
  change l0 t*f + l1 t*et f + l2 t*et (et f) + l3 t*et (et (et f)) =
    ev 0 1 (flux x y z f) + ev 1 2 (flux y z x f) + ev 2 0 (flux z x y f)
  have v₀ := v_coord 0 1 2 (by decide) rfl rfl rfl
  have v₁ := v_coord 1 2 0 (by decide) (by unfold s x y z; ring)
    (by unfold q x y z; ring) (by unfold t x y z; ring)
  have v₂ := v_coord 2 0 1 (by decide) (by unfold s x y z; ring)
    (by unfold q x y z; ring) (by unfold t x y z; ring)
  have de := e_derivs f hf
  rw [v_flux _ x y z f v₀.1 v₀.2.1 v₀.2.2.1 v₀.2.2.2.1 v₀.2.2.2.2.1 v₀.2.2.2.2.2 hf,
      v_flux _ y z x f v₁.1 v₁.2.1 v₁.2.2.1 v₁.2.2.2.1 v₁.2.2.2.2.1 v₁.2.2.2.2.2 hf,
      v_flux _ z x y f v₂.1 v₂.2.1 v₂.2.2.1 v₂.2.2.2.1 v₂.2.2.2.2.1 v₂.2.2.2.2.2 hf,
      de.2.2,de.2.1,de.1]
  have hf1 : f = den^3*f^4 := by linear_combination -(den^2*f^3+den*f^2+f)*hf
  have hf2 : f^2 = den^2*f^4 := by linear_combination -(den*f^3+f^2)*hf
  have hf3 : f^3 = den*f^4 := by linear_combination -f^3*hf
  have p := sym_poly s q t
  unfold den at hf1 hf2 hf3
  linear_combination f^4*p + l0 t*hf1 +
    (l1 t*(s+2*q-3*t)+l2 t*(s+4*q-9*t)+l3 t*(s+8*q-27*t))*hf2 +
    (l2 t*2*(s+2*q-3*t)^2+l3 t*6*(s+2*q-3*t)*(s+4*q-9*t)-sym3 s q t)*hf3 -
    f^3*flux_sym.1-f^4*flux_sym.2

end
end A268551

noncomputable section

namespace A268551

open MvPowerSeries

def diagIndex (n : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 n + Finsupp.single 1 n + Finsupp.single 2 n

theorem diagIndex_apply (i : Fin 3) (n : ℕ) : diagIndex n i = n := by
  fin_cases i <;> simp [diagIndex]

theorem den_eq : den = OMA.S_oeis_a268551.den := by
  have h₂ : (2 : Fin 3) ≠ 0 := by decide
  norm_num [den, OMA.S_oeis_a268551.den, s, q, t, x, y, z, co, h₂]
  ring

theorem den_inverse : den * den⁻¹ = 1 := by
  apply MvPowerSeries.mul_inv_cancel
  rw [den_eq]
  simp [OMA.S_oeis_a268551.den]

theorem diag_inverse (n : ℕ) : coeff (diagIndex n) den⁻¹ = OMA.S_oeis_a268551.a n := by
  rw [den_eq]
  rfl

theorem coeff_eu (i : Fin 3) (d : Fin 3 →₀ ℕ) (f : S) :
    coeff d (eu i f) = (d i : ℚ) * coeff d f := by
  classical
  unfold eu X
  rw [coeff_monomial_mul]
  by_cases h : d i = 0
  · have hn : ¬ Finsupp.single i 1 ≤ d := by
      intro ht
      have h1 := ht i
      simp [h] at h1
    simp [h, hn]
  · have hl : Finsupp.single i 1 ≤ d := by
      intro j
      by_cases hj : i = j
      · subst j
        simp [Nat.one_le_iff_ne_zero, h]
      · simp [Ne.symm hj]
    rw [if_pos hl, one_mul, coeff_pderiv, tsub_add_cancel_of_le hl]
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h), Nat.cast_one]
    ring

theorem diag_e (n : ℕ) (f : S) :
    coeff (diagIndex n) (e f) = (3*n : ℚ) * coeff (diagIndex n) f := by
  simp only [e, map_add, coeff_eu, diagIndex_apply]
  ring

theorem diag_vert (n : ℕ) (i j : Fin 3) (f : S) :
    coeff (diagIndex n) (vert i j f) = 0 := by
  simp [vert, coeff_eu, diagIndex_apply]

theorem diag_shift (n k : ℕ) (hk : k ≤ n) (f : S) :
    coeff (diagIndex n) (t^k*f) = coeff (diagIndex (n-k)) f := by
  have h : diagIndex n = diagIndex k + diagIndex (n-k) := by
    ext i
    simp only [Finsupp.add_apply, diagIndex_apply]
    omega
  rw [h]
  have ht : t = X 0 * X 1 * X 2 := by
    have h₂ : (2 : Fin 3) ≠ 0 := by decide
    norm_num [t, x, y, z, co, h₂]
  rw [ht]
  rw [mul_pow, mul_pow, X_pow_eq, X_pow_eq, X_pow_eq,
    monomial_mul_monomial, one_mul, monomial_mul_monomial, one_mul]
  exact (coeff_add_monomial_mul (diagIndex k) (diagIndex (n-k)) f 1).trans (one_mul _)

def quartic (a b c d g : ℚ) : S :=
  C a + C b * t^1 + C c * t^2 + C d * t^3 + C g * t^4

theorem diag_quartic (n : ℕ) (hn : 4 ≤ n) (a b c d g : ℚ) (f : S) :
    coeff (diagIndex n) (quartic a b c d g * f) =
      a * coeff (diagIndex n) f + b * coeff (diagIndex (n-1)) f +
      c * coeff (diagIndex (n-2)) f + d * coeff (diagIndex (n-3)) f +
      g * coeff (diagIndex (n-4)) f := by
  simp (disch := omega) only [quartic, add_mul, mul_assoc, map_add, coeff_C_mul, diag_shift]

end A268551

open A268551 MvPowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a268551.main := by
  intro n hn
  have h := congrArg (coeff (diagIndex n)) (cert_eq _ den_inverse)
  have h₀ : quartic 0 594 594 (-1134) 162 = l0 t := by
    simp only [quartic, l0, map_neg, map_ofNat, map_zero]
    ring
  have h₁ : quartic 0 702 (-522) (-1962) 126 = l1 t := by
    simp only [quartic, l1, map_neg, map_ofNat, map_zero]
    ring
  have h₂ : quartic (-12) (-6) (-918) (-894) 30 = l2 t := by
    simp only [quartic, l2, map_neg, map_ofNat]
    ring
  have h₃ : quartic 2 (-100) (-204) (-100) 2 = l3 t := by
    simp only [quartic, l3, map_neg, map_ofNat]
    ring
  rw [← h₀, ← h₁, ← h₂, ← h₃] at h
  simp (disch := omega) only [map_add, diag_vert, add_zero, diag_quartic n hn,
    diag_e, diag_inverse, Nat.cast_sub, Nat.cast_ofNat, Nat.cast_one] at h
  linear_combination h / 54
