import OMAStatements.S_mo_362674
import Mathlib

/-!
# A CM constraint from the product in degrees one and two

Inspired by the graph construction in Voisin, arXiv:math/0312032.
Applying a graded derivation to a zero product and reading just the
corresponding component forces kernel preservation, even if the
derivation mixes the exceptional classes. The axes, diagonals and
one CM graph then determine the complex structure up to sign.
-/

namespace OMA.P362674
open OMA.S_mo_362674

variable {ι κ : Type} {p : ℕ}

lemma preserve (f : κ → V ι →ₗ[ℝ] E)
    (J : Module.End ℝ (V ι)) (B : Module.End ℝ (W κ)) (C : Module.End ℝ (U ι κ))
    (h : ∀ w x, C (cup f w x) = cup f (B w) x + cup f w (J x))
    (k : κ) (x : V ι) (hx : f k x = 0) : f k (J x) = 0 := by
  classical
  let w : W κ := (fun j => if j = k then 1 else 0, 0)
  have ht : cup f w x = 0 := by
    apply Prod.ext
    · funext j
      by_cases he : j = k <;> simp [cup,w,he,hx]
    · simp [cup,w]
  have he := h w x
  rw [ht,map_zero] at he
  have hq := congrArg (fun y : U ι κ => y.1 k) he
  simpa [cup,hx,w] using hq.symm

lemma axes (a b : ι) (hab : a ≠ b) (f : κ → V ι →ₗ[ℝ] E)
    (pr : ∀ i, ∃ k, ∀ x, f k x = x i)
    (di : ∀ i, i ≠ a → ∃ k, ∀ x, f k x = x a + x i)
    (tw : ∃ k, ∀ x, f k x = x a + cm p (x b))
    (J : Module.End ℝ (V ι)) (jj : ∀ x, J (J x) = -x)
    (pres : ∀ k x, f k x = 0 → f k (J x) = 0) :
    ∃ j : Module.End ℝ E, (∀ x i, J x i = j (x i)) ∧
      (∀ v, j (j v) = -v) ∧ ∀ v, j (cm p v) = cm p (j v) := by
  classical
  let j : Module.End ℝ E :=
    { toFun := fun v => J (fun _ => v) a
      map_add' := by
        intro x y
        change J ((fun _ => x) + (fun _ => y)) a = _
        rw [map_add]; rfl
      map_smul' := by
        intro c x
        change J (c • (fun _ => x)) a = _
        rw [map_smul]; rfl }
  have dep (i : ι) (x y : V ι) (he : x i = y i) : J x i = J y i := by
    obtain ⟨k,hk⟩ := pr i
    have hg := pres k (x-y) (by rw [hk, Pi.sub_apply, he, sub_self])
    rwa [hk, map_sub, Pi.sub_apply, sub_eq_zero] at hg
  have same (x : V ι) (i : ι) : J x i = j (x i) := by
    by_cases hi : i = a
    · subst i
      exact dep a x (fun _ => x a) rfl
    obtain ⟨k,hk⟩ := di i hi
    let y : V ι := fun l => if l = a then -x i else x i
    have hy : y i = x i := by simp [y,hi]
    have ha : y a = -x i := by simp [y]
    have hg := pres k y (by rw [hk,hy,ha,neg_add_cancel])
    have hv : J y a = j (-x i) := dep a y _ ha
    rw [hk,hv,map_neg,dep i y x hy,neg_add_eq_zero] at hg
    exact hg.symm
  refine ⟨j,same,?_,?_⟩
  · intro v
    have h := congrFun (jj (fun _ => v)) a
    rwa [same,same,Pi.neg_apply] at h
  · intro v
    obtain ⟨k,hk⟩ := tw
    let y : V ι := fun l => if l = a then -cm p v else v
    have ha : y a = -cm p v := by simp [y]
    have hb : y b = v := by simp [y,hab.symm]
    have h := pres k y (by rw [hk,ha,hb,neg_add_cancel])
    rw [hk,same,same,ha,hb,map_neg] at h
    exact neg_add_eq_zero.mp h

end OMA.P362674

namespace OMA.P362674

open OMA.S_mo_362674
variable {p : ℕ}

lemma commutant (j : Module.End ℝ E) (jj : ∀ v, j (j v) = -v)
    (h : ∀ v, j (cm p v) = cm p (j v)) :
    ∃ t : ℝ, p*t^2 = 1 ∧ ∀ v, j v = t • cm p v := by
  let e : E := (1,0)
  let w := j e
  have hv (v : E) : j v = v.1 • w + v.2 • cm p w := by
    have q : v = v.1 • e + v.2 • cm p e := by ext <;> simp [e,cm]
    conv => lhs; rw [q,map_add,map_smul,map_smul,h]
  have hw : w.1 • w + w.2 • cm p w = -e := (hv w).symm.trans (jj e)
  have h1 := congrArg Prod.fst hw
  have h2 := congrArg Prod.snd hw
  simp [e,cm] at h1 h2
  have ht : w.2 ≠ 0 := by
    intro he
    rw [he] at h1
    nlinarith [sq_nonneg w.1]
  have hr : w.1 = 0 := by
    apply (mul_eq_zero.mp (show w.1*w.2 = 0 by linarith)).resolve_right ht
  refine ⟨w.2, ?_, ?_⟩
  · rw [hr] at h1
    linarith
  · intro v
    rw [hv]
    ext <;> simp [cm,hr] <;> ring

lemma ramified (hp : p.Prime) (F : Type) [Field F] [CharZero F] (v : F → ℤ)
    (hm : ∀ x y, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y) (h : v (p:F) = 1) :
    ¬ ∃ z : F, z^2 = -(p:F) := by
  rintro ⟨z,hz⟩
  have hp0 : (p:F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hz0 : z ≠ 0 := by intro a; simp [a,hp0] at hz
  have ho := hm 1 1 one_ne_zero one_ne_zero
  have hno := hm (-1) (-1) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  have hnp := hm (-1) p (neg_ne_zero.mpr one_ne_zero) hp0
  have hzz := hm z z hz0 hz0
  rw [← sq,hz] at hzz
  rw [one_mul] at ho
  rw [neg_mul_neg, one_mul] at hno
  rw [neg_mul, one_mul] at hnp
  have he : 1 = v z + v z := by linarith
  omega

end OMA.P362674

open OMA.S_mo_362674 OMA.P362674

theorem OMA.solution : type_of% @OMA.S_mo_362674.main := by
  intro p hp
  refine ⟨?_,ramified hp⟩
  intro ι κ _ _ a b hab f pr di tw J B C jj der
  obtain ⟨j,hj,hjj,hcm⟩ := axes a b hab f pr di tw J jj (preserve f J B C der)
  obtain ⟨t,ht,hsc⟩ := commutant j hjj hcm
  have he (x : V ι) : J x = t • act p x := by
    funext i
    rw [hj,hsc]
    rfl
  refine ⟨t,ht,he,(p:ℂ)*t*Complex.I,?_,?_⟩
  · have h : (p:ℂ)*(t:ℂ)^2 = 1 := by exact_mod_cast ht
    rw [mul_pow, Complex.I_sq]
    linear_combination -(p:ℂ) * h
  · intro L hL x
    have hact : act p x = ((p:ℝ)*t) • J x := by
      rw [he,smul_smul,mul_assoc,← sq,ht,one_smul]
    rw [hact,map_smul,hL,Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
