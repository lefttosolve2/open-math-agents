import OMAStatements.S_mo_196609
import Mathlib

/-!
A cubic gap separates the regular triples from the remaining exceptional branch.
The descent coordinates follow Dujella and Fuchs, *Complete solution of a
problem of Diophantus and Euler*, Lemma 7.
https://web.math.pmf.unizg.hr/~duje/pdf/dioeul2.pdf

The auxiliary square `bc-b-c+a` strengthens the gap to `b^3 < c`.
The second hypothesis isolates the three square tests in the descent
coordinates, with the strict bound forced by that auxiliary square.
-/

namespace OMA.R_mo_196609_R1

private theorem syl_root {m : ℤ} (h : IsSquare m) :
    ∃ x : ℤ, 0 ≤ x ∧ x ^ 2 = m := by
  obtain ⟨x, hx⟩ := h
  by_cases hx0 : 0 ≤ x
  · exact ⟨x, hx0, by simpa [pow_two] using hx.symm⟩
  · exact ⟨-x, by omega, by simpa [pow_two] using hx.symm⟩

private theorem sq_mono {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 2 ≤ y ^ 2 :=
  pow_le_pow_left₀ hx hxy 2

set_option maxHeartbeats 800000 in
theorem regular_or_descent {a b c : ℤ} (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (hrsq : IsSquare (a*b-1)) (hssq : IsSquare (a*c-1)) (htsq : IsSquare (b*c-1))
    (hvsq : IsSquare (b*c-b-c+a)) :
    (∃ r : ℤ, 0 ≤ r ∧ r ^ 2 = a*b-1 ∧ c = a+b+2*r) ∨
      ∃ r e f g : ℤ, 0 ≤ r ∧ 0 < e ∧ 0 < f ∧ 0 < g ∧
        r^2 = a*b-1 ∧ f^2 = a*e+1 ∧ g^2 = b*e+1 ∧
        c = a+b-e+2*(a*b*e+r*f*g) ∧ a*(b-1)^2 < e*(a-1)^2 ∧ b^3 < c := by
  obtain ⟨r, hr0, hr⟩ := syl_root hrsq
  obtain ⟨s, hs0, hs⟩ := syl_root hssq
  obtain ⟨t, ht0, ht⟩ := syl_root htsq
  obtain ⟨v, hv0, hv⟩ := syl_root hvsq
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hab1 : 1 ≤ a*b := by
    have hp := mul_pos ha0 hb0
    omega
  let e := 2*a*b*c-a-b-c-2*r*s*t
  let f := a*t-r*s
  let g := b*s-r*t
  have hf : f^2 = a*e+1 := by
    dsimp only [e, f]
    linear_combination a^2*ht + s^2*hr + (a*b-1)*hs
  have hg : g^2 = b*e+1 := by
    dsimp only [e, g]
    linear_combination b^2*hs + t^2*hr + (a*b-1)*ht
  have hf0 : 0 < f := by
    have hd : (a*t)^2-(r*s)^2 = a*(b+c-a)-1 := by
      linear_combination a^2*ht - s^2*hr - (a*b-1)*hs
    have hpos : 0 < a*(b+c-a)-1 := by
      have hbca : 1 ≤ b+c-a := by omega
      linarith only [mul_le_mul_of_nonneg_left hbca ha0.le, ha]
    by_contra hle
    have hle' : a*t ≤ r*s := by dsimp only [f] at hle; omega
    linarith only [hd, hpos, sq_mono (mul_nonneg ha0.le ht0) hle']
  have hg0 : 0 < g := by
    have hd : (b*s)^2-(r*t)^2 = b*(a+c-b)-1 := by
      linear_combination b^2*hs - t^2*hr - (a*b-1)*ht
    have hpos : 0 < b*(a+c-b)-1 := by
      have hacb : 1 ≤ a+c-b := by omega
      linarith only [mul_le_mul_of_nonneg_left hacb hb0.le, ha, hab]
    by_contra hle
    have hle' : b*s ≤ r*t := by dsimp only [g] at hle; omega
    linarith only [hd, hpos, sq_mono (mul_nonneg hb0.le hs0) hle']
  have he0 : 0 ≤ e := by
    by_contra! hneg
    have hsq : (1 : ℤ)^2 ≤ f^2 := sq_mono (by norm_num) (by omega)
    linarith only [hf, hsq, mul_neg_of_pos_of_neg ha0 hneg]
  have hs' : s = r*f+a*g := by
    dsimp only [f,g]
    linear_combination s*hr
  have hc' : c = a+b-e+2*(a*b*e+r*f*g) := by
    have hsq : (r*f+a*g)^2 = a*(a+b-e+2*(a*b*e+r*f*g))-1 := by
      linear_combination f^2*hr+(a*b-1)*hf+a^2*hg
    rw [← hs', hs] at hsq
    apply mul_left_cancel₀ ha0.ne'
    linarith only [hsq]
  rcases eq_or_lt_of_le he0 with he | he
  · have hfone : f = 1 := by
      have hsq : f^2 = 1 := by rw [← he] at hf; simpa using hf
      have : f < 2 := by
        by_contra! h
        linarith only [hsq, sq_mono (show (0 : ℤ) ≤ 2 by norm_num) h]
      omega
    have hgone : g = 1 := by
      have hsq : g^2 = 1 := by rw [← he] at hg; simpa using hg
      have : g < 2 := by
        by_contra! h
        linarith only [hsq, sq_mono (show (0 : ℤ) ≤ 2 by norm_num) h]
      omega
    left
    refine ⟨r,hr0,hr,?_⟩
    rw [hc', ← he, hfone, hgone]
    ring
  · right
    let T := (b-1)*f+r*g
    have hTr : (b-1)*f ≤ T := by
      dsimp only [T]
      linarith only [mul_nonneg hr0 hg0.le]
    have hT0 : 0 < T := lt_of_lt_of_le (mul_pos (by omega) hf0) hTr
    have hTv : T^2-v^2 = e*(a-1) := by
      dsimp only [T]
      linear_combination g^2*hr+(b-1)^2*hf+(a*b-1)*hg - hv - (b-1)*hc'
    have hev : 0 < e*(a-1) := mul_pos he (by omega)
    have hvT : v ≤ T-1 := by
      by_contra! h
      exact (not_le_of_gt (show v^2 < T^2 by linarith only [hTv, hev]))
        (sq_mono hT0.le (by omega))
    have hstep : e*(a-1) ≥ 2*T-1 := by
      have hv2 := sq_mono hv0 hvT
      nlinarith only [hTv, hv2]
    have hlower : (b-1)*f ≤ e*(a-1) := by omega
    have hsq := sq_mono (mul_nonneg (by omega : 0 ≤ b-1) hf0.le) hlower
    rw [mul_pow, mul_pow, hf] at hsq
    have hstrict : e*(a-1)^2 > a*(b-1)^2 := by
      apply (mul_lt_mul_iff_left₀ he).mp
      calc
        a*(b-1)^2*e < (b-1)^2*(a*e+1) := by
          have hpos : 0 < (b-1)^2 := pow_pos (by omega) 2
          have heq : (b-1)^2*(a*e+1) = a*(b-1)^2*e+(b-1)^2 := by ring
          rw [heq]
          exact lt_add_of_pos_right _ hpos
        _ ≤ (a-1)^2 * e^2 := by simpa [mul_comm] using hsq
        _ = e*(a-1)^2*e := by ring
    have hmain : a*b*e ≤ c := by
      have hrfg : 0 ≤ r*f*g := mul_nonneg (mul_nonneg hr0 hf0.le) hg0.le
      have heab : 0 ≤ (a*b-1)*e := mul_nonneg (by omega) he.le
      linarith only [hc', hrfg, heab, ha0, hb0]
    have hasq : 0 < (a-1)^2 := pow_pos (by omega) 2
    have hCube : b^3 < c := by
      apply (mul_lt_mul_iff_left₀ hasq).mp
      calc
        b^3*(a-1)^2 = b*((a-1)*b)^2 := by ring
        _ ≤ b*(a*(b-1))^2 := by
          apply mul_le_mul_of_nonneg_left _ hb0.le
          exact sq_mono (mul_nonneg (by omega) hb0.le) (by linarith only [hab])
        _ = a*b*(a*(b-1)^2) := by ring
        _ < a*b*(e*(a-1)^2) := mul_lt_mul_of_pos_left hstrict (mul_pos ha0 hb0)
        _ = (a*b*e)*(a-1)^2 := by ring
        _ ≤ c*(a-1)^2 := mul_le_mul_of_nonneg_right hmain hasq.le
    exact ⟨r,e,f,g,hr0,he,hf0,hg0,hr,hf,hg,hc',hstrict,hCube⟩

theorem regular_or_cube_gap {a b c : ℤ} (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (hrsq : IsSquare (a*b-1)) (hssq : IsSquare (a*c-1)) (htsq : IsSquare (b*c-1))
    (hvsq : IsSquare (b*c-b-c+a)) :
    (∃ r : ℤ, 0 ≤ r ∧ r ^ 2 = a*b-1 ∧ c = a+b+2*r) ∨ b^3 < c :=
  (regular_or_descent ha hab hbc hrsq hssq htsq hvsq).imp id (fun ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ => h)

theorem regular_conclusion {a b c r : ℤ} (hr : r^2 = a*b-1) (hc : c = a+b+2*r) :
    IsSquare (a*b+a+b-c) ∧ IsSquare (b*c+b+c-a) ∧ IsSquare (c*a+c+a-b) := by
  subst c
  refine ⟨⟨r-1, ?_⟩,⟨b+r+1, ?_⟩,⟨a+r+1, ?_⟩⟩ <;> nlinarith

/-- Regularity on the portion of the range below the cubic gap. -/
def H1 : Prop :=
  ∀ a b c : ℤ, 2 ≤ a → a < b → b < c → c ≤ b^3 →
    IsSquare (a*b-1) → IsSquare (a*c-1) → IsSquare (b*c-1) →
    IsSquare (b*c-b-c+a) →
    ∃ r : ℤ, 0 ≤ r ∧ r^2 = a*b-1 ∧ c = a+b+2*r

theorem H1_verified : H1 := by
  intro a b c ha hab hbc hsmall hr hs ht hv
  exact (regular_or_cube_gap ha hab hbc hr hs ht hv).resolve_right (not_lt_of_ge hsmall)

/-- The arithmetic obstruction for a nonregular triple after descent. -/
def H2 : Prop :=
  ∀ a b r e f g : ℤ, 2 ≤ a → a < b → 0 ≤ r → 0 < e → 0 < f → 0 < g →
    r^2 = a*b-1 → f^2 = a*e+1 → g^2 = b*e+1 →
    a*(b-1)^2 < e*(a-1)^2 →
    ¬ (IsSquare ((r*f+g)^2 - e*(a-1)*(b*(a-1)-1)) ∧
      IsSquare (((b-1)*f+r*g)^2 - e*(a-1)) ∧
      IsSquare ((r*f+(a-1)*g)^2 - e*(b-1)))

private theorem square_coords {a b c r e f g : ℤ}
    (hr : r^2 = a*b-1) (hf : f^2 = a*e+1) (hg : g^2 = b*e+1)
    (hc : c = a+b-e+2*(a*b*e+r*f*g))
    (hu : IsSquare (a*b-a-b+c)) (hv : IsSquare (b*c-b-c+a))
    (hw : IsSquare (c*a-c-a+b)) :
    IsSquare ((r*f+g)^2 - e*(a-1)*(b*(a-1)-1)) ∧
      IsSquare (((b-1)*f+r*g)^2 - e*(a-1)) ∧
      IsSquare ((r*f+(a-1)*g)^2 - e*(b-1)) := by
  have hU : (r*f+g)^2 - e*(a-1)*(b*(a-1)-1) = a*b-a-b+c := by
    linear_combination f^2*hr+(a*b-1)*hf+hg-hc
  have hV : ((b-1)*f+r*g)^2 - e*(a-1) = b*c-b-c+a := by
    linear_combination g^2*hr+(b-1)^2*hf+(a*b-1)*hg-(b-1)*hc
  have hW : (r*f+(a-1)*g)^2 - e*(b-1) = c*a-c-a+b := by
    linear_combination f^2*hr+(a*b-1)*hf+(a-1)^2*hg-(a-1)*hc
  rw [hU,hV,hW]
  exact ⟨hu,hv,hw⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_196609.main := by
  intro h1 h2 a b c ha hab hbc hr ht hs hu hv hw
  have hs' : IsSquare (a*c-1) := by simpa only [mul_comm] using hs
  by_cases hsmall : c ≤ b^3
  · obtain ⟨r,_,hrs,hcs⟩ := h1 a b c ha hab hbc hsmall hr hs' ht hv
    exact regular_conclusion hrs hcs
  · rcases regular_or_descent ha hab hbc hr hs' ht hv with ⟨r,_,hrs,hcs⟩ | hd
    · exact regular_conclusion hrs hcs
    · obtain ⟨r,e,f,g,hr0,he0,hf0,hg0,hrs,hfs,hgs,hc,he_lower,_⟩ := hd
      exact (h2 a b r e f g ha hab hr0 he0 hf0 hg0 hrs hfs hgs he_lower
        (square_coords hrs hfs hgs hc hu hv hw)).elim

end OMA.R_mo_196609_R1
