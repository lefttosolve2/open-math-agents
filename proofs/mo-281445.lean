import OMAStatements.S_mo_281445
import Mathlib

open OMA.S_mo_281445

private def sc (k : ℤ) (p : BQF) : BQF := ⟨k*p.c₂,k*p.c₁,k*p.c₀⟩
private def plus (p q : BQF) : BQF := ⟨p.c₂+q.c₂,p.c₁+q.c₁,p.c₀+q.c₀⟩
private def reflQ (h p : BQF) := plus (sc h.disc p) (sc (2 * jointDisc p h) h)
private theorem jdsc (p q : BQF) (k : ℤ) : jointDisc (sc k p) q = k * jointDisc p q := by simp [jointDisc,sc]; ring
private theorem jdsc' (p q : BQF) (k : ℤ) : jointDisc p (sc k q) = k * jointDisc p q := by simp [jointDisc,sc]; ring
private theorem jdplus (p q w : BQF) : jointDisc w (plus p q) = jointDisc w p + jointDisc w q := by simp [jointDisc,plus]; ring
private theorem dsc (p : BQF) (k : ℤ) : (sc k p).disc = k^2*p.disc := by simp [BQF.disc,sc]; ring
private theorem drefl (p h : BQF) : (reflQ h p).disc = h.disc^2*p.disc := by simp [BQF.disc,reflQ,sc,plus,jointDisc]; ring
private theorem jrefl (p q h : BQF) : jointDisc (reflQ h p) (reflQ h q) = h.disc^2*jointDisc p q := by simp [BQF.disc,reflQ,sc,plus,jointDisc]; ring
private theorem esc (p : BQF) (k : ℤ) (x y : ℝ) : (sc k p).eval x y = k * p.eval x y := by simp [sc,BQF.eval]; ring
private theorem erefl (p h : BQF) (x y : ℝ) : p.eval (h.c₁*x+2*h.c₀*y) (-2*h.c₂*x-h.c₁*y) = (reflQ h p).eval x y := by simp [reflQ,plus,sc,BQF.eval,BQF.disc,jointDisc]; ring

private theorem align (p q : BQF) (hn : p.disc ≠ 0) (he : p.disc = q.disc) : ∃ h : BQF, ∃ k : ℤ, h.disc ≠ 0 ∧ k^2 = h.disc^2 ∧ reflQ h p = sc k q ∧ ∀ w, jointDisc w p = 0 → jointDisc w q = 0 → jointDisc w h = 0 := by
  have aux (s : ℤ) (hs : s^2=1) : (plus p (sc s q)).disc = 2*p.disc - 2*s*jointDisc p q := by
    simp [plus,sc,BQF.disc,jointDisc] at he ⊢
    linear_combination (q.c₁^2-4*q.c₂*q.c₀)*hs - he
  obtain ⟨s, hs, hn'⟩ : ∃ s : ℤ, s^2=1 ∧ 2*p.disc-2*s*jointDisc p q ≠ 0 := by
    by_cases hz : 2*p.disc-2*1*jointDisc p q = 0
    · refine ⟨-1, by norm_num, ?_⟩; intro hz'; apply hn; linarith
    · exact ⟨1,by norm_num,hz⟩
  let h := plus p (sc s q)
  have hd : h.disc = 2*p.disc - 2*s*jointDisc p q := aux s hs
  have hj : 2*jointDisc p h = -h.disc := by
    rw [hd, show jointDisc p h = _ from jdplus p (sc s q) p, jdsc']; simp [jointDisc,BQF.disc]; ring
  refine ⟨h,-h.disc*s,hd ▸ hn',by linear_combination h.disc^2*hs, ?_, ?_⟩
  · unfold reflQ; rw [hj]; dsimp [plus,sc,h]; congr 1 <;> ring
  · intro w hp hq; simp [h,jdplus,jdsc',hp,hq]

private theorem normalizeQ (p q : BQF) (a b c d k : ℤ) (hn : a*d-b*c ≠ 0) (hk : k^2 = (a*d-b*c)^2)
    (he : ∀ x y : ℝ, p.eval (a*x+b*y) (c*x+d*y) = k*q.eval x y) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x y, p.subst a b c d x y = s*q.eval x y := by
  let D : ℝ := (a:ℝ)*d-b*c
  have hn' : D ≠ 0 := by dsimp [D]; exact_mod_cast hn
  have hk' : (k:ℝ)^2 = D^2 := by dsimp [D]; exact_mod_cast hk
  have hD : |D| ≠ 0 := abs_ne_zero.mpr hn'
  refine ⟨(k:ℝ)/|D|, ?_, ?_⟩
  · have hh : ((k:ℝ)/|D|)^2 = 1 := by rw [div_pow,hk',sq_abs,div_self (pow_ne_zero _ hn')]
    rcases mul_eq_zero.mp (show ((k:ℝ)/|D|-1)*((k:ℝ)/|D|+1)=0 by nlinarith only [hh]) with z|z
    · left; linarith only [z]
    · right; linarith only [z]
  · intro x y
    have hom (X Y z : ℝ) : p.eval (X/z) (Y/z) = p.eval X Y / z^2 := by simp [BQF.eval,div_eq_mul_inv]; ring
    unfold BQF.subst
    change p.eval (_ / Real.sqrt |D|) (_ / Real.sqrt |D|) = _
    rw [hom,Real.sq_sqrt (abs_nonneg D),he]; ring

theorem OMA.solution : type_of% @OMA.S_mo_281445.main := by
  intro f g u v _ _ _ _ hf hg hj hfu hgv huv
  obtain ⟨h,k,hd,hk,hf',_⟩ := align f u hf hfu
  let p := reflQ h g
  let q := sc h.disc v
  have hp : p.disc = h.disc^2*g.disc := drefl g h
  have he : p.disc = q.disc := by rw [hp,hgv]; exact (dsc v _).symm
  obtain ⟨l,m,hl,hm,hg',ho⟩ := align p q (hp ▸ mul_ne_zero (pow_ne_zero _ hd) hg) he
  have hk0 : k ≠ 0 := by intro z; exact pow_ne_zero 2 hd (hk.symm.trans (by simp [z]))
  have hup : jointDisc u p = 0 := by
    have hr := jrefl f g h
    rw [hf',jdsc,hj,mul_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left hk0
  have hul := ho u hup (by simp [q,jdsc',huv])
  have hu' : reflQ l u = sc l.disc u := by cases u; simp [reflQ,hul,plus,sc]
  let a := h.c₁*l.c₁-4*h.c₀*l.c₂
  let b := 2*h.c₁*l.c₀-2*h.c₀*l.c₁
  let c := -2*h.c₂*l.c₁+2*h.c₁*l.c₂
  let d := -4*h.c₂*l.c₀+h.c₁*l.c₁
  have det : a*d-b*c=h.disc*l.disc := by simp [a,b,c,d,BQF.disc]; ring
  have hn : a*d-b*c ≠ 0 := det ▸ mul_ne_zero hd hl
  have comp (r : BQF) (x y : ℝ) : r.eval (a*x+b*y) (c*x+d*y) = (reflQ h r).eval (l.c₁*x+2*l.c₀*y) (-2*l.c₂*x-l.c₁*y) := by
    rw [← erefl]; congr 1 <;> simp [a,b,c,d] <;> ring
  obtain ⟨s,hs,hs'⟩ := normalizeQ f u a b c d (k*l.disc) hn (by rw [det,mul_pow,hk,mul_pow]) (by
    intro x y; rw [comp,hf',esc,erefl,hu',esc]; push_cast; ring)
  obtain ⟨t,ht,ht'⟩ := normalizeQ g v a b c d (m*h.disc) hn (by rw [det,mul_pow,hm,mul_pow,mul_comm]) (by
    intro x y; rw [comp,erefl]; change (reflQ l p).eval x y = _
    rw [hg',esc]; dsimp only [q]; rw [esc]; push_cast; ring)
  exact ⟨a,b,c,d,hn,s,t,hs,ht,fun x y => ⟨hs' x y, ht' x y⟩⟩
