import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R2
import Mathlib

/-
# Escape from the outer unit classes for A287616

Credit: @czm111111
Source: https://arxiv.org/abs/2606.26035 (form and planar moves)
Parent: https://lefttosolve.com/p/OeisA287616.conjecture.R1.H2.R1.H2

The argument uses the three two-coordinate changes of variables of
Cao, Guo, Qiu, Feng and Gao, with signs chosen after normalizing modulo 4.
It does not assume a uniform bound on the number of moves.

Suppose no primitive odd representation has exactly one outer coordinate
divisible by 3. Both must then be units. In each of the two sign
patterns modulo 3, the first reflection and one of two versions of the
second reflection then preserve the same normalized set. Their two
products are inverse rotations. The sums of the two images off the axis
have scalar factors -11/6 and -7/6, respectively. Infinite divisibility
rules out every point except the two axes themselves.
-/

namespace OddEscape

/-- Work with signed coordinates so that no sign choice is implicit. -/
structure Rep (n : ℕ) (x y z : ℤ) : Prop where
  value : 15*x^2 + 5*y^2 + 3*z^2 = 120*(n : ℤ) + 23
  ox : x%2 = 1
  oy : y%2 = 1
  oz : z%2 = 1
  prim : ∀ d : ℤ, d ∣ x → d ∣ y → d ∣ z → d ∣ 1

variable {n : ℕ} {x y z : ℤ}

lemma Rep.unitY (h : Rep n x y z) : ¬ 3 ∣ y := by
  rintro ⟨t,rfl⟩
  have he := h.value
  rw [show (3*t)^2 = 9*t^2 by ring] at he
  omega

lemma Rep.unitZ (h : Rep n x y z) : ¬ 5 ∣ z := by
  rintro ⟨t,rfl⟩
  have he := h.value
  rw [show (5*t)^2 = 25*t^2 by ring] at he
  omega

lemma Rep.signs (h : Rep n x y z) {a c : ℤ}
    (ha : a = x ∨ a = -x) (hc : c = z ∨ c = -z) : Rep n a y c := by
  have ox := h.ox
  have oz := h.oz
  refine ⟨?_,by omega,h.oy,by omega,?_⟩
  · rcases ha with rfl|rfl <;> rcases hc with rfl|rfl <;>
      simpa only [neg_sq] using h.value
  · intro d da dy dc
    refine h.prim d ?_ dy ?_
    · rcases ha with rfl|rfl <;> simpa using da
    · rcases hc with rfl|rfl <;> simpa using dc

/-- A common divisor of an integral image divides its norm. Since the
norm is minus one modulo 12, denominators dividing 12 can be cancelled. -/
lemma Rep.transfer (h : Rep n x y z) {a b c : ℤ}
    (val : 15*a^2 + 5*b^2 + 3*c^2 = 120*(n : ℤ) + 23)
    (oa : a%2 = 1) (ob : b%2 = 1) (oc : c%2 = 1)
    (back : ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c →
      d ∣ 12*x ∧ d ∣ 12*y ∧ d ∣ 12*z) : Rep n a b c := by
  refine ⟨val,oa,ob,oc,?_⟩
  intro d da db dc
  have dn : d ∣ 120*(n : ℤ) + 23 := by
    rw [← val]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_pow da (by decide : 2 ≠ 0)) _)
      (dvd_mul_of_dvd_right (dvd_pow db (by decide : 2 ≠ 0)) _))
      (dvd_mul_of_dvd_right (dvd_pow dc (by decide : 2 ≠ 0)) _)
  have cancel (t : ℤ) (ht : d ∣ 12*t) : d ∣ t := by
    have r := dvd_sub (dvd_mul_of_dvd_right ht (10*(n : ℤ)+2))
      (dvd_mul_of_dvd_left dn t)
    rw [show (10*(n : ℤ)+2)*(12*t) - (120*(n : ℤ)+23)*t = t by ring] at r
    exact r
  obtain ⟨dx,dy,dz⟩ := back d da db dc
  exact h.prim d (cancel _ dx) (cancel _ dy) (cancel _ dz)

/-- Reflect the first pair in the line x = y. -/
lemma uv (h : Rep n x y z) (e : x%4 = y%4) :
    ∃ a b : ℤ, 2*a = x+y ∧ 2*b = 3*x-y ∧ Rep n a b z := by
  have hx := h.ox
  obtain ⟨a,ha⟩ : 2 ∣ x+y := by omega
  obtain ⟨b,hb⟩ : 2 ∣ 3*x-y := by omega
  refine ⟨a,b,ha.symm,hb.symm,h.transfer ?_ (by omega) (by omega) h.oz ?_⟩
  · have ea : (x+y)^2 = (2*a)^2 := congrArg (· ^ 2) ha
    have eb : (3*x-y)^2 = (2*b)^2 := congrArg (· ^ 2) hb
    apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    linear_combination 4*h.value - 15*ea - 5*eb
  · rintro d ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
    rw [hi] at ha
    rw [hj] at hb
    refine ⟨⟨6*i+6*j,?_⟩,⟨18*i-6*j,?_⟩,⟨12*k,?_⟩⟩
    · linear_combination 3*ha + 3*hb
    · linear_combination 9*ha - 3*hb
    · rw [hk]; ring

/-- The first and third coordinates, reflected in x = z. -/
lemma uw (h : Rep n x y z) (e : x%3 = z%3) :
    ∃ a c : ℤ, 3*a = 2*x+z ∧ 3*c = 5*x-2*z ∧ Rep n a y c := by
  have hx := h.ox
  have hz := h.oz
  obtain ⟨a,ha⟩ : 3 ∣ 2*x+z := by omega
  obtain ⟨c,hc⟩ : 3 ∣ 5*x-2*z := by omega
  refine ⟨a,c,ha.symm,hc.symm,h.transfer ?_ (by omega) h.oy (by omega) ?_⟩
  · have ea : (2*x+z)^2 = (3*a)^2 := congrArg (· ^ 2) ha
    have ec : (5*x-2*z)^2 = (3*c)^2 := congrArg (· ^ 2) hc
    apply mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by decide)
    linear_combination 9*h.value - 15*ea - 3*ec
  · rintro d ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
    rw [hi] at ha
    rw [hk] at hc
    refine ⟨⟨8*i+4*k,?_⟩,⟨12*j,?_⟩,⟨20*i-8*k,?_⟩⟩
    · apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
      linear_combination 8*ha + 4*hc
    · rw [hj]; ring
    · apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
      linear_combination 20*ha - 8*hc

/-- A reflected pair of odd coordinates remains odd when y = z modulo 8. -/
lemma vw (h : Rep n x y z) (e : y%8 = z%8) :
    ∃ b c : ℤ, 4*b = y+3*z ∧ 4*c = 5*y-z ∧ Rep n x b c := by
  have hy := h.oy
  obtain ⟨b,hb⟩ : 4 ∣ y+3*z := by omega
  obtain ⟨c,hc⟩ : 4 ∣ 5*y-z := by omega
  refine ⟨b,c,hb.symm,hc.symm,h.transfer ?_ h.ox (by omega) (by omega) ?_⟩
  · have eb : (y+3*z)^2 = (4*b)^2 := congrArg (· ^ 2) hb
    have ec : (5*y-z)^2 = (4*c)^2 := congrArg (· ^ 2) hc
    apply mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide)
    linear_combination 16*h.value - 5*eb - 3*ec
  · rintro d ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
    rw [hj] at hb
    rw [hk] at hc
    refine ⟨⟨12*i,?_⟩,⟨3*j+9*k,?_⟩,⟨15*j-3*k,?_⟩⟩
    · rw [hi]; ring
    · apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination 3*hb + 9*hc
    · apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination 15*hb - 3*hc

/-- The negation of the desired escape on the whole odd level set. -/
def Locked (n : ℕ) : Prop :=
  ∀ a b c : ℤ, Rep n a b c → (3 ∣ a ↔ 3 ∣ c)

lemma units (L : Locked n) (h : Rep n x y z) : ¬ 3 ∣ x ∧ ¬ 3 ∣ z := by
  have eq := L x y z h
  have hx := h.ox
  have hy := h.oy
  have y3 := h.unitY
  suffices ¬ 3 ∣ x by omega
  intro dx
  obtain ⟨t,ht,ht4⟩ : ∃ t : ℤ, (t = x ∨ t = -x) ∧ t%4 = y%4 := by
    by_cases e : x%4 = y%4
    · exact ⟨x,Or.inl rfl,e⟩
    · exact ⟨-x,Or.inr rfl,by omega⟩
  obtain ⟨a,b,ea,_,r⟩ := uv (h.signs ht (Or.inl rfl)) ht4
  have da := (L a b z r).mpr (eq.mp dx)
  omega

/-- Match the signs modulo 4. The first two coordinates must now
agree modulo 3, or their half-sum would be divisible by 3. -/
lemma aligned (L : Locked n) (h : Rep n x y z) (xy : x%4 = y%4) :
    x%3 = y%3 := by
  obtain ⟨a,b,ea,_,r⟩ := uv h xy
  have hx := (units L h).1
  have ha := (units L r).1
  have hy := h.unitY
  omega

structure Cell (n : ℕ) (s x y z : ℤ) : Prop where
  rep : Rep n x y z
  xy : x%4 = y%4
  zy : z%4 = y%4
  same : (s*z)%3 = x%3

/-- The sign used in the outer reflection is determined by the
two outer classes modulo 3. It fixes the line (1,1,1) or (1,1,5). -/
lemma outer {s : ℤ} (hs : s = 1 ∨ s = -1) (p : Cell n s x y z) :
    ∃ a c : ℤ, 3*a = 2*s*x+z ∧ 3*c = 5*x-2*s*z ∧ Cell n s a y c := by
  obtain ⟨h,xy,zy,hm⟩ := p
  have hy := h.oy
  rcases hs with rfl|rfl
  · simp only [one_mul] at hm
    obtain ⟨a,c,e,f,r⟩ := uw h hm.symm
    refine ⟨a,c,by omega,by omega,r,by omega,by omega,?_⟩
    simp only [one_mul]
    omega
  · simp only [neg_one_mul] at hm
    obtain ⟨a,c,e,f,r⟩ := uw (h.signs (Or.inl rfl) (Or.inr rfl)) hm.symm
    refine ⟨-a,c,by omega,by omega,r.signs (Or.inr rfl) (Or.inl rfl),by omega,by omega,?_⟩
    simp only [neg_one_mul]
    omega

/-- In the negative cell, equality of the last two residues modulo
8 would allow a reflection putting the third coordinate in 3ℤ. -/
lemma apart (L : Locked n) (p : Cell n (-1) x y z) : z%8 ≠ y%8 := by
  obtain ⟨h,xy,_,hm⟩ := p
  simp only [neg_one_mul] at hm
  have e := aligned L h xy
  intro hz
  obtain ⟨b,c,_,ec,r⟩ := vw h hz.symm
  have hc := (units L r).2
  omega

lemma negative (L : Locked n) (p : Cell n (-1) x y z) : x%8 = y%8 := by
  obtain ⟨a,c,_,f,q⟩ := outer (Or.inr rfl) p
  have ne := apart L q
  have ox := p.rep.ox
  have xy := p.xy
  have zy := p.zy
  omega

/-- Failure of the stronger congruence in the positive cell would
take it into the negative cell after changing the sign of z. -/
lemma eight {s : ℤ} (L : Locked n) (hs : s = 1 ∨ s = -1)
    (p : Cell n s x y z) : x%8 = y%8 := by
  rcases hs with rfl|rfl
  · obtain ⟨h,xy,zy,hm⟩ := p
    simp only [one_mul] at hm
    have hx := h.ox
    have e := aligned L h xy
    obtain ⟨a,b,ea,eb,r⟩ := uv h xy
    by_contra hne
    have q : Cell n (-1) a b (-z) := by
      refine ⟨r.signs (Or.inl rfl) (Or.inr rfl),by omega,by omega,?_⟩
      simp only [neg_one_mul,neg_neg]
      omega
    have := negative L q
    omega
  · exact negative L p

lemma inner {s : ℤ} (L : Locked n) (hs : s = 1 ∨ s = -1)
    (p : Cell n s x y z) :
    ∃ a b : ℤ, 2*a = x+y ∧ 2*b = 3*x-y ∧ Cell n s a b z := by
  obtain ⟨a,b,ea,eb,r⟩ := uv p.rep p.xy
  have e := aligned L p.rep p.xy
  have e8 := eight L hs p
  have h := p.same
  have zy := p.zy
  exact ⟨a,b,ea,eb,r,by omega,by omega,by omega⟩

/-- Compose the reflections in both orders. On the difference of
the first two coordinates, the sum of the rotations has trace
-(9+2s)/6. The resulting integral identity gains a factor of two. -/
lemma two_powers {s : ℤ} (L : Locked n) (hs : s = 1 ∨ s = -1)
    (k : ℕ) : ∀ a b c : ℤ, Cell n s a b c → (2 : ℤ)^k ∣ a-b := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro a b c p
    obtain ⟨i,j,hi,hj,q⟩ := outer hs p
    obtain ⟨u,v,hu,hv,r⟩ := inner L hs q
    obtain ⟨l,m,hl,hm,t⟩ := inner L hs p
    obtain ⟨g,h,hg,hh,w⟩ := outer hs t
    have eq : a-b = 2*((5+s)*(a-b)+3*((u-v)+(g-m))) := by
      rcases hs with rfl|rfl <;> omega
    rw [pow_succ',eq]
    apply mul_dvd_mul_left
    exact dvd_add (dvd_mul_of_dvd_right (ih a b c p) _)
      (dvd_mul_of_dvd_right (dvd_add (ih u v j r) (ih g m h w)) _)

lemma equal {s : ℤ} (L : Locked n) (hs : s = 1 ∨ s = -1)
    (p : Cell n s x y z) : x = y := by
  by_contra h
  have bound := Int.natAbs_le_of_dvd_ne_zero
    (two_powers L hs (x-y).natAbs x y z p) (sub_ne_zero.mpr h)
  rw [Int.natAbs_pow] at bound
  exact Nat.lt_two_pow_self.not_ge bound

/-- The second axis has last coordinate divisible by 5. On the
first axis, primitivity forces the norm to be exactly 23. -/
lemma impossible {s : ℤ} (hn : 0 < n) (L : Locked n) (hs : s = 1 ∨ s = -1)
    (p : Cell n s x y z) : False := by
  have ex := equal L hs p
  obtain ⟨a,c,ha,_,q⟩ := outer hs p
  have ea := equal L hs q
  rcases hs with rfl|rfl
  · have ez : z = x := by omega
    have d := p.rep.prim x dvd_rfl (by rw [← ex]) (by rw [ez])
    have sq : x^2 = 1 := by
      have le := Int.natAbs_le_of_dvd_ne_zero d (by decide)
      have hx := p.rep.ox
      rcases (show x = 1 ∨ x = -1 by omega) with rfl|rfl <;> decide
    have v := p.rep.value
    rw [← ex,ez,sq] at v
    omega
  · exact p.rep.unitZ ⟨x,by omega⟩

lemma unlock (hn : 0 < n) (h : Rep n x y z) : ¬ Locked n := by
  intro L
  have hx := h.ox
  have hy := h.oy
  have hz := h.oz
  obtain ⟨a,ha,ea⟩ : ∃ a : ℤ, (a = x ∨ a = -x) ∧ a%4 = y%4 := by
    by_cases e : x%4 = y%4
    · exact ⟨x,Or.inl rfl,e⟩
    · exact ⟨-x,Or.inr rfl,by omega⟩
  obtain ⟨c,hc,ec⟩ : ∃ c : ℤ, (c = z ∨ c = -z) ∧ c%4 = y%4 := by
    by_cases e : z%4 = y%4
    · exact ⟨z,Or.inl rfl,e⟩
    · exact ⟨-z,Or.inr rfl,by omega⟩
  have r := h.signs ha hc
  obtain ⟨na,nc⟩ := units L r
  by_cases e : c%3 = a%3
  · exact impossible hn L (Or.inl rfl) (show Cell n 1 a y c from ⟨r,ea,ec,by omega⟩)
  · refine impossible hn L (s := -1) (Or.inr rfl) (x := a) (y := y) (z := c) ⟨r,ea,ec,?_⟩
    simp only [neg_one_mul]
    change -c ≡ a [ZMOD 3]
    rw [Int.modEq_iff_dvd]
    refine ⟨a/3 + c/3 + 1,?_⟩
    rcases (show a%3 = 1 ∨ a%3 = 2 by omega) with ha3|ha3 <;> omega

lemma escape (n u v w : ℕ) (hn : 0 < n)
    (hq : 15*u^2 + 5*v^2 + 3*w^2 = 120*n + 23)
    (hp : u.gcd (v.gcd w) = 1) (hu : u%2 = 1) (hv : v%2 = 1) (hw : w%2 = 1) :
    ∃ a b c : ℕ, 15*a^2 + 5*b^2 + 3*c^2 = 120*n + 23 ∧
      a.gcd (b.gcd c) = 1 ∧ a%2 = 1 ∧ b%2 = 1 ∧ c%2 = 1 ∧
      ((3 ∣ a ∧ ¬ 3 ∣ c) ∨ (¬ 3 ∣ a ∧ 3 ∣ c)) := by
  have p : Rep n u v w := by
    refine ⟨by exact_mod_cast hq,by omega,by omega,by omega,?_⟩
    intro d da db dc
    have du : d.natAbs ∣ u := by simpa using Int.natAbs_dvd_natAbs.mpr da
    have dv : d.natAbs ∣ v := by simpa using Int.natAbs_dvd_natAbs.mpr db
    have dw : d.natAbs ∣ w := by simpa using Int.natAbs_dvd_natAbs.mpr dc
    have dg := Nat.dvd_gcd du (Nat.dvd_gcd dv dw)
    rw [hp] at dg
    exact Int.natAbs_dvd_natAbs.mp dg
  have bad := unlock hn p
  unfold Locked at bad
  push Not at bad
  obtain ⟨x,y,z,h,e⟩ := bad
  refine ⟨x.natAbs,y.natAbs,z.natAbs,?_,?_,?_,?_,?_,?_⟩
  · have hv := h.value
    rw [← Int.natAbs_sq x, ← Int.natAbs_sq y, ← Int.natAbs_sq z] at hv
    exact_mod_cast hv
  · let d := x.natAbs.gcd (y.natAbs.gcd z.natAbs)
    have dx : d ∣ x.natAbs := Nat.gcd_dvd_left _ _
    have dyz : d ∣ y.natAbs.gcd z.natAbs := Nat.gcd_dvd_right _ _
    have dy := dyz.trans (Nat.gcd_dvd_left _ _)
    have dz := dyz.trans (Nat.gcd_dvd_right _ _)
    have hd := h.prim d (Int.ofNat_dvd_left.mpr dx) (Int.ofNat_dvd_left.mpr dy)
      (Int.ofNat_dvd_left.mpr dz)
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd_left.mp hd)
  · rw [Int.natAbs_emod_two,h.ox]; decide
  · rw [Int.natAbs_emod_two,h.oy]; decide
  · rw [Int.natAbs_emod_two,h.oz]; decide
  · have dx : 3 ∣ x.natAbs ↔ 3 ∣ x := Int.ofNat_dvd_left.symm
    have dz : 3 ∣ z.natAbs ↔ 3 ∣ z := Int.ofNat_dvd_left.symm
    omega

end OddEscape

theorem OMA.solution : OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R2.H1 :=
  OddEscape.escape
