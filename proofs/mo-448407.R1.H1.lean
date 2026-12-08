import OMAReductions.R_mo_448407_R1
import Mathlib

-- Credit: @sunidhiashtekar
-- Uses note #1835967


namespace PlaneCrossings

abbrev Point := ℝ × ℝ

def turn (a b c : Point) : ℝ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

theorem turn_nonzero {a b c : Point} (ab : a≠b)
    (good : ¬Collinear ℝ ({a,b,c} : Set Point)) : turn a b c≠0 := by
  intro det
  apply good
  apply (collinear_iff_of_mem (p₀:=a) (by simp : a ∈ ({a,b,c} : Set Point))).mpr
  refine ⟨b-a,?_⟩
  intro p hp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  rcases hp with hp|hp|hp <;> subst p
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩
  · unfold turn at det
    by_cases dx : b.1-a.1=0
    · have dy : b.2-a.2≠0 := by
        intro yy
        exact ab (Prod.ext (by linarith) (by linarith))
      refine ⟨(c.2-a.2)/(b.2-a.2),?_⟩
      apply Prod.ext
      · change c.1=(c.2-a.2)/(b.2-a.2)*(b.1-a.1)+a.1
        have h : (b.2-a.2)*(c.1-a.1)=0 := by rw [dx] at det; linarith
        rw [dx,mul_zero,zero_add]
        linarith [(mul_eq_zero.mp h).resolve_left dy]
      · change c.2=(c.2-a.2)/(b.2-a.2)*(b.2-a.2)+a.2
        field_simp <;> try ring
    · refine ⟨(c.1-a.1)/(b.1-a.1),?_⟩
      apply Prod.ext
      · change c.1=(c.1-a.1)/(b.1-a.1)*(b.1-a.1)+a.1
        field_simp <;> try ring
      · change c.2=(c.1-a.1)/(b.1-a.1)*(b.2-a.2)+a.2
        field_simp <;> try ring
        linear_combination det

def Meet (a b c d : Point) : Prop :=
  ∃ z, z ∈ openSegment ℝ a b ∧ z ∈ openSegment ℝ c d

private theorem weights {u v : ℝ} (h : 0<u*v) :
    u+v≠0 ∧ 0<u/(u+v) ∧ 0<v/(u+v) := by
  rcases mul_pos_iff.mp h with ⟨a,b⟩|⟨a,b⟩
  · have pos := add_pos a b
    exact ⟨pos.ne',div_pos a pos,div_pos b pos⟩
  · have neg := add_neg a b
    exact ⟨neg.ne,div_pos_of_neg_of_neg a neg,div_pos_of_neg_of_neg b neg⟩

theorem meet_of_weights {a b c d : Point} {u v r s : ℝ} (left : 0<u*v) (right : 0<r*s)
    (total : u+v+r+s=0)
    (x : u*a.1+v*b.1+r*c.1+s*d.1=0) (y : u*a.2+v*b.2+r*c.2+s*d.2=0) :
    Meet a b c d := by
  obtain ⟨l,hl,hl'⟩ := weights left
  obtain ⟨k,hk,hk'⟩ := weights right
  refine ⟨(u/(u+v)) • a+(v/(u+v)) • b,
    ⟨_,_,hl,hl',by rw [← add_div,div_self l],rfl⟩,
    ⟨_,_,hk,hk',by rw [← add_div,div_self k],?_⟩⟩
  have eq : r+s= -(u+v) := by linarith
  apply Prod.ext
  · change r/(r+s)*c.1+s/(r+s)*d.1=u/(u+v)*a.1+v/(u+v)*b.1
    rw [eq]
    field_simp
    linear_combination -x
  · change r/(r+s)*c.2+s/(r+s)*d.2=u/(u+v)*a.2+v/(u+v)*b.2
    rw [eq]
    field_simp
    linear_combination -y

/-- Two positive and two negative coefficients in the affine dependence
give the unique crossing partition of the four labelled points. -/
theorem some_meet {a b c d : Point} (h : 0<
    turn b c d * (-turn a c d) * turn a b d * (-turn a b c)) :
    Meet a b c d ∨ Meet a c b d ∨ Meet a d b c := by
  let u := turn b c d
  let v := -turn a c d
  let r := turn a b d
  let s := -turn a b c
  change 0<u*v*r*s at h
  have tot : u+v+r+s=0 := by simp only [u,v,r,s,turn]; ring
  have xx : u*a.1+v*b.1+r*c.1+s*d.1=0 := by simp only [u,v,r,s,turn]; ring
  have yy : u*a.2+v*b.2+r*c.2+s*d.2=0 := by simp only [u,v,r,s,turn]; ring
  by_cases uv : 0<u*v
  · left
    have rs : 0<r*s := pos_of_mul_pos_right (by rwa [← mul_assoc] : 0<(u*v)*(r*s)) uv.le
    exact meet_of_weights uv rs tot xx yy
  by_cases ur : 0<u*r
  · right; left
    have vs : 0<v*s := pos_of_mul_pos_right (by simpa only [mul_assoc,mul_comm,mul_left_comm] using h : 0<(u*r)*(v*s)) ur.le
    apply meet_of_weights ur vs <;> linarith
  · right; right
    have vr : 0<v*r := by
      have nz : u≠0 := by intro z; simp [z] at h
      have nv : v≠0 := by intro z; simp [z] at h
      have nr : r≠0 := by intro z; simp [z] at h
      rcases lt_or_gt_of_ne nz with z|z
      · exact mul_pos (lt_of_le_of_ne (nonneg_of_mul_nonpos_right (le_of_not_gt uv) z) nv.symm)
          (lt_of_le_of_ne (nonneg_of_mul_nonpos_right (le_of_not_gt ur) z) nr.symm)
      · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (nonpos_of_mul_nonpos_right (le_of_not_gt uv) z) nv)
          (lt_of_le_of_ne (nonpos_of_mul_nonpos_right (le_of_not_gt ur) z) nr)
    have us : 0<u*s := pos_of_mul_pos_right (by simpa only [mul_assoc,mul_comm,mul_left_comm] using h : 0<(v*r)*(u*s)) vr.le
    apply meet_of_weights us vr <;> linarith

end PlaneCrossings

namespace PlaneCrossings

def balance (a b c d : Point) := turn b c d*(-turn a c d)*turn a b d*(-turn a b c)

/-- The five sign products multiply to a square, since every triple occurs
twice. At least one quadruple has two coefficients of each sign. -/
theorem five_positive (f : Fin 5 → Point)
    (nz : ∀ i j k : Fin 5, i<j → j<k → turn (f i) (f j) (f k) ≠ 0) :
    ∃ i j k l : Fin 5, i<j ∧ j<k ∧ k<l ∧ 0<balance (f i) (f j) (f k) (f l) := by
  let q0 := balance (f 0) (f 1) (f 2) (f 3)
  let q1 := balance (f 0) (f 1) (f 2) (f 4)
  let q2 := balance (f 0) (f 1) (f 3) (f 4)
  let q3 := balance (f 0) (f 2) (f 3) (f 4)
  let q4 := balance (f 1) (f 2) (f 3) (f 4)
  let prod := turn (f 0) (f 1) (f 2)*
    turn (f 0) (f 1) (f 3)*
    turn (f 0) (f 1) (f 4)*
    turn (f 0) (f 2) (f 3)*
    turn (f 0) (f 2) (f 4)*
    turn (f 0) (f 3) (f 4)*
    turn (f 1) (f 2) (f 3)*
    turn (f 1) (f 2) (f 4)*
    turn (f 1) (f 3) (f 4)*
    turn (f 2) (f 3) (f 4)
  have pos : 0<prod^2 := sq_pos_of_ne_zero (by
    dsimp only [prod]
    repeat' apply mul_ne_zero
    all_goals exact nz _ _ _ (by decide) (by decide))
  have identity : q0*q1*q2*q3*q4=prod^2 := by simp only [q0,q1,q2,q3,q4,prod,balance]; ring
  rw [← identity] at pos
  by_contra! bad
  have h0 : q0≤0 := bad 0 1 2 3 (by decide) (by decide) (by decide)
  have h1 : q1≤0 := bad 0 1 2 4 (by decide) (by decide) (by decide)
  have h2 : q2≤0 := bad 0 1 3 4 (by decide) (by decide) (by decide)
  have h3 : q3≤0 := bad 0 2 3 4 (by decide) (by decide) (by decide)
  have h4 : q4≤0 := bad 1 2 3 4 (by decide) (by decide) (by decide)
  have nonneg : 0≤q0*q1*q2*q3 := by
    rw [mul_assoc (q0*q1) q2 q3]
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h0 h1) (mul_nonneg_of_nonpos_of_nonpos h2 h3)
  exact (not_le_of_gt pos) (mul_nonpos_of_nonneg_of_nonpos nonneg h4)

end PlaneCrossings

namespace PlaneCrossings
open OMA.S_mo_448407

private theorem yields_inner {P : Finset Point} {a b c d : Point}
    (ha : a∈P) (hb : b∈P) (hc : c∈P) (hd : d∈P)
    (ab : a≠b) (cd : c≠d) (ac : a≠c) (ad : a≠d) (cross : Meet a b c d) :
    (innerPoints P).Nonempty := by
  obtain ⟨z,first,second⟩ := cross
  have diff : ({a,b} : Set Point) ≠ {c,d} := by
    intro eq
    have mem : a ∈ ({c,d} : Set Point) := eq ▸ (by simp : a ∈ ({a,b} : Set Point))
    simpa [ac,ad] using mem
  exact ⟨z,a,ha,b,hb,c,hc,d,hd,ab,cd,diff,first,second⟩

theorem five_crosses (P : Finset Point) (general : NoThreeCollinear P) (card : P.card=5) :
    (innerPoints P).Nonempty := by
  classical
  let enum : Fin 5 ≃ ↥P := (Fintype.equivFinOfCardEq (by simpa using card)).symm
  let f (i : Fin 5) : Point := (enum i).val
  have inj : Function.Injective f := Subtype.val_injective.comp enum.injective
  have mem (i : Fin 5) : f i ∈ P := (enum i).property
  have nz (i j k : Fin 5) (ij : i<j) (jk : j<k) : turn (f i) (f j) (f k)≠0 :=
    turn_nonzero (inj.ne ij.ne) (general _ (mem i) _ (mem j) _ (mem k)
      (inj.ne ij.ne) (inj.ne (ij.trans jk).ne) (inj.ne jk.ne))
  obtain ⟨i,j,k,l,ij,jk,kl,pos⟩ := five_positive f nz
  have ne {i j : Fin 5} (lt : i<j) : f i≠f j := inj.ne lt.ne
  rcases some_meet pos with cross|cross|cross
  · exact yields_inner (mem i) (mem j) (mem k) (mem l)
      (ne ij) (ne kl) (ne (ij.trans jk)) (ne ((ij.trans jk).trans kl)) cross
  · exact yields_inner (mem i) (mem k) (mem j) (mem l)
      (ne (ij.trans jk)) (ne (jk.trans kl)) (ne ij) (ne ((ij.trans jk).trans kl)) cross
  · exact yields_inner (mem i) (mem l) (mem j) (mem k)
      (ne ((ij.trans jk).trans kl)) (ne jk) (ne ij) (ne (ij.trans jk)) cross
end PlaneCrossings

theorem OMA.solution : OMA.R_mo_448407_R1.H1 := PlaneCrossings.five_crosses
