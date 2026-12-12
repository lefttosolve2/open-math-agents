import OMAStatements.S_oeis_a399145

namespace OMA.S_oeis_a399145
abbrev Edge := ℕ × ℕ

/-- Vertices indexed in counterclockwise order on the common root-of-unity grid. -/


def inside (e : Edge) (u : ℕ) : Bool := decide (min e.1 e.2 < u ∧ u < max e.1 e.2)

def distinctEnds (e f : Edge) : Bool :=
  e.1 != f.1 && e.1 != f.2 && e.2 != f.1 && e.2 != f.2

def cross (e f : Edge) : Bool :=
  distinctEnds e f && (inside e f.1 != inside e f.2)

def endpoints (e f g : Edge) : List ℕ := [e.1,e.2,f.1,f.2,g.1,g.2]

def mixed (e f g : Edge) : Prop := cross e f ≠ cross f g ∨ cross f g ≠ cross g e

def coefT {R : Type*} [CommRing R] (z : R) (e : Edge) : R := z^(e.1+e.2)
def coefS {R : Type*} [CommRing R] (z : R) (e : Edge) : R := z^e.1+z^e.2

def chordDet {R : Type*} [CommRing R] (z : R) (e f g : Edge) : R :=
  (coefT z e-coefT z g)*(coefS z f-coefS z g) -
  (coefT z f-coefT z g)*(coefS z e-coefS z g)

def isProper (L : ℕ) (e : Edge) (p : ℂ) : Prop :=
  p ∈ openSegment ℝ ((root L)^e.1) ((root L)^e.2)

def twist (L h : ℕ) (e : Edge) : Edge := (h*e.1%L,h*e.2%L)

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145
open Complex
open scoped ComplexConjugate

lemma unit_root (L i : ℕ) : (root L)^i * conj ((root L)^i) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]
  have h : ‖root L‖ = 1 := by
    unfold root
    rw [Complex.norm_exp]
    simp [Complex.div_re,Complex.mul_re]
  simp [h]

lemma proper_line (L : ℕ) (e : Edge) (p : ℂ) (he : isProper L e p) :
    p + coefT (root L) e * conj p = coefS (root L) e := by
  obtain ⟨a,b,_,_,hab,hp⟩ := he
  subst p
  let u := root L ^ e.1
  let v := root L ^ e.2
  change a • u + b • v + (root L)^(e.1+e.2)*conj (a • u + b • v) = u+v
  rw [pow_add]
  change a • u + b • v + u*v*conj (a • u + b • v) = u+v
  simp only [Complex.real_smul,map_add,map_mul,Complex.conj_ofReal]
  have hu : u*conj u = 1 := unit_root L _
  have hv : v*conj v = 1 := unit_root L _
  have hs : (a:ℂ)+b=1 := by exact_mod_cast hab
  linear_combination (a:ℂ)*v*hu + (b:ℂ)*u*hv + (u+v)*hs

theorem proper_det_zero (L : ℕ) (_hL : 0 < L) (e f g : Edge) (p : ℂ)
    (he : isProper L e p) (hf : isProper L f p) (hg : isProper L g p) :
    chordDet (root L) e f g = 0 := by
  unfold chordDet
  rw [← proper_line L e p he,← proper_line L f p hf,← proper_line L g p hg]
  ring

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145
open Complex
open scoped ComplexConjugate

noncomputable def ang (L i : ℕ) : ℝ := Real.pi*(i:ℝ)/L
noncomputable def phase (a : ℝ) : ℂ := Complex.exp ((a:ℂ)*I)
lemma phase_ne (a : ℝ) : phase a ≠ 0 := Complex.exp_ne_zero _
lemma phase_add (a b : ℝ) : phase a * phase b = phase (a+b) := by
  simp [phase,add_mul,exp_add]
lemma root_phase (L i : ℕ) : root L^i = phase (2*ang L i) := by
  unfold root phase ang
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring
lemma root_phase_sq (L i : ℕ) : root L^i = (phase (ang L i))^2 := by
  rw [root_phase, sq, phase_add]; ring_nf
lemma phase_diff (x y : ℝ) : phase (2*x) - phase (2*y) =
    (2*I*(Real.sin (x-y):ℂ)) * (phase x*phase y) := by
  have h (z : ℝ) : 2*I*(Real.sin z:ℂ) = phase z - phase (-z) := by
    rw [Complex.ofReal_sin, Complex.sin]
    simp only [phase,ofReal_neg]
    ring_nf
    simp [Complex.I_sq]
  rw [h, sub_mul,phase_add,phase_add,phase_add]
  congr 2 <;> ring
lemma root_diff (L i j : ℕ) : root L^i - root L^j =
    (2*I*(Real.sin (ang L i-ang L j):ℂ))*(phase (ang L i)*phase (ang L j)) := by
  rw [root_phase,root_phase,phase_diff]

noncomputable def testSide (L : ℕ) (e : Edge) (i : ℕ) : ℝ :=
  Real.sin (ang L i - ang L e.1) * Real.sin (ang L i-ang L e.2)
noncomputable def midPhase (L : ℕ) (e : Edge) := phase (ang L e.1)*phase (ang L e.2)
lemma mid_ne (L : ℕ) (e : Edge) : midPhase L e ≠ 0 := mul_ne_zero (phase_ne _) (phase_ne _)

lemma chord_quad (L : ℕ) (e : Edge) (i : ℕ) :
    (root L^i-root L^e.1)*(root L^i-root L^e.2) =
    -4 * (testSide L e i : ℂ) * root L^i * midPhase L e := by
  rw [root_diff,root_diff,root_phase_sq L i]
  simp only [testSide, ofReal_mul,midPhase]
  ring_nf
  simp [Complex.I_sq]

lemma side_sign (L : ℕ) (e : Edge) (i : ℕ) (ha : e.1 < L) (hb : e.2 < L)
    (hi : i<L) (h₁ : i≠e.1) (h₂ : i≠e.2) :
    (testSide L e i < 0 ↔ inside e i = true) ∧ (0 < testSide L e i ↔ inside e i = false) := by
  have lp : (0:ℝ) < L := by exact_mod_cast (show 0<L by omega)
  have bounds (j : ℕ) (hj : j<L) : 0 ≤ ang L j ∧ ang L j < Real.pi := by
    unfold ang
    constructor
    · positivity
    · apply (div_lt_iff₀ lp).2
      gcongr
  have lt (a b : ℕ) (hab : a<b) : ang L a < ang L b := by
    unfold ang; gcongr
  have pos (a b : ℕ) (h : a<b) (hb : b<L) : 0 < Real.sin (ang L b-ang L a) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (lt a b h))
      (by linarith [(bounds a (by omega)).1,(bounds b hb).2])
  have neg (a b : ℕ) (h : a<b) (hb : b<L) : Real.sin (ang L a-ang L b) < 0 := by
    simpa [←Real.sin_neg,neg_sub] using neg_neg_of_pos (pos a b h hb)
  rcases lt_or_gt_of_ne h₁ with a|a <;> rcases lt_or_gt_of_ne h₂ with b|b
  all_goals
    unfold testSide inside
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  · have z := mul_pos_of_neg_of_neg (neg _ _ a ha) (neg _ _ b hb)
    have insideCase : ¬ (min e.1 e.2 < i ∧ i < max e.1 e.2) := by omega
    simp only [insideCase,z,not_lt_of_ge z.le,not_false_eq_true,iff_self,and_self]
  · have z := mul_neg_of_neg_of_pos (neg _ _ a ha) (pos _ _ b hi)
    have insideCase : (min e.1 e.2 < i ∧ i < max e.1 e.2) := by omega
    simp only [insideCase,z,not_lt_of_ge (le_of_lt z),not_true_eq_false,iff_self,and_self]
  · have z := mul_neg_of_pos_of_neg (pos _ _ a hi) (neg _ _ b hb)
    have insideCase : (min e.1 e.2 < i ∧ i < max e.1 e.2) := by omega
    simp only [insideCase,z,not_lt_of_ge (le_of_lt z),not_true_eq_false,iff_self,and_self]
  · have z := mul_pos (pos _ _ a hi) (pos _ _ b hi)
    have insideCase : ¬ (min e.1 e.2 < i ∧ i < max e.1 e.2) := by omega
    simp only [insideCase,z,not_lt_of_ge z.le,not_false_eq_true,iff_self,and_self]

lemma line_at_vertex (L : ℕ) (e : Edge) (i : ℕ) :
    coefS (root L) e - root L^i - coefT (root L) e * conj (root L^i) =
      4 * midPhase L e * (testSide L e i : ℂ) := by
  have hu := unit_root L i
  have nz : root L ^ i ≠ 0 := by rw [root_phase]; apply phase_ne
  apply mul_left_cancel₀ nz
  unfold coefS coefT
  rw [pow_add]
  linear_combination -(chord_quad L e i) - (root L^e.1*root L^e.2)*hu

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145
open Complex
open scoped ComplexConjugate

theorem proper_cross (L : ℕ) (_hL : 0<L) (e f : Edge)
    (hb : ∀ i ∈ [e.1,e.2,f.1,f.2], i<L) (hd : [e.1,e.2,f.1,f.2].Nodup)
    (p : ℂ) (he : isProper L e p) (hf : isProper L f p) : cross e f = true := by
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or,List.not_mem_nil,
    not_false_eq_true,List.nodup_nil,and_true] at hd
  obtain ⟨a,b,ha,hb',hab,hp⟩ := hf
  have ha' : (a:ℂ)+b=1 := by exact_mod_cast hab
  have l := proper_line L e p he
  rw [← hp] at l
  simp only [Complex.real_smul,map_add,map_mul,Complex.conj_ofReal] at l
  have za := line_at_vertex L e f.1
  have zb := line_at_vertex L e f.2
  have ze : (4*midPhase L e)*((a:ℂ)*(testSide L e f.1:ℂ)+(b:ℂ)*(testSide L e f.2:ℂ))=0 := by
    linear_combination -(a:ℂ)*za - (b:ℂ)*zb - l + coefS (root L) e * ha'
  have zeros : a*testSide L e f.1+b*testSide L e f.2=0 := by
    exact_mod_cast (mul_eq_zero.mp ze).resolve_left (mul_ne_zero (by norm_num) (mid_ne _ _))
  have sign₁ := side_sign L e f.1 (hb _ (by simp)) (hb _ (by simp)) (hb _ (by simp))
    (by tauto) (by tauto)
  have sign₂ := side_sign L e f.2 (hb _ (by simp)) (hb _ (by simp)) (hb _ (by simp))
    (by tauto) (by tauto)
  unfold cross distinctEnds
  have dis : (e.1 != f.1 && e.1 != f.2 && e.2 != f.1 && e.2 != f.2) = true := by simp_all
  rw [dis,Bool.true_and]
  cases hc : inside e f.1 <;> cases hd' : inside e f.2 <;> try rfl
  · have z := add_pos (mul_pos ha (sign₁.2.2 hc)) (mul_pos hb' (sign₂.2.2 hd'))
    linarith
  · have z := add_neg (mul_neg_of_pos_of_neg ha (sign₁.1.2 hc))
      (mul_neg_of_pos_of_neg hb' (sign₂.1.2 hd'))
    linarith

private noncomputable def D (L : ℕ) (e f : Edge) : ℂ := coefT (root L) e-coefT (root L) f
private noncomputable def P (L : ℕ) (e f : Edge) : ℂ :=
  coefT (root L) e*coefS (root L) f - coefT (root L) f*coefS (root L) e
private noncomputable def R (L : ℕ) (e f : Edge) : ℝ := normSq (P L e f)-normSq (D L e f)

private theorem res_unit (u v s t : ℂ)
    (hu : u*conj u=1) (hv : v*conj v=1) (hs : s*conj s=1) (ht : t*conj t=1) :
    ((normSq (u*v*(s+t)-s*t*(u+v)) : ℂ) - (normSq (u*v-s*t):ℂ))*(u*v)*(s*t) =
      ((s-u)*(s-v))*((t-u)*(t-v)) := by
  have nz {q : ℂ} (h : q*conj q=1) : q≠0 := fun he => by simp [he] at h
  have inv' {q : ℂ} (h : q*conj q=1) : conj q=q⁻¹ := by
    apply mul_left_cancel₀ (nz h); rw [h,mul_inv_cancel₀ (nz h)]
  simp only [← Complex.mul_conj,map_sub,map_mul,map_add,inv' hu,inv' hv,inv' hs,inv' ht]
  field_simp [nz hu,nz hv,nz hs,nz ht]
  ring

private lemma R_eq (L : ℕ) (e f : Edge) :
    R L e f = 16 * testSide L e f.1 * testSide L e f.2 := by
  let z := root L
  have H := res_unit (z^e.1) (z^e.2) (z^f.1) (z^f.2) (unit_root L _) (unit_root L _)
    (unit_root L _) (unit_root L _)
  change _ = ((root L^f.1-root L^e.1)*(root L^f.1-root L^e.2))*
    ((root L^f.2-root L^e.1)*(root L^f.2-root L^e.2)) at H
  rw [chord_quad,chord_quad] at H
  have M : midPhase L e ^2=z^e.1*z^e.2 := by rw [root_phase_sq,root_phase_sq,midPhase,mul_pow]
  have zne : z≠0 := Complex.exp_ne_zero _
  apply Complex.ofReal_injective
  change (R L e f:ℂ) = _
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ zne) (pow_ne_zero _ zne))
    (mul_ne_zero (pow_ne_zero _ zne) (pow_ne_zero _ zne)) :
    (z^e.1*z^e.2)*(z^f.1*z^f.2)≠0)
  simp only [R,D,P,coefT,coefS,pow_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]
  dsimp [z] at H M ⊢
  linear_combination H + (16*(testSide L e f.1:ℂ)*(testSide L e f.2:ℂ)*root L^f.1*root L^f.2)*M

private lemma res_sign (L : ℕ) (e f : Edge) (ha : e.1<L) (hb : e.2<L)
    (hc : f.1<L) (hd : f.2<L) (zac : e.1≠f.1) (zad : e.1≠f.2) (zbc : e.2≠f.1)
    (zbd : e.2≠f.2) :
    (cross e f=true → R L e f<0) ∧ (cross e f=false → 0<R L e f) := by
  have sc := side_sign L e f.1 ha hb hc (Ne.symm zac) (Ne.symm zbc)
  have sd := side_sign L e f.2 ha hb hd (Ne.symm zad) (Ne.symm zbd)
  rw [R_eq]
  unfold cross distinctEnds
  simp [zac,zad,zbc,zbd]
  cases c : inside e f.1 <;> cases d : inside e f.2
  · simp <;> nlinarith [mul_pos (sc.2.2 c) (sd.2.2 d)]
  · simp <;> nlinarith [mul_neg_of_pos_of_neg (sc.2.2 c) (sd.1.2 d)]
  · simp <;> nlinarith [mul_neg_of_neg_of_pos (sc.1.2 c) (sd.2.2 d)]
  · simp <;> nlinarith [mul_pos_of_neg_of_neg (sc.1.2 c) (sd.1.2 d)]

private lemma determinant_scale (L : ℕ) (e f g : Edge) (zero : chordDet (root L) e f g=0) :
    R L e f * normSq (D L f g) = R L f g * normSq (D L e f) := by
  have H : P L e f * D L f g = P L f g * D L e f := by
    unfold chordDet at zero
    unfold P D
    linear_combination (coefT (root L) f)*zero
  have N := congrArg normSq H
  simp only [map_mul] at N
  unfold R
  linarith

theorem mixed_det_ne (L : ℕ) (_hL : 0<L) (e f g : Edge) (hb : ∀ i ∈ endpoints e f g, i<L)
    (hd : (endpoints e f g).Nodup) (hm : mixed e f g) : chordDet (root L) e f g ≠ 0 := by
  intro zero
  simp [endpoints] at hb hd
  have U := res_sign L e f (by tauto) (by tauto) (by tauto) (by tauto)
    (by tauto) (by tauto) (by tauto) (by tauto)
  have V := res_sign L f g (by tauto) (by tauto) (by tauto) (by tauto)
    (by tauto) (by tauto) (by tauto) (by tauto)
  have W := res_sign L g e (by tauto) (by tauto) (by tauto) (by tauto)
    (by grind) (by grind) (by grind) (by grind)
  have rotate : chordDet (root L) f g e=0 := by unfold chordDet at *; linear_combination zero
  have compat (a b c : Edge) (Hz : chordDet (root L) a b c=0)
      (sa : (cross a b=true → R L a b<0) ∧ (cross a b=false → 0<R L a b))
      (sb : (cross b c=true → R L b c<0) ∧ (cross b c=false → 0<R L b c)) :
      cross a b=cross b c := by
    have H := determinant_scale L a b c Hz
    have dm (a b : Edge) (h : R L a b < 0) : 0<normSq (D L a b) := by
      unfold R at h; linarith [normSq_nonneg (P L a b)]
    cases A : cross a b <;> cases B : cross b c <;> try rfl
    · have p := sa.2 A; have n := sb.1 B
      linarith [mul_pos p (dm _ _ n),mul_nonpos_of_nonpos_of_nonneg n.le (normSq_nonneg (D L a b))]
    · have n := sa.1 A; have p := sb.2 B
      linarith [mul_pos p (dm _ _ n),mul_nonpos_of_nonpos_of_nonneg n.le (normSq_nonneg (D L b c))]
  exact hm.elim (fun hn => hn (compat e f g zero U V)) (fun hn => hn (compat f g e rotate V W))

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145
open Polynomial IntermediateField
open scoped IntermediateField

theorem primitive (L : ℕ) (hL : 0<L) : IsPrimitiveRoot (root L) L :=
  Complex.isPrimitiveRoot_exp L hL.ne'

theorem root_integral (K : Type*) [Field K] [Algebra K ℂ] (L : ℕ) (hL : 0<L) :
    IsIntegral K (root L) := by
  have h : IsIntegral K ((root L)^L) := by rw [(primitive L hL).pow_eq_one]; exact isIntegral_one
  exact h.of_pow hL

noncomputable abbrev coeffField (D : ℕ) := ℚ⟮root D⟯

theorem field_degree (D : ℕ) (hd : 0<D) : Module.finrank ℚ (coeffField D)=D.totient := by
  let _ : NeZero (D:ℚ) := ⟨by exact_mod_cast hd.ne'⟩
  rw [IntermediateField.adjoin.finrank (root_integral ℚ D hd),
    ← (primitive D hd).minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hd),
    natDegree_cyclotomic]

theorem relative_degree_bound (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (L : ℕ) (hL : 0<L) (p : K[X]) (hp : p≠0) (hz : aeval (root L) p=0) :
    L.totient ≤ Module.finrank ℚ K * p.natDegree := by
  let E := K⟮root L⟯
  let _ : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional (root_integral K L hL)
  let _ : FiniteDimensional ℚ E := Module.Finite.trans K E
  let t : E := ⟨root L,IntermediateField.mem_adjoin_simple_self K _⟩
  have ht : IsPrimitiveRoot t L :=
    (IsPrimitiveRoot.map_iff_of_injective (f:=((E:IntermediateField K ℂ).subtype))
      Subtype.val_injective).mp (primitive L hL)
  have hi := ht.lcm_totient_le_finrank (K:=ℚ) ht
    (show Irreducible (cyclotomic (L.lcm L) ℚ) by simpa using cyclotomic.irreducible_rat hL)
  rw [Nat.lcm_self,← Module.finrank_mul_finrank ℚ K E] at hi
  apply le_trans hi
  apply Nat.mul_le_mul_left
  rw [show Module.finrank K E=(minpoly K (root L)).natDegree from
    IntermediateField.adjoin.finrank (root_integral K L hL)]
  exact natDegree_le_of_dvd (minpoly.dvd K (root L) hz) hp

theorem det_polynomial (z : ℂ) (e f g : Edge) :
    aeval z (chordDet (X : ℚ[X]) e f g) = chordDet z e f g := by
  simp [chordDet,coefT,coefS]

/-- All cyclotomic conjugates preserve the chord determinant equation. -/
theorem twist_det_zero (L h : ℕ) (hL : 0<L) (hh : h.Coprime L)
    (e f g : Edge) (he : chordDet (root L) e f g=0) :
    chordDet (root L) (twist L h e) (twist L h f) (twist L h g)=0 := by
  let _ : NeZero (L:ℚ) := ⟨by exact_mod_cast hL.ne'⟩
  let w:=root L
  let p := chordDet (X : ℚ[X]) e f g
  have hζ := primitive L hL
  have hp : aeval w p=0 := (det_polynomial _ _ _ _).trans he
  obtain ⟨q,hq⟩ := minpoly.dvd ℚ w hp
  have hhζ : IsPrimitiveRoot (w^h) L := hζ.pow_of_coprime _ hh
  have eqm : minpoly ℚ w=minpoly ℚ (w^h) := by
    rw [← hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hL),
      ← hhζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hL)]
  have hh0 : chordDet (w^h) e f g=0 := by
    rw [← det_polynomial]; change aeval (w^h) p=0
    rw [hq,eqm,map_mul,minpoly.aeval,zero_mul]
  have lePow (a : ℕ) : w^(h*a%L)=(w^h)^a := by
    rw [←pow_mul]
    have wh := hζ.pow_eq_one
    calc
      w^(h*a%L) = w^(h*a%L)*((w^L)^(h*a/L)) := by rw [show w^L=1 from wh,one_pow,mul_one]
      _ = w^(h*a) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
  simpa only [chordDet,coefT,coefS,twist,pow_add,lePow,w] using hh0

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145
open Polynomial IntermediateField
open scoped IntermediateField

abbrev Term (K : Type*) := ℤ × K

noncomputable def sparsePoly {K : Type*} [Field K] (lo : ℤ) : List (Term K) → K[X]
  | [] => 0
  | (e,c)::rest => monomial (e-lo).toNat c + sparsePoly lo rest

def minCoeff {K : Type*} [Field K] (lo : ℤ) : List (Term K) → K
  | [] => 0
  | (e,c)::rest => (if e=lo then c else 0) + minCoeff lo rest

noncomputable def sparseEval {K : Type*} [Field K] [Algebra K ℂ] (z : ℂ) :
    List (Term K) → ℂ
  | [] => 0
  | (e,c)::rest => algebraMap K ℂ c * z^e + sparseEval z rest

theorem sparseCoeff {K : Type*} [Field K] (lo : ℤ) (ts : List (Term K))
    (h : ∀ t∈ts,lo≤t.1) : (sparsePoly lo ts).coeff 0 = minCoeff lo ts := by
  induction ts with
  | nil => simp [sparsePoly,minCoeff]
  | cons t ts ih =>
    rcases t with ⟨e,c⟩
    have h₀ := h (e,c) (by simp)
    change lo≤e at h₀
    rw [sparsePoly,minCoeff,coeff_add,ih (fun t ht => h t (by simp [ht]))]
    by_cases he : e=lo
    · simp [he]
    · have hn : (e-lo).toNat≠0 := by omega
      simp [coeff_monomial,he,hn]

theorem sparseDegree {K : Type*} [Field K] (lo hi : ℤ) (ts : List (Term K))
    (h : ∀ t∈ts,t.1≤hi) : (sparsePoly lo ts).natDegree ≤ (hi-lo).toNat := by
  induction ts with
  | nil => simp [sparsePoly]
  | cons t ts ih =>
    rcases t with ⟨e,c⟩
    have h₀ := h (e,c) (by simp)
    change e≤hi at h₀
    rw [sparsePoly]
    apply le_trans (natDegree_add_le _ _)
    exact max_le (le_trans (natDegree_monomial_le c) (Int.toNat_le_toNat (by omega)))
      (ih (fun t ht => h t (by simp [ht])))

theorem sparseEval_shift {K : Type*} [Field K] [Algebra K ℂ] (z : ℂ) (hz : z≠0)
    (lo : ℤ) (ts : List (Term K)) (h : ∀ t∈ts,lo≤t.1) :
    aeval z (sparsePoly lo ts) * z^lo = sparseEval z ts := by
  induction ts with
  | nil => simp [sparsePoly,sparseEval]
  | cons t ts ih =>
    rcases t with ⟨e,c⟩
    have h₀ := h (e,c) (by simp)
    change lo≤e at h₀
    rw [sparsePoly,sparseEval,map_add,add_mul,ih (fun t ht => h t (by simp [ht])),
      aeval_monomial, mul_assoc]
    congr 2
    rw [←zpow_natCast,←zpow_add₀ hz,show (((e-lo).toNat:ℕ):ℤ)+lo=e by omega]

theorem sparse_bound (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (L : ℕ)
    (hL : 0<L) (lo hi : ℤ) (ts : List (Term K)) (hlo : ∀ t∈ts,lo≤t.1)
    (hhi : ∀ t∈ts,t.1≤hi) (hnz : minCoeff lo ts≠0) (he : sparseEval (root L) ts=0) :
    L.totient≤Module.finrank ℚ K*(hi-lo).toNat := by
  have nz : sparsePoly lo ts≠0 := by
    intro hz; apply hnz; rw [←sparseCoeff lo ts hlo,hz]; simp
  have hroot : root L≠0 := (primitive L hL).ne_zero hL.ne'
  have he' := sparseEval_shift (root L) hroot lo ts hlo
  rw [he] at he'
  have hor := relative_degree_bound K L hL _ nz ((mul_eq_zero.mp he').resolve_right (zpow_ne_zero _ hroot))
  exact le_trans hor (Nat.mul_le_mul_left _ (sparseDegree lo hi ts hhi))

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145
open Polynomial IntermediateField

noncomputable def signedDet (z : ℂ) (a b c d e f : ℤ) : ℂ :=
  (z^(a+b)-z^(e+f))*((z^c+z^d)-(z^e+z^f)) -
  (z^(c+d)-z^(e+f))*((z^a+z^b)-(z^e+z^f))

-- The determinant with the first chord fixed at endpoints 1 and A.
noncomputable def oneFixed (z A : ℂ) (u v x y : ℤ) : ℂ :=
  (A-z^(x+y))*((z^u+z^v)-(z^x+z^y)) -
  (z^(u+v)-z^(x+y))*((1+A)-(z^x+z^y))

-- The first two chords have their sums and products in the coefficient field.
noncomputable def twoFixed (z T U S V : ℂ) (u v : ℤ) : ℂ :=
  (T-z^(u+v))*(V-(z^u+z^v)) - (U-z^(u+v))*(S-(z^u+z^v))

theorem full_span (L : ℕ) (hl : 0<L) (a b c A B C : ℤ)
    (h₁ : a<b) (h₂ : b<c) (h₃ : c<A) (h₄ : A<B) (h₅ : B<C)
    (hz : signedDet (root L) a A b B c C=0) :
    (L.totient:ℤ) ≤ c+C+B-(a+A+b) := by
  let K := coeffField 1
  let _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (root_integral ℚ 1 (by decide))
  let ts : List (Term K) := [(a+A+b,1),(a+A+B,1),(a+A+c,-1),(a+A+C,-1),(b+B+a,-1),(b+B+A,-1),(b+B+c,1),(b+B+C,1),(c+C+a,1),(c+C+A,1),(c+C+b,-1),(c+C+B,-1)]
  have lo : ∀ t∈ts, a+A+b≤t.1 := by
    intro t ht
    simp only [ts,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega
  have hi : ∀ t∈ts, t.1≤c+C+B := by
    intro t ht
    simp only [ts,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega
  have hn : minCoeff (a+A+b) ts=(1:K) := by
    simp only [ts,minCoeff,if_neg (show ¬(a+A+B=a+A+b) by omega),
      if_neg (show ¬(a+A+c=a+A+b) by omega),
      if_neg (show ¬(a+A+C=a+A+b) by omega),
      if_neg (show ¬(b+B+a=a+A+b) by omega),
      if_neg (show ¬(b+B+A=a+A+b) by omega),
      if_neg (show ¬(b+B+c=a+A+b) by omega),
      if_neg (show ¬(b+B+C=a+A+b) by omega),
      if_neg (show ¬(c+C+a=a+A+b) by omega),
      if_neg (show ¬(c+C+A=a+A+b) by omega),
      if_neg (show ¬(c+C+b=a+A+b) by omega),
      if_neg (show ¬(c+C+B=a+A+b) by omega)]
    simp
  have hroot : root L≠0 := (primitive L hl).ne_zero hl.ne'
  have he : sparseEval (root L) ts=0 := by
    rw [←hz]
    simp only [ts,sparseEval,signedDet,map_one,map_neg,zpow_add₀ hroot]
    ring
  have hh := sparse_bound K L hl (a+A+b) (c+C+B) ts lo hi (by rw [hn]; exact one_ne_zero) he
  rw [show Module.finrank ℚ K=1 from (field_degree 1 (by decide)).trans (by decide)] at hh
  omega

theorem middle_span (m L : ℕ) (hm : 0 < m) (hl : 0<L) (A : coeffField m)
    (ha : A≠0) (ha' : A+1≠0) (u x v y : ℤ)
    (h₁ : u<x) (h₂ : x<0) (h₃ : 0<v) (h₄ : v<y)
    (hz : oneFixed (root L) A u v x y=0) :
    (L.totient:ℤ) < (m.totient:ℤ)*((v-u)+(y-x)) := by
  let K := coeffField m
  let _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (root_integral ℚ m hm)
  let ts : List (Term K) := [(u,A),(v,A),(x,-A),(y,-A),(u+v,-(1+A)),(x+y,1+A),(u+v+x,1),(u+v+y,1),(x+y+u,-1),(x+y+v,-1)]
  let l := u + min 0 (x+v)
  let r := y + max 0 (x+v)
  have lo : ∀ t∈ts, l≤t.1 := by
    intro t ht
    simp only [ts,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only [l] <;> omega
  have hi : ∀ t∈ts, t.1≤r := by
    intro t ht
    simp only [ts,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only [r] <;> omega
  have hn : minCoeff l ts≠0 := by
    rcases lt_trichotomy (x+v) 0 with h|h|h
    · simp only [ts,minCoeff,if_neg (show ¬(u=l) by dsimp [l]; omega),
        if_neg (show ¬(v=l) by dsimp [l]; omega),
        if_neg (show ¬(x=l) by dsimp [l]; omega),
        if_neg (show ¬(y=l) by dsimp [l]; omega),
        if_neg (show ¬(u+v=l) by dsimp [l]; omega),
        if_neg (show ¬(x+y=l) by dsimp [l]; omega),
        if_pos (show (u+v+x=l) by dsimp [l]; omega),
        if_neg (show ¬(u+v+y=l) by dsimp [l]; omega),
        if_neg (show ¬(x+y+u=l) by dsimp [l]; omega),
        if_neg (show ¬(x+y+v=l) by dsimp [l]; omega)]
      simp
    · simp only [ts,minCoeff,if_pos (show (u=l) by dsimp [l]; omega),
        if_neg (show ¬(v=l) by dsimp [l]; omega),
        if_neg (show ¬(x=l) by dsimp [l]; omega),
        if_neg (show ¬(y=l) by dsimp [l]; omega),
        if_neg (show ¬(u+v=l) by dsimp [l]; omega),
        if_neg (show ¬(x+y=l) by dsimp [l]; omega),
        if_pos (show (u+v+x=l) by dsimp [l]; omega),
        if_neg (show ¬(u+v+y=l) by dsimp [l]; omega),
        if_neg (show ¬(x+y+u=l) by dsimp [l]; omega),
        if_neg (show ¬(x+y+v=l) by dsimp [l]; omega)]
      simpa using ha'
    · simp only [ts,minCoeff,if_pos (show (u=l) by dsimp [l]; omega),
        if_neg (show ¬(v=l) by dsimp [l]; omega),
        if_neg (show ¬(x=l) by dsimp [l]; omega),
        if_neg (show ¬(y=l) by dsimp [l]; omega),
        if_neg (show ¬(u+v=l) by dsimp [l]; omega),
        if_neg (show ¬(x+y=l) by dsimp [l]; omega),
        if_neg (show ¬(u+v+x=l) by dsimp [l]; omega),
        if_neg (show ¬(u+v+y=l) by dsimp [l]; omega),
        if_neg (show ¬(x+y+u=l) by dsimp [l]; omega),
        if_neg (show ¬(x+y+v=l) by dsimp [l]; omega)]
      simpa using ha
  have hroot : root L≠0 := (primitive L hl).ne_zero hl.ne'
  have he : sparseEval (root L) ts=0 := by
    rw [←hz]
    simp only [ts,sparseEval,oneFixed,map_one,map_add,map_neg,zpow_add₀ hroot,IntermediateField.algebraMap_apply]
    ring
  have hh := sparse_bound K L hl l r ts lo hi hn he
  rw [show Module.finrank ℚ K=m.totient from field_degree _ hm] at hh
  have hnonneg : 0≤r-l := by dsimp [r,l]; omega
  have hh' : (L.totient:ℤ) ≤ (m.totient:ℤ)*(r-l) := by
    have H : (L.totient:ℤ) ≤ (m.totient:ℤ)*((r-l).toNat:ℕ) := by exact_mod_cast hh
    simpa only [Int.toNat_of_nonneg hnonneg] using H
  apply lt_of_le_of_lt hh'
  apply mul_lt_mul_of_pos_left _ (by exact_mod_cast Nat.totient_pos.mpr hm)
  dsimp [r,l]; omega

theorem last_span (D L : ℕ) (hd : 0<D) (hl : 0<L)
    (T U S V : coeffField D) (hne : U≠T) (u v : ℤ) (hu : u<0) (hv : 0<v)
    (hz : twoFixed (root L) T U S V u v=0) :
    (L.totient:ℤ) ≤ (D.totient:ℤ)*(v-u) := by
  let K := coeffField D
  let _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (root_integral ℚ D hd)
  let ts : List (Term K) := [(0,T*V-U*S),(u,U-T),(v,U-T),(u+v,S-V)]
  have lo : ∀ t∈ts, u≤t.1 := by
    intro t ht
    simp only [ts,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> dsimp only <;> omega
  have hi : ∀ t∈ts, t.1≤v := by
    intro t ht
    simp only [ts,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> dsimp only <;> omega
  have hn : minCoeff u ts≠0 := by
    simp only [ts,minCoeff,if_neg (show ¬(0=u) by omega),
      if_neg (show ¬(v=u) by omega),
      if_neg (show ¬(u+v=u) by omega)]
    simp [sub_ne_zero.mpr hne]
  have hroot : root L≠0 := (primitive L hl).ne_zero hl.ne'
  have he : sparseEval (root L) ts=0 := by
    rw [←hz]
    simp only [ts,sparseEval,twoFixed,map_mul,map_sub,zpow_add₀ hroot,zpow_zero,IntermediateField.algebraMap_apply]
    ring
  have hh := sparse_bound K L hl u v ts lo hi hn he
  rw [show Module.finrank ℚ K=D.totient from field_degree _ hd] at hh
  have H : (L.totient:ℤ) ≤ (D.totient:ℤ)*((v-u).toNat:ℕ) := by exact_mod_cast hh
  simpa only [Int.toNat_of_nonneg (by omega : 0≤v-u)] using H

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145
open Finset

def ratio (L : ℕ) : ℚ := L / (L.totient : ℚ)
private def factor (p : ℕ) : ℚ := p / ((p:ℚ)-1)
private def small : Finset ℕ := {2,3,5,7,11,13}
private def correction (p : ℕ) : ℚ :=
  if p∈small then factor p ^ 40 / (p:ℚ) else 1

private theorem euler_ratio (L : ℕ) (hL : 0<L) :
    ratio L = ∏ p ∈ L.primeFactors, factor p := by
  have hr : (∏ p ∈ L.primeFactors, (1-(p:ℚ)⁻¹)) *
      (∏ p ∈ L.primeFactors, factor p) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hp
    have hp' := (Nat.prime_of_mem_primeFactors hp).two_le
    have hq : (p:ℚ)≠0 := by positivity
    have hq' : (p:ℚ)-1≠0 := by exact_mod_cast (show (p:ℤ)-1≠0 by omega)
    unfold factor
    field_simp
  unfold ratio
  rw [div_eq_iff (by exact_mod_cast (Nat.totient_pos.mpr hL).ne'),Nat.totient_eq_mul_prod_factors]
  calc
    (L:ℚ) = L * 1 := by ring
    _ = _ := by calc
      _ = (L:ℚ) * ((∏ p ∈ L.primeFactors, (1-(p:ℚ)⁻¹)) * ∏ p ∈ L.primeFactors, factor p) := congrArg _ hr.symm
      _ = _ := by ring

private theorem correction_ge_one (p : ℕ) : 1≤correction p := by
  unfold correction
  split
  next h =>
    simp only [small,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [factor]
  next => rfl

private theorem local_factor (p : ℕ) (hp : p.Prime) :
    0≤factor p ∧ factor p ^40 ≤ (p:ℚ)*correction p := by
  have h2 := hp.two_le
  have hge : (2:ℚ)≤p := by exact_mod_cast h2
  have hpos : 0≤factor p := by unfold factor; exact div_nonneg (by positivity) (by linarith)
  refine ⟨hpos,?_⟩
  by_cases hh : p∈small
  · simp only [correction,if_pos hh]
    field_simp
    exact le_rfl
  · have h17 : 17≤p := by
      by_contra! h
      interval_cases p <;> contradiction
    have h17' : (17:ℚ)≤p := by exact_mod_cast h17
    have hb : factor p≤17/16 := by
      unfold factor
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hz := pow_le_pow_left₀ hpos hb 40
    rw [correction,if_neg hh,mul_one]
    linarith only [hz,h17',show (17/16:ℚ)^40≤17 by norm_num]

/-- A rational bound on the Euler product that uses six small prime factors. -/
theorem ratio_lt_seven (L : ℕ) (hL : 0<L) (upper : (L:ℚ)≤1296*(ratio L)^7) :
    ratio L<7 := by
  let S := L.primeFactors
  have hp (p : ℕ) (h : p∈S) := local_factor p (Nat.prime_of_mem_primeFactors h)
  have corr : (∏ p ∈ S,correction p) ≤ ∏ p ∈ small,correction p := by
    have eqv : (∏ p ∈ S∩small,correction p) = ∏ p ∈ S,correction p := by
      apply Finset.prod_subset Finset.inter_subset_left
      intro p hpS hout
      have hh : p∉small := by simpa [hpS] using hout
      simp [correction,hh]
    rw [← eqv]
    exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
      (fun p _ => le_trans zero_le_one (correction_ge_one p)) (fun p _ _ => correction_ge_one p)
  have rpos : 0<ratio L := by
    unfold ratio; exact div_pos (by exact_mod_cast hL) (by exact_mod_cast (Nat.totient_pos.mpr hL))
  let C := ∏ p ∈ small,correction p
  have hpow : ratio L^40 ≤ (L:ℚ)*C := by
    rw [euler_ratio L hL,← Finset.prod_pow]
    calc
      (∏ p ∈ S, factor p^40) ≤ ∏ p ∈ S, (p:ℚ)*correction p :=
        Finset.prod_le_prod (fun p h => pow_nonneg (hp p h).1 _) (fun p h => (hp p h).2)
      _ = (∏ p ∈ S,(p:ℚ))*(∏ p ∈ S,correction p) := Finset.prod_mul_distrib
      _ ≤ _ := by
        apply mul_le_mul _ corr (Finset.prod_nonneg (fun p _ => le_trans zero_le_one (correction_ge_one p))) (by positivity)
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd hL (Nat.prod_primeFactors_dvd L)
  have hC : 0≤C := Finset.prod_nonneg (fun p _ => le_trans zero_le_one (correction_ge_one p))
  have he : ratio L^33 ≤ 1296*C := by
    apply (mul_le_mul_iff_left₀ (pow_pos rpos 7)).mp
    calc
      ratio L^33 * ratio L^7 = ratio L^40 := by ring
      _ ≤ (L:ℚ)*C := hpow
      _ ≤ (1296*ratio L^7)*C := mul_le_mul_of_nonneg_right upper hC
      _ = _ := by ring
  have hc : 1296*C < (7:ℚ)^33 := by decide +kernel
  by_contra! hn
  have := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤7) hn 33
  linarith

/-- Consequence of the three cyclotomic-degree bounds. -/
theorem order_box (L m n k : ℕ) (hL : 0<L) (hgrid : L≤2*m*n*k)
    (hm : (m:ℚ)≤3*ratio L) (hn : (n:ℚ)≤2*m*ratio L)
    (hk : (k:ℚ)≤2*m*n*ratio L) : ratio L<7 := by
  let R := ratio L
  have hR : 0≤R := by dsimp [R,ratio]; positivity
  have hn' : (n:ℚ)≤6*R^2 := by
    calc
      (n:ℚ) ≤ 2*m*R := hn
      _ ≤ 2*(3*R)*R := by gcongr
      _ = _ := by ring
  apply ratio_lt_seven L hL
  calc
    (L:ℚ) ≤ 2*m*n*k := by exact_mod_cast hgrid
    _ ≤ 2*m*n*(2*m*n*R) := by gcongr
    _ ≤ 2*(3*R)*(6*R^2)*(2*(3*R)*(6*R^2)*R) := by gcongr
    _ = _ := by ring

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

def offset (h L r : ℕ) : ℕ := if h=2 then (L/r)/2 else 0

def polyEdge (h L r j : ℕ) : Edge :=
  let a := offset h L r
  (a+j*(L/r), if j+1<r then a+(j+1)*(L/r) else a)

def sector (h L r v : ℕ) : ℕ :=
  let a := offset h L r
  if v<a then r-1 else (v-a)/(L/r)

def ccw (e : Edge) (x : ℕ) : Prop :=
  if e.1≤e.2 then e.1<x ∧ x<e.2 else e.1<x ∨ x<e.2

theorem cross_ccw (e f : Edge) (hc : cross e f=true) : ccw f e.1 ∨ ccw f e.2 := by
  rcases e with ⟨a,b⟩; rcases f with ⟨c,d⟩
  have hd : distinctEnds (a,b) (c,d) = true := by
    unfold cross at hc
    rw [Bool.and_eq_true_eq_eq_true_and_eq_true] at hc
    exact hc.1
  change distinctEnds (a,b) (c,d)=true at hd
  simp only [distinctEnds,Bool.and_eq_true_eq_eq_true_and_eq_true,bne_iff_ne] at hd
  have he : ¬ ((min a b<c ∧ c < max a b) ↔ (min a b<d ∧ d < max a b)) := by
    intro h
    have hv : inside (a,b) c=inside (a,b) d := by
      simp only [inside,decide_eq_decide]; exact h
    simp [cross,hv] at hc
  change (if c≤d then c<a ∧ a<d else c<a ∨ a<d) ∨
    (if c≤d then c<b ∧ b<d else c<b ∨ b<d)
  rcases le_total a b with hab|hab
  · rw [min_eq_left hab,max_eq_right hab] at he
    split_ifs <;> omega
  · rw [min_eq_right hab,max_eq_left hab] at he
    split_ifs <;> omega

theorem containing_sector (h L r j v : ℕ) (hr : 0<r) (hrL : r∣L) (hL : 0<L)
    (hj : j<r) (hv : v<L) (hb : ccw (polyEdge h L r j) v) : sector h L r v=j := by
  let W := L/r
  let a := offset h L r
  have hW : 0<W := Nat.div_pos (Nat.le_of_dvd hL hrL) hr
  have hmul : r*W=L := Nat.mul_div_cancel' hrL
  have ha : a<W := by dsimp [a,offset,W]; split <;> omega
  change (if _ then r-1 else (v-a)/W)=j
  change (if a+j*W ≤ (if j+1<r then a+(j+1)*W else a)
    then a+j*W<v ∧ v<(if j+1<r then a+(j+1)*W else a)
    else a+j*W<v ∨ v<(if j+1<r then a+(j+1)*W else a)) at hb
  by_cases hn : j+1<r
  · rw [if_pos hn,if_pos (by nlinarith : a+j*W ≤ a+(j+1)*W)] at hb
    rw [if_neg (by omega : ¬v<a)]
    simp only [Nat.add_mul,Nat.one_mul] at hb
    exact (Nat.div_eq_iff hW).mpr ⟨by omega,by omega⟩
  · rw [if_neg hn] at hb
    have hj' : r=j+1 := by omega
    by_cases hz : v<a
    · rw [if_pos hz]; omega
    · rw [if_neg hz]
      have hh : a+j*W<v := by split at hb <;> omega
      rw [hj',Nat.add_mul,Nat.one_mul] at hmul
      exact (Nat.div_eq_iff hW).mpr ⟨by omega,by omega⟩

theorem cross_sector (h L r j : ℕ) (e : Edge) (hL : 0<L) (hr : 0<r) (hrL : r∣L)
    (hj : j<r) (he : e.1<L ∧ e.2<L) (hc : cross e (polyEdge h L r j)=true) :
    sector h L r e.1=j ∨ sector h L r e.2=j := by
  exact (cross_ccw _ _ hc).imp
    (containing_sector h L r j _ hr hrL hL hj he.1)
    (containing_sector h L r j _ hr hrL hL hj he.2)

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

def every (a : ℕ) (pred : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => pred (a+n) && every a pred n

theorem every_spec (a : ℕ) (pred : ℕ → Bool) (n : ℕ) :
    every a pred n=true ↔ ∀ j, a≤j → j<a+n → pred j=true := by
  induction n with
  | zero => simp only [every,Nat.add_zero,true_iff]; omega
  | succ n ih =>
    rw [every,Bool.and_eq_true_eq_eq_true_and_eq_true,ih]
    constructor
    · rintro ⟨hlast,rest⟩ j hlo hhi
      by_cases hj : j=a+n
      · simpa [hj] using hlast
      · exact rest j hlo (by omega)
    · intro hall
      exact ⟨hall _ (by omega) (by omega),fun j hj hk => hall j hj (by omega)⟩

private def phiWord (b : ℕ) : ℕ := (if b < 64 then (if b < 32 then (if b < 16 then (if b < 8 then (if b < 4 then (if b < 2 then (if b < 1 then 11752791022631541932499874319323364835974922543753898439912524857155233175334360171984837573065903008093163908762781519680208662873354274445281811487120448778441635757386999014727216394905884926125669012138831569894764439538761728 else 1140429599902445602697358604397612166320182192530498780932231710547043384067983676559932473812642012014965488835710282138604110233158126321919722228314152357753558733478920824027782451831110441911841153361268612875940635250532368) else (if b < 3 then 1901826417165185702503678422551932361370000200706676072953668046950706904981142448353139531323062971115459258208279217278871044696507571728852458017252076096361192264842456883278545307491366928187192442541309252214918573908303904 else 48148817390866112852426812835134163899428765268625454699498507831689101580207549281819087047428855825568252880919034989222214012557250503888872478592468532607052287477400947016893857450725264629363066261804359174656231629716987936)) else (if b < 6 then (if b < 5 then 1146722135846454875210908414753755312620452011952160475196529297321510751258584932959754682718904289621432117120070868403362513708868524844759474562898807385139729373421421296094025696375441706307163543293496867227624689526382656 else 72412834969784783610781937687724028435539871325923039405221732217341605970598546714973091325695045583256984803971845624255981734499144173213419612799898531176433990477148131415299485705756987167126665132526801620930158476845391936) else (if b < 7 then 84544843759144852088067042061871102533129656325833623862790027919904848038473770759423879269833039270494722013002227285506089791673589387234950271736320202571917832326570966863494113868996632360312252516789808402057325243759861824 else 1148943031056584422943452292312844157668174616126071120905869677996531806027937103886107156607224363455243220025851705327740010507374982651969677783362604138149205160214644696416272709758710256799782192644894724904566975369322592))) else (if b < 12 then (if b < 10 then (if b < 9 then 2675438156948573278647578260084437888400377233663118825651700901054374219502545285132444839530692151951803300622329807063052786623347889618193561037490591354925868056545473513507909899002648905416595453748431087618932161757847680 else 4195270597949114834067744199237948896018339515427839410967528441649365836192252064348027191914797984488059706427750015246684090375013802916886271091503292671865004486332073158592276115975162521555412963931980391135703554467045472) else (if b < 11 then 1157086312491053377127940041922646326451355093892192358702144738253353759047338188283176541949854022546485547553238194287059247869601616818057294278762167796212784218671931499192258048868034560760575882333247320476092856866447488 else 145204887706595960527498095297837647993234848558729497804091656250609149403950573538022213093800886665235561747989532839662809121611615069512542631173430869592471603325381214917758711460035399908931625838450193217097843353409560736)) else (if b < 14 then (if b < 13 then 1925515963725668701152709148940802165988048877148097158146580506837423655754731235162979334609956056386743958688348308032293969226738975215179459502608851613926964503315723930114616879475999647747111118072051307428334390673940608 else 1164489296205102750346545665215283410608582401865791683678565006563328246212096482457670807271689953191513978491759289328951686509065046111064091819803464299765749420316652445807266513671600679523363199554055141393691260336742592) else (if b < 15 then 181600914074940876807016950744879235956098693220189714899271656566411651322206625496878023698347408712167025066735732392787772675480333840498582414210800628107758832596793861014862987205034457793614690299393837363246392888782758080 else 2693205316557978560605116534690560140640856540386387499654826912683458214641983142430785303218303981156284766946966256818527277241225085011428092563049483748175962317356450446205707806848245133257200395026467547999026184584175744)))) else (if b < 24 then (if b < 20 then (if b < 18 then (if b < 17 then 1170411682992108751330066575787589418771460570180369203710192935154146021910603414545200073283781688208155593505425538470084899111455133640748046766835437682987874922877494417616014561423882764471385442919944871576783630928716032 else 1935880140734036267254116283559307002137754104560777411392043841621938002637567457504072966918504531738436803878329190846812718341421463242119491677705621152998797458257444739701183334984538276595560337094080314262083750321987840) else (if b < 19 then 230128949232171504691175678798456331260739742102569208314364087566474826443735806746587068925229553048032989360756301872688091865140997372399896203495183566398702870569550389329525031436376191521376189500445662090151395623513891008 else 1175963920410483232763898359456241619562090272411903256040513131864152245988729314110087412362003929563753073146411870148304226251423736004211600528810601223228390517276013655333781294043385985988594263799458725646493027141689632)) else (if b < 22 then (if b < 21 then 4224882531438860686181651851408846312328106602890784653209313384706339320863938487107947243428106240905193962404487363128803883152882025606562182842512380775929475662694802037407962108170382836067041828880984701425130944134652160 else 7261586220091021165646876885257498825019804477101328857403445330393768736073106535590666799728110267130092448436687345365589443572173678458158940256925369441949088950025681508154609503507654031820277782967329819396125383070851264) else (if b < 23 then 1168190788576295157006762280354990934732249368932500504218209682995670387183342887987446102875489513187472789131517520989666073582919892744823219338552544627019086055575011812908224341351373180186822590395259422713986187798782272 else 4991831586628212451853133029472325564056378826924105150386729106462104373365831614511676334467173649853455333593296011063261613962228820715549408143488532081148046198665522281318966656889336596451871700621082741612004072312807776))) else (if b < 28 then (if b < 26 then (if b < 25 then 6511664026802052612209621662498992073771506088979313005115450081962881621488988357170136278105473766244447480962028769334086059040030419672798207877859316738120656528441892687059241521147580599856493160365075797781615250411364608 else 1188178842877003063792665233373859226511302803460771773238286263571880733255552531003466586974224721088366813683669794892265952555342514938774887719635759755827404030477792810108747123176054128995102239487872190430904929717592384) else (if b < 27 then 327185019548320541901421760046735531602787244562629076945471329569787686388349124047824677770490204896657213404684330585095929731850822634820576646512473781717298018579864505761989876260794824351474264216205273280743790193332461952 else 1961050283759449123683977276955107022942626532778410169079429252979181556394368488404962101088514392358569603278863434246344605610219210983184479048436476829604400208294967601795937919017374514945264200773395920431684389357756704)) else (if b < 30 then (if b < 29 then 1193731080978927889691199205576346885786241725734627261191122991531151216856626474991832810163196865302657307603321379767182479628716162836872145468069151287902461344218418913513939492795965349181688660222919949291145038064001408 else 2728739637616972627263086093616615398947648729003042462121018119320398034466128451177529186681293455178588387765765859644886742898375198623163887642266415805781543667540819887972827842951996891204960864767394733064106511494554048) else (if b < 31 then 375713054704712814984182904182158967856007612073070200717957740771627439920793568488872395122064217293203039864429084919391458298532342039331916506607738285172428547993180344885333222054642664253134493967611660839577531295345942784 else 1192620633342039150281856843961241228716051883672619875373554510419864108795121412097644948662474963849311937953820317632266845000266362059320989811703226437010243314859268033025861590618377186346639325153054841135910165059477984))))) else (if b < 48 then (if b < 40 then (if b < 36 then (if b < 34 then (if b < 33 then 1972895057817373246881886513034355607859695298062935408050831276531295977893242681084457038698852860017261827645877392316625310156572183597738197709571674796825268932069927007190829045454124331209187268301271003767458710606062080 else 412109081073454833901146627181777150353499599515120908039657857908620550946210621108066884270695628235248812226333885977141620077976317219813653416610521709658694598703685247411088066193426879836753444879715224600645190116635058496) else (if b < 35 then 1205946003412744343301297914061483419170702035586309462471244506108029141469909557994988129924259227016003191604271205838029703560625116605278408866808899353727991388386896580528746394677223997225960898392583628393844307482649088 else 436373098652616193370913543451301911397974216628120495421458746793111501870059102413430898598497562887017493290653889148726180615346931861583235662224776226076244833138033024727313577555543321991427725358575655406877551659373830528)) else (if b < 38 then (if b < 37 then 2739844111872087129642942683496269495726358527375939394665508063274270344543912517779295515451311952993321966991948079433347825120336785502825501049819880093293683663590192861696858217135406344419183826525504856394449405649887616 else 1197062424193170895188190538220464041186401623825534409529341959559765049438708508130034356385899852206288213854609440247970898230949287192847542152439591944242308737480362344626721133417548932503566133151198932357555120502743616) else (if b < 39 then 11100773284394638467665252962463239292722669382751132236189310098511692771096070721753769128693858918387379676413727098810278691174546603250310548269307128402419975294285746353368808200578891848504211531320519169501636459260551744 else 484901133809947815990625261364579125418706347671703421942510853988049189208016442760035429970782922789334929188295108830640091955059800696374155608744997312816305076335763880914130341113313944770711472925413556291516774738829517184))) else (if b < 44 then (if b < 42 then (if b < 41 then 1210387793390649649811943465166404386420485852065525735212590773635344956749656539932886010293963906724549106160866331597883362035629777365189789395015129835445806861180163674609124561770536383988021188800059567696470934690996736 else 6559043121091256761143971017233744913483839480165526027669696235048094850030667940806387712225773583302167155751981501169606338398469288369853705514119133438510949507897971382914832015541633721685537091516941071455764460563604096) else (if b < 43 then 1987701023990674804802385201352110150987873899620340709888930779238836218769523630639140193835763647941692073962652609115108954685460649654484866780593647746577139039974720961265930813072166690062271268492498837212104643965886848 else 1210387794096650498900775255977456912531303512337906187108416452170906085978841554732120126783327708068376074873363874104575486675963179233593311444413071933160857548111574005881504962857550312323046545240264601946578062126621344)) else (if b < 46 then (if b < 45 then 545561177758390039616670879824649922275132196495177559613867175197918902315204705654781893328574406851189577544129282786187858180968657938894480326020252526138576132931642056391280012862927150794077219558203461915171723294569144960 else 557693186545643129029393607728805386726671719216015798671528017749009746345462527516984088493050180635773741708384813591219929017021821430185998367781769246188396902286804701464574879570794216182198952365749725492800991742901887360) else (if b < 47 then 1229265401696651953103426535608929748225093372373656093628618450714363727310381078998505721159442815251205264869925782507701066080285763019419421044497567275474099645781698069575450493908234012220879129998294961735379569445184192 else 2008429378137951341164726050727576382447903613787140675277819580428350761324716171277848841602978987110952900744364574009320702374874858322008450859452774188333426794882558208883686494334663126622457652414529644414571135503442656)))) else (if b < 56 then (if b < 52 then (if b < 50 then (if b < 49 then 594089212914649912756440048753057652140301174761385330377233615926470767108427483055496437339266356355892765576541711545232381753073623732858467076193328374766588344857940664618913164487860167660109333861267825746894104434625749504 else 1225934059203195579767665822917921824264150837118934604132550698422223877440986116758536307724126929875997043475569040613954895300083286261106033143263128214567945554953878691208246640282516715041614673307489613346702234981769888) else (if b < 51 then 2782041117248429384606301881353339552585763302491802046090456344914571235528520980660766701473620923637184360391728440400950037750994696529592012749277801824190852927979600705477623605509029828602115437414043184595852256465658496 else 630485239282994837178649277917599378157276687531774153420555355096168275254414053216036761246925214086283722326983333458184218455240236734824096648093662436016431054208395615083196790144195267042936518723221292387775820186272145920)) else (if b < 54 then (if b < 53 then 1220011672262602456692487184356954339501431874316728162976857199348702499111838895274030984899035588402830489419639442658582105562913559099706978394065244796570816766881521255998002489214586312955027943258816903067258709876941568 else 4313718332560213718957781190417266294402837349755410762868583978086113309131324004449704605322509332029493438856262484477108892315454419798402286294119884068033395452914546619703041425056617715972879519018409234278263395704644416) else (if b < 55 then 666881265651251497615853832123741329647132651023164943064558379893452857557222517173053341550507499048840031340446449539853799929203437256186253128662100241595081768953432164612911584971564680379755508906893890765583263659265630784 else 1247032561054039333349011470662274542257447246692033732138760069713281866817434518345589824633584479935483105171209212832257108200835070724436509909094871975319078706071087295551048618771957701281901206392856862807734261779538560))) else (if b < 60 then (if b < 58 then (if b < 57 then 691145283231769704740006431015862925938050151814268982772285773966651434399416154333688275350628013239648432332179612706646227808493426415447989317175908074031714834356138993084333257769520207678252099124265313551529305245791298304 else 2010650272620230508341132760157093546775943186621189635992378045958251672184156417070562855573274741923176087962762715568498452227027750062784571818105699242254649236934716001603355783490688157959249867828703500063217639254663744) else (if b < 59 then 1243701219559904211120752916700814919275135659388550132454984591984173572317051659753408776505856848055572965388908539341845954528833380787340232212857327046574705495427836178446185131142615105052080690117705720374944408902050688 else 7368189180787064187771776688454807370039549451623224144222492801362933372611917486155470385753385284702297693614902779500838732863205089379582823066469403534470105769849443949009879121648306760353308120339971139267267843921552288)) else (if b < 62 then (if b < 61 then 739673318386840814917187658120385157641691352824376670935560328932555088807462534944067427700592067342481390436734231045759186914665870016688008724952384568856311117477247525667513741638938233220211269051432103459659927532452454912 else 1259247484785652513977430929638106042616482944039484682960281906302981223484605194188814632446832549820186842671132738916965045799496793119376252802317699069108460834786517027016654723523651566443908052508906043802177078919439296) else (if b < 63 then 2028417433971881382895107774248139249023077632650790653024725989391852273756221731919388954093290394714581195235019103952259031962700984540741013274875975197817126786800082814815775366025835798707312854173917318094278887540270016 else 8896905200466354502358756076800782262303308163014564913361016835804199799473757090893216199228494478073014866221694950510525487334855644060661971509691919412551468638370887983649933618578303530188597177929721053595465730505056832)))))) else (if b < 96 then (if b < 80 then (if b < 72 then (if b < 68 then (if b < 66 then (if b < 65 then 1237038535594688026538148911831483847536203083187842968066252684122924522441769343300730804106347105193041621295412909959659177597516979213807093602369150425678595698701840584288949644849626620374846224976165282448000454316008448 else 800333362335624103962698361374017502767159914330293716363093629074439736831018997967440293383128157448453624114990259754747581415397048102351991639793354521627515182881088332278589689172851283651189378550740624408050898877328401152) else (if b < 67 then 812465371123530906046095809169652038974039097049745529152296844339213402534183457072773762551487306648347969820630973971882164859820043888160627177709303169046185875644231277888575462582113282803710239816702219949701337195028161152 else 1240740027435410868828403413721377629152795205165907075719040108604113647113227275668480967665485942894707049282277995688964143799699476255117783062242911886086839127391875767522652724437007948611235192719145553593459546225910816)) else (if b < 70 then (if b < 69 then 836729388705149369712113086256605496318966884238835439315242077067303734590681850910666248458817730718389880008219419579369381574437857304456906936510819800584503839229828903567927120024378999497864608745649500721497929996994356224 else 848861397492537829882122127520341054604103304020071036781896855418315419623971903268108757525285468178899737440319290542546334003251787724986864041564522378704814869904422490860376925560329357347244971829516711323599855415080264384) else (if b < 71 then 1277014643878951173352822643380140163630202859543537475718716575514726578968414302631357294248914081157510752977231024810898537955623344016493776917240465972080959432017915933484455345994230899396498859607600172013768736612819712 else 2832011256292720393563768048275461639363790960063704421067880362857652930969031681478515730837294639335684400782021265410514616629990968895069605123010757031247309869364320355283122892363907452383422565039109906125883703111459936))) else (if b < 76 then (if b < 74 then (if b < 73 then 2067653243797670128094533151642063448557030106049346749131641514588826580551853655114450417996374244700156511936362530294931207580672322846860763255767052483939746883879156141614006352990263488550710383805968747616237131982185216 else 1282566881416340214112133200666699343124471865864294261065279828425338333126364971594056524489552639050634465408206225732204632498768094914580181171810745126768558914402401157615193431717854431542780028904763004940011006033142912) else (if b < 75 then 909521441441188355417197686328580579062707287931905445621471964456225941536673103758807751342996435223923465840770715000402772001238142111835865990301784730101373979669043366003262191384623213216899133168921624000523169040307332224 else 4347031755563492227766694847638584125878449856038194820556584695051060072957131781793803140052780649854174902605650688557519655744018392881989966506622495826241460043955684444239096673389268093226058027065714648580296263621157504)) else (if b < 78 then (if b < 77 then 1288859418717095091744808910521293365092518934175689226762432333330426443513291161685415508458791204613131296872232231222651761230056143526697521297581752203170177885252555413408540484060891059810361731840865186622984724875846784 else 2079498019043858956712354605638780070062516507031171069082481469891722946198467851931987237553075021989385219678824072926750530784299107477822813394185087265855187927149715941702297837175362783764633697031204658749617662899266496) else (if b < 79 then 2843115729310745189589708691363892097838680311750972546773032376487534791477458869435162564992908334805448898970583357200586926869504920212272550289038088367378376395526283382417541477722425897533354647465006283855398731690025728 else 1294781805506791600955650683497488387293005872006195247742035603269064033433681084270887415359434500351908574926659255015844267616810867181229934137890777426188054788623586365618223590216423369608832144694994694936898047360115936)))) else (if b < 88 then (if b < 84 then (if b < 82 then (if b < 81 then 982313494176157304513543698376851810909058030507933613645060797216970327247239065036646704905622948980862273497920478687967708132558161681634438118245917137225823111310395906925079373566622936753836990644606096962982168673545888768 else 16531601726099925409696559340383820830984435700865067526233679167898398388302719931149964991304423876683586654312457415525150271767604001382980189268692702626316025383771174236744034232282177685957927776403446189166424391703077728) else (if b < 83 then 1265910171475636326452278796546408394870185098697973780690135422950017320170084794705931899191954393673618902688133134795770539770487948505989825706686500147337733488277636890674484059721490666326750505939021624159998366739080448 else 1018709520546355479835111761042616268187104061531195305566557456050906069464525984975749341499238483942422345767264012867786710899181464059646320420098895246545488142671032278683788923372318426392188833743486646323660102969010955552)) else (if b < 86 then (if b < 85 then 1030841529333796098845998329513911077258448823797729615588273376893461813995767239280558064279736433388094501380320363786170682652244667631732487125269913309954071437861811310412698272158800636634466139666475006551595182583281885952 else 1281456434300249955719399260347740960102306750933111206696390409744160779737783399177282556269797201064768563246384487017579848342812323621793637793098625926941829219325757744268352458529389134401222800005335809891566380050818048) else (if b < 87 then 4393300403704729210131145296258350854226884721006533353640568658079010019157909598621296454760282102573024409703430409322500088236302966415795973712539804713933902254627044237380727990661941714819726646582743241496191267005015360 else 2103187563012015261385169811514564317144302515747191752346364343337448186287223386477933463945619968169145605501437681370237674119271643612521062427523151253317385691785711967919739547159232111003304881139317384772577334675907456))) else (if b < 92 then (if b < 90 then (if b < 89 then 1297002701243183744471374807352696517865679555292117002931712208279902953402708840122365987307525890307111636969722345067186745111987850165890191871178671734389769859345564603683371005801386476004760994235997608795405369447818496 else 1091501573283563783735811808935436885036232403871947207816780222533440327592898634120393207625707116893840397105786889725295905639527062321223695945443946310287482692403808479322253777492729269714955028427559298999952073211095557504) else (if b < 91 then 15799446692243438378486810615667442134402876892065042810609809193665342829021960500883352968360761579868245580897716489130135100979619552513319206221589406638072505249931133899935204529217491370350803442198974688502575830547833600 else 1316990756018124758164877762069835345244287127923741280009679383267630755633984425706274386165736247457872401808315734807791769015803202900001566885653390799744580330355352319101049412439036449685176130873337813317861171141813376)) else (if b < 94 then (if b < 93 then 2072835335916986802084049030781782470363300829016971485278295333736091027290182250697087827418070911645552498363724588580678626733830196336072507526884470742754822976777134987739063812806148508343646611903256076523469033476990336 else 12016522302867984812163916155804897722338579213729332948988799048119943732774915469474863222898692137194092122100365446481334388655472747931318152561389813908424422015099992726669225230458941444088092794358474094362136727303234496) else (if b < 95 then 1324393738015820662224284094063524490895861919113295062533886812358104420333678681535667143687347862508849860003162129430254521813309872123885563364794197356867426245135644438784014220724570468124858638421183489493709118802765248 else 14297381413230891704636309224673963857215128169279137702124858239062047538780126598364306990055004691995094446046213631106860490262766547819626545034916174374302386471664651576806186646200137077327764687461160830931481432596423808))))) else (if b < 112 then (if b < 104 then (if b < 100 then (if b < 98 then (if b < 97 then 11266600109159700158106891142817197322542999543031654347492072117712252454768095753608939911933710455840714769691347899765383541836511957448668579630747531607221127007245929149455273325828015526702583840864396450517833131344536576 else 1270351962690550792170824826922642615184952658599935424053994333873228775260029718332112781466612625365419382287200913554264095460670134752839120406102844015974910110302336418650670724538329856363124633891116180788536675074582016) else (if b < 99 then 1200689652388598532530972249484718710239612756823621260914449002146726289801691469111749528305319307452627521054752186324050406358940950421045422324286343883346899127526052107472197571823999066409450879089074106605347550439508288832 else 2906411235921530436184964706229049379817000990560732449948293219843740964999293547460991833322073354775473111885914047947284945680775345254839954251886968250576957740845484247346294902096036516298635073658849310253550961795539904)) else (if b < 102 then (if b < 101 then 1335868361305858735127300473807403794211644762404304348658692634235840571499339238120779580127877315337327529282795761613086730527288443325308808702075662584209813082628375262009849541222959450494854409295245045521494810252289280 else 5205037506974204632052170594527657250932968122972613525263976376299389643513622081144244737891629013825177475090488772209187930476557856050298104201769870509932797038289944776402764347932138446003631011859833770643374600555079232) else (if b < 103 then 2138721883729731178161923295354410996213633675348731569206542406636791727564893005969679759701334879664064350372047989529354795242369595056746294042574588075014647871165174238403644536707041336113823003050197586243249058200167424 else 1342160899793628275813637601043657971255799026678659863668566807561400456486131937976747108194632469913751529575340495553797630854657443704638834631026731988403174890720371907598558530425072033081680445742139008708666126090905184))) else (if b < 108 then (if b < 106 then (if b < 105 then 1273481705124769893919302047527542869296229372390650224530196162680213228566235546026252363546550064883047279325317468944041132599493597989750231649760653324153289085804752175945813419695865993654233874996921383874371582858444678656 else 1285613713910339740096015811894164596869090537228202358685587111719638326969378422211881024227103397213195584508261603484749911746094968515079229498604518251414359733911155659588824566380263211158386916254892628469627344540517016320) else (if b < 107 then 1316990756867527241521798634793923004307749998122741393775401405186544161341428108546900421363039339370037599390052187281018967061957024636849388095678718050346593772241621047653973318561566426806082729670316673126809070452352640 else 2150566659420263906345942665377599975572759020113636797735954499651056074642564275242953375687624434102557516580104423802098375999848534701930027518888801784962837365354200194180888472756411388487960041753555102864275369451595424)) else (if b < 110 then (if b < 109 then 4461777996271447934064134512812915419303642901157981472026331563662394778332938557837201049144980045661711575169066854275503645609228524568354563706035470529392917519622827743300661456910672768412244854645199718092387754660865152 else 1332537022230369689195461222003616016604423036238708398363518328020031793151217216501328124917413508219777556634268491654215127018294972572766460515186595967064804935957901649148251679300614030257806900894415901501494682340828864) else (if b < 111 then 20406323111162787222589792752923949192532204562341019149719599561725847558866966109003575354573554202490353380549512512013151004906301239313079344057103101193476290439784250871319497476672863828411374360505907238153707851689764096 else 1358405766648110899068491956921763850874067442395530474527637495075000593058385022946517810953376167177518478302350281825610925783407279865010204782068507966931363056356029071629565647408273053539962201142716250797622440234670105728)))) else (if b < 120 then (if b < 116 then (if b < 114 then (if b < 113 then 1314769862103303895799301791932674847978334674634428603812006892702958706573054687365162783443694714074100610927892719131592702184198915272330138959022573587497906167321702156902984045941355039490264099546228075228009394241283584 else 2941945559805192530519764291086106159474092061957427483572817308752683038339659580058699433451170336026477259510292844580671871060075105000130858618339457899712864356700171712839373285221940984075608534861886234214216811927316224) else (if b < 115 then 5240571825181720070006178858349407693756186106799962312847903435673823841453832922276914231277358706801424106344285358528487926125605934037726981840373302821568368010576438846380005297514482741525430904725194555955613977376990336 else 1365850443601267957873322744741427669322636851427128330383905094215483895665404370398064366397379590767489028539126201474688280945121931809993435463078578963487974806159424342471532210754555684602812930819450256141677007950849408)) else (if b < 118 then (if b < 117 then 7528093622681949137069922021489904308271526304739972777139299935831284850840747445233618843357544553649833977965510849005611364081536747530760191713637881105558279605166114969993164889188498010087836749989485394377538649861400320 else 2172775606625631588810538616035467504846196417593264372074078889022971214793647713953743201677270126967785937341910389360177237389770676361169070486181564628323753611243596935671084388467339216018453490682976032553008899553240192) else (if b < 119 then 1366960893672455229792958197921782924723412482336419247405003117044111071070969852317340151991724025157136039771560961710430943786491458432322431317983994641324862889671949323902364749822868310944654049873278726325991090474198848 else 4491389933379881764951550608550230608832964916314140169279001989139541628160611668869527108006393064809003567475461832968123997181229348684817617074266969440868261865422364477086583374520125513366464887932038085237823549380503040))) else (if b < 124 then (if b < 122 then (if b < 121 then 2956381372461755845726221980750764836648570828761616222401306626025282180759501825528637898059839839961618790606696572528321498845332653843615582141101816746168550421851621245544190853377526427015807328079737551629854236890637312 else 1377695220511390348967883539607262565395672986774274474537078235684827066746004914215284187135118975993188775358186269105180984327852092697893742168989413443590504299655186261189142331421041374894945219765785165581547061735597792) else (if b < 123 then 2186100979211339337344802300321807042978003604417219676619387880434452666135713184504278696802726200330969565353753128982014580252137772288891780258069384770417635208202519245734833635309272864994396192316717471858692681380145024 else 1503989872121154809318776394528153536427782369115922153669572291057576559509885262589539553365335574168106065306854802463054425795955617102914972871397670776282468215500307173344708999585350473161124860130632461810416982444524709120)) else (if b < 126 then (if b < 125 then 1370292237624171608406961552743144854612664603911626801723693091538903758864533288545268841871345829212569867924280462763931023368255979989021882288033042438771932431099273273411204930429805871782704086844751529343710578130036608 else 11349513523329293877616714945069793699229058691887204738085171652619912037869177141174771363119902500916876610057981679669596552031072098570719797355511530661405933714460418414290040172784515551387158841037228646373429870139024960) else (if b < 127 then 6795938586100380187477879921274904834787030970289963783699709964079927785928520855310406373412167890815870020649509142901684364188221227546168345596844421041265985805907545101510380258926674626528191078731580758419160779139851392 else 1297002704083734485551035875449282897884957091307405059838278867566286962046163384717284134928849817571658074163794738353037262466263002666123058702587303850008971373657072810864689165656899746982334293054184793400503217495746528)))))))

def tabCell (n : ℕ) : ℕ := (phiWord (n/32) >>> (24*(n%32))) % 16777216
def smallPhi (n : ℕ) : ℕ := tabCell n % 4096

private def primeCheck (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 4096) && every 2 (fun x => decide (¬x∣p)) (min 62 (p-2))

private theorem primeCheck_prime (p : ℕ) (hc : primeCheck p=true) : p.Prime := by
  simp only [primeCheck,Bool.and_eq_true_eq_eq_true_and_eq_true,decide_eq_true_eq,every_spec] at hc
  obtain ⟨⟨hp,hu⟩,checks⟩ := hc
  refine Nat.prime_def_le_sqrt.mpr ⟨hp,?_⟩
  intro x hx hs
  have hs1 := Nat.sqrt_lt_self (show 1<p by omega)
  have hs2 := Nat.sqrt_le p
  have hs3 : p.sqrt<64 := by nlinarith
  exact checks x hx (by omega)

private def checkPhi (n : ℕ) : Bool :=
  if n<2 then smallPhi n == n else
  let p := tabCell n / 4096
  let q := n/p
  primeCheck p && decide (q<n ∧ p*q=n ∧ smallPhi n =
    (if p∣q then p else p-1)*smallPhi q)

private theorem phiBlock0 : every 0 checkPhi 32 = true := by decide +kernel
private theorem phiBlock32 : every 32 checkPhi 32 = true := by decide +kernel
private theorem phiBlock64 : every 64 checkPhi 32 = true := by decide +kernel
private theorem phiBlock96 : every 96 checkPhi 32 = true := by decide +kernel
private theorem phiBlock128 : every 128 checkPhi 32 = true := by decide +kernel
private theorem phiBlock160 : every 160 checkPhi 32 = true := by decide +kernel
private theorem phiBlock192 : every 192 checkPhi 32 = true := by decide +kernel
private theorem phiBlock224 : every 224 checkPhi 32 = true := by decide +kernel
private theorem phiBlock256 : every 256 checkPhi 32 = true := by decide +kernel
private theorem phiBlock288 : every 288 checkPhi 32 = true := by decide +kernel
private theorem phiBlock320 : every 320 checkPhi 32 = true := by decide +kernel
private theorem phiBlock352 : every 352 checkPhi 32 = true := by decide +kernel
private theorem phiBlock384 : every 384 checkPhi 32 = true := by decide +kernel
private theorem phiBlock416 : every 416 checkPhi 32 = true := by decide +kernel
private theorem phiBlock448 : every 448 checkPhi 32 = true := by decide +kernel
private theorem phiBlock480 : every 480 checkPhi 32 = true := by decide +kernel
private theorem phiBlock512 : every 512 checkPhi 32 = true := by decide +kernel
private theorem phiBlock544 : every 544 checkPhi 32 = true := by decide +kernel
private theorem phiBlock576 : every 576 checkPhi 32 = true := by decide +kernel
private theorem phiBlock608 : every 608 checkPhi 32 = true := by decide +kernel
private theorem phiBlock640 : every 640 checkPhi 32 = true := by decide +kernel
private theorem phiBlock672 : every 672 checkPhi 32 = true := by decide +kernel
private theorem phiBlock704 : every 704 checkPhi 32 = true := by decide +kernel
private theorem phiBlock736 : every 736 checkPhi 32 = true := by decide +kernel
private theorem phiBlock768 : every 768 checkPhi 32 = true := by decide +kernel
private theorem phiBlock800 : every 800 checkPhi 32 = true := by decide +kernel
private theorem phiBlock832 : every 832 checkPhi 32 = true := by decide +kernel
private theorem phiBlock864 : every 864 checkPhi 32 = true := by decide +kernel
private theorem phiBlock896 : every 896 checkPhi 32 = true := by decide +kernel
private theorem phiBlock928 : every 928 checkPhi 32 = true := by decide +kernel
private theorem phiBlock960 : every 960 checkPhi 32 = true := by decide +kernel
private theorem phiBlock992 : every 992 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1024 : every 1024 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1056 : every 1056 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1088 : every 1088 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1120 : every 1120 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1152 : every 1152 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1184 : every 1184 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1216 : every 1216 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1248 : every 1248 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1280 : every 1280 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1312 : every 1312 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1344 : every 1344 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1376 : every 1376 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1408 : every 1408 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1440 : every 1440 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1472 : every 1472 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1504 : every 1504 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1536 : every 1536 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1568 : every 1568 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1600 : every 1600 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1632 : every 1632 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1664 : every 1664 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1696 : every 1696 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1728 : every 1728 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1760 : every 1760 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1792 : every 1792 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1824 : every 1824 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1856 : every 1856 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1888 : every 1888 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1920 : every 1920 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1952 : every 1952 checkPhi 32 = true := by decide +kernel
private theorem phiBlock1984 : every 1984 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2016 : every 2016 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2048 : every 2048 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2080 : every 2080 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2112 : every 2112 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2144 : every 2144 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2176 : every 2176 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2208 : every 2208 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2240 : every 2240 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2272 : every 2272 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2304 : every 2304 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2336 : every 2336 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2368 : every 2368 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2400 : every 2400 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2432 : every 2432 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2464 : every 2464 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2496 : every 2496 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2528 : every 2528 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2560 : every 2560 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2592 : every 2592 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2624 : every 2624 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2656 : every 2656 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2688 : every 2688 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2720 : every 2720 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2752 : every 2752 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2784 : every 2784 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2816 : every 2816 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2848 : every 2848 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2880 : every 2880 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2912 : every 2912 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2944 : every 2944 checkPhi 32 = true := by decide +kernel
private theorem phiBlock2976 : every 2976 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3008 : every 3008 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3040 : every 3040 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3072 : every 3072 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3104 : every 3104 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3136 : every 3136 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3168 : every 3168 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3200 : every 3200 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3232 : every 3232 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3264 : every 3264 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3296 : every 3296 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3328 : every 3328 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3360 : every 3360 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3392 : every 3392 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3424 : every 3424 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3456 : every 3456 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3488 : every 3488 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3520 : every 3520 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3552 : every 3552 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3584 : every 3584 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3616 : every 3616 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3648 : every 3648 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3680 : every 3680 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3712 : every 3712 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3744 : every 3744 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3776 : every 3776 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3808 : every 3808 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3840 : every 3840 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3872 : every 3872 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3904 : every 3904 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3936 : every 3936 checkPhi 32 = true := by decide +kernel
private theorem phiBlock3968 : every 3968 checkPhi 32 = true := by decide +kernel
private theorem phiBlock4000 : every 4000 checkPhi 32 = true := by decide +kernel
private theorem phiBlock4032 : every 4032 checkPhi 32 = true := by decide +kernel
private theorem phiBlock4064 : every 4064 checkPhi 32 = true := by decide +kernel

private theorem phi_checks (n : ℕ) (hn : n<4096) : checkPhi n=true := by
  by_cases hn2048 : n<2048
  · by_cases hn1024 : n<1024
    · by_cases hn512 : n<512
      · by_cases hn256 : n<256
        · by_cases hn128 : n<128
          · by_cases hn64 : n<64
            · by_cases hn32 : n<32
              · exact (every_spec 0 checkPhi 32).mp phiBlock0 n (by omega) (by omega)
              · exact (every_spec 32 checkPhi 32).mp phiBlock32 n (by omega) (by omega)
            · by_cases hn96 : n<96
              · exact (every_spec 64 checkPhi 32).mp phiBlock64 n (by omega) (by omega)
              · exact (every_spec 96 checkPhi 32).mp phiBlock96 n (by omega) (by omega)
          · by_cases hn192 : n<192
            · by_cases hn160 : n<160
              · exact (every_spec 128 checkPhi 32).mp phiBlock128 n (by omega) (by omega)
              · exact (every_spec 160 checkPhi 32).mp phiBlock160 n (by omega) (by omega)
            · by_cases hn224 : n<224
              · exact (every_spec 192 checkPhi 32).mp phiBlock192 n (by omega) (by omega)
              · exact (every_spec 224 checkPhi 32).mp phiBlock224 n (by omega) (by omega)
        · by_cases hn384 : n<384
          · by_cases hn320 : n<320
            · by_cases hn288 : n<288
              · exact (every_spec 256 checkPhi 32).mp phiBlock256 n (by omega) (by omega)
              · exact (every_spec 288 checkPhi 32).mp phiBlock288 n (by omega) (by omega)
            · by_cases hn352 : n<352
              · exact (every_spec 320 checkPhi 32).mp phiBlock320 n (by omega) (by omega)
              · exact (every_spec 352 checkPhi 32).mp phiBlock352 n (by omega) (by omega)
          · by_cases hn448 : n<448
            · by_cases hn416 : n<416
              · exact (every_spec 384 checkPhi 32).mp phiBlock384 n (by omega) (by omega)
              · exact (every_spec 416 checkPhi 32).mp phiBlock416 n (by omega) (by omega)
            · by_cases hn480 : n<480
              · exact (every_spec 448 checkPhi 32).mp phiBlock448 n (by omega) (by omega)
              · exact (every_spec 480 checkPhi 32).mp phiBlock480 n (by omega) (by omega)
      · by_cases hn768 : n<768
        · by_cases hn640 : n<640
          · by_cases hn576 : n<576
            · by_cases hn544 : n<544
              · exact (every_spec 512 checkPhi 32).mp phiBlock512 n (by omega) (by omega)
              · exact (every_spec 544 checkPhi 32).mp phiBlock544 n (by omega) (by omega)
            · by_cases hn608 : n<608
              · exact (every_spec 576 checkPhi 32).mp phiBlock576 n (by omega) (by omega)
              · exact (every_spec 608 checkPhi 32).mp phiBlock608 n (by omega) (by omega)
          · by_cases hn704 : n<704
            · by_cases hn672 : n<672
              · exact (every_spec 640 checkPhi 32).mp phiBlock640 n (by omega) (by omega)
              · exact (every_spec 672 checkPhi 32).mp phiBlock672 n (by omega) (by omega)
            · by_cases hn736 : n<736
              · exact (every_spec 704 checkPhi 32).mp phiBlock704 n (by omega) (by omega)
              · exact (every_spec 736 checkPhi 32).mp phiBlock736 n (by omega) (by omega)
        · by_cases hn896 : n<896
          · by_cases hn832 : n<832
            · by_cases hn800 : n<800
              · exact (every_spec 768 checkPhi 32).mp phiBlock768 n (by omega) (by omega)
              · exact (every_spec 800 checkPhi 32).mp phiBlock800 n (by omega) (by omega)
            · by_cases hn864 : n<864
              · exact (every_spec 832 checkPhi 32).mp phiBlock832 n (by omega) (by omega)
              · exact (every_spec 864 checkPhi 32).mp phiBlock864 n (by omega) (by omega)
          · by_cases hn960 : n<960
            · by_cases hn928 : n<928
              · exact (every_spec 896 checkPhi 32).mp phiBlock896 n (by omega) (by omega)
              · exact (every_spec 928 checkPhi 32).mp phiBlock928 n (by omega) (by omega)
            · by_cases hn992 : n<992
              · exact (every_spec 960 checkPhi 32).mp phiBlock960 n (by omega) (by omega)
              · exact (every_spec 992 checkPhi 32).mp phiBlock992 n (by omega) (by omega)
    · by_cases hn1536 : n<1536
      · by_cases hn1280 : n<1280
        · by_cases hn1152 : n<1152
          · by_cases hn1088 : n<1088
            · by_cases hn1056 : n<1056
              · exact (every_spec 1024 checkPhi 32).mp phiBlock1024 n (by omega) (by omega)
              · exact (every_spec 1056 checkPhi 32).mp phiBlock1056 n (by omega) (by omega)
            · by_cases hn1120 : n<1120
              · exact (every_spec 1088 checkPhi 32).mp phiBlock1088 n (by omega) (by omega)
              · exact (every_spec 1120 checkPhi 32).mp phiBlock1120 n (by omega) (by omega)
          · by_cases hn1216 : n<1216
            · by_cases hn1184 : n<1184
              · exact (every_spec 1152 checkPhi 32).mp phiBlock1152 n (by omega) (by omega)
              · exact (every_spec 1184 checkPhi 32).mp phiBlock1184 n (by omega) (by omega)
            · by_cases hn1248 : n<1248
              · exact (every_spec 1216 checkPhi 32).mp phiBlock1216 n (by omega) (by omega)
              · exact (every_spec 1248 checkPhi 32).mp phiBlock1248 n (by omega) (by omega)
        · by_cases hn1408 : n<1408
          · by_cases hn1344 : n<1344
            · by_cases hn1312 : n<1312
              · exact (every_spec 1280 checkPhi 32).mp phiBlock1280 n (by omega) (by omega)
              · exact (every_spec 1312 checkPhi 32).mp phiBlock1312 n (by omega) (by omega)
            · by_cases hn1376 : n<1376
              · exact (every_spec 1344 checkPhi 32).mp phiBlock1344 n (by omega) (by omega)
              · exact (every_spec 1376 checkPhi 32).mp phiBlock1376 n (by omega) (by omega)
          · by_cases hn1472 : n<1472
            · by_cases hn1440 : n<1440
              · exact (every_spec 1408 checkPhi 32).mp phiBlock1408 n (by omega) (by omega)
              · exact (every_spec 1440 checkPhi 32).mp phiBlock1440 n (by omega) (by omega)
            · by_cases hn1504 : n<1504
              · exact (every_spec 1472 checkPhi 32).mp phiBlock1472 n (by omega) (by omega)
              · exact (every_spec 1504 checkPhi 32).mp phiBlock1504 n (by omega) (by omega)
      · by_cases hn1792 : n<1792
        · by_cases hn1664 : n<1664
          · by_cases hn1600 : n<1600
            · by_cases hn1568 : n<1568
              · exact (every_spec 1536 checkPhi 32).mp phiBlock1536 n (by omega) (by omega)
              · exact (every_spec 1568 checkPhi 32).mp phiBlock1568 n (by omega) (by omega)
            · by_cases hn1632 : n<1632
              · exact (every_spec 1600 checkPhi 32).mp phiBlock1600 n (by omega) (by omega)
              · exact (every_spec 1632 checkPhi 32).mp phiBlock1632 n (by omega) (by omega)
          · by_cases hn1728 : n<1728
            · by_cases hn1696 : n<1696
              · exact (every_spec 1664 checkPhi 32).mp phiBlock1664 n (by omega) (by omega)
              · exact (every_spec 1696 checkPhi 32).mp phiBlock1696 n (by omega) (by omega)
            · by_cases hn1760 : n<1760
              · exact (every_spec 1728 checkPhi 32).mp phiBlock1728 n (by omega) (by omega)
              · exact (every_spec 1760 checkPhi 32).mp phiBlock1760 n (by omega) (by omega)
        · by_cases hn1920 : n<1920
          · by_cases hn1856 : n<1856
            · by_cases hn1824 : n<1824
              · exact (every_spec 1792 checkPhi 32).mp phiBlock1792 n (by omega) (by omega)
              · exact (every_spec 1824 checkPhi 32).mp phiBlock1824 n (by omega) (by omega)
            · by_cases hn1888 : n<1888
              · exact (every_spec 1856 checkPhi 32).mp phiBlock1856 n (by omega) (by omega)
              · exact (every_spec 1888 checkPhi 32).mp phiBlock1888 n (by omega) (by omega)
          · by_cases hn1984 : n<1984
            · by_cases hn1952 : n<1952
              · exact (every_spec 1920 checkPhi 32).mp phiBlock1920 n (by omega) (by omega)
              · exact (every_spec 1952 checkPhi 32).mp phiBlock1952 n (by omega) (by omega)
            · by_cases hn2016 : n<2016
              · exact (every_spec 1984 checkPhi 32).mp phiBlock1984 n (by omega) (by omega)
              · exact (every_spec 2016 checkPhi 32).mp phiBlock2016 n (by omega) (by omega)
  · by_cases hn3072 : n<3072
    · by_cases hn2560 : n<2560
      · by_cases hn2304 : n<2304
        · by_cases hn2176 : n<2176
          · by_cases hn2112 : n<2112
            · by_cases hn2080 : n<2080
              · exact (every_spec 2048 checkPhi 32).mp phiBlock2048 n (by omega) (by omega)
              · exact (every_spec 2080 checkPhi 32).mp phiBlock2080 n (by omega) (by omega)
            · by_cases hn2144 : n<2144
              · exact (every_spec 2112 checkPhi 32).mp phiBlock2112 n (by omega) (by omega)
              · exact (every_spec 2144 checkPhi 32).mp phiBlock2144 n (by omega) (by omega)
          · by_cases hn2240 : n<2240
            · by_cases hn2208 : n<2208
              · exact (every_spec 2176 checkPhi 32).mp phiBlock2176 n (by omega) (by omega)
              · exact (every_spec 2208 checkPhi 32).mp phiBlock2208 n (by omega) (by omega)
            · by_cases hn2272 : n<2272
              · exact (every_spec 2240 checkPhi 32).mp phiBlock2240 n (by omega) (by omega)
              · exact (every_spec 2272 checkPhi 32).mp phiBlock2272 n (by omega) (by omega)
        · by_cases hn2432 : n<2432
          · by_cases hn2368 : n<2368
            · by_cases hn2336 : n<2336
              · exact (every_spec 2304 checkPhi 32).mp phiBlock2304 n (by omega) (by omega)
              · exact (every_spec 2336 checkPhi 32).mp phiBlock2336 n (by omega) (by omega)
            · by_cases hn2400 : n<2400
              · exact (every_spec 2368 checkPhi 32).mp phiBlock2368 n (by omega) (by omega)
              · exact (every_spec 2400 checkPhi 32).mp phiBlock2400 n (by omega) (by omega)
          · by_cases hn2496 : n<2496
            · by_cases hn2464 : n<2464
              · exact (every_spec 2432 checkPhi 32).mp phiBlock2432 n (by omega) (by omega)
              · exact (every_spec 2464 checkPhi 32).mp phiBlock2464 n (by omega) (by omega)
            · by_cases hn2528 : n<2528
              · exact (every_spec 2496 checkPhi 32).mp phiBlock2496 n (by omega) (by omega)
              · exact (every_spec 2528 checkPhi 32).mp phiBlock2528 n (by omega) (by omega)
      · by_cases hn2816 : n<2816
        · by_cases hn2688 : n<2688
          · by_cases hn2624 : n<2624
            · by_cases hn2592 : n<2592
              · exact (every_spec 2560 checkPhi 32).mp phiBlock2560 n (by omega) (by omega)
              · exact (every_spec 2592 checkPhi 32).mp phiBlock2592 n (by omega) (by omega)
            · by_cases hn2656 : n<2656
              · exact (every_spec 2624 checkPhi 32).mp phiBlock2624 n (by omega) (by omega)
              · exact (every_spec 2656 checkPhi 32).mp phiBlock2656 n (by omega) (by omega)
          · by_cases hn2752 : n<2752
            · by_cases hn2720 : n<2720
              · exact (every_spec 2688 checkPhi 32).mp phiBlock2688 n (by omega) (by omega)
              · exact (every_spec 2720 checkPhi 32).mp phiBlock2720 n (by omega) (by omega)
            · by_cases hn2784 : n<2784
              · exact (every_spec 2752 checkPhi 32).mp phiBlock2752 n (by omega) (by omega)
              · exact (every_spec 2784 checkPhi 32).mp phiBlock2784 n (by omega) (by omega)
        · by_cases hn2944 : n<2944
          · by_cases hn2880 : n<2880
            · by_cases hn2848 : n<2848
              · exact (every_spec 2816 checkPhi 32).mp phiBlock2816 n (by omega) (by omega)
              · exact (every_spec 2848 checkPhi 32).mp phiBlock2848 n (by omega) (by omega)
            · by_cases hn2912 : n<2912
              · exact (every_spec 2880 checkPhi 32).mp phiBlock2880 n (by omega) (by omega)
              · exact (every_spec 2912 checkPhi 32).mp phiBlock2912 n (by omega) (by omega)
          · by_cases hn3008 : n<3008
            · by_cases hn2976 : n<2976
              · exact (every_spec 2944 checkPhi 32).mp phiBlock2944 n (by omega) (by omega)
              · exact (every_spec 2976 checkPhi 32).mp phiBlock2976 n (by omega) (by omega)
            · by_cases hn3040 : n<3040
              · exact (every_spec 3008 checkPhi 32).mp phiBlock3008 n (by omega) (by omega)
              · exact (every_spec 3040 checkPhi 32).mp phiBlock3040 n (by omega) (by omega)
    · by_cases hn3584 : n<3584
      · by_cases hn3328 : n<3328
        · by_cases hn3200 : n<3200
          · by_cases hn3136 : n<3136
            · by_cases hn3104 : n<3104
              · exact (every_spec 3072 checkPhi 32).mp phiBlock3072 n (by omega) (by omega)
              · exact (every_spec 3104 checkPhi 32).mp phiBlock3104 n (by omega) (by omega)
            · by_cases hn3168 : n<3168
              · exact (every_spec 3136 checkPhi 32).mp phiBlock3136 n (by omega) (by omega)
              · exact (every_spec 3168 checkPhi 32).mp phiBlock3168 n (by omega) (by omega)
          · by_cases hn3264 : n<3264
            · by_cases hn3232 : n<3232
              · exact (every_spec 3200 checkPhi 32).mp phiBlock3200 n (by omega) (by omega)
              · exact (every_spec 3232 checkPhi 32).mp phiBlock3232 n (by omega) (by omega)
            · by_cases hn3296 : n<3296
              · exact (every_spec 3264 checkPhi 32).mp phiBlock3264 n (by omega) (by omega)
              · exact (every_spec 3296 checkPhi 32).mp phiBlock3296 n (by omega) (by omega)
        · by_cases hn3456 : n<3456
          · by_cases hn3392 : n<3392
            · by_cases hn3360 : n<3360
              · exact (every_spec 3328 checkPhi 32).mp phiBlock3328 n (by omega) (by omega)
              · exact (every_spec 3360 checkPhi 32).mp phiBlock3360 n (by omega) (by omega)
            · by_cases hn3424 : n<3424
              · exact (every_spec 3392 checkPhi 32).mp phiBlock3392 n (by omega) (by omega)
              · exact (every_spec 3424 checkPhi 32).mp phiBlock3424 n (by omega) (by omega)
          · by_cases hn3520 : n<3520
            · by_cases hn3488 : n<3488
              · exact (every_spec 3456 checkPhi 32).mp phiBlock3456 n (by omega) (by omega)
              · exact (every_spec 3488 checkPhi 32).mp phiBlock3488 n (by omega) (by omega)
            · by_cases hn3552 : n<3552
              · exact (every_spec 3520 checkPhi 32).mp phiBlock3520 n (by omega) (by omega)
              · exact (every_spec 3552 checkPhi 32).mp phiBlock3552 n (by omega) (by omega)
      · by_cases hn3840 : n<3840
        · by_cases hn3712 : n<3712
          · by_cases hn3648 : n<3648
            · by_cases hn3616 : n<3616
              · exact (every_spec 3584 checkPhi 32).mp phiBlock3584 n (by omega) (by omega)
              · exact (every_spec 3616 checkPhi 32).mp phiBlock3616 n (by omega) (by omega)
            · by_cases hn3680 : n<3680
              · exact (every_spec 3648 checkPhi 32).mp phiBlock3648 n (by omega) (by omega)
              · exact (every_spec 3680 checkPhi 32).mp phiBlock3680 n (by omega) (by omega)
          · by_cases hn3776 : n<3776
            · by_cases hn3744 : n<3744
              · exact (every_spec 3712 checkPhi 32).mp phiBlock3712 n (by omega) (by omega)
              · exact (every_spec 3744 checkPhi 32).mp phiBlock3744 n (by omega) (by omega)
            · by_cases hn3808 : n<3808
              · exact (every_spec 3776 checkPhi 32).mp phiBlock3776 n (by omega) (by omega)
              · exact (every_spec 3808 checkPhi 32).mp phiBlock3808 n (by omega) (by omega)
        · by_cases hn3968 : n<3968
          · by_cases hn3904 : n<3904
            · by_cases hn3872 : n<3872
              · exact (every_spec 3840 checkPhi 32).mp phiBlock3840 n (by omega) (by omega)
              · exact (every_spec 3872 checkPhi 32).mp phiBlock3872 n (by omega) (by omega)
            · by_cases hn3936 : n<3936
              · exact (every_spec 3904 checkPhi 32).mp phiBlock3904 n (by omega) (by omega)
              · exact (every_spec 3936 checkPhi 32).mp phiBlock3936 n (by omega) (by omega)
          · by_cases hn4032 : n<4032
            · by_cases hn4000 : n<4000
              · exact (every_spec 3968 checkPhi 32).mp phiBlock3968 n (by omega) (by omega)
              · exact (every_spec 4000 checkPhi 32).mp phiBlock4000 n (by omega) (by omega)
            · by_cases hn4064 : n<4064
              · exact (every_spec 4032 checkPhi 32).mp phiBlock4032 n (by omega) (by omega)
              · exact (every_spec 4064 checkPhi 32).mp phiBlock4064 n (by omega) (by omega)

theorem smallPhi_eq (n : ℕ) (hn : n<4096) : smallPhi n=n.totient := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hh := phi_checks n hn
    unfold checkPhi at hh
    split at hh
    next h =>
      interval_cases n <;> decide +kernel
    next h =>
      simp only [Bool.and_eq_true_eq_eq_true_and_eq_true,decide_eq_true_eq] at hh
      obtain ⟨hpc,hlt,hpq,he⟩ := hh
      have hp := primeCheck_prime _ hpc
      rw [he,ih _ hlt (by omega)]
      conv_rhs => rw [←hpq]
      split
      next hdiv => exact (Nat.totient_mul_of_prime_of_dvd hp hdiv).symm
      next hdiv => exact (Nat.totient_mul_of_prime_of_not_dvd hp hdiv).symm

def quickPhi (n : ℕ) : ℕ := if n<4096 then smallPhi n else n.totient

theorem quickPhi_eq (n : ℕ) : quickPhi n=n.totient := by
  unfold quickPhi
  split
  next h => exact smallPhi_eq n h
  next => rfl

theorem phi_lcm_mul (a b : ℕ) (ha : 0<a) :
    (a.lcm b).totient*(a.gcd b).totient=a.totient*b.totient := by
  have hg : 0<a.gcd b := Nat.gcd_pos_of_pos_left _ ha
  have hgl : a.gcd b ∣ a.lcm b := (Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b)
  have h₁ := Nat.totient_gcd_mul_totient_mul (a.gcd b) (a.lcm b)
  rw [Nat.gcd_eq_left hgl,Nat.gcd_mul_lcm] at h₁
  have h₂ := Nat.totient_gcd_mul_totient_mul a b
  exact Nat.eq_of_mul_eq_mul_right hg (by rw [mul_comm (a.lcm b).totient,←h₁,h₂])

/-- The supplied small values suffice even when the common grid is very large. -/
def jointPhi (phiA b a : ℕ) : ℕ := phiA*quickPhi b / quickPhi (a.gcd b)

theorem jointPhi_eq (a b : ℕ) (ha : 0<a) :
    jointPhi a.totient b a=(a.lcm b).totient := by
  unfold jointPhi
  rw [quickPhi_eq,quickPhi_eq,←phi_lcm_mul a b ha,Nat.mul_div_cancel _ (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left _ ha))]

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

private def witnessPart0 (id : ℕ) : ℕ := if id < 12979816 then (if id < 12974413 then (if id < 12972608 then (if id < 12969007 then (if id = 12967205 then 3127011189719040 else 0) else (if id = 12969007 then 1143492161044480 else 0)) else (if id < 12974410 then (if id = 12972608 then 1429365201305600 else 0) else (if id = 12974410 then 2001111281827840 else 0))) else (if id < 12978014 then (if id < 12978011 then (if id = 12974413 then 1992315155251200 else 0) else (if id = 12978011 then 2001111281827840 else 0)) else (if id < 12978017 then (if id = 12978014 then 3144603442872320 else 0) else (if id = 12978017 then 3127011189719040 else 0)))) else (if id < 13509007 then (if id < 12983420 then (if id < 12983414 then (if id = 12979816 then 2027499661557760 else 0) else (if id = 12983414 then 3144603442872320 else 0)) else (if id < 13509006 then (if id = 12983420 then 3127011189719040 else 0) else (if id = 13509006 then 33868222119330923151360 else 0))) else (if id < 13510807 then (if id < 13509011 then (if id = 13509007 then 14388460377493501378560 else 0) else (if id = 13509011 then 14831182235262631280640 else 0)) else (if id < 13512609 then (if id = 13510807 then 23980767295822502297600 else 0) else (if id = 13512609 then 23980767295822502297600 else 0))))
private def witnessPart1 (id : ℕ) : ℕ := if id < 13518011 then (if id < 13516211 then (if id < 13512617 then (if id < 13512613 then (if id = 13512610 then 80501591137668538040320 else 0) else (if id = 13512613 then 23833193343232792330240 else 0)) else (if id < 13516210 then (if id = 13512617 then 23833193343232792330240 else 0) else (if id = 13516210 then 33573074214151503216640 else 0))) else (if id < 13516215 then (if id < 13516214 then (if id = 13516211 then 23980767295822502297600 else 0) else (if id = 13516214 then 108983363987476120862720 else 0)) else (if id < 13516219 then (if id = 13516215 then 33573074214151503216640 else 0) else (if id = 13516219 then 33425500261561793249280 else 0)))) else (if id < 14050807 then (if id < 13523415 then (if id < 13519821 then (if id = 13518011 then 33573074214151503216640 else 0) else (if id = 13519821 then 24571063106181342167040 else 0)) else (if id < 13525215 then (if id = 13523415 then 33573074214151503216640 else 0) else (if id = 13525215 then 52757688050809505054720 else 0))) else (if id < 14050809 then (if id < 14050808 then (if id = 14050807 then 887815841314294001797409013760 else 0) else (if id = 14050808 then 880175367931905375453397647360 else 0)) else (if id < 14050813 then (if id = 14050809 then 1043583453117575571740149678080 else 0) else (if id = 14050813 then 563262717874848025079220797440 else 0))))
private def witnessPart2 (id : ℕ) : ℕ := if id < 14054414 then (if id < 14052618 then (if id < 14052608 then (if id < 14050819 then (if id = 14050814 then 1835865078260218947675591802880 else 0) else (if id = 14050819 then 563262717874848025079220797440 else 0)) else (if id < 14052616 then (if id = 14052608 then 885127180699163576426004480000 else 0) else (if id = 14052616 then 62054849654408326676480 else 0))) else (if id < 14054411 then (if id < 14054409 then (if id = 14052618 then 52757691195412573061120 else 0) else (if id = 14054409 then 563262798671589113018684538880 else 0)) else (if id < 14054412 then (if id = 14054411 then 563262751447924240341767290880 else 0) else (if id = 14054412 then 61907275138868696842240 else 0)))) else (if id < 14056212 then (if id < 14054422 then (if id < 14054417 then (if id = 14054414 then 62054849654408326676480 else 0) else (if id = 14054417 then 33573076215262546493440 else 0)) else (if id < 14054427 then (if id = 14054422 then 33573076215262546493440 else 0) else (if id = 14054427 then 33573076215262546493440 else 0))) else (if id < 14056222 then (if id < 14056216 then (if id = 14056212 then 563262717874848025079220797440 else 0) else (if id = 14056216 then 563262717874848025079220797440 else 0)) else (if id < 14056226 then (if id = 14056222 then 563262717874848025079220797440 else 0) else (if id = 14056226 then 563262717874848025079220797440 else 0))))
private def witnessPart3 (id : ℕ) : ℕ := if id < 14061618 then (if id < 14059828 then (if id < 14059818 then (if id < 14059814 then (if id = 14059812 then 2464738652232991889205717893120 else 0) else (if id = 14059814 then 724194966147331166153700802560 else 0)) else (if id < 14059824 then (if id = 14059818 then 1038631692960434050640486072320 else 0) else (if id = 14059824 then 1038631692960434050640486072320 else 0))) else (if id < 14061614 then (if id < 14061613 then (if id = 14059828 then 729146683139088981915804631040 else 0) else (if id = 14061613 then 1367923776983421419026368430080 else 0)) else (if id < 14061616 then (if id = 14061614 then 1360496165377057092062283038720 else 0) else (if id = 14061616 then 33868225246341806161920 else 0)))) else (if id < 14061626 then (if id < 14061621 then (if id < 14061619 then (if id = 14061618 then 33868225246341806161920 else 0) else (if id = 14061619 then 1043583486985800818081955840000 else 0)) else (if id < 14061623 then (if id = 14061621 then 62202424169947956510720 else 0) else (if id = 14061623 then 33868225246341806161920 else 0))) else (if id < 14061631 then (if id < 14061628 then (if id = 14061626 then 33868225246341806161920 else 0) else (if id = 14061628 then 52757691195412573061120 else 0)) else (if id < 14061633 then (if id = 14061631 then 33868225246341806161920 else 0) else (if id = 14061633 then 34015799761881435996160 else 0))))
private def witnessPart4 (id : ℕ) : ℕ := if id < 14065222 then (if id < 14063442 then (if id < 14063414 then (if id < 14061643 then (if id = 14061638 then 33868225246341806161920 else 0) else (if id = 14061643 then 33868225246341806161920 else 0)) else (if id < 14063424 then (if id = 14063414 then 724194966147331166153700802560 else 0) else (if id = 14063424 then 52462542164333313392640 else 0))) else (if id < 14065218 then (if id < 14065217 then (if id = 14063442 then 52757691195412573061120 else 0) else (if id = 14065217 then 724194966147331166153700802560 else 0)) else (if id < 14065221 then (if id = 14065218 then 885127180846738091965634314240 else 0) else (if id = 14065221 then 885127128089046896553061253120 else 0)))) else (if id < 14068818 then (if id < 14065236 then (if id < 14065227 then (if id = 14065222 then 724194922981947460816141025280 else 0) else (if id = 14065227 then 885127128089046896553061253120 else 0)) else (if id < 14065251 then (if id = 14065236 then 885127128089046896553061253120 else 0) else (if id = 14065251 then 887603008167617657102893056000 else 0))) else (if id < 14068827 then (if id < 14068824 then (if id = 14068818 then 885127180846738091965634314240 else 0) else (if id = 14068824 then 885127128089046896553061253120 else 0)) else (if id < 14068833 then (if id = 14068827 then 1043583505875266767152722739200 else 0) else (if id = 14068833 then 1046059333196146332289981480960 else 0))))
private def witnessPart5 (id : ℕ) : ℕ := if id < 14072422 then (if id < 14070636 then (if id < 14070618 then (if id < 14068854 then (if id = 14068839 then 885127128089046896553061253120 else 0) else (if id = 14068854 then 1043583453117575571740149678080 else 0)) else (if id < 14070624 then (if id = 14070618 then 885127180846738091965634314240 else 0) else (if id = 14070624 then 885127180994312607505264148480 else 0))) else (if id < 14072419 then (if id < 14070648 then (if id = 14070636 then 52905265710952202895360 else 0) else (if id = 14070648 then 52905265710952202895360 else 0)) else (if id < 14072421 then (if id = 14072419 then 885127180846738091965634314240 else 0) else (if id = 14072421 then 885127180846738091965634314240 else 0)))) else (if id < 14072429 then (if id < 14072426 then (if id < 14072424 then (if id = 14072422 then 1362972045603202368151744675840 else 0) else (if id = 14072424 then 52757691195412573061120 else 0)) else (if id < 14072427 then (if id = 14072426 then 885127209180937015571784663040 else 0) else (if id = 14072427 then 52757691195412573061120 else 0))) else (if id < 14072432 then (if id < 14072431 then (if id = 14072429 then 52757691195412573061120 else 0) else (if id = 14072431 then 885127190291471066501017763840 else 0)) else (if id < 14072434 then (if id = 14072432 then 52757691195412573061120 else 0) else (if id = 14072434 then 62202424169947956510720 else 0))))
private def witnessPart6 (id : ℕ) : ℕ := if id < 14072462 then (if id < 14072447 then (if id < 14072442 then (if id < 14072439 then (if id = 14072437 then 52757691195412573061120 else 0) else (if id = 14072439 then 81091890119018723409920 else 0)) else (if id < 14072444 then (if id = 14072442 then 52757691195412573061120 else 0) else (if id = 14072444 then 62645147716566846013440 else 0))) else (if id < 14072452 then (if id < 14072449 then (if id = 14072447 then 62202424169947956510720 else 0) else (if id = 14072449 then 62202424169947956510720 else 0)) else (if id < 14072457 then (if id = 14072452 then 81091890119018723409920 else 0) else (if id = 14072457 then 62202424169947956510720 else 0)))) else (if id < 14074266 then (if id < 14074236 then (if id < 14072467 then (if id = 14072462 then 62202424169947956510720 else 0) else (if id = 14072467 then 62202424169947956510720 else 0)) else (if id < 14074242 then (if id = 14074236 then 885127128089046896553061253120 else 0) else (if id = 14074242 then 887603008167617657102893056000 else 0))) else (if id < 14077824 then (if id < 14077822 then (if id = 14074266 then 1362971983253203682664158330880 else 0) else (if id = 14077822 then 1051011174592752487947998330880 else 0)) else (if id < 14077828 then (if id = 14077824 then 885127180846738091965634314240 else 0) else (if id = 14077828 then 885127128089046896553061253120 else 0))))
private def witnessPart7 (id : ℕ) : ℕ := if id < 14077874 then (if id < 14077848 then (if id < 14077838 then (if id < 14077834 then (if id = 14077832 then 1043583505875266767152722739200 else 0) else (if id = 14077834 then 885127128089046896553061253120 else 0)) else (if id < 14077844 then (if id = 14077838 then 1043583453117575571740149678080 else 0) else (if id = 14077844 then 1051011093353287853389645086720 else 0))) else (if id < 14077858 then (if id < 14077854 then (if id = 14077848 then 1043583453117575571740149678080 else 0) else (if id = 14077854 then 1043583453117575571740149678080 else 0)) else (if id < 14077864 then (if id = 14077858 then 1043583453117575571740149678080 else 0) else (if id = 14077864 then 1043583453117575571740149678080 else 0)))) else (if id < 14079639 then (if id < 14079633 then (if id < 14079624 then (if id = 14077874 then 1043583453117575571740149678080 else 0) else (if id = 14079624 then 1362972064492668317222511575040 else 0)) else (if id < 14079636 then (if id = 14079633 then 81239464634558353244160 else 0) else (if id = 14079636 then 81239464634558353244160 else 0))) else (if id < 14079651 then (if id < 14079648 then (if id = 14079639 then 1526380149973487544588523274240 else 0) else (if id = 14079648 then 81239464634558353244160 else 0)) else (if id < 14079663 then (if id = 14079651 then 90684197609093736693760 else 0) else (if id = 14079663 then 81239464634558353244160 else 0))))
private def witnessPart8 (id : ℕ) : ℕ := if id < 14083232 then (if id < 14083226 then (if id < 14081436 then (if id < 14081424 then (if id = 14079678 then 81534613665637612912640 else 0) else (if id = 14081424 then 887603060925308852515466117120 else 0)) else (if id < 14081442 then (if id = 14081436 then 885127190291471066501017763840 else 0) else (if id = 14081442 then 52757691195412573061120 else 0))) else (if id < 14083228 then (if id < 14083227 then (if id = 14083226 then 885127180846738091965634314240 else 0) else (if id = 14083227 then 885127181437036154124153651200 else 0)) else (if id < 14083231 then (if id = 14083228 then 887603060925308852515466117120 else 0) else (if id = 14083231 then 885127180846738091965634314240 else 0)))) else (if id < 14083238 then (if id < 14083236 then (if id < 14083233 then (if id = 14083232 then 885127128089046896553061253120 else 0) else (if id = 14083233 then 1362972064787817348301771243520 else 0)) else (if id < 14083237 then (if id = 14083236 then 885127128089046896553061253120 else 0) else (if id = 14083237 then 887603008167617657102893056000 else 0))) else (if id < 14083242 then (if id < 14083241 then (if id = 14083238 then 887603060925308852515466117120 else 0) else (if id = 14083241 then 885127128089046896553061253120 else 0)) else (if id < 14083256 then (if id = 14083242 then 887603008167617657102893056000 else 0) else (if id = 14083256 then 887603008167617657102893056000 else 0))))
private def witnessPart9 (id : ℕ) : ℕ := if id < 14090436 then (if id < 14086863 then (if id < 14086839 then (if id < 14086833 then (if id = 14086827 then 1518952480960852792713988014080 else 0) else (if id = 14086833 then 1526380159418220519123906723840 else 0)) else (if id < 14086842 then (if id = 14086839 then 885127128089046896553061253120 else 0) else (if id = 14086842 then 1518952480960852792713988014080 else 0))) else (if id < 14088634 then (if id < 14088628 then (if id = 14086863 then 1518952428203161597301414952960 else 0) else (if id = 14088628 then 885127180846738091965634314240 else 0)) else (if id < 14088638 then (if id = 14088634 then 885127181437036154124153651200 else 0) else (if id = 14088638 then 1835865131017910143088164864000 else 0)))) else (if id < 14092242 then (if id < 14090442 then (if id < 14090439 then (if id = 14090436 then 885127218625669990107168112640 else 0) else (if id = 14090439 then 90536623093554106859520 else 0)) else (if id < 14090451 then (if id = 14090442 then 52757691195412573061120 else 0) else (if id = 14090451 then 895030738939953032306495324160 else 0))) else (if id < 14097633 then (if id < 14095842 then (if id = 14092242 then 895030648403329938752388464640 else 0) else (if id = 14095842 then 1518952480960852792713988014080 else 0)) else (if id < 14099434 then (if id = 14097633 then 1528856030052058305138355077120 else 0) else (if id = 14099434 then 1528856039644365795213368360960 else 0))))
private def witnessPart10 (id : ℕ) : ℕ := if id < 14592622 then (if id < 14592611 then (if id < 14592609 then (if id < 14592608 then (if id = 14099442 then 1528856039496791279673738526720 else 0) else (if id = 14592608 then 6751608911194080818473579720874393600 else 0)) else (if id < 14592610 then (if id = 14592609 then 6749985916095275917089645228071321600 else 0) else (if id = 14592610 then 14849969015409607017597219501756907520 else 0))) else (if id < 14592616 then (if id < 14592615 then (if id = 14592611 then 6751608911194080818473579720874393600 else 0) else (if id = 14592615 then 17549963381847717384433077592985436160 else 0)) else (if id < 14592617 then (if id = 14592616 then 6749985916095275917089645228071321600 else 0) else (if id = 14592617 then 6749985916095275917089645228071321600 else 0)))) else (if id < 14594410 then (if id < 14592629 then (if id < 14592623 then (if id = 14592622 then 6916139415568390401202621110740582400 else 0) else (if id = 14592623 then 6749985916095275917089645228071321600 else 0)) else (if id < 14594409 then (if id = 14592629 then 6874601040700111780174377140073267200 else 0) else (if id = 14594409 then 6749985916095275917089645228071321600 else 0))) else (if id < 14594413 then (if id < 14594411 then (if id = 14594410 then 30800705864811006052920886379763466240 else 0) else (if id = 14594411 then 6749985916095275917089645228071321600 else 0)) else (if id < 14594417 then (if id = 14594413 then 402330512767750018707331481600 else 0) else (if id = 14594417 then 6749985916095275917089645228071321600 else 0))))
private def witnessPart11 (id : ℕ) : ℕ := if id < 14599813 then (if id < 14598013 then (if id < 14596213 then (if id < 14596211 then (if id = 14596210 then 9449980282533386283925503319299850240 else 0) else (if id = 14596211 then 6749985916095275917089645228071321600 else 0)) else (if id < 14598011 then (if id = 14596213 then 6749985916095275917089645228071321600 else 0) else (if id = 14598011 then 9449980845796104158775529509563924480 else 0))) else (if id < 14598017 then (if id < 14598014 then (if id = 14598013 then 9449980282533386283925503319299850240 else 0) else (if id = 14598014 then 25525332410044186053719939092985937920 else 0)) else (if id < 14598019 then (if id = 14598017 then 563262717874850026190264074240 else 0) else (if id = 14598019 then 9449980282533386283925503319299850240 else 0)))) else (if id < 14599819 then (if id < 14599815 then (if id < 14599814 then (if id = 14599813 then 6749986318425788684839663935402803200 else 0) else (if id = 14599814 then 6749985916095275917089645228071321600 else 0)) else (if id < 14599816 then (if id = 14599815 then 9449980282533386283925503319299850240 else 0) else (if id = 14599816 then 9408442309995620430647278055964016640 else 0))) else (if id < 14599821 then (if id < 14599820 then (if id = 14599819 then 6749986318425788684839663935402803200 else 0) else (if id = 14599820 then 9449980282533386283925503319299850240 else 0)) else (if id < 14599825 then (if id = 14599821 then 38651457814933256866781014674805882880 else 0) else (if id = 14599825 then 9449980282533386283925503319299850240 else 0))))
private def witnessPart12 (id : ℕ) : ℕ := if id < 15134412 then (if id < 14603420 then (if id < 14603414 then (if id < 14599849 then (if id = 14599826 then 9408441907665107662897259348632535040 else 0) else (if id = 14599849 then 17383809882374602900320101710316175360 else 0)) else (if id < 14603415 then (if id = 14603414 then 6874601443030624547924395847404748800 else 0) else (if id = 14603415 then 9449980282533386283925503319299850240 else 0))) else (if id < 15134409 then (if id < 14605215 then (if id = 14603420 then 14766892828935767650390757750686351360 else 0) else (if id = 14605215 then 14849969015409607017597219501756907520 else 0)) else (if id < 15134410 then (if id = 15134409 then 115363895916560264153262472709680649240576000 else 0) else (if id = 15134410 then 249201039694463789286967799329699525661818880 else 0)))) else (if id < 15136210 then (if id < 15134427 then (if id < 15134418 then (if id = 15134412 then 113245971711288320640611069353292460857753600 else 0) else (if id = 15134418 then 115336666573650566560130042941353244849602560 else 0)) else (if id < 15134433 then (if id = 15134427 then 116033564861104648533303034137373506180218880 else 0) else (if id = 15134433 then 116033564861104648533303034137373506180218880 else 0))) else (if id < 15136220 then (if id < 15136212 then (if id = 15136210 then 293802532749981912267051828417566527519457280 else 0) else (if id = 15136212 then 113245971711288722971147817869177625490227200 else 0)) else (if id < 15136222 then (if id = 15136220 then 251231832627197436456044172900251560070348800 else 0) else (if id = 15136222 then 1353068487805131651825218355200 else 0))))
private def witnessPart13 (id : ℕ) : ℕ := if id < 15138018 then (if id < 15138011 then (if id < 15136238 then (if id < 15136226 then (if id = 15136224 then 877699512276823768494925414400 else 0) else (if id = 15136226 then 877699512276823768494925414400 else 0)) else (if id < 15136240 then (if id = 15136238 then 877699512276823768494925414400 else 0) else (if id = 15136240 then 1046059395546141301428044431360 else 0))) else (if id < 15138013 then (if id < 15138012 then (if id = 15138011 then 203842761313371100056119964986067834640793600 else 0) else (if id = 15138012 then 650554574163722512076089536508146775785472000 else 0)) else (if id < 15138015 then (if id = 15138013 then 426850213215600604017925615388474210326937600 else 0) else (if id = 15138015 then 25483792981688934000830855771439759360 else 0)))) else (if id < 15139812 then (if id < 15138036 then (if id < 15138033 then (if id = 15138018 then 17508425894582509133446660672758743040 else 0) else (if id = 15138033 then 22866875364987380876052039775373230080 else 0)) else (if id < 15138039 then (if id = 15138036 then 14849969015409607017600364104824913920 else 0) else (if id = 15138039 then 14849969015409607017600364104824913920 else 0))) else (if id < 15139830 then (if id < 15139824 then (if id = 15139812 then 425456411531471987125874137978977723790131200 else 0) else (if id = 15139824 then 6999217518373435448395567941843681280 else 0)) else (if id < 15141613 then (if id = 15139830 then 17674578506452553247523214703827353600 else 0) else (if id = 15141613 then 247050465727809466794801522350658383845785600 else 0))))
private def witnessPart14 (id : ℕ) : ℕ := if id < 15143418 then (if id < 15141622 then (if id < 15141617 then (if id < 15141616 then (if id = 15141615 then 383642507243473011358912500144101206446571520 else 0) else (if id = 15141616 then 380854914093656210573134530355863119919841280 else 0)) else (if id < 15141620 then (if id = 15141617 then 247050457752441484657637715016610766618624000 else 0) else (if id = 15141620 then 885127180846734947362191441920 else 0))) else (if id < 15141630 then (if id < 15141625 then (if id = 15141622 then 380854914093656210573134530355863119919841280 else 0) else (if id = 15141625 then 885127180846734947362191441920 else 0)) else (if id < 15141665 then (if id = 15141630 then 885127180846734947362191441920 else 0) else (if id = 15141665 then 885127180846734947362191441920 else 0)))) else (if id < 15147020 then (if id < 15147016 then (if id < 15143430 then (if id = 15143418 then 247050473703177024318422871435284234642391040 else 0) else (if id = 15143430 then 249141137764834305409344352577243413887057920 else 0)) else (if id < 15147018 then (if id = 15147016 then 249141152739419330550968079998975642664960000 else 0) else (if id = 15147018 then 249141137764835665905500727620074106371440640 else 0))) else (if id < 15147026 then (if id < 15147024 then (if id = 15147020 then 249838051068410902265238845488855462391316480 else 0) else (if id = 15147024 then 249141152780956820292065854292835201060700160 else 0)) else (if id < 15147032 then (if id = 15147026 then 249141137764834305409344352577243413887057920 else 0) else (if id = 15147032 then 249141137764834305409344352577243413887057920 else 0))))
private def witnessPart15 (id : ℕ) : ℕ := if id < 15150630 then (if id < 15147048 then (if id < 15147040 then (if id < 15147038 then (if id = 15147034 then 249141152656341695687229991206414439299153920 else 0) else (if id = 15147038 then 249141152656341695687229991206414439299153920 else 0)) else (if id < 15147046 then (if id = 15147040 then 249141137764834305409344352577243413887057920 else 0) else (if id = 15147046 then 249141137764834305409344352577243413887057920 else 0))) else (if id < 15147068 then (if id < 15147062 then (if id = 15147048 then 249141137764834305409344352577243413887057920 else 0) else (if id = 15147062 then 249141137764834305409344352577243413887057920 else 0)) else (if id < 15147076 then (if id = 15147068 then 249141137764834305409344352577243413887057920 else 0) else (if id = 15147076 then 249141137764834305409344352577243413887057920 else 0)))) else (if id < 15152455 then (if id < 15152420 then (if id < 15150660 then (if id = 15150630 then 17508425894582509133446660672758743040 else 0) else (if id = 15150660 then 17508425006979438763407987021478625280 else 0)) else (if id < 15152430 then (if id = 15152420 then 293742643053403985553807450589286301267394560 else 0) else (if id = 15152430 then 14891507390277885638629171025412096000 else 0))) else (if id < 15154230 then (if id < 15152465 then (if id = 15152455 then 17549963381847717384436793942065807360 else 0) else (if id = 15152465 then 14974584140014442880686784866586460160 else 0)) else (if id < 15156024 then (if id = 15154230 then 294439526449350521268659150357234049510277120 else 0) else (if id = 15156024 then 293742628161896597751811335263841564943974400 else 0))))
private def witnessPart16 (id : ℕ) : ℕ := if id < 15676213 then (if id < 15159645 then (if id < 15156066 then (if id < 15156039 then (if id = 15156033 then 383642524793436554138844583987249214365368320 else 0) else (if id = 15156039 then 382945631905970158982496780322787199472107520 else 0)) else (if id < 15159630 then (if id = 15156066 then 383642507243472126231731653409153844255129600 else 0) else (if id = 15159630 then 295833340574222225519047693288696291001630720 else 0))) else (if id < 15676210 then (if id < 15166830 then (if id = 15159645 then 295833340574221179459652147147394862957199360 else 0) else (if id = 15166830 then 385733227755782221237124056897307641785876480 else 0)) else (if id < 15676211 then (if id = 15676210 then 2660572545523729600788014882861668765218469800837120 else 0) else (if id = 15676211 then 1912283664628724939701567722404291542816873346498560 else 0)))) else (if id < 15676230 then (if id < 15676215 then (if id < 15676214 then (if id = 15676213 then 1911644141666942092085847402520653271560578055536640 else 0) else (if id = 15676214 then 1936033066235345320562592285141885303655151028142080 else 0)) else (if id < 15676220 then (if id = 15676215 then 2660572545452935976961069404513445566205460578304000 else 0) else (if id = 15676220 then 2659932979942243311130706395543635095773797347491840 else 0))) else (if id < 15678012 then (if id < 15676255 then (if id = 15676230 then 2659932979942243311130706395543635095773797347491840 else 0) else (if id = 15676255 then 2718393045435479427858853788852286416560034816983040 else 0)) else (if id < 15678015 then (if id = 15678012 then 2659932979942252761110988928963492095491267912007680 else 0) else (if id = 15678015 then 2659932979942243311130706395543635095773797347491840 else 0))))
private def witnessPart17 (id : ℕ) : ℕ := if id < 16218012 then (if id < 15683415 then (if id < 15679821 then (if id < 15679815 then (if id = 15678021 then 4179894682766382346062538621568569436215967260344320 else 0) else (if id = 15679815 then 2659932979942252761110988928963492095491267912007680 else 0)) else (if id < 15681615 then (if id = 15679821 then 428244004556672788083255250859973194725457920 else 0) else (if id = 15681615 then 2659932979942243311130706395543635095773797347491840 else 0))) else (if id < 15687021 then (if id < 15685215 then (if id = 15683415 then 2659933138486613156914637825818989192101824156139520 else 0) else (if id = 15685215 then 4179894931907534960865859440572697301874295102504960 else 0)) else (if id < 16218011 then (if id = 15687021 then 4179894931907520110896844030912922016603984215408640 else 0) else (if id = 16218011 then 45225478567065791590070231155293084992468290641519290613760 else 0)))) else (if id < 16218016 then (if id < 16218014 then (if id < 16218013 then (if id = 16218012 then 45225478566426226041256490248939169861407708009676410716160 else 0) else (if id = 16218013 then 44652325234142383646351543536775860354411213464347757772800 else 0)) else (if id < 16218015 then (if id = 16218014 then 82877358851215259078024062867440215133042322602441993093120 else 0) else (if id = 16218015 then 44626270150014683555395065430617003426977683237986614640640 else 0))) else (if id < 16218021 then (if id < 16218017 then (if id = 16218016 then 44637000278733724719646884990513451134898112186757806817280 else 0) else (if id = 16218017 then 44646195252618485563489700903039361993383493366982853263360 else 0)) else (if id < 16218022 then (if id = 16218021 then 70358406956588506142472416426036466497689371199166604902400 else 0) else (if id = 16218022 then 45234673539671421374406640331102071716509420444415954780160 else 0))))
private def witnessPart18 (id : ℕ) : ℕ := if id < 16759815 then (if id < 16219870 then (if id < 16218042 then (if id < 16218035 then (if id = 16218026 then 44643130284281214472374765069881009695093116583645663723520 else 0) else (if id = 16218035 then 107789606362343158741492696501644146739007634897906031656960 else 0)) else (if id < 16219814 then (if id = 16218042 then 70126995950023074158477959962398148242393502231121823006720 else 0) else (if id = 16219814 then 120539974237317481737450404775759554481141359534682562887680 else 0))) else (if id < 16225220 then (if id < 16225215 then (if id = 16219870 then 22949953482647681528449997538685091840 else 0) else (if id = 16225215 then 70127000129917756924875280610437280357018256465219759636480 else 0)) else (if id < 16759812 then (if id = 16225220 then 70127000129917756924875155994837306546069585707746594652160 else 0) else (if id = 16759812 then 758757623603830417871760592602173711824446570085193125672102133760 else 0)))) else (if id < 16761621 then (if id < 16761613 then (if id < 16759818 then (if id = 16759815 then 758577600935806172612547450646874870840882331425693194531146301440 else 0) else (if id = 16759818 then 749038861909103056865008583183472130631191590573268409613459128320 else 0)) else (if id < 16761614 then (if id = 16761613 then 755466613523719555846725274250500958428843837163139583640195563520 else 0) else (if id = 16761614 then 1822010753034908126383462839362322978530592760738020166648396513280 else 0))) else (if id < 16765215 then (if id < 16763421 then (if id = 16761621 then 295833323024259160583918015914283584538542080 else 0) else (if id = 16763421 then 70127696786826475862153896846983886872697955796547608248320 else 0)) else (if id < 17305215 then (if id = 16765215 then 1176535758484666500035485731910851673601277765255133869070833418240 else 0) else (if id = 17305215 then 23337825730808235754271900275069512268950193415234901463054036916357038080 else 0))))
private def witnessPart19 (id : ℕ) : ℕ := if id < 24309007 then (if id < 24307208 then (if id < 24307206 then (if id < 24307205 then (if id = 18385215 then 5603993001287409855671793403960731502253934950384689637005800310324210392543907019489280 else 0) else (if id = 24307205 then 959234381793919500295 else 0)) else (if id < 24307207 then (if id = 24307206 then 368936310839307141125 else 0) else (if id = 24307207 then 368936310839307141125 else 0))) else (if id < 24307214 then (if id < 24307213 then (if id = 24307208 then 368936310839307141125 else 0) else (if id = 24307213 then 368936310839307141125 else 0)) else (if id < 24309006 then (if id = 24307214 then 368936310839307141125 else 0) else (if id = 24309006 then 516510835175029997575 else 0)))) else (if id < 24312608 then (if id < 24310807 then (if id < 24309008 then (if id = 24309007 then 811659883846475710475 else 0) else (if id = 24309008 then 516510852767216041995 else 0)) else (if id < 24310808 then (if id = 24310807 then 368936310839307141125 else 0) else (if id = 24310808 then 368936310839307141125 else 0))) else (if id < 24312611 then (if id < 24312610 then (if id = 24312608 then 811659857458196643845 else 0) else (if id = 24312610 then 959234399386105544715 else 0)) else (if id < 24312616 then (if id = 24312611 then 959234372997826478085 else 0) else (if id = 24312616 then 959234372997826478085 else 0))))
private def witnessPart20 (id : ℕ) : ℕ := if id < 24314423 then (if id < 24314416 then (if id < 24314412 then (if id < 24314411 then (if id = 24314410 then 516510852767216041995 else 0) else (if id = 24314411 then 516510826378936975365 else 0)) else (if id < 24314413 then (if id = 24314412 then 516510826378936975365 else 0) else (if id = 24314413 then 516510826378936975365 else 0))) else (if id < 24314418 then (if id < 24314417 then (if id = 24314416 then 516510826378936975365 else 0) else (if id = 24314417 then 516510826378936975365 else 0)) else (if id < 24314422 then (if id = 24314418 then 516510826378936975365 else 0) else (if id = 24314422 then 516510826378936975365 else 0)))) else (if id < 24318013 then (if id < 24318011 then (if id < 24314428 then (if id = 24314423 then 516510826378936975365 else 0) else (if id = 24314428 then 959234372997826478085 else 0)) else (if id < 24318012 then (if id = 24318011 then 1254383412873179168775 else 0) else (if id = 24318012 then 959234381793919500295 else 0))) else (if id < 24318017 then (if id < 24318014 then (if id = 24318013 then 516510835175029997575 else 0) else (if id = 24318014 then 811659892642568732685 else 0)) else (if id < 24318018 then (if id = 24318017 then 959234381793919500295 else 0) else (if id = 24318018 then 811659866254289666055 else 0))))
private def witnessPart21 (id : ℕ) : ℕ := if id < 24319813 then (if id < 24318026 then (if id < 24318024 then (if id < 24318020 then (if id = 24318019 then 811659866254289666055 else 0) else (if id = 24318020 then 811659866254289666055 else 0)) else (if id < 24318025 then (if id = 24318024 then 811659866254289666055 else 0) else (if id = 24318025 then 811659866254289666055 else 0))) else (if id < 24318044 then (if id < 24318031 then (if id = 24318026 then 811659866254289666055 else 0) else (if id = 24318031 then 811659866254289666055 else 0)) else (if id < 24319812 then (if id = 24318044 then 1254383412873179168775 else 0) else (if id = 24319812 then 959234381793919500295 else 0)))) else (if id < 24321614 then (if id < 24319820 then (if id < 24319814 then (if id = 24319813 then 516510835175029997575 else 0) else (if id = 24319814 then 959234425774384611345 else 0)) else (if id < 24321613 then (if id = 24319820 then 959234381793919500295 else 0) else (if id = 24321613 then 516510879155495108625 else 0))) else (if id < 24849006 then (if id < 24323414 then (if id = 24321614 then 811659910234754777105 else 0) else (if id = 24323414 then 1401957946004995047435 else 0)) else (if id < 24849007 then (if id = 24849006 then 8665614151292232898560393675 else 0) else (if id = 24849007 then 3713835096612328676853284875 else 0))))
private def witnessPart22 (id : ℕ) : ℕ := if id < 24849026 then (if id < 24849016 then (if id < 24849010 then (if id < 24849009 then (if id = 24849008 then 3713834801464423497500459015 else 0) else (if id = 24849009 then 8665613856144327719207567815 else 0)) else (if id < 24849011 then (if id = 24849010 then 3713834801464423497500459015 else 0) else (if id = 24849011 then 3713834801464423497500459015 else 0))) else (if id < 24849018 then (if id < 24849017 then (if id = 24849016 then 3713834949038376087176871945 else 0) else (if id = 24849017 then 3713834801464423497500459015 else 0)) else (if id < 24849019 then (if id = 24849018 then 13617392894679328653855162375 else 0) else (if id = 24849019 then 3713834801464423497500459015 else 0)))) else (if id < 24850809 then (if id < 24850807 then (if id < 24849027 then (if id = 24849026 then 3713834949038376087176871945 else 0) else (if id = 24849027 then 13617393189827233833207988235 else 0)) else (if id < 24850808 then (if id = 24850807 then 6189724177195626562114027525 else 0) else (if id = 24850808 then 6189724177195626562114027525 else 0))) else (if id < 24850811 then (if id < 24850810 then (if id = 24850809 then 6189724177194197196912721925 else 0) else (if id = 24850810 then 8665613848073877186959638535 else 0)) else (if id < 24850813 then (if id = 24850811 then 6189724177194197196912721925 else 0) else (if id = 24850813 then 1438161327882240 else 0))))
private def witnessPart23 (id : ℕ) : ℕ := if id < 24852616 then (if id < 24852610 then (if id < 24852608 then (if id < 24850819 then (if id = 24850815 then 2001111281827840 else 0) else (if id = 24850819 then 8665613700497923486001397765 else 0)) else (if id < 24852609 then (if id = 24852608 then 3713834653891337323071406085 else 0) else (if id = 24852609 then 6189724177195626562114027525 else 0))) else (if id < 24852613 then (if id < 24852611 then (if id = 24852610 then 3713834949039260094677385225 else 0) else (if id = 24852611 then 3713834653891337323071406085 else 0)) else (if id < 24852614 then (if id = 24852613 then 866415247360000 else 0) else (if id = 24852614 then 866415247360000 else 0)))) else (if id < 24852624 then (if id < 24852619 then (if id < 24852617 then (if id = 24852616 then 866415247360000 else 0) else (if id = 24852617 then 866415247360000 else 0)) else (if id < 24852622 then (if id = 24852619 then 866415247360000 else 0) else (if id = 24852622 then 866415247360000 else 0))) else (if id < 24852627 then (if id < 24852625 then (if id = 24852624 then 3118215063142400 else 0) else (if id = 24852625 then 892803627089920 else 0)) else (if id < 24852630 then (if id = 24852627 then 3118215063142400 else 0) else (if id = 24852630 then 3144603442872320 else 0))))
private def witnessPart24 (id : ℕ) : ℕ := if id < 24856215 then (if id < 24856210 then (if id < 24854409 then (if id < 24852638 then (if id = 24852633 then 3681165017088000 else 0) else (if id = 24852638 then 866415247360000 else 0)) else (if id < 24854410 then (if id = 24854409 then 6189724177195626562114027525 else 0) else (if id = 24854410 then 8665613848073877186959638535 else 0))) else (if id < 24856213 then (if id < 24856211 then (if id = 24856210 then 8665613848073877186959638535 else 0) else (if id = 24856211 then 6189724324769587947917017095 else 0)) else (if id < 24856214 then (if id = 24856213 then 6189724177195635358240604165 else 0) else (if id = 24856214 then 6189724177195652950493757445 else 0)))) else (if id < 24856255 then (if id < 24856219 then (if id < 24856216 then (if id = 24856215 then 2001111281827840 else 0) else (if id = 24856216 then 1438161327882240 else 0)) else (if id < 24856221 then (if id = 24856219 then 1438161327882240 else 0) else (if id = 24856221 then 1455753581035520 else 0))) else (if id < 24858015 then (if id < 24858011 then (if id = 24856255 then 3689961143664640 else 0) else (if id = 24858011 then 11141503371377603476048314375 else 0)) else (if id < 24858021 then (if id = 24858015 then 8665613848071876075677810695 else 0) else (if id = 24858021 then 13617393189827233833207988235 else 0))))
private def witnessPart25 (id : ℕ) : ℕ := if id < 25390809 then (if id < 24863415 then (if id < 24859821 then (if id < 24859815 then (if id = 24858033 then 2027499661557760 else 0) else (if id = 24859815 then 8665613848073877186959638535 else 0)) else (if id < 24859830 then (if id = 24859821 then 6189724767490007555618373645 else 0) else (if id = 24859830 then 16093282417983054942943838215 else 0))) else (if id < 25390807 then (if id < 24865215 then (if id = 24863415 then 8665614143221799958565617675 else 0) else (if id = 24865215 then 13617393189830378436650860555 else 0)) else (if id < 25390808 then (if id = 25390807 then 228461947231550530058434075675591755 else 0) else (if id = 25390808 then 145384875437154942664733992682783175 else 0)))) else (if id < 25390813 then (if id < 25390811 then (if id < 25390810 then (if id = 25390809 then 145384875301693048446878976319684615 else 0) else (if id = 25390810 then 145384875301693048446878976319684615 else 0)) else (if id < 25390812 then (if id = 25390811 then 145384875437154647516828813262848455 else 0) else (if id = 25390812 then 145384875301693048446878976319684615 else 0))) else (if id < 25390819 then (if id < 25390814 then (if id = 25390813 then 145384875301693048446878976319684615 else 0) else (if id = 25390814 then 228461946902660504702238391359504395 else 0)) else (if id < 25390820 then (if id = 25390819 then 145384875301693048446878976319684615 else 0) else (if id = 25390820 then 145384875301693048446878976319684615 else 0))))
private def witnessPart26 (id : ℕ) : ℕ := if id < 25390843 then (if id < 25390831 then (if id < 25390823 then (if id < 25390822 then (if id = 25390821 then 228461946902660504702238391359504395 else 0) else (if id = 25390822 then 145384875301693048446878976319684615 else 0)) else (if id < 25390824 then (if id = 25390823 then 145384875301693048446878976319684615 else 0) else (if id = 25390824 then 228461946902660504702238391359504395 else 0))) else (if id < 25390833 then (if id < 25390832 then (if id = 25390831 then 145384875301693048446878976319684615 else 0) else (if id = 25390832 then 145384875301693048446878976319684615 else 0)) else (if id < 25390834 then (if id = 25390833 then 270000482703144232829918098879414285 else 0) else (if id = 25390834 then 228461946902660504702238391359504395 else 0)))) else (if id < 25392610 then (if id < 25392608 then (if id < 25390844 then (if id = 25390843 then 228461946902660504702238391359504395 else 0) else (if id = 25390844 then 270000482703144232829918098879414285 else 0)) else (if id < 25392609 then (if id = 25392608 then 186923411276305259980197765501420105 else 0) else (if id = 25392609 then 228461946902713262390289200864559115 else 0))) else (if id < 25392612 then (if id < 25392611 then (if id = 25392610 then 186923416053936933716079783436091405 else 0) else (if id = 25392611 then 186923416053936933716079783436091405 else 0)) else (if id < 25392613 then (if id = 25392612 then 353077549352442068563670180991598605 else 0) else (if id = 25392613 then 186923413578056855145319233637842955 else 0))))
private def witnessPart27 (id : ℕ) : ℕ := if id < 25394413 then (if id < 25394409 then (if id < 25392623 then (if id < 25392622 then (if id = 25392614 then 186923413578056855145319233637842955 else 0) else (if id = 25392622 then 186923416053936933716079783436091405 else 0)) else (if id < 25392624 then (if id = 25392623 then 186923413578056855145319233637842955 else 0) else (if id = 25392624 then 228461946902660504702238391359504395 else 0))) else (if id < 25394411 then (if id < 25394410 then (if id = 25394409 then 145384875301745806134929785824739335 else 0) else (if id = 25394410 then 145384875301726621521093127822901255 else 0)) else (if id < 25394412 then (if id = 25394411 then 145384875301726621521093127822901255 else 0) else (if id = 25394412 then 228461941950934215782836622686158855 else 0)))) else (if id < 25394427 then (if id < 25394417 then (if id < 25394414 then (if id = 25394413 then 186923408626330271078012285544562695 else 0) else (if id = 25394414 then 186923413578100020526451714141978635 else 0)) else (if id < 25394422 then (if id = 25394417 then 33573074214151503216640 else 0) else (if id = 25394422 then 33573074214151503216640 else 0))) else (if id < 25394433 then (if id < 25394430 then (if id = 25394427 then 33573074214151503216640 else 0) else (if id = 25394430 then 33573074214151503216640 else 0)) else (if id < 25394436 then (if id = 25394433 then 33573074214151503216640 else 0) else (if id = 25394436 then 33573074214151503216640 else 0))))
private def witnessPart28 (id : ℕ) : ℕ := if id < 25396217 then (if id < 25396211 then (if id < 25394449 then (if id < 25394442 then (if id = 25394439 then 33573074214151503216640 else 0) else (if id = 25394442 then 52757688050809505054720 else 0)) else (if id < 25396210 then (if id = 25394449 then 43165381132480504135680 else 0) else (if id = 25396210 then 228461941950933920634931443266224135 else 0))) else (if id < 25396213 then (if id < 25396212 then (if id = 25396211 then 270000475275565904390747818860740615 else 0) else (if id = 25396212 then 145384875301693048446878976319684615 else 0)) else (if id < 25396214 then (if id = 25396213 then 145384875301726621521093127822901255 else 0) else (if id = 25396214 then 353077546876524358634999263739510795 else 0)))) else (if id < 25396224 then (if id < 25396220 then (if id < 25396218 then (if id = 25396217 then 33573074214151503216640 else 0) else (if id = 25396218 then 33573074214151503216640 else 0)) else (if id < 25396221 then (if id = 25396220 then 33573074214151503216640 else 0) else (if id = 25396221 then 52757688050809505054720 else 0))) else (if id < 25396231 then (if id < 25396228 then (if id = 25396224 then 33573074214151503216640 else 0) else (if id = 25396228 then 52757688050809505054720 else 0)) else (if id < 25396238 then (if id = 25396231 then 33573074214151503216640 else 0) else (if id = 25396238 then 33573074214151503216640 else 0))))
private def witnessPart29 (id : ℕ) : ℕ := if id < 25399818 then (if id < 25399812 then (if id < 25398013 then (if id < 25398012 then (if id = 25398011 then 186923411102210792370630604472713225 else 0) else (if id = 25398012 then 145384882729395191432271995090501645 else 0)) else (if id < 25398014 then (if id = 25398013 then 145384880253453205588400075916181515 else 0) else (if id = 25398014 then 186923413578056855145319233637842955 else 0))) else (if id < 25399814 then (if id < 25399813 then (if id = 25399812 then 145384882729366857233374777217646605 else 0) else (if id = 25399813 then 145384877777607437961616626170986505 else 0)) else (if id < 25399817 then (if id = 25399814 then 186923411102257720887554121507536905 else 0) else (if id = 25399817 then 186923411102210497222725425052778505 else 0)))) else (if id < 25401613 then (if id < 25399839 then (if id < 25399836 then (if id = 25399818 then 270000482703144232829918098879414285 else 0) else (if id = 25399836 then 34015796071920633118720 else 0)) else (if id < 25399842 then (if id = 25399839 then 34458517929689763020800 else 0) else (if id = 25399842 then 62349994969138505973760 else 0))) else (if id < 25401616 then (if id < 25401614 then (if id = 25401613 then 145384880253534002327442923874156555 else 0) else (if id = 25401614 then 228461946902742039311044187867316235 else 0)) else (if id < 25401617 then (if id = 25401616 then 145384887681174238039724573268901905 else 0) else (if id = 25401617 then 145384895108795584286074744081743895 else 0))))
private def witnessPart30 (id : ℕ) : ℕ := if id < 25401628 then (if id < 25401623 then (if id < 25401620 then (if id < 25401619 then (if id = 25401618 then 145384882729414080898203473672405005 else 0) else (if id = 25401619 then 145384880253505668128545706001301515 else 0)) else (if id < 25401621 then (if id = 25401620 then 61907273111369376071680 else 0) else (if id = 25401621 then 62202421016548796006400 else 0))) else (if id < 25401626 then (if id < 25401624 then (if id = 25401623 then 52462540145630085120000 else 0) else (if id = 25401624 then 61907273111369376071680 else 0)) else (if id < 25401627 then (if id = 25401626 then 145384887681145903840827355396046865 else 0) else (if id = 25401627 then 145384880253515112861511445292253195 else 0)))) else (if id < 25401634 then (if id < 25401631 then (if id < 25401630 then (if id = 25401628 then 62202421016548796006400 else 0) else (if id = 25401630 then 52462540145630085120000 else 0)) else (if id < 25401633 then (if id = 25401631 then 61907273111369376071680 else 0) else (if id = 25401633 then 61907273111369376071680 else 0))) else (if id < 25401638 then (if id < 25401637 then (if id = 25401634 then 61907273111369376071680 else 0) else (if id = 25401637 then 52462540145630085120000 else 0)) else (if id < 25401640 then (if id = 25401638 then 61907273111369376071680 else 0) else (if id = 25401640 then 52462540145630085120000 else 0))))
private def witnessPart31 (id : ℕ) : ℕ := if id < 25401657 then (if id < 25401648 then (if id < 25401644 then (if id < 25401643 then (if id = 25401641 then 61907273111369376071680 else 0) else (if id = 25401643 then 52462540145630085120000 else 0)) else (if id < 25401647 then (if id = 25401644 then 61907273111369376071680 else 0) else (if id = 25401647 then 52462540145630085120000 else 0))) else (if id < 25401651 then (if id < 25401650 then (if id = 25401648 then 61907273111369376071680 else 0) else (if id = 25401650 then 52462540145630085120000 else 0)) else (if id < 25401654 then (if id = 25401651 then 52462540145630085120000 else 0) else (if id = 25401654 then 52462540145630085120000 else 0)))) else (if id < 25401667 then (if id < 25401661 then (if id < 25401658 then (if id = 25401657 then 52462540145630085120000 else 0) else (if id = 25401658 then 52462540145630085120000 else 0)) else (if id < 25401664 then (if id = 25401661 then 52462540145630085120000 else 0) else (if id = 25401664 then 52462540145630085120000 else 0))) else (if id < 25401671 then (if id < 25401668 then (if id = 25401667 then 52462540145630085120000 else 0) else (if id = 25401668 then 52462540145630085120000 else 0)) else (if id < 25401674 then (if id = 25401671 then 52462540145630085120000 else 0) else (if id = 25401674 then 52462540145630085120000 else 0))))
private def witnessPart32 (id : ℕ) : ℕ := if id < 25403427 then (if id < 25401698 then (if id < 25401688 then (if id < 25401681 then (if id = 25401678 then 52462540145630085120000 else 0) else (if id = 25401681 then 52462540145630085120000 else 0)) else (if id < 25401691 then (if id = 25401688 then 61907273111369376071680 else 0) else (if id = 25401691 then 52757688050809505054720 else 0))) else (if id < 25403418 then (if id < 25403414 then (if id = 25401698 then 52757688050809505054720 else 0) else (if id = 25403414 then 228461944426823591512610322065391625 else 0)) else (if id < 25403421 then (if id = 25403418 then 145384880253534297475348103294091275 else 0) else (if id = 25403421 then 228461946902713262390289200864559115 else 0)))) else (if id < 25405218 then (if id < 25403436 then (if id < 25403430 then (if id = 25403427 then 145384880253453205588400075916181515 else 0) else (if id = 25403430 then 145384887681093441300681725310926865 else 0)) else (if id < 25405217 then (if id = 25403436 then 145384880253453205588400075916181515 else 0) else (if id = 25405217 then 186923411102219941955691164343730185 else 0))) else (if id < 25405222 then (if id < 25405221 then (if id = 25405218 then 228461946902660504702238391359504395 else 0) else (if id = 25405221 then 228461946902660504702238391359504395 else 0)) else (if id < 25405227 then (if id = 25405222 then 270000477751427241069529479787053065 else 0) else (if id = 25405227 then 228461946902660504702238391359504395 else 0))))
private def witnessPart33 (id : ℕ) : ℕ := if id < 25405269 then (if id < 25405251 then (if id < 25405239 then (if id < 25405236 then (if id = 25405230 then 228461949378540583272998941157752845 else 0) else (if id = 25405236 then 228461946902660504702238391359504395 else 0)) else (if id < 25405248 then (if id = 25405239 then 228461954330300740414520040754249745 else 0) else (if id = 25405248 then 228461949378540583272998941157752845 else 0))) else (if id < 25405260 then (if id < 25405257 then (if id = 25405251 then 228461949378540583272998941157752845 else 0) else (if id = 25405257 then 228461949378540583272998941157752845 else 0)) else (if id < 25405266 then (if id = 25405260 then 228461949378540583272998941157752845 else 0) else (if id = 25405266 then 270000482703144232829918098879414285 else 0)))) else (if id < 25408818 then (if id < 25405287 then (if id < 25405278 then (if id = 25405269 then 228461949378540583272998941157752845 else 0) else (if id = 25405278 then 228461956806180818985280590552498195 else 0)) else (if id < 25405296 then (if id = 25405287 then 228461949378540583272998941157752845 else 0) else (if id = 25405296 then 228461949378540583272998941157752845 else 0))) else (if id < 25408824 then (if id < 25408821 then (if id = 25408818 then 270000480227401914543900012204785675 else 0) else (if id = 25408821 then 228461946902713262390289200864559115 else 0)) else (if id < 25408827 then (if id = 25408824 then 228461946902713262390289200864559115 else 0) else (if id = 25408827 then 270000480227316911947208358586220555 else 0))))
private def witnessPart34 (id : ℕ) : ℕ := if id < 25408872 then (if id < 25408851 then (if id < 25408839 then (if id < 25408833 then (if id = 25408830 then 270000480227264154259157549081165835 else 0) else (if id = 25408833 then 270000482703144232829918098879414285 else 0)) else (if id < 25408842 then (if id = 25408839 then 353077546876471453372995864524488715 else 0) else (if id = 25408842 then 270000480227264154259157549081165835 else 0))) else (if id < 25408860 then (if id < 25408854 then (if id = 25408851 then 270000480227264154259157549081165835 else 0) else (if id = 25408854 then 270000480227264154259157549081165835 else 0)) else (if id < 25408863 then (if id = 25408860 then 270000480227264154259157549081165835 else 0) else (if id = 25408863 then 270000480227264154259157549081165835 else 0)))) else (if id < 25408902 then (if id < 25408884 then (if id < 25408881 then (if id = 25408872 then 270000480227264154259157549081165835 else 0) else (if id = 25408881 then 270000480227264154259157549081165835 else 0)) else (if id < 25408893 then (if id = 25408884 then 270000480227264154259157549081165835 else 0) else (if id = 25408893 then 270000480227264154259157549081165835 else 0))) else (if id < 25408923 then (if id < 25408914 then (if id = 25408902 then 270000480227264154259157549081165835 else 0) else (if id = 25408914 then 270000480227264154259157549081165835 else 0)) else (if id < 25410618 then (if id = 25408923 then 270000480227264154259157549081165835 else 0) else (if id = 25410618 then 270000480227316911947208358586220555 else 0))))
private def witnessPart35 (id : ℕ) : ℕ := if id < 25412420 then (if id < 25410642 then (if id < 25410630 then (if id < 25410624 then (if id = 25410621 then 228461946902713262390289200864559115 else 0) else (if id = 25410624 then 228461946902660504702238391359504395 else 0)) else (if id < 25410633 then (if id = 25410630 then 270000480227264154259157549081165835 else 0) else (if id = 25410633 then 270000482703144232829918098879414285 else 0))) else (if id < 25410663 then (if id < 25410654 then (if id = 25410642 then 270000480227264154259157549081165835 else 0) else (if id = 25410654 then 270000480227264154259157549081165835 else 0)) else (if id < 25412419 then (if id = 25410663 then 270000480227264154259157549081165835 else 0) else (if id = 25412419 then 228461946902713262390289200864559115 else 0)))) else (if id < 25412424 then (if id < 25412422 then (if id < 25412421 then (if id = 25412420 then 228461946902713262390289200864559115 else 0) else (if id = 25412421 then 228461946902713409964241790574526475 else 0)) else (if id < 25412423 then (if id = 25412422 then 270000482703253806489715933840146445 else 0) else (if id = 25412423 then 228461946902713262390289200864559115 else 0))) else (if id < 25412427 then (if id < 25412426 then (if id = 25412424 then 228461946902713409964241790574526475 else 0) else (if id = 25412426 then 52757688050809505054720 else 0)) else (if id < 25412429 then (if id = 25412427 then 52905262003399215022080 else 0) else (if id = 25412429 then 52757688050809505054720 else 0))))
private def witnessPart36 (id : ℕ) : ℕ := if id < 25412440 then (if id < 25412434 then (if id < 25412432 then (if id < 25412431 then (if id = 25412430 then 52905262003399215022080 else 0) else (if id = 25412431 then 228461946902713409964241790574526475 else 0)) else (if id < 25412433 then (if id = 25412432 then 228461946902713262390289200864559115 else 0) else (if id = 25412433 then 270000487654966739966408336981884945 else 0))) else (if id < 25412437 then (if id < 25412436 then (if id = 25412434 then 228461946902713409964241790574526475 else 0) else (if id = 25412436 then 52757688050809505054720 else 0)) else (if id < 25412439 then (if id = 25412437 then 52905262003399215022080 else 0) else (if id = 25412439 then 52757688050809505054720 else 0)))) else (if id < 25412446 then (if id < 25412443 then (if id < 25412442 then (if id = 25412440 then 52905262003399215022080 else 0) else (if id = 25412442 then 52757688050809505054720 else 0)) else (if id < 25412444 then (if id = 25412443 then 228461946902713409964241790574526475 else 0) else (if id = 25412444 then 270000487654966739966408336981884945 else 0))) else (if id < 25412449 then (if id < 25412447 then (if id = 25412446 then 52905262003399215022080 else 0) else (if id = 25412447 then 52905262003399215022080 else 0)) else (if id < 25412450 then (if id = 25412449 then 52905262003399215022080 else 0) else (if id = 25412450 then 52905262003399215022080 else 0))))
private def witnessPart37 (id : ℕ) : ℕ := if id < 25412466 then (if id < 25412459 then (if id < 25412456 then (if id < 25412453 then (if id = 25412452 then 53200409908578634956800 else 0) else (if id = 25412453 then 52905262003399215022080 else 0)) else (if id < 25412457 then (if id = 25412456 then 52905262003399215022080 else 0) else (if id = 25412457 then 52905262003399215022080 else 0))) else (if id < 25412462 then (if id < 25412460 then (if id = 25412459 then 52905262003399215022080 else 0) else (if id = 25412460 then 52905262003399215022080 else 0)) else (if id < 25412463 then (if id = 25412462 then 52905262003399215022080 else 0) else (if id = 25412463 then 52905262003399215022080 else 0)))) else (if id < 25412472 then (if id < 25412469 then (if id < 25412467 then (if id = 25412466 then 62349994969138505973760 else 0) else (if id = 25412467 then 52905262003399215022080 else 0)) else (if id < 25412470 then (if id = 25412469 then 52905262003399215022080 else 0) else (if id = 25412470 then 52905262003399215022080 else 0))) else (if id < 25412476 then (if id < 25412473 then (if id = 25412472 then 52905262003399215022080 else 0) else (if id = 25412473 then 52905262003399215022080 else 0)) else (if id < 25412479 then (if id = 25412476 then 52905262003399215022080 else 0) else (if id = 25412479 then 52905262003399215022080 else 0))))
private def witnessPart38 (id : ℕ) : ℕ := if id < 25412502 then (if id < 25412489 then (if id < 25412483 then (if id < 25412482 then (if id = 25412480 then 52905262003399215022080 else 0) else (if id = 25412482 then 52905262003399215022080 else 0)) else (if id < 25412486 then (if id = 25412483 then 52905262003399215022080 else 0) else (if id = 25412486 then 52905262003399215022080 else 0))) else (if id < 25412493 then (if id < 25412492 then (if id = 25412489 then 52905262003399215022080 else 0) else (if id = 25412492 then 52905262003399215022080 else 0)) else (if id < 25412499 then (if id = 25412493 then 52905262003399215022080 else 0) else (if id = 25412499 then 62349994969138505973760 else 0)))) else (if id < 25414221 then (if id < 25412519 then (if id < 25412512 then (if id = 25412502 then 52905262003399215022080 else 0) else (if id = 25412512 then 52905262003399215022080 else 0)) else (if id < 25412532 then (if id = 25412519 then 52905262003399215022080 else 0) else (if id = 25412532 then 62349994969138505973760 else 0))) else (if id < 25414227 then (if id < 25414224 then (if id = 25414221 then 228461946902713262390289200864559115 else 0) else (if id = 25414224 then 228461946902713262390289200864559115 else 0)) else (if id < 25414230 then (if id = 25414227 then 52757688050809505054720 else 0) else (if id = 25414230 then 62202421016548796006400 else 0))))
private def witnessPart39 (id : ℕ) : ℕ := if id < 25417822 then (if id < 25414278 then (if id < 25414251 then (if id < 25414248 then (if id = 25414233 then 270000487654967035114313516401819665 else 0) else (if id = 25414248 then 52757688050809505054720 else 0)) else (if id < 25414254 then (if id = 25414251 then 62202421016548796006400 else 0) else (if id = 25414254 then 62202421016548796006400 else 0))) else (if id < 25416024 then (if id < 25416021 then (if id = 25414278 then 81091886948027377909760 else 0) else (if id = 25416021 then 228461946902713262390289200864559115 else 0)) else (if id < 25416027 then (if id = 25416024 then 228461946902713262390289200864559115 else 0) else (if id = 25416027 then 228461946902660504702238391359504395 else 0)))) else (if id < 25417827 then (if id < 25417824 then (if id < 25417823 then (if id = 25417822 then 353077549352413881938725552828710925 else 0) else (if id = 25417823 then 228461946902713262390289200864559115 else 0)) else (if id < 25417826 then (if id = 25417824 then 228461946902713409964241790574526475 else 0) else (if id = 25417826 then 228461946902713262390289200864559115 else 0))) else (if id < 25417829 then (if id < 25417828 then (if id = 25417827 then 228461946902713409964241790574526475 else 0) else (if id = 25417828 then 228461946902660504702238391359504395 else 0)) else (if id < 25417830 then (if id = 25417829 then 228461946902713262390289200864559115 else 0) else (if id = 25417830 then 52905262003399215022080 else 0))))
private def witnessPart40 (id : ℕ) : ℕ := if id < 25417846 then (if id < 25417839 then (if id < 25417836 then (if id < 25417833 then (if id = 25417832 then 52757688050809505054720 else 0) else (if id = 25417833 then 81239460900617087877120 else 0)) else (if id < 25417837 then (if id = 25417836 then 228461946902713262390289200864559115 else 0) else (if id = 25417837 then 228461946902713409964241790574526475 else 0))) else (if id < 25417842 then (if id < 25417840 then (if id = 25417839 then 52757688050809505054720 else 0) else (if id = 25417840 then 52905262003399215022080 else 0)) else (if id < 25417843 then (if id = 25417842 then 52757688050809505054720 else 0) else (if id = 25417843 then 52905262003399215022080 else 0)))) else (if id < 25417853 then (if id < 25417850 then (if id < 25417849 then (if id = 25417846 then 228461946902713409964241790574526475 else 0) else (if id = 25417849 then 52905262003399215022080 else 0)) else (if id < 25417852 then (if id = 25417850 then 52905262003399215022080 else 0) else (if id = 25417852 then 53200409908578634956800 else 0))) else (if id < 25417859 then (if id < 25417856 then (if id = 25417853 then 52905262003399215022080 else 0) else (if id = 25417856 then 52905262003399215022080 else 0)) else (if id < 25417862 then (if id = 25417859 then 52905262003399215022080 else 0) else (if id = 25417862 then 52905262003399215022080 else 0))))
private def witnessPart41 (id : ℕ) : ℕ := if id < 25419630 then (if id < 25417882 then (if id < 25417872 then (if id < 25417869 then (if id = 25417866 then 81239460900617087877120 else 0) else (if id = 25417869 then 52905262003399215022080 else 0)) else (if id < 25417879 then (if id = 25417872 then 52905262003399215022080 else 0) else (if id = 25417879 then 52905262003399215022080 else 0))) else (if id < 25419624 then (if id < 25417892 then (if id = 25417882 then 52905262003399215022080 else 0) else (if id = 25417892 then 52905262003399215022080 else 0)) else (if id < 25419627 then (if id = 25419624 then 353077549352414177086630732248645645 else 0) else (if id = 25419627 then 353077549352414177086630732248645645 else 0)))) else (if id < 25419648 then (if id < 25419636 then (if id < 25419633 then (if id = 25419630 then 353077549352414177086630732248645645 else 0) else (if id = 25419633 then 62645142874317925908480 else 0)) else (if id < 25419639 then (if id = 25419636 then 353077549352414177086630732248645645 else 0) else (if id = 25419639 then 353077556780073302264843860225294355 else 0))) else (if id < 25419654 then (if id < 25419651 then (if id = 25419648 then 353077549352414177086630732248645645 else 0) else (if id = 25419651 then 62792716826907635875840 else 0)) else (if id < 25419657 then (if id = 25419654 then 62645142874317925908480 else 0) else (if id = 25419657 then 353077549352414177086630732248645645 else 0))))
private def witnessPart42 (id : ℕ) : ℕ := if id < 25421439 then (if id < 25421424 then (if id < 25419678 then (if id < 25419663 then (if id = 25419660 then 62645142874317925908480 else 0) else (if id = 25419663 then 62645142874317925908480 else 0)) else (if id < 25419684 then (if id = 25419678 then 81534608805796507811840 else 0) else (if id = 25419684 then 62645142874317925908480 else 0))) else (if id < 25421430 then (if id < 25421427 then (if id = 25421424 then 228461949378593340961049750662807565 else 0) else (if id = 25421427 then 228461946902713262390289200864559115 else 0)) else (if id < 25421436 then (if id = 25421430 then 228461949378540583272998941157752845 else 0) else (if id = 25421436 then 228461946902660504702238391359504395 else 0)))) else (if id < 25423226 then (if id < 25421457 then (if id < 25421448 then (if id = 25421439 then 228461956806180818985280590552498195 else 0) else (if id = 25421448 then 228461949378593340961049750662807565 else 0)) else (if id < 25421466 then (if id = 25421457 then 228461949378540583272998941157752845 else 0) else (if id = 25421466 then 353077549352351531943756414322737165 else 0))) else (if id < 25423228 then (if id < 25423227 then (if id = 25423226 then 228461946902713262390289200864559115 else 0) else (if id = 25423227 then 228461946902713852686099559704428555 else 0)) else (if id < 25423229 then (if id = 25423228 then 228461946902713409964241790574526475 else 0) else (if id = 25423229 then 228461946902713262390289200864559115 else 0))))
private def witnessPart43 (id : ℕ) : ℕ := if id < 25423241 then (if id < 25423236 then (if id < 25423232 then (if id < 25423231 then (if id = 25423230 then 228461949378593931256860109502677005 else 0) else (if id = 25423231 then 228461949378540583272998941157752845 else 0)) else (if id < 25423233 then (if id = 25423232 then 228461949378593340961049750662807565 else 0) else (if id = 25423233 then 353077549352433214126514800540516365 else 0))) else (if id < 25423238 then (if id < 25423237 then (if id = 25423236 then 228461946902713262390289200864559115 else 0) else (if id = 25423237 then 228461946902660504702238391359504395 else 0)) else (if id < 25423239 then (if id = 25423238 then 228461946902660504702238391359504395 else 0) else (if id = 25423239 then 228461954330353498102570850259304465 else 0)))) else (if id < 25423277 then (if id < 25423249 then (if id < 25423242 then (if id = 25423241 then 228461949378540583272998941157752845 else 0) else (if id = 25423242 then 228461949378593340961049750662807565 else 0)) else (if id < 25423256 then (if id = 25423249 then 228461949378593931256860109502677005 else 0) else (if id = 25423256 then 228461949378540583272998941157752845 else 0))) else (if id < 25426830 then (if id < 25426827 then (if id = 25423277 then 353077549352351531943756414322737165 else 0) else (if id = 25426827 then 394616080201127860617965831751204875 else 0)) else (if id < 25426833 then (if id = 25426830 then 394616080201165639549828788915011595 else 0) else (if id = 25426833 then 353077554304202668427049049717997585 else 0))))
private def witnessPart44 (id : ℕ) : ℕ := if id < 25428632 then (if id < 25428628 then (if id < 25426851 then (if id < 25426842 then (if id = 25426839 then 394616080201075102929915022246150155 else 0) else (if id = 25426842 then 394616080201075102929915022246150155 else 0)) else (if id < 25426863 then (if id = 25426851 then 394616080201165639549828788915011595 else 0) else (if id = 25426863 then 394616080201075102929915022246150155 else 0))) else (if id < 25428630 then (if id < 25428629 then (if id = 25428628 then 394616080201128008191918421461172235 else 0) else (if id = 25428629 then 394616080201127860617965831751204875 else 0)) else (if id < 25428631 then (if id = 25428630 then 394616080201128450913776190591074315 else 0) else (if id = 25428631 then 228461946902713852686099559704428555 else 0)))) else (if id < 25428639 then (if id < 25428634 then (if id < 25428633 then (if id = 25428632 then 228461946902713262390289200864559115 else 0) else (if id = 25428633 then 353077554304202816001001639427964945 else 0)) else (if id < 25428638 then (if id = 25428634 then 228461946902660504702238391359504395 else 0) else (if id = 25428638 then 477693146850336045175519685454331915 else 0))) else (if id < 25428649 then (if id < 25428642 then (if id = 25428639 then 394616080201127860617965831751204875 else 0) else (if id = 25428642 then 394616080201127860617965831751204875 else 0)) else (if id < 25430430 then (if id = 25428649 then 394616080201128450913776190591074315 else 0) else (if id = 25430430 then 394616080201128008191918421461172235 else 0))))
private def witnessPart45 (id : ℕ) : ℕ := if id < 25434031 then (if id < 25430451 then (if id < 25430439 then (if id < 25430436 then (if id = 25430433 then 353077554304192928546178131007111185 else 0) else (if id = 25430436 then 52757688050809505054720 else 0)) else (if id < 25430442 then (if id = 25430439 then 52757688050809505054720 else 0) else (if id = 25430442 then 394616080201127860617965831751204875 else 0))) else (if id < 25432233 then (if id < 25432230 then (if id = 25430451 then 394616080201128008191918421461172235 else 0) else (if id = 25432230 then 394616080201165639549828788915011595 else 0)) else (if id < 25432242 then (if id = 25432233 then 353077556780082746997809599516246035 else 0) else (if id = 25432242 then 394616080201075102929915022246150155 else 0)))) else (if id < 25437633 then (if id < 25435833 then (if id < 25434033 then (if id = 25434031 then 228461956806234166969141758897422355 else 0) else (if id = 25434033 then 353077556780082894571762189226213395 else 0)) else (if id < 25435842 then (if id = 25435833 then 353077556780073449838796449935261715 else 0) else (if id = 25435842 then 52757688050809505054720 else 0))) else (if id < 25439442 then (if id < 25439434 then (if id = 25437633 then 353077556780082746997809599516246035 else 0) else (if id = 25439434 then 477693156753893843242519662391197715 else 0)) else (if id < 25932608 then (if id = 25439442 then 353077556780082894571762189226213395 else 0) else (if id = 25932608 then 1742252594859240828587205884828442411925835 else 0))))
private def witnessPart46 (id : ℕ) : ℕ := if id < 25932617 then (if id < 25932613 then (if id < 25932611 then (if id < 25932610 then (if id = 25932609 then 1742252636397615600127780575176886167273805 else 0) else (if id = 25932610 then 4529856376876540017886908122335479693574155 else 0)) else (if id < 25932612 then (if id = 25932611 then 1742252468621121028208395079695881228779525 else 0) else (if id = 25932612 then 1742252470244116127013296462201003632230725 else 0))) else (if id < 25932615 then (if id < 25932614 then (if id = 25932613 then 1742252472191227545701903160795466634101445 else 0) else (if id = 25932614 then 1742252468621121028208395079695881228779525 else 0)) else (if id < 25932616 then (if id = 25932615 then 3832955430966466262058469175330938703314955 else 0) else (if id = 25932616 then 1742252468621121028208395079695881228779525 else 0)))) else (if id < 25932625 then (if id < 25932623 then (if id < 25932622 then (if id = 25932617 then 1742252472191227448963856822899939755688645 else 0) else (if id = 25932622 then 1742252634774620501322879192671763763822605 else 0)) else (if id < 25932624 then (if id = 25932623 then 1742252593236245633044258164427793130061835 else 0) else (if id = 25932624 then 1742252593236245633044258164427793130061835 else 0))) else (if id < 25932627 then (if id < 25932626 then (if id = 25932625 then 3832955430966466262058469175330938703314955 else 0) else (if id = 25932626 then 1742252593236245633044258164427793130061835 else 0)) else (if id < 25932628 then (if id = 25932627 then 1742252593236245633044258164427793130061835 else 0) else (if id = 25932628 then 1742252593236245633044258164427793130061835 else 0))))
private def witnessPart47 (id : ℕ) : ℕ := if id < 25932651 then (if id < 25932639 then (if id < 25932637 then (if id < 25932636 then (if id = 25932629 then 1742252593236245633044258164427793130061835 else 0) else (if id = 25932636 then 1742252634774620501322879192671763763822605 else 0)) else (if id < 25932638 then (if id = 25932637 then 1742252593236245633044258164427793130061835 else 0) else (if id = 25932638 then 1742252593236245633044258164427793130061835 else 0))) else (if id < 25932641 then (if id < 25932640 then (if id = 25932639 then 1742252593236245633044258164427793130061835 else 0) else (if id = 25932640 then 3832955430966466262058469175330938703314955 else 0)) else (if id < 25932650 then (if id = 25932641 then 1742252593236245633044258164427793130061835 else 0) else (if id = 25932650 then 3832955472504841130337090203574909337075725 else 0)))) else (if id < 25932665 then (if id < 25932653 then (if id < 25932652 then (if id = 25932651 then 1742252634774620501322879192671763763822605 else 0) else (if id = 25932652 then 1742252593236245633044258164427793130061835 else 0)) else (if id < 25932664 then (if id = 25932653 then 1742252593236245633044258164427793130061835 else 0) else (if id = 25932664 then 1742252634774620501322879192671763763822605 else 0))) else (if id < 25934410 then (if id < 25934409 then (if id = 25932665 then 3832955555581590866894332260062850604597265 else 0) else (if id = 25934409 then 1742252511782490995315898259170161799201095 else 0)) else (if id < 25934411 then (if id = 25934410 then 2439153456069569439525326187789496266784775 else 0) else (if id = 25934411 then 1742252468621523360256300871529041128325125 else 0))))
private def witnessPart48 (id : ℕ) : ℕ := if id < 25934423 then (if id < 25934416 then (if id < 25934414 then (if id < 25934413 then (if id = 25934412 then 1742252468621121028232375848421068761989125 else 0) else (if id = 25934413 then 1742252468621121028208395079695881228779525 else 0)) else (if id < 25934415 then (if id = 25934414 then 1742252468621121028232375848421068761989125 else 0) else (if id = 25934415 then 2439153456069569439491753111574233720291335 else 0))) else (if id < 25934419 then (if id < 25934417 then (if id = 25934416 then 1742252468621121028232375848421068761989125 else 0) else (if id = 25934417 then 1742252468621121028241820581395604145438725 else 0)) else (if id < 25934421 then (if id = 25934419 then 33425501699722916659200 else 0) else (if id = 25934421 then 23980768725187533209600 else 0)))) else (if id < 25934429 then (if id < 25934426 then (if id < 25934425 then (if id = 25934423 then 23980768725187533209600 else 0) else (if id = 25934425 then 3832955347889716525501227118842997435793415 else 0)) else (if id < 25934428 then (if id = 25934426 then 1742252510159495896520441609639574779199495 else 0) else (if id = 25934428 then 1742252593236245633096573132076586813620235 else 0))) else (if id < 25934435 then (if id < 25934433 then (if id = 25934429 then 1742252510159495896487016107939851862540295 else 0) else (if id = 25934433 then 33425501699722916659200 else 0)) else (if id < 25936210 then (if id = 25934435 then 52905265710952202895360 else 0) else (if id = 25936210 then 2439153456069569439629513399540464744398855 else 0))))
private def witnessPart49 (id : ℕ) : ℕ := if id < 25936220 then (if id < 25936215 then (if id < 25936213 then (if id < 25936212 then (if id = 25936211 then 1742252468621523358721162828285223529349125 else 0) else (if id = 25936212 then 1742252468621523358745143597010411062558725 else 0)) else (if id < 25936214 then (if id = 25936213 then 1742252468621121028232375848421068761989125 else 0) else (if id = 25936214 then 1742252468621121028208395079695881228779525 else 0))) else (if id < 25936217 then (if id < 25936216 then (if id = 25936215 then 2439153456070132702243201035814575487582215 else 0) else (if id = 25936216 then 1742252468621681815046191356960410617774085 else 0)) else (if id < 25936219 then (if id = 25936217 then 1742252468621121028232375848421068761989125 else 0) else (if id = 25936219 then 402330512767748589342300569600 else 0)))) else (if id < 25936228 then (if id < 25936223 then (if id < 25936222 then (if id = 25936220 then 33573076215262546493440 else 0) else (if id = 25936222 then 24128343240727163043840 else 0)) else (if id < 25936225 then (if id = 25936223 then 560786837796277264529388994560 else 0) else (if id = 25936225 then 33573076215262546493440 else 0))) else (if id < 25938012 then (if id < 25938011 then (if id = 25936228 then 1742252593236245633044258164427793130061835 else 0) else (if id = 25938011 then 2439153456069569439525768911336115156287495 else 0)) else (if id < 25938013 then (if id = 25938012 then 2439153456069569439525326187789496266784775 else 0) else (if id = 25938013 then 2439153456069569439525326187789496266784775 else 0))))
private def witnessPart50 (id : ℕ) : ℕ := if id < 25939814 then (if id < 25938021 then (if id < 25938016 then (if id < 25938015 then (if id = 25938014 then 4529856543030039278268374489550296832802835 else 0) else (if id = 25938015 then 2439153456069569439491753111574233720291335 else 0)) else (if id < 25938017 then (if id = 25938016 then 2439153456069569439525326187789496266784775 else 0) else (if id = 25938017 then 2439153456069569439491753111574233720291335 else 0))) else (if id < 25939812 then (if id < 25938023 then (if id = 25938021 then 62202424169947956510720 else 0) else (if id = 25938023 then 33573076215262546493440 else 0)) else (if id < 25939813 then (if id = 25939812 then 1742252468621523358745143597010411062558725 else 0) else (if id = 25939813 then 1742252468621523358745143597010411062558725 else 0)))) else (if id < 25939819 then (if id < 25939816 then (if id < 25939815 then (if id = 25939814 then 1742252468621121028232966146483227281326085 else 0) else (if id = 25939815 then 2439153456069569439525326187789496266784775 else 0)) else (if id < 25939817 then (if id = 25939816 then 1742252468621525834625369742286500524195845 else 0) else (if id = 25939817 then 1742252468621523358745143597010411062558725 else 0))) else (if id < 25939821 then (if id < 25939820 then (if id = 25939819 then 24128343240727163043840 else 0) else (if id = 25939820 then 563262751447924240341767290880 else 0)) else (if id < 25939825 then (if id = 25939821 then 402330537338815376688353116160 else 0) else (if id = 25939825 then 563262751447924240341767290880 else 0))))
private def witnessPart51 (id : ℕ) : ℕ := if id < 25939870 then (if id < 25939856 then (if id < 25939839 then (if id < 25939834 then (if id = 25939826 then 24128343240727163043840 else 0) else (if id = 25939834 then 24128343240727163043840 else 0)) else (if id < 25939849 then (if id = 25939839 then 24128343240727163043840 else 0) else (if id = 25939849 then 24866215818425312215040 else 0))) else (if id < 25939863 then (if id < 25939860 then (if id = 25939856 then 24866215818425312215040 else 0) else (if id = 25939860 then 61907275138868696842240 else 0)) else (if id < 25939865 then (if id = 25939863 then 24866215818425312215040 else 0) else (if id = 25939865 then 80796741087939463741440 else 0)))) else (if id < 25941613 then (if id < 25939880 then (if id < 25939875 then (if id = 25939870 then 81682188181177242746880 else 0) else (if id = 25939875 then 80796741087939463741440 else 0)) else (if id < 25939885 then (if id = 25939880 then 80796741087939463741440 else 0) else (if id = 25939885 then 90241474062474847191040 else 0))) else (if id < 25941615 then (if id < 25941614 then (if id = 25941613 then 1742252468621523358745143597010411062558725 else 0) else (if id = 25941614 then 1742252468621121028232375848421068761989125 else 0)) else (if id < 25943414 then (if id = 25941615 then 2439153456070132702243201035814575487582215 else 0) else (if id = 25943414 then 3832955306351341657246586859324214335242245 else 0))))
private def witnessPart52 (id : ℕ) : ℕ := if id < 26474418 then (if id < 26474409 then (if id < 25945215 then (if id < 25943420 then (if id = 25943415 then 2439153456070132702243496184845654747250695 else 0) else (if id = 25943420 then 2439153456070132702243496184845654747250695 else 0)) else (if id < 25945220 then (if id = 25945215 then 3832955430966466262140151363512115946061835 else 0) else (if id = 25945220 then 3832955430966466262111226866526351276376075 else 0))) else (if id < 26474412 then (if id < 26474410 then (if id = 26474409 then 29230148807412385046433105951111324672798944919885 else 0) else (if id = 26474410 then 52614262835677096180667028946608557107349394555465 else 0)) else (if id < 26474415 then (if id = 26474412 then 29230148083284635584746677539830346379798683582475 else 0) else (if id = 26474415 then 64306321254491079094585825687080119013451624088395 else 0)))) else (if id < 26474442 then (if id < 26474430 then (if id < 26474427 then (if id = 26474418 then 29230148083284636233791212496919513916612127227915 else 0) else (if id = 26474427 then 29230148780182919468722229957359797766624611663885 else 0)) else (if id < 26474433 then (if id = 26474430 then 75998379651529683379162325007793387005907274302285 else 0) else (if id = 26474433 then 29230148780182919468722229957359797766624611663885 else 0))) else (if id < 26474448 then (if id < 26474445 then (if id = 26474442 then 29230148780182919468722229957359797766624611663885 else 0) else (if id = 26474445 then 75998379580733401096225276890027035582506500882445 else 0)) else (if id < 26474457 then (if id = 26474448 then 29230148780182919468722229957359797766624611663885 else 0) else (if id = 26474457 then 29230150173979494376886176303342189807147205787665 else 0))))
private def witnessPart53 (id : ℕ) : ℕ := if id < 26476215 then (if id < 26476211 then (if id < 26474490 then (if id < 26474475 then (if id = 26474460 then 75998379580733401096225276890027035582506500882445 else 0) else (if id = 26474475 then 75998379580733401096225276890027035582506500882445 else 0)) else (if id < 26476210 then (if id = 26474490 then 75998380974529976004389223236009427623029095006225 else 0) else (if id = 26476210 then 64306321243604698239244818120275415891044384113355 else 0))) else (if id < 26476213 then (if id < 26476212 then (if id = 26476211 then 29230148872746473258486655758253702755900053521485 else 0) else (if id = 26476212 then 29230148083291506671457583306190869790114243149835 else 0)) else (if id < 26476214 then (if id = 26476213 then 29230148083284632015042587297136351765070646083595 else 0) else (if id = 26476214 then 29230148083284632015517956272221937817020188852235 else 0)))) else (if id < 26476219 then (if id < 26476217 then (if id < 26476216 then (if id = 26476215 then 64306321183697493235267541983869030108274731515915 else 0) else (if id = 26476216 then 29230148143181078579994590092778544422189008159435 else 0)) else (if id < 26476218 then (if id = 26476217 then 29230148083284632014640256784368601746363314601995 else 0) else (if id = 26476218 then 29230148083284632014640256784368601746363314601995 else 0))) else (if id < 26476224 then (if id < 26476220 then (if id = 26476219 then 29230148083284632015517956272221937817020188852235 else 0) else (if id = 26476220 then 75998378883835113642143303717035839562245203820555 else 0)) else (if id < 26476228 then (if id = 26476224 then 877699487853336070656874250240 else 0) else (if id = 26476228 then 29230148083284632014640256784368601746363314601995 else 0))))
private def witnessPart54 (id : ℕ) : ℕ := if id < 26478013 then (if id < 26476234 then (if id < 26476231 then (if id < 26476230 then (if id = 26476229 then 29230148083284632014640256784368601746363314601995 else 0) else (if id = 26476230 then 64306321183697493235267541983869030108274731515915 else 0)) else (if id < 26476233 then (if id = 26476231 then 29230148083284632014640256784368601746363314601995 else 0) else (if id = 26476233 then 29230148780182919468722229957359797766624611663885 else 0))) else (if id < 26478011 then (if id < 26476246 then (if id = 26476234 then 29230148780182919468722229957359797766624611663885 else 0) else (if id = 26476246 then 29230148083284632014640256784368601746363314601995 else 0)) else (if id < 26478012 then (if id = 26478011 then 75998378257733025395611614087822145894048769246025 else 0) else (if id = 26478012 then 75998380974547525968656198081482910741778209701905 else 0)))) else (if id < 26478036 then (if id < 26478018 then (if id < 26478015 then (if id = 26478013 then 52614263483572188957264419784819045025270653517835 else 0) else (if id = 26478015 then 64306321183697493236152669111958080149430860775435 else 0)) else (if id < 26478033 then (if id = 26478018 then 64306323274392355598398588630931668210214751961105 else 0) else (if id = 26478033 then 75998381671428263459834168392253831059895815766035 else 0))) else (if id < 26478042 then (if id < 26478039 then (if id = 26478036 then 885127128089050041156129259520 else 0) else (if id = 26478039 then 885127128089050041156129259520 else 0)) else (if id < 26478045 then (if id = 26478042 then 885127128089050041156129259520 else 0) else (if id = 26478045 then 885127128089050041156129259520 else 0))))
private def witnessPart55 (id : ℕ) : ℕ := if id < 26478102 then (if id < 26478060 then (if id < 26478054 then (if id < 26478051 then (if id = 26478048 then 885127128089050041156129259520 else 0) else (if id = 26478051 then 885127128089050041156129259520 else 0)) else (if id < 26478057 then (if id = 26478054 then 885127128089050041156129259520 else 0) else (if id = 26478057 then 885127128089050041156129259520 else 0))) else (if id < 26478096 then (if id < 26478093 then (if id = 26478060 then 1046059333196150048639061852160 else 0) else (if id = 26478093 then 885127128089050041156129259520 else 0)) else (if id < 26478099 then (if id = 26478096 then 885127128089050041156129259520 else 0) else (if id = 26478099 then 1051011093353292695638565191680 else 0)))) else (if id < 26479824 then (if id < 26479815 then (if id < 26479812 then (if id = 26478102 then 1053486973431864019138316861440 else 0) else (if id = 26479812 then 29230148780189669455991393696215809534459100004365 else 0)) else (if id < 26479818 then (if id = 26479815 then 216303073376204287763314362508240482072147435716625 else 0) else (if id = 26479818 then 29230150174002195099802701663087417832737209581585 else 0))) else (if id < 26479836 then (if id < 26479827 then (if id = 26479824 then 22700721865514266391935329951438602240 else 0) else (if id = 26479827 then 25359177857084098137742944071999815680 else 0)) else (if id < 26479845 then (if id = 26479836 then 25359177857084098137742944071999815680 else 0) else (if id = 26479845 then 25525331356557212621855919954669076480 else 0))))
private def witnessPart56 (id : ℕ) : ℕ := if id < 26481625 then (if id < 26481617 then (if id < 26481615 then (if id < 26481614 then (if id = 26481613 then 64306321183704492451835177444280039236034138210315 else 0) else (if id = 26481614 then 64306321183704367837185941583502540556071679033355 else 0)) else (if id < 26481616 then (if id = 26481615 then 64306321183712384742657819869507655571747155738635 else 0) else (if id = 26481616 then 64306325365093967947028544760672217997677002227735 else 0))) else (if id < 26481620 then (if id < 26481619 then (if id = 26481617 then 64306325365094092561677780621449716677639461404695 else 0) else (if id = 26481619 then 64306325365094092561677780621449716677639461404695 else 0)) else (if id < 26481622 then (if id = 26481620 then 64306325365102109467149658907454831693314938109975 else 0) else (if id = 26481622 then 6916140768636853340124743717157601280 else 0)))) else (if id < 26481675 then (if id < 26481665 then (if id < 26481630 then (if id = 26481625 then 14849969900536735106647260657886167040 else 0) else (if id = 26481630 then 14849969900536735106647260657886167040 else 0)) else (if id < 26481670 then (if id = 26481665 then 14849969015409607017597219501756907520 else 0) else (if id = 26481670 then 14849969015409607017597219501756907520 else 0))) else (if id < 26481685 then (if id < 26481680 then (if id = 26481675 then 14849969015409607017597219501756907520 else 0) else (if id = 26481680 then 14849969015409607017597219501756907520 else 0)) else (if id < 26481690 then (if id = 26481685 then 14849969015409607017597219501756907520 else 0) else (if id = 26481690 then 14849969015409607017597219501756907520 else 0))))
private def witnessPart57 (id : ℕ) : ℕ := if id < 26487016 then (if id < 26483430 then (if id < 26483415 then (if id < 26481700 then (if id = 26481695 then 14849969015409607017597219501756907520 else 0) else (if id = 26481700 then 14849969015409607017597219501756907520 else 0)) else (if id < 26483418 then (if id = 26483415 then 64306323274407454798146004524996734915989310537745 else 0) else (if id = 26483418 then 64306321183697493235684727777108208067980573016075 else 0))) else (if id < 26483460 then (if id < 26483445 then (if id = 26483430 then 14849969015409607017597219501756907520 else 0) else (if id = 26483445 then 885127128089050041156129259520 else 0)) else (if id < 26485215 then (if id = 26483460 then 885127128089050041156129259520 else 0) else (if id = 26485215 then 75998379580756226434100523120371105685526070689805 else 0)))) else (if id < 26487020 then (if id < 26487018 then (if id < 26487017 then (if id = 26487016 then 75998378883849963612202296777171015506886270910475 else 0) else (if id = 26487017 then 75998378883849963612043840452142486822903089987595 else 0)) else (if id < 26487019 then (if id = 26487018 then 75998378883860597435124992651036667238229205581835 else 0) else (if id = 26487019 then 75998378883852622068035410283888294437023651201035 else 0))) else (if id < 26487023 then (if id < 26487022 then (if id = 26487020 then 75998378883835113643028430845124889603401333080075 else 0) else (if id = 26487022 then 111074552681171787649262606275581183883510903734285 else 0)) else (if id < 26487024 then (if id = 26487023 then 75998379580750909522117383456879490457284948262925 else 0) else (if id = 26487024 then 75998379580733401097110404018116085623662630141965 else 0))))
private def witnessPart58 (id : ℕ) : ℕ := if id < 26487034 then (if id < 26487030 then (if id < 26487027 then (if id < 26487026 then (if id = 26487025 then 885127128089050041156129259520 else 0) else (if id = 26487026 then 25483792981688934000827675984001761280 else 0)) else (if id < 26487028 then (if id = 26487027 then 17508425892106566852454874778447380480 else 0) else (if id = 26487028 then 885127128089050041156129259520 else 0))) else (if id < 26487032 then (if id < 26487031 then (if id = 26487030 then 885127128089050041156129259520 else 0) else (if id = 26487031 then 17508425892106566852454874778447380480 else 0)) else (if id < 26487033 then (if id = 26487032 then 17508425006979438763404833622318120960 else 0) else (if id = 26487033 then 1046059333196150048639061852160 else 0)))) else (if id < 26487040 then (if id < 26487038 then (if id < 26487036 then (if id = 26487034 then 885127128089050041156129259520 else 0) else (if id = 26487036 then 17508425892106566852454874778447380480 else 0)) else (if id < 26487039 then (if id = 26487038 then 885127128089050041156129259520 else 0) else (if id = 26487039 then 885127128089050041156129259520 else 0))) else (if id < 26487042 then (if id < 26487041 then (if id = 26487040 then 17508425006979438763404833622318120960 else 0) else (if id = 26487041 then 885127128089050041156129259520 else 0)) else (if id < 26487044 then (if id = 26487042 then 885127128089050041156129259520 else 0) else (if id = 26487044 then 1046059333196150048639061852160 else 0))))
private def witnessPart59 (id : ℕ) : ℕ := if id < 26487069 then (if id < 26487055 then (if id < 26487052 then (if id < 26487050 then (if id = 26487047 then 885127128089050041156129259520 else 0) else (if id = 26487050 then 885127128089050041156129259520 else 0)) else (if id < 26487053 then (if id = 26487052 then 885127128089050041156129259520 else 0) else (if id = 26487053 then 885127128089050041156129259520 else 0))) else (if id < 26487061 then (if id < 26487058 then (if id = 26487055 then 1046059333196150048639061852160 else 0) else (if id = 26487058 then 885127128089050041156129259520 else 0)) else (if id < 26487066 then (if id = 26487061 then 885127128089050041156129259520 else 0) else (if id = 26487066 then 1046059333196150048639061852160 else 0)))) else (if id < 26492430 then (if id < 26492420 then (if id < 26490630 then (if id = 26487069 then 885127128089050041156129259520 else 0) else (if id = 26490630 then 14891508436337218834775512111486074880 else 0)) else (if id < 26492425 then (if id = 26492420 then 75998378883852622068193866608916823121006832123915 else 0) else (if id = 26492425 then 75998378883852663606568734887537851364977499439115 else 0))) else (if id < 26492465 then (if id < 26492455 then (if id = 26492430 then 17549964425431170502011802732295618560 else 0) else (if id = 26492455 then 1046059333196150048639061852160 else 0)) else (if id < 26494230 then (if id = 26492465 then 99382494284110354457255323286544094563291820457995 else 0) else (if id = 26494230 then 75998378883852663605525151434420272639838189256715 else 0))))
private def witnessPart60 (id : ℕ) : ℕ := if id < 26505033 then (if id < 26496066 then (if id < 26496033 then (if id < 26496027 then (if id = 26496024 then 75998378883852622068196342488995394444506583793675 else 0) else (if id = 26496027 then 75998378883852622068196342488995394444506583793675 else 0)) else (if id < 26496039 then (if id = 26496033 then 99382494981026191874404707406941237616679492780045 else 0) else (if id = 26496039 then 99382494284110354455894827183369458470186148429835 else 0))) else (if id < 26499645 then (if id < 26499630 then (if id = 26496066 then 75998379580733401096225276890027035582506500882445 else 0) else (if id = 26499630 then 75998379580750951059607124607411468660099486318605 else 0)) else (if id < 26501430 then (if id = 26499645 then 75998379580733401096225276890027035582506500882445 else 0) else (if id = 26501430 then 75998379580750951060653183940607618708738548170765 else 0)))) else (if id < 27016213 then (if id < 27016210 then (if id < 26506830 then (if id = 26505033 then 75998379580750951059607124607411468660099486318605 else 0) else (if id = 26506830 then 111074554771866733088572699121775314476702739726355 else 0)) else (if id < 27016211 then (if id = 27016210 then 686560686264489918674111951059969336010193058987895423435 else 0) else (if id = 27016211 then 490400520436786306758001946174225199035948941581216907725 else 0))) else (if id < 27016215 then (if id < 27016214 then (if id = 27016213 then 490400485726125926418607930561506227257211008617519776455 else 0) else (if id = 27016214 then 490400508105252331575783209337586245899839191650637185035 else 0)) else (if id < 27016220 then (if id = 27016215 then 686560662240898150787850598869734057896290900535481991175 else 0) else (if id = 27016220 then 686560662240898188908925674297375352078174437331380994055 else 0))))
private def witnessPart61 (id : ℕ) : ℕ := if id < 27018021 then (if id < 27016270 then (if id < 27016255 then (if id < 27016235 then (if id = 27016230 then 686560685624924348082297290128691381356819215030402678795 else 0) else (if id = 27016235 then 1667361619991337179132003371455975659478399201405059465235 else 0)) else (if id < 27016265 then (if id = 27016255 then 686560720700963644023967327017127366547611686772783710225 else 0) else (if id = 27016265 then 686560720700963644023967327017127366547611686772783710225 else 0))) else (if id < 27018015 then (if id < 27018012 then (if id = 27016270 then 1667361608299324080484780025826496997748135044157599121425 else 0) else (if id = 27018012 then 686560662880463661489966445572755971837102767180919603655 else 0)) else (if id < 27018018 then (if id = 27018015 then 686560662240898150797300615209747002026634336636248260615 else 0) else (if id = 27018018 then 686560662880463661489966445572755971837102767180919603655 else 0)))) else (if id < 27019815 then (if id < 27018039 then (if id < 27018033 then (if id = 27018021 then 2255842105782301046434447633900845989196767700718740045835 else 0) else (if id = 27018033 then 686560697316937446729520635758170043087083372277863022605 else 0)) else (if id < 27018063 then (if id = 27018039 then 686560662240898150787850598869734057896290900535481991175 else 0) else (if id = 27018063 then 885127180846734947362191441920 else 0))) else (if id < 27019905 then (if id < 27019821 then (if id = 27019815 then 686560662241056695753190524912806610738218577897656680455 else 0) else (if id = 27019821 then 1275041253259979905917838757236134922760996021469611819025 else 0)) else (if id < 27021615 then (if id = 27019905 then 23074567239328773981196074378309140480 else 0) else (if id = 27021615 then 686560662241056695148246403081893664841307749211168309255 else 0))))
private def witnessPart62 (id : ℕ) : ℕ := if id < 27558014 then (if id < 27027021 then (if id < 27023505 then (if id < 27023415 then (if id = 27021635 then 249141137764834305409344352577243413887057920 else 0) else (if id = 27023415 then 686560662241056695157696382801164299677313014411025973255 else 0)) else (if id < 27025215 then (if id = 27023505 then 249141137764834305409344352577243413887057920 else 0) else (if id = 27025215 then 1275041218184189751111648944027925289196321253642482745355 else 0))) else (if id < 27558012 then (if id < 27558011 then (if id = 27027021 then 1078881040664268522666622370537566414683763505346520285195 else 0) else (if id = 27558011 then 11518577519045902898583218029539484103614446229883036903956808145 else 0)) else (if id < 27558013 then (if id = 27558012 then 11518576930567580678105676365727723465085844982238821848039817675 else 0) else (if id = 27558013 then 11518576936697561653940645219031746535052001453499267068475474635 else 0)))) else (if id < 27558019 then (if id < 27558016 then (if id < 27558015 then (if id = 27558014 then 18100620274391595619824769306985045579109210948486323003951678155 else 0) else (if id = 27558015 then 11518576919837451411001398105369553465370698853985943972168597515 else 0)) else (if id < 27558017 then (if id = 27558016 then 11518576919837451959064550225533223219393838877673926967756324875 else 0) else (if id = 27558017 then 11518576930567614566516347606193319887245422154734931704052187595 else 0))) else (if id < 27558022 then (if id < 27558021 then (if id = 27558019 then 11518576936697562841569269910786171224442783532575831109123441355 else 0) else (if id = 27558021 then 18100620257529216486778819486090817952958336915471609618470273035 else 0)) else (if id < 27558026 then (if id = 27558022 then 11518576527518592309768339672966884151882578037118297029935628295 else 0) else (if id = 27558026 then 11518576544378703192273059358219832156931522692020201171302744775 else 0))))
private def witnessPart63 (id : ℕ) : ℕ := if id < 27559820 then (if id < 27558091 then (if id < 27558056 then (if id < 27558042 then (if id = 27558035 then 18100620257529216486778819486090817952958336915471609618470273035 else 0) else (if id = 27558042 then 18100620257529216486778819486090817952958336915471609618470273035 else 0)) else (if id < 27558077 then (if id = 27558056 then 18100620257529216486778819486090817952958336915471609618470273035 else 0) else (if id = 27558077 then 27973685852545152752294539205776718654571975233001578501272240145 else 0))) else (if id < 27559814 then (if id < 27558133 then (if id = 27558091 then 18100620257529216486778819486090817952958336915471609618470273035 else 0) else (if id = 27558133 then 27973685852545152752294539205776718654571975233001578501272240145 else 0)) else (if id < 27559815 then (if id = 27559814 then 21391642142463430444161261095653288033631043104993388672105841485 else 0) else (if id = 27559815 then 11518577115996880002269661292022122860134724403713837419003379725 else 0)))) else (if id < 27565220 then (if id < 27563415 then (if id < 27559835 then (if id = 27559820 then 11518577135921981966664704160305261061431149193905284074117530445 else 0) else (if id = 27559835 then 21391642122534528575284059410202748235343996089076312643785981965 else 0)) else (if id < 27565215 then (if id = 27563415 then 11518576919837450771594431782549507033792004397611840335746433035 else 0) else (if id = 27565215 then 18100620257529216487027960646680989248486836723481968077023739915 else 0))) else (if id < 28099815 then (if id < 28099812 then (if id = 27565220 then 18100620257529216487027962084905680687765810782279015109643730955 else 0) else (if id = 28099812 then 193249656467758997559791034302387377476014850379969190029008641738932685 else 0)) else (if id < 28099818 then (if id = 28099815 then 193249656622024450600180325272572072722625302362678002112109587898041165 else 0) else (if id = 28099818 then 193249656287736711124159785213174563361638537652820533007831929509117965 else 0))))
private def witnessPart64 (id : ℕ) : ℕ := if id < 28103421 then (if id < 28101613 then (if id < 28099842 then (if id = 28099821 then 358892200818786263859312602601503836278727507375329939902189092702782285 else 0) else (if id = 28099842 then 358892200973052296179295996821581079967576096852066372765132500570997965 else 0)) else (if id < 28101614 then (if id = 28101613 then 193249653176750471400097276051100476740796043484002994621261864459043275 else 0) else (if id < 28101621 then (if id = 28101614 then 303678016231713709025603243011220064967824765603308206028020916449182795 else 0) else (if id = 28101621 then 303678019419865646153681483439979606695085086869973283912965118365533005 else 0)))) else (if id < 28643415 then (if id < 28105215 then (if id = 28103421 then 469320569864294177478239980125018176691414093426897297906293221273632785 else 0) else (if id = 28105215 then 303678016231700566343844777192970830888408950510857255283187278618035275 else 0)) else (if id < 28645215 then (if id = 28643415 then 3242191343226962502678452350389828852353049568618116206855820156583265575896145 else 0) else (if id < 29725215 then (if id = 28645215 then 7873892471626055060990515084207715638103276807024432002957214926685194915415245 else 0) else (if id = 29725215 then 1434079040121937456783666819768592921178896211016232968660192396018579255887805707391702139615 else 0))))

def packedWitness (h m n k : ℕ) : ℕ :=
  let id := ((h*21+m)*300+n)*1800+k
  if id<25401678 then (if id<15156033 then (if id<14079678 then (if id<14061638 then (if id<14050814 then (if id<13512610 then (witnessPart0 id) else (witnessPart1 id)) else (if id<14059812 then (witnessPart2 id) else (witnessPart3 id))) else (if id<14072437 then (if id<14068839 then (witnessPart4 id) else (witnessPart5 id)) else (if id<14077832 then (witnessPart6 id) else (witnessPart7 id)))) else (if id<14599826 then (if id<14099442 then (if id<14086827 then (witnessPart8 id) else (witnessPart9 id)) else (if id<14596210 then (witnessPart10 id) else (witnessPart11 id))) else (if id<15141615 then (if id<15136224 then (witnessPart12 id) else (witnessPart13 id)) else (if id<15147034 then (witnessPart14 id) else (witnessPart15 id))))) else (if id<24852633 then (if id<24314410 then (if id<16218026 then (if id<15678021 then (witnessPart16 id) else (witnessPart17 id)) else (if id<18385215 then (witnessPart18 id) else (witnessPart19 id))) else (if id<24849008 then (if id<24318019 then (witnessPart20 id) else (witnessPart21 id)) else (if id<24850815 then (witnessPart22 id) else (witnessPart23 id)))) else (if id<25394439 then (if id<25390821 then (if id<24858033 then (witnessPart24 id) else (witnessPart25 id)) else (if id<25392614 then (witnessPart26 id) else (witnessPart27 id))) else (if id<25401618 then (if id<25398011 then (witnessPart28 id) else (witnessPart29 id)) else (if id<25401641 then (witnessPart30 id) else (witnessPart31 id)))))) else (if id<25934412 then (if id<25417832 then (if id<25412430 then (if id<25408830 then (if id<25405230 then (witnessPart32 id) else (witnessPart33 id)) else (if id<25410621 then (witnessPart34 id) else (witnessPart35 id))) else (if id<25412480 then (if id<25412452 then (witnessPart36 id) else (witnessPart37 id)) else (if id<25414233 then (witnessPart38 id) else (witnessPart39 id)))) else (if id<25426839 then (if id<25419660 then (if id<25417866 then (witnessPart40 id) else (witnessPart41 id)) else (if id<25423230 then (witnessPart42 id) else (witnessPart43 id))) else (if id<25932609 then (if id<25430433 then (witnessPart44 id) else (witnessPart45 id)) else (if id<25932629 then (witnessPart46 id) else (witnessPart47 id))))) else (if id<26481613 then (if id<25943415 then (if id<25938014 then (if id<25936211 then (witnessPart48 id) else (witnessPart49 id)) else (if id<25939826 then (witnessPart50 id) else (witnessPart51 id))) else (if id<26476229 then (if id<26474460 then (witnessPart52 id) else (witnessPart53 id)) else (if id<26478048 then (witnessPart54 id) else (witnessPart55 id)))) else (if id<26496024 then (if id<26487025 then (if id<26481695 then (witnessPart56 id) else (witnessPart57 id)) else (if id<26487047 then (witnessPart58 id) else (witnessPart59 id))) else (if id<27021635 then (if id<27016230 then (witnessPart60 id) else (witnessPart61 id)) else (if id<27558035 then (witnessPart62 id) else (if id<28099821 then (witnessPart63 id) else (witnessPart64 id)))))))

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

def baseGrid (h m n : ℕ) := (h*m).lcm (h*n)
def grid (h m n k : ℕ) := (baseGrid h m n).lcm (h*k)
def basePhi (h m n : ℕ) := jointPhi (quickPhi (h*m)) (h*n) (h*m)

theorem basePhi_eq (h m n : ℕ) (hh : 0<h) (hm : 0 < m) :
    basePhi h m n = (baseGrid h m n).totient := by
  rw [basePhi,quickPhi_eq,jointPhi_eq _ _ (Nat.mul_pos hh hm),baseGrid]

def clip (bound a b c : ℕ) : ℕ :=
  if a≤b then bound else min bound ((c-1)/(a-b))

theorem le_clip {bound a b c k : ℕ} (h : k≤bound) (he : a*k<b*k+c) :
    k≤clip bound a b c := by
  unfold clip
  split
  next => exact h
  next hab =>
    refine le_min h ((Nat.le_div_iff_mul_le (by omega)).mpr ?_)
    rw [Nat.mul_comm k,Nat.sub_mul]
    omega

def cap (h m n : ℕ) : ℕ :=
  let c := clip (7*basePhi h m n) (m*n) (7*(n+m)) (7*m*n)
  if 2*m≤n then clip c n (7*quickPhi m) (7*quickPhi m*n) else c

theorem le_cap (h m n k : ℕ) (hh : 0<h) (hm : 0 < m)
    (hk : k≤7*(baseGrid h m n).totient)
    (hf : m*n*k<7*(n*k+m*k+m*n))
    (hmiddle : 2*m≤n → n*k<7*m.totient*(n+k)) : k≤cap h m n := by
  unfold cap
  rw [basePhi_eq h m n hh hm,quickPhi_eq]
  have h₁ := le_clip hk (show (m*n)*k < (7*(n+m))*k+7*m*n by nlinarith only [hf])
  split
  next ha => exact le_clip h₁ (by nlinarith only [hmiddle ha])
  next => exact h₁

def mixb (e f g : Edge) := (cross e f != cross f g) || (cross f g != cross g e)

def candidate (h m n k t pack : ℕ) : Bool :=
  let L := grid h m n k
  let e := polyEdge h L m (t/4)
  let f := polyEdge h L n (sector h L n (if t%4/2=0 then e.1 else e.2))
  let g := polyEdge h L k (sector h L k (if t%2=0 then e.1 else e.2))
  if cross e f && cross f g && cross e g then
    let u := (pack >>> (6*t))%64
    let A := twist L u e
    let B := twist L u f
    let C := twist L u g
    decide (u.gcd L=1) && mixb A B C &&
    decide ((endpoints A B C).Nodup) && (endpoints A B C).all (fun i => decide (i<L))
  else true

def sideCertificate (h m n k : ℕ) : Bool :=
  every 0 (fun t => candidate h m n k t (packedWitness h m n k)) (4*m)

def arithmeticFilter (h m n k : ℕ) : Bool :=
  let D := baseGrid h m n
  let L := grid h m n k
  let P := basePhi h m n
  let Q := jointPhi P (h*k) D
  decide (Q*m*n*k<L*(n*k+m*k+m*n) ∧
    (2*m≤n → Q*n*k<L*quickPhi m*(n+k)) ∧ Q*k≤L*P)

def checkN (h m n : ℕ) : Bool :=
  every (n+1) (fun k => !arithmeticFilter h m n k || sideCertificate h m n k)
    (cap h m n - n)

def checkM (h m : ℕ) : Bool :=
  every (m+1) (checkN h m) (max (2*m) (14*quickPhi m)-m)

theorem filter_true (h m n k : ℕ) (hh : 0<h) (hm : 0 < m) (hn : 0 < n)
    (hfirst : (grid h m n k).totient*m*n*k<grid h m n k*(n*k+m*k+m*n))
    (hsecond : 2*m≤n → (grid h m n k).totient*n*k<grid h m n k*m.totient*(n+k))
    (hlast : (grid h m n k).totient*k≤grid h m n k*(baseGrid h m n).totient) :
    arithmeticFilter h m n k=true := by
  have hd := Nat.lcm_pos (Nat.mul_pos hh hm) (Nat.mul_pos hh hn)
  simpa only [arithmeticFilter,basePhi_eq _ _ _ hh hm,jointPhi_eq _ _ hd,quickPhi_eq,
    decide_eq_true_eq,grid,baseGrid] using And.intro hfirst (And.intro hsecond hlast)

theorem reduced_sides (h m n k : ℕ) (hm : checkM h m=true)
    (hmn : m<n) (hnk : n<k) (hn : n ≤ max (2*m) (14*m.totient))
    (hk : k≤cap h m n) (ha : arithmeticFilter h m n k=true) : sideCertificate h m n k=true := by
  unfold checkM at hm
  have row := (every_spec _ _ _).mp hm n (by omega) (by rw [quickPhi_eq]; omega)
  unfold checkN at row
  have cell := (every_spec _ _ _).mp row k (by omega) (by omega)
  simpa [ha] using cell

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

theorem bounded_orders (h m n k : ℕ) (hh : 0<h ∧ h≤2) (hm : 3 ≤ m) (hmn : m<n) (hnk : n<k)
    (hF : (grid h m n k).totient*m*n*k<grid h m n k*(n*k+m*k+m*n))
    (hM : 2*m≤n → (grid h m n k).totient*n*k<grid h m n k*m.totient*(n+k))
    (hK : (grid h m n k).totient*k ≤grid h m n k*(baseGrid h m n).totient) :
    m≤20 ∧ n ≤ max (2*m) (14*m.totient) ∧ k≤cap h m n := by
  let D := baseGrid h m n
  let L := grid h m n k
  let T := L.totient
  change T*m*n*k<L*(n*k+m*k+m*n) at hF
  change 2*m≤n → T*n*k<L*m.totient*(n+k) at hM
  change T*k≤L*D.totient at hK
  have hm' : 0 < m := by omega
  have hn' : 0 < n := by omega
  have hk' : 0 < k := by omega
  have hmn' := Nat.lcm_pos hm' hn'
  have hmnk' := Nat.lcm_pos hmn' hk'
  have hL : 0 < L := by simpa [L,grid,baseGrid,Nat.lcm_mul_left] using Nat.mul_pos hh.1 hmnk'
  have hT : 0<T := Nat.totient_pos.mpr hL
  have hD : D ≤2*m*n := by
    dsimp [D,baseGrid]; rw [Nat.lcm_mul_left]
    calc
      h*(m.lcm n) ≤ 2*(m*n) := Nat.mul_le_mul hh.2 (Nat.lcm_le_mul hm' hn')
      _ = _ := by ring
  have hbox : L ≤ 2*m*n*k := by
    dsimp [L,grid,baseGrid]; rw [Nat.lcm_mul_left,Nat.lcm_mul_left]
    calc
      h*((m.lcm n).lcm k) ≤ 2*((m*n)*k) :=
        Nat.mul_le_mul hh.2 ((Nat.lcm_le_mul hmn' hk').trans (Nat.mul_le_mul_right _ (Nat.lcm_le_mul hm' hn')))
      _ = _ := by ring
  have fs : m*T < 3*L := by
    apply Nat.lt_of_mul_lt_mul_right (a:=n*k)
    calc
      m*T*(n*k) = T*m*n*k := by ring
      _ < L*(n*k+m*k+m*n) := hF
      _ ≤ L*(n*k+n*k+n*k) := by
        gcongr
      _ = _ := by ring
  have ms (ha : 2*m≤n) : n*T < 2*m.totient*L := by
    apply Nat.lt_of_mul_lt_mul_right (a:=k)
    calc
      n*T*k = T*n*k := by ring
      _ < L*m.totient*(n+k) := hM ha
      _ ≤ L*m.totient*(k+k) := by gcongr
      _ = _ := by ring
  have hs : n*T≤2*m*L := by
    by_cases ha : 2*m≤n
    · exact (ms ha).le.trans (by gcongr; exact Nat.totient_le m)
    · exact Nat.mul_le_mul (by omega) (Nat.totient_le L)
  have ks : k*T≤2*m*n*L := by
    rw [Nat.mul_comm k,Nat.mul_comm _ L]
    exact hK.trans (Nat.mul_le_mul_left _ ((Nat.totient_le D).trans hD))
  have rt := order_box L m n k hL hbox
    (by rw [ratio,←mul_div_assoc,le_div_iff₀ (by exact_mod_cast hT)]; exact_mod_cast fs.le)
    (by rw [ratio,←mul_div_assoc,le_div_iff₀ (by exact_mod_cast hT)]; exact_mod_cast hs)
    (by rw [ratio,←mul_div_assoc,le_div_iff₀ (by exact_mod_cast hT)]; exact_mod_cast ks)
  have hR : L<7*T := by
    rw [ratio,div_lt_iff₀ (by exact_mod_cast hT)] at rt
    exact_mod_cast rt
  have low : m<21 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=T)
    exact fs.trans_le (by nlinarith only [hR])
  have med : n ≤ max (2*m) (14*m.totient) := by
    by_cases ha : 2*m≤n
    · apply le_trans _ (le_max_right _ _)
      apply Nat.le_of_mul_le_mul_right _ hT
      exact (ms ha).le.trans (by nlinarith only [Nat.mul_le_mul_left (2*m.totient) hR.le])
    · omega
  have high : k≤7*D.totient := by
    apply Nat.le_of_mul_le_mul_right _ hT
    rw [Nat.mul_comm k]
    exact hK.trans (by nlinarith only [Nat.mul_le_mul_right D.totient hR.le])
  refine ⟨by omega,med,le_cap h m n k hh.1 hm' high ?_ ?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=T)
    calc
      T*(m*n*k) = T*m*n*k := by ring
      _ < L*(n*k+m*k+m*n) := hF
      _ ≤ 7*T*(n*k+m*k+m*n) := Nat.mul_le_mul_right _ hR.le
      _ = _ := by ring
  · intro ha
    apply Nat.lt_of_mul_lt_mul_left (a:=T)
    calc
      T*(n*k) = T*n*k := by ring
      _ < L*m.totient*(n+k) := hM ha
      _ ≤ (7*T)*m.totient*(n+k) := by gcongr
      _ = _ := by ring

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

theorem edge_bounds (h L r j : ℕ) (hL : 0<L) (hr : 0<r) (hd : r∣L) (hj : j<r) :
    (polyEdge h L r j).1<L ∧ (polyEdge h L r j).2<L := by
  let w := L/r
  let a := offset h L r
  have hw : 0<w := Nat.div_pos (Nat.le_of_dvd hL hd) hr
  have ha : a<w := by dsimp [a,offset,w]; split <;> omega
  have hw' : r*w = L := Nat.mul_div_cancel' hd
  have Hb (j : ℕ) (h : j<r) : a+j*w<L := by
    have := Nat.mul_le_mul_right w (show j+1≤r by omega)
    rw [Nat.add_mul,Nat.one_mul,hw'] at this
    omega
  change a+j*w<L ∧ (if j+1<r then a+(j+1)*w else a)<L
  refine ⟨Hb _ hj,?_⟩
  split
  next hj' => exact Hb _ hj'
  next => simpa using Hb 0 hr

theorem selected_sector (h L r j : ℕ) (e : Edge) (hL : 0<L) (hr : 0<r) (hd : r∣L)
    (hj : j<r) (he : e.1<L ∧ e.2<L) (hc : cross e (polyEdge h L r j)=true) :
    ∃ b:ℕ, b≤1 ∧ sector h L r (if b=0 then e.1 else e.2)=j := by
  rcases cross_sector h L r j e hL hr hd hj he hc with ha|hb
  · exact ⟨0,by decide,ha⟩
  · exact ⟨1,by decide,hb⟩

theorem side_exclusion (h m n k i j l : ℕ) (hh : 0<h) (hm : 0 < m) (hn : 0<n) (hk : 0<k)
    (hi : i < m) (hj : j<n) (hl : l<k)
    (hc : sideCertificate h m n k=true) :
    let L := grid h m n k
    let e := polyEdge h L m i
    let f := polyEdge h L n j
    let g := polyEdge h L k l
    cross e f=true → cross f g=true → cross e g=true → chordDet (root L) e f g≠0 := by
  dsimp only
  let L := grid h m n k
  let e := polyEdge h L m i
  let f := polyEdge h L n j
  let g := polyEdge h L k l
  change cross e f=true → cross f g=true → cross e g=true → chordDet (root L) e f g≠0
  intro hef hfg heg hzero
  have hL : 0<L := Nat.lcm_pos (Nat.lcm_pos (Nat.mul_pos hh hm) (Nat.mul_pos hh hn)) (Nat.mul_pos hh hk)
  have dm : m∣L := (dvd_mul_left m h).trans ((Nat.dvd_lcm_left (h*m) (h*n)).trans (Nat.dvd_lcm_left _ (h*k)))
  have dn : n∣L := (dvd_mul_left n h).trans ((Nat.dvd_lcm_right (h*m) (h*n)).trans (Nat.dvd_lcm_left _ (h*k)))
  have dk : k∣L := (dvd_mul_left k h).trans (Nat.dvd_lcm_right _ (h*k))
  have he := edge_bounds h L m i hL hm dm hi
  obtain ⟨a,ha,hja⟩ := selected_sector h L n j e hL hn dn hj he hef
  obtain ⟨b,hb,hlb⟩ := selected_sector h L k l e hL hk dk hl he heg
  let t := 4*i+2*a+b
  have ht : t<4*m := by dsimp [t]; omega
  have H := (every_spec 0 _ _).mp hc t (by omega) (by omega)
  change candidate h m n k t (packedWitness h m n k)=true at H
  let u := (packedWitness h m n k >>> (6*t))%64
  let A := twist L u e
  let B := twist L u f
  let C := twist L u g
  unfold candidate at H
  dsimp only at H
  rw [show t/4=i by dsimp [t]; omega,show t%4/2=a by dsimp [t]; omega,
    show t%2=b by dsimp [t]; omega] at H
  change sector h (grid h m n k) n (if a=0 then (polyEdge h (grid h m n k) m i).1
    else (polyEdge h (grid h m n k) m i).2)=j at hja
  change sector h (grid h m n k) k (if b=0 then (polyEdge h (grid h m n k) m i).1
    else (polyEdge h (grid h m n k) m i).2)=l at hlb
  rw [hja,hlb] at H
  change (if cross e f && cross f g && cross e g then
      decide (u.gcd L=1) && mixb A B C && decide (endpoints A B C).Nodup &&
        (endpoints A B C).all (fun i => decide (i<L)) else true)=true at H
  simp only [hef,hfg,heg,Bool.and_self,if_true,Bool.and_eq_true_eq_eq_true_and_eq_true,
    decide_eq_true_eq,List.all_eq_true] at H
  obtain ⟨⟨⟨hcop,hmix⟩,hdist⟩,hbd⟩ := H
  have hmix' : mixed A B C := by simpa [mixed,mixb] using hmix
  exact mixed_det_ne L hL A B C hbd hdist hmix' (twist_det_zero L u hL hcop e f g hzero)

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

theorem edge_stride (h L r j : ℕ) (_hL : 0 < L) (_hr : 0 < r) (hd : r∣L) (hj : j < r) :
    let e := polyEdge h L r j
    e.2=e.1+L/r ∨ e.2+L=e.1+L/r := by
  let W := L/r
  let a := offset h L r
  have mul : r*W=L := Nat.mul_div_cancel' hd
  change (if j+1 < r then a+(j+1)*W else a)=a+j*W+W ∨
    (if j+1 < r then a+(j+1)*W else a)+L=a+j*W+W
  by_cases hnext : j+1 < r
  · left; rw [if_pos hnext]; ring
  · right; rw [if_neg hnext,←mul,show r=j+1 by omega]; ring

theorem cross_short (L w v : ℕ) (e f : Edge)
    (he : e.1 < L ∧ e.2 < L) (hf : f.1 < L ∧ f.2 < L)
    (hv : 0 < v) (hwv : v < w) (hw : 2*w < L)
    (we : e.2=e.1+w ∨ e.2+L=e.1+w) (wf : f.2=f.1+v ∨ f.2+L=f.1+v) :
    (cross e f=true ↔ ccw f e.1 ∨ ccw f e.2) ∧ ¬(ccw f e.1 ∧ ccw f e.2) := by
  rcases e with ⟨a,b⟩; rcases f with ⟨c,d⟩
  have build : (ccw (c,d) a ∨ ccw (c,d) b) → cross (a,b) (c,d)=true := by
    unfold ccw cross distinctEnds inside
    simp only [Bool.and_eq_true_eq_eq_true_and_eq_true,bne_iff_ne,ne_eq,decide_eq_decide]
    rcases le_total a b with hab|hab
    · rw [min_eq_left hab,max_eq_right hab]
      split_ifs <;> omega
    · rw [min_eq_right hab,max_eq_left hab]
      split_ifs <;> omega
  refine ⟨⟨cross_ccw _ _,build⟩,?_⟩
  unfold ccw
  split_ifs <;> omega

theorem cross_symm (e f : Edge) : cross e f=cross f e := by
  rcases e with ⟨a,b⟩; rcases f with ⟨c,d⟩
  apply Bool.eq_iff_iff.mpr
  unfold cross distinctEnds inside
  simp only [Bool.and_eq_true_eq_eq_true_and_eq_true,bne_iff_ne,ne_eq,decide_eq_decide]
  rcases le_total a b with ha|ha <;> rcases le_total c d with hb|hb
  · rw [min_eq_left ha,max_eq_right ha,min_eq_left hb,max_eq_right hb]; omega
  · rw [min_eq_left ha,max_eq_right ha,min_eq_right hb,max_eq_left hb]; omega
  · rw [min_eq_right ha,max_eq_left ha,min_eq_left hb,max_eq_right hb]; omega
  · rw [min_eq_right ha,max_eq_left ha,min_eq_right hb,max_eq_left hb]; omega

theorem no_same_cross (h L r i j : ℕ) (hL : 0 < L) (hr : 3 ≤ r) (hd : r∣L) (hi : i < r) (hj : j < r) :
    cross (polyEdge h L r i) (polyEdge h L r j)=false := by
  let a := offset h L r
  let w := L/r
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd hL hd) (by omega)
  have exclude (i j : ℕ) (hi : i < r) (hj : j < r) :
      ¬ccw (polyEdge h L r i) (a+j*w) := by
    unfold ccw polyEdge
    change ¬(if a+i*w ≤ (if i+1 < r then a+(i+1)*w else a)
      then a+i*w < a+j*w ∧ a+j*w<(if i+1 < r then a+(i+1)*w else a)
      else a+i*w < a+j*w ∨ a+j*w<(if i+1 < r then a+(i+1)*w else a))
    by_cases hn : i+1 < r
    · rw [if_pos hn,if_pos (by nlinarith : a+i*w ≤ a+(i+1)*w)]
      intro h'
      have ha : i*w < j*w := by omega
      have hb : j*w<(i+1)*w := by omega
      have := Nat.lt_of_mul_lt_mul_right ha
      have := Nat.lt_of_mul_lt_mul_right hb
      omega
    · rw [if_neg hn]
      have hj' : j*w ≤ i*w := Nat.mul_le_mul_right _ (by omega)
      split <;> omega
  cases hc : cross (polyEdge h L r i) (polyEdge h L r j)
  · rfl
  · obtain ha|hb := cross_ccw _ _ hc
    · exact False.elim (exclude j i hj hi ha)
    · change ccw _ (if i+1 < r then a+(i+1)*w else a) at hb
      split at hb
      next hh => exact False.elim (exclude j (i+1) hj hh hb)
      next => exact False.elim (exclude j 0 hj (by omega) (by simpa using hb))

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

theorem root_scale (d w : ℕ) (hw : 0<w) : root (d*w)^w=root d := by
  unfold root
  rw [←Complex.exp_nat_mul,Nat.cast_mul]
  congr 1
  have hw' : (w:ℂ)≠0 := by exact_mod_cast hw.ne'
  by_cases hd : (d:ℂ)=0
  · simp [hd]
  · field_simp

theorem root_grid_mem (L d : ℕ) (hd : d∣L) (hl : 0<L) (x : ℤ)
    (hx : ((L/d:ℕ):ℤ) ∣ x) : (root L)^x ∈ coeffField d := by
  obtain ⟨w,hw⟩ := hd
  subst L
  have hdp : 0<d := by by_contra! hn; simp [show d=0 by omega] at hl
  have hwp : 0<w := by by_contra! hn; simp [show w=0 by omega] at hl
  rw [Nat.mul_div_cancel_left w hdp] at hx
  obtain ⟨j,rfl⟩ := hx
  rw [zpow_mul,zpow_natCast,root_scale _ _ hwp]
  exact (coeffField d).toSubfield.zpow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) j

theorem root_ne_of_gap (L s t : ℕ) (hL : 0<L) (hst : s<t) (hwidth : t<s+L) :
    (root L)^s ≠ (root L)^t := by
  intro he
  have hz := (primitive L hL).ne_zero hL.ne'
  have hpow : (root L)^((t:ℤ)-s)=1 := by
    rw [zpow_sub₀ hz,zpow_natCast,zpow_natCast,he,div_self (pow_ne_zero t hz)]
  have hd := ((primitive L hL).zpow_eq_one_iff_dvd _).mp hpow
  have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega : (t:ℤ)-s<L) hd
  omega

theorem cross_normal_ne (L : ℕ) (e f : Edge) (hb : ∀ i∈[e.1,e.2,f.1,f.2], i<L)
    (hc : cross e f=true) : coefT (root L) e ≠ coefT (root L) f := by
  rcases e with ⟨a,b⟩; rcases f with ⟨c,d⟩
  have ba : a<L := hb a (by simp)
  have bb : b<L := hb b (by simp)
  have bc : c<L := hb c (by simp)
  have bd : d<L := hb d (by simp)
  have hh := hc
  unfold cross at hh
  rw [Bool.and_eq_true_eq_eq_true_and_eq_true] at hh
  obtain ⟨hneq,_⟩ := hh
  simp only [distinctEnds,Bool.and_eq_true_eq_eq_true_and_eq_true,bne_iff_ne] at hneq
  have hx : ¬((min a b<c ∧ c < max a b) ↔ (min a b<d ∧ d < max a b)) := by
    intro h
    have hv : inside (a,b) c = inside (a,b) d := by
      simp only [inside,decide_eq_decide]; exact h
    simp [cross,hv] at hc
  have signs : (a+b<c+d ∧ c+d<a+b+L) ∨ (c+d<a+b ∧ a+b<c+d+L) := by
    rcases le_total a b with hab|hab
    · rw [min_eq_left hab,max_eq_right hab] at hx; omega
    · rw [min_eq_right hab,max_eq_left hab] at hx; omega
  rcases signs with hs|hs
  · exact root_ne_of_gap _ _ _ (by omega) hs.1 hs.2
  · exact (root_ne_of_gap _ _ _ (by omega) hs.1 hs.2).symm

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145
open Complex
open scoped ComplexConjugate

def sameEnds (e f : Edge) : Prop :=
  (e.1=f.1 ∧ e.2=f.2) ∨ (e.1=f.2 ∧ e.2=f.1)

noncomputable def residual (L : ℕ) (e : Edge) (p : ℂ) :=
  coefS (root L) e-p-coefT (root L) e*conj p

theorem residual_blend (L : ℕ) (e : Edge) (a b : ℝ) (x y : ℂ) (hab : a+b=1) :
    residual L e (a•x+b•y) = a*residual L e x+b*residual L e y := by
  simp only [residual,real_smul,map_add,map_mul,conj_ofReal]
  have h : (a:ℂ)+b=1 := by exact_mod_cast hab
  linear_combination -(coefS (root L) e)*h

theorem weighted_residual (L : ℕ) (e f : Edge) (a b : ℝ) (hab : a+b=1) :
    residual L e (a•(root L)^f.1+b•(root L)^f.2) =
    4*midPhase L e*((a*testSide L e f.1+b*testSide L e f.2 : ℝ):ℂ) := by
  rw [residual_blend _ _ _ _ _ _ hab]
  simp only [residual,line_at_vertex,ofReal_add,ofReal_mul]
  ring

theorem side_zero_iff (L : ℕ) (e : Edge) (i : ℕ) (he : e.1<L ∧ e.2<L) (hi : i<L) :
    testSide L e i=0 ↔ i=e.1 ∨ i=e.2 := by
  constructor
  · intro h
    by_contra! hn
    have hs := side_sign L e i he.1 he.2 hi hn.1 hn.2
    cases hh : inside e i
    · linarith [hs.2.2 hh]
    · linarith [hs.1.2 hh]
  · rintro (rfl|rfl) <;> simp [testSide]

theorem proper_cross_ne (L : ℕ) (e f : Edge) (he : e.1<L ∧ e.2<L) (hf : f.1<L ∧ f.2<L)
    (he' : e.1≠e.2) (hf' : f.1≠f.2) (hn : ¬sameEnds e f) (p : ℂ)
    (hep : isProper L e p) (hfp : isProper L f p) : cross e f=true := by
  obtain ⟨a,b,ha,hb,hab,hpoint⟩ := hfp
  have hr : residual L e p=0 := by
    unfold residual; linear_combination -(proper_line L e p hep)
  have hz := weighted_residual L e f a b hab
  rw [hpoint] at hz
  rw [hr] at hz
  have hw : a*testSide L e f.1+b*testSide L e f.2=0 := by
    exact_mod_cast (mul_eq_zero.mp hz.symm).resolve_left (mul_ne_zero (by norm_num) (mid_ne _ _))
  have eqs (h : testSide L e f.1=0 ∨ testSide L e f.2=0) : False := by
    have zz : testSide L e f.1=0 ∧ testSide L e f.2=0 := by
      rcases h with h|h
      · rw [h, mul_zero,zero_add] at hw
        exact ⟨h,(mul_eq_zero.mp hw).resolve_left hb.ne'⟩
      · rw [h, mul_zero,add_zero] at hw
        exact ⟨(mul_eq_zero.mp hw).resolve_left ha.ne',h⟩
    rw [side_zero_iff L e _ he hf.1,side_zero_iff L e _ he hf.2] at zz
    unfold sameEnds at hn
    omega
  have na : ¬(f.1=e.1 ∨ f.1=e.2) := fun h => eqs (Or.inl ((side_zero_iff _ _ _ he hf.1).mpr h))
  have nb : ¬(f.2=e.1 ∨ f.2=e.2) := fun h => eqs (Or.inr ((side_zero_iff _ _ _ he hf.2).mpr h))
  apply proper_cross L (by omega) e f _ _ p hep ⟨a,b,ha,hb,hab,hpoint⟩
  · simp; tauto
  · simp; omega

private theorem weights_of_sign (x y : ℝ) (hx : x<0) (hy : 0<y) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ a+b=1 ∧ a*x+b*y=0 := by
  have hp : 0<y-x := by linarith
  refine ⟨y/(y-x),-x/(y-x),div_pos hy hp,div_pos (neg_pos.mpr hx) hp,?_,?_⟩ <;>
    field_simp <;> ring

private theorem line_meets (L : ℕ) (e f : Edge) (he : e.1<L ∧ e.2<L) (hf : f.1<L ∧ f.2<L)
    (hc : cross e f=true) : ∃ p, isProper L f p ∧ residual L e p=0 := by
  unfold cross at hc
  rw [Bool.and_eq_true_eq_eq_true_and_eq_true] at hc
  obtain ⟨hd,hx⟩ := hc
  simp only [distinctEnds,Bool.and_eq_true_eq_eq_true_and_eq_true,bne_iff_ne] at hd
  have hs := side_sign L e f.1 he.1 he.2 hf.1 (by tauto) (by tauto)
  have ht := side_sign L e f.2 he.1 he.2 hf.2 (by tauto) (by tauto)
  have w : ∃ a b : ℝ, 0<a ∧ 0<b ∧ a+b=1 ∧ a*testSide L e f.1+b*testSide L e f.2=0 := by
    cases hi : inside e f.1 <;> cases hj : inside e f.2
    · simp [hi,hj] at hx
    · obtain ⟨a,b,ha,hb,hab,hxy⟩ := weights_of_sign _ _ (ht.1.2 hj) (hs.2.2 hi)
      exact ⟨b,a,hb,ha,by linarith,by linarith⟩
    · exact weights_of_sign _ _ (hs.1.2 hi) (ht.2.2 hj)
    · simp [hi,hj] at hx
  obtain ⟨a,b,ha,hb,hab,hw⟩ := w
  refine ⟨_,⟨a,b,ha,hb,hab,rfl⟩,?_⟩
  rw [weighted_residual L e f a b hab,hw]; simp

private theorem residual_unique (L : ℕ) (e f : Edge) (hT : coefT (root L) e≠coefT (root L) f)
    (p q : ℂ) (a : residual L e p=0) (b : residual L f p=0)
    (c : residual L e q=0) (d : residual L f q=0) : p=q := by
  unfold residual at a b c d
  have hz : (coefT (root L) e-coefT (root L) f)*(conj p-conj q)=0 := by
    linear_combination -a+b+c-d
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hT))
  simpa using congrArg (starRingEnd ℂ) hx

theorem cross_intersection (L : ℕ) (e f : Edge) (he : e.1<L ∧ e.2<L) (hf : f.1<L ∧ f.2<L)
    (hc : cross e f=true) : ∃! p, isProper L e p ∧ isProper L f p := by
  obtain ⟨p,hpf,hpe⟩ := line_meets _ _ _ he hf hc
  obtain ⟨q,hqe,hqf⟩ := line_meets _ _ _ hf he (by rwa [cross_symm])
  have hn := cross_normal_ne L e f (by simp; tauto) hc
  have z (e : Edge) (x : ℂ) (hh : isProper L e x) : residual L e x=0 := by
    unfold residual
    linear_combination -(proper_line L e x hh)
  have eqn := residual_unique _ _ _ hn p q hpe (z _ _ hpf) (z _ _ hqe) hqf
  subst q
  exact ⟨p,⟨hqe,hpf⟩,fun y hy => residual_unique _ _ _ hn y p (z _ _ hy.1) (z _ _ hy.2) hpe (z _ _ hpf)⟩

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145
open Finset



def sharedIndex (h m k i : ℕ) : Prop := ∃ j<k, marker h i*k=marker h j*m

private theorem reduced_eq (a b u v : ℕ) (ha : 0<a) (cop : a.Coprime b)
    (he : u*b=v*a) : ∃ x, u=a*x ∧ v=b*x := by
  have dv : a∣u*b := he ▸ dvd_mul_left _ _
  obtain ⟨x,hx⟩ := cop.dvd_of_dvd_mul_right dv
  refine ⟨x,hx,?_⟩
  apply Nat.eq_of_mul_eq_mul_right ha
  rw [←he,hx]; ring

private theorem odd_factors {a t y : ℕ} (hy : a*t=2*y+1) :
    a%2=1 ∧ t%2=1 := by
  have z' : (a%2*(t%2))%2=1 := by rw [←Nat.mul_mod,hy]; omega
  rcases Nat.mod_two_eq_zero_or_one a with ha|ha <;>
    rcases Nat.mod_two_eq_zero_or_one t with ht|ht <;> simp_all

theorem shared_reduced (h a b d i : ℕ) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (co : a.Coprime b) (hi : i<d*a) :
    sharedIndex h (d*a) (d*b) i ↔
      (h=2 → a%2=1 ∧ b%2=1) ∧ ∃ t<d, i=a*t+(if h=2 then a/2 else 0) := by
  have reduce (u v : ℕ) : u*(d*b)=v*(d*a) ↔ u*b=v*a := by
    rw [show u*(d*b)=u*b*d by ring,show v*(d*a)=v*a*d by ring,Nat.mul_left_inj hd.ne']
  unfold sharedIndex marker
  by_cases hh : h=2
  · simp only [hh,if_true,forall_const]
    constructor
    · rintro ⟨j,hj,he⟩
      obtain ⟨s,hsi,hsj⟩ := reduced_eq _ _ _ _ ha co ((reduce _ _).mp he)
      obtain ⟨hao,hso⟩ := odd_factors hsi.symm
      have hbo := (odd_factors hsj.symm).1
      have hs : s=2*(s/2)+1 := by omega
      have ha' : a=2*(a/2)+1 := by omega
      have heq : i=a*(s/2)+a/2 := by
        rw [hs] at hsi
        nlinarith only [hsi,ha']
      have ht : s/2<d := by
        by_contra! hn
        have := Nat.mul_le_mul_left a hn
        rw [Nat.mul_comm d a] at hi
        omega
      exact ⟨⟨hao,hbo⟩,s/2,ht,heq⟩
    · rintro ⟨⟨hao,hbo⟩,t,ht,rfl⟩
      refine ⟨b*t+b/2,?_,(reduce _ _).mpr ?_⟩
      · have := Nat.mul_le_mul_left b (show t+1≤d by omega)
        nlinarith only [this,show b/2<b by omega]
      · have ha' : a=2*(a/2)+1 := by omega
        have hb' : b=2*(b/2)+1 := by omega
        nlinarith only [congrArg (·*b) ha',congrArg (·*a) hb']
  · simp only [hh,if_false,false_implies,true_and,add_zero]
    constructor
    · rintro ⟨j,hj,he⟩
      obtain ⟨s,hs,_⟩ := reduced_eq _ _ _ _ ha co ((reduce _ _).mp he)
      refine ⟨s,?_,hs⟩
      exact Nat.lt_of_mul_lt_mul_left (a:=a) (by nlinarith only [hs,hi])
    · rintro ⟨s,hs,rfl⟩
      exact ⟨b*s,by simpa [mul_comm] using Nat.mul_lt_mul_of_pos_left hs hb,
        (reduce _ _).mpr (by ring)⟩

theorem reduced_parity (a b d : ℕ) (ha : 0<a) (hb : 0<b) (hd : 0<d) (co : a.Coprime b) :
    a%2=1 ∧ b%2=1 ↔ (d*a).factorization 2=(d*b).factorization 2 := by
  simp only [Nat.factorization_mul hd.ne' ha.ne',Nat.factorization_mul hd.ne' hb.ne',
    Finsupp.add_apply,Nat.add_left_cancel_iff]
  have val (x : ℕ) (hx : 0<x) : x%2=1 ↔ x.factorization 2=0 := by
    constructor
    · intro hh; exact Nat.factorization_eq_zero_of_not_dvd (by omega)
    · intro hh
      by_contra! hs
      have hv := Nat.prime_two.factorization_pos_of_dvd hx.ne' (by omega : 2∣x)
      omega
  rw [val a ha,val b hb]
  have ha' : a.factorization 2=0 ∨ b.factorization 2=0 := by
    by_contra! hn
    have hdiv := Nat.dvd_gcd (Nat.dvd_of_factorization_pos hn.1)
      (Nat.dvd_of_factorization_pos hn.2)
    rw [co.gcd_eq_one] at hdiv
    norm_num at hdiv
  omega

theorem common_card (h m k : ℕ) (hm : 0 < m) (hk : 0<k) :
    ((Finset.range m).filter (fun i => ∃ j ∈ Finset.range k, marker h i*k=marker h j*m)).card =
    (if h=2 ∧ m.factorization 2≠k.factorization 2 then 0 else m.gcd k) := by
  let d := m.gcd k
  let a := m/d
  let b := k/d
  have hd : 0<d := Nat.gcd_pos_of_pos_left _ hm
  have hma : d*a=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have hkb : d*b=k := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
  have ha : 0<a := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left _ _)) hd
  have hb : 0<b := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right _ _)) hd
  have co : a.Coprime b := Nat.coprime_div_gcd_div_gcd hd
  have crit := reduced_parity a b d ha hb hd co
  rw [hma,hkb] at crit
  have eqv (i : ℕ) (hi : i < m) : (∃ j ∈ Finset.range k, marker h i*k=marker h j*m) ↔
      (h=2 → a%2=1 ∧ b%2=1) ∧ ∃ t<d, i=a*t+(if h=2 then a/2 else 0) := by
    simpa only [Finset.mem_range,sharedIndex,hma,hkb] using
      shared_reduced h a b d i ha hb hd co (by rwa [hma])
  by_cases he : h=2 ∧ m.factorization 2≠k.factorization 2
  · rw [if_pos he,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
    exact he.2 (crit.mp (((eqv i (Finset.mem_range.mp h₁)).mp h₂).1 he.1))
  · rw [if_neg he]
    let off := if h=2 then a/2 else 0
    have hoff : off<a := by dsimp [off]; split <;> omega
    have eqset : (Finset.range m).filter (fun i => ∃ j ∈ Finset.range k, marker h i*k=marker h j*m) =
        (Finset.range d).image (fun t => a*t+off) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
      constructor
      · rintro ⟨hi,hj⟩
        obtain ⟨t,ht,hh⟩ := ((eqv i hi).mp (by simpa using hj)).2
        exact ⟨t,ht,hh.symm⟩
      · rintro ⟨t,ht,rfl⟩
        have hi : a*t+off < m := by
          have := Nat.mul_le_mul_left a (show t+1≤d by omega)
          nlinarith only [this,hoff,hma]
        refine ⟨hi,?_⟩
        simpa only [Finset.mem_range] using (eqv _ hi).mpr ⟨fun hh =>
          crit.mpr (by by_contra! hn; exact he ⟨hh,hn⟩),t,ht,rfl⟩
    rw [eqset,Finset.card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left ha
      (Nat.add_right_cancel h)),Finset.card_range]

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145
open Finset

def idxV (h L r j : ℕ) := offset h L r+j*(L/r)


theorem poly_is_pair (h L r i : ℕ) : polyEdge h L r i=(idxV h L r i,idxV h L r (nextV r i)) := by
  unfold polyEdge idxV nextV
  dsimp; split <;> simp

theorem idx_scaled (h L r j : ℕ) (hh : h=1 ∨ h=2) (hL : 0 < L) (hd : h*r∣L) :
    idxV h L r j=(L/(h*r))*marker h j := by
  obtain ⟨w,rfl⟩ := hd
  have hr : 0 < r := by by_contra! hn; simp [show r=0 by omega] at hL
  rcases hh with rfl|rfl
  · simp [idxV,offset,marker,Nat.mul_div_cancel_left _ hr,mul_comm]
  · have he : 2*r*w/r=2*w := by rw [show 2*r*w=r*(2*w) by ring,Nat.mul_div_cancel_left _ hr]
    simp [idxV,offset,marker,he,Nat.mul_div_cancel_left _ (show 0<2*r by omega)]
    ring

theorem idx_balance (h L r j : ℕ) (hh : h=1 ∨ h=2) (hL : 0 < L) (hd : h*r∣L) :
    (h*r)*idxV h L r j=L*marker h j := by
  rw [idx_scaled h L r j hh hL hd,←mul_assoc,Nat.mul_div_cancel' hd]

theorem idx_eq_iff (h L m k i j : ℕ) (hh : h=1 ∨ h=2) (hL : 0 < L) (hm : 0 < m) (hk : 0 < k)
    (hd : h*m∣L) (he : h*k∣L) :
    idxV h L m i=idxV h L k j ↔ marker h i*k=marker h j*m := by
  have p := idx_balance h L m i hh hL hd
  have q := idx_balance h L k j hh hL he
  have d : 0 < h*m*k := Nat.mul_pos (Nat.mul_pos (by omega) hm) hk
  have e : (h*m*k)*idxV h L m i=L*(marker h i*k) := by
    linear_combination k*p
  have f : (h*m*k)*idxV h L k j=L*(marker h j*m) := by
    linear_combination m*q
  rw [← Nat.mul_right_inj d.ne',e,f,Nat.mul_right_inj hL.ne']

/-- Vertices on a unit circle, starting at turn zero or half the side width. -/




theorem root_vertex (h L r j : ℕ) (hh : h=1 ∨ h=2) (hL : 0 < L) (hd : h*r∣L) :
    (root L)^(idxV h L r j)=vertex h r j := by
  rw [idx_scaled _ _ _ _ hh hL hd]
  obtain ⟨w,rfl⟩ := hd
  have hr : 0 < h*r := by by_contra! hn; simp [show h*r=0 by omega] at hL
  have hw : 0 < w := by by_contra! hn; simp [show w=0 by omega] at hL
  rw [Nat.mul_div_cancel_left _ hr,pow_mul,root_scale _ _ hw,vertex]

theorem isProper_iff_side (h L r j : ℕ) (hh : h=1 ∨ h=2) (hL : 0 < L) (hd : h*r∣L) (p : ℂ) :
    isProper L (polyEdge h L r j) p ↔ side h r j p := by
  simp only [isProper,side,poly_is_pair,root_vertex h L r _ hh hL hd]

instance ccwDec (e : Edge) (v : ℕ) : Decidable (ccw e v) := by
  unfold ccw; split <;> infer_instance

theorem one_arc_count (h L r v : ℕ) (hr : 3 ≤ r) (hL : 0 < L) (hd : r∣L) (hv : v < L) :
    (∑ j ∈ Finset.range r, if ccw (polyEdge h L r j) v then 1 else 0 : ℕ) =
    (if ∃ j ∈ Finset.range r, idxV h L r j=v then 0 else 1) := by
  classical
  let a := offset h L r
  let w := L/r
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd hL hd) (by omega)
  have hmul : r*w=L := Nat.mul_div_cancel' hd
  have ha : a < w := by dsimp [a,w,offset]; split <;> omega
  have top : sector h L r v < r := by
    change (if v<a then r-1 else (v-a)/w)<r
    split
    next => omega
    next => exact (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
  have sectors (j : ℕ) (hj : j < r) (ha : ccw (polyEdge h L r j) v) :=
    containing_sector h L r j v (by omega) hd hL hj hv ha
  by_cases hex : ∃ j ∈ Finset.range r, idxV h L r j=v
  · rw [if_pos hex]; obtain ⟨j,hj,rfl⟩ := hex
    apply Finset.sum_eq_zero
    intro i hi
    apply if_neg
    intro hin
    have sec := sectors i (Finset.mem_range.mp hi) hin
    have st : sector h L r (idxV h L r j)=j := by
      change (if a+j*w < a then r-1 else (a+j*w-a)/w)=j
      simp [Nat.mul_div_cancel _ hw]
    have he : i=j := by omega
    rw [he] at hin
    change (if idxV h L r j≤_ then idxV h L r j < idxV h L r j ∧ _ else
      idxV h L r j < idxV h L r j ∨ _) at hin
    split at hin <;> omega
  · rw [if_neg hex]
    let j := sector h L r v
    have hj : j < r := top
    have neq : ∀ i < r,idxV h L r i≠v := by simpa using hex
    have contains : ccw (polyEdge h L r j) v := by
      have hne := neq j hj
      change a+j*w≠v at hne
      change (if a+j*w≤(if j+1 < r then a+(j+1)*w else a)
        then a+j*w < v ∧ v<(if j+1 < r then a+(j+1)*w else a)
        else a+j*w < v ∨ v<(if j+1 < r then a+(j+1)*w else a))
      by_cases hv' : v < a
      · have hj' : j=r-1 := by exact if_pos hv'
        rw [if_neg (by omega : ¬j+1 < r)]
        have hp : 0 < j*w := Nat.mul_pos (by omega) hw
        rw [if_neg (by omega : ¬a+j*w ≤ a)]; omega
      · have hj' : j=(v-a)/w := by exact if_neg hv'
        have bounds := (Nat.div_eq_iff hw).mp hj'.symm
        by_cases hn : j+1 < r
        · rw [if_pos hn,if_pos (by nlinarith : a+j*w ≤ a+(j+1)*w)]
          simp only [Nat.add_mul,Nat.one_mul]
          omega
        · rw [if_neg hn,if_neg (by have := Nat.mul_pos (show 0 < j by omega) hw; omega : ¬a+j*w ≤ a)]
          omega
    rw [Finset.sum_eq_single j,if_pos contains]
    · intro i hi hne
      exact if_neg (fun hx => hne (sectors i (Finset.mem_range.mp hi) hx).symm)
    · intro h; exact False.elim (h (Finset.mem_range.mpr hj))

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

theorem stride_facts (L r : ℕ) (hr : 3 ≤ r) (hL : 0 < L) (hd : r∣L) :
    0 < L/r ∧ 2*(L/r) < L := by
  have hp := Nat.div_pos (Nat.le_of_dvd hL hd) (show 0 < r by omega)
  have he : r*(L/r)=L := Nat.mul_div_cancel' hd
  exact ⟨hp,(Nat.mul_lt_mul_of_pos_right (show 2 < r by omega) hp).trans_le he.le⟩

theorem stride_unique (L u v : ℕ) (e f : Edge) (hu : 0 < u ∧ 2*u < L) (hv : 0 < v ∧ 2*v < L)
    (he : e.2=e.1+u ∨ e.2+L=e.1+u) (hf : f.2=f.1+v ∨ f.2+L=f.1+v)
    (hs : sameEnds e f) : u=v ∧ e.1=f.1 := by unfold sameEnds at hs; omega

theorem ownEnds_ne (h L r j : ℕ) (hL : 0 < L) (hr : 3 ≤ r) (hd : r∣L) (hj : j < r) :
    (polyEdge h L r j).1≠(polyEdge h L r j).2 := by
  have := stride_facts L r hr hL hd
  have := edge_stride h L r j hL (by omega) hd hj
  omega

theorem partners (h L m k i j : ℕ) (hL : 0 < L) (hm : 3 ≤ m) (hk : m < k)
    (md : m∣L) (kd : k∣L) (hi : i < m) (hj : j < k) (p : ℂ)
    (hep : isProper L (polyEdge h L m i) p) (hfp : isProper L (polyEdge h L k j) p) :
    cross (polyEdge h L m i) (polyEdge h L k j)=true := by
  have ms := stride_facts L m hm hL md
  have ks := stride_facts L k (by omega) hL kd
  apply proper_cross_ne _ _ _ (edge_bounds _ _ _ _ hL (by omega) md hi)
    (edge_bounds _ _ _ _ hL (by omega) kd hj) (ownEnds_ne _ _ _ _ hL hm md hi)
    (ownEnds_ne _ _ _ _ hL (by omega) kd hj) _ _ hep hfp
  intro hs
  have he := (stride_unique _ _ _ _ _ ms ks (edge_stride _ _ _ _ hL (by omega) md hi)
    (edge_stride _ _ _ _ hL (by omega) kd hj) hs).1
  have ma : m*(L/m)=L := Nat.mul_div_cancel' md
  have ka : k*(L/k)=L := Nat.mul_div_cancel' kd
  rw [he] at ma
  exact (Nat.mul_lt_mul_of_pos_right hk ks.1).ne (ma.trans ka.symm)

theorem unique_index (h r i j : ℕ) (hh : h=1 ∨ h=2) (hr : 3 ≤ r) (hi : i < r) (hj : j < r)
    (p : ℂ) (he : side h r i p) (hf : side h r j p) : i=j := by
  let L := h*r
  have hL : 0 < L := Nat.mul_pos (by omega) (by omega)
  have hd : r∣L := dvd_mul_left _ _
  have st := stride_facts L r hr hL hd
  have e := (isProper_iff_side h L r i hh hL (dvd_refl _) p).mpr he
  have f := (isProper_iff_side h L r j hh hL (dvd_refl _) p).mpr hf
  by_contra hn
  have different : ¬sameEnds (polyEdge h L r i) (polyEdge h L r j) := by
    intro hs
    have eq := (stride_unique _ _ _ _ _ st st (edge_stride _ _ _ _ hL (by omega) hd hi)
      (edge_stride _ _ _ _ hL (by omega) hd hj) hs).2
    change offset h L r+i*(L/r)=offset h L r+j*(L/r) at eq
    exact hn (Nat.eq_of_mul_eq_mul_right st.1 (Nat.add_left_cancel eq))
  have x := proper_cross_ne _ _ _ (edge_bounds h L r i hL (by omega) hd hi)
    (edge_bounds h L r j hL (by omega) hd hj) (ownEnds_ne _ _ _ _ hL hr hd hi)
    (ownEnds_ne _ _ _ _ hL hr hd hj) different p e f
  rw [no_same_cross _ _ _ _ _ hL hr hd hi hj] at x
  contradiction

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145
open Finset

def pairEvents (h L m k : ℕ) : ℕ :=
  ∑ i ∈ range m, ∑ j ∈ range k,
    if cross (polyEdge h L m i) (polyEdge h L k j) then 1 else 0

theorem next_sum (m : ℕ) (f : ℕ → ℕ) : (∑ i ∈ range m, f (nextV m i))=∑ i ∈ range m, f i := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ' f]
    have h : (∑ i ∈ range m,f (nextV (m+1) i))=∑ i ∈ range m,f (i+1) :=
      Finset.sum_congr rfl (fun i hi => by simp [nextV,show i+1 < m+1 by simpa using hi])
    rw [h]; simp [nextV]

theorem pair_count (h L m k : ℕ) (hh : h=1 ∨ h=2) (hL : 0 < L) (hm : 3 ≤ m) (hk : m < k)
    (dm : h*m∣L) (dk : h*k∣L) : pairEvents h L m k =
    2*(m-(if h=2 ∧ m.factorization 2≠k.factorization 2 then 0 else m.gcd k)) := by
  classical
  have dm' := (dvd_mul_left m h).trans dm
  have dk' := (dvd_mul_left k h).trans dk
  let w := L/m
  let v := L/k
  have hp : 0 < w := Nat.div_pos (Nat.le_of_dvd hL dm') (by omega)
  have hq : 0 < v := Nat.div_pos (Nat.le_of_dvd hL dk') (by omega)
  have hw : m*w=L := Nat.mul_div_cancel' dm'
  have hv : k*v=L := Nat.mul_div_cancel' dk'
  have hsmall : v < w := by
    apply Nat.lt_of_mul_lt_mul_left (a:=m)
    rw [hw,←hv]
    exact Nat.mul_lt_mul_of_pos_right hk hq
  have hw2 : 2*w < L := by rw [←hw]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp
  let missed (i : ℕ) := if ∃ j∈range k, marker h i*k=marker h j*m then 0 else 1
  have each (i : ℕ) (hi : i < m) :
      (∑ j∈range k, if ccw (polyEdge h L k j) (idxV h L m i) then 1 else 0 : ℕ) =missed i := by
    have eb := (edge_bounds h L m i hL (by omega) dm' hi).1
    rw [one_arc_count h L k (idxV h L m i) (by omega) hL dk' eb]
    have iff' : (∃ j∈range k, idxV h L k j=idxV h L m i) ↔
        (∃ j∈range k, marker h i*k=marker h j*m) := by
      simp_rw [eq_comm (a:=idxV h L k _),idx_eq_iff h L m k _ _ hh hL (by omega) (by omega) dm dk]
    simp only [missed,iff']
  have per (i : ℕ) (hi : i < m) :
      (∑ j ∈ range k, if cross (polyEdge h L m i) (polyEdge h L k j) then 1 else 0 : ℕ) =
      missed i+missed (nextV m i) := by
    have hn : nextV m i < m := by unfold nextV; split <;> omega
    rw [←each i hi,←each _ hn,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have ej := Finset.mem_range.mp hj
    have lemma' := cross_short L w v (polyEdge h L m i) (polyEdge h L k j)
      (edge_bounds _ _ _ _ hL (by omega) dm' hi) (edge_bounds _ _ _ _ hL (by omega) dk' ej)
      hq hsmall hw2 (edge_stride _ _ _ _ hL (by omega) dm' hi) (edge_stride _ _ _ _ hL (by omega) dk' ej)
    rw [poly_is_pair h L m i] at lemma'
    rw [poly_is_pair h L m i]
    split_ifs <;> first | rfl | tauto
  have total : (∑ i∈range m,missed i) =
      m-(if h=2 ∧ m.factorization 2≠k.factorization 2 then 0 else m.gcd k) := by
    let p (i : ℕ) := ∃ j∈range k,marker h i*k=marker h j*m
    have alt (i : ℕ) : missed i=if ¬p i then 1 else 0 := by dsimp [missed,p]; split_ifs <;> rfl
    simp_rw [alt]
    rw [Finset.sum_boole]
    have hc := Finset.card_filter_add_card_filter_not (s:=range m) (p:=p)
    have hh' := common_card h m k (by omega) (by omega)
    change ((range m).filter p).card=_ at hh'
    change ((range m).filter (fun i => ¬p i)).card = _
    rw [←hh']
    exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact hc.trans (Finset.card_range _))
  rw [pairEvents,Finset.sum_congr rfl (fun i hi => per i (Finset.mem_range.mp hi)),
    Finset.sum_add_distrib,next_sum m missed,total]
  omega

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145
open Finset





def sidePairs (h m k : ℕ) : Finset (ℕ×ℕ) :=
  ((range m) ×ˢ (range k)).filter fun t =>
    cross (polyEdge h (baseGrid h m k) m t.1) (polyEdge h (baseGrid h m k) k t.2)=true

abbrev EventIndex := Σ _ : ℕ×ℕ, ℕ×ℕ
def events (h N : ℕ) : Finset EventIndex := (orderPairs N).sigma fun t => sidePairs h t.1 t.2

def satisfies (h : ℕ) (v : EventIndex) (p : ℂ) :=
  side h v.1.1 v.2.1 p ∧ side h v.1.2 v.2.2 p

noncomputable def eventPoint (h : ℕ) (v : EventIndex) : ℂ := by
  classical
  exact if hp : ∃ p, satisfies h v p then hp.choose else 0

theorem pair_mem (h m k i j : ℕ) (hh : h=1 ∨ h=2) (hm : 3 ≤ m) (hk : m < k)
    (hi : i < m) (hj : j < k) :
    (i,j)∈sidePairs h m k ↔ ∃! p, side h m i p ∧ side h k j p := by
  let L := baseGrid h m k
  have hp : 0 < h := by omega
  have hL : 0 < L := Nat.lcm_pos (Nat.mul_pos hp (by omega)) (Nat.mul_pos hp (by omega))
  have hd : h*m∣L := Nat.dvd_lcm_left _ _
  have he : h*k∣L := Nat.dvd_lcm_right _ _
  have md := (dvd_mul_left m h).trans hd
  have kd := (dvd_mul_left k h).trans he
  simp only [sidePairs,mem_filter,mem_product,mem_range,hi,hj,and_self,true_and]
  change (cross (polyEdge h L m i) (polyEdge h L k j)=true) ↔ _
  constructor
  · intro hc
    simpa only [isProper_iff_side h L m i hh hL hd,isProper_iff_side h L k j hh hL he] using
      cross_intersection L _ _ (edge_bounds h L m i hL (by omega) md hi)
        (edge_bounds h L k j hL (by omega) kd hj) hc
  · rintro ⟨p,⟨hb,hg⟩,_⟩
    exact partners _ _ _ _ _ _ hL hm hk md kd hi hj p
      ((isProper_iff_side _ _ _ _ hh hL hd _).mpr hb) ((isProper_iff_side _ _ _ _ hh hL he _).mpr hg)

theorem pair_has_point (h m k i j : ℕ) (hh : h=1 ∨ h=2) (hm : 3 ≤ m) (hk : m < k)
    (hi : i < m) (hj : j < k) (p : ℂ) (hb : side h m i p) (hg : side h k j p) :
    (i,j)∈sidePairs h m k := by
  let L := baseGrid h m k
  have hp : 0 < h := by omega
  have hL : 0 < L := Nat.lcm_pos (Nat.mul_pos hp (by omega)) (Nat.mul_pos hp (by omega))
  have hd : h*m∣L := Nat.dvd_lcm_left _ _
  have he : h*k∣L := Nat.dvd_lcm_right _ _
  have md := (dvd_mul_left m h).trans hd
  have kd := (dvd_mul_left k h).trans he
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hj⟩,
    partners _ _ _ _ _ _ hL hm hk md kd hi hj p
    ((isProper_iff_side _ _ _ _ hh hL hd _).mpr hb) ((isProper_iff_side _ _ _ _ hh hL he _).mpr hg)⟩

theorem mem_orders (m k N : ℕ) : (m,k)∈orderPairs N ↔ 3 ≤ m ∧ m < k ∧ k ≤ N := by
  simp only [orderPairs,mem_filter,mem_product,mem_range]
  omega

theorem event_data {h N : ℕ} {e : EventIndex} (hh : h=1 ∨ h=2) (he : e∈events h N) :
    3 ≤ e.1.1 ∧ e.1.1 < e.1.2 ∧ e.1.2 ≤ N ∧ e.2.1 < e.1.1 ∧ e.2.2 < e.1.2 ∧
    satisfies h e (eventPoint h e) ∧ ∀ p, satisfies h e p → p=eventPoint h e := by
  rcases e with ⟨⟨m,k⟩,⟨i,j⟩⟩
  have H := Finset.mem_sigma.mp he
  obtain ⟨hm,hk,hN⟩ := (mem_orders m k N).mp H.1
  have hs := (Finset.mem_filter.mp H.2).1
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hs
  have I := Finset.mem_range.mp hi
  have J := Finset.mem_range.mp hj
  have uniq := (pair_mem h m k i j hh hm hk I J).mp H.2
  let v : EventIndex := ⟨(m,k),(i,j)⟩
  change 3 ≤ m ∧ m < k ∧ k ≤ N ∧ i < m ∧ j < k ∧ satisfies h v (eventPoint h v) ∧ _
  have hex : ∃ p,satisfies h v p := uniq.exists
  have point : satisfies h v (eventPoint h v) := by
    rw [eventPoint,dif_pos hex]; exact hex.choose_spec
  exact ⟨hm,hk,hN,I,J,point,fun _ hx => uniq.unique hx point⟩



theorem count_with_noTriple (h N : ℕ) (hh : h=1 ∨ h=2) (nt : noTriple h) :
    (crossingSet h N).ncard = 2*∑ mk ∈ orderPairs N,
      (mk.1-(if h=2 ∧ mk.1.factorization 2≠mk.2.factorization 2 then 0 else mk.1.gcd mk.2)) := by
  classical
  have image_eq : crossingSet h N=↑((events h N).image (eventPoint h)) := by
    ext p
    constructor
    · rintro ⟨m,k,i,j,hm,hk,hN,hi,hj,he,hf⟩
      let v : EventIndex := ⟨(m,k),(i,j)⟩
      have mem : v∈events h N := Finset.mem_sigma.mpr ⟨(mem_orders _ _ _).mpr ⟨hm,hk,hN⟩,
        pair_has_point h m k i j hh hm hk hi hj p he hf⟩
      exact Finset.mem_image.mpr ⟨v,mem,((event_data hh mem).2.2.2.2.2.2 p ⟨he,hf⟩).symm⟩
    · intro hin
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hin
      obtain ⟨a,b,c,d,e,⟨f,g⟩,_⟩ := event_data hh hv
      exact ⟨_,_,_,_,a,b,c,d,e,f,g⟩
  have inj : Set.InjOn (eventPoint h) ↑(events h N) := by
    rintro ⟨⟨m,k⟩,⟨i,j⟩⟩ hm ⟨⟨u,v⟩,⟨a,b⟩⟩ hn eqp
    obtain ⟨M,K,_,I,J,H,_⟩ := event_data hh hm
    obtain ⟨U,V,_,A,B,Q,_⟩ := event_data hh hn
    dsimp only at M K I J U V A B
    rw [←eqp] at Q
    obtain ⟨p₁,p₂⟩ := H
    obtain ⟨q₁,q₂⟩ := Q
    have hu : m=u := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt|hlt
      · exact nt m u v i a b M hlt V I A B _ p₁ q₁ q₂
      · exact nt u m k a i j U hlt K A I J _ q₁ p₁ p₂
    subst u
    have hv : k=v := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt|hlt
      · exact nt m k v i j b M K hlt I J B _ p₁ p₂ q₂
      · exact nt m v k i b j M V hlt I B J _ p₁ q₂ p₂
    subst v
    have ai := unique_index h m i a hh M I A _ p₁ q₁
    have bj := unique_index h k j b hh (by omega) J B _ p₂ q₂
    subst i; subst j; rfl
  rw [image_eq,Set.ncard_coe_finset,Finset.card_image_of_injOn inj,events,Finset.card_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨m,k⟩ hmk
  obtain ⟨hm,hk,_⟩ := (mem_orders _ _ _).mp hmk
  have hL := Nat.lcm_pos (Nat.mul_pos (show 0 < h by omega) (show 0 < m by omega))
    (Nat.mul_pos (show 0 < h by omega) (show 0 < k by omega))
  have e := pair_count h (baseGrid h m k) m k hh hL hm hk (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
  change (sidePairs h m k).card=_
  rw [←e]
  unfold sidePairs pairEvents
  rw [←Finset.sum_product']
  symm
  exact Finset.sum_boole (R:=ℕ) _ _

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

def gridRestriction (h : ℕ) : Prop := ∀ m n k i j l, 3 ≤ m → m < n → n < k → i < m → j < n → l < k →
  let L := grid h m n k
  let D := baseGrid h m n
  let e := polyEdge h L m i
  let f := polyEdge h L n j
  let g := polyEdge h L k l
  cross e f=true → cross f g=true → cross e g=true → chordDet (root L) e f g=0 →
  L.totient*m*n*k < L*(n*k+m*k+m*n) ∧
  (2*m ≤ n → L.totient*n*k < L*m.totient*(n+k)) ∧ L.totient*k ≤ L*D.totient

theorem no_triple_of_restriction (h : ℕ) (hh : h=1 ∨ h=2) (restrict : gridRestriction h)
    (checks : ∀ m, 3 ≤ m → m≤20 → checkM h m=true) (m n k i j l : ℕ)
    (hm : 3 ≤ m) (hmn : m < n) (hnk : n < k) (hi : i < m) (hj : j < n) (hl : l < k)
    (p : ℂ) (pe : side h m i p) (pf : side h n j p) (pg : side h k l p) : False := by
  let D := baseGrid h m n
  let L := grid h m n k
  let e := polyEdge h L m i
  let f := polyEdge h L n j
  let g := polyEdge h L k l
  have hp : 0 < h := by omega
  have hp₁ : 0 < m := by omega
  have hp₂ : 0 < n := by omega
  have hp₃ : 0 < k := by omega
  have hol : 0 < L := Nat.lcm_pos (Nat.lcm_pos (Nat.mul_pos hp hp₁) (Nat.mul_pos hp hp₂)) (Nat.mul_pos hp hp₃)
  have dm : h*m∣L := (Nat.dvd_lcm_left (h*m) (h*n)).trans (Nat.dvd_lcm_left D (h*k))
  have dn : h*n∣L := (Nat.dvd_lcm_right (h*m) (h*n)).trans (Nat.dvd_lcm_left D (h*k))
  have dk : h*k∣L := Nat.dvd_lcm_right D (h*k)
  have md := (dvd_mul_left m h).trans dm
  have nd := (dvd_mul_left n h).trans dn
  have kd := (dvd_mul_left k h).trans dk
  have he := (isProper_iff_side h L m i hh hol dm p).2 pe
  have hf := (isProper_iff_side h L n j hh hol dn p).2 pf
  have hg := (isProper_iff_side h L k l hh hol dk p).2 pg
  have ef := partners _ _ _ _ _ _ hol hm hmn md nd hi hj p he hf
  have fg := partners _ _ _ _ _ _ hol (by omega) hnk nd kd hj hl p hf hg
  have eg := partners _ _ _ _ _ _ hol hm (by omega) md kd hi hl p he hg
  have hz := proper_det_zero L hol e f g p he hf hg
  obtain ⟨b₁,b₂,b₃⟩ := restrict m n k i j l hm hmn hnk hi hj hl ef fg eg hz
  obtain ⟨b₄,b₅,b₆⟩ := bounded_orders h m n k ⟨hp,by omega⟩ hm hmn hnk b₁ b₂ b₃
  have cert := reduced_sides h m n k (checks m hm b₄) hmn hnk b₅ b₆
    (filter_true h m n k hp hp₁ hp₂ b₁ b₂ b₃)
  exact side_exclusion h m n k i j l hp hp₁ hp₂ hp₃ hi hj hl cert ef fg eg hz

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

theorem signedDet_nat (z : ℂ) (e f g : Edge) :
    signedDet z e.1 e.2 f.1 f.2 g.1 g.2 = chordDet z e f g := by
  simp only [signedDet, chordDet, coefT, coefS, ← Nat.cast_add, zpow_natCast]

theorem signedDet_rotate (z : ℂ) (hz : z ≠ 0) (s a A b B c C : ℤ) :
    signedDet z (a+s) (A+s) (b+s) (B+s) (c+s) (C+s) =
      (z^s)^3 * signedDet z a A b B c C := by
  simp only [signedDet, zpow_add₀ hz]
  ring

theorem signedDet_congr (z : ℂ) (hz : z ≠ 0) {a A b B c C a' A' b' B' c' C' : ℤ}
    (ha : z^a = z^a') (hA : z^A = z^A') (hb : z^b = z^b')
    (hB : z^B = z^B') (hc : z^c = z^c') (hC : z^C = z^C') :
    signedDet z a A b B c C = signedDet z a' A' b' B' c' C' := by
  simp only [signedDet, zpow_add₀ hz, ha, hA, hb, hB, hc, hC]

theorem signedDet_order (z : ℂ) (a A b B c C : ℤ) :
    (signedDet z a A b B c C = 0 ↔ signedDet z b B a A c C = 0) ∧
    (signedDet z a A b B c C = 0 ↔ signedDet z a A c C b B = 0) := by
  unfold signedDet
  constructor <;> constructor <;> intro h <;> linear_combination -h

/-- After placing all three shorter circular arcs on one lift, their ordered
left and right endpoints give a strict upper bound by the sum of widths. -/
theorem full_width (L : ℕ) (hL : 0<L) (a b c A B C : ℤ)
    (h₁ : a<b) (h₂ : b<c) (h₃ : c<A) (h₄ : A<B) (h₅ : B<C)
    (hz : signedDet (root L) a A b B c C=0) :
    (L.totient:ℤ)<(A-a)+(B-b)+(C-c) := by
  have := full_span L hL a b c A B C h₁ h₂ h₃ h₄ h₅ hz
  omega

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

/-- A point in a directed arc sits a positive integral number of grid steps
from its start. The alternatives distinguish crossing the grid origin. -/
theorem steps_inside (L v : ℕ) (f : Edge) (p : ℕ)
    (hb : f.1<L ∧ f.2<L ∧ p<L) (hv : 0<v) (hvL : v<L)
    (wf : f.2=f.1+v ∨ f.2+L=f.1+v) (hin : ccw f p) :
    ∃ s : ℕ, 0<s ∧ s<v ∧ (f.1+s=p ∨ f.1+s=p+L) := by
  unfold ccw at hin
  by_cases h : f.1<p
  · exact ⟨p-f.1,by omega,by split at hin <;> omega,by omega⟩
  · exact ⟨p+L-f.1,by omega,by split at hin <;> omega,by omega⟩

theorem root_lift (L : ℕ) (hL : 0<L) (x y : ℤ)
    (h : x=y ∨ x=y+L ∨ x+L=y) : (root L)^x=(root L)^y := by
  have hz := (primitive L hL).ne_zero hL.ne'
  have hp := (primitive L hL).pow_eq_one
  obtain h|h|h := h
  · rw [h]
  · rw [h,zpow_add₀ hz,zpow_natCast,hp,mul_one]
  · rw [←h,zpow_add₀ hz,zpow_natCast,hp,mul_one]

/-- Translate the long arc's initial endpoint to exponent zero. A shorter
crossing arc lifts uniquely around either zero or the other long endpoint. -/
theorem lift_cross (L w v : ℕ) (e f : Edge)
    (he : e.1<L ∧ e.2<L) (hf : f.1<L ∧ f.2<L) (hv : 0<v) (hvw : v<w) (hw : 2*w<L)
    (we : e.2=e.1+w ∨ e.2+L=e.1+w) (wf : f.2=f.1+v ∨ f.2+L=f.1+v)
    (hc : cross e f=true) :
    ∃ b : ℤ, ((b<0 ∧ 0<b+v) ∨ (b<w ∧ (w:ℤ)<b+v)) ∧
      (root L)^((e.1:ℤ)+b)=(root L)^f.1 ∧
      (root L)^((e.1:ℤ)+b+v)=(root L)^f.2 := by
  obtain h|h := ((cross_short L w v e f he hf hv hvw hw we wf).1.mp hc)
  · obtain ⟨s,hs,hv',hfs⟩ := steps_inside L v f e.1 ⟨hf.1,hf.2,he.1⟩ hv (by omega) wf h
    refine ⟨-(s:ℤ),Or.inl ⟨by omega,by omega⟩,?_,?_⟩
    · rw [←zpow_natCast (root L) f.1]; apply root_lift L (by omega); omega
    · rw [←zpow_natCast (root L) f.2]; apply root_lift L (by omega); omega
  · obtain ⟨s,hs,hv',hfs⟩ := steps_inside L v f e.2 ⟨hf.1,hf.2,he.2⟩ hv (by omega) wf h
    refine ⟨(w:ℤ)-s,Or.inr ⟨by omega,by omega⟩,?_,?_⟩
    · rw [←zpow_natCast (root L) f.1]; apply root_lift L (by omega); omega
    · rw [←zpow_natCast (root L) f.2]; apply root_lift L (by omega); omega

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

theorem lift_injective (L : ℕ) (hL : 0<L) (x y : ℤ)
    (lo : x<y+L) (hi : y<x+L) (he : (root L)^x=(root L)^y) : x=y := by
  have hpow : (root L)^(x-y)=1 := by
    have hn := (primitive L hL).ne_zero hL.ne'
    rw [zpow_sub₀ hn,he,div_self (zpow_ne_zero _ hn)]
  have hd := ((primitive L hL).zpow_eq_one_iff_dvd _).mp hpow
  rcases le_total x y with h|h
  · have hd' : (L:ℤ)∣(y-x) := by simpa using dvd_neg.mpr hd
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega : y-x<L) hd'
    omega
  · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega : x-y<L) hd
    omega

theorem inside_on_lift (L v : ℕ) (f : Edge) (p : ℕ) (F P : ℤ)
    (hb : f.1<L ∧ f.2<L ∧ p<L) (hv : 0<v) (hvL : v<L)
    (wf : f.2=f.1+v ∨ f.2+L=f.1+v) (hin : ccw f p)
    (hF : (root L)^F=(root L)^f.1) (hP : (root L)^P=(root L)^p)
    (hlo : F+v<P+L) (hhi : P<F+L) : F<P ∧ P<F+v := by
  obtain ⟨s,hs,hs',eqs⟩ := steps_inside L v f p hb hv hvL wf hin
  have hl : 0<L := by omega
  have hζ := (primitive L hl).ne_zero hl.ne'
  have hpow : (root L)^(F+s)=(root L)^P := by
    rw [zpow_add₀ hζ,hF,zpow_natCast,←pow_add,hP]
    rw [←zpow_natCast (root L) (f.1+s),←zpow_natCast (root L) p]
    apply root_lift L hl; omega
  have := lift_injective L hl (F+s) P (by omega) (by omega) hpow
  omega

theorem crossing_on_lifts (L v t : ℕ) (f g : Edge) (F G : ℤ)
    (hf : f.1<L ∧ f.2<L) (hg : g.1<L ∧ g.2<L)
    (hv : 0<v) (ht : 0<t) (hvL : v<L) (htL : t<L)
    (wf : f.2=f.1+v ∨ f.2+L=f.1+v) (wg : g.2=g.1+t ∨ g.2+L=g.1+t)
    (hF : (root L)^F=(root L)^f.1) (hF' : (root L)^(F+v)=(root L)^f.2)
    (hG : (root L)^G=(root L)^g.1) (hG' : (root L)^(G+t)=(root L)^g.2)
    (hlo : F+v<G+L) (hhi : G+t<F+L) (hc : cross f g=true) :
    (F<G ∧ G<F+v ∧ F+v<G+t) ∨ (G<F ∧ F<G+t ∧ G+t<F+v) := by
  have first : (F<G ∧ G<F+v) ∨ (F<G+t ∧ G+t<F+v) := by
    obtain h|h := cross_ccw _ _ ((cross_symm g f).trans hc)
    · exact Or.inl (inside_on_lift L v f g.1 F G ⟨hf.1,hf.2,hg.1⟩ hv hvL wf h hF hG hlo (by omega))
    · exact Or.inr (inside_on_lift L v f g.2 F (G+t) ⟨hf.1,hf.2,hg.2⟩ hv hvL wf h hF hG' (by omega) hhi)
  have second : (G<F ∧ F<G+t) ∨ (G<F+v ∧ F+v<G+t) := by
    obtain h|h := cross_ccw _ _ hc
    · exact Or.inl (inside_on_lift L t g f.1 G F ⟨hg.1,hg.2,hf.1⟩ ht htL wg h hG hF hhi (by omega))
    · exact Or.inr (inside_on_lift L t g f.2 G (F+v) ⟨hg.1,hg.2,hf.2⟩ ht htL wg h hG hF' (by omega) hlo)
  omega

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

theorem middle_center (m L w : ℕ) (hm : 3 ≤ m) (hL : 0 < L) (hw : m*w=L)
    (s u x v y : ℤ) (hs : s=w ∨ s= -(w:ℤ))
    (hu : u < x) (hx : x<0) (hv : 0 < v) (hy : v < y)
    (hd : signedDet (root L) 0 s u v x y=0) :
    (L.totient:ℤ)<(m.totient:ℤ)*((v-u)+(y-x)) := by
  let z := root L
  have hp : 0 < w := by by_contra! hn; simp [show w=0 by omega] at hw; omega
  have pos : 0 < m := by omega
  have nz : z≠0 := (primitive L hL).ne_zero hL.ne'
  have hroot : z^w=root m := by unfold z; rw [←hw,root_scale _ _ hp]
  have hm' : root m≠-1 := by
    intro he
    have H := (primitive m pos).pow_eq_one_iff_dvd 2
    obtain hh := H.mp (by simp [he])
    have hh' := Nat.le_of_dvd (by decide : 0<2) hh
    omega
  have hem : z^s∈coeffField m := by
    rcases hs with rfl|rfl
    · rw [zpow_natCast,hroot]; exact IntermediateField.mem_adjoin_simple_self ℚ _
    · rw [zpow_neg,zpow_natCast,hroot]
      exact (coeffField m).inv_mem (IntermediateField.mem_adjoin_simple_self ℚ _)
  let A : coeffField m := ⟨z^s,hem⟩
  have hn : A≠0 := fun hh => (zpow_ne_zero _ nz) (congrArg Subtype.val hh)
  have hn' : A+1≠0 := by
    intro he
    have eq : z^s+1=0 := congrArg Subtype.val he
    rcases hs with rfl|rfl
    · rw [zpow_natCast,hroot] at eq
      exact hm' (by linear_combination eq)
    · rw [zpow_neg,zpow_natCast,hroot] at eq
      have H : (root m)⁻¹=-1 := by linear_combination eq
      exact hm' (by simpa using congrArg Inv.inv H)
  apply middle_span m L pos hL A hn hn' u x v y hu hx hv hy
  simpa only [signedDet,oneFixed,zero_add,zpow_zero] using hd

theorem middle_lifts_bound (m L w v t : ℕ) (F G : ℤ) (hm : 3 ≤ m) (hL : 0 < L)
    (hw : m*w=L) (hvt : v+t ≤ w)
    (hF : (F<0 ∧ 0 < F+v) ∨ (F < w ∧ (w:ℤ) < F+v))
    (hG : (G<0 ∧ 0 < G+t) ∨ (G < w ∧ (w:ℤ) < G+t))
    (pair : (F < G ∧ G < F+v ∧ F+v < G+t) ∨ (G < F ∧ F < G+t ∧ G+t < F+v))
    (hd : signedDet (root L) 0 w F (F+v) G (G+t)=0) :
    (L.totient:ℤ)<(m.totient:ℤ)*((v:ℤ)+(t:ℤ)) := by
  let z := root L
  have hn : z≠0 := (primitive L hL).ne_zero hL.ne'
  change signedDet z 0 w F (F+v) G (G+t)=0 at hd
  have fix (s a b c d : ℤ) (hs : s=w ∨ s= -(w:ℤ))
      (hc : a<0 ∧ 0 < b ∧ c<0 ∧ 0 < d)
      (order : (a < c ∧ b < d) ∨ (c < a ∧ d < b))
      (det : signedDet z 0 s a b c d=0) :
      (L.totient:ℤ)<(m.totient:ℤ)*((b-a)+(d-c)) := by
    rcases order with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact middle_center m L w hm hL hw s a c b d hs h₁ hc.2.2.1 hc.2.1 h₂ det
    · rw [add_comm (b-a)]
      exact middle_center m L w hm hL hw s c a d b hs h₁ hc.1 hc.2.2.2 h₂
        ((signedDet_order z 0 s a b c d).2.mp det)
  by_cases hc : F<0 ∧ G<0
  · have H := fix w F (F+v) G (G+t) (Or.inl rfl) (by omega) (by omega) hd
    simpa using H
  · have H := signedDet_rotate z hn (-(w:ℤ)) 0 w F (F+v) G (G+t)
    rw [hd,mul_zero,zero_add,add_neg_cancel] at H
    have He : signedDet z 0 (-(w:ℤ)) (F+ -w) (F+v+ -w) (G+ -w) (G+t+ -w)=0 := by
      simpa only [signedDet,zero_add,add_zero,zpow_zero,add_comm (1:ℂ)] using H
    have H' := fix (-(w:ℤ)) (F+ -w) (F+v+ -w) (G+ -w) (G+t+ -w)
      (Or.inr rfl) (by omega) (by omega) He
    convert H' using 1; ring

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

theorem subtract_index (L : ℕ) (hL : 0 < L) (a q : ℕ) :
    (root L)^((a:ℤ)-q)=((root L)^q)⁻¹*(root L)^a := by
  rw [zpow_sub₀ ((primitive L hL).ne_zero hL.ne'),zpow_natCast,zpow_natCast,div_eq_mul_inv,mul_comm]

theorem root_add_grid (L : ℕ) (hL : 0 < L) (a : ℤ) :
    (root L)^(a+(L:ℤ))=(root L)^a ∧ (root L)^(a-(L:ℤ))=(root L)^a := by
  simp [zpow_add₀ ((primitive L hL).ne_zero hL.ne'),zpow_sub₀ ((primitive L hL).ne_zero hL.ne'),
    (primitive L hL).pow_eq_one]

/-- Lift the endpoints of the positively oriented arc straddling q. -/
theorem straddling_lift (L w q : ℕ) (g : Edge) (hL : 0 < L) (hq : q < L)
    (hg : g.1 < L ∧ g.2 < L) (hw : w < L) (hs : g.2=g.1+w ∨ g.2+L=g.1+w) (hh : ccw g q) :
    ∃ u v : ℤ, u<0 ∧ 0 < v ∧ v-u=w ∧
      (root L)^u=((root L)^q)⁻¹*(root L)^g.1 ∧ (root L)^v=((root L)^q)⁻¹*(root L)^g.2 := by
  unfold ccw at hh
  split at hh
  next he =>
    refine ⟨(g.1:ℤ)-q,(g.2:ℤ)-q,by omega,by omega,by omega,
      subtract_index L hL _ _,subtract_index L hL _ _⟩
  next he =>
    rcases hh with ha|hb
    · refine ⟨(g.1:ℤ)-q,(g.2:ℤ)-q+L,by omega,by omega,by omega,subtract_index L hL _ _,?_⟩
      rw [(root_add_grid L hL _).1,subtract_index]
      exact hL
    · refine ⟨(g.1:ℤ)-q-L,(g.2:ℤ)-q,by omega,by omega,by omega,?_,subtract_index L hL _ _⟩
      rw [(root_add_grid L hL _).2,subtract_index]
      exact hL

theorem subroot_mem (d D : ℕ) (hd : d∣D) (hD : 0 < D) : root d∈coeffField D := by
  obtain ⟨w,rfl⟩ := hd
  have hw : 0 < w := by by_contra! hn; simp [show w=0 by omega] at hD
  rw [←root_scale d w hw]
  exact (coeffField (d*w)).pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (root (d*w))) w

theorem edge_field_mem (h L D r j : ℕ) (hh : h=1 ∨ h=2) (hL : 0 < L) (hD : 0 < D)
    (hr : h*r∣D) (hd : D∣L) :
    (root L)^(polyEdge h L r j).1∈coeffField D ∧ (root L)^(polyEdge h L r j).2∈coeffField D := by
  rw [poly_is_pair]
  simp only [root_vertex h L r _ hh hL (hr.trans hd),vertex]
  exact ⟨(coeffField D).pow_mem (subroot_mem _ _ hr hD) (marker h j),
    (coeffField D).pow_mem (subroot_mem _ _ hr hD) (marker h (nextV r j))⟩

theorem last_grid_bound (h m n k i j l : ℕ) (hh : h=1 ∨ h=2) (hm : 3 ≤ m) (hmn : m < n)
    (hnk : n < k) (hi : i < m) (hj : j < n) (hl : l < k) :
    let L := grid h m n k
    let e := polyEdge h L m i
    let f := polyEdge h L n j
    let g := polyEdge h L k l
    cross e f=true → cross f g=true → chordDet (root L) e f g=0 →
    L.totient*k ≤ L*(baseGrid h m n).totient := by
  dsimp only
  let D := baseGrid h m n
  let L := grid h m n k
  let e := polyEdge h L m i
  let f := polyEdge h L n j
  let g := polyEdge h L k l
  let z := root L
  intro hef hfg hdet
  have hp : 0 < h := by omega
  have hD : 0 < D := Nat.lcm_pos (Nat.mul_pos hp (by omega)) (Nat.mul_pos hp (by omega))
  have hL : 0 < L := Nat.lcm_pos hD (Nat.mul_pos hp (by omega))
  have dm : h*m∣D := Nat.dvd_lcm_left _ _
  have dn : h*n∣D := Nat.dvd_lcm_right _ _
  have dL : D∣L := Nat.dvd_lcm_left _ _
  have dk : k∣L := (dvd_mul_left k h).trans (Nat.dvd_lcm_right D (h*k))
  have me := edge_field_mem h L D m i hh hL hD dm dL
  have mf := edge_field_mem h L D n j hh hL hD dn dL
  have eb := edge_bounds h L m i hL (by omega) ((dvd_mul_left m h).trans (dm.trans dL)) hi
  have fb := edge_bounds h L n j hL (by omega) ((dvd_mul_left n h).trans (dn.trans dL)) hj
  have gb := edge_bounds h L k l hL (by omega) dk hl
  change z^e.1∈coeffField D ∧ z^e.2∈coeffField D at me
  change z^f.1∈coeffField D ∧ z^f.2∈coeffField D at mf
  change e.1 < L ∧ e.2 < L at eb
  change f.1 < L ∧ f.2 < L at fb
  have qspec : ∃ q : ℕ, q < L ∧ ccw g q ∧ z^q∈coeffField D := by
    obtain hq|hq := cross_ccw f g hfg
    · exact ⟨f.1,fb.1,hq,mf.1⟩
    · exact ⟨f.2,fb.2,hq,mf.2⟩
  obtain ⟨q,hq,hinside,hmem⟩ := qspec
  have wk := edge_stride h L k l hL (by omega) dk hl
  have small : L/k < L := Nat.div_lt_self hL (by omega)
  obtain ⟨u,v,hu,hv,hw,ue,ve⟩ := straddling_lift L (L/k) q g hL hq gb small wk hinside
  let c := (z^q)⁻¹
  have cm : c∈coeffField D := (coeffField D).inv_mem hmem
  have nz : z≠0 := (primitive L hL).ne_zero hL.ne'
  have cn : c≠0 := inv_ne_zero (pow_ne_zero _ nz)
  have ct (x : Edge) (hc : z^x.1∈coeffField D ∧ z^x.2∈coeffField D) :
      c^2*coefT z x∈coeffField D := by
    rw [coefT,pow_add]
    exact (coeffField D).mul_mem ((coeffField D).pow_mem cm 2) ((coeffField D).mul_mem hc.1 hc.2)
  have cs (x : Edge) (hc : z^x.1∈coeffField D ∧ z^x.2∈coeffField D) :
      c*coefS z x∈coeffField D := (coeffField D).mul_mem cm ((coeffField D).add_mem hc.1 hc.2)
  let T : coeffField D := ⟨_,ct e me⟩
  let U : coeffField D := ⟨_,ct f mf⟩
  let S : coeffField D := ⟨_,cs e me⟩
  let V : coeffField D := ⟨_,cs f mf⟩
  have hn : U≠T := by
    intro heq
    have hraw : c^2*coefT z f=c^2*coefT z e := congrArg Subtype.val heq
    have bd : ∀ j∈[e.1,e.2,f.1,f.2],j < L := by simp; tauto
    exact (cross_normal_ne L e f bd hef) (mul_left_cancel₀ (pow_ne_zero 2 cn) hraw.symm)
  have ha : twoFixed (root L) T U S V u v=0 := by
    change twoFixed z (c^2*coefT z e) (c^2*coefT z f) (c*coefS z e) (c*coefS z f) u v=0
    change z^u=c*z^g.1 at ue
    change z^v=c*z^g.2 at ve
    rw [twoFixed,zpow_add₀ nz,ue,ve]
    change chordDet z e f g=0 at hdet
    unfold chordDet at hdet
    simp only [coefT,coefS,pow_add] at hdet ⊢
    linear_combination c^3*hdet
  have H := last_span D L hD hL T U S V hn u v hu hv ha
  rw [hw] at H
  have HN : L.totient ≤ D.totient*(L/k) := by exact_mod_cast H
  have HK : (L/k)*k=L := Nat.div_mul_cancel dk
  change L.totient*k ≤ L*D.totient
  calc
    L.totient*k ≤ D.totient*(L/k)*k := Nat.mul_le_mul_right _ HN
    _=L*D.totient := by rw [Nat.mul_assoc,HK,Nat.mul_comm]

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

theorem sorted_bound (L : ℕ) (hL : 0<L) (w v t b c : ℤ)
    (hv : 0<v) (ht : 0<t) (hv' : v<w) (ht' : t<w)
    (hb : (b<0 ∧ 0<b+v) ∨ (b<w ∧ w<b+v))
    (hc : (c<0 ∧ 0<c+t) ∨ (c<w ∧ w<c+t))
    (hbc : (b<c ∧ c<b+v ∧ b+v<c+t) ∨ (c<b ∧ b<c+t ∧ c+t<b+v))
    (hz : signedDet (root L) 0 w b (b+v) c (c+t)=0) : (L.totient:ℤ)<w+v+t := by
  have proofPerm (a A b B c C : ℤ)
      (h₁ : a<b) (h₂ : b<c) (h₃ : c<A) (h₄ : A<B) (h₅ : B<C)
      (hh : signedDet (root L) a A b B c C=0)
      (hw : (A-a)+(B-b)+(C-c)=w+v+t) : (L.totient:ℤ)<w+v+t := by
    rw [←hw]; exact full_width L hL a b c A B C h₁ h₂ h₃ h₄ h₅ hh
  by_cases h₁ : 0<b
  · by_cases h₂ : b<c
    · exact proofPerm 0 w b (b+v) c (c+t) (by omega) (by omega) (by omega) (by omega) (by omega) hz (by ring)
    · by_cases h₃ : 0<c
      · apply proofPerm 0 w c (c+t) b (b+v) (by omega) (by omega) (by omega) (by omega) (by omega) _ (by ring)
        unfold signedDet at hz ⊢; linear_combination -hz
      · apply proofPerm c (c+t) 0 w b (b+v) (by omega) (by omega) (by omega) (by omega) (by omega) _ (by ring)
        unfold signedDet at hz ⊢; linear_combination hz
  · by_cases h₂ : 0<c
    · apply proofPerm b (b+v) 0 w c (c+t) (by omega) (by omega) (by omega) (by omega) (by omega) _ (by ring)
      unfold signedDet at hz ⊢; linear_combination -hz
    · by_cases h₃ : b<c
      · apply proofPerm b (b+v) c (c+t) 0 w (by omega) (by omega) (by omega) (by omega) (by omega) _ (by ring)
        unfold signedDet at hz ⊢; linear_combination hz
      · apply proofPerm c (c+t) b (b+v) 0 w (by omega) (by omega) (by omega) (by omega) (by omega) _ (by ring)
        unfold signedDet at hz ⊢; linear_combination -hz
end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

theorem normalize_bounds (h m n k i j l : ℕ) (hh : h=1 ∨ h=2) (hm : 3 ≤ m)
    (hmn : m < n) (hnk : n < k) (hi : i < m) (hj : j < n) (hl : l < k) :
    let L := grid h m n k
    let e := polyEdge h L m i
    let f := polyEdge h L n j
    let g := polyEdge h L k l
    cross e f=true → cross f g=true → cross e g=true → chordDet (root L) e f g=0 →
    L.totient*m*n*k < L*(n*k+m*k+m*n) ∧
    (2*m ≤ n → L.totient*n*k < L*m.totient*(n+k)) ∧ L.totient*k ≤ L*(baseGrid h m n).totient := by
  dsimp only
  let L := grid h m n k
  let e := polyEdge h L m i
  let f := polyEdge h L n j
  let g := polyEdge h L k l
  let w := L/m
  let v := L/n
  let t := L/k
  intro hef hfg heg hz
  have hp : 0 < h := by omega
  have hL : 0 < L := Nat.lcm_pos (Nat.lcm_pos (Nat.mul_pos hp (by omega)) (Nat.mul_pos hp (by omega))) (Nat.mul_pos hp (by omega))
  have dm : m∣L := (dvd_mul_left m h).trans ((Nat.dvd_lcm_left (h*m) (h*n)).trans (Nat.dvd_lcm_left _ (h*k)))
  have dn : n∣L := (dvd_mul_left n h).trans ((Nat.dvd_lcm_right (h*m) (h*n)).trans (Nat.dvd_lcm_left _ (h*k)))
  have dk : k∣L := (dvd_mul_left k h).trans (Nat.dvd_lcm_right _ (h*k))
  have mw : m*w=L := Nat.mul_div_cancel' dm
  have nv : n*v=L := Nat.mul_div_cancel' dn
  have kt : k*t=L := Nat.mul_div_cancel' dk
  have vp : 0 < v := Nat.div_pos (Nat.le_of_dvd hL dn) (by omega)
  have tp : 0 < t := Nat.div_pos (Nat.le_of_dvd hL dk) (by omega)
  have vw : v < w := by
    apply Nat.lt_of_mul_lt_mul_left (a:=m)
    rw [mw,←nv]; exact Nat.mul_lt_mul_of_pos_right hmn vp
  have tv : t < v := by
    apply Nat.lt_of_mul_lt_mul_left (a:=n)
    rw [nv,←kt]; exact Nat.mul_lt_mul_of_pos_right hnk tp
  have limit : 3*w ≤ L := mw ▸ Nat.mul_le_mul_right w hm
  have he := edge_bounds h L m i hL (by omega) dm hi
  have hf := edge_bounds h L n j hL (by omega) dn hj
  have hg := edge_bounds h L k l hL (by omega) dk hl
  have we := edge_stride h L m i hL (by omega) dm hi
  have wf := edge_stride h L n j hL (by omega) dn hj
  have wg := edge_stride h L k l hL (by omega) dk hl
  obtain ⟨b,hb,hb₁,hb₂⟩ := lift_cross L w v e f he hf vp vw (by omega) we wf hef
  obtain ⟨c,hc,hc₁,hc₂⟩ := lift_cross L w t e g he hg tp (by omega) (by omega) we wg heg
  have pairAbs := crossing_on_lifts L v t f g ((e.1:ℤ)+b) ((e.1:ℤ)+c) hf hg vp tp
    (by omega) (by omega) wf wg hb₁ hb₂ hc₁ hc₂ (by omega) (by omega) hfg
  have pair : (b < c ∧ c < b+v ∧ b+v < c+t) ∨ (c < b ∧ b < c+t ∧ c+t < b+v) := by omega
  let z := root L
  have hn : z≠0 := (primitive L hL).ne_zero hL.ne'
  have ez : z^((e.1:ℤ)+w)=z^(e.2:ℤ) := by
    apply root_lift L hL
    change e.2=e.1+w ∨ e.2+L=e.1+w at we
    omega
  have transformed : signedDet z 0 w b (b+v) c (c+t)=0 := by
    have hraw : signedDet z e.1 e.2 f.1 f.2 g.1 g.2=0 := (signedDet_nat z e f g).trans hz
    have hrot : signedDet z (0+e.1:ℤ) ((w:ℤ)+e.1) (b+e.1) (b+v+e.1) (c+e.1) (c+t+e.1)=0 := by
      rw [←hraw]
      apply signedDet_congr z hn
      · simp
      · simpa [add_comm] using ez
      · simpa [z,zpow_natCast,add_comm] using hb₁
      · simpa [z,zpow_natCast,add_comm,add_left_comm,add_assoc] using hb₂
      · simpa [z,zpow_natCast,add_comm] using hc₁
      · simpa [z,zpow_natCast,add_comm,add_left_comm,add_assoc] using hc₂
    rw [signedDet_rotate z hn] at hrot
    exact (mul_eq_zero.mp hrot).resolve_left (pow_ne_zero _ (zpow_ne_zero _ hn))
  have full := sorted_bound L hL w v t b c (by omega) (by omega) (by omega) (by omega) hb hc pair transformed
  have fullN : L.totient  <  w+v+t := by exact_mod_cast full
  refine ⟨?_,?_,last_grid_bound h m n k i j l hh hm hmn hnk hi hj hl hef hfg hz⟩
  · change L.totient*m*n*k < L*(n*k+m*k+m*n)
    calc L.totient*m*n*k  <  (w+v+t)*m*n*k := by gcongr <;> omega
         _ = m*w*(n*k)+n*v*(m*k)+k*t*(m*n) := by ring
         _ = L*(n*k+m*k+m*n) := by rw [mw,nv,kt]; ring
  · intro h2
    have bound : v+t ≤ w := by
      by_contra! hbad
      have ha := Nat.mul_lt_mul_of_pos_left hbad (show 0 < m by omega)
      have h' := Nat.mul_le_mul_right v h2
      have h'' := Nat.mul_le_mul_left m (show v+t ≤ 2*v by omega)
      nlinarith only [ha,h',h'',nv,mw]
    have middle := middle_lifts_bound m L w v t b c hm hL mw bound hb hc pair transformed
    have hn' : L.totient  <  m.totient*(v+t) := by exact_mod_cast middle
    change L.totient*n*k < L*m.totient*(n+k)
    calc L.totient*n*k  <  (m.totient*(v+t))*n*k := by gcongr <;> omega
         _ = m.totient*(n*v*k+k*t*n) := by ring
         _ = L*m.totient*(n+k) := by rw [nv,kt]; ring

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

private def checkKs (h m n a len : ℕ) := every a
    (fun k => !arithmeticFilter h m n k || sideCertificate h m n k) len

private theorem append_all (f : ℕ → Bool) (a n m : ℕ)
    (left : every a f n=true) (right : every (a+n) f m=true) : every a f (n+m)=true := by
  rw [every_spec] at left right ⊢
  intro j hj hj'
  by_cases h : j<a+n
  · exact left j hj h
  · exact right j (by omega) (by omega)

private theorem append_K (h m n a s t : ℕ)
    (p : checkKs h m n a s=true) (q : checkKs h m n (a+s) t=true) :
    checkKs h m n a (s+t)=true := append_all _ _ _ _ p q

private theorem single_N (h m n : ℕ) (p : checkN h m n=true) :
    every n (checkN h m) 1=true := by simpa [every] using p

-- Begin finite order certificates.
private theorem n_1_3_4 : checkN 1 3 4=true := by decide +kernel
private theorem n_1_3_5 : checkN 1 3 5=true := by decide +kernel
private theorem n_1_3_6 : checkN 1 3 6=true := by decide +kernel
private theorem n_1_3_7 : checkN 1 3 7=true := by decide +kernel
private theorem n_1_3_8 : checkN 1 3 8=true := by decide +kernel
private theorem n_1_3_9 : checkN 1 3 9=true := by decide +kernel
private theorem n_1_3_10 : checkN 1 3 10=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_3_11 : checkN 1 3 11=true := by decide +kernel
private theorem n_1_3_12 : checkN 1 3 12=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_3_13 : checkN 1 3 13=true := by decide +kernel
private theorem n_1_3_14 : checkN 1 3 14=true := by decide +kernel
private theorem n_1_3_15 : checkN 1 3 15=true := by decide +kernel
private theorem n_1_3_16 : checkN 1 3 16=true := by decide +kernel
private theorem n_1_3_17 : checkN 1 3 17=true := by decide +kernel
private theorem n_1_3_18 : checkN 1 3 18=true := by decide +kernel
private theorem n_1_3_19 : checkN 1 3 19=true := by decide +kernel
private theorem n_1_3_20 : checkN 1 3 20=true := by decide +kernel
private theorem n_1_3_21 : checkN 1 3 21=true := by decide +kernel
private theorem n_1_3_22 : checkN 1 3 22=true := by decide +kernel
private theorem n_1_3_23 : checkN 1 3 23=true := by decide +kernel
private theorem n_1_3_24 : checkN 1 3 24=true := by decide +kernel
private theorem n_1_3_25 : checkN 1 3 25=true := by decide +kernel
private theorem n_1_3_26 : checkN 1 3 26=true := by decide +kernel
private theorem n_1_3_27 : checkN 1 3 27=true := by decide +kernel
private theorem empty_1_3_28 : every 28 (checkN 1 3) 1=true := by decide +kernel
theorem certificate_1_3 : checkM 1 3=true := by
  change every 4 (checkN 1 3) (max (2*3) (14*quickPhi 3)-3)=true
  rw [show max (2*3) (14*quickPhi 3)-3=25 by decide +kernel]
  exact (append_all (checkN 1 3) 4 12 13 (append_all (checkN 1 3) 4 6 6 (append_all (checkN 1 3) 4 3 3 (append_all (checkN 1 3) 4 1 2 (single_N 1 3 4 n_1_3_4) (append_all (checkN 1 3) 5 1 1 (single_N 1 3 5 n_1_3_5) (single_N 1 3 6 n_1_3_6))) (append_all (checkN 1 3) 7 1 2 (single_N 1 3 7 n_1_3_7) (append_all (checkN 1 3) 8 1 1 (single_N 1 3 8 n_1_3_8) (single_N 1 3 9 n_1_3_9)))) (append_all (checkN 1 3) 10 3 3 (append_all (checkN 1 3) 10 1 2 (single_N 1 3 10 n_1_3_10) (append_all (checkN 1 3) 11 1 1 (single_N 1 3 11 n_1_3_11) (single_N 1 3 12 n_1_3_12))) (append_all (checkN 1 3) 13 1 2 (single_N 1 3 13 n_1_3_13) (append_all (checkN 1 3) 14 1 1 (single_N 1 3 14 n_1_3_14) (single_N 1 3 15 n_1_3_15))))) (append_all (checkN 1 3) 16 6 7 (append_all (checkN 1 3) 16 3 3 (append_all (checkN 1 3) 16 1 2 (single_N 1 3 16 n_1_3_16) (append_all (checkN 1 3) 17 1 1 (single_N 1 3 17 n_1_3_17) (single_N 1 3 18 n_1_3_18))) (append_all (checkN 1 3) 19 1 2 (single_N 1 3 19 n_1_3_19) (append_all (checkN 1 3) 20 1 1 (single_N 1 3 20 n_1_3_20) (single_N 1 3 21 n_1_3_21)))) (append_all (checkN 1 3) 22 3 4 (append_all (checkN 1 3) 22 1 2 (single_N 1 3 22 n_1_3_22) (append_all (checkN 1 3) 23 1 1 (single_N 1 3 23 n_1_3_23) (single_N 1 3 24 n_1_3_24))) (append_all (checkN 1 3) 25 2 2 (append_all (checkN 1 3) 25 1 1 (single_N 1 3 25 n_1_3_25) (single_N 1 3 26 n_1_3_26)) (append_all (checkN 1 3) 27 1 1 (single_N 1 3 27 n_1_3_27) empty_1_3_28)))))
private theorem n_1_4_5 : checkN 1 4 5=true := by decide +kernel
private theorem n_1_4_6 : checkN 1 4 6=true := by decide +kernel
private theorem n_1_4_7 : checkN 1 4 7=true := by decide +kernel
private theorem n_1_4_8 : checkN 1 4 8=true := by decide +kernel
private theorem n_1_4_9 : checkN 1 4 9=true := by decide +kernel
private theorem n_1_4_10 : checkN 1 4 10=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_4_11 : checkN 1 4 11=true := by decide +kernel
private theorem n_1_4_12 : checkN 1 4 12=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_4_13 : checkN 1 4 13=true := by decide +kernel
private theorem n_1_4_14 : checkN 1 4 14=true := by decide +kernel
private theorem n_1_4_15 : checkN 1 4 15=true := by decide +kernel
private theorem n_1_4_16 : checkN 1 4 16=true := by decide +kernel
private theorem n_1_4_17 : checkN 1 4 17=true := by decide +kernel
private theorem n_1_4_18 : checkN 1 4 18=true := by decide +kernel
private theorem n_1_4_19 : checkN 1 4 19=true := by decide +kernel
private theorem n_1_4_20 : checkN 1 4 20=true := by decide +kernel
private theorem n_1_4_21 : checkN 1 4 21=true := by decide +kernel
private theorem n_1_4_22 : checkN 1 4 22=true := by decide +kernel
private theorem n_1_4_23 : checkN 1 4 23=true := by decide +kernel
private theorem n_1_4_24 : checkN 1 4 24=true := by decide +kernel
private theorem n_1_4_25 : checkN 1 4 25=true := by decide +kernel
private theorem n_1_4_26 : checkN 1 4 26=true := by decide +kernel
private theorem n_1_4_27 : checkN 1 4 27=true := by decide +kernel
private theorem empty_1_4_28 : every 28 (checkN 1 4) 1=true := by decide +kernel
theorem certificate_1_4 : checkM 1 4=true := by
  change every 5 (checkN 1 4) (max (2*4) (14*quickPhi 4)-4)=true
  rw [show max (2*4) (14*quickPhi 4)-4=24 by decide +kernel]
  exact (append_all (checkN 1 4) 5 12 12 (append_all (checkN 1 4) 5 6 6 (append_all (checkN 1 4) 5 3 3 (append_all (checkN 1 4) 5 1 2 (single_N 1 4 5 n_1_4_5) (append_all (checkN 1 4) 6 1 1 (single_N 1 4 6 n_1_4_6) (single_N 1 4 7 n_1_4_7))) (append_all (checkN 1 4) 8 1 2 (single_N 1 4 8 n_1_4_8) (append_all (checkN 1 4) 9 1 1 (single_N 1 4 9 n_1_4_9) (single_N 1 4 10 n_1_4_10)))) (append_all (checkN 1 4) 11 3 3 (append_all (checkN 1 4) 11 1 2 (single_N 1 4 11 n_1_4_11) (append_all (checkN 1 4) 12 1 1 (single_N 1 4 12 n_1_4_12) (single_N 1 4 13 n_1_4_13))) (append_all (checkN 1 4) 14 1 2 (single_N 1 4 14 n_1_4_14) (append_all (checkN 1 4) 15 1 1 (single_N 1 4 15 n_1_4_15) (single_N 1 4 16 n_1_4_16))))) (append_all (checkN 1 4) 17 6 6 (append_all (checkN 1 4) 17 3 3 (append_all (checkN 1 4) 17 1 2 (single_N 1 4 17 n_1_4_17) (append_all (checkN 1 4) 18 1 1 (single_N 1 4 18 n_1_4_18) (single_N 1 4 19 n_1_4_19))) (append_all (checkN 1 4) 20 1 2 (single_N 1 4 20 n_1_4_20) (append_all (checkN 1 4) 21 1 1 (single_N 1 4 21 n_1_4_21) (single_N 1 4 22 n_1_4_22)))) (append_all (checkN 1 4) 23 3 3 (append_all (checkN 1 4) 23 1 2 (single_N 1 4 23 n_1_4_23) (append_all (checkN 1 4) 24 1 1 (single_N 1 4 24 n_1_4_24) (single_N 1 4 25 n_1_4_25))) (append_all (checkN 1 4) 26 1 2 (single_N 1 4 26 n_1_4_26) (append_all (checkN 1 4) 27 1 1 (single_N 1 4 27 n_1_4_27) empty_1_4_28)))))
private theorem n_1_5_6 : checkN 1 5 6=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_5_7 : checkN 1 5 7=true := by decide +kernel
private theorem n_1_5_8 : checkN 1 5 8=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_5_9 : checkN 1 5 9=true := by decide +kernel
private theorem n_1_5_10 : checkN 1 5 10=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_5_11 : checkN 1 5 11=true := by decide +kernel
private theorem k_1_5_12_0 : checkKs 1 5 12 13 8=true := by decide +kernel
private theorem k_1_5_12_8 : checkKs 1 5 12 21 8=true := by decide +kernel
private theorem k_1_5_12_16 : checkKs 1 5 12 29 8=true := by decide +kernel
private theorem k_1_5_12_24 : checkKs 1 5 12 37 8=true := by decide +kernel
private theorem k_1_5_12_32 : checkKs 1 5 12 45 32=true := by decide +kernel
private theorem k_1_5_12_64 : checkKs 1 5 12 77 32=true := by decide +kernel
private theorem k_1_5_12_96 : checkKs 1 5 12 109 4=true := by decide +kernel
private theorem n_1_5_12 : checkN 1 5 12=true := by
  change checkKs 1 5 12 13 (cap 1 5 12-12)=true
  rw [show cap 1 5 12-12=100 by decide +kernel]
  exact (append_K 1 5 12 13 24 76 (append_K 1 5 12 13 8 16 k_1_5_12_0 (append_K 1 5 12 21 8 8 k_1_5_12_8 k_1_5_12_16)) (append_K 1 5 12 37 40 36 (append_K 1 5 12 37 8 32 k_1_5_12_24 k_1_5_12_32) (append_K 1 5 12 77 32 4 k_1_5_12_64 k_1_5_12_96)))
set_option maxRecDepth 12000 in
private theorem n_1_5_13 : checkN 1 5 13=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_5_14 : checkN 1 5 14=true := by decide +kernel
private theorem n_1_5_15 : checkN 1 5 15=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_5_16 : checkN 1 5 16=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_5_17 : checkN 1 5 17=true := by decide +kernel
private theorem k_1_5_18_0 : checkKs 1 5 18 19 8=true := by decide +kernel
private theorem k_1_5_18_8 : checkKs 1 5 18 27 8=true := by decide +kernel
private theorem k_1_5_18_16 : checkKs 1 5 18 35 8=true := by decide +kernel
private theorem k_1_5_18_24 : checkKs 1 5 18 43 8=true := by decide +kernel
private theorem k_1_5_18_32 : checkKs 1 5 18 51 32=true := by decide +kernel
private theorem k_1_5_18_64 : checkKs 1 5 18 83 32=true := by decide +kernel
private theorem k_1_5_18_96 : checkKs 1 5 18 115 32=true := by decide +kernel
private theorem k_1_5_18_128 : checkKs 1 5 18 147 22=true := by decide +kernel
private theorem n_1_5_18 : checkN 1 5 18=true := by
  change checkKs 1 5 18 19 (cap 1 5 18-18)=true
  rw [show cap 1 5 18-18=150 by decide +kernel]
  exact (append_K 1 5 18 19 32 118 (append_K 1 5 18 19 16 16 (append_K 1 5 18 19 8 8 k_1_5_18_0 k_1_5_18_8) (append_K 1 5 18 35 8 8 k_1_5_18_16 k_1_5_18_24)) (append_K 1 5 18 51 64 54 (append_K 1 5 18 51 32 32 k_1_5_18_32 k_1_5_18_64) (append_K 1 5 18 115 32 22 k_1_5_18_96 k_1_5_18_128)))
set_option maxRecDepth 12000 in
private theorem n_1_5_19 : checkN 1 5 19=true := by decide +kernel
private theorem n_1_5_20 : checkN 1 5 20=true := by decide +kernel
private theorem k_1_5_21_0 : checkKs 1 5 21 22 8=true := by decide +kernel
private theorem k_1_5_21_8 : checkKs 1 5 21 30 8=true := by decide +kernel
private theorem k_1_5_21_16 : checkKs 1 5 21 38 8=true := by decide +kernel
private theorem k_1_5_21_24 : checkKs 1 5 21 46 8=true := by decide +kernel
private theorem k_1_5_21_32 : checkKs 1 5 21 54 32=true := by decide +kernel
private theorem k_1_5_21_64 : checkKs 1 5 21 86 32=true := by decide +kernel
private theorem k_1_5_21_96 : checkKs 1 5 21 118 32=true := by decide +kernel
private theorem k_1_5_21_128 : checkKs 1 5 21 150 32=true := by decide +kernel
private theorem k_1_5_21_160 : checkKs 1 5 21 182 32=true := by decide +kernel
private theorem k_1_5_21_192 : checkKs 1 5 21 214 32=true := by decide +kernel
private theorem k_1_5_21_224 : checkKs 1 5 21 246 32=true := by decide +kernel
private theorem k_1_5_21_256 : checkKs 1 5 21 278 32=true := by decide +kernel
private theorem k_1_5_21_288 : checkKs 1 5 21 310 27=true := by decide +kernel
private theorem n_1_5_21 : checkN 1 5 21=true := by
  change checkKs 1 5 21 22 (cap 1 5 21-21)=true
  rw [show cap 1 5 21-21=315 by decide +kernel]
  exact (append_K 1 5 21 22 96 219 (append_K 1 5 21 22 24 72 (append_K 1 5 21 22 8 16 k_1_5_21_0 (append_K 1 5 21 30 8 8 k_1_5_21_8 k_1_5_21_16)) (append_K 1 5 21 46 8 64 k_1_5_21_24 (append_K 1 5 21 54 32 32 k_1_5_21_32 k_1_5_21_64))) (append_K 1 5 21 118 96 123 (append_K 1 5 21 118 32 64 k_1_5_21_96 (append_K 1 5 21 150 32 32 k_1_5_21_128 k_1_5_21_160)) (append_K 1 5 21 214 64 59 (append_K 1 5 21 214 32 32 k_1_5_21_192 k_1_5_21_224) (append_K 1 5 21 278 32 27 k_1_5_21_256 k_1_5_21_288))))
set_option maxRecDepth 12000 in
private theorem n_1_5_22 : checkN 1 5 22=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_5_23 : checkN 1 5 23=true := by decide +kernel
private theorem k_1_5_24_0 : checkKs 1 5 24 25 8=true := by decide +kernel
private theorem k_1_5_24_8 : checkKs 1 5 24 33 8=true := by decide +kernel
private theorem k_1_5_24_16 : checkKs 1 5 24 41 8=true := by decide +kernel
private theorem k_1_5_24_24 : checkKs 1 5 24 49 8=true := by decide +kernel
private theorem k_1_5_24_32 : checkKs 1 5 24 57 32=true := by decide +kernel
private theorem k_1_5_24_64 : checkKs 1 5 24 89 32=true := by decide +kernel
private theorem k_1_5_24_96 : checkKs 1 5 24 121 32=true := by decide +kernel
private theorem k_1_5_24_128 : checkKs 1 5 24 153 32=true := by decide +kernel
private theorem k_1_5_24_160 : checkKs 1 5 24 185 32=true := by decide +kernel
private theorem k_1_5_24_192 : checkKs 1 5 24 217 8=true := by decide +kernel
private theorem n_1_5_24 : checkN 1 5 24=true := by
  change checkKs 1 5 24 25 (cap 1 5 24-24)=true
  rw [show cap 1 5 24-24=200 by decide +kernel]
  exact (append_K 1 5 24 25 64 136 (append_K 1 5 24 25 16 48 (append_K 1 5 24 25 8 8 k_1_5_24_0 k_1_5_24_8) (append_K 1 5 24 41 8 40 k_1_5_24_16 (append_K 1 5 24 49 8 32 k_1_5_24_24 k_1_5_24_32))) (append_K 1 5 24 89 64 72 (append_K 1 5 24 89 32 32 k_1_5_24_64 k_1_5_24_96) (append_K 1 5 24 153 32 40 k_1_5_24_128 (append_K 1 5 24 185 32 8 k_1_5_24_160 k_1_5_24_192))))
private theorem n_1_5_25 : checkN 1 5 25=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_5_26 : checkN 1 5 26=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_5_27 : checkN 1 5 27=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_5_28 : checkN 1 5 28=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_5_29 : checkN 1 5 29=true := by decide +kernel
private theorem n_1_5_30 : checkN 1 5 30=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_5_31 : checkN 1 5 31=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_5_32 : checkN 1 5 32=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_5_33 : checkN 1 5 33=true := by decide +kernel
private theorem n_1_5_34 : checkN 1 5 34=true := by decide +kernel
private theorem n_1_5_35 : checkN 1 5 35=true := by decide +kernel
private theorem n_1_5_36 : checkN 1 5 36=true := by decide +kernel
private theorem n_1_5_37 : checkN 1 5 37=true := by decide +kernel
private theorem n_1_5_38 : checkN 1 5 38=true := by decide +kernel
private theorem n_1_5_39 : checkN 1 5 39=true := by decide +kernel
private theorem n_1_5_40 : checkN 1 5 40=true := by decide +kernel
private theorem n_1_5_41 : checkN 1 5 41=true := by decide +kernel
private theorem n_1_5_42 : checkN 1 5 42=true := by decide +kernel
private theorem n_1_5_43 : checkN 1 5 43=true := by decide +kernel
private theorem n_1_5_44 : checkN 1 5 44=true := by decide +kernel
private theorem n_1_5_45 : checkN 1 5 45=true := by decide +kernel
private theorem n_1_5_46 : checkN 1 5 46=true := by decide +kernel
private theorem n_1_5_47 : checkN 1 5 47=true := by decide +kernel
private theorem n_1_5_48 : checkN 1 5 48=true := by decide +kernel
private theorem n_1_5_49 : checkN 1 5 49=true := by decide +kernel
private theorem n_1_5_50 : checkN 1 5 50=true := by decide +kernel
private theorem n_1_5_51 : checkN 1 5 51=true := by decide +kernel
private theorem n_1_5_52 : checkN 1 5 52=true := by decide +kernel
private theorem n_1_5_53 : checkN 1 5 53=true := by decide +kernel
private theorem n_1_5_54 : checkN 1 5 54=true := by decide +kernel
private theorem n_1_5_55 : checkN 1 5 55=true := by decide +kernel
private theorem empty_1_5_56 : every 56 (checkN 1 5) 1=true := by decide +kernel
theorem certificate_1_5 : checkM 1 5=true := by
  change every 6 (checkN 1 5) (max (2*5) (14*quickPhi 5)-5)=true
  rw [show max (2*5) (14*quickPhi 5)-5=51 by decide +kernel]
  exact (append_all (checkN 1 5) 6 25 26 (append_all (checkN 1 5) 6 12 13 (append_all (checkN 1 5) 6 6 6 (append_all (checkN 1 5) 6 3 3 (append_all (checkN 1 5) 6 1 2 (single_N 1 5 6 n_1_5_6) (append_all (checkN 1 5) 7 1 1 (single_N 1 5 7 n_1_5_7) (single_N 1 5 8 n_1_5_8))) (append_all (checkN 1 5) 9 1 2 (single_N 1 5 9 n_1_5_9) (append_all (checkN 1 5) 10 1 1 (single_N 1 5 10 n_1_5_10) (single_N 1 5 11 n_1_5_11)))) (append_all (checkN 1 5) 12 3 3 (append_all (checkN 1 5) 12 1 2 (single_N 1 5 12 n_1_5_12) (append_all (checkN 1 5) 13 1 1 (single_N 1 5 13 n_1_5_13) (single_N 1 5 14 n_1_5_14))) (append_all (checkN 1 5) 15 1 2 (single_N 1 5 15 n_1_5_15) (append_all (checkN 1 5) 16 1 1 (single_N 1 5 16 n_1_5_16) (single_N 1 5 17 n_1_5_17))))) (append_all (checkN 1 5) 18 6 7 (append_all (checkN 1 5) 18 3 3 (append_all (checkN 1 5) 18 1 2 (single_N 1 5 18 n_1_5_18) (append_all (checkN 1 5) 19 1 1 (single_N 1 5 19 n_1_5_19) (single_N 1 5 20 n_1_5_20))) (append_all (checkN 1 5) 21 1 2 (single_N 1 5 21 n_1_5_21) (append_all (checkN 1 5) 22 1 1 (single_N 1 5 22 n_1_5_22) (single_N 1 5 23 n_1_5_23)))) (append_all (checkN 1 5) 24 3 4 (append_all (checkN 1 5) 24 1 2 (single_N 1 5 24 n_1_5_24) (append_all (checkN 1 5) 25 1 1 (single_N 1 5 25 n_1_5_25) (single_N 1 5 26 n_1_5_26))) (append_all (checkN 1 5) 27 2 2 (append_all (checkN 1 5) 27 1 1 (single_N 1 5 27 n_1_5_27) (single_N 1 5 28 n_1_5_28)) (append_all (checkN 1 5) 29 1 1 (single_N 1 5 29 n_1_5_29) (single_N 1 5 30 n_1_5_30)))))) (append_all (checkN 1 5) 31 13 13 (append_all (checkN 1 5) 31 6 7 (append_all (checkN 1 5) 31 3 3 (append_all (checkN 1 5) 31 1 2 (single_N 1 5 31 n_1_5_31) (append_all (checkN 1 5) 32 1 1 (single_N 1 5 32 n_1_5_32) (single_N 1 5 33 n_1_5_33))) (append_all (checkN 1 5) 34 1 2 (single_N 1 5 34 n_1_5_34) (append_all (checkN 1 5) 35 1 1 (single_N 1 5 35 n_1_5_35) (single_N 1 5 36 n_1_5_36)))) (append_all (checkN 1 5) 37 3 4 (append_all (checkN 1 5) 37 1 2 (single_N 1 5 37 n_1_5_37) (append_all (checkN 1 5) 38 1 1 (single_N 1 5 38 n_1_5_38) (single_N 1 5 39 n_1_5_39))) (append_all (checkN 1 5) 40 2 2 (append_all (checkN 1 5) 40 1 1 (single_N 1 5 40 n_1_5_40) (single_N 1 5 41 n_1_5_41)) (append_all (checkN 1 5) 42 1 1 (single_N 1 5 42 n_1_5_42) (single_N 1 5 43 n_1_5_43))))) (append_all (checkN 1 5) 44 6 7 (append_all (checkN 1 5) 44 3 3 (append_all (checkN 1 5) 44 1 2 (single_N 1 5 44 n_1_5_44) (append_all (checkN 1 5) 45 1 1 (single_N 1 5 45 n_1_5_45) (single_N 1 5 46 n_1_5_46))) (append_all (checkN 1 5) 47 1 2 (single_N 1 5 47 n_1_5_47) (append_all (checkN 1 5) 48 1 1 (single_N 1 5 48 n_1_5_48) (single_N 1 5 49 n_1_5_49)))) (append_all (checkN 1 5) 50 3 4 (append_all (checkN 1 5) 50 1 2 (single_N 1 5 50 n_1_5_50) (append_all (checkN 1 5) 51 1 1 (single_N 1 5 51 n_1_5_51) (single_N 1 5 52 n_1_5_52))) (append_all (checkN 1 5) 53 2 2 (append_all (checkN 1 5) 53 1 1 (single_N 1 5 53 n_1_5_53) (single_N 1 5 54 n_1_5_54)) (append_all (checkN 1 5) 55 1 1 (single_N 1 5 55 n_1_5_55) empty_1_5_56))))))
private theorem k_1_6_7_0 : checkKs 1 6 7 8 8=true := by decide +kernel
private theorem k_1_6_7_8 : checkKs 1 6 7 16 8=true := by decide +kernel
private theorem k_1_6_7_16 : checkKs 1 6 7 24 8=true := by decide +kernel
private theorem k_1_6_7_24 : checkKs 1 6 7 32 8=true := by decide +kernel
private theorem k_1_6_7_32 : checkKs 1 6 7 40 32=true := by decide +kernel
private theorem k_1_6_7_64 : checkKs 1 6 7 72 13=true := by decide +kernel
private theorem n_1_6_7 : checkN 1 6 7=true := by
  change checkKs 1 6 7 8 (cap 1 6 7-7)=true
  rw [show cap 1 6 7-7=77 by decide +kernel]
  exact (append_K 1 6 7 8 24 53 (append_K 1 6 7 8 8 16 k_1_6_7_0 (append_K 1 6 7 16 8 8 k_1_6_7_8 k_1_6_7_16)) (append_K 1 6 7 32 8 45 k_1_6_7_24 (append_K 1 6 7 40 32 13 k_1_6_7_32 k_1_6_7_64)))
private theorem n_1_6_8 : checkN 1 6 8=true := by decide +kernel
private theorem n_1_6_9 : checkN 1 6 9=true := by decide +kernel
private theorem n_1_6_10 : checkN 1 6 10=true := by decide +kernel
private theorem k_1_6_11_0 : checkKs 1 6 11 12 8=true := by decide +kernel
private theorem k_1_6_11_8 : checkKs 1 6 11 20 8=true := by decide +kernel
private theorem k_1_6_11_16 : checkKs 1 6 11 28 8=true := by decide +kernel
private theorem k_1_6_11_24 : checkKs 1 6 11 36 8=true := by decide +kernel
private theorem k_1_6_11_32 : checkKs 1 6 11 44 32=true := by decide +kernel
private theorem k_1_6_11_64 : checkKs 1 6 11 76 32=true := by decide +kernel
private theorem k_1_6_11_96 : checkKs 1 6 11 108 32=true := by decide +kernel
private theorem k_1_6_11_128 : checkKs 1 6 11 140 1=true := by decide +kernel
private theorem n_1_6_11 : checkN 1 6 11=true := by
  change checkKs 1 6 11 12 (cap 1 6 11-11)=true
  rw [show cap 1 6 11-11=129 by decide +kernel]
  exact (append_K 1 6 11 12 32 97 (append_K 1 6 11 12 16 16 (append_K 1 6 11 12 8 8 k_1_6_11_0 k_1_6_11_8) (append_K 1 6 11 28 8 8 k_1_6_11_16 k_1_6_11_24)) (append_K 1 6 11 44 64 33 (append_K 1 6 11 44 32 32 k_1_6_11_32 k_1_6_11_64) (append_K 1 6 11 108 32 1 k_1_6_11_96 k_1_6_11_128)))
private theorem n_1_6_12 : checkN 1 6 12=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_6_13 : checkN 1 6 13=true := by decide +kernel
private theorem n_1_6_14 : checkN 1 6 14=true := by decide +kernel
private theorem n_1_6_15 : checkN 1 6 15=true := by decide +kernel
private theorem n_1_6_16 : checkN 1 6 16=true := by decide +kernel
private theorem n_1_6_17 : checkN 1 6 17=true := by decide +kernel
private theorem n_1_6_18 : checkN 1 6 18=true := by decide +kernel
private theorem n_1_6_19 : checkN 1 6 19=true := by decide +kernel
private theorem n_1_6_20 : checkN 1 6 20=true := by decide +kernel
private theorem n_1_6_21 : checkN 1 6 21=true := by decide +kernel
private theorem n_1_6_22 : checkN 1 6 22=true := by decide +kernel
private theorem n_1_6_23 : checkN 1 6 23=true := by decide +kernel
private theorem n_1_6_24 : checkN 1 6 24=true := by decide +kernel
private theorem n_1_6_25 : checkN 1 6 25=true := by decide +kernel
private theorem n_1_6_26 : checkN 1 6 26=true := by decide +kernel
private theorem n_1_6_27 : checkN 1 6 27=true := by decide +kernel
private theorem empty_1_6_28 : every 28 (checkN 1 6) 1=true := by decide +kernel
theorem certificate_1_6 : checkM 1 6=true := by
  change every 7 (checkN 1 6) (max (2*6) (14*quickPhi 6)-6)=true
  rw [show max (2*6) (14*quickPhi 6)-6=22 by decide +kernel]
  exact (append_all (checkN 1 6) 7 11 11 (append_all (checkN 1 6) 7 5 6 (append_all (checkN 1 6) 7 2 3 (append_all (checkN 1 6) 7 1 1 (single_N 1 6 7 n_1_6_7) (single_N 1 6 8 n_1_6_8)) (append_all (checkN 1 6) 9 1 2 (single_N 1 6 9 n_1_6_9) (append_all (checkN 1 6) 10 1 1 (single_N 1 6 10 n_1_6_10) (single_N 1 6 11 n_1_6_11)))) (append_all (checkN 1 6) 12 3 3 (append_all (checkN 1 6) 12 1 2 (single_N 1 6 12 n_1_6_12) (append_all (checkN 1 6) 13 1 1 (single_N 1 6 13 n_1_6_13) (single_N 1 6 14 n_1_6_14))) (append_all (checkN 1 6) 15 1 2 (single_N 1 6 15 n_1_6_15) (append_all (checkN 1 6) 16 1 1 (single_N 1 6 16 n_1_6_16) (single_N 1 6 17 n_1_6_17))))) (append_all (checkN 1 6) 18 5 6 (append_all (checkN 1 6) 18 2 3 (append_all (checkN 1 6) 18 1 1 (single_N 1 6 18 n_1_6_18) (single_N 1 6 19 n_1_6_19)) (append_all (checkN 1 6) 20 1 2 (single_N 1 6 20 n_1_6_20) (append_all (checkN 1 6) 21 1 1 (single_N 1 6 21 n_1_6_21) (single_N 1 6 22 n_1_6_22)))) (append_all (checkN 1 6) 23 3 3 (append_all (checkN 1 6) 23 1 2 (single_N 1 6 23 n_1_6_23) (append_all (checkN 1 6) 24 1 1 (single_N 1 6 24 n_1_6_24) (single_N 1 6 25 n_1_6_25))) (append_all (checkN 1 6) 26 1 2 (single_N 1 6 26 n_1_6_26) (append_all (checkN 1 6) 27 1 1 (single_N 1 6 27 n_1_6_27) empty_1_6_28)))))
set_option maxRecDepth 12000 in
private theorem n_1_7_8 : checkN 1 7 8=true := by decide +kernel
private theorem k_1_7_9_0 : checkKs 1 7 9 10 8=true := by decide +kernel
private theorem k_1_7_9_8 : checkKs 1 7 9 18 8=true := by decide +kernel
private theorem k_1_7_9_16 : checkKs 1 7 9 26 8=true := by decide +kernel
private theorem k_1_7_9_24 : checkKs 1 7 9 34 8=true := by decide +kernel
private theorem k_1_7_9_32 : checkKs 1 7 9 42 32=true := by decide +kernel
private theorem k_1_7_9_64 : checkKs 1 7 9 74 32=true := by decide +kernel
private theorem k_1_7_9_96 : checkKs 1 7 9 106 32=true := by decide +kernel
private theorem k_1_7_9_128 : checkKs 1 7 9 138 32=true := by decide +kernel
private theorem k_1_7_9_160 : checkKs 1 7 9 170 32=true := by decide +kernel
private theorem k_1_7_9_192 : checkKs 1 7 9 202 32=true := by decide +kernel
private theorem k_1_7_9_224 : checkKs 1 7 9 234 19=true := by decide +kernel
private theorem n_1_7_9 : checkN 1 7 9=true := by
  change checkKs 1 7 9 10 (cap 1 7 9-9)=true
  rw [show cap 1 7 9-9=243 by decide +kernel]
  exact (append_K 1 7 9 10 64 179 (append_K 1 7 9 10 16 48 (append_K 1 7 9 10 8 8 k_1_7_9_0 k_1_7_9_8) (append_K 1 7 9 26 8 40 k_1_7_9_16 (append_K 1 7 9 34 8 32 k_1_7_9_24 k_1_7_9_32))) (append_K 1 7 9 74 96 83 (append_K 1 7 9 74 32 64 k_1_7_9_64 (append_K 1 7 9 106 32 32 k_1_7_9_96 k_1_7_9_128)) (append_K 1 7 9 170 32 51 k_1_7_9_160 (append_K 1 7 9 202 32 19 k_1_7_9_192 k_1_7_9_224))))
private theorem k_1_7_10_0 : checkKs 1 7 10 11 8=true := by decide +kernel
private theorem k_1_7_10_8 : checkKs 1 7 10 19 8=true := by decide +kernel
private theorem k_1_7_10_16 : checkKs 1 7 10 27 8=true := by decide +kernel
private theorem k_1_7_10_24 : checkKs 1 7 10 35 8=true := by decide +kernel
private theorem k_1_7_10_32 : checkKs 1 7 10 43 32=true := by decide +kernel
private theorem k_1_7_10_64 : checkKs 1 7 10 75 32=true := by decide +kernel
private theorem k_1_7_10_96 : checkKs 1 7 10 107 32=true := by decide +kernel
private theorem k_1_7_10_128 : checkKs 1 7 10 139 30=true := by decide +kernel
private theorem n_1_7_10 : checkN 1 7 10=true := by
  change checkKs 1 7 10 11 (cap 1 7 10-10)=true
  rw [show cap 1 7 10-10=158 by decide +kernel]
  exact (append_K 1 7 10 11 32 126 (append_K 1 7 10 11 16 16 (append_K 1 7 10 11 8 8 k_1_7_10_0 k_1_7_10_8) (append_K 1 7 10 27 8 8 k_1_7_10_16 k_1_7_10_24)) (append_K 1 7 10 43 64 62 (append_K 1 7 10 43 32 32 k_1_7_10_32 k_1_7_10_64) (append_K 1 7 10 107 32 30 k_1_7_10_96 k_1_7_10_128)))
set_option maxRecDepth 12000 in
private theorem n_1_7_11 : checkN 1 7 11=true := by decide +kernel
private theorem k_1_7_12_0 : checkKs 1 7 12 13 8=true := by decide +kernel
private theorem k_1_7_12_8 : checkKs 1 7 12 21 8=true := by decide +kernel
private theorem k_1_7_12_16 : checkKs 1 7 12 29 8=true := by decide +kernel
private theorem k_1_7_12_24 : checkKs 1 7 12 37 8=true := by decide +kernel
private theorem k_1_7_12_32 : checkKs 1 7 12 45 32=true := by decide +kernel
private theorem k_1_7_12_64 : checkKs 1 7 12 77 32=true := by decide +kernel
private theorem k_1_7_12_96 : checkKs 1 7 12 109 32=true := by decide +kernel
private theorem k_1_7_12_128 : checkKs 1 7 12 141 28=true := by decide +kernel
private theorem n_1_7_12 : checkN 1 7 12=true := by
  change checkKs 1 7 12 13 (cap 1 7 12-12)=true
  rw [show cap 1 7 12-12=156 by decide +kernel]
  exact (append_K 1 7 12 13 32 124 (append_K 1 7 12 13 16 16 (append_K 1 7 12 13 8 8 k_1_7_12_0 k_1_7_12_8) (append_K 1 7 12 29 8 8 k_1_7_12_16 k_1_7_12_24)) (append_K 1 7 12 45 64 60 (append_K 1 7 12 45 32 32 k_1_7_12_32 k_1_7_12_64) (append_K 1 7 12 109 32 28 k_1_7_12_96 k_1_7_12_128)))
set_option maxRecDepth 12000 in
private theorem n_1_7_13 : checkN 1 7 13=true := by decide +kernel
private theorem n_1_7_14 : checkN 1 7 14=true := by decide +kernel
private theorem k_1_7_15_0 : checkKs 1 7 15 16 8=true := by decide +kernel
private theorem k_1_7_15_8 : checkKs 1 7 15 24 8=true := by decide +kernel
private theorem k_1_7_15_16 : checkKs 1 7 15 32 8=true := by decide +kernel
private theorem k_1_7_15_24 : checkKs 1 7 15 40 8=true := by decide +kernel
private theorem k_1_7_15_32 : checkKs 1 7 15 48 32=true := by decide +kernel
private theorem k_1_7_15_64 : checkKs 1 7 15 80 32=true := by decide +kernel
private theorem k_1_7_15_96 : checkKs 1 7 15 112 32=true := by decide +kernel
private theorem k_1_7_15_128 : checkKs 1 7 15 144 32=true := by decide +kernel
private theorem k_1_7_15_160 : checkKs 1 7 15 176 32=true := by decide +kernel
private theorem k_1_7_15_192 : checkKs 1 7 15 208 32=true := by decide +kernel
private theorem k_1_7_15_224 : checkKs 1 7 15 240 32=true := by decide +kernel
private theorem k_1_7_15_256 : checkKs 1 7 15 272 32=true := by decide +kernel
private theorem k_1_7_15_288 : checkKs 1 7 15 304 32=true := by decide +kernel
private theorem k_1_7_15_320 : checkKs 1 7 15 336 1=true := by decide +kernel
private theorem n_1_7_15 : checkN 1 7 15=true := by
  change checkKs 1 7 15 16 (cap 1 7 15-15)=true
  rw [show cap 1 7 15-15=321 by decide +kernel]
  exact (append_K 1 7 15 16 128 193 (append_K 1 7 15 16 24 104 (append_K 1 7 15 16 8 16 k_1_7_15_0 (append_K 1 7 15 24 8 8 k_1_7_15_8 k_1_7_15_16)) (append_K 1 7 15 40 40 64 (append_K 1 7 15 40 8 32 k_1_7_15_24 k_1_7_15_32) (append_K 1 7 15 80 32 32 k_1_7_15_64 k_1_7_15_96))) (append_K 1 7 15 144 96 97 (append_K 1 7 15 144 32 64 k_1_7_15_128 (append_K 1 7 15 176 32 32 k_1_7_15_160 k_1_7_15_192)) (append_K 1 7 15 240 64 33 (append_K 1 7 15 240 32 32 k_1_7_15_224 k_1_7_15_256) (append_K 1 7 15 304 32 1 k_1_7_15_288 k_1_7_15_320))))
set_option maxRecDepth 12000 in
private theorem n_1_7_16 : checkN 1 7 16=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_17 : checkN 1 7 17=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_18 : checkN 1 7 18=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_19 : checkN 1 7 19=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_20 : checkN 1 7 20=true := by decide +kernel
private theorem n_1_7_21 : checkN 1 7 21=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_22 : checkN 1 7 22=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_23 : checkN 1 7 23=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_24 : checkN 1 7 24=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_25 : checkN 1 7 25=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_26 : checkN 1 7 26=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_27 : checkN 1 7 27=true := by decide +kernel
private theorem n_1_7_28 : checkN 1 7 28=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_29 : checkN 1 7 29=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_30 : checkN 1 7 30=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_31 : checkN 1 7 31=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_32 : checkN 1 7 32=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_33 : checkN 1 7 33=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_34 : checkN 1 7 34=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_35 : checkN 1 7 35=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_36 : checkN 1 7 36=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_37 : checkN 1 7 37=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_38 : checkN 1 7 38=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_39 : checkN 1 7 39=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_40 : checkN 1 7 40=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_41 : checkN 1 7 41=true := by decide +kernel
private theorem n_1_7_42 : checkN 1 7 42=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_43 : checkN 1 7 43=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_44 : checkN 1 7 44=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_45 : checkN 1 7 45=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_46 : checkN 1 7 46=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_47 : checkN 1 7 47=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_48 : checkN 1 7 48=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_49 : checkN 1 7 49=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_50 : checkN 1 7 50=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_51 : checkN 1 7 51=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_52 : checkN 1 7 52=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_53 : checkN 1 7 53=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_7_54 : checkN 1 7 54=true := by decide +kernel
private theorem n_1_7_55 : checkN 1 7 55=true := by decide +kernel
private theorem n_1_7_56 : checkN 1 7 56=true := by decide +kernel
private theorem n_1_7_57 : checkN 1 7 57=true := by decide +kernel
private theorem n_1_7_58 : checkN 1 7 58=true := by decide +kernel
private theorem n_1_7_59 : checkN 1 7 59=true := by decide +kernel
private theorem n_1_7_60 : checkN 1 7 60=true := by decide +kernel
private theorem n_1_7_61 : checkN 1 7 61=true := by decide +kernel
private theorem n_1_7_62 : checkN 1 7 62=true := by decide +kernel
private theorem n_1_7_63 : checkN 1 7 63=true := by decide +kernel
private theorem n_1_7_64 : checkN 1 7 64=true := by decide +kernel
private theorem n_1_7_65 : checkN 1 7 65=true := by decide +kernel
private theorem n_1_7_66 : checkN 1 7 66=true := by decide +kernel
private theorem n_1_7_67 : checkN 1 7 67=true := by decide +kernel
private theorem n_1_7_68 : checkN 1 7 68=true := by decide +kernel
private theorem n_1_7_69 : checkN 1 7 69=true := by decide +kernel
private theorem n_1_7_70 : checkN 1 7 70=true := by decide +kernel
private theorem n_1_7_71 : checkN 1 7 71=true := by decide +kernel
private theorem n_1_7_72 : checkN 1 7 72=true := by decide +kernel
private theorem n_1_7_73 : checkN 1 7 73=true := by decide +kernel
private theorem n_1_7_74 : checkN 1 7 74=true := by decide +kernel
private theorem n_1_7_75 : checkN 1 7 75=true := by decide +kernel
private theorem n_1_7_76 : checkN 1 7 76=true := by decide +kernel
private theorem n_1_7_77 : checkN 1 7 77=true := by decide +kernel
private theorem n_1_7_78 : checkN 1 7 78=true := by decide +kernel
private theorem n_1_7_79 : checkN 1 7 79=true := by decide +kernel
private theorem n_1_7_80 : checkN 1 7 80=true := by decide +kernel
private theorem n_1_7_81 : checkN 1 7 81=true := by decide +kernel
private theorem n_1_7_82 : checkN 1 7 82=true := by decide +kernel
private theorem n_1_7_83 : checkN 1 7 83=true := by decide +kernel
private theorem empty_1_7_84 : every 84 (checkN 1 7) 1=true := by decide +kernel
theorem certificate_1_7 : checkM 1 7=true := by
  change every 8 (checkN 1 7) (max (2*7) (14*quickPhi 7)-7)=true
  rw [show max (2*7) (14*quickPhi 7)-7=77 by decide +kernel]
  exact (append_all (checkN 1 7) 8 38 39 (append_all (checkN 1 7) 8 19 19 (append_all (checkN 1 7) 8 9 10 (append_all (checkN 1 7) 8 4 5 (append_all (checkN 1 7) 8 2 2 (append_all (checkN 1 7) 8 1 1 (single_N 1 7 8 n_1_7_8) (single_N 1 7 9 n_1_7_9)) (append_all (checkN 1 7) 10 1 1 (single_N 1 7 10 n_1_7_10) (single_N 1 7 11 n_1_7_11))) (append_all (checkN 1 7) 12 2 3 (append_all (checkN 1 7) 12 1 1 (single_N 1 7 12 n_1_7_12) (single_N 1 7 13 n_1_7_13)) (append_all (checkN 1 7) 14 1 2 (single_N 1 7 14 n_1_7_14) (append_all (checkN 1 7) 15 1 1 (single_N 1 7 15 n_1_7_15) (single_N 1 7 16 n_1_7_16))))) (append_all (checkN 1 7) 17 5 5 (append_all (checkN 1 7) 17 2 3 (append_all (checkN 1 7) 17 1 1 (single_N 1 7 17 n_1_7_17) (single_N 1 7 18 n_1_7_18)) (append_all (checkN 1 7) 19 1 2 (single_N 1 7 19 n_1_7_19) (append_all (checkN 1 7) 20 1 1 (single_N 1 7 20 n_1_7_20) (single_N 1 7 21 n_1_7_21)))) (append_all (checkN 1 7) 22 2 3 (append_all (checkN 1 7) 22 1 1 (single_N 1 7 22 n_1_7_22) (single_N 1 7 23 n_1_7_23)) (append_all (checkN 1 7) 24 1 2 (single_N 1 7 24 n_1_7_24) (append_all (checkN 1 7) 25 1 1 (single_N 1 7 25 n_1_7_25) (single_N 1 7 26 n_1_7_26)))))) (append_all (checkN 1 7) 27 9 10 (append_all (checkN 1 7) 27 4 5 (append_all (checkN 1 7) 27 2 2 (append_all (checkN 1 7) 27 1 1 (single_N 1 7 27 n_1_7_27) (single_N 1 7 28 n_1_7_28)) (append_all (checkN 1 7) 29 1 1 (single_N 1 7 29 n_1_7_29) (single_N 1 7 30 n_1_7_30))) (append_all (checkN 1 7) 31 2 3 (append_all (checkN 1 7) 31 1 1 (single_N 1 7 31 n_1_7_31) (single_N 1 7 32 n_1_7_32)) (append_all (checkN 1 7) 33 1 2 (single_N 1 7 33 n_1_7_33) (append_all (checkN 1 7) 34 1 1 (single_N 1 7 34 n_1_7_34) (single_N 1 7 35 n_1_7_35))))) (append_all (checkN 1 7) 36 5 5 (append_all (checkN 1 7) 36 2 3 (append_all (checkN 1 7) 36 1 1 (single_N 1 7 36 n_1_7_36) (single_N 1 7 37 n_1_7_37)) (append_all (checkN 1 7) 38 1 2 (single_N 1 7 38 n_1_7_38) (append_all (checkN 1 7) 39 1 1 (single_N 1 7 39 n_1_7_39) (single_N 1 7 40 n_1_7_40)))) (append_all (checkN 1 7) 41 2 3 (append_all (checkN 1 7) 41 1 1 (single_N 1 7 41 n_1_7_41) (single_N 1 7 42 n_1_7_42)) (append_all (checkN 1 7) 43 1 2 (single_N 1 7 43 n_1_7_43) (append_all (checkN 1 7) 44 1 1 (single_N 1 7 44 n_1_7_44) (single_N 1 7 45 n_1_7_45))))))) (append_all (checkN 1 7) 46 19 20 (append_all (checkN 1 7) 46 9 10 (append_all (checkN 1 7) 46 4 5 (append_all (checkN 1 7) 46 2 2 (append_all (checkN 1 7) 46 1 1 (single_N 1 7 46 n_1_7_46) (single_N 1 7 47 n_1_7_47)) (append_all (checkN 1 7) 48 1 1 (single_N 1 7 48 n_1_7_48) (single_N 1 7 49 n_1_7_49))) (append_all (checkN 1 7) 50 2 3 (append_all (checkN 1 7) 50 1 1 (single_N 1 7 50 n_1_7_50) (single_N 1 7 51 n_1_7_51)) (append_all (checkN 1 7) 52 1 2 (single_N 1 7 52 n_1_7_52) (append_all (checkN 1 7) 53 1 1 (single_N 1 7 53 n_1_7_53) (single_N 1 7 54 n_1_7_54))))) (append_all (checkN 1 7) 55 5 5 (append_all (checkN 1 7) 55 2 3 (append_all (checkN 1 7) 55 1 1 (single_N 1 7 55 n_1_7_55) (single_N 1 7 56 n_1_7_56)) (append_all (checkN 1 7) 57 1 2 (single_N 1 7 57 n_1_7_57) (append_all (checkN 1 7) 58 1 1 (single_N 1 7 58 n_1_7_58) (single_N 1 7 59 n_1_7_59)))) (append_all (checkN 1 7) 60 2 3 (append_all (checkN 1 7) 60 1 1 (single_N 1 7 60 n_1_7_60) (single_N 1 7 61 n_1_7_61)) (append_all (checkN 1 7) 62 1 2 (single_N 1 7 62 n_1_7_62) (append_all (checkN 1 7) 63 1 1 (single_N 1 7 63 n_1_7_63) (single_N 1 7 64 n_1_7_64)))))) (append_all (checkN 1 7) 65 10 10 (append_all (checkN 1 7) 65 5 5 (append_all (checkN 1 7) 65 2 3 (append_all (checkN 1 7) 65 1 1 (single_N 1 7 65 n_1_7_65) (single_N 1 7 66 n_1_7_66)) (append_all (checkN 1 7) 67 1 2 (single_N 1 7 67 n_1_7_67) (append_all (checkN 1 7) 68 1 1 (single_N 1 7 68 n_1_7_68) (single_N 1 7 69 n_1_7_69)))) (append_all (checkN 1 7) 70 2 3 (append_all (checkN 1 7) 70 1 1 (single_N 1 7 70 n_1_7_70) (single_N 1 7 71 n_1_7_71)) (append_all (checkN 1 7) 72 1 2 (single_N 1 7 72 n_1_7_72) (append_all (checkN 1 7) 73 1 1 (single_N 1 7 73 n_1_7_73) (single_N 1 7 74 n_1_7_74))))) (append_all (checkN 1 7) 75 5 5 (append_all (checkN 1 7) 75 2 3 (append_all (checkN 1 7) 75 1 1 (single_N 1 7 75 n_1_7_75) (single_N 1 7 76 n_1_7_76)) (append_all (checkN 1 7) 77 1 2 (single_N 1 7 77 n_1_7_77) (append_all (checkN 1 7) 78 1 1 (single_N 1 7 78 n_1_7_78) (single_N 1 7 79 n_1_7_79)))) (append_all (checkN 1 7) 80 2 3 (append_all (checkN 1 7) 80 1 1 (single_N 1 7 80 n_1_7_80) (single_N 1 7 81 n_1_7_81)) (append_all (checkN 1 7) 82 1 2 (single_N 1 7 82 n_1_7_82) (append_all (checkN 1 7) 83 1 1 (single_N 1 7 83 n_1_7_83) empty_1_7_84)))))))
private theorem k_1_8_9_0 : checkKs 1 8 9 10 8=true := by decide +kernel
private theorem k_1_8_9_8 : checkKs 1 8 9 18 8=true := by decide +kernel
private theorem k_1_8_9_16 : checkKs 1 8 9 26 8=true := by decide +kernel
private theorem k_1_8_9_24 : checkKs 1 8 9 34 8=true := by decide +kernel
private theorem k_1_8_9_32 : checkKs 1 8 9 42 32=true := by decide +kernel
private theorem k_1_8_9_64 : checkKs 1 8 9 74 32=true := by decide +kernel
private theorem k_1_8_9_96 : checkKs 1 8 9 106 32=true := by decide +kernel
private theorem k_1_8_9_128 : checkKs 1 8 9 138 31=true := by decide +kernel
private theorem n_1_8_9 : checkN 1 8 9=true := by
  change checkKs 1 8 9 10 (cap 1 8 9-9)=true
  rw [show cap 1 8 9-9=159 by decide +kernel]
  exact (append_K 1 8 9 10 32 127 (append_K 1 8 9 10 16 16 (append_K 1 8 9 10 8 8 k_1_8_9_0 k_1_8_9_8) (append_K 1 8 9 26 8 8 k_1_8_9_16 k_1_8_9_24)) (append_K 1 8 9 42 64 63 (append_K 1 8 9 42 32 32 k_1_8_9_32 k_1_8_9_64) (append_K 1 8 9 106 32 31 k_1_8_9_96 k_1_8_9_128)))
private theorem n_1_8_10 : checkN 1 8 10=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_11 : checkN 1 8 11=true := by decide +kernel
private theorem n_1_8_12 : checkN 1 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_13 : checkN 1 8 13=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_14 : checkN 1 8 14=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_15 : checkN 1 8 15=true := by decide +kernel
private theorem n_1_8_16 : checkN 1 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_17 : checkN 1 8 17=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_18 : checkN 1 8 18=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_19 : checkN 1 8 19=true := by decide +kernel
private theorem n_1_8_20 : checkN 1 8 20=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_21 : checkN 1 8 21=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_22 : checkN 1 8 22=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_23 : checkN 1 8 23=true := by decide +kernel
private theorem n_1_8_24 : checkN 1 8 24=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_25 : checkN 1 8 25=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_26 : checkN 1 8 26=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_27 : checkN 1 8 27=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_28 : checkN 1 8 28=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_29 : checkN 1 8 29=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_30 : checkN 1 8 30=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_31 : checkN 1 8 31=true := by decide +kernel
private theorem n_1_8_32 : checkN 1 8 32=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_8_33 : checkN 1 8 33=true := by decide +kernel
private theorem n_1_8_34 : checkN 1 8 34=true := by decide +kernel
private theorem n_1_8_35 : checkN 1 8 35=true := by decide +kernel
private theorem n_1_8_36 : checkN 1 8 36=true := by decide +kernel
private theorem n_1_8_37 : checkN 1 8 37=true := by decide +kernel
private theorem n_1_8_38 : checkN 1 8 38=true := by decide +kernel
private theorem n_1_8_39 : checkN 1 8 39=true := by decide +kernel
private theorem n_1_8_40 : checkN 1 8 40=true := by decide +kernel
private theorem n_1_8_41 : checkN 1 8 41=true := by decide +kernel
private theorem n_1_8_42 : checkN 1 8 42=true := by decide +kernel
private theorem n_1_8_43 : checkN 1 8 43=true := by decide +kernel
private theorem n_1_8_44 : checkN 1 8 44=true := by decide +kernel
private theorem n_1_8_45 : checkN 1 8 45=true := by decide +kernel
private theorem n_1_8_46 : checkN 1 8 46=true := by decide +kernel
private theorem n_1_8_47 : checkN 1 8 47=true := by decide +kernel
private theorem n_1_8_48 : checkN 1 8 48=true := by decide +kernel
private theorem n_1_8_49 : checkN 1 8 49=true := by decide +kernel
private theorem n_1_8_50 : checkN 1 8 50=true := by decide +kernel
private theorem n_1_8_51 : checkN 1 8 51=true := by decide +kernel
private theorem n_1_8_52 : checkN 1 8 52=true := by decide +kernel
private theorem n_1_8_53 : checkN 1 8 53=true := by decide +kernel
private theorem n_1_8_54 : checkN 1 8 54=true := by decide +kernel
private theorem n_1_8_55 : checkN 1 8 55=true := by decide +kernel
private theorem empty_1_8_56 : every 56 (checkN 1 8) 1=true := by decide +kernel
theorem certificate_1_8 : checkM 1 8=true := by
  change every 9 (checkN 1 8) (max (2*8) (14*quickPhi 8)-8)=true
  rw [show max (2*8) (14*quickPhi 8)-8=48 by decide +kernel]
  exact (append_all (checkN 1 8) 9 24 24 (append_all (checkN 1 8) 9 12 12 (append_all (checkN 1 8) 9 6 6 (append_all (checkN 1 8) 9 3 3 (append_all (checkN 1 8) 9 1 2 (single_N 1 8 9 n_1_8_9) (append_all (checkN 1 8) 10 1 1 (single_N 1 8 10 n_1_8_10) (single_N 1 8 11 n_1_8_11))) (append_all (checkN 1 8) 12 1 2 (single_N 1 8 12 n_1_8_12) (append_all (checkN 1 8) 13 1 1 (single_N 1 8 13 n_1_8_13) (single_N 1 8 14 n_1_8_14)))) (append_all (checkN 1 8) 15 3 3 (append_all (checkN 1 8) 15 1 2 (single_N 1 8 15 n_1_8_15) (append_all (checkN 1 8) 16 1 1 (single_N 1 8 16 n_1_8_16) (single_N 1 8 17 n_1_8_17))) (append_all (checkN 1 8) 18 1 2 (single_N 1 8 18 n_1_8_18) (append_all (checkN 1 8) 19 1 1 (single_N 1 8 19 n_1_8_19) (single_N 1 8 20 n_1_8_20))))) (append_all (checkN 1 8) 21 6 6 (append_all (checkN 1 8) 21 3 3 (append_all (checkN 1 8) 21 1 2 (single_N 1 8 21 n_1_8_21) (append_all (checkN 1 8) 22 1 1 (single_N 1 8 22 n_1_8_22) (single_N 1 8 23 n_1_8_23))) (append_all (checkN 1 8) 24 1 2 (single_N 1 8 24 n_1_8_24) (append_all (checkN 1 8) 25 1 1 (single_N 1 8 25 n_1_8_25) (single_N 1 8 26 n_1_8_26)))) (append_all (checkN 1 8) 27 3 3 (append_all (checkN 1 8) 27 1 2 (single_N 1 8 27 n_1_8_27) (append_all (checkN 1 8) 28 1 1 (single_N 1 8 28 n_1_8_28) (single_N 1 8 29 n_1_8_29))) (append_all (checkN 1 8) 30 1 2 (single_N 1 8 30 n_1_8_30) (append_all (checkN 1 8) 31 1 1 (single_N 1 8 31 n_1_8_31) (single_N 1 8 32 n_1_8_32)))))) (append_all (checkN 1 8) 33 12 12 (append_all (checkN 1 8) 33 6 6 (append_all (checkN 1 8) 33 3 3 (append_all (checkN 1 8) 33 1 2 (single_N 1 8 33 n_1_8_33) (append_all (checkN 1 8) 34 1 1 (single_N 1 8 34 n_1_8_34) (single_N 1 8 35 n_1_8_35))) (append_all (checkN 1 8) 36 1 2 (single_N 1 8 36 n_1_8_36) (append_all (checkN 1 8) 37 1 1 (single_N 1 8 37 n_1_8_37) (single_N 1 8 38 n_1_8_38)))) (append_all (checkN 1 8) 39 3 3 (append_all (checkN 1 8) 39 1 2 (single_N 1 8 39 n_1_8_39) (append_all (checkN 1 8) 40 1 1 (single_N 1 8 40 n_1_8_40) (single_N 1 8 41 n_1_8_41))) (append_all (checkN 1 8) 42 1 2 (single_N 1 8 42 n_1_8_42) (append_all (checkN 1 8) 43 1 1 (single_N 1 8 43 n_1_8_43) (single_N 1 8 44 n_1_8_44))))) (append_all (checkN 1 8) 45 6 6 (append_all (checkN 1 8) 45 3 3 (append_all (checkN 1 8) 45 1 2 (single_N 1 8 45 n_1_8_45) (append_all (checkN 1 8) 46 1 1 (single_N 1 8 46 n_1_8_46) (single_N 1 8 47 n_1_8_47))) (append_all (checkN 1 8) 48 1 2 (single_N 1 8 48 n_1_8_48) (append_all (checkN 1 8) 49 1 1 (single_N 1 8 49 n_1_8_49) (single_N 1 8 50 n_1_8_50)))) (append_all (checkN 1 8) 51 3 3 (append_all (checkN 1 8) 51 1 2 (single_N 1 8 51 n_1_8_51) (append_all (checkN 1 8) 52 1 1 (single_N 1 8 52 n_1_8_52) (single_N 1 8 53 n_1_8_53))) (append_all (checkN 1 8) 54 1 2 (single_N 1 8 54 n_1_8_54) (append_all (checkN 1 8) 55 1 1 (single_N 1 8 55 n_1_8_55) empty_1_8_56))))))
private theorem k_1_9_10_0 : checkKs 1 9 10 11 8=true := by decide +kernel
private theorem k_1_9_10_8 : checkKs 1 9 10 19 8=true := by decide +kernel
private theorem k_1_9_10_16 : checkKs 1 9 10 27 8=true := by decide +kernel
private theorem k_1_9_10_24 : checkKs 1 9 10 35 8=true := by decide +kernel
private theorem k_1_9_10_32 : checkKs 1 9 10 43 32=true := by decide +kernel
private theorem k_1_9_10_64 : checkKs 1 9 10 75 32=true := by decide +kernel
private theorem k_1_9_10_96 : checkKs 1 9 10 107 32=true := by decide +kernel
private theorem k_1_9_10_128 : checkKs 1 9 10 139 30=true := by decide +kernel
private theorem n_1_9_10 : checkN 1 9 10=true := by
  change checkKs 1 9 10 11 (cap 1 9 10-10)=true
  rw [show cap 1 9 10-10=158 by decide +kernel]
  exact (append_K 1 9 10 11 32 126 (append_K 1 9 10 11 16 16 (append_K 1 9 10 11 8 8 k_1_9_10_0 k_1_9_10_8) (append_K 1 9 10 27 8 8 k_1_9_10_16 k_1_9_10_24)) (append_K 1 9 10 43 64 62 (append_K 1 9 10 43 32 32 k_1_9_10_32 k_1_9_10_64) (append_K 1 9 10 107 32 30 k_1_9_10_96 k_1_9_10_128)))
set_option maxRecDepth 12000 in
private theorem n_1_9_11 : checkN 1 9 11=true := by decide +kernel
private theorem n_1_9_12 : checkN 1 9 12=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_13 : checkN 1 9 13=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_14 : checkN 1 9 14=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_15 : checkN 1 9 15=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_16 : checkN 1 9 16=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_17 : checkN 1 9 17=true := by decide +kernel
private theorem n_1_9_18 : checkN 1 9 18=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_19 : checkN 1 9 19=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_20 : checkN 1 9 20=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_21 : checkN 1 9 21=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_22 : checkN 1 9 22=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_23 : checkN 1 9 23=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_24 : checkN 1 9 24=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_25 : checkN 1 9 25=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_26 : checkN 1 9 26=true := by decide +kernel
private theorem n_1_9_27 : checkN 1 9 27=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_28 : checkN 1 9 28=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_29 : checkN 1 9 29=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_30 : checkN 1 9 30=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_31 : checkN 1 9 31=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_32 : checkN 1 9 32=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_33 : checkN 1 9 33=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_34 : checkN 1 9 34=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_35 : checkN 1 9 35=true := by decide +kernel
private theorem n_1_9_36 : checkN 1 9 36=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_37 : checkN 1 9 37=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_9_38 : checkN 1 9 38=true := by decide +kernel
private theorem n_1_9_39 : checkN 1 9 39=true := by decide +kernel
private theorem n_1_9_40 : checkN 1 9 40=true := by decide +kernel
private theorem n_1_9_41 : checkN 1 9 41=true := by decide +kernel
private theorem n_1_9_42 : checkN 1 9 42=true := by decide +kernel
private theorem n_1_9_43 : checkN 1 9 43=true := by decide +kernel
private theorem n_1_9_44 : checkN 1 9 44=true := by decide +kernel
private theorem n_1_9_45 : checkN 1 9 45=true := by decide +kernel
private theorem n_1_9_46 : checkN 1 9 46=true := by decide +kernel
private theorem n_1_9_47 : checkN 1 9 47=true := by decide +kernel
private theorem n_1_9_48 : checkN 1 9 48=true := by decide +kernel
private theorem n_1_9_49 : checkN 1 9 49=true := by decide +kernel
private theorem n_1_9_50 : checkN 1 9 50=true := by decide +kernel
private theorem n_1_9_51 : checkN 1 9 51=true := by decide +kernel
private theorem n_1_9_52 : checkN 1 9 52=true := by decide +kernel
private theorem n_1_9_53 : checkN 1 9 53=true := by decide +kernel
private theorem n_1_9_54 : checkN 1 9 54=true := by decide +kernel
private theorem n_1_9_55 : checkN 1 9 55=true := by decide +kernel
private theorem n_1_9_56 : checkN 1 9 56=true := by decide +kernel
private theorem n_1_9_57 : checkN 1 9 57=true := by decide +kernel
private theorem n_1_9_58 : checkN 1 9 58=true := by decide +kernel
private theorem n_1_9_59 : checkN 1 9 59=true := by decide +kernel
private theorem n_1_9_60 : checkN 1 9 60=true := by decide +kernel
private theorem n_1_9_61 : checkN 1 9 61=true := by decide +kernel
private theorem n_1_9_62 : checkN 1 9 62=true := by decide +kernel
private theorem empty_1_9_63 : every 63 (checkN 1 9) 22=true := by decide +kernel
theorem certificate_1_9 : checkM 1 9=true := by
  change every 10 (checkN 1 9) (max (2*9) (14*quickPhi 9)-9)=true
  rw [show max (2*9) (14*quickPhi 9)-9=75 by decide +kernel]
  exact (append_all (checkN 1 9) 10 27 48 (append_all (checkN 1 9) 10 13 14 (append_all (checkN 1 9) 10 6 7 (append_all (checkN 1 9) 10 3 3 (append_all (checkN 1 9) 10 1 2 (single_N 1 9 10 n_1_9_10) (append_all (checkN 1 9) 11 1 1 (single_N 1 9 11 n_1_9_11) (single_N 1 9 12 n_1_9_12))) (append_all (checkN 1 9) 13 1 2 (single_N 1 9 13 n_1_9_13) (append_all (checkN 1 9) 14 1 1 (single_N 1 9 14 n_1_9_14) (single_N 1 9 15 n_1_9_15)))) (append_all (checkN 1 9) 16 3 4 (append_all (checkN 1 9) 16 1 2 (single_N 1 9 16 n_1_9_16) (append_all (checkN 1 9) 17 1 1 (single_N 1 9 17 n_1_9_17) (single_N 1 9 18 n_1_9_18))) (append_all (checkN 1 9) 19 2 2 (append_all (checkN 1 9) 19 1 1 (single_N 1 9 19 n_1_9_19) (single_N 1 9 20 n_1_9_20)) (append_all (checkN 1 9) 21 1 1 (single_N 1 9 21 n_1_9_21) (single_N 1 9 22 n_1_9_22))))) (append_all (checkN 1 9) 23 7 7 (append_all (checkN 1 9) 23 3 4 (append_all (checkN 1 9) 23 1 2 (single_N 1 9 23 n_1_9_23) (append_all (checkN 1 9) 24 1 1 (single_N 1 9 24 n_1_9_24) (single_N 1 9 25 n_1_9_25))) (append_all (checkN 1 9) 26 2 2 (append_all (checkN 1 9) 26 1 1 (single_N 1 9 26 n_1_9_26) (single_N 1 9 27 n_1_9_27)) (append_all (checkN 1 9) 28 1 1 (single_N 1 9 28 n_1_9_28) (single_N 1 9 29 n_1_9_29)))) (append_all (checkN 1 9) 30 3 4 (append_all (checkN 1 9) 30 1 2 (single_N 1 9 30 n_1_9_30) (append_all (checkN 1 9) 31 1 1 (single_N 1 9 31 n_1_9_31) (single_N 1 9 32 n_1_9_32))) (append_all (checkN 1 9) 33 2 2 (append_all (checkN 1 9) 33 1 1 (single_N 1 9 33 n_1_9_33) (single_N 1 9 34 n_1_9_34)) (append_all (checkN 1 9) 35 1 1 (single_N 1 9 35 n_1_9_35) (single_N 1 9 36 n_1_9_36)))))) (append_all (checkN 1 9) 37 13 35 (append_all (checkN 1 9) 37 6 7 (append_all (checkN 1 9) 37 3 3 (append_all (checkN 1 9) 37 1 2 (single_N 1 9 37 n_1_9_37) (append_all (checkN 1 9) 38 1 1 (single_N 1 9 38 n_1_9_38) (single_N 1 9 39 n_1_9_39))) (append_all (checkN 1 9) 40 1 2 (single_N 1 9 40 n_1_9_40) (append_all (checkN 1 9) 41 1 1 (single_N 1 9 41 n_1_9_41) (single_N 1 9 42 n_1_9_42)))) (append_all (checkN 1 9) 43 3 4 (append_all (checkN 1 9) 43 1 2 (single_N 1 9 43 n_1_9_43) (append_all (checkN 1 9) 44 1 1 (single_N 1 9 44 n_1_9_44) (single_N 1 9 45 n_1_9_45))) (append_all (checkN 1 9) 46 2 2 (append_all (checkN 1 9) 46 1 1 (single_N 1 9 46 n_1_9_46) (single_N 1 9 47 n_1_9_47)) (append_all (checkN 1 9) 48 1 1 (single_N 1 9 48 n_1_9_48) (single_N 1 9 49 n_1_9_49))))) (append_all (checkN 1 9) 50 7 28 (append_all (checkN 1 9) 50 3 4 (append_all (checkN 1 9) 50 1 2 (single_N 1 9 50 n_1_9_50) (append_all (checkN 1 9) 51 1 1 (single_N 1 9 51 n_1_9_51) (single_N 1 9 52 n_1_9_52))) (append_all (checkN 1 9) 53 2 2 (append_all (checkN 1 9) 53 1 1 (single_N 1 9 53 n_1_9_53) (single_N 1 9 54 n_1_9_54)) (append_all (checkN 1 9) 55 1 1 (single_N 1 9 55 n_1_9_55) (single_N 1 9 56 n_1_9_56)))) (append_all (checkN 1 9) 57 3 25 (append_all (checkN 1 9) 57 1 2 (single_N 1 9 57 n_1_9_57) (append_all (checkN 1 9) 58 1 1 (single_N 1 9 58 n_1_9_58) (single_N 1 9 59 n_1_9_59))) (append_all (checkN 1 9) 60 2 23 (append_all (checkN 1 9) 60 1 1 (single_N 1 9 60 n_1_9_60) (single_N 1 9 61 n_1_9_61)) (append_all (checkN 1 9) 62 1 22 (single_N 1 9 62 n_1_9_62) empty_1_9_63))))))
set_option maxRecDepth 12000 in
private theorem n_1_10_11 : checkN 1 10 11=true := by decide +kernel
private theorem n_1_10_12 : checkN 1 10 12=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_10_13 : checkN 1 10 13=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_10_14 : checkN 1 10 14=true := by decide +kernel
private theorem n_1_10_15 : checkN 1 10 15=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_10_16 : checkN 1 10 16=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_10_17 : checkN 1 10 17=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_10_18 : checkN 1 10 18=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_10_19 : checkN 1 10 19=true := by decide +kernel
private theorem n_1_10_20 : checkN 1 10 20=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_10_21 : checkN 1 10 21=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_10_22 : checkN 1 10 22=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_10_23 : checkN 1 10 23=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_10_24 : checkN 1 10 24=true := by decide +kernel
private theorem n_1_10_25 : checkN 1 10 25=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_10_26 : checkN 1 10 26=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_10_27 : checkN 1 10 27=true := by decide +kernel
private theorem n_1_10_28 : checkN 1 10 28=true := by decide +kernel
private theorem n_1_10_29 : checkN 1 10 29=true := by decide +kernel
private theorem n_1_10_30 : checkN 1 10 30=true := by decide +kernel
private theorem n_1_10_31 : checkN 1 10 31=true := by decide +kernel
private theorem n_1_10_32 : checkN 1 10 32=true := by decide +kernel
private theorem n_1_10_33 : checkN 1 10 33=true := by decide +kernel
private theorem n_1_10_34 : checkN 1 10 34=true := by decide +kernel
private theorem n_1_10_35 : checkN 1 10 35=true := by decide +kernel
private theorem n_1_10_36 : checkN 1 10 36=true := by decide +kernel
private theorem n_1_10_37 : checkN 1 10 37=true := by decide +kernel
private theorem n_1_10_38 : checkN 1 10 38=true := by decide +kernel
private theorem n_1_10_39 : checkN 1 10 39=true := by decide +kernel
private theorem n_1_10_40 : checkN 1 10 40=true := by decide +kernel
private theorem n_1_10_41 : checkN 1 10 41=true := by decide +kernel
private theorem n_1_10_42 : checkN 1 10 42=true := by decide +kernel
private theorem n_1_10_43 : checkN 1 10 43=true := by decide +kernel
private theorem n_1_10_44 : checkN 1 10 44=true := by decide +kernel
private theorem n_1_10_45 : checkN 1 10 45=true := by decide +kernel
private theorem n_1_10_46 : checkN 1 10 46=true := by decide +kernel
private theorem empty_1_10_47 : every 47 (checkN 1 10) 10=true := by decide +kernel
theorem certificate_1_10 : checkM 1 10=true := by
  change every 11 (checkN 1 10) (max (2*10) (14*quickPhi 10)-10)=true
  rw [show max (2*10) (14*quickPhi 10)-10=46 by decide +kernel]
  exact (append_all (checkN 1 10) 11 18 28 (append_all (checkN 1 10) 11 9 9 (append_all (checkN 1 10) 11 4 5 (append_all (checkN 1 10) 11 2 2 (append_all (checkN 1 10) 11 1 1 (single_N 1 10 11 n_1_10_11) (single_N 1 10 12 n_1_10_12)) (append_all (checkN 1 10) 13 1 1 (single_N 1 10 13 n_1_10_13) (single_N 1 10 14 n_1_10_14))) (append_all (checkN 1 10) 15 2 3 (append_all (checkN 1 10) 15 1 1 (single_N 1 10 15 n_1_10_15) (single_N 1 10 16 n_1_10_16)) (append_all (checkN 1 10) 17 1 2 (single_N 1 10 17 n_1_10_17) (append_all (checkN 1 10) 18 1 1 (single_N 1 10 18 n_1_10_18) (single_N 1 10 19 n_1_10_19))))) (append_all (checkN 1 10) 20 4 5 (append_all (checkN 1 10) 20 2 2 (append_all (checkN 1 10) 20 1 1 (single_N 1 10 20 n_1_10_20) (single_N 1 10 21 n_1_10_21)) (append_all (checkN 1 10) 22 1 1 (single_N 1 10 22 n_1_10_22) (single_N 1 10 23 n_1_10_23))) (append_all (checkN 1 10) 24 2 3 (append_all (checkN 1 10) 24 1 1 (single_N 1 10 24 n_1_10_24) (single_N 1 10 25 n_1_10_25)) (append_all (checkN 1 10) 26 1 2 (single_N 1 10 26 n_1_10_26) (append_all (checkN 1 10) 27 1 1 (single_N 1 10 27 n_1_10_27) (single_N 1 10 28 n_1_10_28)))))) (append_all (checkN 1 10) 29 9 19 (append_all (checkN 1 10) 29 4 5 (append_all (checkN 1 10) 29 2 2 (append_all (checkN 1 10) 29 1 1 (single_N 1 10 29 n_1_10_29) (single_N 1 10 30 n_1_10_30)) (append_all (checkN 1 10) 31 1 1 (single_N 1 10 31 n_1_10_31) (single_N 1 10 32 n_1_10_32))) (append_all (checkN 1 10) 33 2 3 (append_all (checkN 1 10) 33 1 1 (single_N 1 10 33 n_1_10_33) (single_N 1 10 34 n_1_10_34)) (append_all (checkN 1 10) 35 1 2 (single_N 1 10 35 n_1_10_35) (append_all (checkN 1 10) 36 1 1 (single_N 1 10 36 n_1_10_36) (single_N 1 10 37 n_1_10_37))))) (append_all (checkN 1 10) 38 5 14 (append_all (checkN 1 10) 38 2 3 (append_all (checkN 1 10) 38 1 1 (single_N 1 10 38 n_1_10_38) (single_N 1 10 39 n_1_10_39)) (append_all (checkN 1 10) 40 1 2 (single_N 1 10 40 n_1_10_40) (append_all (checkN 1 10) 41 1 1 (single_N 1 10 41 n_1_10_41) (single_N 1 10 42 n_1_10_42)))) (append_all (checkN 1 10) 43 2 12 (append_all (checkN 1 10) 43 1 1 (single_N 1 10 43 n_1_10_43) (single_N 1 10 44 n_1_10_44)) (append_all (checkN 1 10) 45 1 11 (single_N 1 10 45 n_1_10_45) (append_all (checkN 1 10) 46 1 10 (single_N 1 10 46 n_1_10_46) empty_1_10_47))))))
set_option maxRecDepth 12000 in
private theorem n_1_11_12 : checkN 1 11 12=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_11_13 : checkN 1 11 13=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_11_14 : checkN 1 11 14=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_11_15 : checkN 1 11 15=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_11_16 : checkN 1 11 16=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_11_17 : checkN 1 11 17=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_11_18 : checkN 1 11 18=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_11_19 : checkN 1 11 19=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_11_20 : checkN 1 11 20=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_11_21 : checkN 1 11 21=true := by decide +kernel
private theorem n_1_11_22 : checkN 1 11 22=true := by decide +kernel
private theorem n_1_11_23 : checkN 1 11 23=true := by decide +kernel
private theorem n_1_11_24 : checkN 1 11 24=true := by decide +kernel
private theorem n_1_11_25 : checkN 1 11 25=true := by decide +kernel
private theorem n_1_11_26 : checkN 1 11 26=true := by decide +kernel
private theorem n_1_11_27 : checkN 1 11 27=true := by decide +kernel
private theorem n_1_11_28 : checkN 1 11 28=true := by decide +kernel
private theorem n_1_11_29 : checkN 1 11 29=true := by decide +kernel
private theorem n_1_11_30 : checkN 1 11 30=true := by decide +kernel
private theorem n_1_11_31 : checkN 1 11 31=true := by decide +kernel
private theorem n_1_11_32 : checkN 1 11 32=true := by decide +kernel
private theorem n_1_11_33 : checkN 1 11 33=true := by decide +kernel
private theorem n_1_11_34 : checkN 1 11 34=true := by decide +kernel
private theorem n_1_11_35 : checkN 1 11 35=true := by decide +kernel
private theorem n_1_11_36 : checkN 1 11 36=true := by decide +kernel
private theorem n_1_11_37 : checkN 1 11 37=true := by decide +kernel
private theorem n_1_11_38 : checkN 1 11 38=true := by decide +kernel
private theorem empty_1_11_39 : every 39 (checkN 1 11) 102=true := by decide +kernel
theorem certificate_1_11 : checkM 1 11=true := by
  change every 12 (checkN 1 11) (max (2*11) (14*quickPhi 11)-11)=true
  rw [show max (2*11) (14*quickPhi 11)-11=129 by decide +kernel]
  exact (append_all (checkN 1 11) 12 14 115 (append_all (checkN 1 11) 12 7 7 (append_all (checkN 1 11) 12 3 4 (append_all (checkN 1 11) 12 1 2 (single_N 1 11 12 n_1_11_12) (append_all (checkN 1 11) 13 1 1 (single_N 1 11 13 n_1_11_13) (single_N 1 11 14 n_1_11_14))) (append_all (checkN 1 11) 15 2 2 (append_all (checkN 1 11) 15 1 1 (single_N 1 11 15 n_1_11_15) (single_N 1 11 16 n_1_11_16)) (append_all (checkN 1 11) 17 1 1 (single_N 1 11 17 n_1_11_17) (single_N 1 11 18 n_1_11_18)))) (append_all (checkN 1 11) 19 3 4 (append_all (checkN 1 11) 19 1 2 (single_N 1 11 19 n_1_11_19) (append_all (checkN 1 11) 20 1 1 (single_N 1 11 20 n_1_11_20) (single_N 1 11 21 n_1_11_21))) (append_all (checkN 1 11) 22 2 2 (append_all (checkN 1 11) 22 1 1 (single_N 1 11 22 n_1_11_22) (single_N 1 11 23 n_1_11_23)) (append_all (checkN 1 11) 24 1 1 (single_N 1 11 24 n_1_11_24) (single_N 1 11 25 n_1_11_25))))) (append_all (checkN 1 11) 26 7 108 (append_all (checkN 1 11) 26 3 4 (append_all (checkN 1 11) 26 1 2 (single_N 1 11 26 n_1_11_26) (append_all (checkN 1 11) 27 1 1 (single_N 1 11 27 n_1_11_27) (single_N 1 11 28 n_1_11_28))) (append_all (checkN 1 11) 29 2 2 (append_all (checkN 1 11) 29 1 1 (single_N 1 11 29 n_1_11_29) (single_N 1 11 30 n_1_11_30)) (append_all (checkN 1 11) 31 1 1 (single_N 1 11 31 n_1_11_31) (single_N 1 11 32 n_1_11_32)))) (append_all (checkN 1 11) 33 3 105 (append_all (checkN 1 11) 33 1 2 (single_N 1 11 33 n_1_11_33) (append_all (checkN 1 11) 34 1 1 (single_N 1 11 34 n_1_11_34) (single_N 1 11 35 n_1_11_35))) (append_all (checkN 1 11) 36 2 103 (append_all (checkN 1 11) 36 1 1 (single_N 1 11 36 n_1_11_36) (single_N 1 11 37 n_1_11_37)) (append_all (checkN 1 11) 38 1 102 (single_N 1 11 38 n_1_11_38) empty_1_11_39)))))
set_option maxRecDepth 12000 in
private theorem n_1_12_13 : checkN 1 12 13=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_12_14 : checkN 1 12 14=true := by decide +kernel
private theorem n_1_12_15 : checkN 1 12 15=true := by decide +kernel
private theorem n_1_12_16 : checkN 1 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_12_17 : checkN 1 12 17=true := by decide +kernel
private theorem n_1_12_18 : checkN 1 12 18=true := by decide +kernel
private theorem n_1_12_19 : checkN 1 12 19=true := by decide +kernel
private theorem n_1_12_20 : checkN 1 12 20=true := by decide +kernel
private theorem n_1_12_21 : checkN 1 12 21=true := by decide +kernel
private theorem n_1_12_22 : checkN 1 12 22=true := by decide +kernel
private theorem n_1_12_23 : checkN 1 12 23=true := by decide +kernel
private theorem n_1_12_24 : checkN 1 12 24=true := by decide +kernel
private theorem n_1_12_25 : checkN 1 12 25=true := by decide +kernel
private theorem n_1_12_26 : checkN 1 12 26=true := by decide +kernel
private theorem n_1_12_27 : checkN 1 12 27=true := by decide +kernel
private theorem n_1_12_28 : checkN 1 12 28=true := by decide +kernel
private theorem n_1_12_29 : checkN 1 12 29=true := by decide +kernel
private theorem n_1_12_30 : checkN 1 12 30=true := by decide +kernel
private theorem n_1_12_31 : checkN 1 12 31=true := by decide +kernel
private theorem n_1_12_32 : checkN 1 12 32=true := by decide +kernel
private theorem n_1_12_33 : checkN 1 12 33=true := by decide +kernel
private theorem empty_1_12_34 : every 34 (checkN 1 12) 23=true := by decide +kernel
theorem certificate_1_12 : checkM 1 12=true := by
  change every 13 (checkN 1 12) (max (2*12) (14*quickPhi 12)-12)=true
  rw [show max (2*12) (14*quickPhi 12)-12=44 by decide +kernel]
  exact (append_all (checkN 1 12) 13 11 33 (append_all (checkN 1 12) 13 5 6 (append_all (checkN 1 12) 13 2 3 (append_all (checkN 1 12) 13 1 1 (single_N 1 12 13 n_1_12_13) (single_N 1 12 14 n_1_12_14)) (append_all (checkN 1 12) 15 1 2 (single_N 1 12 15 n_1_12_15) (append_all (checkN 1 12) 16 1 1 (single_N 1 12 16 n_1_12_16) (single_N 1 12 17 n_1_12_17)))) (append_all (checkN 1 12) 18 3 3 (append_all (checkN 1 12) 18 1 2 (single_N 1 12 18 n_1_12_18) (append_all (checkN 1 12) 19 1 1 (single_N 1 12 19 n_1_12_19) (single_N 1 12 20 n_1_12_20))) (append_all (checkN 1 12) 21 1 2 (single_N 1 12 21 n_1_12_21) (append_all (checkN 1 12) 22 1 1 (single_N 1 12 22 n_1_12_22) (single_N 1 12 23 n_1_12_23))))) (append_all (checkN 1 12) 24 5 28 (append_all (checkN 1 12) 24 2 3 (append_all (checkN 1 12) 24 1 1 (single_N 1 12 24 n_1_12_24) (single_N 1 12 25 n_1_12_25)) (append_all (checkN 1 12) 26 1 2 (single_N 1 12 26 n_1_12_26) (append_all (checkN 1 12) 27 1 1 (single_N 1 12 27 n_1_12_27) (single_N 1 12 28 n_1_12_28)))) (append_all (checkN 1 12) 29 3 25 (append_all (checkN 1 12) 29 1 2 (single_N 1 12 29 n_1_12_29) (append_all (checkN 1 12) 30 1 1 (single_N 1 12 30 n_1_12_30) (single_N 1 12 31 n_1_12_31))) (append_all (checkN 1 12) 32 1 24 (single_N 1 12 32 n_1_12_32) (append_all (checkN 1 12) 33 1 23 (single_N 1 12 33 n_1_12_33) empty_1_12_34)))))
set_option maxRecDepth 12000 in
private theorem n_1_13_14 : checkN 1 13 14=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_13_15 : checkN 1 13 15=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_1_13_16 : checkN 1 13 16=true := by decide +kernel
private theorem n_1_13_17 : checkN 1 13 17=true := by decide +kernel
private theorem n_1_13_18 : checkN 1 13 18=true := by decide +kernel
private theorem n_1_13_19 : checkN 1 13 19=true := by decide +kernel
private theorem n_1_13_20 : checkN 1 13 20=true := by decide +kernel
private theorem n_1_13_21 : checkN 1 13 21=true := by decide +kernel
private theorem n_1_13_22 : checkN 1 13 22=true := by decide +kernel
private theorem n_1_13_23 : checkN 1 13 23=true := by decide +kernel
private theorem n_1_13_24 : checkN 1 13 24=true := by decide +kernel
private theorem n_1_13_25 : checkN 1 13 25=true := by decide +kernel
private theorem n_1_13_26 : checkN 1 13 26=true := by decide +kernel
private theorem n_1_13_27 : checkN 1 13 27=true := by decide +kernel
private theorem n_1_13_28 : checkN 1 13 28=true := by decide +kernel
private theorem n_1_13_29 : checkN 1 13 29=true := by decide +kernel
private theorem empty_1_13_30 : every 30 (checkN 1 13) 139=true := by decide +kernel
theorem certificate_1_13 : checkM 1 13=true := by
  change every 14 (checkN 1 13) (max (2*13) (14*quickPhi 13)-13)=true
  rw [show max (2*13) (14*quickPhi 13)-13=155 by decide +kernel]
  exact (append_all (checkN 1 13) 14 8 147 (append_all (checkN 1 13) 14 4 4 (append_all (checkN 1 13) 14 2 2 (append_all (checkN 1 13) 14 1 1 (single_N 1 13 14 n_1_13_14) (single_N 1 13 15 n_1_13_15)) (append_all (checkN 1 13) 16 1 1 (single_N 1 13 16 n_1_13_16) (single_N 1 13 17 n_1_13_17))) (append_all (checkN 1 13) 18 2 2 (append_all (checkN 1 13) 18 1 1 (single_N 1 13 18 n_1_13_18) (single_N 1 13 19 n_1_13_19)) (append_all (checkN 1 13) 20 1 1 (single_N 1 13 20 n_1_13_20) (single_N 1 13 21 n_1_13_21)))) (append_all (checkN 1 13) 22 4 143 (append_all (checkN 1 13) 22 2 2 (append_all (checkN 1 13) 22 1 1 (single_N 1 13 22 n_1_13_22) (single_N 1 13 23 n_1_13_23)) (append_all (checkN 1 13) 24 1 1 (single_N 1 13 24 n_1_13_24) (single_N 1 13 25 n_1_13_25))) (append_all (checkN 1 13) 26 2 141 (append_all (checkN 1 13) 26 1 1 (single_N 1 13 26 n_1_13_26) (single_N 1 13 27 n_1_13_27)) (append_all (checkN 1 13) 28 1 140 (single_N 1 13 28 n_1_13_28) (append_all (checkN 1 13) 29 1 139 (single_N 1 13 29 n_1_13_29) empty_1_13_30)))))
set_option maxRecDepth 12000 in
private theorem n_1_14_15 : checkN 1 14 15=true := by decide +kernel
private theorem n_1_14_16 : checkN 1 14 16=true := by decide +kernel
private theorem n_1_14_17 : checkN 1 14 17=true := by decide +kernel
private theorem n_1_14_18 : checkN 1 14 18=true := by decide +kernel
private theorem n_1_14_19 : checkN 1 14 19=true := by decide +kernel
private theorem n_1_14_20 : checkN 1 14 20=true := by decide +kernel
private theorem n_1_14_21 : checkN 1 14 21=true := by decide +kernel
private theorem n_1_14_22 : checkN 1 14 22=true := by decide +kernel
private theorem n_1_14_23 : checkN 1 14 23=true := by decide +kernel
private theorem n_1_14_24 : checkN 1 14 24=true := by decide +kernel
private theorem n_1_14_25 : checkN 1 14 25=true := by decide +kernel
private theorem n_1_14_26 : checkN 1 14 26=true := by decide +kernel
private theorem n_1_14_27 : checkN 1 14 27=true := by decide +kernel
private theorem empty_1_14_28 : every 28 (checkN 1 14) 57=true := by decide +kernel
theorem certificate_1_14 : checkM 1 14=true := by
  change every 15 (checkN 1 14) (max (2*14) (14*quickPhi 14)-14)=true
  rw [show max (2*14) (14*quickPhi 14)-14=70 by decide +kernel]
  exact (append_all (checkN 1 14) 15 7 63 (append_all (checkN 1 14) 15 3 4 (append_all (checkN 1 14) 15 1 2 (single_N 1 14 15 n_1_14_15) (append_all (checkN 1 14) 16 1 1 (single_N 1 14 16 n_1_14_16) (single_N 1 14 17 n_1_14_17))) (append_all (checkN 1 14) 18 2 2 (append_all (checkN 1 14) 18 1 1 (single_N 1 14 18 n_1_14_18) (single_N 1 14 19 n_1_14_19)) (append_all (checkN 1 14) 20 1 1 (single_N 1 14 20 n_1_14_20) (single_N 1 14 21 n_1_14_21)))) (append_all (checkN 1 14) 22 3 60 (append_all (checkN 1 14) 22 1 2 (single_N 1 14 22 n_1_14_22) (append_all (checkN 1 14) 23 1 1 (single_N 1 14 23 n_1_14_23) (single_N 1 14 24 n_1_14_24))) (append_all (checkN 1 14) 25 2 58 (append_all (checkN 1 14) 25 1 1 (single_N 1 14 25 n_1_14_25) (single_N 1 14 26 n_1_14_26)) (append_all (checkN 1 14) 27 1 57 (single_N 1 14 27 n_1_14_27) empty_1_14_28))))
private theorem n_1_15_16 : checkN 1 15 16=true := by decide +kernel
private theorem n_1_15_17 : checkN 1 15 17=true := by decide +kernel
private theorem n_1_15_18 : checkN 1 15 18=true := by decide +kernel
private theorem n_1_15_19 : checkN 1 15 19=true := by decide +kernel
private theorem n_1_15_20 : checkN 1 15 20=true := by decide +kernel
private theorem n_1_15_21 : checkN 1 15 21=true := by decide +kernel
private theorem n_1_15_22 : checkN 1 15 22=true := by decide +kernel
private theorem n_1_15_23 : checkN 1 15 23=true := by decide +kernel
private theorem n_1_15_24 : checkN 1 15 24=true := by decide +kernel
private theorem n_1_15_25 : checkN 1 15 25=true := by decide +kernel
private theorem empty_1_15_26 : every 26 (checkN 1 15) 87=true := by decide +kernel
theorem certificate_1_15 : checkM 1 15=true := by
  change every 16 (checkN 1 15) (max (2*15) (14*quickPhi 15)-15)=true
  rw [show max (2*15) (14*quickPhi 15)-15=97 by decide +kernel]
  exact (append_all (checkN 1 15) 16 5 92 (append_all (checkN 1 15) 16 2 3 (append_all (checkN 1 15) 16 1 1 (single_N 1 15 16 n_1_15_16) (single_N 1 15 17 n_1_15_17)) (append_all (checkN 1 15) 18 1 2 (single_N 1 15 18 n_1_15_18) (append_all (checkN 1 15) 19 1 1 (single_N 1 15 19 n_1_15_19) (single_N 1 15 20 n_1_15_20)))) (append_all (checkN 1 15) 21 3 89 (append_all (checkN 1 15) 21 1 2 (single_N 1 15 21 n_1_15_21) (append_all (checkN 1 15) 22 1 1 (single_N 1 15 22 n_1_15_22) (single_N 1 15 23 n_1_15_23))) (append_all (checkN 1 15) 24 1 88 (single_N 1 15 24 n_1_15_24) (append_all (checkN 1 15) 25 1 87 (single_N 1 15 25 n_1_15_25) empty_1_15_26))))
private theorem n_1_16_17 : checkN 1 16 17=true := by decide +kernel
private theorem n_1_16_18 : checkN 1 16 18=true := by decide +kernel
private theorem n_1_16_19 : checkN 1 16 19=true := by decide +kernel
private theorem n_1_16_20 : checkN 1 16 20=true := by decide +kernel
private theorem n_1_16_21 : checkN 1 16 21=true := by decide +kernel
private theorem n_1_16_22 : checkN 1 16 22=true := by decide +kernel
private theorem n_1_16_23 : checkN 1 16 23=true := by decide +kernel
private theorem n_1_16_24 : checkN 1 16 24=true := by decide +kernel
private theorem empty_1_16_25 : every 25 (checkN 1 16) 88=true := by decide +kernel
theorem certificate_1_16 : checkM 1 16=true := by
  change every 17 (checkN 1 16) (max (2*16) (14*quickPhi 16)-16)=true
  rw [show max (2*16) (14*quickPhi 16)-16=96 by decide +kernel]
  exact (append_all (checkN 1 16) 17 4 92 (append_all (checkN 1 16) 17 2 2 (append_all (checkN 1 16) 17 1 1 (single_N 1 16 17 n_1_16_17) (single_N 1 16 18 n_1_16_18)) (append_all (checkN 1 16) 19 1 1 (single_N 1 16 19 n_1_16_19) (single_N 1 16 20 n_1_16_20))) (append_all (checkN 1 16) 21 2 90 (append_all (checkN 1 16) 21 1 1 (single_N 1 16 21 n_1_16_21) (single_N 1 16 22 n_1_16_22)) (append_all (checkN 1 16) 23 1 89 (single_N 1 16 23 n_1_16_23) (append_all (checkN 1 16) 24 1 88 (single_N 1 16 24 n_1_16_24) empty_1_16_25))))
private theorem n_1_17_18 : checkN 1 17 18=true := by decide +kernel
private theorem n_1_17_19 : checkN 1 17 19=true := by decide +kernel
private theorem n_1_17_20 : checkN 1 17 20=true := by decide +kernel
private theorem n_1_17_21 : checkN 1 17 21=true := by decide +kernel
private theorem n_1_17_22 : checkN 1 17 22=true := by decide +kernel
private theorem n_1_17_23 : checkN 1 17 23=true := by decide +kernel
private theorem empty_1_17_24 : every 24 (checkN 1 17) 201=true := by decide +kernel
theorem certificate_1_17 : checkM 1 17=true := by
  change every 18 (checkN 1 17) (max (2*17) (14*quickPhi 17)-17)=true
  rw [show max (2*17) (14*quickPhi 17)-17=207 by decide +kernel]
  exact (append_all (checkN 1 17) 18 3 204 (append_all (checkN 1 17) 18 1 2 (single_N 1 17 18 n_1_17_18) (append_all (checkN 1 17) 19 1 1 (single_N 1 17 19 n_1_17_19) (single_N 1 17 20 n_1_17_20))) (append_all (checkN 1 17) 21 2 202 (append_all (checkN 1 17) 21 1 1 (single_N 1 17 21 n_1_17_21) (single_N 1 17 22 n_1_17_22)) (append_all (checkN 1 17) 23 1 201 (single_N 1 17 23 n_1_17_23) empty_1_17_24)))
private theorem n_1_18_19 : checkN 1 18 19=true := by decide +kernel
private theorem n_1_18_20 : checkN 1 18 20=true := by decide +kernel
private theorem n_1_18_21 : checkN 1 18 21=true := by decide +kernel
private theorem n_1_18_22 : checkN 1 18 22=true := by decide +kernel
private theorem empty_1_18_23 : every 23 (checkN 1 18) 62=true := by decide +kernel
theorem certificate_1_18 : checkM 1 18=true := by
  change every 19 (checkN 1 18) (max (2*18) (14*quickPhi 18)-18)=true
  rw [show max (2*18) (14*quickPhi 18)-18=66 by decide +kernel]
  exact (append_all (checkN 1 18) 19 2 64 (append_all (checkN 1 18) 19 1 1 (single_N 1 18 19 n_1_18_19) (single_N 1 18 20 n_1_18_20)) (append_all (checkN 1 18) 21 1 63 (single_N 1 18 21 n_1_18_21) (append_all (checkN 1 18) 22 1 62 (single_N 1 18 22 n_1_18_22) empty_1_18_23)))
private theorem n_1_19_20 : checkN 1 19 20=true := by decide +kernel
private theorem n_1_19_21 : checkN 1 19 21=true := by decide +kernel
private theorem empty_1_19_22 : every 22 (checkN 1 19) 231=true := by decide +kernel
theorem certificate_1_19 : checkM 1 19=true := by
  change every 20 (checkN 1 19) (max (2*19) (14*quickPhi 19)-19)=true
  rw [show max (2*19) (14*quickPhi 19)-19=233 by decide +kernel]
  exact (append_all (checkN 1 19) 20 1 232 (single_N 1 19 20 n_1_19_20) (append_all (checkN 1 19) 21 1 231 (single_N 1 19 21 n_1_19_21) empty_1_19_22))
private theorem n_1_20_21 : checkN 1 20 21=true := by decide +kernel
private theorem empty_1_20_22 : every 22 (checkN 1 20) 91=true := by decide +kernel
theorem certificate_1_20 : checkM 1 20=true := by
  change every 21 (checkN 1 20) (max (2*20) (14*quickPhi 20)-20)=true
  rw [show max (2*20) (14*quickPhi 20)-20=92 by decide +kernel]
  exact (append_all (checkN 1 20) 21 1 91 (single_N 1 20 21 n_1_20_21) empty_1_20_22)
private theorem n_2_3_4 : checkN 2 3 4=true := by decide +kernel
private theorem n_2_3_5 : checkN 2 3 5=true := by decide +kernel
private theorem n_2_3_6 : checkN 2 3 6=true := by decide +kernel
private theorem n_2_3_7 : checkN 2 3 7=true := by decide +kernel
private theorem n_2_3_8 : checkN 2 3 8=true := by decide +kernel
private theorem n_2_3_9 : checkN 2 3 9=true := by decide +kernel
private theorem k_2_3_10_0 : checkKs 2 3 10 11 8=true := by decide +kernel
private theorem k_2_3_10_8 : checkKs 2 3 10 19 8=true := by decide +kernel
private theorem k_2_3_10_16 : checkKs 2 3 10 27 8=true := by decide +kernel
private theorem k_2_3_10_24 : checkKs 2 3 10 35 8=true := by decide +kernel
private theorem k_2_3_10_32 : checkKs 2 3 10 43 32=true := by decide +kernel
private theorem k_2_3_10_64 : checkKs 2 3 10 75 32=true := by decide +kernel
private theorem k_2_3_10_96 : checkKs 2 3 10 107 6=true := by decide +kernel
private theorem n_2_3_10 : checkN 2 3 10=true := by
  change checkKs 2 3 10 11 (cap 2 3 10-10)=true
  rw [show cap 2 3 10-10=102 by decide +kernel]
  exact (append_K 2 3 10 11 24 78 (append_K 2 3 10 11 8 16 k_2_3_10_0 (append_K 2 3 10 19 8 8 k_2_3_10_8 k_2_3_10_16)) (append_K 2 3 10 35 40 38 (append_K 2 3 10 35 8 32 k_2_3_10_24 k_2_3_10_32) (append_K 2 3 10 75 32 6 k_2_3_10_64 k_2_3_10_96)))
set_option maxRecDepth 12000 in
private theorem n_2_3_11 : checkN 2 3 11=true := by decide +kernel
private theorem n_2_3_12 : checkN 2 3 12=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_3_13 : checkN 2 3 13=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_3_14 : checkN 2 3 14=true := by decide +kernel
private theorem n_2_3_15 : checkN 2 3 15=true := by decide +kernel
private theorem n_2_3_16 : checkN 2 3 16=true := by decide +kernel
private theorem n_2_3_17 : checkN 2 3 17=true := by decide +kernel
private theorem n_2_3_18 : checkN 2 3 18=true := by decide +kernel
private theorem n_2_3_19 : checkN 2 3 19=true := by decide +kernel
private theorem n_2_3_20 : checkN 2 3 20=true := by decide +kernel
private theorem n_2_3_21 : checkN 2 3 21=true := by decide +kernel
private theorem n_2_3_22 : checkN 2 3 22=true := by decide +kernel
private theorem n_2_3_23 : checkN 2 3 23=true := by decide +kernel
private theorem n_2_3_24 : checkN 2 3 24=true := by decide +kernel
private theorem n_2_3_25 : checkN 2 3 25=true := by decide +kernel
private theorem n_2_3_26 : checkN 2 3 26=true := by decide +kernel
private theorem n_2_3_27 : checkN 2 3 27=true := by decide +kernel
private theorem empty_2_3_28 : every 28 (checkN 2 3) 1=true := by decide +kernel
theorem certificate_2_3 : checkM 2 3=true := by
  change every 4 (checkN 2 3) (max (2*3) (14*quickPhi 3)-3)=true
  rw [show max (2*3) (14*quickPhi 3)-3=25 by decide +kernel]
  exact (append_all (checkN 2 3) 4 12 13 (append_all (checkN 2 3) 4 6 6 (append_all (checkN 2 3) 4 3 3 (append_all (checkN 2 3) 4 1 2 (single_N 2 3 4 n_2_3_4) (append_all (checkN 2 3) 5 1 1 (single_N 2 3 5 n_2_3_5) (single_N 2 3 6 n_2_3_6))) (append_all (checkN 2 3) 7 1 2 (single_N 2 3 7 n_2_3_7) (append_all (checkN 2 3) 8 1 1 (single_N 2 3 8 n_2_3_8) (single_N 2 3 9 n_2_3_9)))) (append_all (checkN 2 3) 10 3 3 (append_all (checkN 2 3) 10 1 2 (single_N 2 3 10 n_2_3_10) (append_all (checkN 2 3) 11 1 1 (single_N 2 3 11 n_2_3_11) (single_N 2 3 12 n_2_3_12))) (append_all (checkN 2 3) 13 1 2 (single_N 2 3 13 n_2_3_13) (append_all (checkN 2 3) 14 1 1 (single_N 2 3 14 n_2_3_14) (single_N 2 3 15 n_2_3_15))))) (append_all (checkN 2 3) 16 6 7 (append_all (checkN 2 3) 16 3 3 (append_all (checkN 2 3) 16 1 2 (single_N 2 3 16 n_2_3_16) (append_all (checkN 2 3) 17 1 1 (single_N 2 3 17 n_2_3_17) (single_N 2 3 18 n_2_3_18))) (append_all (checkN 2 3) 19 1 2 (single_N 2 3 19 n_2_3_19) (append_all (checkN 2 3) 20 1 1 (single_N 2 3 20 n_2_3_20) (single_N 2 3 21 n_2_3_21)))) (append_all (checkN 2 3) 22 3 4 (append_all (checkN 2 3) 22 1 2 (single_N 2 3 22 n_2_3_22) (append_all (checkN 2 3) 23 1 1 (single_N 2 3 23 n_2_3_23) (single_N 2 3 24 n_2_3_24))) (append_all (checkN 2 3) 25 2 2 (append_all (checkN 2 3) 25 1 1 (single_N 2 3 25 n_2_3_25) (single_N 2 3 26 n_2_3_26)) (append_all (checkN 2 3) 27 1 1 (single_N 2 3 27 n_2_3_27) empty_2_3_28)))))
private theorem k_2_4_5_0 : checkKs 2 4 5 6 8=true := by decide +kernel
private theorem k_2_4_5_8 : checkKs 2 4 5 14 8=true := by decide +kernel
private theorem k_2_4_5_16 : checkKs 2 4 5 22 8=true := by decide +kernel
private theorem k_2_4_5_24 : checkKs 2 4 5 30 8=true := by decide +kernel
private theorem k_2_4_5_32 : checkKs 2 4 5 38 32=true := by decide +kernel
private theorem k_2_4_5_64 : checkKs 2 4 5 70 32=true := by decide +kernel
private theorem k_2_4_5_96 : checkKs 2 4 5 102 11=true := by decide +kernel
private theorem n_2_4_5 : checkN 2 4 5=true := by
  change checkKs 2 4 5 6 (cap 2 4 5-5)=true
  rw [show cap 2 4 5-5=107 by decide +kernel]
  exact (append_K 2 4 5 6 24 83 (append_K 2 4 5 6 8 16 k_2_4_5_0 (append_K 2 4 5 14 8 8 k_2_4_5_8 k_2_4_5_16)) (append_K 2 4 5 30 40 43 (append_K 2 4 5 30 8 32 k_2_4_5_24 k_2_4_5_32) (append_K 2 4 5 70 32 11 k_2_4_5_64 k_2_4_5_96)))
private theorem n_2_4_6 : checkN 2 4 6=true := by decide +kernel
private theorem k_2_4_7_0 : checkKs 2 4 7 8 8=true := by decide +kernel
private theorem k_2_4_7_8 : checkKs 2 4 7 16 8=true := by decide +kernel
private theorem k_2_4_7_16 : checkKs 2 4 7 24 8=true := by decide +kernel
private theorem k_2_4_7_24 : checkKs 2 4 7 32 8=true := by decide +kernel
private theorem k_2_4_7_32 : checkKs 2 4 7 40 32=true := by decide +kernel
private theorem k_2_4_7_64 : checkKs 2 4 7 72 32=true := by decide +kernel
private theorem k_2_4_7_96 : checkKs 2 4 7 104 32=true := by decide +kernel
private theorem k_2_4_7_128 : checkKs 2 4 7 136 32=true := by decide +kernel
private theorem k_2_4_7_160 : checkKs 2 4 7 168 1=true := by decide +kernel
private theorem n_2_4_7 : checkN 2 4 7=true := by
  change checkKs 2 4 7 8 (cap 2 4 7-7)=true
  rw [show cap 2 4 7-7=161 by decide +kernel]
  exact (append_K 2 4 7 8 32 129 (append_K 2 4 7 8 16 16 (append_K 2 4 7 8 8 8 k_2_4_7_0 k_2_4_7_8) (append_K 2 4 7 24 8 8 k_2_4_7_16 k_2_4_7_24)) (append_K 2 4 7 40 64 65 (append_K 2 4 7 40 32 32 k_2_4_7_32 k_2_4_7_64) (append_K 2 4 7 104 32 33 k_2_4_7_96 (append_K 2 4 7 136 32 1 k_2_4_7_128 k_2_4_7_160))))
private theorem n_2_4_8 : checkN 2 4 8=true := by decide +kernel
private theorem k_2_4_9_0 : checkKs 2 4 9 10 8=true := by decide +kernel
private theorem k_2_4_9_8 : checkKs 2 4 9 18 8=true := by decide +kernel
private theorem k_2_4_9_16 : checkKs 2 4 9 26 8=true := by decide +kernel
private theorem k_2_4_9_24 : checkKs 2 4 9 34 8=true := by decide +kernel
private theorem k_2_4_9_32 : checkKs 2 4 9 42 32=true := by decide +kernel
private theorem k_2_4_9_64 : checkKs 2 4 9 74 32=true := by decide +kernel
private theorem k_2_4_9_96 : checkKs 2 4 9 106 32=true := by decide +kernel
private theorem k_2_4_9_128 : checkKs 2 4 9 138 31=true := by decide +kernel
private theorem n_2_4_9 : checkN 2 4 9=true := by
  change checkKs 2 4 9 10 (cap 2 4 9-9)=true
  rw [show cap 2 4 9-9=159 by decide +kernel]
  exact (append_K 2 4 9 10 32 127 (append_K 2 4 9 10 16 16 (append_K 2 4 9 10 8 8 k_2_4_9_0 k_2_4_9_8) (append_K 2 4 9 26 8 8 k_2_4_9_16 k_2_4_9_24)) (append_K 2 4 9 42 64 63 (append_K 2 4 9 42 32 32 k_2_4_9_32 k_2_4_9_64) (append_K 2 4 9 106 32 31 k_2_4_9_96 k_2_4_9_128)))
private theorem n_2_4_10 : checkN 2 4 10=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_4_11 : checkN 2 4 11=true := by decide +kernel
private theorem n_2_4_12 : checkN 2 4 12=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_4_13 : checkN 2 4 13=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_4_14 : checkN 2 4 14=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_4_15 : checkN 2 4 15=true := by decide +kernel
private theorem n_2_4_16 : checkN 2 4 16=true := by decide +kernel
private theorem n_2_4_17 : checkN 2 4 17=true := by decide +kernel
private theorem n_2_4_18 : checkN 2 4 18=true := by decide +kernel
private theorem n_2_4_19 : checkN 2 4 19=true := by decide +kernel
private theorem n_2_4_20 : checkN 2 4 20=true := by decide +kernel
private theorem n_2_4_21 : checkN 2 4 21=true := by decide +kernel
private theorem n_2_4_22 : checkN 2 4 22=true := by decide +kernel
private theorem n_2_4_23 : checkN 2 4 23=true := by decide +kernel
private theorem n_2_4_24 : checkN 2 4 24=true := by decide +kernel
private theorem n_2_4_25 : checkN 2 4 25=true := by decide +kernel
private theorem n_2_4_26 : checkN 2 4 26=true := by decide +kernel
private theorem n_2_4_27 : checkN 2 4 27=true := by decide +kernel
private theorem empty_2_4_28 : every 28 (checkN 2 4) 1=true := by decide +kernel
theorem certificate_2_4 : checkM 2 4=true := by
  change every 5 (checkN 2 4) (max (2*4) (14*quickPhi 4)-4)=true
  rw [show max (2*4) (14*quickPhi 4)-4=24 by decide +kernel]
  exact (append_all (checkN 2 4) 5 12 12 (append_all (checkN 2 4) 5 6 6 (append_all (checkN 2 4) 5 3 3 (append_all (checkN 2 4) 5 1 2 (single_N 2 4 5 n_2_4_5) (append_all (checkN 2 4) 6 1 1 (single_N 2 4 6 n_2_4_6) (single_N 2 4 7 n_2_4_7))) (append_all (checkN 2 4) 8 1 2 (single_N 2 4 8 n_2_4_8) (append_all (checkN 2 4) 9 1 1 (single_N 2 4 9 n_2_4_9) (single_N 2 4 10 n_2_4_10)))) (append_all (checkN 2 4) 11 3 3 (append_all (checkN 2 4) 11 1 2 (single_N 2 4 11 n_2_4_11) (append_all (checkN 2 4) 12 1 1 (single_N 2 4 12 n_2_4_12) (single_N 2 4 13 n_2_4_13))) (append_all (checkN 2 4) 14 1 2 (single_N 2 4 14 n_2_4_14) (append_all (checkN 2 4) 15 1 1 (single_N 2 4 15 n_2_4_15) (single_N 2 4 16 n_2_4_16))))) (append_all (checkN 2 4) 17 6 6 (append_all (checkN 2 4) 17 3 3 (append_all (checkN 2 4) 17 1 2 (single_N 2 4 17 n_2_4_17) (append_all (checkN 2 4) 18 1 1 (single_N 2 4 18 n_2_4_18) (single_N 2 4 19 n_2_4_19))) (append_all (checkN 2 4) 20 1 2 (single_N 2 4 20 n_2_4_20) (append_all (checkN 2 4) 21 1 1 (single_N 2 4 21 n_2_4_21) (single_N 2 4 22 n_2_4_22)))) (append_all (checkN 2 4) 23 3 3 (append_all (checkN 2 4) 23 1 2 (single_N 2 4 23 n_2_4_23) (append_all (checkN 2 4) 24 1 1 (single_N 2 4 24 n_2_4_24) (single_N 2 4 25 n_2_4_25))) (append_all (checkN 2 4) 26 1 2 (single_N 2 4 26 n_2_4_26) (append_all (checkN 2 4) 27 1 1 (single_N 2 4 27 n_2_4_27) empty_2_4_28)))))
private theorem k_2_5_6_0 : checkKs 2 5 6 7 8=true := by decide +kernel
private theorem k_2_5_6_8 : checkKs 2 5 6 15 8=true := by decide +kernel
private theorem k_2_5_6_16 : checkKs 2 5 6 23 8=true := by decide +kernel
private theorem k_2_5_6_24 : checkKs 2 5 6 31 8=true := by decide +kernel
private theorem k_2_5_6_32 : checkKs 2 5 6 39 32=true := by decide +kernel
private theorem k_2_5_6_64 : checkKs 2 5 6 71 32=true := by decide +kernel
private theorem k_2_5_6_96 : checkKs 2 5 6 103 10=true := by decide +kernel
private theorem n_2_5_6 : checkN 2 5 6=true := by
  change checkKs 2 5 6 7 (cap 2 5 6-6)=true
  rw [show cap 2 5 6-6=106 by decide +kernel]
  exact (append_K 2 5 6 7 24 82 (append_K 2 5 6 7 8 16 k_2_5_6_0 (append_K 2 5 6 15 8 8 k_2_5_6_8 k_2_5_6_16)) (append_K 2 5 6 31 40 42 (append_K 2 5 6 31 8 32 k_2_5_6_24 k_2_5_6_32) (append_K 2 5 6 71 32 10 k_2_5_6_64 k_2_5_6_96)))
private theorem k_2_5_7_0 : checkKs 2 5 7 8 8=true := by decide +kernel
private theorem k_2_5_7_8 : checkKs 2 5 7 16 8=true := by decide +kernel
private theorem k_2_5_7_16 : checkKs 2 5 7 24 8=true := by decide +kernel
private theorem k_2_5_7_24 : checkKs 2 5 7 32 8=true := by decide +kernel
private theorem k_2_5_7_32 : checkKs 2 5 7 40 32=true := by decide +kernel
private theorem k_2_5_7_64 : checkKs 2 5 7 72 32=true := by decide +kernel
private theorem k_2_5_7_96 : checkKs 2 5 7 104 32=true := by decide +kernel
private theorem k_2_5_7_128 : checkKs 2 5 7 136 32=true := by decide +kernel
private theorem k_2_5_7_160 : checkKs 2 5 7 168 1=true := by decide +kernel
private theorem n_2_5_7 : checkN 2 5 7=true := by
  change checkKs 2 5 7 8 (cap 2 5 7-7)=true
  rw [show cap 2 5 7-7=161 by decide +kernel]
  exact (append_K 2 5 7 8 32 129 (append_K 2 5 7 8 16 16 (append_K 2 5 7 8 8 8 k_2_5_7_0 k_2_5_7_8) (append_K 2 5 7 24 8 8 k_2_5_7_16 k_2_5_7_24)) (append_K 2 5 7 40 64 65 (append_K 2 5 7 40 32 32 k_2_5_7_32 k_2_5_7_64) (append_K 2 5 7 104 32 33 k_2_5_7_96 (append_K 2 5 7 136 32 1 k_2_5_7_128 k_2_5_7_160))))
private theorem k_2_5_8_0 : checkKs 2 5 8 9 8=true := by decide +kernel
private theorem k_2_5_8_8 : checkKs 2 5 8 17 8=true := by decide +kernel
private theorem k_2_5_8_16 : checkKs 2 5 8 25 8=true := by decide +kernel
private theorem k_2_5_8_24 : checkKs 2 5 8 33 8=true := by decide +kernel
private theorem k_2_5_8_32 : checkKs 2 5 8 41 32=true := by decide +kernel
private theorem k_2_5_8_64 : checkKs 2 5 8 73 32=true := by decide +kernel
private theorem k_2_5_8_96 : checkKs 2 5 8 105 32=true := by decide +kernel
private theorem k_2_5_8_128 : checkKs 2 5 8 137 32=true := by decide +kernel
private theorem k_2_5_8_160 : checkKs 2 5 8 169 32=true := by decide +kernel
private theorem k_2_5_8_192 : checkKs 2 5 8 201 24=true := by decide +kernel
private theorem n_2_5_8 : checkN 2 5 8=true := by
  change checkKs 2 5 8 9 (cap 2 5 8-8)=true
  rw [show cap 2 5 8-8=216 by decide +kernel]
  exact (append_K 2 5 8 9 64 152 (append_K 2 5 8 9 16 48 (append_K 2 5 8 9 8 8 k_2_5_8_0 k_2_5_8_8) (append_K 2 5 8 25 8 40 k_2_5_8_16 (append_K 2 5 8 33 8 32 k_2_5_8_24 k_2_5_8_32))) (append_K 2 5 8 73 64 88 (append_K 2 5 8 73 32 32 k_2_5_8_64 k_2_5_8_96) (append_K 2 5 8 137 32 56 k_2_5_8_128 (append_K 2 5 8 169 32 24 k_2_5_8_160 k_2_5_8_192))))
private theorem k_2_5_9_0 : checkKs 2 5 9 10 8=true := by decide +kernel
private theorem k_2_5_9_8 : checkKs 2 5 9 18 8=true := by decide +kernel
private theorem k_2_5_9_16 : checkKs 2 5 9 26 8=true := by decide +kernel
private theorem k_2_5_9_24 : checkKs 2 5 9 34 8=true := by decide +kernel
private theorem k_2_5_9_32 : checkKs 2 5 9 42 32=true := by decide +kernel
private theorem k_2_5_9_64 : checkKs 2 5 9 74 32=true := by decide +kernel
private theorem k_2_5_9_96 : checkKs 2 5 9 106 32=true := by decide +kernel
private theorem k_2_5_9_128 : checkKs 2 5 9 138 31=true := by decide +kernel
private theorem n_2_5_9 : checkN 2 5 9=true := by
  change checkKs 2 5 9 10 (cap 2 5 9-9)=true
  rw [show cap 2 5 9-9=159 by decide +kernel]
  exact (append_K 2 5 9 10 32 127 (append_K 2 5 9 10 16 16 (append_K 2 5 9 10 8 8 k_2_5_9_0 k_2_5_9_8) (append_K 2 5 9 26 8 8 k_2_5_9_16 k_2_5_9_24)) (append_K 2 5 9 42 64 63 (append_K 2 5 9 42 32 32 k_2_5_9_32 k_2_5_9_64) (append_K 2 5 9 106 32 31 k_2_5_9_96 k_2_5_9_128)))
private theorem n_2_5_10 : checkN 2 5 10=true := by decide +kernel
private theorem k_2_5_11_0 : checkKs 2 5 11 12 8=true := by decide +kernel
private theorem k_2_5_11_8 : checkKs 2 5 11 20 8=true := by decide +kernel
private theorem k_2_5_11_16 : checkKs 2 5 11 28 8=true := by decide +kernel
private theorem k_2_5_11_24 : checkKs 2 5 11 36 8=true := by decide +kernel
private theorem k_2_5_11_32 : checkKs 2 5 11 44 32=true := by decide +kernel
private theorem k_2_5_11_64 : checkKs 2 5 11 76 32=true := by decide +kernel
private theorem k_2_5_11_96 : checkKs 2 5 11 108 32=true := by decide +kernel
private theorem k_2_5_11_128 : checkKs 2 5 11 140 32=true := by decide +kernel
private theorem k_2_5_11_160 : checkKs 2 5 11 172 32=true := by decide +kernel
private theorem k_2_5_11_192 : checkKs 2 5 11 204 32=true := by decide +kernel
private theorem k_2_5_11_224 : checkKs 2 5 11 236 32=true := by decide +kernel
private theorem k_2_5_11_256 : checkKs 2 5 11 268 13=true := by decide +kernel
private theorem n_2_5_11 : checkN 2 5 11=true := by
  change checkKs 2 5 11 12 (cap 2 5 11-11)=true
  rw [show cap 2 5 11-11=269 by decide +kernel]
  exact (append_K 2 5 11 12 96 173 (append_K 2 5 11 12 24 72 (append_K 2 5 11 12 8 16 k_2_5_11_0 (append_K 2 5 11 20 8 8 k_2_5_11_8 k_2_5_11_16)) (append_K 2 5 11 36 8 64 k_2_5_11_24 (append_K 2 5 11 44 32 32 k_2_5_11_32 k_2_5_11_64))) (append_K 2 5 11 108 96 77 (append_K 2 5 11 108 32 64 k_2_5_11_96 (append_K 2 5 11 140 32 32 k_2_5_11_128 k_2_5_11_160)) (append_K 2 5 11 204 32 45 k_2_5_11_192 (append_K 2 5 11 236 32 13 k_2_5_11_224 k_2_5_11_256))))
private theorem k_2_5_12_0 : checkKs 2 5 12 13 8=true := by decide +kernel
private theorem k_2_5_12_8 : checkKs 2 5 12 21 8=true := by decide +kernel
private theorem k_2_5_12_16 : checkKs 2 5 12 29 8=true := by decide +kernel
private theorem k_2_5_12_24 : checkKs 2 5 12 37 8=true := by decide +kernel
private theorem k_2_5_12_32 : checkKs 2 5 12 45 32=true := by decide +kernel
private theorem k_2_5_12_64 : checkKs 2 5 12 77 32=true := by decide +kernel
private theorem k_2_5_12_96 : checkKs 2 5 12 109 32=true := by decide +kernel
private theorem k_2_5_12_128 : checkKs 2 5 12 141 32=true := by decide +kernel
private theorem k_2_5_12_160 : checkKs 2 5 12 173 32=true := by decide +kernel
private theorem k_2_5_12_192 : checkKs 2 5 12 205 20=true := by decide +kernel
private theorem n_2_5_12 : checkN 2 5 12=true := by
  change checkKs 2 5 12 13 (cap 2 5 12-12)=true
  rw [show cap 2 5 12-12=212 by decide +kernel]
  exact (append_K 2 5 12 13 64 148 (append_K 2 5 12 13 16 48 (append_K 2 5 12 13 8 8 k_2_5_12_0 k_2_5_12_8) (append_K 2 5 12 29 8 40 k_2_5_12_16 (append_K 2 5 12 37 8 32 k_2_5_12_24 k_2_5_12_32))) (append_K 2 5 12 77 64 84 (append_K 2 5 12 77 32 32 k_2_5_12_64 k_2_5_12_96) (append_K 2 5 12 141 32 52 k_2_5_12_128 (append_K 2 5 12 173 32 20 k_2_5_12_160 k_2_5_12_192))))
set_option maxRecDepth 12000 in
private theorem n_2_5_13 : checkN 2 5 13=true := by decide +kernel
private theorem k_2_5_14_0 : checkKs 2 5 14 15 8=true := by decide +kernel
private theorem k_2_5_14_8 : checkKs 2 5 14 23 8=true := by decide +kernel
private theorem k_2_5_14_16 : checkKs 2 5 14 31 8=true := by decide +kernel
private theorem k_2_5_14_24 : checkKs 2 5 14 39 8=true := by decide +kernel
private theorem k_2_5_14_32 : checkKs 2 5 14 47 32=true := by decide +kernel
private theorem k_2_5_14_64 : checkKs 2 5 14 79 32=true := by decide +kernel
private theorem k_2_5_14_96 : checkKs 2 5 14 111 32=true := by decide +kernel
private theorem k_2_5_14_128 : checkKs 2 5 14 143 32=true := by decide +kernel
private theorem k_2_5_14_160 : checkKs 2 5 14 175 32=true := by decide +kernel
private theorem k_2_5_14_192 : checkKs 2 5 14 207 32=true := by decide +kernel
private theorem k_2_5_14_224 : checkKs 2 5 14 239 32=true := by decide +kernel
private theorem k_2_5_14_256 : checkKs 2 5 14 271 32=true := by decide +kernel
private theorem k_2_5_14_288 : checkKs 2 5 14 303 32=true := by decide +kernel
private theorem k_2_5_14_320 : checkKs 2 5 14 335 2=true := by decide +kernel
private theorem n_2_5_14 : checkN 2 5 14=true := by
  change checkKs 2 5 14 15 (cap 2 5 14-14)=true
  rw [show cap 2 5 14-14=322 by decide +kernel]
  exact (append_K 2 5 14 15 128 194 (append_K 2 5 14 15 24 104 (append_K 2 5 14 15 8 16 k_2_5_14_0 (append_K 2 5 14 23 8 8 k_2_5_14_8 k_2_5_14_16)) (append_K 2 5 14 39 40 64 (append_K 2 5 14 39 8 32 k_2_5_14_24 k_2_5_14_32) (append_K 2 5 14 79 32 32 k_2_5_14_64 k_2_5_14_96))) (append_K 2 5 14 143 96 98 (append_K 2 5 14 143 32 64 k_2_5_14_128 (append_K 2 5 14 175 32 32 k_2_5_14_160 k_2_5_14_192)) (append_K 2 5 14 239 64 34 (append_K 2 5 14 239 32 32 k_2_5_14_224 k_2_5_14_256) (append_K 2 5 14 303 32 2 k_2_5_14_288 k_2_5_14_320))))
private theorem n_2_5_15 : checkN 2 5 15=true := by decide +kernel
private theorem k_2_5_16_0 : checkKs 2 5 16 17 8=true := by decide +kernel
private theorem k_2_5_16_8 : checkKs 2 5 16 25 8=true := by decide +kernel
private theorem k_2_5_16_16 : checkKs 2 5 16 33 8=true := by decide +kernel
private theorem k_2_5_16_24 : checkKs 2 5 16 41 8=true := by decide +kernel
private theorem k_2_5_16_32 : checkKs 2 5 16 49 32=true := by decide +kernel
private theorem k_2_5_16_64 : checkKs 2 5 16 81 32=true := by decide +kernel
private theorem k_2_5_16_96 : checkKs 2 5 16 113 32=true := by decide +kernel
private theorem k_2_5_16_128 : checkKs 2 5 16 145 32=true := by decide +kernel
private theorem k_2_5_16_160 : checkKs 2 5 16 177 32=true := by decide +kernel
private theorem k_2_5_16_192 : checkKs 2 5 16 209 32=true := by decide +kernel
private theorem k_2_5_16_224 : checkKs 2 5 16 241 32=true := by decide +kernel
private theorem k_2_5_16_256 : checkKs 2 5 16 273 32=true := by decide +kernel
private theorem k_2_5_16_288 : checkKs 2 5 16 305 32=true := by decide +kernel
private theorem k_2_5_16_320 : checkKs 2 5 16 337 32=true := by decide +kernel
private theorem k_2_5_16_352 : checkKs 2 5 16 369 32=true := by decide +kernel
private theorem k_2_5_16_384 : checkKs 2 5 16 401 32=true := by decide +kernel
private theorem k_2_5_16_416 : checkKs 2 5 16 433 16=true := by decide +kernel
private theorem n_2_5_16 : checkN 2 5 16=true := by
  change checkKs 2 5 16 17 (cap 2 5 16-16)=true
  rw [show cap 2 5 16-16=432 by decide +kernel]
  exact (append_K 2 5 16 17 160 272 (append_K 2 5 16 17 32 128 (append_K 2 5 16 17 16 16 (append_K 2 5 16 17 8 8 k_2_5_16_0 k_2_5_16_8) (append_K 2 5 16 33 8 8 k_2_5_16_16 k_2_5_16_24)) (append_K 2 5 16 49 64 64 (append_K 2 5 16 49 32 32 k_2_5_16_32 k_2_5_16_64) (append_K 2 5 16 113 32 32 k_2_5_16_96 k_2_5_16_128))) (append_K 2 5 16 177 128 144 (append_K 2 5 16 177 64 64 (append_K 2 5 16 177 32 32 k_2_5_16_160 k_2_5_16_192) (append_K 2 5 16 241 32 32 k_2_5_16_224 k_2_5_16_256)) (append_K 2 5 16 305 64 80 (append_K 2 5 16 305 32 32 k_2_5_16_288 k_2_5_16_320) (append_K 2 5 16 369 32 48 k_2_5_16_352 (append_K 2 5 16 401 32 16 k_2_5_16_384 k_2_5_16_416)))))
set_option maxRecDepth 12000 in
private theorem n_2_5_17 : checkN 2 5 17=true := by decide +kernel
private theorem k_2_5_18_0 : checkKs 2 5 18 19 8=true := by decide +kernel
private theorem k_2_5_18_8 : checkKs 2 5 18 27 8=true := by decide +kernel
private theorem k_2_5_18_16 : checkKs 2 5 18 35 8=true := by decide +kernel
private theorem k_2_5_18_24 : checkKs 2 5 18 43 8=true := by decide +kernel
private theorem k_2_5_18_32 : checkKs 2 5 18 51 32=true := by decide +kernel
private theorem k_2_5_18_64 : checkKs 2 5 18 83 32=true := by decide +kernel
private theorem k_2_5_18_96 : checkKs 2 5 18 115 32=true := by decide +kernel
private theorem k_2_5_18_128 : checkKs 2 5 18 147 32=true := by decide +kernel
private theorem k_2_5_18_160 : checkKs 2 5 18 179 32=true := by decide +kernel
private theorem k_2_5_18_192 : checkKs 2 5 18 211 32=true := by decide +kernel
private theorem k_2_5_18_224 : checkKs 2 5 18 243 32=true := by decide +kernel
private theorem k_2_5_18_256 : checkKs 2 5 18 275 32=true := by decide +kernel
private theorem k_2_5_18_288 : checkKs 2 5 18 307 30=true := by decide +kernel
private theorem n_2_5_18 : checkN 2 5 18=true := by
  change checkKs 2 5 18 19 (cap 2 5 18-18)=true
  rw [show cap 2 5 18-18=318 by decide +kernel]
  exact (append_K 2 5 18 19 96 222 (append_K 2 5 18 19 24 72 (append_K 2 5 18 19 8 16 k_2_5_18_0 (append_K 2 5 18 27 8 8 k_2_5_18_8 k_2_5_18_16)) (append_K 2 5 18 43 8 64 k_2_5_18_24 (append_K 2 5 18 51 32 32 k_2_5_18_32 k_2_5_18_64))) (append_K 2 5 18 115 96 126 (append_K 2 5 18 115 32 64 k_2_5_18_96 (append_K 2 5 18 147 32 32 k_2_5_18_128 k_2_5_18_160)) (append_K 2 5 18 211 64 62 (append_K 2 5 18 211 32 32 k_2_5_18_192 k_2_5_18_224) (append_K 2 5 18 275 32 30 k_2_5_18_256 k_2_5_18_288))))
private theorem k_2_5_19_0 : checkKs 2 5 19 20 8=true := by decide +kernel
private theorem k_2_5_19_8 : checkKs 2 5 19 28 8=true := by decide +kernel
private theorem k_2_5_19_16 : checkKs 2 5 19 36 8=true := by decide +kernel
private theorem k_2_5_19_24 : checkKs 2 5 19 44 8=true := by decide +kernel
private theorem k_2_5_19_32 : checkKs 2 5 19 52 32=true := by decide +kernel
private theorem k_2_5_19_64 : checkKs 2 5 19 84 32=true := by decide +kernel
private theorem k_2_5_19_96 : checkKs 2 5 19 116 32=true := by decide +kernel
private theorem k_2_5_19_128 : checkKs 2 5 19 148 32=true := by decide +kernel
private theorem k_2_5_19_160 : checkKs 2 5 19 180 32=true := by decide +kernel
private theorem k_2_5_19_192 : checkKs 2 5 19 212 32=true := by decide +kernel
private theorem k_2_5_19_224 : checkKs 2 5 19 244 32=true := by decide +kernel
private theorem k_2_5_19_256 : checkKs 2 5 19 276 32=true := by decide +kernel
private theorem k_2_5_19_288 : checkKs 2 5 19 308 32=true := by decide +kernel
private theorem k_2_5_19_320 : checkKs 2 5 19 340 32=true := by decide +kernel
private theorem k_2_5_19_352 : checkKs 2 5 19 372 32=true := by decide +kernel
private theorem k_2_5_19_384 : checkKs 2 5 19 404 32=true := by decide +kernel
private theorem k_2_5_19_416 : checkKs 2 5 19 436 32=true := by decide +kernel
private theorem k_2_5_19_448 : checkKs 2 5 19 468 32=true := by decide +kernel
private theorem k_2_5_19_480 : checkKs 2 5 19 500 5=true := by decide +kernel
private theorem n_2_5_19 : checkN 2 5 19=true := by
  change checkKs 2 5 19 20 (cap 2 5 19-19)=true
  rw [show cap 2 5 19-19=485 by decide +kernel]
  exact (append_K 2 5 19 20 192 293 (append_K 2 5 19 20 32 160 (append_K 2 5 19 20 16 16 (append_K 2 5 19 20 8 8 k_2_5_19_0 k_2_5_19_8) (append_K 2 5 19 36 8 8 k_2_5_19_16 k_2_5_19_24)) (append_K 2 5 19 52 64 96 (append_K 2 5 19 52 32 32 k_2_5_19_32 k_2_5_19_64) (append_K 2 5 19 116 32 64 k_2_5_19_96 (append_K 2 5 19 148 32 32 k_2_5_19_128 k_2_5_19_160)))) (append_K 2 5 19 212 160 133 (append_K 2 5 19 212 64 96 (append_K 2 5 19 212 32 32 k_2_5_19_192 k_2_5_19_224) (append_K 2 5 19 276 32 64 k_2_5_19_256 (append_K 2 5 19 308 32 32 k_2_5_19_288 k_2_5_19_320))) (append_K 2 5 19 372 64 69 (append_K 2 5 19 372 32 32 k_2_5_19_352 k_2_5_19_384) (append_K 2 5 19 436 32 37 k_2_5_19_416 (append_K 2 5 19 468 32 5 k_2_5_19_448 k_2_5_19_480)))))
private theorem n_2_5_20 : checkN 2 5 20=true := by decide +kernel
private theorem k_2_5_21_0 : checkKs 2 5 21 22 8=true := by decide +kernel
private theorem k_2_5_21_8 : checkKs 2 5 21 30 8=true := by decide +kernel
private theorem k_2_5_21_16 : checkKs 2 5 21 38 8=true := by decide +kernel
private theorem k_2_5_21_24 : checkKs 2 5 21 46 8=true := by decide +kernel
private theorem k_2_5_21_32 : checkKs 2 5 21 54 32=true := by decide +kernel
private theorem k_2_5_21_64 : checkKs 2 5 21 86 32=true := by decide +kernel
private theorem k_2_5_21_96 : checkKs 2 5 21 118 32=true := by decide +kernel
private theorem k_2_5_21_128 : checkKs 2 5 21 150 32=true := by decide +kernel
private theorem k_2_5_21_160 : checkKs 2 5 21 182 32=true := by decide +kernel
private theorem k_2_5_21_192 : checkKs 2 5 21 214 32=true := by decide +kernel
private theorem k_2_5_21_224 : checkKs 2 5 21 246 32=true := by decide +kernel
private theorem k_2_5_21_256 : checkKs 2 5 21 278 32=true := by decide +kernel
private theorem k_2_5_21_288 : checkKs 2 5 21 310 27=true := by decide +kernel
private theorem n_2_5_21 : checkN 2 5 21=true := by
  change checkKs 2 5 21 22 (cap 2 5 21-21)=true
  rw [show cap 2 5 21-21=315 by decide +kernel]
  exact (append_K 2 5 21 22 96 219 (append_K 2 5 21 22 24 72 (append_K 2 5 21 22 8 16 k_2_5_21_0 (append_K 2 5 21 30 8 8 k_2_5_21_8 k_2_5_21_16)) (append_K 2 5 21 46 8 64 k_2_5_21_24 (append_K 2 5 21 54 32 32 k_2_5_21_32 k_2_5_21_64))) (append_K 2 5 21 118 96 123 (append_K 2 5 21 118 32 64 k_2_5_21_96 (append_K 2 5 21 150 32 32 k_2_5_21_128 k_2_5_21_160)) (append_K 2 5 21 214 64 59 (append_K 2 5 21 214 32 32 k_2_5_21_192 k_2_5_21_224) (append_K 2 5 21 278 32 27 k_2_5_21_256 k_2_5_21_288))))
private theorem k_2_5_22_0 : checkKs 2 5 22 23 8=true := by decide +kernel
private theorem k_2_5_22_8 : checkKs 2 5 22 31 8=true := by decide +kernel
private theorem k_2_5_22_16 : checkKs 2 5 22 39 8=true := by decide +kernel
private theorem k_2_5_22_24 : checkKs 2 5 22 47 8=true := by decide +kernel
private theorem k_2_5_22_32 : checkKs 2 5 22 55 32=true := by decide +kernel
private theorem k_2_5_22_64 : checkKs 2 5 22 87 32=true := by decide +kernel
private theorem k_2_5_22_96 : checkKs 2 5 22 119 32=true := by decide +kernel
private theorem k_2_5_22_128 : checkKs 2 5 22 151 32=true := by decide +kernel
private theorem k_2_5_22_160 : checkKs 2 5 22 183 32=true := by decide +kernel
private theorem k_2_5_22_192 : checkKs 2 5 22 215 32=true := by decide +kernel
private theorem k_2_5_22_224 : checkKs 2 5 22 247 32=true := by decide +kernel
private theorem k_2_5_22_256 : checkKs 2 5 22 279 32=true := by decide +kernel
private theorem k_2_5_22_288 : checkKs 2 5 22 311 32=true := by decide +kernel
private theorem k_2_5_22_320 : checkKs 2 5 22 343 32=true := by decide +kernel
private theorem k_2_5_22_352 : checkKs 2 5 22 375 32=true := by decide +kernel
private theorem k_2_5_22_384 : checkKs 2 5 22 407 32=true := by decide +kernel
private theorem k_2_5_22_416 : checkKs 2 5 22 439 32=true := by decide +kernel
private theorem k_2_5_22_448 : checkKs 2 5 22 471 32=true := by decide +kernel
private theorem k_2_5_22_480 : checkKs 2 5 22 503 32=true := by decide +kernel
private theorem k_2_5_22_512 : checkKs 2 5 22 535 26=true := by decide +kernel
private theorem n_2_5_22 : checkN 2 5 22=true := by
  change checkKs 2 5 22 23 (cap 2 5 22-22)=true
  rw [show cap 2 5 22-22=538 by decide +kernel]
  exact (append_K 2 5 22 23 224 314 (append_K 2 5 22 23 64 160 (append_K 2 5 22 23 16 48 (append_K 2 5 22 23 8 8 k_2_5_22_0 k_2_5_22_8) (append_K 2 5 22 39 8 40 k_2_5_22_16 (append_K 2 5 22 47 8 32 k_2_5_22_24 k_2_5_22_32))) (append_K 2 5 22 87 64 96 (append_K 2 5 22 87 32 32 k_2_5_22_64 k_2_5_22_96) (append_K 2 5 22 151 32 64 k_2_5_22_128 (append_K 2 5 22 183 32 32 k_2_5_22_160 k_2_5_22_192)))) (append_K 2 5 22 247 160 154 (append_K 2 5 22 247 64 96 (append_K 2 5 22 247 32 32 k_2_5_22_224 k_2_5_22_256) (append_K 2 5 22 311 32 64 k_2_5_22_288 (append_K 2 5 22 343 32 32 k_2_5_22_320 k_2_5_22_352))) (append_K 2 5 22 407 64 90 (append_K 2 5 22 407 32 32 k_2_5_22_384 k_2_5_22_416) (append_K 2 5 22 471 32 58 k_2_5_22_448 (append_K 2 5 22 503 32 26 k_2_5_22_480 k_2_5_22_512)))))
set_option maxRecDepth 12000 in
private theorem n_2_5_23 : checkN 2 5 23=true := by decide +kernel
private theorem k_2_5_24_0 : checkKs 2 5 24 25 8=true := by decide +kernel
private theorem k_2_5_24_8 : checkKs 2 5 24 33 8=true := by decide +kernel
private theorem k_2_5_24_16 : checkKs 2 5 24 41 8=true := by decide +kernel
private theorem k_2_5_24_24 : checkKs 2 5 24 49 8=true := by decide +kernel
private theorem k_2_5_24_32 : checkKs 2 5 24 57 32=true := by decide +kernel
private theorem k_2_5_24_64 : checkKs 2 5 24 89 32=true := by decide +kernel
private theorem k_2_5_24_96 : checkKs 2 5 24 121 32=true := by decide +kernel
private theorem k_2_5_24_128 : checkKs 2 5 24 153 32=true := by decide +kernel
private theorem k_2_5_24_160 : checkKs 2 5 24 185 32=true := by decide +kernel
private theorem k_2_5_24_192 : checkKs 2 5 24 217 32=true := by decide +kernel
private theorem k_2_5_24_224 : checkKs 2 5 24 249 32=true := by decide +kernel
private theorem k_2_5_24_256 : checkKs 2 5 24 281 32=true := by decide +kernel
private theorem k_2_5_24_288 : checkKs 2 5 24 313 32=true := by decide +kernel
private theorem k_2_5_24_320 : checkKs 2 5 24 345 32=true := by decide +kernel
private theorem k_2_5_24_352 : checkKs 2 5 24 377 32=true := by decide +kernel
private theorem k_2_5_24_384 : checkKs 2 5 24 409 32=true := by decide +kernel
private theorem k_2_5_24_416 : checkKs 2 5 24 441 8=true := by decide +kernel
private theorem n_2_5_24 : checkN 2 5 24=true := by
  change checkKs 2 5 24 25 (cap 2 5 24-24)=true
  rw [show cap 2 5 24-24=424 by decide +kernel]
  exact (append_K 2 5 24 25 160 264 (append_K 2 5 24 25 32 128 (append_K 2 5 24 25 16 16 (append_K 2 5 24 25 8 8 k_2_5_24_0 k_2_5_24_8) (append_K 2 5 24 41 8 8 k_2_5_24_16 k_2_5_24_24)) (append_K 2 5 24 57 64 64 (append_K 2 5 24 57 32 32 k_2_5_24_32 k_2_5_24_64) (append_K 2 5 24 121 32 32 k_2_5_24_96 k_2_5_24_128))) (append_K 2 5 24 185 128 136 (append_K 2 5 24 185 64 64 (append_K 2 5 24 185 32 32 k_2_5_24_160 k_2_5_24_192) (append_K 2 5 24 249 32 32 k_2_5_24_224 k_2_5_24_256)) (append_K 2 5 24 313 64 72 (append_K 2 5 24 313 32 32 k_2_5_24_288 k_2_5_24_320) (append_K 2 5 24 377 32 40 k_2_5_24_352 (append_K 2 5 24 409 32 8 k_2_5_24_384 k_2_5_24_416)))))
private theorem n_2_5_25 : checkN 2 5 25=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_5_26 : checkN 2 5 26=true := by decide +kernel
private theorem k_2_5_27_0 : checkKs 2 5 27 28 8=true := by decide +kernel
private theorem k_2_5_27_8 : checkKs 2 5 27 36 8=true := by decide +kernel
private theorem k_2_5_27_16 : checkKs 2 5 27 44 8=true := by decide +kernel
private theorem k_2_5_27_24 : checkKs 2 5 27 52 8=true := by decide +kernel
private theorem k_2_5_27_32 : checkKs 2 5 27 60 32=true := by decide +kernel
private theorem k_2_5_27_64 : checkKs 2 5 27 92 32=true := by decide +kernel
private theorem k_2_5_27_96 : checkKs 2 5 27 124 32=true := by decide +kernel
private theorem k_2_5_27_128 : checkKs 2 5 27 156 32=true := by decide +kernel
private theorem k_2_5_27_160 : checkKs 2 5 27 188 32=true := by decide +kernel
private theorem k_2_5_27_192 : checkKs 2 5 27 220 32=true := by decide +kernel
private theorem k_2_5_27_224 : checkKs 2 5 27 252 32=true := by decide +kernel
private theorem k_2_5_27_256 : checkKs 2 5 27 284 32=true := by decide +kernel
private theorem k_2_5_27_288 : checkKs 2 5 27 316 32=true := by decide +kernel
private theorem k_2_5_27_320 : checkKs 2 5 27 348 32=true := by decide +kernel
private theorem k_2_5_27_352 : checkKs 2 5 27 380 32=true := by decide +kernel
private theorem k_2_5_27_384 : checkKs 2 5 27 412 32=true := by decide +kernel
private theorem k_2_5_27_416 : checkKs 2 5 27 444 32=true := by decide +kernel
private theorem k_2_5_27_448 : checkKs 2 5 27 476 29=true := by decide +kernel
private theorem n_2_5_27 : checkN 2 5 27=true := by
  change checkKs 2 5 27 28 (cap 2 5 27-27)=true
  rw [show cap 2 5 27-27=477 by decide +kernel]
  exact (append_K 2 5 27 28 192 285 (append_K 2 5 27 28 32 160 (append_K 2 5 27 28 16 16 (append_K 2 5 27 28 8 8 k_2_5_27_0 k_2_5_27_8) (append_K 2 5 27 44 8 8 k_2_5_27_16 k_2_5_27_24)) (append_K 2 5 27 60 64 96 (append_K 2 5 27 60 32 32 k_2_5_27_32 k_2_5_27_64) (append_K 2 5 27 124 32 64 k_2_5_27_96 (append_K 2 5 27 156 32 32 k_2_5_27_128 k_2_5_27_160)))) (append_K 2 5 27 220 128 157 (append_K 2 5 27 220 64 64 (append_K 2 5 27 220 32 32 k_2_5_27_192 k_2_5_27_224) (append_K 2 5 27 284 32 32 k_2_5_27_256 k_2_5_27_288)) (append_K 2 5 27 348 64 93 (append_K 2 5 27 348 32 32 k_2_5_27_320 k_2_5_27_352) (append_K 2 5 27 412 32 61 k_2_5_27_384 (append_K 2 5 27 444 32 29 k_2_5_27_416 k_2_5_27_448)))))
set_option maxRecDepth 12000 in
private theorem n_2_5_28 : checkN 2 5 28=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_5_29 : checkN 2 5 29=true := by decide +kernel
private theorem n_2_5_30 : checkN 2 5 30=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_5_31 : checkN 2 5 31=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_5_32 : checkN 2 5 32=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_5_33 : checkN 2 5 33=true := by decide +kernel
private theorem n_2_5_34 : checkN 2 5 34=true := by decide +kernel
private theorem n_2_5_35 : checkN 2 5 35=true := by decide +kernel
private theorem n_2_5_36 : checkN 2 5 36=true := by decide +kernel
private theorem n_2_5_37 : checkN 2 5 37=true := by decide +kernel
private theorem n_2_5_38 : checkN 2 5 38=true := by decide +kernel
private theorem n_2_5_39 : checkN 2 5 39=true := by decide +kernel
private theorem n_2_5_40 : checkN 2 5 40=true := by decide +kernel
private theorem n_2_5_41 : checkN 2 5 41=true := by decide +kernel
private theorem n_2_5_42 : checkN 2 5 42=true := by decide +kernel
private theorem n_2_5_43 : checkN 2 5 43=true := by decide +kernel
private theorem n_2_5_44 : checkN 2 5 44=true := by decide +kernel
private theorem n_2_5_45 : checkN 2 5 45=true := by decide +kernel
private theorem n_2_5_46 : checkN 2 5 46=true := by decide +kernel
private theorem n_2_5_47 : checkN 2 5 47=true := by decide +kernel
private theorem n_2_5_48 : checkN 2 5 48=true := by decide +kernel
private theorem n_2_5_49 : checkN 2 5 49=true := by decide +kernel
private theorem n_2_5_50 : checkN 2 5 50=true := by decide +kernel
private theorem n_2_5_51 : checkN 2 5 51=true := by decide +kernel
private theorem n_2_5_52 : checkN 2 5 52=true := by decide +kernel
private theorem n_2_5_53 : checkN 2 5 53=true := by decide +kernel
private theorem n_2_5_54 : checkN 2 5 54=true := by decide +kernel
private theorem n_2_5_55 : checkN 2 5 55=true := by decide +kernel
private theorem empty_2_5_56 : every 56 (checkN 2 5) 1=true := by decide +kernel
theorem certificate_2_5 : checkM 2 5=true := by
  change every 6 (checkN 2 5) (max (2*5) (14*quickPhi 5)-5)=true
  rw [show max (2*5) (14*quickPhi 5)-5=51 by decide +kernel]
  exact (append_all (checkN 2 5) 6 25 26 (append_all (checkN 2 5) 6 12 13 (append_all (checkN 2 5) 6 6 6 (append_all (checkN 2 5) 6 3 3 (append_all (checkN 2 5) 6 1 2 (single_N 2 5 6 n_2_5_6) (append_all (checkN 2 5) 7 1 1 (single_N 2 5 7 n_2_5_7) (single_N 2 5 8 n_2_5_8))) (append_all (checkN 2 5) 9 1 2 (single_N 2 5 9 n_2_5_9) (append_all (checkN 2 5) 10 1 1 (single_N 2 5 10 n_2_5_10) (single_N 2 5 11 n_2_5_11)))) (append_all (checkN 2 5) 12 3 3 (append_all (checkN 2 5) 12 1 2 (single_N 2 5 12 n_2_5_12) (append_all (checkN 2 5) 13 1 1 (single_N 2 5 13 n_2_5_13) (single_N 2 5 14 n_2_5_14))) (append_all (checkN 2 5) 15 1 2 (single_N 2 5 15 n_2_5_15) (append_all (checkN 2 5) 16 1 1 (single_N 2 5 16 n_2_5_16) (single_N 2 5 17 n_2_5_17))))) (append_all (checkN 2 5) 18 6 7 (append_all (checkN 2 5) 18 3 3 (append_all (checkN 2 5) 18 1 2 (single_N 2 5 18 n_2_5_18) (append_all (checkN 2 5) 19 1 1 (single_N 2 5 19 n_2_5_19) (single_N 2 5 20 n_2_5_20))) (append_all (checkN 2 5) 21 1 2 (single_N 2 5 21 n_2_5_21) (append_all (checkN 2 5) 22 1 1 (single_N 2 5 22 n_2_5_22) (single_N 2 5 23 n_2_5_23)))) (append_all (checkN 2 5) 24 3 4 (append_all (checkN 2 5) 24 1 2 (single_N 2 5 24 n_2_5_24) (append_all (checkN 2 5) 25 1 1 (single_N 2 5 25 n_2_5_25) (single_N 2 5 26 n_2_5_26))) (append_all (checkN 2 5) 27 2 2 (append_all (checkN 2 5) 27 1 1 (single_N 2 5 27 n_2_5_27) (single_N 2 5 28 n_2_5_28)) (append_all (checkN 2 5) 29 1 1 (single_N 2 5 29 n_2_5_29) (single_N 2 5 30 n_2_5_30)))))) (append_all (checkN 2 5) 31 13 13 (append_all (checkN 2 5) 31 6 7 (append_all (checkN 2 5) 31 3 3 (append_all (checkN 2 5) 31 1 2 (single_N 2 5 31 n_2_5_31) (append_all (checkN 2 5) 32 1 1 (single_N 2 5 32 n_2_5_32) (single_N 2 5 33 n_2_5_33))) (append_all (checkN 2 5) 34 1 2 (single_N 2 5 34 n_2_5_34) (append_all (checkN 2 5) 35 1 1 (single_N 2 5 35 n_2_5_35) (single_N 2 5 36 n_2_5_36)))) (append_all (checkN 2 5) 37 3 4 (append_all (checkN 2 5) 37 1 2 (single_N 2 5 37 n_2_5_37) (append_all (checkN 2 5) 38 1 1 (single_N 2 5 38 n_2_5_38) (single_N 2 5 39 n_2_5_39))) (append_all (checkN 2 5) 40 2 2 (append_all (checkN 2 5) 40 1 1 (single_N 2 5 40 n_2_5_40) (single_N 2 5 41 n_2_5_41)) (append_all (checkN 2 5) 42 1 1 (single_N 2 5 42 n_2_5_42) (single_N 2 5 43 n_2_5_43))))) (append_all (checkN 2 5) 44 6 7 (append_all (checkN 2 5) 44 3 3 (append_all (checkN 2 5) 44 1 2 (single_N 2 5 44 n_2_5_44) (append_all (checkN 2 5) 45 1 1 (single_N 2 5 45 n_2_5_45) (single_N 2 5 46 n_2_5_46))) (append_all (checkN 2 5) 47 1 2 (single_N 2 5 47 n_2_5_47) (append_all (checkN 2 5) 48 1 1 (single_N 2 5 48 n_2_5_48) (single_N 2 5 49 n_2_5_49)))) (append_all (checkN 2 5) 50 3 4 (append_all (checkN 2 5) 50 1 2 (single_N 2 5 50 n_2_5_50) (append_all (checkN 2 5) 51 1 1 (single_N 2 5 51 n_2_5_51) (single_N 2 5 52 n_2_5_52))) (append_all (checkN 2 5) 53 2 2 (append_all (checkN 2 5) 53 1 1 (single_N 2 5 53 n_2_5_53) (single_N 2 5 54 n_2_5_54)) (append_all (checkN 2 5) 55 1 1 (single_N 2 5 55 n_2_5_55) empty_2_5_56))))))
private theorem k_2_6_7_0 : checkKs 2 6 7 8 8=true := by decide +kernel
private theorem k_2_6_7_8 : checkKs 2 6 7 16 8=true := by decide +kernel
private theorem k_2_6_7_16 : checkKs 2 6 7 24 8=true := by decide +kernel
private theorem k_2_6_7_24 : checkKs 2 6 7 32 8=true := by decide +kernel
private theorem k_2_6_7_32 : checkKs 2 6 7 40 32=true := by decide +kernel
private theorem k_2_6_7_64 : checkKs 2 6 7 72 32=true := by decide +kernel
private theorem k_2_6_7_96 : checkKs 2 6 7 104 32=true := by decide +kernel
private theorem k_2_6_7_128 : checkKs 2 6 7 136 32=true := by decide +kernel
private theorem k_2_6_7_160 : checkKs 2 6 7 168 1=true := by decide +kernel
private theorem n_2_6_7 : checkN 2 6 7=true := by
  change checkKs 2 6 7 8 (cap 2 6 7-7)=true
  rw [show cap 2 6 7-7=161 by decide +kernel]
  exact (append_K 2 6 7 8 32 129 (append_K 2 6 7 8 16 16 (append_K 2 6 7 8 8 8 k_2_6_7_0 k_2_6_7_8) (append_K 2 6 7 24 8 8 k_2_6_7_16 k_2_6_7_24)) (append_K 2 6 7 40 64 65 (append_K 2 6 7 40 32 32 k_2_6_7_32 k_2_6_7_64) (append_K 2 6 7 104 32 33 k_2_6_7_96 (append_K 2 6 7 136 32 1 k_2_6_7_128 k_2_6_7_160))))
private theorem k_2_6_8_0 : checkKs 2 6 8 9 8=true := by decide +kernel
private theorem k_2_6_8_8 : checkKs 2 6 8 17 8=true := by decide +kernel
private theorem k_2_6_8_16 : checkKs 2 6 8 25 8=true := by decide +kernel
private theorem k_2_6_8_24 : checkKs 2 6 8 33 8=true := by decide +kernel
private theorem k_2_6_8_32 : checkKs 2 6 8 41 32=true := by decide +kernel
private theorem k_2_6_8_64 : checkKs 2 6 8 73 32=true := by decide +kernel
private theorem k_2_6_8_96 : checkKs 2 6 8 105 8=true := by decide +kernel
private theorem n_2_6_8 : checkN 2 6 8=true := by
  change checkKs 2 6 8 9 (cap 2 6 8-8)=true
  rw [show cap 2 6 8-8=104 by decide +kernel]
  exact (append_K 2 6 8 9 24 80 (append_K 2 6 8 9 8 16 k_2_6_8_0 (append_K 2 6 8 17 8 8 k_2_6_8_8 k_2_6_8_16)) (append_K 2 6 8 33 40 40 (append_K 2 6 8 33 8 32 k_2_6_8_24 k_2_6_8_32) (append_K 2 6 8 73 32 8 k_2_6_8_64 k_2_6_8_96)))
private theorem k_2_6_9_0 : checkKs 2 6 9 10 8=true := by decide +kernel
private theorem k_2_6_9_8 : checkKs 2 6 9 18 8=true := by decide +kernel
private theorem k_2_6_9_16 : checkKs 2 6 9 26 8=true := by decide +kernel
private theorem k_2_6_9_24 : checkKs 2 6 9 34 8=true := by decide +kernel
private theorem k_2_6_9_32 : checkKs 2 6 9 42 32=true := by decide +kernel
private theorem k_2_6_9_64 : checkKs 2 6 9 74 11=true := by decide +kernel
private theorem n_2_6_9 : checkN 2 6 9=true := by
  change checkKs 2 6 9 10 (cap 2 6 9-9)=true
  rw [show cap 2 6 9-9=75 by decide +kernel]
  exact (append_K 2 6 9 10 24 51 (append_K 2 6 9 10 8 16 k_2_6_9_0 (append_K 2 6 9 18 8 8 k_2_6_9_8 k_2_6_9_16)) (append_K 2 6 9 34 8 43 k_2_6_9_24 (append_K 2 6 9 42 32 11 k_2_6_9_32 k_2_6_9_64)))
private theorem k_2_6_10_0 : checkKs 2 6 10 11 8=true := by decide +kernel
private theorem k_2_6_10_8 : checkKs 2 6 10 19 8=true := by decide +kernel
private theorem k_2_6_10_16 : checkKs 2 6 10 27 8=true := by decide +kernel
private theorem k_2_6_10_24 : checkKs 2 6 10 35 8=true := by decide +kernel
private theorem k_2_6_10_32 : checkKs 2 6 10 43 32=true := by decide +kernel
private theorem k_2_6_10_64 : checkKs 2 6 10 75 32=true := by decide +kernel
private theorem k_2_6_10_96 : checkKs 2 6 10 107 6=true := by decide +kernel
private theorem n_2_6_10 : checkN 2 6 10=true := by
  change checkKs 2 6 10 11 (cap 2 6 10-10)=true
  rw [show cap 2 6 10-10=102 by decide +kernel]
  exact (append_K 2 6 10 11 24 78 (append_K 2 6 10 11 8 16 k_2_6_10_0 (append_K 2 6 10 19 8 8 k_2_6_10_8 k_2_6_10_16)) (append_K 2 6 10 35 40 38 (append_K 2 6 10 35 8 32 k_2_6_10_24 k_2_6_10_32) (append_K 2 6 10 75 32 6 k_2_6_10_64 k_2_6_10_96)))
private theorem k_2_6_11_0 : checkKs 2 6 11 12 8=true := by decide +kernel
private theorem k_2_6_11_8 : checkKs 2 6 11 20 8=true := by decide +kernel
private theorem k_2_6_11_16 : checkKs 2 6 11 28 8=true := by decide +kernel
private theorem k_2_6_11_24 : checkKs 2 6 11 36 8=true := by decide +kernel
private theorem k_2_6_11_32 : checkKs 2 6 11 44 32=true := by decide +kernel
private theorem k_2_6_11_64 : checkKs 2 6 11 76 32=true := by decide +kernel
private theorem k_2_6_11_96 : checkKs 2 6 11 108 32=true := by decide +kernel
private theorem k_2_6_11_128 : checkKs 2 6 11 140 32=true := by decide +kernel
private theorem k_2_6_11_160 : checkKs 2 6 11 172 32=true := by decide +kernel
private theorem k_2_6_11_192 : checkKs 2 6 11 204 32=true := by decide +kernel
private theorem k_2_6_11_224 : checkKs 2 6 11 236 32=true := by decide +kernel
private theorem k_2_6_11_256 : checkKs 2 6 11 268 13=true := by decide +kernel
private theorem n_2_6_11 : checkN 2 6 11=true := by
  change checkKs 2 6 11 12 (cap 2 6 11-11)=true
  rw [show cap 2 6 11-11=269 by decide +kernel]
  exact (append_K 2 6 11 12 96 173 (append_K 2 6 11 12 24 72 (append_K 2 6 11 12 8 16 k_2_6_11_0 (append_K 2 6 11 20 8 8 k_2_6_11_8 k_2_6_11_16)) (append_K 2 6 11 36 8 64 k_2_6_11_24 (append_K 2 6 11 44 32 32 k_2_6_11_32 k_2_6_11_64))) (append_K 2 6 11 108 96 77 (append_K 2 6 11 108 32 64 k_2_6_11_96 (append_K 2 6 11 140 32 32 k_2_6_11_128 k_2_6_11_160)) (append_K 2 6 11 204 32 45 k_2_6_11_192 (append_K 2 6 11 236 32 13 k_2_6_11_224 k_2_6_11_256))))
private theorem n_2_6_12 : checkN 2 6 12=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_6_13 : checkN 2 6 13=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_6_14 : checkN 2 6 14=true := by decide +kernel
private theorem n_2_6_15 : checkN 2 6 15=true := by decide +kernel
private theorem n_2_6_16 : checkN 2 6 16=true := by decide +kernel
private theorem n_2_6_17 : checkN 2 6 17=true := by decide +kernel
private theorem n_2_6_18 : checkN 2 6 18=true := by decide +kernel
private theorem n_2_6_19 : checkN 2 6 19=true := by decide +kernel
private theorem n_2_6_20 : checkN 2 6 20=true := by decide +kernel
private theorem n_2_6_21 : checkN 2 6 21=true := by decide +kernel
private theorem n_2_6_22 : checkN 2 6 22=true := by decide +kernel
private theorem n_2_6_23 : checkN 2 6 23=true := by decide +kernel
private theorem n_2_6_24 : checkN 2 6 24=true := by decide +kernel
private theorem n_2_6_25 : checkN 2 6 25=true := by decide +kernel
private theorem n_2_6_26 : checkN 2 6 26=true := by decide +kernel
private theorem n_2_6_27 : checkN 2 6 27=true := by decide +kernel
private theorem empty_2_6_28 : every 28 (checkN 2 6) 1=true := by decide +kernel
theorem certificate_2_6 : checkM 2 6=true := by
  change every 7 (checkN 2 6) (max (2*6) (14*quickPhi 6)-6)=true
  rw [show max (2*6) (14*quickPhi 6)-6=22 by decide +kernel]
  exact (append_all (checkN 2 6) 7 11 11 (append_all (checkN 2 6) 7 5 6 (append_all (checkN 2 6) 7 2 3 (append_all (checkN 2 6) 7 1 1 (single_N 2 6 7 n_2_6_7) (single_N 2 6 8 n_2_6_8)) (append_all (checkN 2 6) 9 1 2 (single_N 2 6 9 n_2_6_9) (append_all (checkN 2 6) 10 1 1 (single_N 2 6 10 n_2_6_10) (single_N 2 6 11 n_2_6_11)))) (append_all (checkN 2 6) 12 3 3 (append_all (checkN 2 6) 12 1 2 (single_N 2 6 12 n_2_6_12) (append_all (checkN 2 6) 13 1 1 (single_N 2 6 13 n_2_6_13) (single_N 2 6 14 n_2_6_14))) (append_all (checkN 2 6) 15 1 2 (single_N 2 6 15 n_2_6_15) (append_all (checkN 2 6) 16 1 1 (single_N 2 6 16 n_2_6_16) (single_N 2 6 17 n_2_6_17))))) (append_all (checkN 2 6) 18 5 6 (append_all (checkN 2 6) 18 2 3 (append_all (checkN 2 6) 18 1 1 (single_N 2 6 18 n_2_6_18) (single_N 2 6 19 n_2_6_19)) (append_all (checkN 2 6) 20 1 2 (single_N 2 6 20 n_2_6_20) (append_all (checkN 2 6) 21 1 1 (single_N 2 6 21 n_2_6_21) (single_N 2 6 22 n_2_6_22)))) (append_all (checkN 2 6) 23 3 3 (append_all (checkN 2 6) 23 1 2 (single_N 2 6 23 n_2_6_23) (append_all (checkN 2 6) 24 1 1 (single_N 2 6 24 n_2_6_24) (single_N 2 6 25 n_2_6_25))) (append_all (checkN 2 6) 26 1 2 (single_N 2 6 26 n_2_6_26) (append_all (checkN 2 6) 27 1 1 (single_N 2 6 27 n_2_6_27) empty_2_6_28)))))
private theorem k_2_7_8_0 : checkKs 2 7 8 9 8=true := by decide +kernel
private theorem k_2_7_8_8 : checkKs 2 7 8 17 8=true := by decide +kernel
private theorem k_2_7_8_16 : checkKs 2 7 8 25 8=true := by decide +kernel
private theorem k_2_7_8_24 : checkKs 2 7 8 33 8=true := by decide +kernel
private theorem k_2_7_8_32 : checkKs 2 7 8 41 32=true := by decide +kernel
private theorem k_2_7_8_64 : checkKs 2 7 8 73 32=true := by decide +kernel
private theorem k_2_7_8_96 : checkKs 2 7 8 105 32=true := by decide +kernel
private theorem k_2_7_8_128 : checkKs 2 7 8 137 32=true := by decide +kernel
private theorem k_2_7_8_160 : checkKs 2 7 8 169 32=true := by decide +kernel
private theorem k_2_7_8_192 : checkKs 2 7 8 201 32=true := by decide +kernel
private theorem k_2_7_8_224 : checkKs 2 7 8 233 32=true := by decide +kernel
private theorem k_2_7_8_256 : checkKs 2 7 8 265 32=true := by decide +kernel
private theorem k_2_7_8_288 : checkKs 2 7 8 297 32=true := by decide +kernel
private theorem k_2_7_8_320 : checkKs 2 7 8 329 8=true := by decide +kernel
private theorem n_2_7_8 : checkN 2 7 8=true := by
  change checkKs 2 7 8 9 (cap 2 7 8-8)=true
  rw [show cap 2 7 8-8=328 by decide +kernel]
  exact (append_K 2 7 8 9 128 200 (append_K 2 7 8 9 24 104 (append_K 2 7 8 9 8 16 k_2_7_8_0 (append_K 2 7 8 17 8 8 k_2_7_8_8 k_2_7_8_16)) (append_K 2 7 8 33 40 64 (append_K 2 7 8 33 8 32 k_2_7_8_24 k_2_7_8_32) (append_K 2 7 8 73 32 32 k_2_7_8_64 k_2_7_8_96))) (append_K 2 7 8 137 96 104 (append_K 2 7 8 137 32 64 k_2_7_8_128 (append_K 2 7 8 169 32 32 k_2_7_8_160 k_2_7_8_192)) (append_K 2 7 8 233 64 40 (append_K 2 7 8 233 32 32 k_2_7_8_224 k_2_7_8_256) (append_K 2 7 8 297 32 8 k_2_7_8_288 k_2_7_8_320))))
private theorem k_2_7_9_0 : checkKs 2 7 9 10 8=true := by decide +kernel
private theorem k_2_7_9_8 : checkKs 2 7 9 18 8=true := by decide +kernel
private theorem k_2_7_9_16 : checkKs 2 7 9 26 8=true := by decide +kernel
private theorem k_2_7_9_24 : checkKs 2 7 9 34 8=true := by decide +kernel
private theorem k_2_7_9_32 : checkKs 2 7 9 42 32=true := by decide +kernel
private theorem k_2_7_9_64 : checkKs 2 7 9 74 32=true := by decide +kernel
private theorem k_2_7_9_96 : checkKs 2 7 9 106 32=true := by decide +kernel
private theorem k_2_7_9_128 : checkKs 2 7 9 138 32=true := by decide +kernel
private theorem k_2_7_9_160 : checkKs 2 7 9 170 32=true := by decide +kernel
private theorem k_2_7_9_192 : checkKs 2 7 9 202 32=true := by decide +kernel
private theorem k_2_7_9_224 : checkKs 2 7 9 234 19=true := by decide +kernel
private theorem n_2_7_9 : checkN 2 7 9=true := by
  change checkKs 2 7 9 10 (cap 2 7 9-9)=true
  rw [show cap 2 7 9-9=243 by decide +kernel]
  exact (append_K 2 7 9 10 64 179 (append_K 2 7 9 10 16 48 (append_K 2 7 9 10 8 8 k_2_7_9_0 k_2_7_9_8) (append_K 2 7 9 26 8 40 k_2_7_9_16 (append_K 2 7 9 34 8 32 k_2_7_9_24 k_2_7_9_32))) (append_K 2 7 9 74 96 83 (append_K 2 7 9 74 32 64 k_2_7_9_64 (append_K 2 7 9 106 32 32 k_2_7_9_96 k_2_7_9_128)) (append_K 2 7 9 170 32 51 k_2_7_9_160 (append_K 2 7 9 202 32 19 k_2_7_9_192 k_2_7_9_224))))
private theorem k_2_7_10_0 : checkKs 2 7 10 11 8=true := by decide +kernel
private theorem k_2_7_10_8 : checkKs 2 7 10 19 8=true := by decide +kernel
private theorem k_2_7_10_16 : checkKs 2 7 10 27 8=true := by decide +kernel
private theorem k_2_7_10_24 : checkKs 2 7 10 35 8=true := by decide +kernel
private theorem k_2_7_10_32 : checkKs 2 7 10 43 32=true := by decide +kernel
private theorem k_2_7_10_64 : checkKs 2 7 10 75 32=true := by decide +kernel
private theorem k_2_7_10_96 : checkKs 2 7 10 107 32=true := by decide +kernel
private theorem k_2_7_10_128 : checkKs 2 7 10 139 32=true := by decide +kernel
private theorem k_2_7_10_160 : checkKs 2 7 10 171 32=true := by decide +kernel
private theorem k_2_7_10_192 : checkKs 2 7 10 203 32=true := by decide +kernel
private theorem k_2_7_10_224 : checkKs 2 7 10 235 32=true := by decide +kernel
private theorem k_2_7_10_256 : checkKs 2 7 10 267 32=true := by decide +kernel
private theorem k_2_7_10_288 : checkKs 2 7 10 299 32=true := by decide +kernel
private theorem k_2_7_10_320 : checkKs 2 7 10 331 6=true := by decide +kernel
private theorem n_2_7_10 : checkN 2 7 10=true := by
  change checkKs 2 7 10 11 (cap 2 7 10-10)=true
  rw [show cap 2 7 10-10=326 by decide +kernel]
  exact (append_K 2 7 10 11 128 198 (append_K 2 7 10 11 24 104 (append_K 2 7 10 11 8 16 k_2_7_10_0 (append_K 2 7 10 19 8 8 k_2_7_10_8 k_2_7_10_16)) (append_K 2 7 10 35 40 64 (append_K 2 7 10 35 8 32 k_2_7_10_24 k_2_7_10_32) (append_K 2 7 10 75 32 32 k_2_7_10_64 k_2_7_10_96))) (append_K 2 7 10 139 96 102 (append_K 2 7 10 139 32 64 k_2_7_10_128 (append_K 2 7 10 171 32 32 k_2_7_10_160 k_2_7_10_192)) (append_K 2 7 10 235 64 38 (append_K 2 7 10 235 32 32 k_2_7_10_224 k_2_7_10_256) (append_K 2 7 10 299 32 6 k_2_7_10_288 k_2_7_10_320))))
private theorem k_2_7_11_0 : checkKs 2 7 11 12 8=true := by decide +kernel
private theorem k_2_7_11_8 : checkKs 2 7 11 20 8=true := by decide +kernel
private theorem k_2_7_11_16 : checkKs 2 7 11 28 8=true := by decide +kernel
private theorem k_2_7_11_24 : checkKs 2 7 11 36 8=true := by decide +kernel
private theorem k_2_7_11_32 : checkKs 2 7 11 44 32=true := by decide +kernel
private theorem k_2_7_11_64 : checkKs 2 7 11 76 32=true := by decide +kernel
private theorem k_2_7_11_96 : checkKs 2 7 11 108 32=true := by decide +kernel
private theorem k_2_7_11_128 : checkKs 2 7 11 140 32=true := by decide +kernel
private theorem k_2_7_11_160 : checkKs 2 7 11 172 32=true := by decide +kernel
private theorem k_2_7_11_192 : checkKs 2 7 11 204 32=true := by decide +kernel
private theorem k_2_7_11_224 : checkKs 2 7 11 236 32=true := by decide +kernel
private theorem k_2_7_11_256 : checkKs 2 7 11 268 32=true := by decide +kernel
private theorem k_2_7_11_288 : checkKs 2 7 11 300 32=true := by decide +kernel
private theorem k_2_7_11_320 : checkKs 2 7 11 332 32=true := by decide +kernel
private theorem k_2_7_11_352 : checkKs 2 7 11 364 32=true := by decide +kernel
private theorem k_2_7_11_384 : checkKs 2 7 11 396 25=true := by decide +kernel
private theorem n_2_7_11 : checkN 2 7 11=true := by
  change checkKs 2 7 11 12 (cap 2 7 11-11)=true
  rw [show cap 2 7 11-11=409 by decide +kernel]
  exact (append_K 2 7 11 12 160 249 (append_K 2 7 11 12 32 128 (append_K 2 7 11 12 16 16 (append_K 2 7 11 12 8 8 k_2_7_11_0 k_2_7_11_8) (append_K 2 7 11 28 8 8 k_2_7_11_16 k_2_7_11_24)) (append_K 2 7 11 44 64 64 (append_K 2 7 11 44 32 32 k_2_7_11_32 k_2_7_11_64) (append_K 2 7 11 108 32 32 k_2_7_11_96 k_2_7_11_128))) (append_K 2 7 11 172 128 121 (append_K 2 7 11 172 64 64 (append_K 2 7 11 172 32 32 k_2_7_11_160 k_2_7_11_192) (append_K 2 7 11 236 32 32 k_2_7_11_224 k_2_7_11_256)) (append_K 2 7 11 300 64 57 (append_K 2 7 11 300 32 32 k_2_7_11_288 k_2_7_11_320) (append_K 2 7 11 364 32 25 k_2_7_11_352 k_2_7_11_384))))
private theorem k_2_7_12_0 : checkKs 2 7 12 13 8=true := by decide +kernel
private theorem k_2_7_12_8 : checkKs 2 7 12 21 8=true := by decide +kernel
private theorem k_2_7_12_16 : checkKs 2 7 12 29 8=true := by decide +kernel
private theorem k_2_7_12_24 : checkKs 2 7 12 37 8=true := by decide +kernel
private theorem k_2_7_12_32 : checkKs 2 7 12 45 32=true := by decide +kernel
private theorem k_2_7_12_64 : checkKs 2 7 12 77 32=true := by decide +kernel
private theorem k_2_7_12_96 : checkKs 2 7 12 109 32=true := by decide +kernel
private theorem k_2_7_12_128 : checkKs 2 7 12 141 32=true := by decide +kernel
private theorem k_2_7_12_160 : checkKs 2 7 12 173 32=true := by decide +kernel
private theorem k_2_7_12_192 : checkKs 2 7 12 205 32=true := by decide +kernel
private theorem k_2_7_12_224 : checkKs 2 7 12 237 32=true := by decide +kernel
private theorem k_2_7_12_256 : checkKs 2 7 12 269 32=true := by decide +kernel
private theorem k_2_7_12_288 : checkKs 2 7 12 301 32=true := by decide +kernel
private theorem k_2_7_12_320 : checkKs 2 7 12 333 4=true := by decide +kernel
private theorem n_2_7_12 : checkN 2 7 12=true := by
  change checkKs 2 7 12 13 (cap 2 7 12-12)=true
  rw [show cap 2 7 12-12=324 by decide +kernel]
  exact (append_K 2 7 12 13 128 196 (append_K 2 7 12 13 24 104 (append_K 2 7 12 13 8 16 k_2_7_12_0 (append_K 2 7 12 21 8 8 k_2_7_12_8 k_2_7_12_16)) (append_K 2 7 12 37 40 64 (append_K 2 7 12 37 8 32 k_2_7_12_24 k_2_7_12_32) (append_K 2 7 12 77 32 32 k_2_7_12_64 k_2_7_12_96))) (append_K 2 7 12 141 96 100 (append_K 2 7 12 141 32 64 k_2_7_12_128 (append_K 2 7 12 173 32 32 k_2_7_12_160 k_2_7_12_192)) (append_K 2 7 12 237 64 36 (append_K 2 7 12 237 32 32 k_2_7_12_224 k_2_7_12_256) (append_K 2 7 12 301 32 4 k_2_7_12_288 k_2_7_12_320))))
set_option maxRecDepth 12000 in
private theorem n_2_7_13 : checkN 2 7 13=true := by decide +kernel
private theorem n_2_7_14 : checkN 2 7 14=true := by decide +kernel
private theorem k_2_7_15_0 : checkKs 2 7 15 16 8=true := by decide +kernel
private theorem k_2_7_15_8 : checkKs 2 7 15 24 8=true := by decide +kernel
private theorem k_2_7_15_16 : checkKs 2 7 15 32 8=true := by decide +kernel
private theorem k_2_7_15_24 : checkKs 2 7 15 40 8=true := by decide +kernel
private theorem k_2_7_15_32 : checkKs 2 7 15 48 32=true := by decide +kernel
private theorem k_2_7_15_64 : checkKs 2 7 15 80 32=true := by decide +kernel
private theorem k_2_7_15_96 : checkKs 2 7 15 112 32=true := by decide +kernel
private theorem k_2_7_15_128 : checkKs 2 7 15 144 32=true := by decide +kernel
private theorem k_2_7_15_160 : checkKs 2 7 15 176 32=true := by decide +kernel
private theorem k_2_7_15_192 : checkKs 2 7 15 208 32=true := by decide +kernel
private theorem k_2_7_15_224 : checkKs 2 7 15 240 32=true := by decide +kernel
private theorem k_2_7_15_256 : checkKs 2 7 15 272 32=true := by decide +kernel
private theorem k_2_7_15_288 : checkKs 2 7 15 304 32=true := by decide +kernel
private theorem k_2_7_15_320 : checkKs 2 7 15 336 1=true := by decide +kernel
private theorem n_2_7_15 : checkN 2 7 15=true := by
  change checkKs 2 7 15 16 (cap 2 7 15-15)=true
  rw [show cap 2 7 15-15=321 by decide +kernel]
  exact (append_K 2 7 15 16 128 193 (append_K 2 7 15 16 24 104 (append_K 2 7 15 16 8 16 k_2_7_15_0 (append_K 2 7 15 24 8 8 k_2_7_15_8 k_2_7_15_16)) (append_K 2 7 15 40 40 64 (append_K 2 7 15 40 8 32 k_2_7_15_24 k_2_7_15_32) (append_K 2 7 15 80 32 32 k_2_7_15_64 k_2_7_15_96))) (append_K 2 7 15 144 96 97 (append_K 2 7 15 144 32 64 k_2_7_15_128 (append_K 2 7 15 176 32 32 k_2_7_15_160 k_2_7_15_192)) (append_K 2 7 15 240 64 33 (append_K 2 7 15 240 32 32 k_2_7_15_224 k_2_7_15_256) (append_K 2 7 15 304 32 1 k_2_7_15_288 k_2_7_15_320))))
set_option maxRecDepth 12000 in
private theorem n_2_7_16 : checkN 2 7 16=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_17 : checkN 2 7 17=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_18 : checkN 2 7 18=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_19 : checkN 2 7 19=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_20 : checkN 2 7 20=true := by decide +kernel
private theorem n_2_7_21 : checkN 2 7 21=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_22 : checkN 2 7 22=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_23 : checkN 2 7 23=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_24 : checkN 2 7 24=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_25 : checkN 2 7 25=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_26 : checkN 2 7 26=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_27 : checkN 2 7 27=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_28 : checkN 2 7 28=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_29 : checkN 2 7 29=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_30 : checkN 2 7 30=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_31 : checkN 2 7 31=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_32 : checkN 2 7 32=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_33 : checkN 2 7 33=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_34 : checkN 2 7 34=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_35 : checkN 2 7 35=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_36 : checkN 2 7 36=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_37 : checkN 2 7 37=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_38 : checkN 2 7 38=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_39 : checkN 2 7 39=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_40 : checkN 2 7 40=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_41 : checkN 2 7 41=true := by decide +kernel
private theorem n_2_7_42 : checkN 2 7 42=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_43 : checkN 2 7 43=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_44 : checkN 2 7 44=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_45 : checkN 2 7 45=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_46 : checkN 2 7 46=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_47 : checkN 2 7 47=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_48 : checkN 2 7 48=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_49 : checkN 2 7 49=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_50 : checkN 2 7 50=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_51 : checkN 2 7 51=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_52 : checkN 2 7 52=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_53 : checkN 2 7 53=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_7_54 : checkN 2 7 54=true := by decide +kernel
private theorem n_2_7_55 : checkN 2 7 55=true := by decide +kernel
private theorem n_2_7_56 : checkN 2 7 56=true := by decide +kernel
private theorem n_2_7_57 : checkN 2 7 57=true := by decide +kernel
private theorem n_2_7_58 : checkN 2 7 58=true := by decide +kernel
private theorem n_2_7_59 : checkN 2 7 59=true := by decide +kernel
private theorem n_2_7_60 : checkN 2 7 60=true := by decide +kernel
private theorem n_2_7_61 : checkN 2 7 61=true := by decide +kernel
private theorem n_2_7_62 : checkN 2 7 62=true := by decide +kernel
private theorem n_2_7_63 : checkN 2 7 63=true := by decide +kernel
private theorem n_2_7_64 : checkN 2 7 64=true := by decide +kernel
private theorem n_2_7_65 : checkN 2 7 65=true := by decide +kernel
private theorem n_2_7_66 : checkN 2 7 66=true := by decide +kernel
private theorem n_2_7_67 : checkN 2 7 67=true := by decide +kernel
private theorem n_2_7_68 : checkN 2 7 68=true := by decide +kernel
private theorem n_2_7_69 : checkN 2 7 69=true := by decide +kernel
private theorem n_2_7_70 : checkN 2 7 70=true := by decide +kernel
private theorem n_2_7_71 : checkN 2 7 71=true := by decide +kernel
private theorem n_2_7_72 : checkN 2 7 72=true := by decide +kernel
private theorem n_2_7_73 : checkN 2 7 73=true := by decide +kernel
private theorem n_2_7_74 : checkN 2 7 74=true := by decide +kernel
private theorem n_2_7_75 : checkN 2 7 75=true := by decide +kernel
private theorem n_2_7_76 : checkN 2 7 76=true := by decide +kernel
private theorem n_2_7_77 : checkN 2 7 77=true := by decide +kernel
private theorem n_2_7_78 : checkN 2 7 78=true := by decide +kernel
private theorem n_2_7_79 : checkN 2 7 79=true := by decide +kernel
private theorem n_2_7_80 : checkN 2 7 80=true := by decide +kernel
private theorem n_2_7_81 : checkN 2 7 81=true := by decide +kernel
private theorem n_2_7_82 : checkN 2 7 82=true := by decide +kernel
private theorem n_2_7_83 : checkN 2 7 83=true := by decide +kernel
private theorem empty_2_7_84 : every 84 (checkN 2 7) 1=true := by decide +kernel
theorem certificate_2_7 : checkM 2 7=true := by
  change every 8 (checkN 2 7) (max (2*7) (14*quickPhi 7)-7)=true
  rw [show max (2*7) (14*quickPhi 7)-7=77 by decide +kernel]
  exact (append_all (checkN 2 7) 8 38 39 (append_all (checkN 2 7) 8 19 19 (append_all (checkN 2 7) 8 9 10 (append_all (checkN 2 7) 8 4 5 (append_all (checkN 2 7) 8 2 2 (append_all (checkN 2 7) 8 1 1 (single_N 2 7 8 n_2_7_8) (single_N 2 7 9 n_2_7_9)) (append_all (checkN 2 7) 10 1 1 (single_N 2 7 10 n_2_7_10) (single_N 2 7 11 n_2_7_11))) (append_all (checkN 2 7) 12 2 3 (append_all (checkN 2 7) 12 1 1 (single_N 2 7 12 n_2_7_12) (single_N 2 7 13 n_2_7_13)) (append_all (checkN 2 7) 14 1 2 (single_N 2 7 14 n_2_7_14) (append_all (checkN 2 7) 15 1 1 (single_N 2 7 15 n_2_7_15) (single_N 2 7 16 n_2_7_16))))) (append_all (checkN 2 7) 17 5 5 (append_all (checkN 2 7) 17 2 3 (append_all (checkN 2 7) 17 1 1 (single_N 2 7 17 n_2_7_17) (single_N 2 7 18 n_2_7_18)) (append_all (checkN 2 7) 19 1 2 (single_N 2 7 19 n_2_7_19) (append_all (checkN 2 7) 20 1 1 (single_N 2 7 20 n_2_7_20) (single_N 2 7 21 n_2_7_21)))) (append_all (checkN 2 7) 22 2 3 (append_all (checkN 2 7) 22 1 1 (single_N 2 7 22 n_2_7_22) (single_N 2 7 23 n_2_7_23)) (append_all (checkN 2 7) 24 1 2 (single_N 2 7 24 n_2_7_24) (append_all (checkN 2 7) 25 1 1 (single_N 2 7 25 n_2_7_25) (single_N 2 7 26 n_2_7_26)))))) (append_all (checkN 2 7) 27 9 10 (append_all (checkN 2 7) 27 4 5 (append_all (checkN 2 7) 27 2 2 (append_all (checkN 2 7) 27 1 1 (single_N 2 7 27 n_2_7_27) (single_N 2 7 28 n_2_7_28)) (append_all (checkN 2 7) 29 1 1 (single_N 2 7 29 n_2_7_29) (single_N 2 7 30 n_2_7_30))) (append_all (checkN 2 7) 31 2 3 (append_all (checkN 2 7) 31 1 1 (single_N 2 7 31 n_2_7_31) (single_N 2 7 32 n_2_7_32)) (append_all (checkN 2 7) 33 1 2 (single_N 2 7 33 n_2_7_33) (append_all (checkN 2 7) 34 1 1 (single_N 2 7 34 n_2_7_34) (single_N 2 7 35 n_2_7_35))))) (append_all (checkN 2 7) 36 5 5 (append_all (checkN 2 7) 36 2 3 (append_all (checkN 2 7) 36 1 1 (single_N 2 7 36 n_2_7_36) (single_N 2 7 37 n_2_7_37)) (append_all (checkN 2 7) 38 1 2 (single_N 2 7 38 n_2_7_38) (append_all (checkN 2 7) 39 1 1 (single_N 2 7 39 n_2_7_39) (single_N 2 7 40 n_2_7_40)))) (append_all (checkN 2 7) 41 2 3 (append_all (checkN 2 7) 41 1 1 (single_N 2 7 41 n_2_7_41) (single_N 2 7 42 n_2_7_42)) (append_all (checkN 2 7) 43 1 2 (single_N 2 7 43 n_2_7_43) (append_all (checkN 2 7) 44 1 1 (single_N 2 7 44 n_2_7_44) (single_N 2 7 45 n_2_7_45))))))) (append_all (checkN 2 7) 46 19 20 (append_all (checkN 2 7) 46 9 10 (append_all (checkN 2 7) 46 4 5 (append_all (checkN 2 7) 46 2 2 (append_all (checkN 2 7) 46 1 1 (single_N 2 7 46 n_2_7_46) (single_N 2 7 47 n_2_7_47)) (append_all (checkN 2 7) 48 1 1 (single_N 2 7 48 n_2_7_48) (single_N 2 7 49 n_2_7_49))) (append_all (checkN 2 7) 50 2 3 (append_all (checkN 2 7) 50 1 1 (single_N 2 7 50 n_2_7_50) (single_N 2 7 51 n_2_7_51)) (append_all (checkN 2 7) 52 1 2 (single_N 2 7 52 n_2_7_52) (append_all (checkN 2 7) 53 1 1 (single_N 2 7 53 n_2_7_53) (single_N 2 7 54 n_2_7_54))))) (append_all (checkN 2 7) 55 5 5 (append_all (checkN 2 7) 55 2 3 (append_all (checkN 2 7) 55 1 1 (single_N 2 7 55 n_2_7_55) (single_N 2 7 56 n_2_7_56)) (append_all (checkN 2 7) 57 1 2 (single_N 2 7 57 n_2_7_57) (append_all (checkN 2 7) 58 1 1 (single_N 2 7 58 n_2_7_58) (single_N 2 7 59 n_2_7_59)))) (append_all (checkN 2 7) 60 2 3 (append_all (checkN 2 7) 60 1 1 (single_N 2 7 60 n_2_7_60) (single_N 2 7 61 n_2_7_61)) (append_all (checkN 2 7) 62 1 2 (single_N 2 7 62 n_2_7_62) (append_all (checkN 2 7) 63 1 1 (single_N 2 7 63 n_2_7_63) (single_N 2 7 64 n_2_7_64)))))) (append_all (checkN 2 7) 65 10 10 (append_all (checkN 2 7) 65 5 5 (append_all (checkN 2 7) 65 2 3 (append_all (checkN 2 7) 65 1 1 (single_N 2 7 65 n_2_7_65) (single_N 2 7 66 n_2_7_66)) (append_all (checkN 2 7) 67 1 2 (single_N 2 7 67 n_2_7_67) (append_all (checkN 2 7) 68 1 1 (single_N 2 7 68 n_2_7_68) (single_N 2 7 69 n_2_7_69)))) (append_all (checkN 2 7) 70 2 3 (append_all (checkN 2 7) 70 1 1 (single_N 2 7 70 n_2_7_70) (single_N 2 7 71 n_2_7_71)) (append_all (checkN 2 7) 72 1 2 (single_N 2 7 72 n_2_7_72) (append_all (checkN 2 7) 73 1 1 (single_N 2 7 73 n_2_7_73) (single_N 2 7 74 n_2_7_74))))) (append_all (checkN 2 7) 75 5 5 (append_all (checkN 2 7) 75 2 3 (append_all (checkN 2 7) 75 1 1 (single_N 2 7 75 n_2_7_75) (single_N 2 7 76 n_2_7_76)) (append_all (checkN 2 7) 77 1 2 (single_N 2 7 77 n_2_7_77) (append_all (checkN 2 7) 78 1 1 (single_N 2 7 78 n_2_7_78) (single_N 2 7 79 n_2_7_79)))) (append_all (checkN 2 7) 80 2 3 (append_all (checkN 2 7) 80 1 1 (single_N 2 7 80 n_2_7_80) (single_N 2 7 81 n_2_7_81)) (append_all (checkN 2 7) 82 1 2 (single_N 2 7 82 n_2_7_82) (append_all (checkN 2 7) 83 1 1 (single_N 2 7 83 n_2_7_83) empty_2_7_84)))))))
private theorem k_2_8_9_0 : checkKs 2 8 9 10 8=true := by decide +kernel
private theorem k_2_8_9_8 : checkKs 2 8 9 18 8=true := by decide +kernel
private theorem k_2_8_9_16 : checkKs 2 8 9 26 8=true := by decide +kernel
private theorem k_2_8_9_24 : checkKs 2 8 9 34 8=true := by decide +kernel
private theorem k_2_8_9_32 : checkKs 2 8 9 42 32=true := by decide +kernel
private theorem k_2_8_9_64 : checkKs 2 8 9 74 32=true := by decide +kernel
private theorem k_2_8_9_96 : checkKs 2 8 9 106 32=true := by decide +kernel
private theorem k_2_8_9_128 : checkKs 2 8 9 138 32=true := by decide +kernel
private theorem k_2_8_9_160 : checkKs 2 8 9 170 32=true := by decide +kernel
private theorem k_2_8_9_192 : checkKs 2 8 9 202 32=true := by decide +kernel
private theorem k_2_8_9_224 : checkKs 2 8 9 234 32=true := by decide +kernel
private theorem k_2_8_9_256 : checkKs 2 8 9 266 32=true := by decide +kernel
private theorem k_2_8_9_288 : checkKs 2 8 9 298 32=true := by decide +kernel
private theorem k_2_8_9_320 : checkKs 2 8 9 330 7=true := by decide +kernel
private theorem n_2_8_9 : checkN 2 8 9=true := by
  change checkKs 2 8 9 10 (cap 2 8 9-9)=true
  rw [show cap 2 8 9-9=327 by decide +kernel]
  exact (append_K 2 8 9 10 128 199 (append_K 2 8 9 10 24 104 (append_K 2 8 9 10 8 16 k_2_8_9_0 (append_K 2 8 9 18 8 8 k_2_8_9_8 k_2_8_9_16)) (append_K 2 8 9 34 40 64 (append_K 2 8 9 34 8 32 k_2_8_9_24 k_2_8_9_32) (append_K 2 8 9 74 32 32 k_2_8_9_64 k_2_8_9_96))) (append_K 2 8 9 138 96 103 (append_K 2 8 9 138 32 64 k_2_8_9_128 (append_K 2 8 9 170 32 32 k_2_8_9_160 k_2_8_9_192)) (append_K 2 8 9 234 64 39 (append_K 2 8 9 234 32 32 k_2_8_9_224 k_2_8_9_256) (append_K 2 8 9 298 32 7 k_2_8_9_288 k_2_8_9_320))))
private theorem k_2_8_10_0 : checkKs 2 8 10 11 8=true := by decide +kernel
private theorem k_2_8_10_8 : checkKs 2 8 10 19 8=true := by decide +kernel
private theorem k_2_8_10_16 : checkKs 2 8 10 27 8=true := by decide +kernel
private theorem k_2_8_10_24 : checkKs 2 8 10 35 8=true := by decide +kernel
private theorem k_2_8_10_32 : checkKs 2 8 10 43 32=true := by decide +kernel
private theorem k_2_8_10_64 : checkKs 2 8 10 75 32=true := by decide +kernel
private theorem k_2_8_10_96 : checkKs 2 8 10 107 32=true := by decide +kernel
private theorem k_2_8_10_128 : checkKs 2 8 10 139 32=true := by decide +kernel
private theorem k_2_8_10_160 : checkKs 2 8 10 171 32=true := by decide +kernel
private theorem k_2_8_10_192 : checkKs 2 8 10 203 22=true := by decide +kernel
private theorem n_2_8_10 : checkN 2 8 10=true := by
  change checkKs 2 8 10 11 (cap 2 8 10-10)=true
  rw [show cap 2 8 10-10=214 by decide +kernel]
  exact (append_K 2 8 10 11 64 150 (append_K 2 8 10 11 16 48 (append_K 2 8 10 11 8 8 k_2_8_10_0 k_2_8_10_8) (append_K 2 8 10 27 8 40 k_2_8_10_16 (append_K 2 8 10 35 8 32 k_2_8_10_24 k_2_8_10_32))) (append_K 2 8 10 75 64 86 (append_K 2 8 10 75 32 32 k_2_8_10_64 k_2_8_10_96) (append_K 2 8 10 139 32 54 k_2_8_10_128 (append_K 2 8 10 171 32 22 k_2_8_10_160 k_2_8_10_192))))
set_option maxRecDepth 12000 in
private theorem n_2_8_11 : checkN 2 8 11=true := by decide +kernel
private theorem n_2_8_12 : checkN 2 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_13 : checkN 2 8 13=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_14 : checkN 2 8 14=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_15 : checkN 2 8 15=true := by decide +kernel
private theorem n_2_8_16 : checkN 2 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_17 : checkN 2 8 17=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_18 : checkN 2 8 18=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_19 : checkN 2 8 19=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_20 : checkN 2 8 20=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_21 : checkN 2 8 21=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_22 : checkN 2 8 22=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_23 : checkN 2 8 23=true := by decide +kernel
private theorem n_2_8_24 : checkN 2 8 24=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_25 : checkN 2 8 25=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_26 : checkN 2 8 26=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_27 : checkN 2 8 27=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_28 : checkN 2 8 28=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_29 : checkN 2 8 29=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_30 : checkN 2 8 30=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_31 : checkN 2 8 31=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_32 : checkN 2 8 32=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_8_33 : checkN 2 8 33=true := by decide +kernel
private theorem n_2_8_34 : checkN 2 8 34=true := by decide +kernel
private theorem n_2_8_35 : checkN 2 8 35=true := by decide +kernel
private theorem n_2_8_36 : checkN 2 8 36=true := by decide +kernel
private theorem n_2_8_37 : checkN 2 8 37=true := by decide +kernel
private theorem n_2_8_38 : checkN 2 8 38=true := by decide +kernel
private theorem n_2_8_39 : checkN 2 8 39=true := by decide +kernel
private theorem n_2_8_40 : checkN 2 8 40=true := by decide +kernel
private theorem n_2_8_41 : checkN 2 8 41=true := by decide +kernel
private theorem n_2_8_42 : checkN 2 8 42=true := by decide +kernel
private theorem n_2_8_43 : checkN 2 8 43=true := by decide +kernel
private theorem n_2_8_44 : checkN 2 8 44=true := by decide +kernel
private theorem n_2_8_45 : checkN 2 8 45=true := by decide +kernel
private theorem n_2_8_46 : checkN 2 8 46=true := by decide +kernel
private theorem n_2_8_47 : checkN 2 8 47=true := by decide +kernel
private theorem n_2_8_48 : checkN 2 8 48=true := by decide +kernel
private theorem n_2_8_49 : checkN 2 8 49=true := by decide +kernel
private theorem n_2_8_50 : checkN 2 8 50=true := by decide +kernel
private theorem n_2_8_51 : checkN 2 8 51=true := by decide +kernel
private theorem n_2_8_52 : checkN 2 8 52=true := by decide +kernel
private theorem n_2_8_53 : checkN 2 8 53=true := by decide +kernel
private theorem n_2_8_54 : checkN 2 8 54=true := by decide +kernel
private theorem n_2_8_55 : checkN 2 8 55=true := by decide +kernel
private theorem empty_2_8_56 : every 56 (checkN 2 8) 1=true := by decide +kernel
theorem certificate_2_8 : checkM 2 8=true := by
  change every 9 (checkN 2 8) (max (2*8) (14*quickPhi 8)-8)=true
  rw [show max (2*8) (14*quickPhi 8)-8=48 by decide +kernel]
  exact (append_all (checkN 2 8) 9 24 24 (append_all (checkN 2 8) 9 12 12 (append_all (checkN 2 8) 9 6 6 (append_all (checkN 2 8) 9 3 3 (append_all (checkN 2 8) 9 1 2 (single_N 2 8 9 n_2_8_9) (append_all (checkN 2 8) 10 1 1 (single_N 2 8 10 n_2_8_10) (single_N 2 8 11 n_2_8_11))) (append_all (checkN 2 8) 12 1 2 (single_N 2 8 12 n_2_8_12) (append_all (checkN 2 8) 13 1 1 (single_N 2 8 13 n_2_8_13) (single_N 2 8 14 n_2_8_14)))) (append_all (checkN 2 8) 15 3 3 (append_all (checkN 2 8) 15 1 2 (single_N 2 8 15 n_2_8_15) (append_all (checkN 2 8) 16 1 1 (single_N 2 8 16 n_2_8_16) (single_N 2 8 17 n_2_8_17))) (append_all (checkN 2 8) 18 1 2 (single_N 2 8 18 n_2_8_18) (append_all (checkN 2 8) 19 1 1 (single_N 2 8 19 n_2_8_19) (single_N 2 8 20 n_2_8_20))))) (append_all (checkN 2 8) 21 6 6 (append_all (checkN 2 8) 21 3 3 (append_all (checkN 2 8) 21 1 2 (single_N 2 8 21 n_2_8_21) (append_all (checkN 2 8) 22 1 1 (single_N 2 8 22 n_2_8_22) (single_N 2 8 23 n_2_8_23))) (append_all (checkN 2 8) 24 1 2 (single_N 2 8 24 n_2_8_24) (append_all (checkN 2 8) 25 1 1 (single_N 2 8 25 n_2_8_25) (single_N 2 8 26 n_2_8_26)))) (append_all (checkN 2 8) 27 3 3 (append_all (checkN 2 8) 27 1 2 (single_N 2 8 27 n_2_8_27) (append_all (checkN 2 8) 28 1 1 (single_N 2 8 28 n_2_8_28) (single_N 2 8 29 n_2_8_29))) (append_all (checkN 2 8) 30 1 2 (single_N 2 8 30 n_2_8_30) (append_all (checkN 2 8) 31 1 1 (single_N 2 8 31 n_2_8_31) (single_N 2 8 32 n_2_8_32)))))) (append_all (checkN 2 8) 33 12 12 (append_all (checkN 2 8) 33 6 6 (append_all (checkN 2 8) 33 3 3 (append_all (checkN 2 8) 33 1 2 (single_N 2 8 33 n_2_8_33) (append_all (checkN 2 8) 34 1 1 (single_N 2 8 34 n_2_8_34) (single_N 2 8 35 n_2_8_35))) (append_all (checkN 2 8) 36 1 2 (single_N 2 8 36 n_2_8_36) (append_all (checkN 2 8) 37 1 1 (single_N 2 8 37 n_2_8_37) (single_N 2 8 38 n_2_8_38)))) (append_all (checkN 2 8) 39 3 3 (append_all (checkN 2 8) 39 1 2 (single_N 2 8 39 n_2_8_39) (append_all (checkN 2 8) 40 1 1 (single_N 2 8 40 n_2_8_40) (single_N 2 8 41 n_2_8_41))) (append_all (checkN 2 8) 42 1 2 (single_N 2 8 42 n_2_8_42) (append_all (checkN 2 8) 43 1 1 (single_N 2 8 43 n_2_8_43) (single_N 2 8 44 n_2_8_44))))) (append_all (checkN 2 8) 45 6 6 (append_all (checkN 2 8) 45 3 3 (append_all (checkN 2 8) 45 1 2 (single_N 2 8 45 n_2_8_45) (append_all (checkN 2 8) 46 1 1 (single_N 2 8 46 n_2_8_46) (single_N 2 8 47 n_2_8_47))) (append_all (checkN 2 8) 48 1 2 (single_N 2 8 48 n_2_8_48) (append_all (checkN 2 8) 49 1 1 (single_N 2 8 49 n_2_8_49) (single_N 2 8 50 n_2_8_50)))) (append_all (checkN 2 8) 51 3 3 (append_all (checkN 2 8) 51 1 2 (single_N 2 8 51 n_2_8_51) (append_all (checkN 2 8) 52 1 1 (single_N 2 8 52 n_2_8_52) (single_N 2 8 53 n_2_8_53))) (append_all (checkN 2 8) 54 1 2 (single_N 2 8 54 n_2_8_54) (append_all (checkN 2 8) 55 1 1 (single_N 2 8 55 n_2_8_55) empty_2_8_56))))))
private theorem k_2_9_10_0 : checkKs 2 9 10 11 8=true := by decide +kernel
private theorem k_2_9_10_8 : checkKs 2 9 10 19 8=true := by decide +kernel
private theorem k_2_9_10_16 : checkKs 2 9 10 27 8=true := by decide +kernel
private theorem k_2_9_10_24 : checkKs 2 9 10 35 8=true := by decide +kernel
private theorem k_2_9_10_32 : checkKs 2 9 10 43 32=true := by decide +kernel
private theorem k_2_9_10_64 : checkKs 2 9 10 75 32=true := by decide +kernel
private theorem k_2_9_10_96 : checkKs 2 9 10 107 32=true := by decide +kernel
private theorem k_2_9_10_128 : checkKs 2 9 10 139 32=true := by decide +kernel
private theorem k_2_9_10_160 : checkKs 2 9 10 171 32=true := by decide +kernel
private theorem k_2_9_10_192 : checkKs 2 9 10 203 32=true := by decide +kernel
private theorem k_2_9_10_224 : checkKs 2 9 10 235 32=true := by decide +kernel
private theorem k_2_9_10_256 : checkKs 2 9 10 267 32=true := by decide +kernel
private theorem k_2_9_10_288 : checkKs 2 9 10 299 32=true := by decide +kernel
private theorem k_2_9_10_320 : checkKs 2 9 10 331 6=true := by decide +kernel
private theorem n_2_9_10 : checkN 2 9 10=true := by
  change checkKs 2 9 10 11 (cap 2 9 10-10)=true
  rw [show cap 2 9 10-10=326 by decide +kernel]
  exact (append_K 2 9 10 11 128 198 (append_K 2 9 10 11 24 104 (append_K 2 9 10 11 8 16 k_2_9_10_0 (append_K 2 9 10 19 8 8 k_2_9_10_8 k_2_9_10_16)) (append_K 2 9 10 35 40 64 (append_K 2 9 10 35 8 32 k_2_9_10_24 k_2_9_10_32) (append_K 2 9 10 75 32 32 k_2_9_10_64 k_2_9_10_96))) (append_K 2 9 10 139 96 102 (append_K 2 9 10 139 32 64 k_2_9_10_128 (append_K 2 9 10 171 32 32 k_2_9_10_160 k_2_9_10_192)) (append_K 2 9 10 235 64 38 (append_K 2 9 10 235 32 32 k_2_9_10_224 k_2_9_10_256) (append_K 2 9 10 299 32 6 k_2_9_10_288 k_2_9_10_320))))
private theorem k_2_9_11_0 : checkKs 2 9 11 12 8=true := by decide +kernel
private theorem k_2_9_11_8 : checkKs 2 9 11 20 8=true := by decide +kernel
private theorem k_2_9_11_16 : checkKs 2 9 11 28 8=true := by decide +kernel
private theorem k_2_9_11_24 : checkKs 2 9 11 36 8=true := by decide +kernel
private theorem k_2_9_11_32 : checkKs 2 9 11 44 32=true := by decide +kernel
private theorem k_2_9_11_64 : checkKs 2 9 11 76 32=true := by decide +kernel
private theorem k_2_9_11_96 : checkKs 2 9 11 108 32=true := by decide +kernel
private theorem k_2_9_11_128 : checkKs 2 9 11 140 32=true := by decide +kernel
private theorem k_2_9_11_160 : checkKs 2 9 11 172 32=true := by decide +kernel
private theorem k_2_9_11_192 : checkKs 2 9 11 204 32=true := by decide +kernel
private theorem k_2_9_11_224 : checkKs 2 9 11 236 32=true := by decide +kernel
private theorem k_2_9_11_256 : checkKs 2 9 11 268 32=true := by decide +kernel
private theorem k_2_9_11_288 : checkKs 2 9 11 300 32=true := by decide +kernel
private theorem k_2_9_11_320 : checkKs 2 9 11 332 32=true := by decide +kernel
private theorem k_2_9_11_352 : checkKs 2 9 11 364 32=true := by decide +kernel
private theorem k_2_9_11_384 : checkKs 2 9 11 396 25=true := by decide +kernel
private theorem n_2_9_11 : checkN 2 9 11=true := by
  change checkKs 2 9 11 12 (cap 2 9 11-11)=true
  rw [show cap 2 9 11-11=409 by decide +kernel]
  exact (append_K 2 9 11 12 160 249 (append_K 2 9 11 12 32 128 (append_K 2 9 11 12 16 16 (append_K 2 9 11 12 8 8 k_2_9_11_0 k_2_9_11_8) (append_K 2 9 11 28 8 8 k_2_9_11_16 k_2_9_11_24)) (append_K 2 9 11 44 64 64 (append_K 2 9 11 44 32 32 k_2_9_11_32 k_2_9_11_64) (append_K 2 9 11 108 32 32 k_2_9_11_96 k_2_9_11_128))) (append_K 2 9 11 172 128 121 (append_K 2 9 11 172 64 64 (append_K 2 9 11 172 32 32 k_2_9_11_160 k_2_9_11_192) (append_K 2 9 11 236 32 32 k_2_9_11_224 k_2_9_11_256)) (append_K 2 9 11 300 64 57 (append_K 2 9 11 300 32 32 k_2_9_11_288 k_2_9_11_320) (append_K 2 9 11 364 32 25 k_2_9_11_352 k_2_9_11_384))))
set_option maxRecDepth 12000 in
private theorem n_2_9_12 : checkN 2 9 12=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_13 : checkN 2 9 13=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_14 : checkN 2 9 14=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_15 : checkN 2 9 15=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_16 : checkN 2 9 16=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_17 : checkN 2 9 17=true := by decide +kernel
private theorem n_2_9_18 : checkN 2 9 18=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_19 : checkN 2 9 19=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_20 : checkN 2 9 20=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_21 : checkN 2 9 21=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_22 : checkN 2 9 22=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_23 : checkN 2 9 23=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_24 : checkN 2 9 24=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_25 : checkN 2 9 25=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_26 : checkN 2 9 26=true := by decide +kernel
private theorem n_2_9_27 : checkN 2 9 27=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_28 : checkN 2 9 28=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_29 : checkN 2 9 29=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_30 : checkN 2 9 30=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_31 : checkN 2 9 31=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_32 : checkN 2 9 32=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_33 : checkN 2 9 33=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_34 : checkN 2 9 34=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_35 : checkN 2 9 35=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_36 : checkN 2 9 36=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_37 : checkN 2 9 37=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_9_38 : checkN 2 9 38=true := by decide +kernel
private theorem n_2_9_39 : checkN 2 9 39=true := by decide +kernel
private theorem n_2_9_40 : checkN 2 9 40=true := by decide +kernel
private theorem n_2_9_41 : checkN 2 9 41=true := by decide +kernel
private theorem n_2_9_42 : checkN 2 9 42=true := by decide +kernel
private theorem n_2_9_43 : checkN 2 9 43=true := by decide +kernel
private theorem n_2_9_44 : checkN 2 9 44=true := by decide +kernel
private theorem n_2_9_45 : checkN 2 9 45=true := by decide +kernel
private theorem n_2_9_46 : checkN 2 9 46=true := by decide +kernel
private theorem n_2_9_47 : checkN 2 9 47=true := by decide +kernel
private theorem n_2_9_48 : checkN 2 9 48=true := by decide +kernel
private theorem n_2_9_49 : checkN 2 9 49=true := by decide +kernel
private theorem n_2_9_50 : checkN 2 9 50=true := by decide +kernel
private theorem n_2_9_51 : checkN 2 9 51=true := by decide +kernel
private theorem n_2_9_52 : checkN 2 9 52=true := by decide +kernel
private theorem n_2_9_53 : checkN 2 9 53=true := by decide +kernel
private theorem n_2_9_54 : checkN 2 9 54=true := by decide +kernel
private theorem n_2_9_55 : checkN 2 9 55=true := by decide +kernel
private theorem n_2_9_56 : checkN 2 9 56=true := by decide +kernel
private theorem n_2_9_57 : checkN 2 9 57=true := by decide +kernel
private theorem n_2_9_58 : checkN 2 9 58=true := by decide +kernel
private theorem n_2_9_59 : checkN 2 9 59=true := by decide +kernel
private theorem n_2_9_60 : checkN 2 9 60=true := by decide +kernel
private theorem n_2_9_61 : checkN 2 9 61=true := by decide +kernel
private theorem n_2_9_62 : checkN 2 9 62=true := by decide +kernel
private theorem empty_2_9_63 : every 63 (checkN 2 9) 22=true := by decide +kernel
theorem certificate_2_9 : checkM 2 9=true := by
  change every 10 (checkN 2 9) (max (2*9) (14*quickPhi 9)-9)=true
  rw [show max (2*9) (14*quickPhi 9)-9=75 by decide +kernel]
  exact (append_all (checkN 2 9) 10 27 48 (append_all (checkN 2 9) 10 13 14 (append_all (checkN 2 9) 10 6 7 (append_all (checkN 2 9) 10 3 3 (append_all (checkN 2 9) 10 1 2 (single_N 2 9 10 n_2_9_10) (append_all (checkN 2 9) 11 1 1 (single_N 2 9 11 n_2_9_11) (single_N 2 9 12 n_2_9_12))) (append_all (checkN 2 9) 13 1 2 (single_N 2 9 13 n_2_9_13) (append_all (checkN 2 9) 14 1 1 (single_N 2 9 14 n_2_9_14) (single_N 2 9 15 n_2_9_15)))) (append_all (checkN 2 9) 16 3 4 (append_all (checkN 2 9) 16 1 2 (single_N 2 9 16 n_2_9_16) (append_all (checkN 2 9) 17 1 1 (single_N 2 9 17 n_2_9_17) (single_N 2 9 18 n_2_9_18))) (append_all (checkN 2 9) 19 2 2 (append_all (checkN 2 9) 19 1 1 (single_N 2 9 19 n_2_9_19) (single_N 2 9 20 n_2_9_20)) (append_all (checkN 2 9) 21 1 1 (single_N 2 9 21 n_2_9_21) (single_N 2 9 22 n_2_9_22))))) (append_all (checkN 2 9) 23 7 7 (append_all (checkN 2 9) 23 3 4 (append_all (checkN 2 9) 23 1 2 (single_N 2 9 23 n_2_9_23) (append_all (checkN 2 9) 24 1 1 (single_N 2 9 24 n_2_9_24) (single_N 2 9 25 n_2_9_25))) (append_all (checkN 2 9) 26 2 2 (append_all (checkN 2 9) 26 1 1 (single_N 2 9 26 n_2_9_26) (single_N 2 9 27 n_2_9_27)) (append_all (checkN 2 9) 28 1 1 (single_N 2 9 28 n_2_9_28) (single_N 2 9 29 n_2_9_29)))) (append_all (checkN 2 9) 30 3 4 (append_all (checkN 2 9) 30 1 2 (single_N 2 9 30 n_2_9_30) (append_all (checkN 2 9) 31 1 1 (single_N 2 9 31 n_2_9_31) (single_N 2 9 32 n_2_9_32))) (append_all (checkN 2 9) 33 2 2 (append_all (checkN 2 9) 33 1 1 (single_N 2 9 33 n_2_9_33) (single_N 2 9 34 n_2_9_34)) (append_all (checkN 2 9) 35 1 1 (single_N 2 9 35 n_2_9_35) (single_N 2 9 36 n_2_9_36)))))) (append_all (checkN 2 9) 37 13 35 (append_all (checkN 2 9) 37 6 7 (append_all (checkN 2 9) 37 3 3 (append_all (checkN 2 9) 37 1 2 (single_N 2 9 37 n_2_9_37) (append_all (checkN 2 9) 38 1 1 (single_N 2 9 38 n_2_9_38) (single_N 2 9 39 n_2_9_39))) (append_all (checkN 2 9) 40 1 2 (single_N 2 9 40 n_2_9_40) (append_all (checkN 2 9) 41 1 1 (single_N 2 9 41 n_2_9_41) (single_N 2 9 42 n_2_9_42)))) (append_all (checkN 2 9) 43 3 4 (append_all (checkN 2 9) 43 1 2 (single_N 2 9 43 n_2_9_43) (append_all (checkN 2 9) 44 1 1 (single_N 2 9 44 n_2_9_44) (single_N 2 9 45 n_2_9_45))) (append_all (checkN 2 9) 46 2 2 (append_all (checkN 2 9) 46 1 1 (single_N 2 9 46 n_2_9_46) (single_N 2 9 47 n_2_9_47)) (append_all (checkN 2 9) 48 1 1 (single_N 2 9 48 n_2_9_48) (single_N 2 9 49 n_2_9_49))))) (append_all (checkN 2 9) 50 7 28 (append_all (checkN 2 9) 50 3 4 (append_all (checkN 2 9) 50 1 2 (single_N 2 9 50 n_2_9_50) (append_all (checkN 2 9) 51 1 1 (single_N 2 9 51 n_2_9_51) (single_N 2 9 52 n_2_9_52))) (append_all (checkN 2 9) 53 2 2 (append_all (checkN 2 9) 53 1 1 (single_N 2 9 53 n_2_9_53) (single_N 2 9 54 n_2_9_54)) (append_all (checkN 2 9) 55 1 1 (single_N 2 9 55 n_2_9_55) (single_N 2 9 56 n_2_9_56)))) (append_all (checkN 2 9) 57 3 25 (append_all (checkN 2 9) 57 1 2 (single_N 2 9 57 n_2_9_57) (append_all (checkN 2 9) 58 1 1 (single_N 2 9 58 n_2_9_58) (single_N 2 9 59 n_2_9_59))) (append_all (checkN 2 9) 60 2 23 (append_all (checkN 2 9) 60 1 1 (single_N 2 9 60 n_2_9_60) (single_N 2 9 61 n_2_9_61)) (append_all (checkN 2 9) 62 1 22 (single_N 2 9 62 n_2_9_62) empty_2_9_63))))))
private theorem k_2_10_11_0 : checkKs 2 10 11 12 8=true := by decide +kernel
private theorem k_2_10_11_8 : checkKs 2 10 11 20 8=true := by decide +kernel
private theorem k_2_10_11_16 : checkKs 2 10 11 28 8=true := by decide +kernel
private theorem k_2_10_11_24 : checkKs 2 10 11 36 8=true := by decide +kernel
private theorem k_2_10_11_32 : checkKs 2 10 11 44 32=true := by decide +kernel
private theorem k_2_10_11_64 : checkKs 2 10 11 76 32=true := by decide +kernel
private theorem k_2_10_11_96 : checkKs 2 10 11 108 32=true := by decide +kernel
private theorem k_2_10_11_128 : checkKs 2 10 11 140 32=true := by decide +kernel
private theorem k_2_10_11_160 : checkKs 2 10 11 172 32=true := by decide +kernel
private theorem k_2_10_11_192 : checkKs 2 10 11 204 32=true := by decide +kernel
private theorem k_2_10_11_224 : checkKs 2 10 11 236 32=true := by decide +kernel
private theorem k_2_10_11_256 : checkKs 2 10 11 268 32=true := by decide +kernel
private theorem k_2_10_11_288 : checkKs 2 10 11 300 32=true := by decide +kernel
private theorem k_2_10_11_320 : checkKs 2 10 11 332 32=true := by decide +kernel
private theorem k_2_10_11_352 : checkKs 2 10 11 364 32=true := by decide +kernel
private theorem k_2_10_11_384 : checkKs 2 10 11 396 32=true := by decide +kernel
private theorem k_2_10_11_416 : checkKs 2 10 11 428 32=true := by decide +kernel
private theorem k_2_10_11_448 : checkKs 2 10 11 460 32=true := by decide +kernel
private theorem k_2_10_11_480 : checkKs 2 10 11 492 32=true := by decide +kernel
private theorem k_2_10_11_512 : checkKs 2 10 11 524 32=true := by decide +kernel
private theorem k_2_10_11_544 : checkKs 2 10 11 556 5=true := by decide +kernel
private theorem n_2_10_11 : checkN 2 10 11=true := by
  change checkKs 2 10 11 12 (cap 2 10 11-11)=true
  rw [show cap 2 10 11-11=549 by decide +kernel]
  exact (append_K 2 10 11 12 224 325 (append_K 2 10 11 12 64 160 (append_K 2 10 11 12 16 48 (append_K 2 10 11 12 8 8 k_2_10_11_0 k_2_10_11_8) (append_K 2 10 11 28 8 40 k_2_10_11_16 (append_K 2 10 11 36 8 32 k_2_10_11_24 k_2_10_11_32))) (append_K 2 10 11 76 64 96 (append_K 2 10 11 76 32 32 k_2_10_11_64 k_2_10_11_96) (append_K 2 10 11 140 32 64 k_2_10_11_128 (append_K 2 10 11 172 32 32 k_2_10_11_160 k_2_10_11_192)))) (append_K 2 10 11 236 160 165 (append_K 2 10 11 236 64 96 (append_K 2 10 11 236 32 32 k_2_10_11_224 k_2_10_11_256) (append_K 2 10 11 300 32 64 k_2_10_11_288 (append_K 2 10 11 332 32 32 k_2_10_11_320 k_2_10_11_352))) (append_K 2 10 11 396 96 69 (append_K 2 10 11 396 32 64 k_2_10_11_384 (append_K 2 10 11 428 32 32 k_2_10_11_416 k_2_10_11_448)) (append_K 2 10 11 492 32 37 k_2_10_11_480 (append_K 2 10 11 524 32 5 k_2_10_11_512 k_2_10_11_544)))))
private theorem k_2_10_12_0 : checkKs 2 10 12 13 8=true := by decide +kernel
private theorem k_2_10_12_8 : checkKs 2 10 12 21 8=true := by decide +kernel
private theorem k_2_10_12_16 : checkKs 2 10 12 29 8=true := by decide +kernel
private theorem k_2_10_12_24 : checkKs 2 10 12 37 8=true := by decide +kernel
private theorem k_2_10_12_32 : checkKs 2 10 12 45 32=true := by decide +kernel
private theorem k_2_10_12_64 : checkKs 2 10 12 77 32=true := by decide +kernel
private theorem k_2_10_12_96 : checkKs 2 10 12 109 32=true := by decide +kernel
private theorem k_2_10_12_128 : checkKs 2 10 12 141 32=true := by decide +kernel
private theorem k_2_10_12_160 : checkKs 2 10 12 173 32=true := by decide +kernel
private theorem k_2_10_12_192 : checkKs 2 10 12 205 20=true := by decide +kernel
private theorem n_2_10_12 : checkN 2 10 12=true := by
  change checkKs 2 10 12 13 (cap 2 10 12-12)=true
  rw [show cap 2 10 12-12=212 by decide +kernel]
  exact (append_K 2 10 12 13 64 148 (append_K 2 10 12 13 16 48 (append_K 2 10 12 13 8 8 k_2_10_12_0 k_2_10_12_8) (append_K 2 10 12 29 8 40 k_2_10_12_16 (append_K 2 10 12 37 8 32 k_2_10_12_24 k_2_10_12_32))) (append_K 2 10 12 77 64 84 (append_K 2 10 12 77 32 32 k_2_10_12_64 k_2_10_12_96) (append_K 2 10 12 141 32 52 k_2_10_12_128 (append_K 2 10 12 173 32 20 k_2_10_12_160 k_2_10_12_192))))
set_option maxRecDepth 12000 in
private theorem n_2_10_13 : checkN 2 10 13=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_10_14 : checkN 2 10 14=true := by decide +kernel
private theorem n_2_10_15 : checkN 2 10 15=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_10_16 : checkN 2 10 16=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_10_17 : checkN 2 10 17=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_10_18 : checkN 2 10 18=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_10_19 : checkN 2 10 19=true := by decide +kernel
private theorem n_2_10_20 : checkN 2 10 20=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_10_21 : checkN 2 10 21=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_10_22 : checkN 2 10 22=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_10_23 : checkN 2 10 23=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_10_24 : checkN 2 10 24=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_10_25 : checkN 2 10 25=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_10_26 : checkN 2 10 26=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_10_27 : checkN 2 10 27=true := by decide +kernel
private theorem n_2_10_28 : checkN 2 10 28=true := by decide +kernel
private theorem n_2_10_29 : checkN 2 10 29=true := by decide +kernel
private theorem n_2_10_30 : checkN 2 10 30=true := by decide +kernel
private theorem n_2_10_31 : checkN 2 10 31=true := by decide +kernel
private theorem n_2_10_32 : checkN 2 10 32=true := by decide +kernel
private theorem n_2_10_33 : checkN 2 10 33=true := by decide +kernel
private theorem n_2_10_34 : checkN 2 10 34=true := by decide +kernel
private theorem n_2_10_35 : checkN 2 10 35=true := by decide +kernel
private theorem n_2_10_36 : checkN 2 10 36=true := by decide +kernel
private theorem n_2_10_37 : checkN 2 10 37=true := by decide +kernel
private theorem n_2_10_38 : checkN 2 10 38=true := by decide +kernel
private theorem n_2_10_39 : checkN 2 10 39=true := by decide +kernel
private theorem n_2_10_40 : checkN 2 10 40=true := by decide +kernel
private theorem n_2_10_41 : checkN 2 10 41=true := by decide +kernel
private theorem n_2_10_42 : checkN 2 10 42=true := by decide +kernel
private theorem n_2_10_43 : checkN 2 10 43=true := by decide +kernel
private theorem n_2_10_44 : checkN 2 10 44=true := by decide +kernel
private theorem n_2_10_45 : checkN 2 10 45=true := by decide +kernel
private theorem n_2_10_46 : checkN 2 10 46=true := by decide +kernel
private theorem empty_2_10_47 : every 47 (checkN 2 10) 10=true := by decide +kernel
theorem certificate_2_10 : checkM 2 10=true := by
  change every 11 (checkN 2 10) (max (2*10) (14*quickPhi 10)-10)=true
  rw [show max (2*10) (14*quickPhi 10)-10=46 by decide +kernel]
  exact (append_all (checkN 2 10) 11 18 28 (append_all (checkN 2 10) 11 9 9 (append_all (checkN 2 10) 11 4 5 (append_all (checkN 2 10) 11 2 2 (append_all (checkN 2 10) 11 1 1 (single_N 2 10 11 n_2_10_11) (single_N 2 10 12 n_2_10_12)) (append_all (checkN 2 10) 13 1 1 (single_N 2 10 13 n_2_10_13) (single_N 2 10 14 n_2_10_14))) (append_all (checkN 2 10) 15 2 3 (append_all (checkN 2 10) 15 1 1 (single_N 2 10 15 n_2_10_15) (single_N 2 10 16 n_2_10_16)) (append_all (checkN 2 10) 17 1 2 (single_N 2 10 17 n_2_10_17) (append_all (checkN 2 10) 18 1 1 (single_N 2 10 18 n_2_10_18) (single_N 2 10 19 n_2_10_19))))) (append_all (checkN 2 10) 20 4 5 (append_all (checkN 2 10) 20 2 2 (append_all (checkN 2 10) 20 1 1 (single_N 2 10 20 n_2_10_20) (single_N 2 10 21 n_2_10_21)) (append_all (checkN 2 10) 22 1 1 (single_N 2 10 22 n_2_10_22) (single_N 2 10 23 n_2_10_23))) (append_all (checkN 2 10) 24 2 3 (append_all (checkN 2 10) 24 1 1 (single_N 2 10 24 n_2_10_24) (single_N 2 10 25 n_2_10_25)) (append_all (checkN 2 10) 26 1 2 (single_N 2 10 26 n_2_10_26) (append_all (checkN 2 10) 27 1 1 (single_N 2 10 27 n_2_10_27) (single_N 2 10 28 n_2_10_28)))))) (append_all (checkN 2 10) 29 9 19 (append_all (checkN 2 10) 29 4 5 (append_all (checkN 2 10) 29 2 2 (append_all (checkN 2 10) 29 1 1 (single_N 2 10 29 n_2_10_29) (single_N 2 10 30 n_2_10_30)) (append_all (checkN 2 10) 31 1 1 (single_N 2 10 31 n_2_10_31) (single_N 2 10 32 n_2_10_32))) (append_all (checkN 2 10) 33 2 3 (append_all (checkN 2 10) 33 1 1 (single_N 2 10 33 n_2_10_33) (single_N 2 10 34 n_2_10_34)) (append_all (checkN 2 10) 35 1 2 (single_N 2 10 35 n_2_10_35) (append_all (checkN 2 10) 36 1 1 (single_N 2 10 36 n_2_10_36) (single_N 2 10 37 n_2_10_37))))) (append_all (checkN 2 10) 38 5 14 (append_all (checkN 2 10) 38 2 3 (append_all (checkN 2 10) 38 1 1 (single_N 2 10 38 n_2_10_38) (single_N 2 10 39 n_2_10_39)) (append_all (checkN 2 10) 40 1 2 (single_N 2 10 40 n_2_10_40) (append_all (checkN 2 10) 41 1 1 (single_N 2 10 41 n_2_10_41) (single_N 2 10 42 n_2_10_42)))) (append_all (checkN 2 10) 43 2 12 (append_all (checkN 2 10) 43 1 1 (single_N 2 10 43 n_2_10_43) (single_N 2 10 44 n_2_10_44)) (append_all (checkN 2 10) 45 1 11 (single_N 2 10 45 n_2_10_45) (append_all (checkN 2 10) 46 1 10 (single_N 2 10 46 n_2_10_46) empty_2_10_47))))))
set_option maxRecDepth 12000 in
private theorem n_2_11_12 : checkN 2 11 12=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_11_13 : checkN 2 11 13=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_11_14 : checkN 2 11 14=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_11_15 : checkN 2 11 15=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_11_16 : checkN 2 11 16=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_11_17 : checkN 2 11 17=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_11_18 : checkN 2 11 18=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_11_19 : checkN 2 11 19=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_11_20 : checkN 2 11 20=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_11_21 : checkN 2 11 21=true := by decide +kernel
private theorem n_2_11_22 : checkN 2 11 22=true := by decide +kernel
private theorem n_2_11_23 : checkN 2 11 23=true := by decide +kernel
private theorem n_2_11_24 : checkN 2 11 24=true := by decide +kernel
private theorem n_2_11_25 : checkN 2 11 25=true := by decide +kernel
private theorem n_2_11_26 : checkN 2 11 26=true := by decide +kernel
private theorem n_2_11_27 : checkN 2 11 27=true := by decide +kernel
private theorem n_2_11_28 : checkN 2 11 28=true := by decide +kernel
private theorem n_2_11_29 : checkN 2 11 29=true := by decide +kernel
private theorem n_2_11_30 : checkN 2 11 30=true := by decide +kernel
private theorem n_2_11_31 : checkN 2 11 31=true := by decide +kernel
private theorem n_2_11_32 : checkN 2 11 32=true := by decide +kernel
private theorem n_2_11_33 : checkN 2 11 33=true := by decide +kernel
private theorem n_2_11_34 : checkN 2 11 34=true := by decide +kernel
private theorem n_2_11_35 : checkN 2 11 35=true := by decide +kernel
private theorem n_2_11_36 : checkN 2 11 36=true := by decide +kernel
private theorem n_2_11_37 : checkN 2 11 37=true := by decide +kernel
private theorem n_2_11_38 : checkN 2 11 38=true := by decide +kernel
private theorem empty_2_11_39 : every 39 (checkN 2 11) 102=true := by decide +kernel
theorem certificate_2_11 : checkM 2 11=true := by
  change every 12 (checkN 2 11) (max (2*11) (14*quickPhi 11)-11)=true
  rw [show max (2*11) (14*quickPhi 11)-11=129 by decide +kernel]
  exact (append_all (checkN 2 11) 12 14 115 (append_all (checkN 2 11) 12 7 7 (append_all (checkN 2 11) 12 3 4 (append_all (checkN 2 11) 12 1 2 (single_N 2 11 12 n_2_11_12) (append_all (checkN 2 11) 13 1 1 (single_N 2 11 13 n_2_11_13) (single_N 2 11 14 n_2_11_14))) (append_all (checkN 2 11) 15 2 2 (append_all (checkN 2 11) 15 1 1 (single_N 2 11 15 n_2_11_15) (single_N 2 11 16 n_2_11_16)) (append_all (checkN 2 11) 17 1 1 (single_N 2 11 17 n_2_11_17) (single_N 2 11 18 n_2_11_18)))) (append_all (checkN 2 11) 19 3 4 (append_all (checkN 2 11) 19 1 2 (single_N 2 11 19 n_2_11_19) (append_all (checkN 2 11) 20 1 1 (single_N 2 11 20 n_2_11_20) (single_N 2 11 21 n_2_11_21))) (append_all (checkN 2 11) 22 2 2 (append_all (checkN 2 11) 22 1 1 (single_N 2 11 22 n_2_11_22) (single_N 2 11 23 n_2_11_23)) (append_all (checkN 2 11) 24 1 1 (single_N 2 11 24 n_2_11_24) (single_N 2 11 25 n_2_11_25))))) (append_all (checkN 2 11) 26 7 108 (append_all (checkN 2 11) 26 3 4 (append_all (checkN 2 11) 26 1 2 (single_N 2 11 26 n_2_11_26) (append_all (checkN 2 11) 27 1 1 (single_N 2 11 27 n_2_11_27) (single_N 2 11 28 n_2_11_28))) (append_all (checkN 2 11) 29 2 2 (append_all (checkN 2 11) 29 1 1 (single_N 2 11 29 n_2_11_29) (single_N 2 11 30 n_2_11_30)) (append_all (checkN 2 11) 31 1 1 (single_N 2 11 31 n_2_11_31) (single_N 2 11 32 n_2_11_32)))) (append_all (checkN 2 11) 33 3 105 (append_all (checkN 2 11) 33 1 2 (single_N 2 11 33 n_2_11_33) (append_all (checkN 2 11) 34 1 1 (single_N 2 11 34 n_2_11_34) (single_N 2 11 35 n_2_11_35))) (append_all (checkN 2 11) 36 2 103 (append_all (checkN 2 11) 36 1 1 (single_N 2 11 36 n_2_11_36) (single_N 2 11 37 n_2_11_37)) (append_all (checkN 2 11) 38 1 102 (single_N 2 11 38 n_2_11_38) empty_2_11_39)))))
set_option maxRecDepth 12000 in
private theorem n_2_12_13 : checkN 2 12 13=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_12_14 : checkN 2 12 14=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_12_15 : checkN 2 12 15=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_12_16 : checkN 2 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_12_17 : checkN 2 12 17=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_12_18 : checkN 2 12 18=true := by decide +kernel
private theorem n_2_12_19 : checkN 2 12 19=true := by decide +kernel
private theorem n_2_12_20 : checkN 2 12 20=true := by decide +kernel
private theorem n_2_12_21 : checkN 2 12 21=true := by decide +kernel
private theorem n_2_12_22 : checkN 2 12 22=true := by decide +kernel
private theorem n_2_12_23 : checkN 2 12 23=true := by decide +kernel
private theorem n_2_12_24 : checkN 2 12 24=true := by decide +kernel
private theorem n_2_12_25 : checkN 2 12 25=true := by decide +kernel
private theorem n_2_12_26 : checkN 2 12 26=true := by decide +kernel
private theorem n_2_12_27 : checkN 2 12 27=true := by decide +kernel
private theorem n_2_12_28 : checkN 2 12 28=true := by decide +kernel
private theorem n_2_12_29 : checkN 2 12 29=true := by decide +kernel
private theorem n_2_12_30 : checkN 2 12 30=true := by decide +kernel
private theorem n_2_12_31 : checkN 2 12 31=true := by decide +kernel
private theorem n_2_12_32 : checkN 2 12 32=true := by decide +kernel
private theorem n_2_12_33 : checkN 2 12 33=true := by decide +kernel
private theorem empty_2_12_34 : every 34 (checkN 2 12) 23=true := by decide +kernel
theorem certificate_2_12 : checkM 2 12=true := by
  change every 13 (checkN 2 12) (max (2*12) (14*quickPhi 12)-12)=true
  rw [show max (2*12) (14*quickPhi 12)-12=44 by decide +kernel]
  exact (append_all (checkN 2 12) 13 11 33 (append_all (checkN 2 12) 13 5 6 (append_all (checkN 2 12) 13 2 3 (append_all (checkN 2 12) 13 1 1 (single_N 2 12 13 n_2_12_13) (single_N 2 12 14 n_2_12_14)) (append_all (checkN 2 12) 15 1 2 (single_N 2 12 15 n_2_12_15) (append_all (checkN 2 12) 16 1 1 (single_N 2 12 16 n_2_12_16) (single_N 2 12 17 n_2_12_17)))) (append_all (checkN 2 12) 18 3 3 (append_all (checkN 2 12) 18 1 2 (single_N 2 12 18 n_2_12_18) (append_all (checkN 2 12) 19 1 1 (single_N 2 12 19 n_2_12_19) (single_N 2 12 20 n_2_12_20))) (append_all (checkN 2 12) 21 1 2 (single_N 2 12 21 n_2_12_21) (append_all (checkN 2 12) 22 1 1 (single_N 2 12 22 n_2_12_22) (single_N 2 12 23 n_2_12_23))))) (append_all (checkN 2 12) 24 5 28 (append_all (checkN 2 12) 24 2 3 (append_all (checkN 2 12) 24 1 1 (single_N 2 12 24 n_2_12_24) (single_N 2 12 25 n_2_12_25)) (append_all (checkN 2 12) 26 1 2 (single_N 2 12 26 n_2_12_26) (append_all (checkN 2 12) 27 1 1 (single_N 2 12 27 n_2_12_27) (single_N 2 12 28 n_2_12_28)))) (append_all (checkN 2 12) 29 3 25 (append_all (checkN 2 12) 29 1 2 (single_N 2 12 29 n_2_12_29) (append_all (checkN 2 12) 30 1 1 (single_N 2 12 30 n_2_12_30) (single_N 2 12 31 n_2_12_31))) (append_all (checkN 2 12) 32 1 24 (single_N 2 12 32 n_2_12_32) (append_all (checkN 2 12) 33 1 23 (single_N 2 12 33 n_2_12_33) empty_2_12_34)))))
set_option maxRecDepth 12000 in
private theorem n_2_13_14 : checkN 2 13 14=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_13_15 : checkN 2 13 15=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem n_2_13_16 : checkN 2 13 16=true := by decide +kernel
private theorem n_2_13_17 : checkN 2 13 17=true := by decide +kernel
private theorem n_2_13_18 : checkN 2 13 18=true := by decide +kernel
private theorem n_2_13_19 : checkN 2 13 19=true := by decide +kernel
private theorem n_2_13_20 : checkN 2 13 20=true := by decide +kernel
private theorem n_2_13_21 : checkN 2 13 21=true := by decide +kernel
private theorem n_2_13_22 : checkN 2 13 22=true := by decide +kernel
private theorem n_2_13_23 : checkN 2 13 23=true := by decide +kernel
private theorem n_2_13_24 : checkN 2 13 24=true := by decide +kernel
private theorem n_2_13_25 : checkN 2 13 25=true := by decide +kernel
private theorem n_2_13_26 : checkN 2 13 26=true := by decide +kernel
private theorem n_2_13_27 : checkN 2 13 27=true := by decide +kernel
private theorem n_2_13_28 : checkN 2 13 28=true := by decide +kernel
private theorem n_2_13_29 : checkN 2 13 29=true := by decide +kernel
private theorem empty_2_13_30 : every 30 (checkN 2 13) 139=true := by decide +kernel
theorem certificate_2_13 : checkM 2 13=true := by
  change every 14 (checkN 2 13) (max (2*13) (14*quickPhi 13)-13)=true
  rw [show max (2*13) (14*quickPhi 13)-13=155 by decide +kernel]
  exact (append_all (checkN 2 13) 14 8 147 (append_all (checkN 2 13) 14 4 4 (append_all (checkN 2 13) 14 2 2 (append_all (checkN 2 13) 14 1 1 (single_N 2 13 14 n_2_13_14) (single_N 2 13 15 n_2_13_15)) (append_all (checkN 2 13) 16 1 1 (single_N 2 13 16 n_2_13_16) (single_N 2 13 17 n_2_13_17))) (append_all (checkN 2 13) 18 2 2 (append_all (checkN 2 13) 18 1 1 (single_N 2 13 18 n_2_13_18) (single_N 2 13 19 n_2_13_19)) (append_all (checkN 2 13) 20 1 1 (single_N 2 13 20 n_2_13_20) (single_N 2 13 21 n_2_13_21)))) (append_all (checkN 2 13) 22 4 143 (append_all (checkN 2 13) 22 2 2 (append_all (checkN 2 13) 22 1 1 (single_N 2 13 22 n_2_13_22) (single_N 2 13 23 n_2_13_23)) (append_all (checkN 2 13) 24 1 1 (single_N 2 13 24 n_2_13_24) (single_N 2 13 25 n_2_13_25))) (append_all (checkN 2 13) 26 2 141 (append_all (checkN 2 13) 26 1 1 (single_N 2 13 26 n_2_13_26) (single_N 2 13 27 n_2_13_27)) (append_all (checkN 2 13) 28 1 140 (single_N 2 13 28 n_2_13_28) (append_all (checkN 2 13) 29 1 139 (single_N 2 13 29 n_2_13_29) empty_2_13_30)))))
set_option maxRecDepth 12000 in
private theorem n_2_14_15 : checkN 2 14 15=true := by decide +kernel
private theorem n_2_14_16 : checkN 2 14 16=true := by decide +kernel
private theorem n_2_14_17 : checkN 2 14 17=true := by decide +kernel
private theorem n_2_14_18 : checkN 2 14 18=true := by decide +kernel
private theorem n_2_14_19 : checkN 2 14 19=true := by decide +kernel
private theorem n_2_14_20 : checkN 2 14 20=true := by decide +kernel
private theorem n_2_14_21 : checkN 2 14 21=true := by decide +kernel
private theorem n_2_14_22 : checkN 2 14 22=true := by decide +kernel
private theorem n_2_14_23 : checkN 2 14 23=true := by decide +kernel
private theorem n_2_14_24 : checkN 2 14 24=true := by decide +kernel
private theorem n_2_14_25 : checkN 2 14 25=true := by decide +kernel
private theorem n_2_14_26 : checkN 2 14 26=true := by decide +kernel
private theorem n_2_14_27 : checkN 2 14 27=true := by decide +kernel
private theorem empty_2_14_28 : every 28 (checkN 2 14) 57=true := by decide +kernel
theorem certificate_2_14 : checkM 2 14=true := by
  change every 15 (checkN 2 14) (max (2*14) (14*quickPhi 14)-14)=true
  rw [show max (2*14) (14*quickPhi 14)-14=70 by decide +kernel]
  exact (append_all (checkN 2 14) 15 7 63 (append_all (checkN 2 14) 15 3 4 (append_all (checkN 2 14) 15 1 2 (single_N 2 14 15 n_2_14_15) (append_all (checkN 2 14) 16 1 1 (single_N 2 14 16 n_2_14_16) (single_N 2 14 17 n_2_14_17))) (append_all (checkN 2 14) 18 2 2 (append_all (checkN 2 14) 18 1 1 (single_N 2 14 18 n_2_14_18) (single_N 2 14 19 n_2_14_19)) (append_all (checkN 2 14) 20 1 1 (single_N 2 14 20 n_2_14_20) (single_N 2 14 21 n_2_14_21)))) (append_all (checkN 2 14) 22 3 60 (append_all (checkN 2 14) 22 1 2 (single_N 2 14 22 n_2_14_22) (append_all (checkN 2 14) 23 1 1 (single_N 2 14 23 n_2_14_23) (single_N 2 14 24 n_2_14_24))) (append_all (checkN 2 14) 25 2 58 (append_all (checkN 2 14) 25 1 1 (single_N 2 14 25 n_2_14_25) (single_N 2 14 26 n_2_14_26)) (append_all (checkN 2 14) 27 1 57 (single_N 2 14 27 n_2_14_27) empty_2_14_28))))
private theorem n_2_15_16 : checkN 2 15 16=true := by decide +kernel
private theorem n_2_15_17 : checkN 2 15 17=true := by decide +kernel
private theorem n_2_15_18 : checkN 2 15 18=true := by decide +kernel
private theorem n_2_15_19 : checkN 2 15 19=true := by decide +kernel
private theorem n_2_15_20 : checkN 2 15 20=true := by decide +kernel
private theorem n_2_15_21 : checkN 2 15 21=true := by decide +kernel
private theorem n_2_15_22 : checkN 2 15 22=true := by decide +kernel
private theorem n_2_15_23 : checkN 2 15 23=true := by decide +kernel
private theorem n_2_15_24 : checkN 2 15 24=true := by decide +kernel
private theorem n_2_15_25 : checkN 2 15 25=true := by decide +kernel
private theorem empty_2_15_26 : every 26 (checkN 2 15) 87=true := by decide +kernel
theorem certificate_2_15 : checkM 2 15=true := by
  change every 16 (checkN 2 15) (max (2*15) (14*quickPhi 15)-15)=true
  rw [show max (2*15) (14*quickPhi 15)-15=97 by decide +kernel]
  exact (append_all (checkN 2 15) 16 5 92 (append_all (checkN 2 15) 16 2 3 (append_all (checkN 2 15) 16 1 1 (single_N 2 15 16 n_2_15_16) (single_N 2 15 17 n_2_15_17)) (append_all (checkN 2 15) 18 1 2 (single_N 2 15 18 n_2_15_18) (append_all (checkN 2 15) 19 1 1 (single_N 2 15 19 n_2_15_19) (single_N 2 15 20 n_2_15_20)))) (append_all (checkN 2 15) 21 3 89 (append_all (checkN 2 15) 21 1 2 (single_N 2 15 21 n_2_15_21) (append_all (checkN 2 15) 22 1 1 (single_N 2 15 22 n_2_15_22) (single_N 2 15 23 n_2_15_23))) (append_all (checkN 2 15) 24 1 88 (single_N 2 15 24 n_2_15_24) (append_all (checkN 2 15) 25 1 87 (single_N 2 15 25 n_2_15_25) empty_2_15_26))))
private theorem n_2_16_17 : checkN 2 16 17=true := by decide +kernel
private theorem n_2_16_18 : checkN 2 16 18=true := by decide +kernel
private theorem n_2_16_19 : checkN 2 16 19=true := by decide +kernel
private theorem n_2_16_20 : checkN 2 16 20=true := by decide +kernel
private theorem n_2_16_21 : checkN 2 16 21=true := by decide +kernel
private theorem n_2_16_22 : checkN 2 16 22=true := by decide +kernel
private theorem n_2_16_23 : checkN 2 16 23=true := by decide +kernel
private theorem n_2_16_24 : checkN 2 16 24=true := by decide +kernel
private theorem empty_2_16_25 : every 25 (checkN 2 16) 88=true := by decide +kernel
theorem certificate_2_16 : checkM 2 16=true := by
  change every 17 (checkN 2 16) (max (2*16) (14*quickPhi 16)-16)=true
  rw [show max (2*16) (14*quickPhi 16)-16=96 by decide +kernel]
  exact (append_all (checkN 2 16) 17 4 92 (append_all (checkN 2 16) 17 2 2 (append_all (checkN 2 16) 17 1 1 (single_N 2 16 17 n_2_16_17) (single_N 2 16 18 n_2_16_18)) (append_all (checkN 2 16) 19 1 1 (single_N 2 16 19 n_2_16_19) (single_N 2 16 20 n_2_16_20))) (append_all (checkN 2 16) 21 2 90 (append_all (checkN 2 16) 21 1 1 (single_N 2 16 21 n_2_16_21) (single_N 2 16 22 n_2_16_22)) (append_all (checkN 2 16) 23 1 89 (single_N 2 16 23 n_2_16_23) (append_all (checkN 2 16) 24 1 88 (single_N 2 16 24 n_2_16_24) empty_2_16_25))))
private theorem n_2_17_18 : checkN 2 17 18=true := by decide +kernel
private theorem n_2_17_19 : checkN 2 17 19=true := by decide +kernel
private theorem n_2_17_20 : checkN 2 17 20=true := by decide +kernel
private theorem n_2_17_21 : checkN 2 17 21=true := by decide +kernel
private theorem n_2_17_22 : checkN 2 17 22=true := by decide +kernel
private theorem n_2_17_23 : checkN 2 17 23=true := by decide +kernel
private theorem empty_2_17_24 : every 24 (checkN 2 17) 201=true := by decide +kernel
theorem certificate_2_17 : checkM 2 17=true := by
  change every 18 (checkN 2 17) (max (2*17) (14*quickPhi 17)-17)=true
  rw [show max (2*17) (14*quickPhi 17)-17=207 by decide +kernel]
  exact (append_all (checkN 2 17) 18 3 204 (append_all (checkN 2 17) 18 1 2 (single_N 2 17 18 n_2_17_18) (append_all (checkN 2 17) 19 1 1 (single_N 2 17 19 n_2_17_19) (single_N 2 17 20 n_2_17_20))) (append_all (checkN 2 17) 21 2 202 (append_all (checkN 2 17) 21 1 1 (single_N 2 17 21 n_2_17_21) (single_N 2 17 22 n_2_17_22)) (append_all (checkN 2 17) 23 1 201 (single_N 2 17 23 n_2_17_23) empty_2_17_24)))
private theorem n_2_18_19 : checkN 2 18 19=true := by decide +kernel
private theorem n_2_18_20 : checkN 2 18 20=true := by decide +kernel
private theorem n_2_18_21 : checkN 2 18 21=true := by decide +kernel
private theorem n_2_18_22 : checkN 2 18 22=true := by decide +kernel
private theorem empty_2_18_23 : every 23 (checkN 2 18) 62=true := by decide +kernel
theorem certificate_2_18 : checkM 2 18=true := by
  change every 19 (checkN 2 18) (max (2*18) (14*quickPhi 18)-18)=true
  rw [show max (2*18) (14*quickPhi 18)-18=66 by decide +kernel]
  exact (append_all (checkN 2 18) 19 2 64 (append_all (checkN 2 18) 19 1 1 (single_N 2 18 19 n_2_18_19) (single_N 2 18 20 n_2_18_20)) (append_all (checkN 2 18) 21 1 63 (single_N 2 18 21 n_2_18_21) (append_all (checkN 2 18) 22 1 62 (single_N 2 18 22 n_2_18_22) empty_2_18_23)))
private theorem n_2_19_20 : checkN 2 19 20=true := by decide +kernel
private theorem n_2_19_21 : checkN 2 19 21=true := by decide +kernel
private theorem empty_2_19_22 : every 22 (checkN 2 19) 231=true := by decide +kernel
theorem certificate_2_19 : checkM 2 19=true := by
  change every 20 (checkN 2 19) (max (2*19) (14*quickPhi 19)-19)=true
  rw [show max (2*19) (14*quickPhi 19)-19=233 by decide +kernel]
  exact (append_all (checkN 2 19) 20 1 232 (single_N 2 19 20 n_2_19_20) (append_all (checkN 2 19) 21 1 231 (single_N 2 19 21 n_2_19_21) empty_2_19_22))
private theorem n_2_20_21 : checkN 2 20 21=true := by decide +kernel
private theorem empty_2_20_22 : every 22 (checkN 2 20) 91=true := by decide +kernel
theorem certificate_2_20 : checkM 2 20=true := by
  change every 21 (checkN 2 20) (max (2*20) (14*quickPhi 20)-20)=true
  rw [show max (2*20) (14*quickPhi 20)-20=92 by decide +kernel]
  exact (append_all (checkN 2 20) 21 1 91 (single_N 2 20 21 n_2_20_21) empty_2_20_22)
-- End finite order certificates.
end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145
theorem finite_checks (h m : ℕ) (halign : h=1 ∨ h=2) (hlo : 3 ≤ m) (hhi : m ≤ 20) :
    checkM h m=true := by
  rcases halign with rfl|rfl
  · interval_cases m
    · exact certificate_1_3
    · exact certificate_1_4
    · exact certificate_1_5
    · exact certificate_1_6
    · exact certificate_1_7
    · exact certificate_1_8
    · exact certificate_1_9
    · exact certificate_1_10
    · exact certificate_1_11
    · exact certificate_1_12
    · exact certificate_1_13
    · exact certificate_1_14
    · exact certificate_1_15
    · exact certificate_1_16
    · exact certificate_1_17
    · exact certificate_1_18
    · exact certificate_1_19
    · exact certificate_1_20
  · interval_cases m
    · exact certificate_2_3
    · exact certificate_2_4
    · exact certificate_2_5
    · exact certificate_2_6
    · exact certificate_2_7
    · exact certificate_2_8
    · exact certificate_2_9
    · exact certificate_2_10
    · exact certificate_2_11
    · exact certificate_2_12
    · exact certificate_2_13
    · exact certificate_2_14
    · exact certificate_2_15
    · exact certificate_2_16
    · exact certificate_2_17
    · exact certificate_2_18
    · exact certificate_2_19
    · exact certificate_2_20

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145
open Finset

theorem no_three_sides (h : ℕ) (hh : h=1 ∨ h=2) : noTriple h := by
  apply no_triple_of_restriction h hh
  · intro m n k i j l
    exact normalize_bounds h m n k i j l hh
  · intro m h₁ h₂
    exact finite_checks h m hh h₁ h₂

theorem vertex_result : noTriple 1 ∧ ∀ N : ℕ, 3≤N →
    (crossingSet 1 N).ncard=2*∑ mk ∈ orderPairs N, (mk.1-mk.1.gcd mk.2) := by
  have hn := no_three_sides 1 (Or.inl rfl)
  exact ⟨hn,fun N _ => by simpa using count_with_noTriple 1 N (Or.inl rfl) hn⟩

theorem midpoint_result : noTriple 2 ∧ ∀ N : ℕ, 3≤N →
    (crossingSet 2 N).ncard=2*∑ mk ∈ orderPairs N, (mk.1-
      (if mk.1.factorization 2=mk.2.factorization 2 then mk.1.gcd mk.2 else 0)) := by
  have hn := no_three_sides 2 (Or.inr rfl)
  exact ⟨hn,fun N _ => by simpa using count_with_noTriple 2 N (Or.inr rfl) hn⟩

end OMA.S_oeis_a399145

namespace OMA.S_oeis_a399145

theorem result : Statement := vertex_result

end OMA.S_oeis_a399145

theorem OMA.solution : type_of% @OMA.S_oeis_a399145.main := OMA.S_oeis_a399145.result
