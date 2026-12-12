import OMAReductions.R_oeis_a048820_R1_H3_R18
/-! Finite signed rational interval certificates for lower fixed-point uniqueness. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.CenterGrowth
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Bisection
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.MixedGrowth
end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.RunGrowth
end MinkowskiSeparation.RunGrowth
namespace MinkowskiSeparation.Jump
end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.MixedGrowth.Chords
end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiConstruction
end MinkowskiConstruction
namespace CapturedTuple
end CapturedTuple
namespace MinkowskiSeparation.Strong
end MinkowskiSeparation.Strong
namespace MinkowskiLocalSlopes.Mesh.Blocks
end MinkowskiLocalSlopes.Mesh.Blocks
namespace MinkowskiLocalSlopes.Mesh
end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh.Orbit
end MinkowskiLocalSlopes.Mesh.Orbit

-- RationalOrbit
open private OMA.R_oeis_a048820_R1.right_branch from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
/-- Integer numerator and binary denominator exponent of the image of p/q. -/
def question (p q : ℕ) : ℕ×ℕ :=
  if p=0 then (0,0) else if q≤p then (1,0) else if 2*p≤q then
    let d:=question p (q-p)
    (d.1,d.2+1)
  else
    let d:=question (2*p-q) p
    (2^d.2+d.1,d.2+1)
termination_by q
decreasing_by all_goals omega
noncomputable def dyad (v : ℕ×ℕ) : ℝ := (v.1:ℝ)/2^v.2
theorem question_eq {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) (p q : ℕ) (qp : 0<q) (le : p≤q) :
    f ((p:ℝ)/q)=dyad (question p q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih=>
    rw [question]
    split
    · rename_i z;subst p
      simp [dyad,hf.2.1]
    split
    · rename_i l
      have e : p=q := by omega
      subst p
      simp [dyad,Nat.ne_of_gt qp,hf.2.2.1]
    rename_i pq
    have ppos : 0<p := by omega
    have pR : (0:ℝ)<p := by exact_mod_cast ppos
    have qR : (0:ℝ)<q := by exact_mod_cast qp
    split
    · rename_i lower
      have less : q-p<q := by omega
      have pos : 0<q-p := by omega
      have cast : ((q-p:ℕ):ℝ)=(q:ℝ)-p := Nat.cast_sub le
      have pqr : (0:ℝ)<q-p := sub_pos.mpr (by exact_mod_cast (show p<q by omega))
      let v:=(p:ℝ)/(q-p:ℕ)
      have in_ : v∈Icc (0:ℝ) 1 := ⟨by dsimp [v];positivity,(div_le_one (by exact_mod_cast pos)).mpr (by exact_mod_cast (show p≤q-p by omega))⟩
      have domain : v/(1+v)=(p:ℝ)/q := by
        dsimp [v];rw [cast];field_simp [pqr.ne'];ring
      have left:=hf.2.2.2.2 v in_
      rw [domain] at left
      have u:=ih (q-p) less p pos (by omega)
      change f v=_ at u
      rw [left,u]
      dsimp [dyad]
      rw [pow_succ,div_div]
    · have other : 2*p-q≤p := by omega
      have fit : q≤2*p := by omega
      let v:=((2*p-q:ℕ):ℝ)/p
      have in_ : v∈Icc (0:ℝ) 1 := ⟨by dsimp [v];positivity,(div_le_one pR).mpr (by exact_mod_cast other)⟩
      have domain : 1/(2-v)=(p:ℝ)/q := by
        dsimp [v];rw [Nat.cast_sub fit,Nat.cast_mul,Nat.cast_ofNat]
        field_simp [pR.ne',qR.ne'] <;> ring <;> simp [qR.ne']
      have right:=(OMA.R_oeis_a048820_R1.right_branch hf in_).2
      rw [domain] at right
      have u:=ih p (by omega) _ ppos other
      change f v=_ at u
      rw [right,u]
      dsimp [dyad];push_cast
      rw [pow_succ]
      field_simp
end MinkowskiLocalSlopes.Mesh.Orbit

-- RationalDriftArcs
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
open scoped Topology
noncomputable def driftArc (f:ℝ→ℝ) (r:ℚ):Set ℝ:=
  if (r:ℝ)∈Icc (0:ℝ) 1 then Ioo (r:ℝ) (f r) ∪ Ioo (f r) (r:ℝ) else ∅
noncomputable def signedArc (f:ℝ→ℝ) (Q:ℕ) (right:Bool) (v:ℕ×ℕ):Set ℝ:=
  let r:=(v.1:ℝ)/v.2
  let w:=1/(v.2:ℝ)^2
  if Q < v.2 ∧ v.1≤v.2 then
    if right then (if r<f r then Ioo (r-w) r else ∅)
    else (if f r<r then Ioo r (r+w) else ∅)
  else ∅
noncomputable def sidedArc (f:ℝ→ℝ) (Q:ℕ) (right:Bool):ℚ⊕(ℕ×ℕ)→Set ℝ
  | .inl r=>driftArc f r
  | .inr v=>signedArc f Q right v
end MinkowskiSeparation.MixedGrowth.Chords

-- TwoSidedFiniteCriterion
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def signedCover (f:ℝ→ℝ) (Q:ℕ) (dir:Bool):Prop:=
  ∃ S:Finset (ℚ⊕(ℕ×ℕ)),Icc (5/12:ℝ) (3/7) ⊆ ⋃ v∈S,sidedArc f Q dir v
end MinkowskiSeparation.MixedGrowth.Chords

-- RationalArcBoundaries
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def rationalBoundary (U:Set ℝ):Prop:=∀ x:ℝ,Irrational x → x∈closure U → x∈U
theorem rational_open_interval (a b:ℚ):rationalBoundary (Ioo (a:ℝ) (b:ℝ)):=by
  intro x irr near
  have h:=closure_minimal (Ioo_subset_Icc_self (a:=(a:ℝ)) (b:=(b:ℝ))) isClosed_Icc near
  exact ⟨h.1.lt_of_ne (fun eq=>irr ⟨a,eq⟩),h.2.lt_of_ne (fun eq=>irr ⟨b,eq.symm⟩)⟩
theorem boundary_union {U V:Set ℝ} (a:rationalBoundary U) (b:rationalBoundary V):rationalBoundary (U∪V):=by
  intro x irr hit;rw [closure_union] at hit
  exact hit.elim (fun h=>Or.inl (a x irr h)) (fun h=>Or.inr (b x irr h))
theorem boundary_empty:rationalBoundary ∅:=by simp [rationalBoundary]
theorem rational_value {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {r:ℚ} (unit:(r:ℝ)∈Icc (0:ℝ) 1):
    ∃ s:ℚ,(s:ℝ)=f (r:ℝ):=by
  let a:=r.num.toNat
  let b:=r.den
  have rat:0≤r:=by exact_mod_cast unit.1
  have num:0≤r.num:=Rat.num_nonneg.mpr rat
  have B:0<(b:ℝ):=by exact_mod_cast r.pos
  have same:(r:ℝ)=(a:ℝ)/b:=by
    have ca:(r.num.toNat:ℝ)=(r.num:ℝ):=by exact_mod_cast (Int.toNat_of_nonneg num)
    rw [Rat.cast_def];dsimp[a,b];rw [ca]
  have fit:a≤b:=by exact_mod_cast (div_le_one B).mp (same ▸ unit.2)
  rw [same,Orbit.question_eq hf a b r.pos fit]
  exact ⟨((Orbit.question a b).1:ℚ)/2^(Orbit.question a b).2,by push_cast;rfl⟩
theorem sided_rational_boundary {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (Q:ℕ) (dir:Bool) (v:ℚ⊕(ℕ×ℕ)):
    rationalBoundary (sidedArc f Q dir v):=by
  cases v with
  | inl r=>
    change rationalBoundary (driftArc f r)
    unfold driftArc
    split <;> rename_i ok
    · obtain ⟨s,eq⟩:=rational_value hf ok
      rw [←eq];exact boundary_union (rational_open_interval r s) (rational_open_interval s r)
    · exact boundary_empty
  | inr v=>
    obtain ⟨p,q⟩:=v
    change rationalBoundary (signedArc f Q dir (p,q))
    unfold signedArc;dsimp only;split
    · cases dir with
      | false=>
        simp only [Bool.false_eq_true,if_false]
        split
        · have I:=rational_open_interval ((p:ℚ)/q) ((p:ℚ)/q+1/(q:ℚ)^2)
          push_cast at I
          exact I
        · exact boundary_empty
      | true=>
        simp only [if_true]
        split
        · have I:=rational_open_interval ((p:ℚ)/q-1/(q:ℚ)^2) ((p:ℚ)/q)
          push_cast at I
          exact I
        · exact boundary_empty
    · exact boundary_empty
end MinkowskiSeparation.MixedGrowth.Chords

-- RationalOnlySignedCovers
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem rational_lifts_finite {ι:Type*} (U:ι→Set ℝ) (S:Finset ι) (bound:∀ v∈S,rationalBoundary (U v))
    {a b:ℚ} (test:∀ r∈Icc a b,∃ v∈S,(r:ℝ)∈U v):
    Icc (a:ℝ) (b:ℝ) ⊆ ⋃ v∈S,U v:=by
  intro x wx
  by_cases irr:Irrational x
  · have high:x < (b:ℝ):=wx.2.lt_of_ne (fun eq=>irr ⟨b,eq.symm⟩)
    have near:x∈closure (⋃ v∈S,U v):=by
      apply Metric.mem_closure_iff.mpr
      intro e ep
      have span:x < min (b:ℝ) (x+e):=lt_min high (by linarith only [ep])
      obtain ⟨r,xr,up⟩:=exists_rat_btwn span
      obtain ⟨rb,re⟩:=lt_min_iff.mp up
      have wr:r∈Icc a b:=⟨by exact_mod_cast wx.1.trans xr.le,by exact_mod_cast rb.le⟩
      obtain ⟨v,in_,hit⟩:=test r wr
      exact ⟨r,mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨in_,hit⟩⟩,by rw [Real.dist_eq,abs_of_neg (sub_neg.mpr xr)];linarith only [re]⟩
    change x∈closure (⋃ v∈(↑S:Set ι),U v) at near
    rw [S.finite_toSet.closure_biUnion U] at near
    obtain ⟨v,h⟩:=mem_iUnion.mp near
    obtain ⟨in_,hit⟩:=mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨in_,bound v in_ x irr hit⟩⟩
  · obtain ⟨r,eq⟩:=Classical.not_not.mp irr
    rw [←eq] at wx ⊢
    obtain ⟨v,in_,hit⟩:=test r ⟨by exact_mod_cast wx.1,by exact_mod_cast wx.2⟩
    exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨in_,hit⟩⟩
def rationalSignedCover (f:ℝ→ℝ) (Q:ℕ) (dir:Bool):Prop:=
  ∃ S:Finset (ℚ⊕(ℕ×ℕ)),∀ x∈Icc (5/12:ℚ) (3/7),∃ v∈S,(x:ℝ)∈sidedArc f Q dir v
theorem rational_signed_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (Q:ℕ) (dir:Bool):
    rationalSignedCover f Q dir ↔ signedCover f Q dir:=by
  constructor
  · rintro ⟨S,test⟩;refine ⟨S,?_⟩
    simpa only [Rat.cast_div,Rat.cast_ofNat] using rational_lifts_finite _ S (fun v _=>sided_rational_boundary hf Q dir v) test
  · rintro ⟨S,cover_⟩;refine ⟨S,?_⟩
    intro x w
    have wx:(x:ℝ)∈Icc (5/12:ℝ) (3/7):=by
      have l:((5/12:ℚ):ℝ)≤x:=Rat.cast_le.mpr w.1
      have r:(x:ℝ)≤((3/7:ℚ):ℝ):=Rat.cast_le.mpr w.2
      push_cast at l r;exact ⟨l,r⟩
    obtain ⟨v,h⟩:=mem_iUnion.mp (cover_ wx)
    obtain ⟨in_,hit⟩:=mem_iUnion.mp h
    exact ⟨v,in_,hit⟩
end MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R18.H2 := by
  exact fun _ hf Q dir=>rational_signed_iff hf Q dir
