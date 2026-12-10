import OMAStatements.S_mo_287434
import Mathlib.Tactic

open OMA.S_mo_287434

namespace OMA.P_mo_287434

lemma re_zero {R : Type} [Field R] (a x : R) (h2 : (2 : R) ≠ 0)
    (ha : a ≠ 0) (h : a*x = -a*x) : x = 0 := by
  by_contra hn
  apply mul_ne_zero (mul_ne_zero ha hn) h2
  linear_combination h

lemma classify (R : Type) [Field R] (a b : R) (J : Mat2C R)
    (h2 : (2 : R) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : IsPolarizedComplexStructure a b J) :
    J = Mat2C.posI ∨ J = Mat2C.negI ∨ Cpx.add J.a11 J.a22 = Cpx.zero := by
  rcases J with ⟨⟨x,y⟩,⟨u,v⟩,⟨s,t⟩,⟨d,w⟩⟩
  rcases h with ⟨hsq,hx,hd,hu,hv⟩
  change a*x = -a*x at hx
  change b*d = -b*d at hd
  have hx0 := re_zero a x h2 ha hx
  have hd0 := re_zero b d h2 hb hd
  subst x
  subst d
  by_cases htr : y+w = 0
  · right; right
    simp [Cpx.add,Cpx.zero,htr]
  · have e12r := congrArg (fun M : Mat2C R => M.a12.re) hsq
    have e12i := congrArg (fun M : Mat2C R => M.a12.im) hsq
    have e21r := congrArg (fun M : Mat2C R => M.a21.re) hsq
    have e21i := congrArg (fun M : Mat2C R => M.a21.im) hsq
    simp [Mat2C.mul,Mat2C.negId,Cpx.mul,Cpx.add,Cpx.zero,Cpx.neg,Cpx.one] at e12r e12i e21r e21i
    have u0 : u = 0 := by
      by_contra hn
      apply mul_ne_zero hn htr
      linear_combination e12i
    have v0 : v = 0 := by
      by_contra hn
      apply mul_ne_zero hn htr
      linear_combination -e12r
    have s0 : s = 0 := by
      by_contra hn
      apply mul_ne_zero hn htr
      linear_combination e21i
    have t0 : t = 0 := by
      by_contra hn
      apply mul_ne_zero hn htr
      linear_combination -e21r
    subst u; subst v; subst s; subst t
    have e11 := congrArg (fun M : Mat2C R => M.a11.re) hsq
    have e22 := congrArg (fun M : Mat2C R => M.a22.re) hsq
    simp [Mat2C.mul,Mat2C.negId,Cpx.mul,Cpx.add,Cpx.zero,Cpx.neg,Cpx.one] at e11 e22
    have hw : w = y := by
      have hp : (w-y)*(w+y) = 0 := by linear_combination e22-e11
      rcases mul_eq_zero.mp hp with hh|hh
      · exact sub_eq_zero.mp hh
      · exact False.elim (htr (by simpa [add_comm] using hh))
    subst w
    have hp : (y-1)*(y+1) = 0 := by linear_combination e11
    rcases mul_eq_zero.mp hp with hh|hh
    · left
      have hy : y = 1 := sub_eq_zero.mp hh
      subst y
      rfl
    · right; left
      have hy : y = -1 := by linear_combination hh
      subst y
      simp [Mat2C.negI,Cpx.neg,Cpx.I,Cpx.zero]

lemma embed_ne {F R : Type} [Field F] [Field R] (ι : FieldEmbed F R) (a : F)
    (ha : a ≠ 0) : ι.toFun a ≠ 0 := by
  intro h
  have he := ι.map_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, ι.map_one, h, zero_mul] at he
  exact one_ne_zero he

lemma id_end {F R : Type} [Field F] [Field R] (ι : FieldEmbed F R) (J : Mat2C R) :
    InRatEnd ι J idMat4 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mulMat4,mapMat4,idMat4,ι.map_zero,ι.map_one]

lemma ik_end {F R : Type} [Field F] [Field R] (ι : FieldEmbed F R) (J : Mat2C R) :
    InRatEnd ι J iKMat4 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mulMat4,mapMat4,iKMat4,fromMat2C,Mat2C.posI,Cpx.I,Cpx.zero,
      ι.map_zero,ι.map_one,ι.map_neg] <;> ring

lemma t_end {F R : Type} [Field F] [Field R] (ι : FieldEmbed F R) (a b : F) (J : Mat2C R)
    (h2 : (2 : R) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : IsPolarizedComplexStructure (ι.toFun a) (ι.toFun b) J)
    (htr : Cpx.add J.a11 J.a22 = Cpx.zero) :
    InRatEnd ι J (tQuatMat4 a b) ∧ InRatEnd ι J (mulMat4 iKMat4 (tQuatMat4 a b)) := by
  rcases J with ⟨⟨x,y⟩,⟨u,v⟩,⟨s,t⟩,⟨d,w⟩⟩
  rcases h with ⟨_,hx,hd,hu,hv⟩
  change ι.toFun a*x = -ι.toFun a*x at hx
  change ι.toFun b*d = -ι.toFun b*d at hd
  have hx0 := re_zero _ x h2 (embed_ne ι a ha) hx
  have hd0 := re_zero _ d h2 (embed_ne ι b hb) hd
  subst x; subst d
  have hwy : w = -y := by
    have he := congrArg Cpx.im htr
    change y+w = 0 at he
    linear_combination he
  subst w
  change ι.toFun a*u = -ι.toFun b*s at hu
  change ι.toFun a*v = ι.toFun b*t at hv
  constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    simp [mulMat4,mapMat4,iKMat4,tQuatMat4,fromMat2C,Mat2C.posI,Cpx.I,Cpx.zero,
      ι.map_zero,ι.map_one,ι.map_neg,ι.map_add,ι.map_mul] <;>
    first | (ring; done) | (linear_combination hu; done) | (linear_combination -hu; done) |
      (linear_combination hv; done) | (linear_combination -hv; done)

lemma anti {F : Type} [Field F] (a b : F) (i j : Fin 4) :
    mulMat4 (tQuatMat4 a b) iKMat4 i j = -mulMat4 iKMat4 (tQuatMat4 a b) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [mulMat4,iKMat4,tQuatMat4,fromMat2C,Mat2C.posI,Cpx.I,Cpx.zero] <;> ring

lemma sq {F : Type} [Field F] (a b : F) (i j : Fin 4) :
    mulMat4 (tQuatMat4 a b) (tQuatMat4 a b) i j = -(a*b)*idMat4 i j := by
  fin_cases i <;> fin_cases j <;> simp [mulMat4,tQuatMat4,idMat4] <;> ring

lemma indep {F : Type} [Field F] (a b : F) (ha : a ≠ 0) :
    IsLinIndep4 idMat4 iKMat4 (tQuatMat4 a b) (mulMat4 iKMat4 (tQuatMat4 a b)) := by
  intro c0 c1 c2 c3 h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 0
  have h2 := congrFun (congrFun h 2) 0
  have h3 := congrFun (congrFun h 3) 0
  simp [linComb4,mulMat4,idMat4,iKMat4,tQuatMat4,fromMat2C,Mat2C.posI,Cpx.I,Cpx.zero,ha] at h0 h1 h2 h3
  exact ⟨h0,h1,h2,h3⟩

lemma noncomm {F : Type} [Field F] (a b : F) (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) :
    mulMat4 iKMat4 (tQuatMat4 a b) ≠ mulMat4 (tQuatMat4 a b) iKMat4 := by
  intro h
  have he := congrFun (congrFun h 3) 0
  simp [mulMat4,iKMat4,tQuatMat4,fromMat2C,Mat2C.posI,Cpx.I,Cpx.zero] at he
  apply mul_ne_zero h2 ha
  linear_combination he

def diag {F : Type} [Field F] : Mat4 F :=
  fromMat2C ⟨Cpx.one,Cpx.zero,Cpx.zero,Cpx.zero⟩

def swp {F : Type} [Field F] : Mat4 F :=
  fromMat2C ⟨Cpx.zero,Cpx.one,Cpx.one,Cpx.zero⟩

lemma scalar_end {F R : Type} [Field F] [Field R] (ι : FieldEmbed F R) (J : Mat2C R)
    (h : J = Mat2C.posI ∨ J = Mat2C.negI) :
    InRatEnd ι J diag ∧ InRatEnd ι J swp := by
  rcases h with rfl|rfl <;> constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    simp [mulMat4,mapMat4,diag,swp,fromMat2C,Mat2C.posI,Mat2C.negI,Cpx.I,Cpx.zero,Cpx.one,Cpx.neg,
      ι.map_zero,ι.map_one,ι.map_neg] <;> ring

lemma indep_scalar {F : Type} [Field F] : IsLinIndep4 (F := F) idMat4 iKMat4 diag swp := by
  intro c0 c1 c2 c3 h
  have h0 := congrFun (congrFun h 2) 2
  have h1 := congrFun (congrFun h 1) 0
  have h2 := congrFun (congrFun h 0) 0
  have h3 := congrFun (congrFun h 0) 2
  simp [linComb4,idMat4,iKMat4,diag,swp,fromMat2C,Mat2C.posI,Cpx.I,Cpx.zero,Cpx.one] at h0 h1 h2 h3
  exact ⟨h0,h1,by simpa [h0] using h2,h3⟩

lemma noncomm_scalar {F : Type} [Field F] : mulMat4 (F := F) diag swp ≠ mulMat4 swp diag := by
  intro h
  have he := congrFun (congrFun h 0) 2
  simp [mulMat4,diag,swp,fromMat2C,Cpx.zero,Cpx.one] at he

lemma genus_one (F : Type) [Field F] (M : Mat2 F) :
    mulMat2 M iKMat2 = mulMat2 iKMat2 M ↔ ∃ z : Cpx F, M = fromCpx z := by
  constructor
  · intro h
    have h0 := congrFun (congrFun h 0) 1
    have h1 := congrFun (congrFun h 0) 0
    simp [mulMat2,iKMat2] at h0 h1
    refine ⟨⟨M 0 0,M 1 0⟩,?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;> simp [fromCpx,h0,h1] <;> grind
  · rintro ⟨z,rfl⟩
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mulMat2,iKMat2,fromCpx] <;> ring

end OMA.P_mo_287434

open OMA.P_mo_287434

theorem OMA.solution : type_of% @OMA.S_mo_287434.main := by
  refine ⟨classify,?_,?_,?_⟩
  · intro F R _ _ ι a b J h2F h2R ha hb h htr
    have ht := t_end ι a b J h2R ha hb h htr
    exact ⟨id_end ι J,ik_end ι J,ht.1,ht.2,anti a b,sq a b,indep a b ha⟩
  · intro F R _ _ ι a b J h2F h2R ha hb h
    rcases classify R (ι.toFun a) (ι.toFun b) J h2R (embed_ne ι a ha) (embed_ne ι b hb) h with hp|hn|ht
    · have he := scalar_end ι J (Or.inl hp)
      exact ⟨⟨idMat4,iKMat4,diag,swp,id_end ι J,ik_end ι J,he.1,he.2,indep_scalar⟩,
        ⟨diag,swp,he.1,he.2,noncomm_scalar⟩⟩
    · have he := scalar_end ι J (Or.inr hn)
      exact ⟨⟨idMat4,iKMat4,diag,swp,id_end ι J,ik_end ι J,he.1,he.2,indep_scalar⟩,
        ⟨diag,swp,he.1,he.2,noncomm_scalar⟩⟩
    · have he := t_end ι a b J h2R ha hb h ht
      exact ⟨⟨idMat4,iKMat4,tQuatMat4 a b,mulMat4 iKMat4 (tQuatMat4 a b),
        id_end ι J,ik_end ι J,he.1,he.2,indep a b ha⟩,
        ⟨iKMat4,tQuatMat4 a b,ik_end ι J,he.1,noncomm a b h2F ha⟩⟩
  · intro F _ M
    refine ⟨genus_one F M,?_⟩
    intro N hM hN
    obtain ⟨z,rfl⟩ := (genus_one F M).mp hM
    obtain ⟨w,rfl⟩ := (genus_one F N).mp hN
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mulMat2,fromCpx] <;> ring
