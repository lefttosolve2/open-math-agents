import OMAStatements.S_mo_201742
import Mathlib

open OMA.S_mo_201742

namespace OMA.P_mo_201742

open AddMonoidAlgebra

variable {R : Type} [CommRing R]

noncomputable def rep : RawLaurent R → AddMonoidAlgebra R Int
  | [] => 0
  | (d,c)::xs => single d c + rep xs

@[simp] lemma rep_mono (c : R) (d : Int) : rep (lMonomial c d) = single d c := by
  simp [lMonomial, rep]

@[simp] lemma rep_one : rep (lOne R) = 1 := by simp only [lOne,rep,add_zero,AddMonoidAlgebra.one_def]

lemma coeff_rep (f : RawLaurent R) (k : Int) : (rep f).coeff k = lCoeff f k := by
  induction f with
  | nil => simp [rep,lCoeff]
  | cons a f ih => rcases a with ⟨d,c⟩; simp [rep,lCoeff,ih,Finsupp.single_apply,-LaurentPolynomial.single_eq_C_mul_T]

lemma rep_eq (f g : RawLaurent R) : LEq f g ↔ rep f = rep g := by
  constructor
  · intro h; ext k; exact (coeff_rep f k).trans ((h k).trans (coeff_rep g k).symm)
  · intro h k; simpa only [← coeff_rep] using congrArg (fun x => x.coeff k) h

lemma rep_append (f g : RawLaurent R) : rep (f ++ g) = rep f + rep g := by
  induction f with
  | nil => simp [rep]
  | cons a f ih => rcases a with ⟨d,c⟩; simp [rep,ih,add_assoc]

lemma rep_map (d : Int) (c : R) (g : RawLaurent R) :
    rep (g.map (fun t => (d+t.1,c*t.2))) = single d c * rep g := by
  induction g with
  | nil => simp [rep]
  | cons a g ih => rcases a with ⟨e,b⟩; simp [rep,ih,mul_add,-LaurentPolynomial.single_eq_C_mul_T]

@[simp] lemma rep_mul (f g : RawLaurent R) : rep (lMul f g) = rep f * rep g := by
  induction f with
  | nil => simp [lMul,rep]
  | cons a f ih =>
    rcases a with ⟨d,c⟩
    simp only [lMul,List.flatMap_cons,rep_append,rep_map,rep,add_mul]
    rw [← ih]; rfl

lemma extreme (p q : AddMonoidAlgebra R Int) (a b : Int)
    (D : Int → Int) (hi : Function.Injective D) (ha : ∀ x y, D (x+y) = D x + D y)
    (hp : ∀ k ∈ p.coeff.support, D k ≤ D a)
    (hq : ∀ k ∈ q.coeff.support, D k ≤ D b) :
    (p*q).coeff (a+b) = p.coeff a * q.coeff b := by
  classical
  simp_rw [AddMonoidAlgebra.coeff_mul,Finsupp.sum]
  rw [Finset.sum_eq_single a,Finset.sum_eq_single b,if_pos rfl]
  · intro k hk hne
    apply if_neg
    intro he
    have hh := congrArg D he
    simp only [ha] at hh
    exact hne (hi (by omega))
  · intro hh
    rw [if_pos rfl,Finsupp.notMem_support_iff.mp hh,mul_zero]
  · intro k hk hne
    apply Finset.sum_eq_zero
    intro l hl
    apply if_neg
    intro he
    have hh := congrArg D he
    simp only [ha] at hh
    have h1 := hp k hk
    have h2 := hq l hl
    exact hne (hi (by omega))
  · intro hh
    apply Finset.sum_eq_zero
    intro k hk
    simp [Finsupp.notMem_support_iff.mp hh]

lemma unit_shape (hn : (1:R) ≠ 0) (hz : ∀ a b : R, a*b=0 → a=0 ∨ b=0)
    (p q : AddMonoidAlgebra R Int) (h : p*q=1) :
    ∃ (c v : R) (d e : Int), c*v=1 ∧ d+e=0 ∧ p=single d c ∧ q=single e v := by
  classical
  have hp : p.coeff.support.Nonempty := by
    by_contra! hh; have : p = 0 := by simpa using hh
    simp [this] at h
    exact hn (by simpa only [coeff_one_zero,coeff_zero,Finsupp.zero_apply] using congrArg (fun x : AddMonoidAlgebra R Int => x.coeff 0) h.symm)
  have hq : q.coeff.support.Nonempty := by
    by_contra! hh; have : q = 0 := by simpa using hh
    simp [this] at h
    exact hn (by simpa only [coeff_one_zero,coeff_zero,Finsupp.zero_apply] using congrArg (fun x : AddMonoidAlgebra R Int => x.coeff 0) h.symm)
  let a := p.coeff.support.max' hp
  let b := q.coeff.support.max' hq
  let i := p.coeff.support.min' hp
  let j := q.coeff.support.min' hq
  have pa : p.coeff a ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
  have qb : q.coeff b ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
  have pi : p.coeff i ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ _)
  have qj : q.coeff j ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ _)
  have htop := extreme p q a b (fun x => x) (by intro x y h; simpa using h)
    (by simp) (fun k hk => by simpa using p.coeff.support.le_max' k hk)
    (fun k hk => by simpa using q.coeff.support.le_max' k hk)
  have hbot := extreme p q i j (fun x => -x) (by intro x y h; simpa using h)
    (by intro x y; omega) (fun k hk => by simpa using p.coeff.support.min'_le k hk)
    (fun k hk => by simpa using q.coeff.support.min'_le k hk)
  rw [h,AddMonoidAlgebra.one_def] at htop hbot
  have hab : a+b=0 := by
    by_contra hn'; simp only [coeff_single,Finsupp.single_apply,if_neg (Ne.symm hn')] at htop
    exact (hz _ _ htop.symm).elim pa qb
  have hij : i+j=0 := by
    by_contra hn'; simp only [coeff_single,Finsupp.single_apply,if_neg (Ne.symm hn')] at hbot
    exact (hz _ _ hbot.symm).elim pi qj
  have hia : i ≤ a := Finset.min'_le_max' _ hp
  have hjb : j ≤ b := Finset.min'_le_max' _ hq
  have hia' : i=a := by omega
  have hjb' : j=b := by omega
  refine ⟨p.coeff a,q.coeff b,a,b,?_,hab,?_,?_⟩
  · simpa only [hab,coeff_single,Finsupp.single_apply,if_pos rfl,if_true] using htop.symm
  · ext k
    by_cases hk : k=a
    · subst k; simp [-LaurentPolynomial.single_eq_C_mul_T]
    · have hnot : k ∉ p.coeff.support := by
        intro hm; have := p.coeff.support.le_max' k hm
        have := p.coeff.support.min'_le k hm
        exact hk (by omega)
      simp [Finsupp.notMem_support_iff.mp hnot,Finsupp.single_apply,Ne.symm hk,-LaurentPolynomial.single_eq_C_mul_T]
  · ext k
    by_cases hk : k=b
    · subst k; simp [-LaurentPolynomial.single_eq_C_mul_T]
    · have hnot : k ∉ q.coeff.support := by
        intro hm; have := q.coeff.support.le_max' k hm
        have := q.coeff.support.min'_le k hm
        exact hk (by omega)
      simp [Finsupp.notMem_support_iff.mp hnot,Finsupp.single_apply,Ne.symm hk,-LaurentPolynomial.single_eq_C_mul_T]

lemma shape (hn : (1:R) ≠ 0) (hz : ∀ a b : R, a*b=0 → a=0 ∨ b=0) (f : RawLaurent R) :
    IsLaurentUnit f ↔ ∃ (c v : R) (d : Int), c*v=1 ∧ rep f = single d c := by
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨c,v,d,e,hcv,_,hf,_⟩ := unit_shape hn hz (rep f) (rep g) (by simpa using (rep_eq _ _).mp h)
    exact ⟨c,v,d,hcv,hf⟩
  · rintro ⟨c,v,d,hcv,hf⟩
    exact ⟨lMonomial v (-d),(rep_eq _ _).mpr (by simp [hf,hcv,AddMonoidAlgebra.one_def,-LaurentPolynomial.single_eq_C_mul_T])⟩

lemma reg_const (hn : (1:R) ≠ 0) (hz : ∀ a b : R, a*b=0 → a=0 ∨ b=0)
    (f : RawLaurent R) (pos : Bool)
    (hf : if pos then IsU0Unit f else IsU1Unit f) :
    ∃ c v : R, c*v=1 ∧ rep f=single 0 c := by
  have H : ∃ g : RawLaurent R, (if pos then IsRegU0 f else IsRegU1 f) ∧
      (if pos then IsRegU0 g else IsRegU1 g) ∧ LEq (lMul f g) (lOne R) := by
    cases pos <;> simpa [IsU0Unit,IsU1Unit] using hf
  obtain ⟨g,hf,hg,h⟩ := H
  obtain ⟨c,v,d,e,hcv,hde,hrf,hrg⟩ := unit_shape hn hz (rep f) (rep g) (by simpa using (rep_eq _ _).mp h)
  have hc : c ≠ 0 := by intro hc; simp [hc] at hcv; exact hn hcv.symm
  have hv : v ≠ 0 := by intro hv; simp [hv] at hcv; exact hn hcv.symm
  have hfc : lCoeff f d = c := by rw [← coeff_rep,hrf]; simp [-LaurentPolynomial.single_eq_C_mul_T]
  have hgc : lCoeff g e = v := by rw [← coeff_rep,hrg]; simp [-LaurentPolynomial.single_eq_C_mul_T]
  have hd : d=0 := by
    cases pos
    · change IsRegU1 f at hf; change IsRegU1 g at hg
      have hd : d ≤ 0 := le_of_not_gt fun hh => hc (hfc.symm.trans (hf d hh))
      have he : e ≤ 0 := le_of_not_gt fun hh => hv (hgc.symm.trans (hg e hh))
      omega
    · change IsRegU0 f at hf; change IsRegU0 g at hg
      have hd : 0 ≤ d := le_of_not_gt fun hh => hc (hfc.symm.trans (hf d hh))
      have he : 0 ≤ e := le_of_not_gt fun hh => hv (hgc.symm.trans (hg e hh))
      omega
  exact ⟨c,v,hcv,hd ▸ hrf⟩

lemma const0 (c v : R) (h : c*v=1) : IsU0Unit (lMonomial c 0) := by
  refine ⟨?_,lMonomial v 0,?_,(rep_eq _ _).mpr ?_⟩
  · intro k hk; simp [lMonomial,lCoeff,show (0:Int) ≠ k by omega]
  · intro k hk; simp [lMonomial,lCoeff,show (0:Int) ≠ k by omega]
  · simp [h,AddMonoidAlgebra.one_def,-LaurentPolynomial.single_eq_C_mul_T]

lemma const1 (c v : R) (h : c*v=1) : IsU1Unit (lMonomial c 0) := by
  refine ⟨?_,lMonomial v 0,?_,(rep_eq _ _).mpr ?_⟩
  · intro k hk; simp [lMonomial,lCoeff,show (0:Int) ≠ k by omega]
  · intro k hk; simp [lMonomial,lCoeff,show (0:Int) ≠ k by omega]
  · simp [h,AddMonoidAlgebra.one_def,-LaurentPolynomial.single_eq_C_mul_T]

lemma iso (hn : (1:R) ≠ 0) (hz : ∀ a b : R, a*b=0 → a=0 ∨ b=0)
    (f g : RawLaurent R) (c v b w : R) (d e : Int) (hc : c*v=1) (hb : b*w=1)
    (hf : rep f=single d c) (hg : rep g=single e b) :
    LineBundleIso f g ↔ d=e := by
  constructor
  · rintro ⟨u,t,hu,ht,h⟩
    obtain ⟨x,y,hxy,hux⟩ := reg_const hn hz u true hu
    obtain ⟨z,w',hzw,htz⟩ := reg_const hn hz t false ht
    have h' := (rep_eq _ _).mp h
    simp [hf,hg,hux,htz,-LaurentPolynomial.single_eq_C_mul_T] at h'
    rcases single_inj.mp h' with h'|h'
    · exact h'.1
    · have hh : (c*x)*(v*y)=1 := by calc
        _ = (c*v)*(x*y) := by ring
        _ = 1 := by rw [hc,hxy,mul_one]
      rw [h'.1,zero_mul] at hh
      exact (hn hh.symm).elim
  · rintro rfl
    refine ⟨lMonomial b 0,lMonomial c 0,const0 b w hb,const1 c v hc,(rep_eq _ _).mpr ?_⟩
    simp [hf,hg,mul_comm,-LaurentPolynomial.single_eq_C_mul_T]

lemma sq (hz : ∀ a b : R, a*b=0 → a=0 ∨ b=0) (s : R) :
    s*s=1 ↔ s=1 ∨ s= -1 := by
  constructor
  · intro h
    have hh : (s-1)*(s+1)=0 := by linear_combination h
    rcases hz _ _ hh with hh|hh
    · exact Or.inl (sub_eq_zero.mp hh)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hh)
  · rintro (rfl|rfl) <;> simp

lemma part1 (hn : (1:R) ≠ 0) (ht : (1+1:R) ≠ 0) (hz : ∀ a b : R, a*b=0 → a=0 ∨ b=0) :
    (∀ p : R × R, IsNonZeroPair p →
        (∀ ε : R, TrivGerbeHom p p ε ↔ (ε = 1 ∨ ε = -1)) ∧
        TrivGerbeHom p p 1 ∧ (1 : R) ≠ -1) ∧
      (∀ p : R × R, IsNonZeroPair p →
        P22Hom p p 1 ∧
        (∀ q r s₁ s₂, P22Hom p q s₁ → P22Hom q r s₂ → P22Hom p r (s₂ * s₁)) ∧
        (∀ q s, P22Hom p q s → ∃ t, P22Hom q p t ∧ s * t = 1) ∧
        (∀ s : R, P22Hom p p s ↔ (s = 1 ∨ s = -1))) ∧
      ((∀ u : R, (∃ v : R, u * v = 1) → ∃ r : R, r * r = u) →
        ∀ p q : R × R, IsNonZeroPair p → IsNonZeroPair q →
          ((∃ s : R, P22Hom p q s) ↔ ProjEq p q)) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have pr : ProjEq p p := ⟨1,1,by simp,by simp,by simp⟩
    exact ⟨fun ε => by simp [TrivGerbeHom,pr,sq hz], ⟨by simp,pr⟩,fun h => ht (by linear_combination h)⟩
  · intro p hp
    refine ⟨⟨⟨1,by simp⟩,by simp,by simp⟩,?_,?_,?_⟩
    · rintro q r s t ⟨⟨u,hu⟩,h1,h2⟩ ⟨⟨v,hv⟩,h3,h4⟩
      refine ⟨⟨u*v,?_⟩,?_,?_⟩
      · calc _ = (s*u)*(t*v) := by ring
               _ = 1 := by simp [hu,hv]
      · rw [h3,h1]; ring
      · rw [h4,h2]; ring
    · rintro q s ⟨⟨t,ht⟩,h1,h2⟩
      have hh : (t*t)*(s*s)=1 := by calc
        _ = (s*t)*(s*t) := by ring
        _ = 1 := by simp [ht]
      exact ⟨t,⟨⟨s,by simpa [mul_comm] using ht⟩,by rw [h1,← mul_assoc,hh,one_mul],by rw [h2,← mul_assoc,hh,one_mul]⟩,ht⟩
    · intro s
      rw [← sq hz]
      constructor
      · rintro ⟨_,h1,h2⟩
        rcases hp with hp|hp
        · have hh : (s*s-1)*p.1=0 := by linear_combination -h1
          exact sub_eq_zero.mp ((hz _ _ hh).resolve_right hp)
        · have hh : (s*s-1)*p.2=0 := by linear_combination -h2
          exact sub_eq_zero.mp ((hz _ _ hh).resolve_right hp)
      · intro hh; exact ⟨⟨s,hh⟩,by simp [hh],by simp [hh]⟩
  · intro hq p q hp hq'
    constructor
    · rintro ⟨s,⟨t,ht⟩,h1,h2⟩
      exact ⟨s*s,t*t,by calc _=(s*t)*(s*t) := by ring
                            _=1 := by simp [ht],h1,h2⟩
    · rintro ⟨u,v,hu,h1,h2⟩
      obtain ⟨s,hs⟩ := hq u ⟨v,hu⟩
      exact ⟨s,⟨s*v,by rw [← mul_assoc,hs,hu]⟩,by simpa [hs] using h1,by simpa [hs] using h2⟩

lemma rootrule (hn : (1:R) ≠ 0) (hz : ∀ a b : R, a*b=0 → a=0 ∨ b=0) (d : Int) :
    HasSquareRootBundle (lMonomial (1:R) d) ↔ ∃ k : Int, d = 2*k := by
  constructor
  · rintro ⟨h,hu,hi⟩
    obtain ⟨c,v,k,hcv,hr⟩ := (shape hn hz h).mp hu
    have hcc : (c*c)*(v*v)=1 := by calc
      _ = (c*v)*(c*v) := by ring
      _ = 1 := by simp [hcv]
    have he := (iso hn hz _ _ (c*c) (v*v) 1 1 (k+k) d hcc (by simp) (by simp [hr,-LaurentPolynomial.single_eq_C_mul_T]) (by simp)).mp hi
    exact ⟨k,by omega⟩
  · rintro ⟨k,rfl⟩
    refine ⟨lMonomial 1 k,(shape hn hz _).mpr ⟨1,1,k,by simp,by simp⟩,?_⟩
    exact (iso hn hz _ _ 1 1 1 1 (k+k) (2*k) (by simp) (by simp) (by simp [-LaurentPolynomial.single_eq_C_mul_T]) (by simp)).mpr (by omega)

lemma gerberule (hn : (1:R) ≠ 0) (hz : ∀ a b : R, a*b=0 → a=0 ∨ b=0)
    (g : RawLaurent R) (c v : R) (d e : Int) (hc : c*v=1) (hr : rep g=single d c) :
    GerbeClassEq g (lMonomial (1:R) e) ↔ ∃ k : Int, d = 2*k+e := by
  constructor
  · rintro ⟨h,hu,hi⟩
    obtain ⟨b,w,k,hbw,hh⟩ := (shape hn hz h).mp hu
    have hbb : (b*b)*(w*w)=1 := by calc
      _ = (b*w)*(b*w) := by ring
      _ = 1 := by simp [hbw]
    have he := (iso hn hz _ _ c v (b*b) (w*w) d (k+k+e) hc hbb hr (by simp [hh,-LaurentPolynomial.single_eq_C_mul_T])).mp hi
    exact ⟨k,by omega⟩
  · rintro ⟨k,rfl⟩
    refine ⟨lMonomial 1 k,(shape hn hz _).mpr ⟨1,1,k,by simp,by simp⟩,?_⟩
    exact (iso hn hz _ _ c v 1 1 _ (k+k+e) hc (by simp) hr (by simp [-LaurentPolynomial.single_eq_C_mul_T])).mpr (by omega)

end OMA.P_mo_201742

open OMA.P_mo_201742

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_201742.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R _ hn ht hz
    exact part1 hn ht hz
  · intro R _ hn hz
    refine ⟨?_,?_,?_,rootrule hn hz,?_,?_,?_,?_⟩
    · intro f; simpa only [rep_eq,rep_mono] using shape hn hz f
    · intro g hg
      obtain ⟨c,v,d,hcv,hr⟩ := (shape hn hz g).mp hg
      exact ⟨d,(iso hn hz _ _ c v 1 1 d d hcv (by simp) hr (by simp)).mpr rfl⟩
    · intro d e
      exact iso hn hz _ _ 1 1 1 1 d e (by simp) (by simp) (by simp) (by simp)
    · exact (rootrule hn hz 0).mpr ⟨0,by norm_num⟩
    · rw [rootrule hn hz]; omega
    · rw [gerberule hn hz _ 1 1 0 1 (by simp) (by simp)]; omega
    · intro g hg
      obtain ⟨c,v,d,hcv,hr⟩ := (shape hn hz g).mp hg
      rw [gerberule hn hz g c v d 0 hcv hr,gerberule hn hz g c v d 1 hcv hr]
      refine ⟨?_,?_⟩
      · rcases Int.emod_two_eq_zero_or_one d with hh|hh
        · exact Or.inl ⟨d / 2,by omega⟩
        · exact Or.inr ⟨d / 2,by omega⟩
      · rintro ⟨⟨k,hk⟩,⟨j,hj⟩⟩; omega
  · unfold Cohomologous
    decide +kernel
  · exact ⟨Int,inferInstance,by norm_num,by norm_num,fun _ _ => mul_eq_zero.mp⟩
