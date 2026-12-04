import OMAReductions.R_mo_507228_R1
import Mathlib

/-! Zhi-Wei Sun's three-summand product question (MathOverflow 507228). A collision in a square grid modulo q yields q = u² + uv + v². Transferring the fractions u/v and v/u between two of three consecutive factors realizes every sum having a suitable prime divisor of one of three quadratic expressions. Hence a possible exception above fourteen is a multiple of seven outside the multiples of three for which all three indicated primitive quadratic values are prime. No conjecture on simultaneous prime values is used. Credit: @ordinarybob. -/

namespace OMA.SunTriples

lemma norm_gaps (x y : ℤ) : ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ u^2+u*v+v^2=x^2-x*y+y^2 := by
  rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy
  · rcases le_total x y with h|h
    · exact ⟨-y,y-x,by omega,by omega,by ring⟩
    · exact ⟨-x,x-y,by omega,by omega,by ring⟩
  · exact ⟨-x,y,by omega,by omega,by ring⟩
  · exact ⟨x,-y,by omega,by omega,by ring⟩
  · rcases le_total x y with h|h
    · exact ⟨x,y-x,by omega,by omega,by ring⟩
    · exact ⟨y,x-y,by omega,by omega,by ring⟩

lemma prime_not_square (p t : ℕ) (pp : p.Prime) : t*t ≠ p := by
  intro e
  have d : t∣p := ⟨t,e.symm⟩
  rcases pp.eq_one_or_self_of_dvd t d with h|h
  · subst t; simp at e; have := pp.two_le; omega
  · subst t; have := pp.two_le; nlinarith

lemma eisenstein_prime (p : ℕ) (pp : p.Prime) (res : p%3=1)
    (w : ZMod p) (hw : w^2+w+1=0) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u^2+u*v+v^2=p := by
  letI : Fact p.Prime := ⟨pp⟩
  let m := p.sqrt
  let f := fun t : Fin (m+1) × Fin (m+1) => ((t.1.val:ℕ):ZMod p) + w*(t.2.val:ℕ)
  have card : Fintype.card (ZMod p) < Fintype.card (Fin (m+1) × Fin (m+1)) := by
    simp only [ZMod.card,Fintype.card_prod,Fintype.card_fin]; exact Nat.lt_succ_sqrt p
  obtain ⟨s,t,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  let x : ℤ := (s.1.val:ℤ)-t.1.val
  let y : ℤ := (s.2.val:ℤ)-t.2.val
  have diff : x≠0 ∨ y≠0 := by
    by_contra! both; apply ne
    obtain ⟨h1,h2⟩ := both; dsimp only [x,y] at h1 h2
    apply Prod.ext <;> apply Fin.ext <;> omega
  have bx : -(m:ℤ) ≤ x ∧ x ≤ m := by
    have a:=s.1.isLt; have b:=t.1.isLt; dsimp only [x]; omega
  have by' : -(m:ℤ) ≤ y ∧ y ≤ m := by
    have a:=s.2.isLt; have b:=t.2.isLt; dsimp only [y]; omega
  have sm : m*m < p := lt_of_le_of_ne (Nat.sqrt_le p) (prime_not_square p m pp)
  have sm' : (m:ℤ)*(m:ℤ) < p := by exact_mod_cast sm
  let v : ℤ := x^2-x*y+y^2
  have vp : 0 < v := by
    dsimp only [v]
    rcases diff with h|h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (x-y),sq_nonneg y]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (x-y),sq_nonneg x]
  have vl : v < 3*(p:ℤ) := by
    have xx : x^2 ≤ (m:ℤ)^2 := by nlinarith [mul_nonneg (by omega : 0 ≤ (m:ℤ)-x) (by omega : 0 ≤ (m:ℤ)+x)]
    have yy : y^2 ≤ (m:ℤ)^2 := by nlinarith [mul_nonneg (by omega : 0 ≤ (m:ℤ)-y) (by omega : 0 ≤ (m:ℤ)+y)]
    dsimp only [v]; nlinarith [sq_nonneg (x+y)]
  have lin : (x:ZMod p)+w*(y:ZMod p)=0 := by
    dsimp only [f] at same; dsimp only [x,y]; push_cast; linear_combination same
  have zero : (v:ZMod p)=0 := by
    dsimp only [v]; push_cast
    linear_combination ((x:ZMod p)-(w+1)*(y:ZMod p))*lin+(y:ZMod p)^2*hw
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp zero
  have pp' : 0 < (p:ℤ) := by exact_mod_cast pp.pos
  have kp : 0 < k := by by_contra! no; nlinarith [mul_nonpos_of_nonneg_of_nonpos pp'.le no]
  have kl : k < 3 := by by_contra! no; nlinarith [mul_nonneg pp'.le (by omega : 0 ≤ k-3)]
  have ke : k=1 := by
    by_contra bad
    have k2 : k=2 := by omega
    have pn : (p:ZMod 3)=1 := by
      apply ZMod.val_injective 3; rw [ZMod.val_natCast,res]; decide
    have ex : ∀ a b : ZMod 3, a^2-a*b+b^2 ≠ 2 := by decide
    apply ex (x:ZMod 3) (y:ZMod 3)
    have cv := congrArg (fun t : ℤ => (t:ZMod 3)) hk
    dsimp only [v] at cv; rw [k2] at cv; push_cast at cv; simpa [pn] using cv
  rw [ke,mul_one] at hk
  obtain ⟨a,b,ha,hb,ab⟩ := norm_gaps x y
  have ab' : a.toNat^2 + a.toNat*b.toNat+b.toNat^2=p := by
    have z : ((a.toNat:ℕ):ℤ)^2 + (a.toNat:ℤ)*(b.toNat:ℤ)+(b.toNat:ℤ)^2=p := by
      rw [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb]; exact ab.trans hk
    exact_mod_cast z
  refine ⟨a.toNat,b.toNat,?_,?_,ab'⟩
  · by_contra! no; have z : a.toNat=0 := by omega
    simp [z,pow_two] at ab'; exact prime_not_square p _ pp ab'
  · by_contra! no; have z : b.toNat=0 := by omega
    simp [z,pow_two] at ab'; exact prime_not_square p _ pp ab'

end OMA.SunTriples

namespace OMA.SunTriples

lemma transfer_margin (u v q n : ℕ) (hu : 0 < u) (hv : 0 < v) (hq : 3 < q) (hn : q ≤ n)
    (form : u^2+u*v+v^2=q) : u*v+2*v^2 < u*v*n := by
  have e : u+2*v < q := by
    rcases eq_or_lt_of_le (show 1 ≤ u by omega) with he|he
    · have u1 : u=1 := by omega
      have v2 : 2 ≤ v := by
        by_contra! h
        have one : v=1 := by omega
        simp [u1,one] at form
        omega
      have z := Nat.mul_le_mul_right v v2
      rw [u1] at *; simp at form ⊢; nlinarith [z]
    · have s := Nat.mul_le_mul_right u (show 2 ≤ u by omega)
      have t := Nat.mul_le_mul_right v (show 1 ≤ u by omega)
      nlinarith [s,t,Nat.le_mul_self v]
  have lower := Nat.mul_le_mul_right n (show 1 ≤ u by omega)
  have strict : u+2*v < u*n := by omega
  have mult := Nat.mul_lt_mul_of_pos_right strict hv
  nlinarith only [mult]

lemma transfer (u v q n : ℕ) (pp : q.Prime) (hq : 3 < q) (hn : q ≤ n)
    (hu : 0 < u) (hv : 0 < v) (form : u^2+u*v+v^2=q)
    (hit : ((u*v*n:ℕ):ZMod q) = ((u*v+2*v^2:ℕ):ZMod q)) :
    ∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2) := by
  have gt := transfer_margin u v q n hu hv hq hn form
  have d : q ∣ u*v*n-(u*v+2*v^2) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp; rw [Nat.cast_sub gt.le,hit,sub_self]
  obtain ⟨r,er⟩ := d
  have eq : q*r+(u*v+2*v^2)=u*v*n := by omega
  have rp : 0 < r := by
    by_contra! h
    simp [show r=0 by omega] at eq
    omega
  have cop (x : ℕ) (hx : 0 < x ∧ x < q) : x.Coprime q := by
    rw [Nat.coprime_comm,pp.coprime_iff_not_dvd]
    intro div; have := Nat.le_of_dvd hx.1 div; omega
  have cup : u.Coprime q := cop u ⟨hu,by nlinarith [Nat.le_mul_self u,Nat.mul_pos hu hv]⟩
  have cvp : v.Coprime q := cop v ⟨hv,by nlinarith [Nat.le_mul_self v,Nat.mul_pos hu hv]⟩
  have vdiv : v ∣ q*r := by
    rw [←er]; apply Nat.dvd_sub
    · exact ⟨u*n,by ring⟩
    · exact ⟨u+2*v,by ring⟩
  have udiv : u ∣ q*(r+2) := by
    refine ⟨v*n+v+2*u,?_⟩
    nlinarith only [eq,form]
  obtain ⟨h,eh⟩ := cvp.dvd_of_dvd_mul_left vdiv
  obtain ⟨k,ek⟩ := cup.dvd_of_dvd_mul_left udiv
  have hp : 0 < h := by by_contra! bad; simp [show h=0 by omega] at eh; omega
  have kp : 0 < k := by by_contra! bad; simp [show k=0 by omega] at ek
  refine ⟨r,u*h,r+1,v*k,rp,Nat.mul_pos hu hp,by omega,Nat.mul_pos hv kp,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu hv)
    calc
      u*v*(u*h+(r+1)+v*k) = u^2*(v*h)+u*v*(r+1)+v^2*(u*k) := by ring
      _ = q*r+(u*v+2*v^2) := by rw [←eh,←ek,←form]; ring
      _ = u*v*n := eq
  · calc
      u*h*(r+1)*(v*k) = (v*h)*(r+1)*(u*k) := by ring
      _ = _ := by rw [←eh,←ek]

lemma from_norm_divisor (n q u v : ℕ) (pp : q.Prime) (hq : 3 < q) (hn : q ≤ n)
    (hu : 0 < u) (hv : 0 < v) (form : u^2+u*v+v^2=q) (div : q ∣ n^2+3) :
    ∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2) := by
  letI : Fact q.Prime := ⟨pp⟩
  have hq0 : (u:ZMod q)^2+(u:ZMod q)*v+(v:ZMod q)^2=0 := by
    have e := congrArg (fun z : ℕ => (z:ZMod q)) form; push_cast at e; simpa using e
  have hn0 : (n:ZMod q)^2+3=0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr div
  have prod : ((u:ZMod q)*v*n-(u*v+2*v^2))*((u:ZMod q)*v*n-(u*v+2*u^2))=0 := by
    linear_combination ((u:ZMod q)*v)^2*hn0+(2*(u:ZMod q)*v-2*u*v*n)*hq0
  rcases mul_eq_zero.mp prod with h|h
  · apply transfer u v q n pp hq hn hu hv form
    push_cast; exact sub_eq_zero.mp h
  · apply transfer v u q n pp hq hn hv hu (by nlinarith [form])
    push_cast; simpa only [mul_comm v u,mul_comm (v:ZMod q) (u:ZMod q)] using sub_eq_zero.mp h

end OMA.SunTriples

namespace OMA.SunTriples
lemma norm_of_root (q : ℕ) (pp : q.Prime) (hq : 3 < q) (z : ZMod q) (nd : z^2+3=0) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ u^2+u*v+v^2=q := by
  letI : Fact q.Prime := ⟨pp⟩
  have scalar (t : ℕ) (ht : 0 < t ∧ t < q) : (t:ZMod q)≠0 := by
    intro eq; have h := (ZMod.natCast_eq_zero_iff _ _).mp eq
    exact (not_le.mpr ht.2) (Nat.le_of_dvd ht.1 h)
  have two : (2:ZMod q)≠0 := by simpa using scalar 2 ⟨by omega,by omega⟩
  have three : (3:ZMod q)≠0 := by simpa using scalar 3 ⟨by omega,hq⟩
  let w : ZMod q := (z-1)/2
  have hw : w^2+w+1=0 := by
    dsimp only [w]; field_simp [two]; linear_combination nd
  have nz : w≠0 := by intro e; rw [e] at hw; norm_num at hw
  have no : w≠1 := by intro e; rw [e] at hw; norm_num at hw; exact three hw
  have cube : w^3=1 := by linear_combination (w-1)*hw
  have one : q%3=1 := by
    have no0 : q%3≠0 := by
      intro z; rcases pp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero z) with h|h <;> omega
    by_contra bad
    have e : q-1=3*((q-1)/3)+1 := by omega
    have fermat := ZMod.pow_card_sub_one_eq_one nz
    rw [e,pow_add,pow_mul,cube,one_pow,pow_one,one_mul] at fermat
    exact no fermat
  exact eisenstein_prime q pp one w hw

lemma prime_factor_construction (n q : ℕ) (pp : q.Prime) (hq : 3 < q) (hn : q ≤ n)
    (d : q ∣ n^2+3) :
    ∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2) := by
  have nd : (n:ZMod q)^2+3=0 := by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr d
  obtain ⟨u,v,up,vp,form⟩ := norm_of_root q pp hq n nd
  exact from_norm_divisor n q u v pp hq hn up vp form d

lemma composite_factor (n z : ℕ) (hn : 3 ≤ n) (hz : 1 < z)
    (bound : z ≤ n^2+3) (d : z ∣ n^2+3) (h2 : ¬2∣z) (h3 : ¬3∣z) (composite : ¬z.Prime) :
    ∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2) := by
  let q := z.minFac
  have pp : q.Prime := Nat.minFac_prime (by omega)
  have dz : q∣z := Nat.minFac_dvd _
  have qh : 3 < q := by
    have two := pp.two_le
    by_contra! h; have h' : q=2 ∨ q=3 := by omega
    rcases h' with h'|h' <;> rw [h'] at dz <;> contradiction
  have sq : q^2 ≤ z := Nat.minFac_sq_le_self (by omega) composite
  have le : q ≤ n := by
    by_contra! h
    have mul := Nat.mul_self_le_mul_self (show n+1 ≤ q by omega)
    nlinarith
  exact prime_factor_construction n q pp qh le (dvd_trans dz d)

end OMA.SunTriples

namespace OMA.SunTriples

lemma adjacent_transfer (N q u v k : ℕ) (pp : q.Prime) (hu : 0 < u) (hv : 0 < v)
    (form : u^2+u*v+v^2=q) (margin : q*k+(v^2+2*u*v) < u*v*N)
    (hit : ((u*v*N:ℕ):ZMod q)=((v^2+2*u*v:ℕ):ZMod q)) :
    ∃ t a b : ℕ, k < t ∧ 0 < a ∧ 0 < b ∧ a+b+(t+2)=N ∧ a*b=t*(t+1) := by
  have gt : v^2+2*u*v < u*v*N := by omega
  have d : q ∣ u*v*N-(v^2+2*u*v) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp; rw [Nat.cast_sub gt.le,hit,sub_self]
  obtain ⟨t,er⟩ := d
  have eq : q*t+(v^2+2*u*v)=u*v*N := by omega
  have tp : k < t := by by_contra! bad; have mul := Nat.mul_le_mul_left q bad; omega
  have cop (x : ℕ) (hx : 0 < x ∧ x < q) : x.Coprime q := by
    rw [Nat.coprime_comm,pp.coprime_iff_not_dvd]
    intro div; have := Nat.le_of_dvd hx.1 div; omega
  have cup : u.Coprime q := cop u ⟨hu,by nlinarith [Nat.le_mul_self u,Nat.mul_pos hu hv]⟩
  have cvp : v.Coprime q := cop v ⟨hv,by nlinarith [Nat.le_mul_self v,Nat.mul_pos hu hv]⟩
  have dv : v ∣ q*t := by
    rw [←er]; apply Nat.dvd_sub
    · exact ⟨u*N,by ring⟩
    · exact ⟨v+2*u,by ring⟩
  have du : u ∣ q*(t+1) := by
    have eq' : q*(t+1)+u*v=u*(v*N+u) := by nlinarith only [eq,form]
    have dsum : u∣q*(t+1)+u*v := ⟨_,eq'⟩
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right u v)).mpr dsum
  obtain ⟨h,eh⟩ := cvp.dvd_of_dvd_mul_left dv
  obtain ⟨j,ej⟩ := cup.dvd_of_dvd_mul_left du
  have hpos : 0 < h := by by_contra! bad; simp [show h=0 by omega] at eh; omega
  have jpos : 0 < j := by by_contra! bad; simp [show j=0 by omega] at ej
  refine ⟨t,u*h,v*j,tp,Nat.mul_pos hu hpos,Nat.mul_pos hv jpos,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu hv)
    calc
      u*v*(u*h+v*j+(t+2))=u^2*(v*h)+v^2*(u*j)+u*v*(t+2) := by ring
      _ = q*t+(v^2+2*u*v) := by rw [←eh,←ej,←form]; ring
      _ = u*v*N := eq
  · calc
      u*h*(v*j)=(v*h)*(u*j) := by ring
      _ = _ := by rw [←eh,←ej]

lemma adjacent_residue (N q u v : ℕ) (pp : q.Prime)
    (form : u^2+u*v+v^2=q)
    (input : (N:ZMod q)^2-3*N+3=0) :
    ((u*v*N:ℕ):ZMod q)=((v^2+2*u*v:ℕ):ZMod q) ∨
      ((v*u*N:ℕ):ZMod q)=((u^2+2*v*u:ℕ):ZMod q) := by
  letI : Fact q.Prime := ⟨pp⟩
  have hq0 : (u:ZMod q)^2+(u:ZMod q)*v+(v:ZMod q)^2=0 := by
    have h := congrArg (fun z : ℕ => (z:ZMod q)) form; push_cast at h; simpa using h
  have pr : ((u:ZMod q)*v*N-(v^2+2*u*v))*((v:ZMod q)*u*N-(u^2+2*v*u))=0 := by
    linear_combination ((u:ZMod q)*v)^2*input+((u:ZMod q)*v*(2-N))*hq0
  push_cast; simpa only [sub_eq_zero] using mul_eq_zero.mp pr

lemma adjacent_margin (q n u v : ℕ) (hq : 3 < q) (hn : q ≤ n) (hu : 0 < u) (hv : 0 < v)
    (form : u^2+u*v+v^2=q) :
    v^2+2*u*v < u*v*n ∧ q+(v^2+2*u*v) < u*v*(n+3) := by
  have l : 2 ≤ u*v := by
    by_contra! bad
    have eu := Nat.mul_le_mul_left u (show 1 ≤ v by omega)
    have ev := Nat.mul_le_mul_right v (show 1 ≤ u by omega)
    have u1 : u=1 := by omega
    have v1 : v=1 := by omega
    simp [u1,v1] at form; omega
  have qv : v^2 < q := by nlinarith [Nat.mul_pos hu hv,form]
  have ln := Nat.mul_le_mul_right n l
  constructor
  · have p2 : 2*u*v < q := by nlinarith [sq_nonneg ((u:ℤ)-v),Nat.mul_pos hu hv]
    nlinarith only [ln,qv,p2,hn]
  · nlinarith only [qv,l,ln,hn]

end OMA.SunTriples

namespace OMA.SunTriples

lemma adjacent_criterion (n q : ℕ) (pp : q.Prime) (hq : 3 < q) (hn : q ≤ n)
    (N k : ℕ) (shape : N=n ∧ k=0 ∨ N=n+3 ∧ k=1)
    (root : (N:ZMod q)^2-3*N+3=0) :
    ∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2) := by
  have nd : (2*(N:ZMod q)-3)^2+3=0 := by linear_combination 4*root
  obtain ⟨u,v,hu,hv,form⟩ := norm_of_root q pp hq _ nd
  have make (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (form : u^2+u*v+v^2=q)
      (hit : ((u*v*N:ℕ):ZMod q)=((v^2+2*u*v:ℕ):ZMod q)) :
      ∃ t a b : ℕ, k < t ∧ 0 < a ∧ 0 < b ∧ a+b+(t+2)=N ∧ a*b=t*(t+1) := by
    apply adjacent_transfer N q u v k pp hu hv form _ hit
    obtain ⟨one,two⟩ := adjacent_margin q n u v hq hn hu hv form
    rcases shape with ⟨h,j⟩|⟨h,j⟩
    · simpa [h,j] using one
    · simpa [h,j] using two
  obtain ⟨t,a,b,gt,ap,bp,total,prod⟩ :
      ∃ t a b : ℕ, k < t ∧ 0 < a ∧ 0 < b ∧ a+b+(t+2)=N ∧ a*b=t*(t+1) := by
    rcases adjacent_residue N q u v pp form root with h|h
    · exact make u v hu hv form h
    · exact make v u hv hu (by nlinarith [form]) h
  rcases shape with ⟨h,j⟩|⟨h,j⟩
  · exact ⟨t,a,b,t+2,by omega,ap,bp,by omega,by omega,by rw [prod]⟩
  · refine ⟨t-1,a,b,t-1,by omega,ap,bp,by omega,by omega,?_⟩
    rw [prod,show t-1+1=t by omega,show t-1+2=t+1 by omega]; ring

lemma odd_norm (t : ℕ) : ¬2∣t^2+t+1 := by
  have test : ∀ a : ZMod 2, a^2+a+1 ≠ 0 := by decide
  intro div; apply test t; simpa using (ZMod.natCast_eq_zero_iff _ _).mpr div

lemma three_norm (n t : ℕ) (h : ¬3∣n) (eq : (t:ZMod 3)=(n:ZMod 3)+1) : ¬3∣t^2+t+1 := by
  have test : ∀ a : ZMod 3, a≠0 → (a+1)^2+(a+1)+1≠0 := by decide
  intro div
  have z : (t:ZMod 3)^2+t+1=0 := by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr div
  rw [eq] at z; exact test n (fun e => h ((ZMod.natCast_eq_zero_iff _ _).mp e)) z

lemma adjacent_composite (n : ℕ) (hn : 15 ≤ n) (h3 : ¬3∣n) (t N k : ℕ)
    (shape : t+2=n ∧ N=n ∧ k=0 ∨ t=n+1 ∧ N=n+3 ∧ k=1)
    (composite : ¬(t^2+t+1).Prime) :
    ∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2) := by
  let z := t^2+t+1
  let q := z.minFac
  have tp : 2 ≤ t := by rcases shape with ⟨e,_,_⟩|⟨e,_,_⟩ <;> omega
  have zp : 1 < z := by dsimp only [z]; nlinarith
  have pp : q.Prime := Nat.minFac_prime (by omega)
  have d : q∣z := Nat.minFac_dvd _
  have sq : q^2 ≤ z := Nat.minFac_sq_le_self (by omega) composite
  have eq3 : (t:ZMod 3)=(n:ZMod 3)+1 := by
    rcases shape with ⟨e,_,_⟩|⟨e,_,_⟩
    · rw [←e]; push_cast
      have zero : (2:ZMod 3)+1=0 := by decide
      linear_combination -zero
    · rw [e]; push_cast; rfl
  have ng2 := odd_norm t
  have ng3 := three_norm n t h3 eq3
  have qh : 3 < q := by
    have lower := pp.two_le
    by_contra! h
    rcases (show q=2 ∨ q=3 by omega) with h|h <;> rw [h] at d <;> contradiction
  have qt : q ≤ t := by
    by_contra! bad
    have bound := Nat.mul_self_le_mul_self (show t+1 ≤ q by omega)
    dsimp only [z] at sq; nlinarith
  have qn : q ≤ n := by
    rcases shape with ⟨e,_,_⟩|⟨e,_,_⟩
    · omega
    · by_contra! bad
      have qt' : q=t := by omega
      have divt : t∣t^2+t := by exact ⟨t+1,by ring⟩
      have dz : t∣t^2+t+1 := by simpa [z,qt'] using d
      have one : t∣1 := (Nat.dvd_add_iff_right divt).mpr dz
      have := Nat.le_of_dvd (by decide : 0 < 1) one; omega
  have hz : (t:ZMod q)^2+t+1=0 := by simpa [z] using (ZMod.natCast_eq_zero_iff _ _).mpr d
  have root : (N:ZMod q)^2-3*N+3=0 := by
    rcases shape with ⟨ht,hN,_⟩|⟨ht,hN,_⟩
    · rw [hN,←ht]; push_cast; linear_combination hz
    · rw [hN]; rw [ht] at hz; push_cast at hz ⊢; linear_combination hz
  apply adjacent_criterion n q pp qh qn N k _ root
  rcases shape with h|h
  · exact Or.inl h.2
  · exact Or.inr h.2
end OMA.SunTriples

namespace OMA.SunTriples
theorem multiple_three (n : ℕ) (hn : 6 ≤ n) (d : 3∣n) :
    ∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2) := by
  obtain ⟨t,e⟩ := d
  refine ⟨t-1,t-1,t,t+1,by omega,by omega,by omega,by omega,by omega,?_⟩
  rw [show t-1+1=t by omega,show t-1+2=t+1 by omega]

theorem away_from_seven (n : ℕ) (hn : 15 ≤ n) (no : ¬7∣n) :
    ∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2) := by
  let t := (n-14)/7
  have nz : n%7≠0 := fun e => no (Nat.dvd_of_mod_eq_zero e)
  have modn := Nat.mod_lt n (by decide : 0 < 7)
  have digit : n%7=1 ∨ n%7=2 ∨ n%7=3 ∨ n%7=4 ∨ n%7=5 ∨ n%7=6 := by omega
  have eq : n=14+7*t+n%7 := by dsimp only [t]; omega
  rcases digit with j|j|j|j|j|j
  · refine ⟨2*t+3,2*t+3,1*t+2,4*t+10,by omega,by omega,by omega,by omega,by omega,?_⟩
    ring
  · refine ⟨2*t+4,4*t+8,2*t+5,1*t+3,by omega,by omega,by omega,by omega,by omega,?_⟩
    ring
  · refine ⟨2*t+4,2*t+4,4*t+10,1*t+3,by omega,by omega,by omega,by omega,by omega,?_⟩
    ring
  · refine ⟨2*t+4,1*t+2,4*t+10,2*t+6,by omega,by omega,by omega,by omega,by omega,?_⟩
    ring
  · refine ⟨2*t+4,1*t+2,2*t+5,4*t+12,by omega,by omega,by omega,by omega,by omega,?_⟩
    ring
  · refine ⟨2*t+5,4*t+10,1*t+3,2*t+7,by omega,by omega,by omega,by omega,by omega,?_⟩
    ring

theorem fourteen_fails : ¬∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=14 ∧
    a*b*c=r*(r+1)*(r+2) := by
  rintro ⟨r,a,b,c,rp,ap,bp,cp,eq,prod⟩
  have cap : ∀ i j : Fin 15, i.val*j.val*(14-(i.val+j.val)) ≤ 100 := by decide +kernel
  have le := cap ⟨a,by omega⟩ ⟨b,by omega⟩
  have cc : c=14-(a+b) := by omega
  change a*b*(14-(a+b))  ≤  100 at le
  rw [←cc,prod] at le
  have rl : r < 4 := by
    by_contra! big
    have s := Nat.mul_le_mul big (show 5 ≤ r+1 by omega)
    have t := Nat.mul_le_mul s (show 6 ≤ r+2 by omega)
    omega
  have bad : ∀ (i : Fin 4) (j k : Fin 15), 0 < i.val → 0 < j.val → 0 < k.val → j.val+k.val < 14 →
       j.val*k.val*(14-(j.val+k.val))≠i.val*(i.val+1)*(i.val+2) := by decide +kernel
  exact bad ⟨r,rl⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ rp ap bp (by change a+b < 14; omega) (by simpa [←cc] using prod)
end OMA.SunTriples

namespace OMA.SunTriples
set_option maxHeartbeats 800000 in
theorem through_512 (n : ℕ) (hn : 15 ≤ n) (bound : n ≤ 512) :
    ∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2) := by
  by_cases seven : 7∣n
  · by_cases three : 3∣n
    · exact multiple_three n (by omega) three
    · have nz : n%3≠0 := fun e => three (Nat.dvd_of_mod_eq_zero e)
      have z := Nat.mod_eq_zero_of_dvd seven
      let t := n/21
      have cls : n=21*t+7 ∨ n=21*t+14 := by dsimp only [t]; omega
      rcases cls with e|e
      · have lo : 1 ≤ t := by omega
        have hi : t ≤ 24 := by omega
        rw [e]; interval_cases t
        · exact ⟨5,2,5,21,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨7,3,4,42,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨12,2,26,42,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨7,1,6,84,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨18,8,9,95,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨18,2,36,95,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨14,2,12,140,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨18,1,60,114,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨21,2,33,161,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨35,14,18,185,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨26,2,54,182,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨18,1,30,228,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨13,2,5,273,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨19,2,14,285,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨35,3,60,259,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨14,2,5,336,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨27,7,9,348,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨26,3,18,364,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨26,2,26,378,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨27,3,18,406,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨48,6,50,392,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨36,6,19,444,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨25,1,39,450,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨26,1,42,468,by decide,by decide,by decide,by decide,by decide,by decide⟩
      · have lo : 1 ≤ t := by omega
        have hi : t ≤ 23 := by omega
        rw [e]; interval_cases t
        · exact ⟨4,1,4,30,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨6,1,7,48,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨15,3,34,40,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨14,4,10,84,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨14,1,48,70,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨13,3,7,130,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨27,6,29,126,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨12,1,13,168,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨18,4,9,190,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨13,1,13,210,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨18,2,15,228,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨21,6,7,253,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨14,3,4,280,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨26,1,91,216,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨35,2,105,222,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨43,3,132,215,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨12,1,6,364,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨42,3,88,301,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨54,4,189,220,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨11,1,4,429,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨32,1,102,352,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨61,18,31,427,by decide,by decide,by decide,by decide,by decide,by decide⟩
        · exact ⟨32,1,88,408,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact away_from_seven n hn seven
end OMA.SunTriples

namespace OMA.SunTriples

lemma middle_composite (n : ℕ) (hn : 15 ≤ n) (h3 : ¬3∣n)
    (bad : ¬(if n%2=0 then n^2+3 else (n^2+3)/4).Prime) :
    ∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2) := by
  have n3 : ¬3∣n^2+3 := by
    intro d
    have test : ∀ x : ZMod 3, x≠0 → x^2+3≠0 := by decide
    apply test n (fun h => h3 ((ZMod.natCast_eq_zero_iff _ _).mp h))
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr d
  by_cases even : n%2=0
  · rw [if_pos even] at bad
    apply composite_factor n (n^2+3) (by omega) (by nlinarith) le_rfl (dvd_refl _) _ n3 bad
    intro d
    have norm : (n:ZMod 2)^2+3=0 := by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr d
    have z := (ZMod.natCast_eq_zero_iff n 2).mpr (Nat.dvd_of_mod_eq_zero even)
    rw [z] at norm
    exact (by decide : (0:ZMod 2)^2+3≠0) norm
  · rw [if_neg even] at bad
    let t := n/2
    have eq : n=2*t+1 := by dsimp [t]; omega
    have en : n^2+3=4*(t^2+t+1) := by rw [eq]; ring
    have den : (n^2+3)/4=t^2+t+1 := by rw [en]; omega
    rw [den] at bad
    have dz : t^2+t+1 ∣ n^2+3 := ⟨4,by rw [en,mul_comm]⟩
    apply composite_factor n (t^2+t+1) (by omega) _ (by omega) dz (odd_norm t)
       (fun div => n3 (dvd_trans div dz)) bad
    have tp : 1 ≤ t := by omega
    nlinarith

theorem exceptional_only (n : ℕ) (hn : 15 ≤ n)
    (bad : ¬∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2)) :
    7∣n ∧ ¬3∣n ∧ (if n%2=0 then n^2+3 else (n^2+3)/4).Prime ∧
      ((n-2)^2+(n-2)+1).Prime ∧ ((n+1)^2+(n+1)+1).Prime := by
  have seven : 7∣n := by by_contra h; exact bad (away_from_seven n hn h)
  have three : ¬3∣n := fun h => bad (multiple_three n (by omega) h)
  refine ⟨seven,three,?_,?_,?_⟩
  · by_contra h; exact bad (middle_composite n hn three h)
  · by_contra h
    exact bad (adjacent_composite n hn three (n-2) n 0 (Or.inl ⟨by omega,rfl,rfl⟩) h)
  · by_contra h
    exact bad (adjacent_composite n hn three (n+1) (n+3) 1 (Or.inr ⟨rfl,rfl,rfl⟩) h)

end OMA.SunTriples

namespace OMA.SunTriples
/- Explicit witnesses for the simultaneous-prime cases found up to twenty thousand. -/
set_option maxHeartbeats 500000 in
theorem recorded_witnesses (n : ℕ) (listed : n ∈ ({77,140,350,532,581,784,2240,2261,3052,4109,5138,5642,6790,6916,7504,7931,8477,9464,10318,10430,12229,13685,14378,14518,15484,17605,18074,18760,19250,19334} : Finset ℕ)) :
    ∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨15,3,34,40,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨13,3,7,130,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨43,3,132,215,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨35,1,111,420,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨32,4,16,561,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨62,2,224,558,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨77,1,237,2002,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨32,1,16,2244,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨124,21,31,3000,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨95,1,228,3880,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨273,330,13,4795,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨270,18,204,5420,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨238,30,68,6692,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨104,12,14,6890,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨70,1,48,7455,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨151,2,228,7701,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨204,10,103,8364,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨155,13,31,9420,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨174,5,105,10208,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨62,2,12,10416,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨280,2,987,11240,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨322,27,92,13566,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨153,5,51,14322,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨90,2,26,14490,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨246,6,164,15314,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨323,150,13,17442,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨117,7,13,18054,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨329,3,662,18095,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨308,70,22,19158,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨503,2,4242,15090,by decide,by decide,by decide,by decide,by decide,by decide⟩
end OMA.SunTriples

namespace OMA.SunTriples
open OMA.S_mo_507228
lemma as_product (n : ℕ)
    (w : ∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2)) :
    sumWithProduct 3 n := by
  obtain ⟨r,a,b,c,rp,ap,bp,cp,total,prod⟩ := w
  refine ⟨r,rp,![a,b,c],?_,?_,?_⟩
  · intro i; fin_cases i <;> assumption
  · simpa [Fin.sum_univ_succ,add_assoc] using total
  · simpa [Fin.prod_univ_succ,mul_assoc] using prod

lemma from_product (n : ℕ) (h : sumWithProduct 3 n) :
    ∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2) := by
  obtain ⟨r,rp,x,pos,total,prod⟩ := h
  refine ⟨r,x 0,x 1,x 2,rp,pos _,pos _,pos _,?_,?_⟩
  · simpa [Fin.sum_univ_succ,add_assoc] using total
  · simpa [Fin.prod_univ_succ,mul_assoc] using prod

theorem exact_finite_threshold : (¬sumWithProduct 3 14) ∧
    ∀ n : ℕ, 15 ≤ n → n ≤ 512 → sumWithProduct 3 n := by
  exact ⟨fun h => fourteen_fails (from_product _ h), fun n lo hi => as_product n (through_512 n lo hi)⟩
end OMA.SunTriples

namespace OMA.R_mo_507228_R1_H2_R1
open OMA.SunTriples

/-- The only possible even exceptions beyond 512 are multiples of seven outside
the multiples of three for which all three displayed quadratic values are prime. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, A ≤ n → 512 < n → n%2=0 → 7∣n → (¬3∣n) →
    (n^2+3).Prime → ((n-2)^2+(n-2)+1).Prime → ((n+1)^2+(n+1)+1).Prime →
    ∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2)

/-- For odd possible exceptions only the odd part of n squared plus three is tested.
Every odd square is one modulo eight, so this part is obtained by dividing by four. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, B ≤ n → 512 < n → n%2≠0 → 7∣n → (¬3∣n) →
    ((n^2+3)/4).Prime → ((n-2)^2+(n-2)+1).Prime → ((n+1)^2+(n+1)+1).Prime →
    ∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2)

theorem main : H1 → H2 → OMA.R_mo_507228_R1.H2 := by
  rintro ⟨A,even⟩ ⟨B,odd⟩
  refine ⟨max 15 (max A B),by omega,?_⟩
  intro n hn
  have lo : 15 ≤ n := by omega
  by_cases hi : n ≤ 512
  · exact as_product n (through_512 n lo hi)
  · by_contra bad
    have nw : ¬∃ r a b c : ℕ, 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n ∧ a*b*c=r*(r+1)*(r+2) :=
      fun w => bad (as_product n w)
    obtain ⟨seven,three,mid,left,right⟩ := exceptional_only n lo nw
    by_cases e : n%2=0
    · rw [if_pos e] at mid
      exact nw (even n (by omega) (by omega) e seven three mid left right)
    · rw [if_neg e] at mid
      exact nw (odd n (by omega) (by omega) e seven three mid left right)
end OMA.R_mo_507228_R1_H2_R1
