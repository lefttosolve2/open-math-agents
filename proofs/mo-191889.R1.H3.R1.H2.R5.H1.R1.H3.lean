import OMAReductions.R_mo_191889_R1_H3_R1_H2_R5_H1_R1
open private OMA.R_mo_191889_R1_H3_R1.powerful_descent from OMAReductions.R_mo_191889_R1_H3_R1
namespace PowerfulEuclid.GaussianResidues
private theorem projection_square {F : Type*} [Field F] {A C x : F}
    (two : (2:F)≠0) (xn : x≠0) (rel : 2*x^2=A^3*C^2) :
    A≠0 ∧ C≠0 ∧ IsSquare (2*A) := by
  have nz : A^3*C^2≠0 := rel ▸ mul_ne_zero two (pow_ne_zero _ xn)
  obtain ⟨a,c⟩:=mul_ne_zero_iff.mp nz
  have an : A≠0 := by rintro rfl;simp at a
  have cn : C≠0 := by rintro rfl;simp at c
  refine ⟨an,cn,2*x/(A*C),?_⟩
  field_simp [an,cn]
  linear_combination -rel

theorem projected {b k x y : ℕ} (odd : Odd b) (kp : 0<k) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) : ∃ B W : GaussianInt, B.norm=b ∧ W.norm=k ∧
    (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt)=B^3*W^2 ∧
    ∀ p : ℕ,p.Prime → 2<p → p∣k →
      ∃ s : ZMod p, s*s= -1 ∧ (B.re:ZMod p)+B.im*s≠0 ∧ IsSquare (2*((B.re:ZMod p)+B.im*s)) := by
  obtain ⟨B,W,fac,nb,nk⟩:=OMA.R_mo_191889_R1_H3_R1.powerful_descent odd kp cop eq
  refine ⟨B,W,nb,nk,fac,?_⟩
  intro p prime large dvd
  letI : Fact p.Prime := ⟨prime⟩
  have two : (2:ZMod p)≠0 := by
    have h := (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) large)
    exact_mod_cast h
  have zk:=(ZMod.natCast_eq_zero_iff k p).mpr dvd
  have sum:=congrArg (fun v : ℕ=>(v:ZMod p)) eq
  push_cast at sum
  simp only [zk,zero_pow (by decide : 2≠0),mul_zero] at sum
  have no (a : (x:ZMod p)=0) (b : (y:ZMod p)=0) : False :=
    (Nat.not_coprime_of_dvd_of_dvd prime.one_lt ((ZMod.natCast_eq_zero_iff _ _).mp a) ((ZMod.natCast_eq_zero_iff _ _).mp b)) cop
  have yn : (y:ZMod p)≠0 := fun hy=>no (by simpa [hy] using sum) hy
  have xn : (x:ZMod p)≠0 := fun hx=>no hx (by simpa [hx] using sum)
  let s:=(x:ZMod p)^2/y^2
  have ss : s*s= -1 := by dsimp [s];field_simp [yn];linear_combination sum
  let proj : GaussianInt →+* ZMod p := Zsqrtd.lift ⟨s,by simpa using ss⟩
  have mapped:=congrArg proj fac
  rw [map_mul,map_pow,map_pow] at mapped
  let A:=(B.re:ZMod p)+B.im*s
  let C:=(W.re:ZMod p)+W.im*s
  change (((x:ℤ)^2:ℤ):ZMod p)+(((y:ℤ)^2:ℤ):ZMod p)*s=A^3*C^2 at mapped
  push_cast at mapped
  have yrel : (y:ZMod p)^2*s=x^2 := by dsimp [s];field_simp [yn]
  rw [yrel] at mapped
  obtain ⟨an,cn,⟨u,us⟩⟩:=projection_square two xn (show 2*(x:ZMod p)^2=A^3*C^2 by linear_combination mapped)
  exact ⟨s,ss,an,u,us⟩
end PowerfulEuclid.GaussianResidues

namespace PowerfulEuclid.GaussianResidues

private theorem normPrime {P : GaussianInt} {p : ℕ} (prime : p.Prime) (norm : P.norm=(p:ℤ)) : Prime P := by
  apply irreducible_iff_prime.mp
  rw [irreducible_iff]
  constructor
  · intro u
    have h:=(Zsqrtd.norm_eq_one_iff' (by decide) P).mpr u
    have := prime.one_lt
    omega
  · intro a b eq
    have nn : a.norm.natAbs*b.norm.natAbs=p := by
      simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs ((Zsqrtd.norm_mul a b).symm.trans ((congrArg Zsqrtd.norm eq.symm).trans norm))
    obtain h|h:=prime.prime.irreducible.isUnit_or_isUnit (a:=a.norm.natAbs) (b:=b.norm.natAbs) nn.symm
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp (Nat.isUnit_iff.mp h))
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp (Nat.isUnit_iff.mp h))

private theorem peel {P w : GaussianInt} {p q : ℕ} (prime : p.Prime) (np : P.norm=(p:ℤ))
    (nw : w.norm=(p:ℤ)*q) : ∃ s v : GaussianInt, (s=P ∨ s=star P) ∧ w=s*v ∧ v.norm=(q:ℤ) := by
  have pp:=normPrime prime np
  have pair : P∣w*star w := by
    rw [←Zsqrtd.norm_eq_mul_conj,nw]
    push_cast
    have coeff : (p:GaussianInt)=P*star P := by simpa only [np,Int.cast_natCast] using Zsqrtd.norm_eq_mul_conj P
    rw [coeff]
    exact ⟨star P*(q:GaussianInt),mul_assoc _ _ _⟩
  have choice : ∃ s : GaussianInt, (s=P ∨ s=star P) ∧ s∣w := by
    obtain a|b:=pp.dvd_or_dvd pair
    · exact ⟨P,Or.inl rfl,a⟩
    · obtain ⟨u,hu⟩:=b
      refine ⟨star P,Or.inr rfl,star u,?_⟩
      simpa only [star_star,star_mul,mul_comm] using congrArg star hu
  obtain ⟨s,hs,v,hv⟩:=choice
  have ns : s.norm=(p:ℤ) := by rcases hs with h|h <;> simp [h,Zsqrtd.norm_conj,np]
  have rel:=nw
  rw [hv,Zsqrtd.norm_mul,ns] at rel
  exact ⟨s,v,hs,hv,mul_left_cancel₀ (show (p:ℤ)≠0 by exact_mod_cast prime.ne_zero) rel⟩

def unitList : List GaussianInt := [⟨1,0⟩,⟨-1,0⟩,⟨0,1⟩,⟨0,-1⟩]

private theorem in_units {u : GaussianInt} (nu : u.norm=1) : u∈unitList := by
  obtain ⟨a,b⟩:=u
  change a*a-(-1)*b*b=1 at nu
  have ha : -1≤a ∧ a≤1 := by
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg b,sq_nonneg (a+1),sq_nonneg (a-1),mul_self_le_mul_self (by omega : 0≤(2:ℤ)) (show (2:ℤ)≤|a| by rw [le_abs];omega),sq_abs a]
  have hb : -1≤b ∧ b≤1 := by
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg a,mul_self_le_mul_self (by omega : 0≤(2:ℤ)) (show (2:ℤ)≤|b| by rw [le_abs];omega),sq_abs b]
  obtain ⟨al,ar⟩:=ha
  obtain ⟨bl,br⟩:=hb
  interval_cases a <;> interval_cases b <;> first | decide | norm_num at nu

def reps (P Q : GaussianInt) : List GaussianInt := ([P,star P]:List GaussianInt).flatMap fun s=>
  ([Q,star Q]:List GaussianInt).flatMap fun t=>unitList.map fun u=>s*(t*u)

theorem in_reps {w P Q : GaussianInt} {p q : ℕ} (pp : p.Prime) (pq : q.Prime)
    (np : P.norm=(p:ℤ)) (nq : Q.norm=(q:ℤ)) (nw : w.norm=(p:ℤ)*q) : w∈reps P Q := by
  obtain ⟨s,v,hs,hv,nn⟩:=peel pp np nw
  obtain ⟨t,u,ht,hu,uu⟩:=peel (q:=1) pq nq (by simpa using nn)
  refine List.mem_flatMap.mpr ⟨s,by simp [hs],List.mem_flatMap.mpr ⟨t,by simp [ht],List.mem_map.mpr ⟨u,in_units (by simpa using uu),?_⟩⟩⟩
  rw [hv,hu]
end PowerfulEuclid.GaussianResidues

namespace PowerfulEuclid.GaussianResidues.ProductSieve
def trialModulus : ℕ := 0x452ff5d8055b65c06cf2399a45d6cc533c3322259cbd4287cef830d3fafbc96eeb8597225a30545b12d03a0ea5e76362702a3cab0dba4c321a7b6c12442a8611ce0c7836b6731f940f7784f4a3c6f29f45028a244567143fcaae8736bd7abc50d67ec86b5e4b862f61d9c7204e96bf8b87e608b34c065aa4bd51b648d5fc31579e782d471d9c3dd54f8bdea18a720ec669c06208d4e8b89cbb9c838955e3eebdffe539a539215f38ceee4dde4edc6c253258e0f544a5546836ccdc597a60f32143a3a62a58c5621d2095fe3eb945af159110ca9ab3894bbb0757e7a6cd24130a36d6fbfe3589a8251a0f1e415b676719a46078ac80dda110ef138830ecabfe7b44c1c632c1db6914e2922a7749988b742fd50b618b4a319d44e446fd08bf981c524950b7ae1fce5208ba1babbb801e17e15f8f0f8ba51ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem trial_modulus_eq : trialModulus=Nat.factorial 400 := by decide +kernel

def primeQuick (n : ℕ) : Bool := if n≤400 then decide n.Prime else decide (n<401^2 ∧ n.Coprime trialModulus)
theorem prime_of_quick {n : ℕ} (ok : primeQuick n=true) : n.Prime := by
  unfold primeQuick at ok
  split at ok
  · exact of_decide_eq_true ok
  · rename_i large
    obtain ⟨bd,cop⟩:=of_decide_eq_true ok
    by_contra no
    have sq:=Nat.minFac_sq_le_self (n:=n) (by omega) no
    have small : n.minFac≤400 := by
      by_contra! h
      have hh:=Nat.pow_le_pow_left (show 401≤n.minFac by omega) 2
      omega
    have fac:=Nat.dvd_factorial (Nat.minFac_pos n) small
    rw [←trial_modulus_eq] at fac
    exact (Nat.not_coprime_of_dvd_of_dvd (Nat.minFac_prime (show n≠1 by omega)).one_lt (Nat.minFac_dvd n) fac) cop
end PowerfulEuclid.GaussianResidues.ProductSieve

namespace PowerfulEuclid.GaussianResidues.ProductSieve

def compatibleMask (p M : ℕ) := (List.range p).all fun i=> !M.testBit (i*i%p)
def marked (M p : ℕ) (x : ℤ) := M.testBit (x%(p:ℤ)).toNat

theorem no_square_of_mask {p M : ℕ} (pp : p.Prime) (ok : compatibleMask p M=true) {x : ℤ}
    (has : marked M p x=true) : ¬IsSquare (x:ZMod p) := by
  haveI : NeZero p := ⟨pp.ne_zero⟩
  rintro ⟨u,eq⟩
  have clear:=List.all_eq_true.mp ok u.val (List.mem_range.mpr (ZMod.val_lt u))
  have cast := congrArg Int.toNat (ZMod.val_intCast (n:=p) x)
  simp only [Int.toNat_natCast] at cast
  unfold marked at has
  rw [←cast,eq,ZMod.val_mul] at has
  simp [has] at clear

end PowerfulEuclid.GaussianResidues.ProductSieve
namespace PowerfulEuclid.GaussianResidues
namespace PrimeCofactor
open ProductSieve

def candidates (P : GaussianInt) : List GaussianInt := ([P,star P]:List GaussianInt).flatMap fun s=>unitList.map fun u=>s*u

private theorem prime_reps {B P : GaussianInt} {p : ℕ} (prime : p.Prime)
    (np : P.norm=(p:ℤ)) (nb : B.norm=(p:ℤ)) : B∈candidates P := by
  obtain ⟨v,u,hs,eq,nu⟩:=PowerfulEuclid.GaussianResidues.peel (q:=1) prime np (by simpa using nb)
  exact List.mem_flatMap.mpr ⟨v,by simp [hs],List.mem_map.mpr ⟨u,PowerfulEuclid.GaussianResidues.in_units (by simpa using nu),eq.symm⟩⟩

def mask17 : ℕ := 23784
def incompatible (B : GaussianInt) : Bool :=
  marked mask17 17 (2*(B.re+4*B.im)) && marked mask17 17 (2*(B.re-4*B.im))

private theorem impossible {B : GaussianInt} (bad : incompatible B=true) {s : ZMod 17}
    (root : s*s= -1) (square : IsSquare (2*((B.re:ZMod 17)+B.im*s))) : False := by
  have allRoots : ∀ z : ZMod 17,z*z= -1 → z=4 ∨ z= -4 := by decide +kernel
  have valid : compatibleMask 17 mask17=true := by decide +kernel
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp bad
  obtain rfl|rfl:=allRoots s root
  · apply no_square_of_mask (by decide : Nat.Prime 17) valid a
    push_cast
    simpa only [mul_comm (4:ZMod 17)] using square
  · apply no_square_of_mask (by decide : Nat.Prime 17) valid b
    push_cast
    simpa only [mul_neg,←sub_eq_add_neg,mul_comm (4:ZMod 17)] using square

theorem excludes {b k x y : ℕ} {P : GaussianInt} (prime : b.Prime) (np : P.norm=(b:ℤ))
    (row : (candidates P).all incompatible=true) (odd : Odd b) (div : 17∣k) (kp : 0<k) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) : False := by
  obtain ⟨B,W,nb,_,_,all⟩:=projected odd kp cop eq
  obtain ⟨s,root,_,square⟩:=all 17 (by decide) (by decide) div
  exact impossible (List.all_eq_true.mp row B (prime_reps prime np nb)) root square
end PrimeCofactor
end PowerfulEuclid.GaussianResidues

namespace PowerfulEuclid.GaussianResidues.PrimeCofactor
open ProductSieve
structure Entry where
  b : ℕ
  g : GaussianInt

def passes (r : Entry) := decide (10000<r.b ∧ r.b≤100000 ∧ primeQuick r.b=true ∧ r.b%16=1 ∧ r.g.norm=(r.b:ℤ)) && (candidates r.g).all incompatible
def rows0 : List Entry := [⟨10337,⟨64,79⟩⟩,⟨10657,⟨64,81⟩⟩,⟨11777,⟨31,104⟩⟩,⟨11953,⟨17,108⟩⟩,⟨12049,⟨32,105⟩⟩,⟨12241,⟨55,96⟩⟩,⟨12401,⟨49,100⟩⟩,⟨13009,⟨60,97⟩⟩,⟨13217,⟨49,104⟩⟩,⟨13313,⟨52,103⟩⟩,⟨13633,⟨33,112⟩⟩,⟨13649,⟨68,95⟩⟩,⟨13681,⟨15,116⟩⟩,⟨13873,⟨47,108⟩⟩,⟨14033,⟨68,97⟩⟩,⟨14401,⟨1,120⟩⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem ok0 : rows0.all passes=true := by decide +kernel
def rows16 : List Entry := [⟨14449,⟨7,120⟩⟩,⟨14561,⟨20,119⟩⟩,⟨14737,⟨24,119⟩⟩,⟨15313,⟨87,88⟩⟩,⟨15649,⟨68,105⟩⟩,⟨15761,⟨40,119⟩⟩,⟨15937,⟨36,121⟩⟩,⟨16001,⟨25,124⟩⟩,⟨16097,⟨44,119⟩⟩,⟨16193,⟨8,127⟩⟩,⟨16273,⟨12,127⟩⟩,⟨17137,⟨89,96⟩⟩,⟨17393,⟨68,113⟩⟩,⟨17569,⟨87,100⟩⟩,⟨18097,⟨76,111⟩⟩,⟨18481,⟨16,135⟩⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem ok16 : rows16.all passes=true := by decide +kernel
def rows32 : List Entry := [⟨19073,⟨92,103⟩⟩,⟨19457,⟨31,136⟩⟩,⟨20129,⟨23,140⟩⟩,⟨20161,⟨44,135⟩⟩,⟨20177,⟨41,136⟩⟩,⟨20353,⟨63,128⟩⟩,⟨20929,⟨52,135⟩⟩,⟨21089,⟨8,145⟩⟩,⟨21169,⟨12,145⟩⟩,⟨21713,⟨73,128⟩⟩,⟨21841,⟨104,105⟩⟩,⟨22193,⟨17,148⟩⟩,⟨22721,⟨65,136⟩⟩,⟨23201,⟨20,151⟩⟩,⟨23537,⟨71,136⟩⟩,⟨24097,⟨36,151⟩⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem ok32 : rows32.all passes=true := by decide +kernel
def rows48 : List Entry := [⟨25073,⟨68,143⟩⟩,⟨25457,⟨104,121⟩⟩,⟨25601,⟨1,160⟩⟩,⟨25793,⟨97,128⟩⟩,⟨25841,⟨79,140⟩⟩,⟨25889,⟨17,160⟩⟩,⟨26161,⟨81,140⟩⟩,⟨26737,⟨49,156⟩⟩,⟨26801,⟨76,145⟩⟩,⟨27617,⟨116,119⟩⟩,⟨27697,⟨111,124⟩⟩,⟨28097,⟨116,121⟩⟩,⟨28817,⟨16,169⟩⟩,⟨29137,⟨24,169⟩⟩,⟨29537,⟨119,124⟩⟩,⟨29921,⟨55,164⟩⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem ok48 : rows48.all passes=true := by decide +kernel
def rows64 : List Entry := [⟨30497,⟨44,169⟩⟩,⟨30689,⟨8,175⟩⟩,⟨31153,⟨88,153⟩⟩,⟨31873,⟨92,153⟩⟩,⟨32321,⟨80,161⟩⟩,⟨32369,⟨113,140⟩⟩,⟨32401,⟨1,180⟩⟩,⟨32801,⟨100,151⟩⟩,⟨33457,⟨81,164⟩⟩,⟨33617,⟨104,151⟩⟩,⟨33713,⟨103,152⟩⟩,⟨33809,⟨65,172⟩⟩,⟨34033,⟨52,177⟩⟩,⟨34273,⟨28,183⟩⟩,⟨34849,⟨120,143⟩⟩,⟨35089,⟨40,183⟩⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem ok64 : rows64.all passes=true := by decide +kernel
def rows80 : List Entry := [⟨35393,⟨7,188⟩⟩,⟨35521,⟨36,185⟩⟩,⟨35617,⟨84,169⟩⟩,⟨36209,⟨103,160⟩⟩,⟨36433,⟨33,188⟩⟩,⟨36497,⟨4,191⟩⟩,⟨36529,⟨48,185⟩⟩,⟨37409,⟨128,145⟩⟩,⟨37489,⟨25,192⟩⟩,⟨37537,⟨81,176⟩⟩,⟨37889,⟨100,167⟩⟩,⟨38977,⟨121,156⟩⟩,⟨39041,⟨25,196⟩⟩,⟨39761,⟨119,160⟩⟩,⟨39937,⟨39,196⟩⟩,⟨40529,⟨23,200⟩⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem ok80 : rows80.all passes=true := by decide +kernel
def rows96 : List Entry := [⟨40577,⟨64,191⟩⟩,⟨40609,⟨105,172⟩⟩,⟨41057,⟨119,164⟩⟩,⟨41761,⟨144,145⟩⟩,⟨41969,⟨88,185⟩⟩,⟨42209,⟨47,200⟩⟩,⟨42433,⟨72,193⟩⟩,⟨42577,⟨31,204⟩⟩,⟨42929,⟨145,148⟩⟩,⟨42961,⟨120,169⟩⟩,⟨43201,⟨60,199⟩⟩,⟨43777,⟨136,159⟩⟩,⟨43793,⟨23,208⟩⟩,⟨45137,⟨119,176⟩⟩,⟨45377,⟨76,199⟩⟩,⟨45569,⟨25,212⟩⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem ok96 : rows96.all passes=true := by decide +kernel
def rows112 : List Entry := [⟨45697,⟨96,191⟩⟩,⟨45841,⟨65,204⟩⟩,⟨45953,⟨103,188⟩⟩,⟨47137,⟨151,156⟩⟩,⟨47681,⟨116,185⟩⟩,⟨47857,⟨79,204⟩⟩,⟨48017,⟨119,184⟩⟩,⟨48449,⟨7,220⟩⟩,⟨48497,⟨121,184⟩⟩,⟨49009,⟨153,160⟩⟩,⟨49121,⟨136,175⟩⟩,⟨50129,⟨20,223⟩⟩,⟨50273,⟨73,212⟩⟩,⟨50321,⟨64,215⟩⟩,⟨50753,⟨32,223⟩⟩,⟨50849,⟨68,215⟩⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem ok112 : rows112.all passes=true := by decide +kernel
def rows128 : List Entry := [⟨51169,⟨137,180⟩⟩,⟨51217,⟨104,201⟩⟩,⟨51361,⟨144,175⟩⟩,⟨52769,⟨113,200⟩⟩,⟨53089,⟨140,183⟩⟩,⟨53569,⟨135,188⟩⟩,⟨53617,⟨16,231⟩⟩,⟨54673,⟨132,193⟩⟩,⟨54721,⟨64,225⟩⟩,⟨55793,⟨143,188⟩⟩,⟨55921,⟨15,236⟩⟩,⟨56081,⟨140,191⟩⟩,⟨56113,⟨167,168⟩⟩,⟨57697,⟨24,239⟩⟩,⟨58897,⟨136,201⟩⟩,⟨58913,⟨68,233⟩⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem ok128 : rows128.all passes=true := by decide +kernel
def rows144 : List Entry := [⟨59009,⟨103,220⟩⟩,⟨59377,⟨36,241⟩⟩,⟨59441,⟨145,196⟩⟩,⟨59729,⟨100,223⟩⟩,⟨59921,⟨65,236⟩⟩,⟨60337,⟨144,199⟩⟩,⟨60737,⟨71,236⟩⟩,⟨60961,⟨169,180⟩⟩,⟨61153,⟨12,247⟩⟩,⟨62017,⟨4,249⟩⟩,⟨63377,⟨164,191⟩⟩,⟨63649,⟨132,215⟩⟩,⟨63793,⟨17,252⟩⟩,⟨63809,⟨172,185⟩⟩,⟨64513,⟨132,217⟩⟩,⟨64609,⟨60,247⟩⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem ok144 : rows144.all passes=true := by decide +kernel
def rows160 : List Entry := [⟨64817,⟨121,224⟩⟩,⟨65537,⟨1,256⟩⟩,⟨65809,⟨28,255⟩⟩,⟨66449,⟨20,257⟩⟩,⟨66721,⟨105,236⟩⟩,⟨67073,⟨32,257⟩⟩,⟨67169,⟨137,220⟩⟩,⟨67217,⟨41,256⟩⟩,⟨67409,⟨80,247⟩⟩,⟨68161,⟨56,255⟩⟩,⟨68897,⟨104,241⟩⟩,⟨69233,⟨8,263⟩⟩,⟨69313,⟨12,263⟩⟩,⟨70321,⟨25,264⟩⟩,⟨70481,⟨16,265⟩⟩,⟨70753,⟨137,228⟩⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem ok160 : rows160.all passes=true := by decide +kernel
def rows176 : List Entry := [⟨72353,⟨23,268⟩⟩,⟨72577,⟨161,216⟩⟩,⟨72977,⟨151,224⟩⟩,⟨74017,⟨24,271⟩⟩,⟨74561,⟨95,256⟩⟩,⟨75377,⟨44,271⟩⟩,⟨76481,⟨191,200⟩⟩,⟨76753,⟨183,208⟩⟩,⟨76961,⟨169,220⟩⟩,⟨77249,⟨193,200⟩⟩,⟨77521,⟨164,225⟩⟩,⟨77569,⟨112,255⟩⟩,⟨78017,⟨196,199⟩⟩,⟨78497,⟨151,236⟩⟩,⟨79201,⟨55,276⟩⟩,⟨80273,⟨137,248⟩⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem ok176 : rows176.all passes=true := by decide +kernel
def rows192 : List Entry := [⟨80513,⟨193,208⟩⟩,⟨80737,⟨9,284⟩⟩,⟨81281,⟨25,284⟩⟩,⟨81761,⟨119,260⟩⟩,⟨82561,⟨60,281⟩⟩,⟨82721,⟨160,239⟩⟩,⟨82913,⟨148,247⟩⟩,⟨83009,⟨95,272⟩⟩,⟨83761,⟨135,256⟩⟩,⟨83921,⟨20,289⟩⟩,⟨84401,⟨185,224⟩⟩,⟨84673,⟨48,287⟩⟩,⟨84737,⟨76,281⟩⟩,⟨84913,⟨153,248⟩⟩,⟨85009,⟨105,272⟩⟩,⟨85121,⟨40,289⟩⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem ok192 : rows192.all passes=true := by decide +kernel
def rows208 : List Entry := [⟨85297,⟨204,209⟩⟩,⟨85361,⟨80,281⟩⟩,⟨86753,⟨113,272⟩⟩,⟨86929,⟨148,255⟩⟩,⟨87041,⟨4,295⟩⟩,⟨87313,⟨183,232⟩⟩,⟨88721,⟨136,265⟩⟩,⟨89521,⟨180,239⟩⟩,⟨90289,⟨17,300⟩⟩,⟨90353,⟨208,217⟩⟩,⟨91009,⟨153,260⟩⟩,⟨91121,⟨64,295⟩⟩,⟨91921,⟨164,255⟩⟩,⟨91969,⟨95,288⟩⟩,⟨92369,⟨100,287⟩⟩,⟨92641,⟨15,304⟩⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem ok208 : rows208.all passes=true := by decide +kernel
def rows224 : List Entry := [⟨92737,⟨96,289⟩⟩,⟨93281,⟨16,305⟩⟩,⟨93329,⟨152,265⟩⟩,⟨93377,⟨31,304⟩⟩,⟨93553,⟨103,288⟩⟩,⟨93601,⟨24,305⟩⟩,⟨93889,⟨208,225⟩⟩,⟨94273,⟨168,257⟩⟩,⟨94433,⟨143,272⟩⟩,⟨94529,⟨127,280⟩⟩,⟨94961,⟨44,305⟩⟩,⟨95089,⟨15,308⟩⟩,⟨95617,⟨161,264⟩⟩,⟨95633,⟨172,257⟩⟩,⟨96001,⟨176,255⟩⟩,⟨96017,⟨191,244⟩⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem ok224 : rows224.all passes=true := by decide +kernel
def rows240 : List Entry := [⟨96097,⟨201,236⟩⟩,⟨96337,⟨136,279⟩⟩,⟨97729,⟨185,252⟩⟩,⟨98897,⟨124,289⟩⟩,⟨99041,⟨160,271⟩⟩,⟨99089,⟨65,308⟩⟩,⟨99233,⟨212,233⟩⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem ok240 : rows240.all passes=true := by decide +kernel
def allRows : List Entry := rows0 ++ rows16 ++ rows32 ++ rows48 ++ rows64 ++ rows80 ++ rows96 ++ rows112 ++ rows128 ++ rows144 ++ rows160 ++ rows176 ++ rows192 ++ rows208 ++ rows224 ++ rows240
private theorem ok : allRows.all passes=true := by simp only [allRows,List.all_append,ok0,ok16,ok32,ok48,ok64,ok80,ok96,ok112,ok128,ok144,ok160,ok176,ok192,ok208,ok224,ok240,Bool.and_self]
set_option maxRecDepth 20000 in
theorem finish : OMA.R_mo_191889_R1_H3_R1_H2_R5_H1_R1.H3 := by
  have ordered : (allRows.map Entry.b).IsChain (· < ·) := by decide +kernel
  have nodup : (allRows.map Entry.b).Nodup := (List.isChain_iff_pairwise.mp ordered).imp (fun h=>Nat.ne_of_lt h)
  refine ⟨(allRows.map Entry.b).toFinset,(List.toFinset_card_of_nodup nodup).trans (by decide +kernel),?_⟩
  intro b h
  obtain ⟨r,mem,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
  obtain ⟨cond,denied⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ mem)
  obtain ⟨l,u,qp,md,norm⟩:=of_decide_eq_true cond
  have pr:=prime_of_quick qp
  refine ⟨l,u,pr,md,?_⟩
  intro v i j div pos cop eq
  exact excludes pr norm denied (Nat.odd_iff.mpr (by omega)) div pos cop eq
end PowerfulEuclid.GaussianResidues.PrimeCofactor
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R5_H1_R1.H3 := PowerfulEuclid.GaussianResidues.PrimeCofactor.finish
