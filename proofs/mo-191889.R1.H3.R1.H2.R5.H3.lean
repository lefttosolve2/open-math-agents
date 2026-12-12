import OMAReductions.R_mo_191889_R1_H3_R1_H2_R5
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

namespace PowerfulEuclid.GaussianResidues
namespace ProductSieve

structure Row where
  b : ℕ
  p : ℕ
  P : GaussianInt
  Q : GaussianInt

end ProductSieve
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

def maskCheck (M : ℕ) (r : Row) : Bool :=
  let q:=r.b/r.p
  decide (10000<r.b ∧ r.b≤600000 ∧ primeQuick r.p=true ∧ primeQuick q=true ∧ r.p<q ∧ r.p%8=1 ∧ q%8=1 ∧ r.b=r.p*q ∧ r.P.norm=(r.p:ℤ) ∧ r.Q.norm=(q:ℤ)) &&
    (reps r.P r.Q).all fun g=>marked M r.p g.re

theorem maskSound {M : ℕ} {r : Row} (valid : compatibleMask r.p M=true) (h : maskCheck M r=true) :
    10000<r.b ∧ r.b≤600000 ∧ (∃ a d : ℕ,a.Prime ∧ d.Prime ∧ a<d ∧ a%8=1 ∧ d%8=1 ∧ r.b=a*d) ∧
    ¬(∃ m n : ℤ,m^2+n^2=(r.b:ℤ) ∧ ∀ p : ℕ,p.Prime → p∣r.b → IsSquare (m:ZMod p) ∧ IsSquare (n:ZMod p)) := by
  obtain ⟨cp,all⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨lo,hi,c1,c2,ord,mp,mq,bb,np,nq⟩:=of_decide_eq_true cp
  have pp:=prime_of_quick c1
  have pq:=prime_of_quick c2
  refine ⟨lo,hi,⟨r.p,r.b/r.p,pp,pq,ord,mp,mq,bb⟩,?_⟩
  rintro ⟨m,n,norm,quadratic⟩
  let w : GaussianInt:=⟨m,n⟩
  have nw : w.norm=(r.p:ℤ)*(r.b/r.p:ℕ) := by
    calc
      w.norm = (r.b:ℤ) := by simpa [w,Zsqrtd.norm,pow_two] using norm
      _ = _ := by exact_mod_cast bb
  have yes:=List.all_eq_true.mp all w (in_reps pp pq np nq nw)
  exact no_square_of_mask pp valid yes (quadratic r.p pp ⟨r.b/r.p,bb⟩).1
end PowerfulEuclid.GaussianResidues.ProductSieve

namespace PowerfulEuclid.GaussianResidues.ProductSieve
structure Block where
  prime : ℕ
  mask : ℕ
  rows : List Row

def blockCheck (v : Block) := compatibleMask v.prime v.mask && v.rows.all fun r=>decide (r.p=v.prime) && maskCheck v.mask r
def pack17x0 : Block := ⟨17,23784,[⟨13073,17,⟨1,4⟩,⟨12,25⟩⟩,⟨21233,17,⟨1,4⟩,⟨15,32⟩⟩,⟨32113,17,⟨1,4⟩,⟨17,40⟩⟩,⟨44081,17,⟨1,4⟩,⟨17,48⟩⟩,⟨46801,17,⟨1,4⟩,⟨7,52⟩⟩,⟨47617,17,⟨1,4⟩,⟨20,49⟩⟩,⟨51697,17,⟨1,4⟩,⟨4,55⟩⟩,⟨54689,17,⟨1,4⟩,⟨9,56⟩⟩,⟨62849,17,⟨1,4⟩,⟨36,49⟩⟩,⟨63937,17,⟨1,4⟩,⟨25,56⟩⟩,⟨64481,17,⟨1,4⟩,⟨33,52⟩⟩,⟨79441,17,⟨1,4⟩,⟨7,68⟩⟩,⟨87601,17,⟨1,4⟩,⟨23,68⟩⟩,⟨91681,17,⟨1,4⟩,⟨8,73⟩⟩,⟨93857,17,⟨1,4⟩,⟨36,65⟩⟩,⟨99569,17,⟨1,4⟩,⟨9,76⟩⟩,⟨106369,17,⟨1,4⟩,⟨4,79⟩⟩,⟨107729,17,⟨1,4⟩,⟨36,71⟩⟩,⟨110177,17,⟨1,4⟩,⟨9,80⟩⟩,⟨111809,17,⟨1,4⟩,⟨4,81⟩⟩,⟨113713,17,⟨1,4⟩,⟨17,80⟩⟩,⟨119969,17,⟨1,4⟩,⟨1,84⟩⟩,⟨121057,17,⟨1,4⟩,⟨55,64⟩⟩,⟨124049,17,⟨1,4⟩,⟨39,76⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert17x0 : blockCheck pack17x0=true := by decide +kernel
def pack17x24 : Block := ⟨17,23784,[⟨125681,17,⟨1,4⟩,⟨47,72⟩⟩,⟨133841,17,⟨1,4⟩,⟨57,68⟩⟩,⟨134929,17,⟨1,4⟩,⟨4,89⟩⟩,⟨138737,17,⟨1,4⟩,⟨40,81⟩⟩,⟨139553,17,⟨1,4⟩,⟨55,72⟩⟩,⟨148529,17,⟨1,4⟩,⟨41,84⟩⟩,⟨148801,17,⟨1,4⟩,⟨17,92⟩⟩,⟨150433,17,⟨1,4⟩,⟨65,68⟩⟩,⟨151793,17,⟨1,4⟩,⟨60,73⟩⟩,⟨157777,17,⟨1,4⟩,⟨16,95⟩⟩,⟨161041,17,⟨1,4⟩,⟨8,97⟩⟩,⟨161857,17,⟨1,4⟩,⟨40,89⟩⟩,⟨175729,17,⟨1,4⟩,⟨64,79⟩⟩,⟨181169,17,⟨1,4⟩,⟨64,81⟩⟩,⟨200209,17,⟨1,4⟩,⟨31,104⟩⟩,⟨203201,17,⟨1,4⟩,⟨17,108⟩⟩,⟨204833,17,⟨1,4⟩,⟨32,105⟩⟩,⟨208097,17,⟨1,4⟩,⟨55,96⟩⟩,⟨210817,17,⟨1,4⟩,⟨49,100⟩⟩,⟨221153,17,⟨1,4⟩,⟨60,97⟩⟩,⟨224689,17,⟨1,4⟩,⟨49,104⟩⟩,⟨226321,17,⟨1,4⟩,⟨52,103⟩⟩,⟨231761,17,⟨1,4⟩,⟨33,112⟩⟩,⟨232033,17,⟨1,4⟩,⟨68,95⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert17x24 : blockCheck pack17x24=true := by decide +kernel
def pack17x48 : Block := ⟨17,23784,[⟨232577,17,⟨1,4⟩,⟨15,116⟩⟩,⟨235841,17,⟨1,4⟩,⟨47,108⟩⟩,⟨238561,17,⟨1,4⟩,⟨68,97⟩⟩,⟨244817,17,⟨1,4⟩,⟨1,120⟩⟩,⟨245633,17,⟨1,4⟩,⟨7,120⟩⟩,⟨247537,17,⟨1,4⟩,⟨20,119⟩⟩,⟨250529,17,⟨1,4⟩,⟨24,119⟩⟩,⟨260321,17,⟨1,4⟩,⟨87,88⟩⟩,⟨266033,17,⟨1,4⟩,⟨68,105⟩⟩,⟨267937,17,⟨1,4⟩,⟨40,119⟩⟩,⟨270929,17,⟨1,4⟩,⟨36,121⟩⟩,⟨272017,17,⟨1,4⟩,⟨25,124⟩⟩,⟨273649,17,⟨1,4⟩,⟨44,119⟩⟩,⟨275281,17,⟨1,4⟩,⟨8,127⟩⟩,⟨276641,17,⟨1,4⟩,⟨12,127⟩⟩,⟨291329,17,⟨1,4⟩,⟨89,96⟩⟩,⟨295681,17,⟨1,4⟩,⟨68,113⟩⟩,⟨298673,17,⟨1,4⟩,⟨87,100⟩⟩,⟨307649,17,⟨1,4⟩,⟨76,111⟩⟩,⟨314177,17,⟨1,4⟩,⟨16,135⟩⟩,⟨324241,17,⟨1,4⟩,⟨92,103⟩⟩,⟨330769,17,⟨1,4⟩,⟨31,136⟩⟩,⟨342193,17,⟨1,4⟩,⟨23,140⟩⟩,⟨342737,17,⟨1,4⟩,⟨44,135⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert17x48 : blockCheck pack17x48=true := by decide +kernel
def pack17x72 : Block := ⟨17,23784,[⟨343009,17,⟨1,4⟩,⟨41,136⟩⟩,⟨346001,17,⟨1,4⟩,⟨63,128⟩⟩,⟨355793,17,⟨1,4⟩,⟨52,135⟩⟩,⟨358513,17,⟨1,4⟩,⟨8,145⟩⟩,⟨359873,17,⟨1,4⟩,⟨12,145⟩⟩,⟨369121,17,⟨1,4⟩,⟨73,128⟩⟩,⟨371297,17,⟨1,4⟩,⟨104,105⟩⟩,⟨377281,17,⟨1,4⟩,⟨17,148⟩⟩,⟨386257,17,⟨1,4⟩,⟨65,136⟩⟩,⟨394417,17,⟨1,4⟩,⟨20,151⟩⟩,⟨400129,17,⟨1,4⟩,⟨71,136⟩⟩,⟨409649,17,⟨1,4⟩,⟨36,151⟩⟩,⟨426241,17,⟨1,4⟩,⟨68,143⟩⟩,⟨432769,17,⟨1,4⟩,⟨104,121⟩⟩,⟨435217,17,⟨1,4⟩,⟨1,160⟩⟩,⟨438481,17,⟨1,4⟩,⟨97,128⟩⟩,⟨439297,17,⟨1,4⟩,⟨79,140⟩⟩,⟨440113,17,⟨1,4⟩,⟨17,160⟩⟩,⟨444737,17,⟨1,4⟩,⟨81,140⟩⟩,⟨454529,17,⟨1,4⟩,⟨49,156⟩⟩,⟨455617,17,⟨1,4⟩,⟨76,145⟩⟩,⟨469489,17,⟨1,4⟩,⟨116,119⟩⟩,⟨470849,17,⟨1,4⟩,⟨111,124⟩⟩,⟨477649,17,⟨1,4⟩,⟨116,121⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert17x72 : blockCheck pack17x72=true := by decide +kernel
def pack17x96 : Block := ⟨17,23784,[⟨489889,17,⟨1,4⟩,⟨16,169⟩⟩,⟨495329,17,⟨1,4⟩,⟨24,169⟩⟩,⟨502129,17,⟨1,4⟩,⟨119,124⟩⟩,⟨508657,17,⟨1,4⟩,⟨55,164⟩⟩,⟨518449,17,⟨1,4⟩,⟨44,169⟩⟩,⟨521713,17,⟨1,4⟩,⟨8,175⟩⟩,⟨529601,17,⟨1,4⟩,⟨88,153⟩⟩,⟨541841,17,⟨1,4⟩,⟨92,153⟩⟩,⟨549457,17,⟨1,4⟩,⟨80,161⟩⟩,⟨550273,17,⟨1,4⟩,⟨113,140⟩⟩,⟨550817,17,⟨1,4⟩,⟨1,180⟩⟩,⟨557617,17,⟨1,4⟩,⟨100,151⟩⟩,⟨568769,17,⟨1,4⟩,⟨81,164⟩⟩,⟨571489,17,⟨1,4⟩,⟨104,151⟩⟩,⟨573121,17,⟨1,4⟩,⟨103,152⟩⟩,⟨574753,17,⟨1,4⟩,⟨65,172⟩⟩,⟨578561,17,⟨1,4⟩,⟨52,177⟩⟩,⟨582641,17,⟨1,4⟩,⟨28,183⟩⟩,⟨592433,17,⟨1,4⟩,⟨120,143⟩⟩,⟨596513,17,⟨1,4⟩,⟨40,183⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert17x96 : blockCheck pack17x96=true := by decide +kernel
def pack41x0 : Block := ⟨41,328519579848,[⟨16769,41,⟨4,5⟩,⟨3,20⟩⟩,⟨23329,41,⟨4,5⟩,⟨13,20⟩⟩,⟨31201,41,⟨4,5⟩,⟨19,20⟩⟩,⟨35137,41,⟨4,5⟩,⟨4,29⟩⟩,⟨39073,41,⟨4,5⟩,⟨13,28⟩⟩,⟨48913,41,⟨4,5⟩,⟨13,32⟩⟩,⟨58753,41,⟨4,5⟩,⟨8,37⟩⟩,⟨60721,41,⟨4,5⟩,⟨16,35⟩⟩,⟨65969,41,⟨4,5⟩,⟨3,40⟩⟩,⟨71873,41,⟨4,5⟩,⟨27,32⟩⟩,⟨81713,41,⟨4,5⟩,⟨12,43⟩⟩,⟨85649,41,⟨4,5⟩,⟨8,45⟩⟩,⟨97457,41,⟨4,5⟩,⟨21,44⟩⟩,⟨111889,41,⟨4,5⟩,⟨5,52⟩⟩,⟨121073,41,⟨4,5⟩,⟨12,53⟩⟩,⟨123041,41,⟨4,5⟩,⟨20,51⟩⟩,⟨141409,41,⟨4,5⟩,⟨40,43⟩⟩,⟨157153,41,⟨4,5⟩,⟨32,53⟩⟩,⟨166337,41,⟨4,5⟩,⟨24,59⟩⟩,⟨203729,41,⟨4,5⟩,⟨37,60⟩⟩,⟨213569,41,⟨4,5⟩,⟨5,72⟩⟩,⟨231937,41,⟨4,5⟩,⟨44,61⟩⟩,⟨233249,41,⟨4,5⟩,⟨8,75⟩⟩,⟨241121,41,⟨4,5⟩,⟨16,75⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert41x0 : blockCheck pack41x0=true := by decide +kernel
def pack41x24 : Block := ⟨41,328519579848,[⟨249649,41,⟨4,5⟩,⟨40,67⟩⟩,⟨267361,41,⟨4,5⟩,⟨11,80⟩⟩,⟨287041,41,⟨4,5⟩,⟨35,76⟩⟩,⟨294257,41,⟨4,5⟩,⟨11,84⟩⟩,⟨300161,41,⟨4,5⟩,⟨60,61⟩⟩,⟨337553,41,⟨4,5⟩,⟨48,77⟩⟩,⟨350017,41,⟨4,5⟩,⟨16,91⟩⟩,⟨367729,41,⟨4,5⟩,⟨35,88⟩⟩,⟨375601,41,⟨4,5⟩,⟨44,85⟩⟩,⟨377569,41,⟨4,5⟩,⟨53,80⟩⟩,⟨402497,41,⟨4,5⟩,⟨4,99⟩⟩,⟨416929,41,⟨4,5⟩,⟨13,100⟩⟩,⟨434641,41,⟨4,5⟩,⟨20,101⟩⟩,⟨455633,41,⟨4,5⟩,⟨72,77⟩⟩,⟨458257,41,⟨4,5⟩,⟨19,104⟩⟩,⟨461537,41,⟨4,5⟩,⟨21,104⟩⟩,⟨465473,41,⟨4,5⟩,⟨52,93⟩⟩,⟨479249,41,⟨4,5⟩,⟨5,108⟩⟩,⟨507457,41,⟨4,5⟩,⟨64,91⟩⟩,⟨511393,41,⟨4,5⟩,⟨32,107⟩⟩,⟨515329,41,⟨4,5⟩,⟨5,112⟩⟩,⟨526481,41,⟨4,5⟩,⟨45,104⟩⟩,⟨542881,41,⟨4,5⟩,⟨4,115⟩⟩,⟨550097,41,⟨4,5⟩,⟨51,104⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert41x24 : blockCheck pack41x24=true := by decide +kernel
def pack41x48 : Block := ⟨41,328519579848,[⟨594049,41,⟨4,5⟩,⟨67,100⟩⟩,⟨596017,41,⟨4,5⟩,⟨61,104⟩⟩,⟨599953,41,⟨4,5⟩,⟨83,88⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert41x48 : blockCheck pack41x48=true := by decide +kernel
def pack73x0 : Block := ⟨73,384875580742593342624,[⟨33361,73,⟨3,8⟩,⟨4,21⟩⟩,⟨59057,73,⟨3,8⟩,⟨5,28⟩⟩,⟨68401,73,⟨3,8⟩,⟨19,24⟩⟩,⟨69569,73,⟨3,8⟩,⟨13,28⟩⟩,⟨76577,73,⟨3,8⟩,⟨5,32⟩⟩,⟨104609,73,⟨3,8⟩,⟨8,37⟩⟩,⟨127969,73,⟨3,8⟩,⟨27,32⟩⟩,⟨131473,73,⟨3,8⟩,⟨24,35⟩⟩,⟨157169,73,⟨3,8⟩,⟨28,37⟩⟩,⟨166513,73,⟨3,8⟩,⟨16,45⟩⟩,⟨178193,73,⟨3,8⟩,⟨29,40⟩⟩,⟨180529,73,⟨3,8⟩,⟨13,48⟩⟩,⟨198049,73,⟨3,8⟩,⟨3,52⟩⟩,⟨216737,73,⟨3,8⟩,⟨37,40⟩⟩,⟨219073,73,⟨3,8⟩,⟨20,51⟩⟩,⟨250609,73,⟨3,8⟩,⟨27,52⟩⟩,⟨251777,73,⟨3,8⟩,⟨40,43⟩⟩,⟨257617,73,⟨3,8⟩,⟨35,48⟩⟩,⟨283313,73,⟨3,8⟩,⟨20,59⟩⟩,⟨324193,73,⟨3,8⟩,⟨29,60⟩⟩,⟨325361,73,⟨3,8⟩,⟨19,64⟩⟩,⟨345217,73,⟨3,8⟩,⟨45,52⟩⟩,⟨360401,73,⟨3,8⟩,⟨29,64⟩⟩,⟨453841,73,⟨3,8⟩,⟨21,76⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert73x0 : blockCheck pack73x0=true := by decide +kernel
def pack73x24 : Block := ⟨73,384875580742593342624,[⟨479537,73,⟨3,8⟩,⟨13,80⟩⟩,⟨537937,73,⟨3,8⟩,⟨12,85⟩⟩,⟨583489,73,⟨3,8⟩,⟨53,72⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert73x24 : blockCheck pack73x24=true := by decide +kernel
def pack89x0 : Block := ⟨89,92163013807473543562719432,[⟨36401,89,⟨5,8⟩,⟨3,20⟩⟩,⟨67729,89,⟨5,8⟩,⟨19,20⟩⟩,⟨106177,89,⟨5,8⟩,⟨13,32⟩⟩,⟨147473,89,⟨5,8⟩,⟨19,36⟩⟩,⟨170257,89,⟨5,8⟩,⟨8,43⟩⟩,⟨190193,89,⟨5,8⟩,⟨29,36⟩⟩,⟨247153,89,⟨5,8⟩,⟨29,44⟩⟩,⟨254273,89,⟨5,8⟩,⟨16,51⟩⟩,⟨264241,89,⟨5,8⟩,⟨37,40⟩⟩,⟨267089,89,⟨5,8⟩,⟨20,51⟩⟩,⟨289873,89,⟨5,8⟩,⟨11,56⟩⟩,⟨373889,89,⟨5,8⟩,⟨40,51⟩⟩,⟨375313,89,⟨5,8⟩,⟨11,64⟩⟩,⟨382433,89,⟨5,8⟩,⟨24,61⟩⟩,⟨413761,89,⟨5,8⟩,⟨5,68⟩⟩,⟨455057,89,⟨5,8⟩,⟨48,53⟩⟩,⟨502049,89,⟨5,8⟩,⟨4,75⟩⟩,⟨520561,89,⟨5,8⟩,⟨35,68⟩⟩,⟨584641,89,⟨5,8⟩,⟨13,80⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert89x0 : blockCheck pack89x0=true := by decide +kernel
def pack97x0 : Block := ⟨97,6380052750319376475725948064,[⟨18721,97,⟨4,9⟩,⟨7,12⟩⟩,⟨43553,97,⟨4,9⟩,⟨7,20⟩⟩,⟨57521,97,⟨4,9⟩,⟨8,23⟩⟩,⟨111841,97,⟨4,9⟩,⟨8,33⟩⟩,⟨118049,97,⟨4,9⟩,⟨16,31⟩⟩,⟨121153,97,⟨4,9⟩,⟨15,32⟩⟩,⟨125809,97,⟨4,9⟩,⟨1,36⟩⟩,⟨132017,97,⟨4,9⟩,⟨20,31⟩⟩,⟨209617,97,⟨4,9⟩,⟨15,44⟩⟩,⟨234449,97,⟨4,9⟩,⟨4,49⟩⟩,⟨260833,97,⟨4,9⟩,⟨33,40⟩⟩,⟨304289,97,⟨4,9⟩,⟨1,56⟩⟩,⟨307393,97,⟨4,9⟩,⟨12,55⟩⟩,⟨312049,97,⟨4,9⟩,⟨9,56⟩⟩,⟨322913,97,⟨4,9⟩,⟨25,52⟩⟩,⟨335329,97,⟨4,9⟩,⟨39,44⟩⟩,⟨377233,97,⟨4,9⟩,⟨17,60⟩⟩,⟨388097,97,⟨4,9⟩,⟨40,49⟩⟩,⟨392753,97,⟨4,9⟩,⟨32,55⟩⟩,⟨405169,97,⟨4,9⟩,⟨9,64⟩⟩,⟨411377,97,⟨4,9⟩,⟨4,65⟩⟩,⟨442417,97,⟨4,9⟩,⟨31,60⟩⟩,⟨451729,97,⟨4,9⟩,⟨39,56⟩⟩,⟨527777,97,⟨4,9⟩,⟨20,71⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert97x0 : blockCheck pack97x0=true := by decide +kernel
def pack97x24 : Block := ⟨97,6380052750319376475725948064,[⟨577441,97,⟨4,9⟩,⟨52,57⟩⟩,⟨592961,97,⟨4,9⟩,⟨28,73⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert97x24 : blockCheck pack97x24=true := by decide +kernel
def pack113x0 : Block := ⟨113,1797644397492755318821822240789608,[⟨27233,113,⟨7,8⟩,⟨4,15⟩⟩,⟨38081,113,⟨7,8⟩,⟨9,16⟩⟩,⟨39889,113,⟨7,8⟩,⟨8,17⟩⟩,⟨45313,113,⟨7,8⟩,⟨1,20⟩⟩,⟨86897,113,⟨7,8⟩,⟨12,25⟩⟩,⟨114017,113,⟨7,8⟩,⟨15,28⟩⟩,⟨137521,113,⟨7,8⟩,⟨16,31⟩⟩,⟨191761,113,⟨7,8⟩,⟨4,41⟩⟩,⟨240577,113,⟨7,8⟩,⟨23,40⟩⟩,⟨244193,113,⟨7,8⟩,⟨15,44⟩⟩,⟨256849,113,⟨7,8⟩,⟨8,47⟩⟩,⟨320129,113,⟨7,8⟩,⟨23,48⟩⟩,⟨363521,113,⟨7,8⟩,⟨9,56⟩⟩,⟨408721,113,⟨7,8⟩,⟨41,44⟩⟩,⟨417761,113,⟨7,8⟩,⟨36,49⟩⟩,⟨424993,113,⟨7,8⟩,⟨25,56⟩⟩,⟨466577,113,⟨7,8⟩,⟨23,60⟩⟩,⟨472001,113,⟨7,8⟩,⟨9,64⟩⟩,⟨479233,113,⟨7,8⟩,⟨4,65⟩⟩,⟨509969,113,⟨7,8⟩,⟨47,48⟩⟩,⟨515393,113,⟨7,8⟩,⟨31,60⟩⟩,⟨596753,113,⟨7,8⟩,⟨41,60⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert113x0 : blockCheck pack113x0=true := by decide +kernel
def pack137x0 : Block := ⟨137,30179077125861480759279369339831925617768,[⟨42881,137,⟨4,11⟩,⟨12,13⟩⟩,⟨56033,137,⟨4,11⟩,⟨3,20⟩⟩,⟨128369,137,⟨4,11⟩,⟨19,24⟩⟩,⟨141521,137,⟨4,11⟩,⟨3,32⟩⟩,⟨176593,137,⟨4,11⟩,⟨8,35⟩⟩,⟨180977,137,⟨4,11⟩,⟨5,36⟩⟩,⟨286193,137,⟨4,11⟩,⟨8,45⟩⟩,⟨294961,137,⟨4,11⟩,⟨28,37⟩⟩,⟨314689,137,⟨4,11⟩,⟨19,44⟩⟩,⟨327841,137,⟨4,11⟩,⟨32,37⟩⟩,⟨358529,137,⟨4,11⟩,⟨4,51⟩⟩,⟨380449,137,⟨4,11⟩,⟨29,44⟩⟩,⟨404561,137,⟨4,11⟩,⟨12,53⟩⟩,⟨470321,137,⟨4,11⟩,⟨27,52⟩⟩,⟨538273,137,⟨4,11⟩,⟨35,52⟩⟩,⟨558001,137,⟨4,11⟩,⟨37,52⟩⟩,⟨588689,137,⟨4,11⟩,⟨24,61⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert137x0 : blockCheck pack137x0=true := by decide +kernel
def pack193x0 : Block := ⟨193,412759341253061987207065480788027193694261850883139218464,[⟨46513,193,⟨7,12⟩,⟨4,15⟩⟩,⟨111361,193,⟨7,12⟩,⟨1,24⟩⟩,⟨123713,193,⟨7,12⟩,⟨4,25⟩⟩,⟨170033,193,⟨7,12⟩,⟨16,25⟩⟩,⟨179297,193,⟨7,12⟩,⟨20,23⟩⟩,⟨231793,193,⟨7,12⟩,⟨24,25⟩⟩,⟨250321,193,⟨7,12⟩,⟨1,36⟩⟩,⟨299729,193,⟨7,12⟩,⟨23,32⟩⟩,⟨401633,193,⟨7,12⟩,⟨20,41⟩⟩,⟨438689,193,⟨7,12⟩,⟨8,47⟩⟩,⟨466481,193,⟨7,12⟩,⟨4,49⟩⟩,⟨500449,193,⟨7,12⟩,⟨17,48⟩⟩,⟨503537,193,⟨7,12⟩,⟨20,47⟩⟩,⟨546769,193,⟨7,12⟩,⟨23,48⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert193x0 : blockCheck pack193x0=true := by decide +kernel
def pack233x0 : Block := ⟨233,2396194536249975231798879595521104647914059605751679994746129102281832,[⟨121393,233,⟨8,13⟩,⟨11,20⟩⟩,⟨140033,233,⟨8,13⟩,⟨5,24⟩⟩,⟨177313,233,⟨8,13⟩,⟨19,20⟩⟩,⟨244417,233,⟨8,13⟩,⟨5,32⟩⟩,⟨263057,233,⟨8,13⟩,⟨20,27⟩⟩,⟨277969,233,⟨8,13⟩,⟨13,32⟩⟩,⟨300337,233,⟨8,13⟩,⟨8,35⟩⟩,⟨386081,233,⟨8,13⟩,⟨19,36⟩⟩,⟨464369,233,⟨8,13⟩,⟨12,43⟩⟩,⟨501649,233,⟨8,13⟩,⟨28,37⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert233x0 : blockCheck pack233x0=true := by decide +kernel
def pack241x0 : Block := ⟨241,30016177603420343060740545131763742310510981104148641778957936818284672,[⟨81217,241,⟨4,15⟩,⟨9,16⟩⟩,⟨96641,241,⟨4,15⟩,⟨1,20⟩⟩,⟨104353,241,⟨4,15⟩,⟨12,17⟩⟩,⟨162193,241,⟨4,15⟩,⟨12,23⟩⟩,⟨212321,241,⟨4,15⟩,⟨16,25⟩⟩,⟨289441,241,⟨4,15⟩,⟨24,25⟩⟩,⟨408977,241,⟨4,15⟩,⟨4,41⟩⟩,⟨428257,241,⟨4,15⟩,⟨16,39⟩⟩,⟨513089,241,⟨4,15⟩,⟨23,40⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert241x0 : blockCheck pack241x0=true := by decide +kernel
def pack257x0 : Block := ⟨257,41910291366100298963501370461566758478100669083964470903125555022754309756136,[⟨111281,257,⟨1,16⟩,⟨12,17⟩⟩,⟨152401,257,⟨1,16⟩,⟨8,23⟩⟩,⟨197633,257,⟨1,16⟩,⟨12,25⟩⟩,⟨238753,257,⟨1,16⟩,⟨20,23⟩⟩,⟨308657,257,⟨1,16⟩,⟨24,25⟩⟩,⟨362113,257,⟨1,16⟩,⟨25,28⟩⟩,⟨411457,257,⟨1,16⟩,⟨1,40⟩⟩,⟨456689,257,⟨1,16⟩,⟨16,39⟩⟩,⟨547153,257,⟨1,16⟩,⟨23,40⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert257x0 : blockCheck pack257x0=true := by decide +kernel
def pack281x0 : Block := ⟨281,549825162784810664658160097845902478340200993945620830683117695644457820023587125320,[⟨87953,281,⟨5,16⟩,⟨12,13⟩⟩,⟨114929,281,⟨5,16⟩,⟨3,20⟩⟩,⟨159889,281,⟨5,16⟩,⟨13,20⟩⟩,⟨227329,281,⟨5,16⟩,⟨5,28⟩⟩,⟨317249,281,⟨5,16⟩,⟨20,27⟩⟩,⟨335233,281,⟨5,16⟩,⟨13,32⟩⟩,⟨362209,281,⟨5,16⟩,⟨8,35⟩⟩,⟨483601,281,⟨5,16⟩,⟨11,40⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert281x0 : blockCheck pack281x0=true := by decide +kernel
def pack313x0 : Block := ⟨313,669828839376256101361649449489131542995202422826776798445157743449451006270177434512533931168,[⟨128017,313,⟨12,13⟩,⟨3,20⟩⟩,⟨188113,313,⟨12,13⟩,⟨5,24⟩⟩,⟨193121,313,⟨12,13⟩,⟨16,19⟩⟩,⟨293281,313,⟨12,13⟩,⟨19,24⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert313x0 : blockCheck pack313x0=true := by decide +kernel
def pack337x0 : Block := ⟨337,9170694435669527692560971559760038353256482697762127719662942744495473705263455292389379070924327968,[⟨151313,337,⟨9,16⟩,⟨7,20⟩⟩,⟨226801,337,⟨9,16⟩,⟨12,23⟩⟩,⟨259153,337,⟨9,16⟩,⟨12,25⟩⟩,⟨404737,337,⟨9,16⟩,⟨24,25⟩⟩,⟨410129,337,⟨9,16⟩,⟨16,31⟩⟩,⟨501793,337,⟨9,16⟩,⟨20,33⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert337x0 : blockCheck pack337x0=true := by decide +kernel
def pack353x0 : Block := ⟨353,3322680405943753889859203495198326003086579584991747046286521157490224793031297371120195380477376743896296,[⟨209329,353,⟨8,17⟩,⟨8,23⟩⟩,⟨226273,353,⟨8,17⟩,⟨4,25⟩⟩,⟨344881,353,⟨8,17⟩,⟨4,31⟩⟩,⟨356177,353,⟨8,17⟩,⟨15,28⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert353x0 : blockCheck pack353x0=true := by decide +kernel
def pack401x0 : Block := ⟨401,728359444761569801172274738615711460946884191062096181999035648663071602280250055177130028339220888998027541166112288840,[⟨462353,401,⟨1,20⟩,⟨8,33⟩⟩,⟨481601,401,⟨1,20⟩,⟨24,25⟩⟩,⟨565009,401,⟨1,20⟩,⟨25,28⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert401x0 : blockCheck pack401x0=true := by decide +kernel
def pack409x0 : Block := ⟨409,11220143198783693797136910571004437631170466181618167331857380207445959603290887922566936582953312881532772529833295505536,[⟨245809,409,⟨3,20⟩,⟨5,24⟩⟩,⟨389777,409,⟨3,20⟩,⟨13,28⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert409x0 : blockCheck pack409x0=true := by decide +kernel
def pack433x0 : Block := ⟨433,890228362871108275913242122131897471635504818078619822145638742556508796850735028284518044207019103446584339199128373973151696032,[⟨277553,433,⟨12,17⟩,⟨4,25⟩⟩,⟨423041,433,⟨12,17⟩,⟨4,31⟩⟩,⟨540817,433,⟨12,17⟩,⟨15,32⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert433x0 : blockCheck pack433x0=true := by decide +kernel
def pack449x0 : Block := ⟨449,205014787167233336183828819101814706670361856918962486354281665950050755795737788405520644029297434754307328786327591685533713671303240,[⟨259073,449,⟨7,20⟩,⟨1,24⟩⟩,⟨302177,449,⟨7,20⟩,⟨12,23⟩⟩,⟨345281,449,⟨7,20⟩,⟨12,25⟩⟩,⟨453041,449,⟨7,20⟩,⟨15,28⟩⟩,⟨517697,449,⟨7,20⟩,⟨8,33⟩⟩,⟨560801,449,⟨7,20⟩,⟨15,32⟩⟩,⟨582353,449,⟨7,20⟩,⟨1,36⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert449x0 : blockCheck pack449x0=true := by decide +kernel
def pack457x0 : Block := ⟨457,12231827020493585246106436147664735579850971856923067943519591497843736998697546657678545582339519820108238095753362446618390147953110048,[⟨260033,457,⟨4,21⟩,⟨13,20⟩⟩,⟨347777,457,⟨4,21⟩,⟨19,20⟩⟩,⟨515953,457,⟨4,21⟩,⟨20,27⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert457x0 : blockCheck pack457x0=true := by decide +kernel
def pack521x0 : Block := ⟨521,1021364649550694499270102691434669071332562625966529637156825058930058170515276178914867481132492198829689373845238402964770220095989306763789136616105889992,[⟨313121,521,⟨11,20⟩,⟨5,24⟩⟩,⟨446497,521,⟨11,20⟩,⟨4,29⟩⟩,⟨538193,521,⟨11,20⟩,⟨3,32⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert521x0 : blockCheck pack521x0=true := by decide +kernel
def pack569x0 : Block := ⟨569,273204932472629859104600495265771940952318596903639938576810166581238268327135842041244576663834310811762218707645628757326312544670856168069814190860691064017972657428552,[⟨341969,569,⟨13,20⟩,⟨5,24⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert569x0 : blockCheck pack569x0=true := by decide +kernel
def pack577x0 : Block := ⟨577,19912143972515041982593911587179654438177417227824070197524465565424244833609939135694779870133957650044927211559545410549955402452732496428803563918210602624539406049010848,[⟨388321,577,⟨1,24⟩,⟨12,23⟩⟩,⟨508337,577,⟨1,24⟩,⟨16,25⟩⟩,⟨536033,577,⟨1,24⟩,⟨20,23⟩⟩,⟨582193,577,⟨1,24⟩,⟨15,28⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert577x0 : blockCheck pack577x0=true := by decide +kernel
def pack593x0 : Block := ⟨593,5886504978122508120477165682766365306364601776341971937480094342839440180021813954596876806498535640352829560943750008413588452403270424183521622935862444131157075848080332455144,[⟨550897,593,⟨8,23⟩,⟨20,23⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert593x0 : blockCheck pack593x0=true := by decide +kernel
def pack673x0 : Block := ⟨673,1283746170359381632559653161225860472327980713278762592022597932902789839823228003438587138629195507838159113639615588508745990756556446368794630969075483559045981038604691833680073646618404254253747232,[⟨592913,673,⟨12,23⟩,⟨16,25⟩⟩]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cert673x0 : blockCheck pack673x0=true := by decide +kernel
def blocks : List Block := [pack17x0,pack17x24,pack17x48,pack17x72,pack17x96,pack41x0,pack41x24,pack41x48,pack73x0,pack73x24,pack89x0,pack97x0,pack97x24,pack113x0,pack137x0,pack193x0,pack233x0,pack241x0,pack257x0,pack281x0,pack313x0,pack337x0,pack353x0,pack401x0,pack409x0,pack433x0,pack449x0,pack457x0,pack521x0,pack569x0,pack577x0,pack593x0,pack673x0]
private theorem all_blocks : blocks.all blockCheck=true := by simp only [blocks,List.all_cons,List.all_nil,cert17x0,cert17x24,cert17x48,cert17x72,cert17x96,cert41x0,cert41x24,cert41x48,cert73x0,cert73x24,cert89x0,cert97x0,cert97x24,cert113x0,cert137x0,cert193x0,cert233x0,cert241x0,cert257x0,cert281x0,cert313x0,cert337x0,cert353x0,cert401x0,cert409x0,cert433x0,cert449x0,cert457x0,cert521x0,cert569x0,cert577x0,cert593x0,cert673x0,Bool.and_self]
set_option maxRecDepth 30000 in
theorem result : OMA.R_mo_191889_R1_H3_R1_H2_R5.H3 := by
  refine ⟨((blocks.flatMap Block.rows).map Row.b).toFinset,by decide +kernel,?_⟩
  intro b h
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
  obtain ⟨g,mem,entry⟩:=List.mem_flatMap.mp hr
  obtain ⟨mask,all⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_blocks _ mem)
  obtain ⟨first,checked⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ entry)
  have eq : r.p=g.prime := of_decide_eq_true first
  exact maskSound (eq ▸ mask) checked
end PowerfulEuclid.GaussianResidues.ProductSieve
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R5.H3 := PowerfulEuclid.GaussianResidues.ProductSieve.result
