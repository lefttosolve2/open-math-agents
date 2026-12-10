import OMAStatements.S_mo_366286


section
noncomputable section
namespace OMA.S_mo_366286

lemma qv (c : ℂˣ) (q r : Row) :
    rowHolds c (combineRows q r) ↔ c^q.1=q.2 ∧ c^r.1=r.2 := by
  let d : ℤ := Int.gcd q.1 r.1
  let w := q.2 ^ Int.gcdA q.1 r.1 * r.2 ^ Int.gcdB q.1 r.1
  have left : d*(q.1/d)=q.1 := by rw [mul_comm];exact Int.ediv_mul_cancel (Int.gcd_dvd_left ..)
  have right : d*(r.1/d)=r.1 := by rw [mul_comm];exact Int.ediv_mul_cancel (Int.gcd_dvd_right ..)
  have forward (hq : c^q.1=q.2) (hr : c^r.1=r.2) : c^d=w := by
    dsimp [w,d]
    rw [Int.gcd_eq_gcd_ab q.1 r.1,zpow_add,zpow_mul,zpow_mul,hq,hr]
  unfold combineRows
  change rowHolds c (if w^(q.1/d)=q.2 ∧ w^(r.1/d)=r.2 then some (d,w) else none) ↔ _
  split_ifs with ok
  · change c^d=w ↔ _
    constructor
    · intro h
      exact ⟨by simpa [←h,←zpow_mul,left] using ok.1,by simpa [←h,←zpow_mul,right] using ok.2⟩
    · rintro ⟨hq,hr⟩
      exact forward hq hr
  · change False ↔ _
    constructor
    · exact False.elim
    · rintro ⟨hq,hr⟩
      apply ok
      rw [←forward hq hr,←zpow_mul,←zpow_mul,left,right]
      exact ⟨hq,hr⟩

theorem qq (c : ℂˣ) (qs : List Row) :
    rowHolds c (compressRows qs) ↔ ∀ q∈qs, c^q.1=q.2 := by
  induction qs with
  | nil => simp [compressRows,rowHolds]
  | cons q qs ih =>
    simp only [compressRows,List.forall_mem_cons]
    cases h : compressRows qs with
    | none =>
      simp only [h,rowHolds] at ih
      change False ↔ (c^q.1=q.2 ∧ _)
      exact ⟨False.elim,fun hh => ih.mpr hh.2⟩
    | some r =>
      simp only [h,rowHolds] at ih
      simp only [Option.bind_some,qv,ih]

lemma qr {q r s : Row} (h : combineRows q r = some s) :
    0 ≤ s.1 ∧ (s.1=0 → s.2=1) := by
  unfold combineRows at h
  dsimp only at h
  split_ifs at h with ok
  · injection h with h
    subst s
    refine ⟨by positivity,?_⟩
    intro hd
    change (Int.gcd q.1 r.1 : ℤ) = 0 at hd
    have hh : Int.gcd q.1 r.1 = 0 := by exact_mod_cast hd
    obtain ⟨hq,hr⟩ := Int.gcd_eq_zero_iff.mp hh
    simp only [hq,hr,Int.zero_ediv,zpow_zero] at ok
    simp [←ok.1,←ok.2]

lemma qn {qs : List Row} {s : Row} (h : compressRows qs = some s) :
    0 ≤ s.1 ∧ (s.1=0 → s.2=1) := by
  cases qs with
  | nil =>
    have he : (0,1) = s := Option.some.inj h
    rw [←he]
    simp
  | cons q qs =>
    simp only [compressRows] at h
    cases hg : compressRows qs with
    | none => simp [hg] at h
    | some r => exact qr (by simpa [hg] using h)

lemma qg {qs : List Row} {s : Row} (h : compressRows qs = some s) :
    ∃ c : ℂˣ, c^s.1=s.2 := by
  obtain ⟨hs,h0⟩ := qn h
  by_cases hz : s.1=0
  · exact ⟨1,by simp [h0 hz,hz]⟩
  have hh : 0<s.1.toNat := by omega
  obtain ⟨z,hz'⟩ := IsAlgClosed.exists_pow_nat_eq (s.2 : ℂ) hh
  have hn : z≠0 := by
    intro he
    rw [he,zero_pow hh.ne'] at hz'
    exact s.2.ne_zero hz'.symm
  refine ⟨Units.mk0 z hn,?_⟩
  have ha : s.1 = (s.1.toNat : ℤ) := by omega
  rw [ha,zpow_natCast]
  exact Units.ext hz'

lemma qb {qs : List Row} {s : Row} (h : compressRows qs=some s) :
    s.1 = (exponentGCD qs : ℤ) := by
  induction qs generalizing s with
  | nil =>
    have hs : (0,1) = s := Option.some.inj h
    simp [←hs,exponentGCD]
  | cons q qs ih =>
    cases hg : compressRows qs with
    | none => simp [compressRows,hg] at h
    | some r =>
      have hi := ih hg
      simp only [compressRows,hg,Option.bind_some] at h
      unfold combineRows at h
      dsimp only at h
      split_ifs at h
      injection h with hh
      simp [←hh,exponentGCD,hi]

lemma qG (c₀ c w : ℂˣ) (n : ℤ) (h : c₀^n=w) :
    (c^n=w ↔ (c/c₀)^n=1) := by rw [div_zpow,h,div_eq_one]

end OMA.S_mo_366286
end

section
open Polynomial
namespace OMA.S_mo_366286
noncomputable section

lemma q1 {p : ℂ[X]} (hp : p≠0) (x : ℂ) : residual p x ≠ 0 :=
  eval_divByMonic_pow_rootMultiplicity_ne_zero x hp

lemma q8 {z : ℂ} (hz : z≠0) : (asUnit z : ℂ) = z := by simp [asUnit,hz]

def tame (f g : RatFunc ℂ) (x : ℂ) : ℂˣ :=
  (-1 : ℂˣ) ^ (ord f x * ord g x) * (unitOf f x ^ ord g x / unitOf g x ^ ord f x)

lemma qj {f : RatFunc ℂ} (hf : f≠0) (x : ℂ) :
    (unitOf f x : ℂ) = residual f.num x / residual f.denom x := by
  simp [unitOf,q8 (q1 (RatFunc.num_ne_zero hf) x),
    q8 (q1 f.denom_ne_zero x)]

lemma qE {f : RatFunc ℂ} {x : ℂ} (hx : x ∉ support f) : ord f x=0 := by
  simp only [support,Finset.mem_union,Multiset.mem_toFinset,not_or] at hx
  have num (p : ℂ[X]) (hp : x∉p.roots) : p.rootMultiplicity x=0 := by
    by_cases h : p=0
    · simp [h]
    · exact rootMultiplicity_eq_zero (fun hr => hp ((mem_roots h).mpr hr))
  simp [ord,num f.num hx.1,num f.denom hx.2]

lemma qI (f g : RatFunc ℂ) (x : ℂ) (hx : x ∉ support f ∪ support g) : tame f g x=1 := by
  rw [Finset.mem_union,not_or] at hx
  simp [tame,qE hx.1,qE hx.2]

lemma qD (a : ℂˣ) : a=1 ∨ a= -1 ↔ a^2=1 := by
  constructor
  · rintro (rfl|rfl) <;> norm_num
  · intro h
    have ha := congrArg (fun b : ℂˣ => (b:ℂ)) h
    simp only [Units.val_pow_eq_pow_val,Units.val_one] at ha
    have h' := eq_or_eq_neg_of_sq_eq_sq _ _ (show (a:ℂ)^2=(1:ℂ)^2 by simpa using ha)
    exact h'.imp Units.ext Units.ext

lemma qu (f g : RatFunc ℂ) (x : ℂ) :
    tame f g x ^ 2 = 1 ↔ leading g ^ (2 * ord f x) =
      (unitOf f x ^ ord g x / normalizedUnit g x ^ ord f x) ^ 2 := by
  let m := ord f x
  let n := ord g x
  let A := unitOf f x
  let B := normalizedUnit g x
  let c := leading g
  have hg : unitOf g x = c*B := by dsimp [c,B,normalizedUnit]; simp [div_eq_mul_inv]
  have hsg : ((-1 : ℂˣ)^(m*n))^2=1 := by
    rw [← zpow_natCast, ←zpow_mul, mul_comm (m*n), zpow_mul]
    norm_num
  have hi : tame f g x ^ 2 = ((A^n/B^m)^2)/(c^(2*m)) := by
    change (((-1 : ℂˣ)^(m*n))*(A^n/(unitOf g x)^m))^2=_
    rw [mul_pow,hsg,one_mul,hg,mul_zpow,zpow_mul]
    simp [mul_pow,div_eq_mul_inv,mul_comm,mul_left_comm]
    rw [←zpow_natCast,←zpow_natCast c,←zpow_mul,←zpow_mul]
    ac_rfl
  rw [hi,div_eq_one]
  exact eq_comm

lemma qh (f g : RatFunc ℂ) (x : ℂ) : tame f g x=1 ∨ tame f g x= -1 ↔
    leading g ^ (2 * ord f x) =
      (unitOf f x ^ ord g x / normalizedUnit g x ^ ord f x) ^ 2 :=
  (qD _).trans (qu f g x)

lemma qw (b : ℂˣ) (f : RatFunc ℂ) :
    scale b f = algebraMap ℂ[X] (RatFunc ℂ) (C (b:ℂ)*f.num) /
      algebraMap ℂ[X] (RatFunc ℂ) f.denom := by
  rw [map_mul,RatFunc.algebraMap_C,mul_div_assoc,RatFunc.num_div_denom]
  rfl

lemma qa (b : ℂˣ) (f : RatFunc ℂ) : (scale b f).denom ∣ f.denom :=
  (RatFunc.denom_dvd f.denom_ne_zero).mpr ⟨_,qw b f⟩

lemma qC (b : ℂˣ) (f : RatFunc ℂ) : scale b⁻¹ (scale b f)=f := by
  simp [scale]

lemma q3 (b : ℂˣ) (f : RatFunc ℂ) : (scale b f).denom = f.denom := by
  apply Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff (qa b f)
  · apply Polynomial.natDegree_le_of_dvd _ (scale b f).denom_ne_zero
    simpa [qC] using (qa b⁻¹ (scale b f))
  · rw [(RatFunc.monic_denom _).leadingCoeff,(RatFunc.monic_denom _).leadingCoeff]

lemma qf (b : ℂˣ) (f : RatFunc ℂ) : (scale b f).num = C (b:ℂ)*f.num := by
  have eq := (RatFunc.num_mul_eq_mul_denom_iff (x:=scale b f) f.denom_ne_zero).mpr (qw b f)
  rw [q3] at eq
  exact mul_right_cancel₀ f.denom_ne_zero eq

lemma q4 (b : ℂˣ) (p : ℂ[X]) (x : ℂ) :
    (C (b:ℂ)*p).rootMultiplicity x = p.rootMultiplicity x := by
  classical
  rw [←Polynomial.count_roots, Polynomial.roots_C_mul _ b.ne_zero, Polynomial.count_roots]

lemma qx (b : ℂˣ) (p : ℂ[X]) (x : ℂ) :
    residual (C (b:ℂ)*p) x = (b:ℂ)*residual p x := by
  let h : ℂ[X] := (X-C x)^p.rootMultiplicity x
  have hmon : h.Monic := (monic_X_sub_C _).pow _
  have hfac : h*(p /ₘ h)=p := p.pow_mul_divByMonic_rootMultiplicity_eq x
  have heq : C (b:ℂ)*p = h*(C (b:ℂ)*(p /ₘ h)) := by
    calc
      _ = C (b:ℂ)*(h*(p /ₘ h)) := by rw [hfac]
      _ = _ := by ring
  unfold residual
  rw [q4]
  change ((C (b:ℂ)*p) /ₘ h).eval x = (b:ℂ)*(p /ₘ h).eval x
  rw [heq,Polynomial.mul_divByMonic_cancel_left _ hmon,Polynomial.eval_mul,Polynomial.eval_C]

lemma qF (b : ℂˣ) (f : RatFunc ℂ) (x : ℂ) : ord (scale b f) x=ord f x := by
  simp [ord,qf,q3,q4]

lemma qz (b : ℂˣ) (f : RatFunc ℂ) : support (scale b f)=support f := by
  simp [support,qf,q3,Polynomial.roots_C_mul _ b.ne_zero]

lemma q6 (b : ℂˣ) {f : RatFunc ℂ} (hf : f≠0) : scale b f ≠ 0 :=
  mul_ne_zero ((_root_.map_ne_zero RatFunc.C).mpr b.ne_zero) hf

lemma qB (b : ℂˣ) {f : RatFunc ℂ} (hf : f≠0) (x : ℂ) :
    unitOf (scale b f) x = b*unitOf f x := by
  apply Units.ext
  rw [qj (q6 b hf),Units.val_mul,qj hf,qf,q3,qx]
  ring

lemma qt {f : RatFunc ℂ} (hf : f≠0) :
    (leading f : ℂ) = f.num.leadingCoeff / f.denom.leadingCoeff := by
  simp [leading,q8 (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hf)),
    q8 (Polynomial.leadingCoeff_ne_zero.mpr f.denom_ne_zero)]

lemma qi (b : ℂˣ) {f : RatFunc ℂ} (hf : f≠0) : leading (scale b f) = b*leading f := by
  apply Units.ext
  rw [qt (q6 b hf),Units.val_mul,qt hf,qf,q3,
    Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C]
  ring

lemma qd (b : ℂˣ) {f : RatFunc ℂ} (hf : f≠0) (x : ℂ) :
    normalizedUnit (scale b f) x = normalizedUnit f x := by
  simp [normalizedUnit,qB b hf,qi b hf]

end
end OMA.S_mo_366286
end

section
open Polynomial
namespace OMA.S_mo_366286
noncomputable section

abbrev emb (p : ℂ[X]) : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) p

def q0 (x : ℂ) (f : RatFunc ℂ) (u : ℂ) : Prop :=
  ∃ p q : ℂ[X], p.eval x ≠ 0 ∧ q.eval x ≠ 0 ∧ f=emb p/emb q ∧ u=p.eval x/q.eval x

lemma q0.eval {x u : ℂ} {f : RatFunc ℂ} (h : q0 x f u) :
    RatFunc.eval (RingHom.id ℂ) x f = u := by
  obtain ⟨p,q,hp,hq,hf,rfl⟩ := h
  have hq' : q ≠0 := fun he => hq (by simp [he])
  have hd : f.denom ∣ q := (RatFunc.denom_dvd hq').mpr ⟨p,hf⟩
  have hd' : f.denom.eval x ≠ 0 := by
    obtain ⟨r,hr⟩ := hd
    exact fun he => hq (by rw [hr,Polynomial.eval_mul,he,zero_mul])
  have heq := congrArg (fun r : ℂ[X] => r.eval x)
    ((RatFunc.num_mul_eq_mul_denom_iff hq').mpr hf)
  simp only [Polynomial.eval_mul] at heq
  simpa [RatFunc.eval] using (div_eq_div_iff hd' hq).mpr heq

lemma q0.mul {x u v : ℂ} {f g : RatFunc ℂ}
    (h : q0 x f u) (k : q0 x g v) : q0 x (f*g) (u*v) := by
  obtain ⟨p,q,hp,hq,rfl,rfl⟩ := h
  obtain ⟨r,s,hr,hs,rfl,rfl⟩ := k
  exact ⟨p*r,q*s,by simpa only [Polynomial.eval_mul] using mul_ne_zero hp hr,
    by simpa only [Polynomial.eval_mul] using mul_ne_zero hq hs,
    by simp [emb,div_mul_div_comm], by simp [div_mul_div_comm]⟩

lemma q0.inv {x u : ℂ} {f : RatFunc ℂ}
    (h : q0 x f u) : q0 x f⁻¹ u⁻¹ := by
  obtain ⟨p,q,hp,hq,rfl,rfl⟩ := h
  exact ⟨q,p,hq,hp,by simp, by simp⟩

lemma qy (x : ℂ) : q0 x 1 1 :=
  ⟨1,1,by simp,by simp,by simp [emb],by simp⟩

lemma q0.pow {x u : ℂ} {f : RatFunc ℂ} (h : q0 x f u) (n : ℕ) :
    q0 x (f^n) (u^n) := by
  induction n with
  | zero => simpa using qy x
  | succ k ih => simpa [pow_succ] using ih.mul h

lemma q0.zpow {x u : ℂ} {f : RatFunc ℂ} (h : q0 x f u) (n : ℤ) :
    q0 x (f^n) (u^n) := by
  cases n with
  | ofNat k => simpa using h.pow k
  | negSucc k => simpa using (h.pow (k+1)).inv

def qk (p : ℂ[X]) (x : ℂ) := p /ₘ (X - C x)^p.rootMultiplicity x

def qe (f : RatFunc ℂ) (x : ℂ) := emb (qk f.num x) / emb (qk f.denom x)

lemma qc {f : RatFunc ℂ} (hf : f≠0) (x : ℂ) :
    q0 x (qe f x) (unitOf f x : ℂ) :=
  ⟨_,_,q1 (RatFunc.num_ne_zero hf) x,q1 f.denom_ne_zero x,rfl,qj hf x⟩

def q7 (x : ℂ) := emb (X-C x)

lemma q5 (x : ℂ) : q7 x ≠0 :=
  RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero x)

lemma qp (f : RatFunc ℂ) (x : ℂ) : f = (q7 x)^(ord f x)*qe f x := by
  have h (p : ℂ[X]) : emb p = q7 x ^ p.rootMultiplicity x * emb (qk p x) := by
    change _=emb (X-C x) ^ p.rootMultiplicity x * emb (qk p x)
    rw [←map_pow,←map_mul,qk,p.pow_mul_divByMonic_rootMultiplicity_eq x]
  calc
    f = emb f.num/emb f.denom := (RatFunc.num_div_denom f).symm
    _ = _ := by
      rw [h f.num,h f.denom]
      simp [ord,qe,zpow_sub₀ (q5 x),div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

lemma qH {f : RatFunc ℂ} (hf : f≠0) (x : ℂ) : qe f x ≠0 := by
  intro he
  exact hf (by simpa [he] using qp f x)

lemma qo (f g : RatFunc ℂ) (hf : f≠0) (hg : g≠0) (x : ℂ) :
    (tame f g x : ℂ) = (-1 : ℂ) ^ (ord f x*ord g x) *
       RatFunc.eval (RingHom.id ℂ) x (f^(ord g x)/g^(ord f x)) := by
  let m := ord f x
  let n := ord g x
  let t := q7 x
  let F := qe f x
  let G := qe g x
  have ht : t≠0 := q5 x
  have hx : f^n/g^m = F^n/G^m := by
    calc
      _ = (t^m*F)^n/(t^n*G)^m := congrArg₂ (fun a b : RatFunc ℂ => a^n/b^m) (qp f x) (qp g x)
      _ = _ := by
        rw [mul_zpow,mul_zpow,←zpow_mul,←zpow_mul,mul_comm n m,mul_div_mul_left _ _ (zpow_ne_zero _ ht)]
  have he := (((qc hf x).zpow n).mul ((qc hg x).zpow m).inv).eval
  rw [←div_eq_mul_inv,←div_eq_mul_inv] at he
  change _ = _ * RatFunc.eval _ _ (f^n/g^m)
  rw [hx,he]
  simp [tame,m,n]

end
end OMA.S_mo_366286
end

section
noncomputable section
namespace OMA.S_mo_366286

def q2 (f g : RatFunc ℂ) : Prop :=
  ∀ x : ℂ, tame f g x = 1 ∨ tame f g x = -1

lemma ql (f g : RatFunc ℂ) : q2 f g ↔ rowHolds (leading g) (solve f g) := by
  classical
  rw [solve,qq]
  constructor
  · intro hg q hm
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
    exact (qh f g x).mp (hg x)
  · intro hs x
    by_cases hx : x ∈ support f ∪ support g
    · exact (qh f g x).mpr (hs (symbolRow f g x) (List.mem_map.mpr ⟨x,Finset.mem_toList.mpr hx,rfl⟩))
    · exact Or.inl (qI f g x hx)

lemma qm (n : ℕ) (hn : 0<n) (w v : ℂˣ) (hv : v^n=w) :
    Nat.card {z : ℂˣ // z^n=w} = n := by
  have hne : NeZero n := ⟨hn.ne'⟩
  let e : {z : ℂˣ // z^n=w} ≃ rootsOfUnity n ℂ := {
    toFun := fun z => ⟨z.val/v, (mem_rootsOfUnity n _).mpr (by rw [div_pow,z.property,hv,div_self'])⟩
    invFun := fun z => ⟨z.val*v,by rw [mul_pow,(mem_rootsOfUnity n _).mp z.property,hv,one_mul]⟩
    left_inv := fun z => Subtype.ext (div_mul_cancel _ _)
    right_inv := fun z => Subtype.ext (mul_div_cancel_right _ _)
  }
  exact (Nat.card_congr e).trans (Complex.card_rootsOfUnity n)

end OMA.S_mo_366286
end

section
noncomputable section
namespace OMA.S_mo_366286

lemma q9 (f g : RatFunc ℂ) (hg : g ≠ 0) (c : ℂˣ) :
    q2 f (withLeading g c) ↔ rowHolds c (solve f g) := by
  rw [ql]
  have same : solve f (withLeading g c) = solve f g := by
    unfold solve symbolRows withLeading
    rw [qz]
    have eqrow : symbolRow f (scale (c / leading g) g) = symbolRow f g := by
      funext x
      simp [symbolRow,qF,qd _ hg]
    rw [eqrow]
  rw [same]
  unfold withLeading
  rw [qi _ hg]
  simp

theorem classification (f g : RatFunc ℂ) (_hf : f ≠ 0) (hg : g ≠ 0) :
    (q2 f g ↔ rowHolds (leading g) (solve f g)) ∧
    (∀ c : ℂˣ, q2 f (withLeading g c) ↔ rowHolds c (solve f g)) ∧
    ∀ (n : ℤ) (w : ℂˣ), solve f g = some (n,w) →
      n = (exponentGCD (symbolRows f g) : ℤ) ∧
      (∃ c₀ : ℂˣ, ∀ c : ℂˣ, q2 f (withLeading g c) ↔ (c/c₀)^n = 1) ∧
      (0<n → Nat.card { c : ℂˣ // q2 f (withLeading g c) } = n.toNat) := by
  refine ⟨ql _ _,q9 f g hg,?_⟩
  intro n w hw
  obtain ⟨v,hv⟩ := qg hw
  change v^n=w at hv
  have hconst (c : ℂˣ) : q2 f (withLeading g c) ↔ c^n=w := by
    rw [q9 f g hg,hw]
    rfl
  refine ⟨qb hw,⟨v,fun c => (hconst c).trans (qG v c w n hv)⟩,?_⟩
  intro hn
  have hnat : n = (n.toNat : ℤ) := by omega
  have eqn (z : ℂˣ) : z^n = z^n.toNat := by conv_lhs => rw [hnat,zpow_natCast]
  have e := Equiv.subtypeEquivRight (fun c => (hconst c).trans (by rw [eqn]))
  exact (Nat.card_congr e).trans (qm n.toNat (by omega) w v (by rwa [←eqn]))

end OMA.S_mo_366286
end

section
noncomputable section
namespace OMA.S_mo_366286

private lemma qA (f g : RatFunc ℂ) (hf : f≠0) (hg : g≠0) :
    sourcePair f g ↔ q2 f g := by
  unfold sourcePair q2
  apply forall_congr'
  intro x
  dsimp only
  rw [←qo f g hf hg x]
  constructor
  · rintro (h|h)
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)
  · rintro (h|h)
    · simp [h]
    · simp [h]

theorem source_classification (f g : RatFunc ℂ) (hf : f ≠ 0) (hg : g ≠ 0) :
    (sourcePair f g ↔ rowHolds (leading g) (solve f g)) ∧
    (∀ c : ℂˣ, sourcePair f (withLeading g c) ↔ rowHolds c (solve f g)) ∧
    ∀ (n : ℤ) (w : ℂˣ), solve f g = some (n,w) →
      n = (exponentGCD (symbolRows f g) : ℤ) ∧
      (∃ c₀ : ℂˣ, ∀ c : ℂˣ, sourcePair f (withLeading g c) ↔ (c/c₀)^n = 1) ∧
      (0<n → Nat.card { c : ℂˣ // sourcePair f (withLeading g c) } = n.toNat) := by
  have hs (c : ℂˣ) : sourcePair f (withLeading g c) ↔ q2 f (withLeading g c) :=
    qA _ _ hf (q6 _ hg)
  simp_rw [qA f g hf hg,hs]
  exact classification f g hf hg

end OMA.S_mo_366286
end
theorem OMA.solution : type_of% @OMA.S_mo_366286.main := OMA.S_mo_366286.source_classification
