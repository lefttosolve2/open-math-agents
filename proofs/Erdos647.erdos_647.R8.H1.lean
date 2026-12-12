import OMAReductions.R_Erdos647_erdos_647_R8
import Mathlib.NumberTheory.Harmonic.Bounds
/-! Localized second moments on reduced residue classes. -/
namespace Progression647
open Finset ArithmeticFunction.sigma
private abbrev Src := Σ _ : ℕ, ℕ × ℕ
private abbrev Four := Fin 4 → ℕ
private abbrev Triple := ℕ × ℕ × ℕ
private def weight (u : Triple) := u.1*u.2.1*u.2.2
private def triples (T : ℕ) := Icc 1 T ×ˢ (Icc 1 T ×ˢ Icc 1 T)
def residue (Q T r : ℕ) := (Icc 1 (Q*T)).filter (fun m => m%Q=r%Q)
private def sources (Q T r : ℕ) := (residue Q T r).sigma fun m => m.divisors ×ˢ m.divisors
private def targets (T : ℕ) := (univ : Finset (Fin 4)) ×ˢ
  ((triples T).sigma fun u => Icc 1 (2*(T/(weight u))))
private def raw (s : Src) : Four :=
  let a := s.2.1
  let b := s.2.2
  ![a.gcd b, a/(a.gcd b), b/(a.gcd b), s.1/(a.lcm b)]
private def prod4 (v : Four) := v 0*v 1*v 2*v 3
private theorem prod4_eq (v : Four) : prod4 v = ∏ i, v i := by
  simp [prod4,Fin.prod_univ_succ,mul_assoc]

private theorem raw_spec {Q T r : ℕ} {s : Src} (hs : s ∈ sources Q T r) :
    prod4 (raw s)=s.1 ∧ raw s 0*raw s 1=s.2.1 ∧ raw s 0*raw s 2=s.2.2 := by
  obtain ⟨m,a,b⟩ := s
  obtain ⟨_,hab⟩ := mem_sigma.mp hs
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have pa := Nat.pos_of_mem_divisors ha
  let g := a.gcd b
  have pg : 0<g := Nat.gcd_pos_of_pos_left _ pa
  have ga : g*(a/g)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have gb : g*(b/g)=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have lc : g*(a/g)*(b/g)=a.lcm b := by
    apply Nat.eq_of_mul_eq_mul_left pg
    calc g*(g*(a/g)*(b/g)) = (g*(a/g))*(g*(b/g)) := by ring
         _ = a*b := by rw [ga,gb]
         _ = g*a.lcm b := (Nat.gcd_mul_lcm a b).symm
  refine ⟨?_,ga,gb⟩
  change g*(a/g)*(b/g)*(m/(a.lcm b))=m
  rw [lc,Nat.mul_div_cancel' (Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb))]

private theorem has_max (v : Four) : ∃ i, ∀ j, v j ≤ v i := by
  obtain ⟨i,_,hi⟩ := (univ : Finset (Fin 4)).exists_max_image v univ_nonempty
  exact ⟨i,fun j => hi j (mem_univ _)⟩
private noncomputable def ix (s : Src) := Classical.choose (has_max (raw s))
private noncomputable def v (s : Src) : Four := fun i => raw s ((Equiv.swap (ix s) 3) i)
private noncomputable def abc (s : Src) : Triple := (v s 0,v s 1,v s 2)
private noncomputable def code (Q : ℕ) (s : Src) : Fin 4 × (Σ _ : Triple, ℕ) :=
  (ix s,⟨abc s,v s 3/Q+1⟩)

private theorem sorted_spec {Q T r : ℕ} {s : Src} (hs : s ∈ sources Q T r) :
    weight (abc s)*v s 3=s.1 ∧ (∀ i, 0<v s i) ∧ (∀ i, v s i ≤ v s 3) := by
  have e : prod4 (v s)=s.1 := by
    rw [prod4_eq,show (∏ i, v s i) = ∏ i, raw s i from Equiv.prod_comp (Equiv.swap (ix s) 3) (raw s),
      ←prod4_eq,(raw_spec hs).1]
  have pos := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp hs).1).1).1
  have nz : prod4 (v s) ≠ 0 := by omega
  refine ⟨e,?_,?_⟩
  · intro i
    dsimp [prod4] at nz
    fin_cases i <;> grind
  · intro i
    have h := (Classical.choose_spec (has_max (raw s))) ((Equiv.swap (ix s) 3) i)
    simpa [v,ix] using h

private theorem code_mem {Q T r : ℕ} (hQ : 0<Q) (hT : Q^3≤T)
    {s : Src} (hs : s∈sources Q T r) : code Q s∈targets T := by
  obtain ⟨e,pos,largest⟩ := sorted_spec hs
  obtain ⟨bounds,_⟩ := mem_filter.mp (mem_sigma.mp hs).1
  have ub := (mem_Icc.mp bounds).2
  let w := weight (abc s)
  have wp : 0<w := Nat.mul_pos (Nat.mul_pos (pos 0) (pos 1)) (pos 2)
  have wle : w ≤ T := by
    by_cases last : Q ≤ v s 3
    · have h := (Nat.mul_le_mul_left w last).trans (e.le.trans ub)
      rw [Nat.mul_comm Q T] at h
      exact Nat.le_of_mul_le_mul_right h hQ
    · apply le_trans _ hT
      change v s 0 * v s 1 * v s 2 ≤ Q^3
      rw [pow_succ,pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((largest 0).trans (by omega)) ((largest 1).trans (by omega)))
        ((largest 2).trans (by omega))
  have singles (i : Fin 3) : v s i.castSucc ≤ w := by
    have pos0 := pos 0; have pos1 := pos 1; have pos2 := pos 2
    change _ ≤ v s 0*v s 1*v s 2
    fin_cases i <;> simp <;> nlinarith [Nat.mul_le_mul_left (v s 0) pos1,
      Nat.mul_le_mul_right (v s 1) pos0, Nat.mul_le_mul_left (v s 0*v s 1) pos2,
      Nat.mul_le_mul_right (v s 2) (Nat.mul_pos pos0 pos1)]
  have quot : v s 3/Q ≤ T/w := by
    apply (Nat.le_div_iff_mul_le wp).mpr
    refine Nat.le_of_mul_le_mul_left (show Q*(v s 3/Q*w) ≤ Q*T from ?_) hQ
    calc Q*(v s 3/Q*w) = w*(v s 3/Q*Q) := by ring
         _ ≤ w*v s 3 := Nat.mul_le_mul_left w (Nat.div_mul_le_self ..)
         _ ≤ Q*T := e.le.trans ub
  have unit : 0<T/w := Nat.div_pos wle wp
  have h0 := (singles 0).trans wle; have h1 := (singles 1).trans wle; have h2 := (singles 2).trans wle
  apply mem_product.mpr
  refine ⟨mem_univ _,mem_sigma.mpr ⟨?_,?_⟩⟩
  · exact mem_product.mpr ⟨mem_Icc.mpr ⟨pos 0,h0⟩,mem_product.mpr
      ⟨mem_Icc.mpr ⟨pos 1,h1⟩,mem_Icc.mpr ⟨pos 2,h2⟩⟩⟩
  · change v s 3/Q+1∈Icc 1 (2*(T/w))
    exact mem_Icc.mpr ⟨Nat.succ_pos _,by omega⟩

private theorem injective_on {Q T r : ℕ} (cp : r.Coprime Q) :
    Set.InjOn (code Q) (sources Q T r : Set Src) := by
  intro s hs t ht same
  have ei := congrArg Prod.fst same
  have triples_eq : abc s = abc t := congrArg (fun z : Fin 4 × (Σ _ : Triple, ℕ) => z.2.1) same
  have quotient : v s 3/Q=v t 3/Q := by
    have h := congrArg (fun z : Fin 4 × (Σ _ : Triple, ℕ) => z.2.2) same
    exact Nat.add_right_cancel h
  have es := (sorted_spec hs).1
  have et := (sorted_spec ht).1
  have rs : s.1 ≡ r [MOD Q] := (mem_filter.mp (mem_sigma.mp hs).1).2
  have rt : t.1 ≡ r [MOD Q] := (mem_filter.mp (mem_sigma.mp ht).1).2
  have cop : (weight (abc s)*v s 3).Coprime Q := by
    rw [es]; exact rs.gcd_eq.trans cp
  have nd := cop.coprime_dvd_left (dvd_mul_right (weight (abc s)) (v s 3))
  have eqprod : weight (abc s)*v s 3 ≡ weight (abc s)*v t 3 [MOD Q] := by
    calc _ ≡ r [MOD Q] := es ▸ rs
         _ ≡ weight (abc t)*v t 3 [MOD Q] := et ▸ rt.symm
         _ ≡ _ [MOD Q] := triples_eq ▸ Nat.ModEq.refl _
  have rem := Nat.ModEq.cancel_left_of_coprime nd.symm eqprod
  have last : v s 3=v t 3 := by
    have h := Nat.mod_add_div (v s 3) Q
    rw [show v s 3%Q=v t 3%Q from rem,quotient,Nat.mod_add_div] at h
    exact h.symm
  have ev : v s=v t := by
    funext i
    fin_cases i
    · exact congrArg Prod.fst triples_eq
    · exact congrArg (fun z : Triple => z.2.1) triples_eq
    · exact congrArg (fun z : Triple => z.2.2) triples_eq
    · exact last
  have eraw : raw s=raw t := by
    change ix s=ix t at ei
    funext i
    have h := congrFun ev ((Equiv.swap (ix s) 3) i)
    simpa [v,←ei] using h
  have ⟨ms,as',bs'⟩ := raw_spec hs
  have ⟨mt,at',bt'⟩ := raw_spec ht
  rw [eraw] at ms as' bs'
  exact Sigma.ext (ms.symm.trans mt) (heq_of_eq (Prod.ext (as'.symm.trans at') (bs'.symm.trans bt')))

theorem class_moment_count {Q T r : ℕ} (hQ : 0<Q) (hT : Q^3≤T) (cp : r.Coprime Q) :
    (∑ m ∈ residue Q T r, (σ 0 m)^2) ≤
      8*∑ a ∈ Icc 1 T, ∑ b ∈ Icc 1 T, ∑ c ∈ Icc 1 T, T/(a*b*c) := by
  classical
  have h := card_le_card_of_injOn (code Q) (fun s hs => code_mem hQ hT hs) (injective_on cp (T:=T))
  simpa [sources,targets,triples,weight,card_product,card_sigma,sum_product,Nat.card_Icc,
    ArithmeticFunction.sigma_zero_apply,pow_two,←mul_sum,mul_assoc,show ∀ z : ℕ, 4*(2*z)=8*z by intro z; omega] using h

theorem class_moment {Q T r : ℕ} (hQ : 0<Q) (hT : Q^3≤T) (cp : r.Coprime Q) :
    ((∑ m ∈ residue Q T r, (σ 0 m)^2 : ℕ):ℝ) ≤ 8*T*(1+Real.log T)^3 := by
  have hc := class_moment_count hQ hT cp
  suffices triple : ((∑ a ∈ Icc 1 T, ∑ b ∈ Icc 1 T, ∑ c ∈ Icc 1 T, T/(a*b*c) : ℕ):ℝ) ≤
      (T:ℝ)*(1+Real.log T)^3 by
    have cr := (show ((∑ m ∈ residue Q T r, (σ 0 m)^2 : ℕ):ℝ) ≤
      8*((∑ a ∈ Icc 1 T, ∑ b ∈ Icc 1 T, ∑ c ∈ Icc 1 T, T/(a*b*c) : ℕ):ℝ) by exact_mod_cast hc)
    linarith
  let S := Icc 1 T
  let H : ℝ := ∑ i ∈ S, (i:ℝ)⁻¹
  have hc : H=(harmonic T : ℝ) := by simp [H,S,harmonic_eq_sum_Icc]
  have hb : H ≤ 1+Real.log T := hc ▸ harmonic_le_one_add_log T
  have hH : 0≤H := Finset.sum_nonneg (fun i _ => by positivity)
  calc _ ≤ ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (T:ℝ)*(a:ℝ)⁻¹*(b:ℝ)⁻¹*(c:ℝ)⁻¹ := by
         push_cast
         gcongr with a ha b hb' c hc'
         have pa : 0<a := (mem_Icc.mp ha).1
         have pb : 0<b := (mem_Icc.mp hb').1
         have pc : 0<c := (mem_Icc.mp hc').1
         have h := Nat.div_mul_le_self T (a*b*c)
         have h' : ((T/(a*b*c):ℕ):ℝ)*((a:ℝ)*b*c)≤T := by exact_mod_cast h
         have pos : 0 < (a:ℝ)*b*c := by positivity
         have he := (le_div_iff₀ pos).mpr h'
         simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using he
       _ = (T:ℝ)*H^3 := by
         simp only [H,← Finset.mul_sum,← Finset.sum_mul]
         ring
       _ ≤ _ := by gcongr

private theorem submul {a b : ℕ} (ha : 0<a) (hb : 0<b) : σ 0 (a*b) ≤ σ 0 a * σ 0 b := by
  let t := a.divisors ×ˢ b.divisors
  have sub : (a*b).divisors ⊆ t.image (fun z => z.1*z.2) := by
    intro d hd
    obtain ⟨u,v,ua,vb,he⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hd)
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ua,ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨vb,hb.ne'⟩⟩,he.symm⟩
  simpa [t,card_product,ArithmeticFunction.sigma_zero_apply] using (card_le_card sub).trans card_image_le

def eliminated (M T k : ℕ) := (Icc 1 T).filter fun t => k+2 < σ 0 (M*t-k)
def tail (M T K : ℕ) := (Ioc K (M*T)).biUnion (eliminated M T)

theorem fixed_shift {M T k : ℕ} (mp : 0<M) (ht : M^3 ≤ T) (kp : 0<k) :
    ((eliminated M T k).card:ℝ)*(k+3:ℝ)^2 ≤
      (σ 0 (M.gcd k):ℝ)^2*(8*T*(1+Real.log T)^3) := by
  classical
  let g := M.gcd k
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ mp
  let Q := M/g
  let j := k/g
  have qM : g*Q=M := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have jk : g*j=k := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have qp : 0<Q := Nat.div_pos (Nat.le_of_dvd mp (Nat.gcd_dvd_left M k)) gp
  have ht' := (Nat.pow_le_pow_left (Nat.div_le_self M g) 3).trans ht
  have jc : j.Coprime Q := (Nat.coprime_div_gcd_div_gcd gp).symm
  let r := (Q-1)*j
  have rj : r+j=Q*j := by dsimp [r]; rw [←Nat.succ_mul,show (Q-1).succ=Q by omega]
  have cp : r.Coprime Q := by
    by_contra h
    obtain ⟨p,prime,pr,pQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have d : p∣r+j := rj ▸ pQ.trans (dvd_mul_right _ _)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,prime,(show p∣j by simpa using Nat.dvd_sub d pr),pQ⟩) jc
  let u (t : ℕ) := Q*t-j
  have facts {t : ℕ} (h : t∈eliminated M T k) :
      0<u t ∧ u t+j=Q*t ∧ M*t-k=g*u t ∧ u t∈residue Q T r := by
    obtain ⟨bounds,bad⟩ := mem_filter.mp h
    have hi := (mem_Icc.mp bounds).2
    have mk : k<M*t := by by_contra! le; simp [Nat.sub_eq_zero_of_le le] at bad
    have mult : M*t=g*(Q*t) := by rw [←qM,Nat.mul_assoc]
    have jq : j<Q*t := by rw [←jk,mult] at mk; exact (Nat.mul_lt_mul_left gp).mp mk
    have pos : 0<u t := Nat.sub_pos_of_lt jq
    have add : u t+j=Q*t := Nat.sub_add_cancel jq.le
    have eq : M*t-k=g*u t := by rw [mult,←jk,Nat.mul_sub]
    refine ⟨pos,add,eq,mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,(Nat.sub_le ..).trans (Nat.mul_le_mul_left _ hi)⟩,?_⟩⟩
    apply Nat.ModEq.add_right_cancel' j
    rw [add,rj]; simp [Nat.ModEq]
  let E := eliminated M T k
  have inj : Set.InjOn u (E : Set ℕ) := by
    intro t a w b eq
    have ha := (facts a).2.1
    have hb := (facts b).2.1
    rw [eq,hb] at ha
    exact (Nat.eq_of_mul_eq_mul_left qp ha).symm
  have sub : E.image u ⊆ residue Q T r := by
    intro v hv; obtain ⟨t,ht,rfl⟩ := mem_image.mp hv; exact (facts ht).2.2.2
  have each (t : ℕ) (h : t∈E) : (k+3)^2 ≤ (σ 0 g)^2*(σ 0 (u t))^2 := by
    have bad := (mem_filter.mp h).2
    change k+2 < σ 0 (M*t-k) at bad
    rw [(facts h).2.2.1] at bad
    simpa [mul_pow] using Nat.pow_le_pow_left (le_trans (show k+3 ≤ σ 0 (g*u t) from bad) (submul gp (facts h).1)) 2
  have cnt : E.card*(k+3)^2 ≤ (σ 0 g)^2*∑ v∈residue Q T r,(σ 0 v)^2 := by
    calc _ = ∑ _t∈E, (k+3)^2 := by simp
         _ ≤ ∑ t∈E, (σ 0 g)^2*(σ 0 (u t))^2 := sum_le_sum each
         _ = (σ 0 g)^2*∑ v∈E.image u,(σ 0 v)^2 := by rw [←mul_sum,sum_image inj]
         _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub)
  have casted : (E.card:ℝ)*(k+3:ℝ)^2 ≤ (σ 0 g:ℝ)^2*((∑ v∈residue Q T r,(σ 0 v)^2 : ℕ):ℝ) := by exact_mod_cast cnt
  exact casted.trans (mul_le_mul_of_nonneg_left (class_moment qp ht' cp) (sq_nonneg _))

noncomputable def pairSum (M : ℕ) : ℝ :=
  ∑ a∈M.divisors, ∑ b∈M.divisors, (a.lcm b:ℝ)⁻¹

private theorem nonneg_pair (M : ℕ) : 0≤pairSum M :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))

private theorem local_count {M k : ℕ} (mp : 0<M) :
    ((σ 0 (M.gcd k):ℕ):ℝ)^2 = ∑ a∈M.divisors, ∑ b∈M.divisors,
      if a.lcm b ∣ k then (1:ℝ) else 0 := by
  classical
  have gp : 0<M.gcd k := Nat.gcd_pos_of_pos_left _ mp
  have filt : M.divisors.filter (· ∣ k) = (M.gcd k).divisors := by
    ext x; simp [Nat.mem_divisors, mp.ne',gp.ne',Nat.dvd_gcd_iff]
  let f (a : ℕ) : ℝ := if a∣k then 1 else 0
  have cnt : ∑ a∈M.divisors, f a = ((σ 0 (M.gcd k):ℕ):ℝ) := by
    dsimp [f]; rw [←sum_filter,filt]; simp [ArithmeticFunction.sigma_zero_apply]
  have sep (a b : ℕ) : (if a.lcm b ∣ k then (1:ℝ) else 0)=f a*f b := by
    by_cases h : a∣k <;> by_cases h' : b∣k <;> simp [Nat.lcm_dvd_iff,h,h',f]
  simp_rw [sep,←mul_sum]
  rw [←sum_mul,cnt,pow_two]

theorem divisor_pair_mean {M : ℕ} (mp : 0<M) (H : ℕ) :
    ∑ k∈Ioc 0 H, ((σ 0 (M.gcd k):ℕ):ℝ)^2 ≤ (H:ℝ)*pairSum M := by
  classical
  let D := M.divisors
  let I := Ioc 0 H
  have loc (a b : ℕ) :
      (∑ k∈I, if a.lcm b ∣ k then (1:ℝ) else 0) ≤ H*(a.lcm b:ℝ)⁻¹ := by
    dsimp [I]
    rw [←sum_filter]; simp only [sum_const,nsmul_eq_mul,mul_one,Nat.Ioc_filter_dvd_card_eq_div]
    simpa [div_eq_mul_inv] using (Nat.cast_div_le (α:=ℝ) (m:=H) (n:=a.lcm b))
  calc _ = ∑ a∈D, ∑ b∈D, ∑ k∈I, if a.lcm b ∣ k then (1:ℝ) else 0 := by
             simp_rw [local_count mp]; rw [sum_comm]; apply sum_congr rfl; intro a ha; rw [sum_comm]
       _ ≤ ∑ a∈D, ∑ b∈D, H*(a.lcm b:ℝ)⁻¹ := sum_le_sum (fun a _ => sum_le_sum (fun b _ => loc a b))
       _ = _ := by simp only [D,pairSum,←mul_sum]

private noncomputable def localW (M k : ℕ) : ℝ := ((σ 0 (M.gcd k):ℕ):ℝ)^2/((k:ℝ)+3)^2

private theorem pair_shell {M K : ℕ} (mp : 0<M) (kp : 0<K) :
    ∑ k∈Ioc K (2*K), localW M k ≤ 2*pairSum M/(K:ℝ) := by
  have kr : 0<(K:ℝ) := by exact_mod_cast kp
  have sub : Ioc K (2*K) ⊆ Ioc 0 (2*K) := fun k hk => mem_Ioc.mpr ⟨kp.trans (mem_Ioc.mp hk).1,(mem_Ioc.mp hk).2⟩
  have subsum := sum_le_sum_of_subset_of_nonneg (f:=fun k : ℕ => ((σ 0 (M.gcd k):ℕ):ℝ)^2) sub
    (fun _ _ _ => sq_nonneg _)
  calc _ ≤ ∑ k∈Ioc K (2*K), ((σ 0 (M.gcd k):ℕ):ℝ)^2/(K:ℝ)^2 := by
             apply sum_le_sum; intro k hk
             have le : (K:ℝ)≤k := by exact_mod_cast (mem_Ioc.mp hk).1.le
             dsimp [localW]; gcongr <;> linarith
       _ = (∑ k∈Ioc K (2*K), ((σ 0 (M.gcd k):ℕ):ℝ)^2)/(K:ℝ)^2 := by rw [sum_div]
       _ ≤ (2*(K:ℝ))*pairSum M/(K:ℝ)^2 := by
             apply div_le_div_of_nonneg_right _ (sq_nonneg _)
             simpa using subsum.trans (divisor_pair_mean mp (2*K))
       _ = _ := by field_simp

private theorem pair_blocks {M : ℕ} (mp : 0<M) (J K : ℕ) (kp : 0<K) :
    ∑ k∈Ioc K (2^J*K), localW M k ≤ 4*pairSum M/(K:ℝ) := by
  induction J generalizing K with
  | zero =>
    simp only [pow_zero,one_mul,Ioc_self,sum_empty]
    have := nonneg_pair M; positivity
  | succ J ih =>
    have lo : 2*K ≤ 2^J*(2*K) := Nat.le_mul_of_pos_left _ (by positivity)
    have eq : Ioc K (2^(J+1)*K) = Ioc K (2*K) ∪ Ioc (2*K) (2^J*(2*K)) := by
      rw [pow_succ,Nat.mul_assoc]; ext t; simp only [mem_Ioc,mem_union]; omega
    have dis : Disjoint (Ioc K (2*K)) (Ioc (2*K) (2^J*(2*K))) := by
      apply Finset.disjoint_left.mpr; intro t h h'; exact (not_lt_of_ge (mem_Ioc.mp h).2) (mem_Ioc.mp h').1
    rw [eq,sum_union dis]
    have h := add_le_add (pair_shell mp kp) (ih (2*K) (by omega))
    apply h.trans
    push_cast; have kr : (K:ℝ)≠0 := by exact_mod_cast kp.ne'
    field_simp; ring_nf; rfl

theorem localized_tail {M T K : ℕ} (mp : 0<M) (ht : M^3≤T) (kp : 0<K) :
    ((tail M T K).card:ℝ) ≤ 32*(T:ℝ)*(1+Real.log T)^3*pairSum M/(K:ℝ) := by
  let A : ℝ := 8*T*(1+Real.log T)^3
  have tp : 0<T := (pow_pos mp 3).trans_le ht
  have logpos := Real.log_nonneg (show 1 ≤ (T:ℝ) by exact_mod_cast tp)
  have apos : 0≤A := by dsimp [A]; positivity
  let X := M*T
  have hi : X ≤ 2^X*K := X.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ kp)
  have sub : Ioc K X ⊆ Ioc K (2^X*K) := fun t ht => mem_Ioc.mpr ⟨(mem_Ioc.mp ht).1,(mem_Ioc.mp ht).2.trans hi⟩
  have w := (sum_le_sum_of_subset_of_nonneg (f:=localW M) sub (fun i _ _ => by unfold localW; positivity)).trans
    (pair_blocks mp X K kp)
  have one (k : ℕ) (hk : k∈Ioc K X) : ((eliminated M T k).card:ℝ) ≤ A*localW M k := by
    unfold localW; rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    simpa [A,mul_comm] using fixed_shift mp ht (kp.trans (mem_Ioc.mp hk).1)
  have count := Finset.card_biUnion_le (s:=Ioc K X) (t:=eliminated M T)
  have rc : ((tail M T K).card:ℝ) ≤ ∑ k∈Ioc K X, ((eliminated M T k).card:ℝ) := by exact_mod_cast count
  have total := rc.trans (sum_le_sum one); rw [←mul_sum] at total
  calc _ ≤ A*(4*pairSum M/(K:ℝ)) := total.trans (mul_le_mul_of_nonneg_left w apos)
       _ = _ := by dsimp [A]; ring

end Progression647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R8.H1 := fun _ _ _ mp ht kp => Progression647.localized_tail mp ht kp
