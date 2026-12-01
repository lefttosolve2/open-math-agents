import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2

/-! Credit: @kaleidoKurt. The five-prime (#103309) and four-prime (#103314)
proofs supply the additive path telescope, Euler-product and smooth-fiber estimates, and finite-box transfer.
Here two iterations of a prime-sieved successor bound cover all six-prime supports. -/

namespace FreiMass
private theorem split_sum {P I : Finset ℕ} (hi : I ⊆ P) (f : ℕ → ℚ) :
    (∑ q ∈ I, f q) + (∑ q ∈ P \ I, f q) = ∑ q ∈ P, f q := by
  classical
  rw [add_comm, Finset.sum_sdiff hi]

/-- Telescoping additive path weights in a finite directed graph. -/
theorem root_bound (P : Finset ℕ) (g : ℕ → ℕ) (c w : ℕ → ℚ)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, g p ∈ P → g p = g q → p = q)
    (hc : ∀ p ∈ P, c p ≤ w p)
    (hedge : ∀ p ∈ P, g p ∈ P → c (g p) + w p ≤ w (g p)) :
    (∑ p ∈ P, c p) ≤ ∑ p ∈ P.filter (fun p => g p ∉ P), w p := by
  classical
  let D := P.filter (fun p => g p ∈ P)
  let I := D.image g
  have subD : D ⊆ P := Finset.filter_subset _ _
  have inD : ∀ p ∈ D, g p ∈ P := fun p hp => (Finset.mem_filter.mp hp).2
  have subI : I ⊆ P := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact inD q hq
  have injD : Set.InjOn g (D : Set ℕ) := by
    intro p hp q hq hpq
    exact hinj p (subD hp) q (subD hq) (inD p hp) hpq
  have sumc : (∑ p ∈ I, c p) = ∑ p ∈ D, c (g p) := Finset.sum_image injD
  have sumw : (∑ p ∈ I, w p) = ∑ p ∈ D, w (g p) := Finset.sum_image injD
  have hD : (∑ p ∈ D, (c (g p)+w p)) ≤ ∑ p ∈ D, w (g p) :=
    Finset.sum_le_sum (fun p hp => hedge p (subD hp) (inD p hp))
  rw [Finset.sum_add_distrib, ← sumc, ← sumw] at hD
  have hRest : (∑ p ∈ P \ I, c p) ≤ ∑ p ∈ P \ I, w p :=
    Finset.sum_le_sum (fun p hp => hc p (Finset.mem_sdiff.mp hp).1)
  have hRoot : P \ D = P.filter (fun p => g p ∉ P) := by
    ext p
    by_cases hp : p ∈ P <;> simp [D,hp]
  have h1 := split_sum subI c
  have h2 := split_sum subI w
  have h3 := split_sum subD w
  rw [hRoot] at h3
  linarith

def geo (p : ℕ) : ℚ := 2 / ((p:ℚ)-1)
def inv (p : ℕ) : ℚ := 1 / (p:ℚ)

/-- Only the six exceptional vertices need better-than-geometric weights. -/
def w (p : ℕ) : ℚ :=
  if p=7 then 23940/100000 else if p=13 then 9654/100000 else
  if p=31 then 5277/100000 else if p=61 then 2051/100000 else
  if p=37 then 4269/100000 else if p=73 then 1566/100000 else geo p

theorem weight_basic {p : ℕ} (hp : 2 ≤ p) : inv p ≤ w p ∧ w p ≤ geo p := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold w
  split_ifs with h7 h13 h31 h61 h37 h73
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · refine ⟨?_,le_rfl⟩
    unfold inv geo
    have pos : (0:ℚ)< p := by linarith
    have pos' : 0 < (p:ℚ)-1 := by linarith
    apply (div_le_div_iff₀ pos pos').mpr
    linarith

private theorem geo_decrease {a b : ℕ} (ha : 2 ≤ a) (hb : a ≤ b) : geo b ≤ geo a := by
  have hA : (2:ℚ) ≤ a := by exact_mod_cast ha
  have hB : (a:ℚ) ≤ b := by exact_mod_cast hb
  unfold geo
  apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
  linarith

theorem weight_edge {a b d : ℕ} (ha : 2 ≤ a) (hb : b.Prime)
    (hd : d%6=2) (he : d*a=b+1) : inv a + w b ≤ w a := by
  have hdmin : 2 ≤ d := by omega
  have hcore : 2*a ≤ b+1 := le_trans (Nat.mul_le_mul_right _ hdmin) he.le
  have hbgeo := (weight_basic hb.two_le).2
  have dlarge : d≠2 → 8 ≤ d := by omega
  have grow {D B : ℕ} (hh : D≤d) (hD : B+1=D*a) : B≤b := by
    have := (Nat.mul_le_mul_right a hh).trans he.le
    omega
  conv_rhs => unfold w
  -- Close each exceptional branch with its two or three explicit successors.
  split
  · rename_i heq
    subst a
    by_cases hj : d=2
    · have h : b=13 := by omega
      subst b
      norm_num [inv,w]
    · have gg := hbgeo.trans (geo_decrease (by decide : 2≤55) (grow (dlarge hj) (by decide)))
      norm_num [geo,inv] at gg ⊢
      linarith
  · split
    · rename_i heq
      subst a
      have no : d≠2 := by
        intro hh
        have h : b=25 := by omega
        subst b
        norm_num at hb
      have gg := hbgeo.trans (geo_decrease (by decide : 2≤103) (grow (dlarge no) (by decide)))
      norm_num [geo,inv] at gg ⊢
      linarith
    · split
      · rename_i heq
        subst a
        by_cases hj : d=2
        · have h : b=61 := by omega
          subst b
          norm_num [inv,w]
        · have gg := hbgeo.trans (geo_decrease (by decide : 2≤247) (grow (dlarge hj) (by decide)))
          norm_num [geo,inv] at gg ⊢
          linarith
      · split
        · rename_i heq
          subst a
          have no : d≠2 := by
            intro hh
            have h : b=121 := by omega
            subst b
            norm_num at hb
          have gg := hbgeo.trans (geo_decrease (by decide : 2≤487) (grow (dlarge no) (by decide)))
          norm_num [geo,inv] at gg ⊢
          linarith
        · split
          · rename_i heq
            subst a
            by_cases hj : d=2
            · have h : b=73 := by omega
              subst b
              norm_num [inv,w]
            · have gg := hbgeo.trans (geo_decrease (by decide : 2≤295) (grow (dlarge hj) (by decide)))
              norm_num [geo,inv] at gg ⊢
              linarith
          · split
            · rename_i heq
              subst a
              have no : d≠2 := by
                intro hh
                have h : b=145 := by omega
                subst b
                norm_num at hb
              have no' : d≠8 := by
                intro hh
                have h : b=583 := by omega
                subst b
                norm_num at hb
              have dd : 14≤d := by omega
              have gg := hbgeo.trans (geo_decrease (by decide : 2≤1021) (grow dd (by decide)))
              norm_num [geo,inv] at gg ⊢
              linarith
            · have ha' : (2:ℚ) ≤ a := by exact_mod_cast ha
              have hbb : 2*(a:ℚ) ≤ (b:ℚ)+1 := by exact_mod_cast hcore
              have hb' : (2:ℚ) ≤ b := by exact_mod_cast hb.two_le
              have g1 : geo b ≤ 1/((a:ℚ)-1) := by
                unfold geo
                apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
                linarith
              have g2 : inv a ≤ 1/((a:ℚ)-1) := by
                unfold inv
                apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
              calc
                inv a + w b ≤ 1/((a:ℚ)-1)+1/((a:ℚ)-1) := add_le_add g2 (hbgeo.trans g1)
                _ = geo a := by unfold geo; ring



end FreiMass

namespace FreiMass
open scoped BigOperators

def euler (S : Finset ℕ) : ℚ := ∏ p ∈ S, (p:ℚ)/(p-1)

theorem smooth_recip (B S : Finset ℕ) (hS : ∀ p∈S, p.Prime)
    (hB : ∀ b∈B, ∀ q, q.Prime → q∣b → q∈S) :
    ∑ b ∈ B, (1:ℚ)/b ≤ euler S := by
  classical
  let f (n : ℕ) := (1:ℝ)/n
  have hf : f 1=1 := by norm_num [f]
  have hm {m n : ℕ} (_ : m.Coprime n) : f (m*n)=f m*f n := by simp [f,mul_comm]
  have gp {p : ℕ} (hp : p.Prime) :
      HasSum (fun n : ℕ => f (p^n)) ((p:ℝ)/(p-1)) := by
    have h : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    have h0 : 0 < (p:ℝ) := by linarith
    have hg := hasSum_geometric_of_lt_one (by positivity : 0≤(1:ℝ)/p)
      (by rw [div_lt_iff₀ h0]; linarith : (1:ℝ)/p<1)
    convert hg using 1
    · funext n
      simp [f]
    · field_simp [h0.ne',show (p:ℝ)-1 ≠ 0 by linarith]
  have ha := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum hf (@hm)
    (fun {p} hp => (gp hp).summable.norm) S
  have ht : (∑' b : Nat.factoredNumbers S, f b) =
      ∏ p ∈ S, (p:ℝ)/(p-1) := by
    rw [ha.2.tsum_eq]
    simp only [Finset.filter_true_of_mem hS]
    exact Finset.prod_congr rfl (fun p hp => (gp (hS p hp)).tsum_eq)
  let inc (b : B) : Nat.factoredNumbers S := ⟨b.val,Nat.mem_factoredNumbers'.mpr (hB _ b.property)⟩
  have inj : Function.Injective inc := fun _ _ h => Subtype.ext (congrArg (fun t : Nat.factoredNumbers S => (t:ℕ)) h)
  have withTypes := ha.2.summable.sum_le_tsum (s := B.attach.image inc)
    (fun (b : Nat.factoredNumbers S) _ => by dsimp [f]; positivity)
  rw [Finset.sum_image (fun _ _ _ _ h => inj h),ht] at withTypes
  change ∑ b ∈ B.attach, f b.val ≤ _ at withTypes
  rw [Finset.sum_attach] at withTypes
  unfold euler
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  exact withTypes

theorem nonunit_recip (B S : Finset ℕ) (hS : ∀ p∈S, p.Prime)
    (hB : ∀ b∈B, ∀ q, q.Prime → q∣b → q∈S) (h1 : 1 ∉ B) :
    ∑ b ∈ B, (1:ℚ)/b ≤ euler S - 1 := by
  have h := smooth_recip (insert 1 B) S hS (by
    intro b hb q hq hd
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hq.not_dvd_one hd).elim
    · exact hB b hb q hq hd)
  rw [Finset.sum_insert h1] at h
  simp only [Nat.cast_one,div_one] at h
  linarith

end FreiMass

namespace FreiMass
open scoped BigOperators

private theorem geometric (T : Finset ℕ) (f : ℕ → ℕ) (c : ℚ) (hc : 0≤c)
    (h : ∀ q∈T, ∃ i, f i=q ∧ w q ≤ c*(1/4)^i) :
    ∑ q∈T, w q ≤ c*(4/3) := by
  classical
  choose! k hk using h
  let N := T.sup k + 1
  have inj : Set.InjOn k (T : Set ℕ) := fun x hx y hy he =>
    (hk x hx).1.symm.trans ((congrArg f he).trans (hk y hy).1)
  have sub : T.image k ⊆ Finset.range N := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hq))
  calc
    _ ≤ ∑ q∈T, c*(1/4:ℚ)^(k q) := Finset.sum_le_sum fun q hq => (hk q hq).2
    _ = ∑ i∈T.image k, c*(1/4:ℚ)^i := by rw [Finset.sum_image inj]
    _ ≤ ∑ i∈Finset.range N, c*(1/4:ℚ)^i :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hc
      have hg := geom_sum_mul_neg (1/4:ℚ) N
      have hn : 0≤(1/4:ℚ)^N := by positivity
      linarith

def oddpart (q : ℕ) := ordCompl[2] (q+1)

private theorem powers {q : ℕ} (hp : q.Prime) (hr : q%3=1) :
    ∃ a : ℕ, 0<a ∧ q+1=2^a * oddpart q := by
  refine ⟨(q+1).factorization 2,?_,(Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm⟩
  apply Nat.prime_two.factorization_pos_of_dvd (by omega)
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨k+1,by omega⟩

private theorem envelope {q b i : ℕ} (hp : q.Prime) (hb : 2<b) (h : b*4^i ≤ q+1) :
    w q ≤ (2/((b:ℚ)-2))*(1/4)^i := by
  have Q := (weight_basic hp.two_le).2
  apply Q.trans
  have B : (2:ℚ)<b := by exact_mod_cast (show 2<b by omega)
  have H : (b:ℚ)*4^i ≤ q+1 := by exact_mod_cast h
  have P : (1:ℚ)≤4^i := one_le_pow₀ (by norm_num)
  have q' : (2:ℚ)≤q := by exact_mod_cast hp.two_le
  rw [one_div_pow, mul_one_div, div_div]
  unfold geo
  rw [div_le_div_iff₀ (by linarith) (by exact mul_pos (by linarith) (by positivity))]
  nlinarith

theorem mixed_fiber (T : Finset ℕ) {b : ℕ} (hb : 5≤b)
    (ht : ∀ q∈T, q.Prime ∧ q%3=1 ∧ oddpart q=b) :
    ∑ q∈T,w q ≤ (5/3)*(1/b) - (if b%3=2 then (5/6:ℚ)*(1/b) else 0) := by
  let code (i : ℕ) := if (2*b*4^i)%3=2 then 2*b*4^i-1 else 4*b*4^i-1
  have h := geometric T code ((if b%3=2 then (5/8:ℚ) else 5/4)/b) (by split <;> positivity) (by
    intro q hq
    obtain ⟨hp,hr,hbq⟩ := ht q hq
    obtain ⟨a,ha,he⟩ := powers hp hr
    rw [hbq] at he
    let i := (a-1)/2
    have hcase : a=1+2*i ∨ a=2+2*i := by dsimp [i]; omega
    have sq : q+1=2*b*4^i ∨ q+1=4*b*4^i := by
      rcases hcase with H|H <;> rw [H,pow_add,pow_mul] at he
      · left; rw [he]; ring
      · right; rw [he]; ring
    have H : 2*b*4^i≤q+1 := by
      rcases sq with h|h
      · exact h.ge
      · rw [h]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right b (by decide : 2≤4))
    refine ⟨i,?_,?_⟩
    · rcases sq with h|h
      · have hm : (2*b*4^i)%3=2 := by rw [← h]; omega
        unfold code
        rw [if_pos hm,←h]; omega
      · have hm : (2*b*4^i)%3≠2 := by
          have eq : 4*b*4^i=2*(2*b*4^i) := by ring
          rw [eq] at h
          omega
        unfold code
        rw [if_neg hm,←h]; omega
    · by_cases h5 : b%3=2
      · rw [if_pos h5]
        have bm : (2*b)%3=1 := by rw [Nat.mul_mod,h5]
        have hm : (2*b*4^i)%3=1 := by
          rw [Nat.mul_mod,bm,Nat.pow_mod]
          norm_num
        have eq := sq.resolve_left (by intro hh; rw [←hh] at hm; omega)
        have e := envelope hp (show 2<4*b by omega) eq.ge
        have b' : (5:ℚ)≤b := by exact_mod_cast hb
        apply e.trans (mul_le_mul_of_nonneg_right _ (by positivity))
        push_cast
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      · rw [if_neg h5]
        have cap := envelope hp (show 2<2*b by omega) H
        have b' : (5:ℚ)≤b := by exact_mod_cast hb
        apply cap.trans (mul_le_mul_of_nonneg_right _ (by positivity))
        push_cast
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith)
  by_cases h5 : b%3=2
  · simp only [if_pos h5] at h ⊢
    convert h using 1; ring
  · simp only [if_neg h5,sub_zero] at h ⊢
    convert h using 1; ring

end FreiMass
namespace FreiMass
open scoped BigOperators

theorem product_exponential (T : Finset ℕ) (v : ℕ → ℚ) (D : ℚ)
    (hv : ∀p∈T,0≤v p) (hd : D<128) (hs : ∑p∈T,v p ≤ D) :
    ∏ p∈T,(1+v p) ≤ ((1-D/128)⁻¹)^128 := by
  have hd' : (D:ℝ)<128 := by exact_mod_cast hd
  have hs' : ∑ p∈T, (v p:ℝ) ≤ (D:ℝ) := by exact_mod_cast hs
  have h := Finset.prod_le_prod (s := T)
    (f := fun p => 1+(v p:ℝ)) (g := fun p => Real.exp (v p))
    (fun p hp => by
      have h0 : (0:ℝ)≤v p := by exact_mod_cast hv p hp
      linarith)
    (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (v p:ℝ))
  rw [← Real.exp_sum] at h
  have hE := Real.add_one_le_exp (-((D:ℝ)/128))
  rw [Real.exp_neg] at hE
  have z : 0< -((D:ℝ)/128)+1 := by linarith
  rw [le_inv_comm₀ z (Real.exp_pos _)] at hE
  have upper : Real.exp (D:ℝ) ≤ ((1-(D:ℝ)/128)⁻¹)^128 := calc
    _ = Real.exp ((128:ℕ)*((D:ℝ)/128)) := by congr 1; push_cast; ring
    _ = _ := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by simpa [sub_eq_add_neg,add_comm] using hE) _
  exact_mod_cast h.trans ((Real.exp_le_exp.mpr hs').trans upper)

end FreiMass

namespace FreiMass
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1

theorem saturation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1+(1:ℚ)/(p^n.factorization p)))=2 := by
  have hp := prod_eq_two_mul hn
  have hn0 := hn.2.ne'
  have hd := Nat.prod_primeFactors_pow_factorization hn0
  have hprod : ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p) = 2*n := by exact_mod_cast hp
  have hden : (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) = n := by exact_mod_cast hd.symm
  have nonzero (p : ℕ) (h : p∈n.primeFactors) : (p:ℚ)^n.factorization p ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero)
  calc
    _ = ∏ p ∈ n.primeFactors, ((1+(p:ℚ)^n.factorization p)/((p:ℚ)^n.factorization p)) := by
      apply Finset.prod_congr rfl
      intro p h
      field_simp [nonzero p h]
      ring
    _ = _ := by
      rw [Finset.prod_div_distrib,hprod,hden]
      field_simp [show (n:ℚ) ≠ 0 by exact_mod_cast hn0]

theorem shift_sources {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (P S : Finset ℕ) (hP : ∀ p, p∈P ↔ p∈n.primeFactors ∧ p≠2 ∧ p∉S)
    (h1 : ∀ p∈P, n.factorization p=1) :
    (∀ q∈P, ∀ t, t.Prime → t≠2 → t∣q+1 → t∈S ∨ t∈P) ∧
    (∀ t∈P, ∀ x∈P, ∀ y∈P, t∣x+1 → t∣y+1 → x=y) := by
  let F (p : ℕ) := 1+p^n.factorization p
  have bal : ∏ p ∈ n.primeFactors, F p = 2*n := prod_eq_two_mul hn
  have f (p : ℕ) (h : p∈P) : F p=p+1 := by simp [F,h1 p h,Nat.add_comm]
  constructor
  · intro q hq t htp ht2 htd
    by_cases ht : t∈S
    · exact Or.inl ht
    apply Or.inr <| (hP t).2 ⟨?_,ht2,ht⟩
    have dv := Finset.dvd_prod_of_mem F ((hP q).1 hq).1
    rw [bal,f q hq] at dv
    have htn := (htp.dvd_mul.mp (htd.trans dv)).resolve_left (by
      intro hh
      have := Nat.le_of_dvd (by decide : 0<2) hh
      have := htp.two_le
      omega)
    exact Nat.mem_primeFactors.mpr ⟨htp,htn,hn.2.ne'⟩
  · intro t ht x hx y hy htx hty
    by_contra hxy
    have sub : ({x,y} : Finset ℕ) ⊆ n.primeFactors := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ((hP _).1 hx).1
      · exact ((hP _).1 hy).1
    have dv := Finset.prod_dvd_prod_of_subset _ _ F sub
    rw [bal,Finset.prod_pair hxy,f x hx,f y hy] at dv
    have dsq : t^2 ∣ 2*n := (show t^2 ∣ (x+1)*(y+1) by
      simpa only [pow_two] using Nat.mul_dvd_mul htx hty).trans dv
    have htp := Nat.prime_of_mem_primeFactors ((hP t).1 ht).1
    have cop : t.Coprime 2 := (Nat.coprime_primes htp Nat.prime_two).mpr ((hP t).1 ht).2.1
    have hd : t^2 ∣ n := (cop.pow_left 2).dvd_of_dvd_mul_left dsq
    have hg := (htp.pow_dvd_iff_le_factorization hn.2.ne').mp hd
    have := h1 t ht
    omega

end FreiMass


/- Two steps of the simple-prime path. Every allowable cofactor is 2 modulo 6.
The cofactors 2 and 8 are tested explicitly and all cofactors from 14 onward
share a geometric upper bound. Repeated primes cannot be simple successors. -/

namespace FreiMass

def pathDivs : Finset ℕ := {5,7,11,13,17,19,23,29,31}
def allowed (C : Finset ℕ) (p : ℕ) : Prop :=
  p ∉ C ∧ ∀ d∈pathDivs, 2≤d → d<p → ¬ d∣p
instance (C : Finset ℕ) (p : ℕ) : Decidable (allowed C p) := by
  unfold allowed
  infer_instance

def child (C : Finset ℕ) (f : ℕ → ℚ) (p : ℕ) : ℚ := if allowed C p then f p else 0
def improve (C : Finset ℕ) (f : ℕ → ℚ) (p : ℕ) : ℚ :=
  min (w p) (inv p + max (geo (14*p-1)) (max (child C f (2*p-1)) (child C f (8*p-1))))
def iter (C : Finset ℕ) : ℕ → ℕ → ℚ
  | 0 => w
  | n+1 => improve C (iter C n)

private theorem child_mono {C S : Finset ℕ} (h : C⊆S) {f g : ℕ→ℚ}
    (hg : ∀p, 2 ≤ p → 0 ≤ g p) (hle : ∀p, 2 ≤ p → f p ≤ g p) (p : ℕ) (hp : 2 ≤ p) :
    child S f p ≤ child C g p := by
  unfold child
  split_ifs with a b b
  · exact hle p hp
  · exact (b ⟨fun hm => a.1 (h hm),a.2⟩).elim
  · exact hg p hp
  · rfl

private theorem iter_basic (C : Finset ℕ) (n p : ℕ) (hp : 2≤p) :
    inv p ≤ iter C n p ∧ iter C n p ≤ w p := by
  cases n with
  | zero => exact ⟨(weight_basic hp).1,le_rfl⟩
  | succ n =>
    unfold iter improve
    refine ⟨le_min (weight_basic hp).1 (le_add_of_nonneg_right ?_),min_le_left ..⟩
    apply le_trans _ (le_max_left _ _)
    have hx : (2:ℚ) ≤ (14*p-1:ℕ) := by exact_mod_cast (by omega : 2≤14*p-1)
    exact div_nonneg (by norm_num) (by linarith)

private theorem iter_nonneg (C : Finset ℕ) (n p : ℕ) (hp : 2≤p) : 0 ≤ iter C n p :=
  (by unfold inv; positivity : 0 ≤ inv p).trans (iter_basic C n p hp).1

private theorem improve_mono {C S : Finset ℕ} (h : C⊆S) {f g : ℕ→ℚ}
    (hg : ∀p, 2≤p → 0≤g p) (hle : ∀p, 2≤p → f p≤g p) (p : ℕ) (hp : 2≤p) :
    improve S f p ≤ improve C g p := by
  unfold improve
  gcongr
  · exact child_mono h hg hle _ (by omega)
  · exact child_mono h hg hle _ (by omega)

private theorem iter_anti (C : Finset ℕ) (n p : ℕ) (hp : 2≤p) :
    iter C (n+1) p ≤ iter C n p := by
  induction n generalizing p with
  | zero => exact (iter_basic C 1 p hp).2
  | succ n ih => exact improve_mono (Finset.Subset.refl C) (iter_nonneg C n) ih p hp

private theorem iter_sub {C S : Finset ℕ} (h : C⊆S) (n p : ℕ) (hp : 2≤p) :
    iter S n p ≤ iter C n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact improve_mono h (iter_nonneg C n) ih p hp

def sixWeight (C : Finset ℕ) (p : ℕ) : ℚ := if 2≤p then iter C 2 p else w p
theorem six_le (C : Finset ℕ) (p : ℕ) : sixWeight C p ≤ w p := by
  unfold sixWeight
  split_ifs with h
  · exact (iter_basic C 2 p h).2
  · rfl
theorem six_inv (C : Finset ℕ) {p : ℕ} (hp : 2≤p) : inv p ≤ sixWeight C p := by
  exact (by simpa [sixWeight,hp] using (iter_basic C 2 p hp).1)
theorem six_mono {C S : Finset ℕ} (h : C⊆S) (p : ℕ) : sixWeight S p ≤ sixWeight C p := by
  unfold sixWeight
  split_ifs with hp
  · exact iter_sub h 2 p hp
  · rfl

theorem six_edge (S : Finset ℕ) {a b d : ℕ} (ha : 2≤a) (hb : b.Prime)
    (hs : b∉S) (hd : d%6=2) (he : d*a=b+1) :
    inv a + sixWeight S b ≤ sixWeight S a := by
  have hbp := hb.two_le
  have hallowed : allowed S b := ⟨hs, fun r _ => (Nat.prime_def_lt'.mp hb).2 r⟩
  rw [sixWeight,if_pos hbp,sixWeight,if_pos ha]
  change _ ≤ min (w a) _
  refine le_min ((add_le_add_right (iter_basic S 2 b hbp).2 _).trans (weight_edge ha hb hd he)) ?_
  apply add_le_add_right
  have hbnd := iter_anti S 1 b hbp
  by_cases e2 : d=2
  · have eq : 2*a-1=b := by subst d; omega
    simp only [eq,child,if_pos hallowed]
    exact hbnd.trans ((le_max_left _ _).trans (le_max_right _ _))
  by_cases e8 : d=8
  · have eq : 8*a-1=b := by subst d; omega
    simp only [eq,child,if_pos hallowed]
    exact hbnd.trans ((le_max_right _ _).trans (le_max_right _ _))
  have h14 : 14≤d := by omega
  have hab : 14*a-1≤b := by have := (Nat.mul_le_mul_right a h14).trans he.le; omega
  have hlo : (2:ℚ) ≤ (14*a-1:ℕ) := by exact_mod_cast (by omega : 2≤14*a-1)
  have hhi : ((14*a-1:ℕ):ℚ) ≤ b := by exact_mod_cast hab
  refine ((iter_basic S 2 b hbp).2.trans (weight_basic hbp).2).trans (le_trans ?_ (le_max_left _ _))
  unfold geo
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

end FreiMass

namespace FreiMass
open Finset
def firstShift (b : ℕ) := (if b%3=2 then 4 else 2)*b
/-- A prime passes every fixed finite trial-divisor check. The listed divisors
suffice for the composites removed by the numerical intervals below. -/
def trialDivisors : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,89,97,101,137,277,331}

def lowRoots (b : ℕ) (C : Finset ℕ) : Finset ℕ :=
  ((Finset.range 3).image (fun i => firstShift b*4^i-1)).filter
    (fun q => 2≤q ∧ (∀d∈trialDivisors,2≤d → d<q → ¬d∣q) ∧ q∉C)
def fiberCap (b : ℕ) (C : Finset ℕ) : ℚ :=
  (∑ q∈lowRoots b C, sixWeight C q) + (2/((64*(firstShift b):ℕ)- (2:ℚ)))*(4/3)
def discount (b : ℕ) (C : Finset ℕ) : ℚ := max 0 ((5/3:ℚ)*(1/b)-fiberCap b C)

private theorem root_form {q b : ℕ} (pr : q.Prime) (hr : q%3=1) (part : oddpart q=b) :
    ∃ i : ℕ, q+1=firstShift b*4^i := by
  obtain ⟨a,ha,he⟩ := powers pr hr
  rw [part] at he
  let i := (a-1)/2
  refine ⟨i,?_⟩
  have hcase : a=1+2*i ∨ a=2+2*i := by dsimp [i]; omega
  have four : 4^i%3=1 := by rw [Nat.pow_mod]; norm_num
  rcases hcase with h|h
  · have eq : q+1=2*b*4^i := by rw [he,h,pow_add,pow_mul]; ring
    have m := congrArg (fun x : ℕ => x%3) eq
    change (q+1)%3=(2*b*4^i)%3 at m
    rw [Nat.mul_mod, four, mul_one, Nat.mod_mod, Nat.mul_mod] at m
    have nb : b%3≠2 := by intro e; rw [e] at m; omega
    simpa only [firstShift,if_neg nb] using eq
  · have eq : q+1=4*b*4^i := by rw [he,h,pow_add,pow_mul]; ring
    have m := congrArg (fun x : ℕ => x%3) eq
    change (q+1)%3=(4*b*4^i)%3 at m
    rw [Nat.mul_mod,four,mul_one,Nat.mod_mod,Nat.mul_mod] at m
    have hb : b%3=2 := by norm_num at m; omega
    simpa only [firstShift,if_pos hb] using eq

theorem refined_fiber (T C : Finset ℕ) {b : ℕ} (hb : 5≤b)
    (ht : ∀ q∈T, q.Prime ∧ q%3=1 ∧ oddpart q=b ∧ q∉C) :
    ∑q∈T,sixWeight C q ≤ (5/3:ℚ)*(1/b)-discount b C := by
  classical
  have gen := mixed_fiber T hb (fun q h => ⟨(ht q h).1,(ht q h).2.1,(ht q h).2.2.1⟩)
  have basic : ∑q∈T,w q ≤ (5/3:ℚ)*(1/b) := by split at gen <;> exact gen.trans (sub_le_self _ (by positivity))
  have high : ∑q∈T \ lowRoots b C,w q ≤ (2/((64*(firstShift b):ℕ)-(2:ℚ)))*(4/3) := by
    have lower : 2<64*firstShift b := by unfold firstShift; split <;> omega
    apply geometric _ (fun j => 64*firstShift b*4^j-1) _ (by
      have : (2:ℚ)<(64*firstShift b:ℕ) := by exact_mod_cast lower
      positivity)
    intro q hq
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨pr,hr,part,abs⟩ := ht q h1
    obtain ⟨i,hi⟩ := root_form pr hr part
    have big : 3 ≤ i := by
      by_contra! sm
      apply h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr sm,by omega⟩,pr.two_le,fun d _ => (Nat.prime_def_lt'.mp pr).2 d,abs⟩
    have eq : q+1=64*firstShift b*4^(i-3) := by
      conv_lhs => rw [hi,show i=3+(i-3) by omega,pow_add]
      ring
    exact ⟨i-3,by omega,envelope pr lower eq.ge⟩
  have sub : ∑q∈T ∩ lowRoots b C,sixWeight C q ≤ ∑q∈lowRoots b C,sixWeight C q := by
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    intro q h _
    have two := (Finset.mem_filter.mp h).2.1
    have h := six_inv C two
    exact (by unfold inv; positivity : 0≤ inv q).trans h
  have mono (Q : Finset ℕ) : ∑q∈Q,sixWeight C q ≤ ∑q∈Q,w q :=
    Finset.sum_le_sum (fun q _=>six_le C q)
  have basic' := (mono T).trans basic
  have high' := (mono (T \ lowRoots b C)).trans high
  have both := Finset.sum_inter_add_sum_sdiff T (lowRoots b C) (sixWeight C)
  unfold discount fiberCap
  rcases le_total (5/3*(1/(b:ℚ))-((∑q∈lowRoots b C,sixWeight C q)+(2/((64*firstShift b:ℕ)-(2:ℚ)))*(4/3))) 0 with h|h
  · rw [max_eq_left h]; linarith
  · rw [max_eq_right h]; linarith
set_option maxRecDepth 4096 in
theorem deep_pure_tail (T : Finset ℕ)
    (ht : ∀ q∈T, q.Prime ∧ q%3=1 ∧ oddpart q=1 ∧ q≠7 ∧ q≠31 ∧ q≠127) :
    ∑ q∈T,w q ≤ 8/24570 := by
  have h := geometric T (fun i=>8192*4^i-1) (2/8190) (by norm_num) (by
    intro q hq
    obtain ⟨hp,hr,hb,h7,h31,h127⟩ := ht q hq
    obtain ⟨a,ha,he⟩ := powers hp hr
    rw [hb,mul_one] at he
    have hpar : a%2=1 := by
      by_contra! hh
      have hh' : a=2*(a/2) := by omega
      have hm := congrArg (fun v : ℕ => v%3) he
      change (q+1)%3=2^a%3 at hm
      rw [hh',pow_mul,Nat.pow_mod] at hm
      norm_num at hm
      omega
    have hmin : 13≤a := by
      have hp2 := hp.two_le
      have n511 : q≠511 := by rintro rfl; exact (by norm_num : ¬Nat.Prime 511) hp
      have n2047 : q≠2047 := by rintro rfl; exact (by norm_num : ¬Nat.Prime 2047) hp
      by_contra! h
      interval_cases a <;> norm_num at he ha hpar <;> omega
    let i := (a-13)/2
    have hi : a=13+2*i := by dsimp [i]; omega
    have sq : q+1=8192*4^i := by rw [he,hi,pow_add,pow_mul]; norm_num
    refine ⟨i,by simp [←sq],?_⟩
    convert envelope hp (show 2<8192 by decide) sq.ge using 1
    norm_num)
  linarith

end FreiMass

namespace FreiMass
open Finset

def pureCap (C : Finset ℕ) : ℚ :=
  (if 7∈C then 0 else sixWeight C 7)+(if 31∈C then 0 else sixWeight C 31)+sixWeight C 127+8/24570

theorem six_root_cap (R A C F : Finset ℕ)
    (hr : ∀q∈R,q.Prime ∧ q%3=1 ∧ q∉C) (ha : ∀p∈A,p.Prime ∧ 5≤p)
    (supp : ∀q∈R,∀p,p.Prime → p∣oddpart q → p∈A)
    (hF : ∀b∈F, 5≤b ∧ b.primeFactors⊆A) :
    ∑q∈R,sixWeight C q ≤ pureCap C+(5/3)*(euler A-1)-∑b∈F,discount b C := by
  classical
  let V := R.filter (fun q => oddpart q=1)
  let U := R.filter (fun q => oddpart q≠1)
  let B := U.image oddpart ∪ F
  have large (b : ℕ) (hb : b∈B) : 5≤b := by
    rcases Finset.mem_union.mp hb with h|h
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hq
      have dv := Nat.minFac_dvd (oddpart q)
      exact (ha _ (supp q hm _ (Nat.minFac_prime hn) dv)).2.trans
        (Nat.le_of_dvd (Nat.ordCompl_pos 2 (Nat.succ_ne_zero q)) dv)
    · exact (hF b h).1
  have total := nonunit_recip B A (fun p hp => (ha p hp).1) (by
    intro b hb p hp hd
    rcases Finset.mem_union.mp hb with h|h
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact supp q (Finset.mem_filter.mp hq).1 p hp hd
    · exact (hF b h).2 (Nat.mem_primeFactors.mpr ⟨hp,hd,by have := (hF b h).1; omega⟩)) (by
    intro h; have := large 1 h; omega)
  have mixed : ∑q∈U,sixWeight C q ≤ (5/3)*(euler A-1)-∑b∈F,discount b C := calc
    _ = ∑b∈B, ∑q∈U.filter (fun q=>oddpart q=b),sixWeight C q :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hh => Finset.mem_union_left _ (Finset.mem_image_of_mem oddpart hh)) (sixWeight C)).symm
    _ ≤ ∑b∈B, ((5/3:ℚ)*(1/b)-discount b C) := by
      apply Finset.sum_le_sum
      intro b hb
      apply refined_fiber _ _ (large b hb)
      intro q hq
      obtain ⟨h,part⟩ := Finset.mem_filter.mp hq
      obtain ⟨pr,hr',abs⟩ := hr q (Finset.mem_filter.mp h).1
      exact ⟨pr,hr',part,abs⟩
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib,←Finset.mul_sum]
      have bigger := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun b=>discount b C)
        (show F⊆B from Finset.subset_union_right) (by intro b _ _; exact le_max_left _ _)
      linarith
  have tail := deep_pure_tail (((V.erase 7).erase 31).erase 127) (by
    intro q hq
    obtain ⟨h127,hm⟩ := Finset.mem_erase.mp hq
    obtain ⟨h31,hm⟩ := Finset.mem_erase.mp hm
    obtain ⟨h7,hm⟩ := Finset.mem_erase.mp hm
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hm
    exact ⟨(hr q hm).1,(hr q hm).2.1,he,h7,h31,h127⟩)
  have tail' := (Finset.sum_le_sum (s:=(((V.erase 7).erase 31).erase 127))
    (fun q _=>six_le C q)).trans tail
  have toss (T : Finset ℕ) (p : ℕ) (pr : p.Prime) (hh : ∀q∈T,q∉C) :
      ∑q∈T,sixWeight C q ≤ (if p∈C then 0 else sixWeight C p)+∑q∈T.erase p,sixWeight C q := by
    by_cases h : p∈T
    · rw [if_neg (hh p h),Finset.add_sum_erase _ _ h]
    · rw [Finset.erase_eq_of_notMem h]
      have nn := (by unfold inv; positivity : 0≤ inv p).trans (six_inv C pr.two_le)
      split <;> linarith
  have tv (q : ℕ) (hq : q∈V) := (hr q (Finset.mem_filter.mp hq).1).2.2
  have s7 := toss V 7 (by decide) tv
  have s31 := toss (V.erase 7) 31 (by decide) (fun q hq => tv q (Finset.mem_erase.mp hq).2)
  have s127 := toss ((V.erase 7).erase 31) 127 (by decide)
    (fun q hq=> tv q (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2)
  have w127 : 0≤ sixWeight C 127 := (by norm_num [inv] : 0≤ inv 127).trans (six_inv C (by decide))
  have cap127 : (if 127∈C then (0:ℚ) else sixWeight C 127) ≤ sixWeight C 127 := by split <;> linarith
  have split := Finset.sum_filter_add_sum_filter_not R (fun q=>oddpart q=1) (sixWeight C)
  change (∑q∈V,sixWeight C q)+(∑q∈U,sixWeight C q)=_ at split
  unfold pureCap
  linarith

theorem six_forest (P S : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p%3=1)
    (dis : ∀p∈P,p∉S)
    (hdiv : ∀ p∈P, ∀ q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈S ∨ q∈P)
    (hunique : ∀ r∈P, ∀ p∈P, ∀ q∈P, r∣p+1 → r∣q+1 → p=q) :
    ∃R⊆P, (∑p∈P,inv p) ≤ ∑q∈R,sixWeight S q ∧ ∀q∈R,∀p,p.Prime → p∣oddpart q → p∈S := by
  classical
  let g : ℕ → ℕ := fun p => if h : ∃ r∈P, r∣p+1 then Classical.choose h else 0
  have gs (p : ℕ) (h : ∃ r∈P, r∣p+1) : g p∈P ∧ g p∣p+1 := by
    simpa only [g,dif_pos h] using Classical.choose_spec h
  have gd (p : ℕ) (hg : g p∈P) : g p∣p+1 := by
    by_cases h : ∃ r∈P, r∣p+1
    · exact (gs p h).2
    · have h0 : 0∈P := by simpa [g,h] using hg
      exact (Nat.not_prime_zero (hP 0 h0).1).elim
  have pp (p : ℕ) (hp : p∈P) : p≠2 := by
    have := (hP p hp).2
    omega
  have step : (∑ p ∈ P, inv p) ≤ ∑ p ∈ P.filter (fun p => g p ∉ P), sixWeight S p := by
    apply root_bound P g inv (sixWeight S)
    · intro p hp q hq hgp he
      exact hunique (g p) hgp p hp q hq (gd p hgp) (he.symm ▸ gd q (he ▸ hgp))
    · intro p hp
      exact six_inv S (hP p hp).1.two_le
    · intro p hp hgp
      obtain ⟨d,hd⟩ := gd p hgp
      have hpr := (hP p hp).1
      have hgr := (hP (g p) hgp).1
      have hm : p%3=1 := (hP p hp).2
      have hgm : (g p)%3=1 := (hP (g p) hgp).2
      have h2p := Nat.odd_iff.mp (hpr.odd_of_ne_two (pp p hp))
      have h2g := Nat.odd_iff.mp (hgr.odd_of_ne_two (pp (g p) hgp))
      have m2 := congrArg (fun n : ℕ => n%2) hd
      have m3 := congrArg (fun n : ℕ => n%3) hd
      change (p+1)%2 = (g p*d)%2 at m2
      change (p+1)%3 = (g p*d)%3 at m3
      rw [Nat.mul_mod,h2g,one_mul,Nat.mod_mod] at m2
      rw [Nat.mul_mod,hgm,one_mul,Nat.mod_mod] at m3
      have h6 : d%6=2 := by omega
      apply six_edge S hgr.two_le hpr (dis p hp) h6
      exact (Nat.mul_comm d (g p)).trans hd.symm
  refine ⟨_,Finset.filter_subset _ _,step,?_⟩
  intro q hq p hp hd
  obtain ⟨hm,hout⟩ := Finset.mem_filter.mp hq
  have hn : p≠2 := by
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q) hd
  have dv := hd.trans (Nat.ordCompl_dvd (q+1) 2)
  exact (hdiv q hm p hp hn dv).resolve_right fun h => hout (gs q ⟨p,h,dv⟩).1


end FreiMass

namespace FreiMass
open Finset

def repeatCost (p : ℕ) : ℚ := (1:ℚ)/(p:ℚ)^2

theorem six_evidence (n : ℕ) (S : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬3∣n) (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ha : 20≤padicValNat 2 n) :
    ∃ (R : Finset ℕ), (∀q∈R,q.Prime ∧ q%3=1 ∧ q∉S) ∧
    (∀q∈R,∀p,p.Prime → p∣oddpart q → p∈S) ∧
    69/100 < (∑q∈R,sixWeight S q)+∑p∈S,repeatCost p := by
  classical
  have large (p : ℕ) (hp : p∈S) : p.Prime ∧ 5≤p := by
    obtain ⟨pr,ne,hd⟩ := (hS p).1 hp
    have hne : p≠3 := by rintro rfl; exact h3 ((dvd_pow_self 3 (by decide : 2≠0)).trans hd)
    refine ⟨pr,?_⟩
    by_contra! hh; interval_cases p <;> norm_num at *
  have branch := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_none hn hS h3
  let O := n.primeFactors.erase 2
  let P := O \ S
  let v (p : ℕ) := (1:ℚ)/((p:ℚ)^n.factorization p)
  have subS : S ⊆ O := by
    intro p hp
    obtain ⟨pr,ne,sq⟩ := (hS p).1 hp
    exact Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans sq,hn.2.ne'⟩⟩
  have pos (p : ℕ) (hp : p∈n.primeFactors) : 0<n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hP (p : ℕ) : p∈P ↔ p∈n.primeFactors ∧ p≠2 ∧ p∉S := by
    simp [P,O, and_left_comm, and_assoc, and_comm]
  have one (p : ℕ) (hp : p∈P) : n.factorization p=1 := by
    obtain ⟨hm,hs⟩ := Finset.mem_sdiff.mp hp
    have := pos p (Finset.mem_erase.mp hm).2
    have pr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hm).2
    have h : ¬2≤n.factorization p := fun he => hs ((hS p).2
      ⟨pr,(Finset.mem_erase.mp hm).1,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr he⟩)
    omega
  have good (p : ℕ) (hp : p∈P) : p.Prime ∧ p%3=1 := by
    obtain ⟨hm',hne,_⟩ := (hP p).1 hp
    exact ⟨Nat.prime_of_mem_primeFactors hm',branch.2.2.1 p hm' hne (one p hp)⟩
  obtain ⟨divs,unique⟩ := shift_sources hn P S hP one
  obtain ⟨R,subR,hpaths,hdivs⟩ := six_forest P S good (fun p hp=>((hP p).1 hp).2.2) divs unique
  refine ⟨R,(fun q hq=>⟨(good q (subR hq)).1,(good q (subR hq)).2,((hP q).1 (subR hq)).2.2⟩),hdivs,?_⟩
  have sumS : ∑p∈S,v p ≤ ∑p∈S,repeatCost p := by
    apply Finset.sum_le_sum
    intro p hp
    have pow2 := (((hS p).1 hp).1.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS p).1 hp).2.2
    have lo : (5:ℚ)≤p := by exact_mod_cast (large p hp).2
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by linarith : (1:ℚ)≤p) pow2)
  have split := Finset.sum_sdiff subS (f:=v)
  change (∑p∈P,v p)+(∑p∈S,v p)=∑p∈O,v p at split
  have simple' : (∑p∈P,v p) = ∑p∈P,(1:ℚ)/p := Finset.sum_congr rfl (fun p hp => by simp [v,one p hp])
  have mass : ∑p∈O,v p ≤ (∑q∈R,sixWeight S q)+∑p∈S,repeatCost p := by
    rw [simple'] at split
    change (∑p∈P,(1:ℚ)/p) ≤ ∑q∈R,sixWeight S q at hpaths
    linarith
  have ha' : 20 ≤ n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; omega
  have h2 : 2∈n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have eq := saturation hn
  change (∏p∈n.primeFactors, (1+v p))=2 at eq
  rw [← Finset.mul_prod_erase _ _ h2] at eq
  change (1+v 2)*(∏p∈O,(1+v p))=2 at eq
  have d2 : (2:ℚ)^20 ≤ (2:ℚ)^n.factorization 2 := pow_le_pow_right₀ (by norm_num) (by omega)
  have top : 1+v 2 ≤ 1+1/(2:ℚ)^20 := by
    apply add_le_add_right
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) d2
  have impossible (D : ℚ) (hd : D<128) (hd' : ∑p∈O,v p ≤ D)
      (hh : (1+1/(2:ℚ)^20)*((1-D/128)⁻¹)^128 < 2) : False := by
    have h := product_exponential O v D (fun _ _ => by dsimp [v]; positivity) hd hd'
    have b := mul_le_mul top h (Finset.prod_nonneg (fun _ _ => by dsimp [v]; positivity)) (by norm_num)
    rw [eq] at b
    exact (not_lt_of_ge b) hh
  by_contra! small
  exact impossible (69/100) (by norm_num) (mass.trans small) (by norm_num)


end FreiMass

namespace FreiMass
open Finset

def numericCap (C F : Finset ℕ) (t k : ℕ) : ℚ :=
  pureCap C+(5/3)*(euler (C)*((t:ℚ)/(t-1))^k-1)
  - (∑b∈F,discount b C)+(∑p∈C,repeatCost p)+(k:ℚ)/(t:ℚ)^2

structure BoxData (S : Finset ℕ) (limit : ℕ) : Prop where
  large : ∀p∈S,p.Prime ∧ 5≤p
  card : S.card=limit
  evidence : ∃R : Finset ℕ, (∀q∈R,q.Prime ∧ q%3=1 ∧ q∉S) ∧
    (∀q∈R,∀p,p.Prime → p∣oddpart q → p∈S) ∧
    69/100 < (∑q∈R,sixWeight S q)+∑p∈S,repeatCost p

theorem six_box {S C F : Finset ℕ} {limit : ℕ} {t k low : ℕ}
    (h : BoxData S limit) (sz : C.card+k=limit) (ht : 2≤t)
    (smooth : ∀b∈F,5≤b ∧ b.primeFactors⊆C)
    (num : numericCap C F t k ≤ 69/100) (sub : C⊆S)
    (lower : ∀r∈S \ C,low≤r) :
    ∃p : ℕ, p<t ∧ low≤p ∧ p.Prime ∧ p∉C ∧ insert p C⊆S ∧
      ∀r∈S \ insert p C,p+1≤r := by
  classical
  let T := S \ C
  have tk : T.card=k := by rw [Finset.card_sdiff_of_subset sub,h.card]; omega
  have ac : C ⊆ S := sub
  have haveSmall : ∃p∈T,p<t := by
    by_contra! tall
    obtain ⟨R,hr,hs,mass⟩ := h.evidence
    have upper := six_root_cap R (S) C F (fun q hq=>⟨(hr q hq).1,(hr q hq).2.1,fun hc=>(hr q hq).2.2 (sub hc)⟩)
      h.large hs
      (fun b hb=>⟨(smooth b hb).1,Finset.Subset.trans (smooth b hb).2 ac⟩)
    have mono := Finset.sum_le_sum (s:=R) (fun q _=>six_mono sub q)
    have upper' := mono.trans upper
    have diff : S \ C = T := rfl
    have prod := Finset.prod_sdiff ac (f:=fun p : ℕ => (p:ℚ)/(p-1))
    rw [diff] at prod
    change euler T*euler (C)=euler (S) at prod
    have t' : (2:ℚ)≤t := by exact_mod_cast ht
    have tailE : euler T ≤ ((t:ℚ)/(t-1))^k := by
      rw [←tk]
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod
      · intro p hp
        have p' : (2:ℚ)≤p := by exact_mod_cast (ht.trans (tall p hp))
        exact div_nonneg (by positivity) (by linarith)
      · intro p hp
        have p' : (t:ℚ)≤p := by exact_mod_cast tall p hp
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
    have posE : 0≤euler (C) := by
      apply Finset.prod_nonneg
      intro p hp
      have hh := ac hp
      have ps : p∈S := hh
      have p' : (5:ℚ)≤p := by exact_mod_cast (h.large p ps).2
      exact div_nonneg (by positivity) (by linarith)
    have product := mul_le_mul_of_nonneg_left tailE posE
    rw [mul_comm _ (euler (C))] at prod
    have repeatSplit := Finset.sum_sdiff sub (f:=repeatCost)
    have repeats : ∑p∈T,repeatCost p ≤ (k:ℚ)/(t:ℚ)^2 := calc
      _ ≤ ∑_p∈T,(1:ℚ)/(t:ℚ)^2 := by
        apply Finset.sum_le_sum
        intro p hp
        have p' : (t:ℚ)≤p := by exact_mod_cast tall p hp
        unfold repeatCost
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      _ = _ := by simp [tk]; ring
    change (∑p∈T,repeatCost p)+_= _ at repeatSplit
    unfold numericCap at num
    linarith
  obtain ⟨q,hq,qsmall⟩ := haveSmall
  let p := T.min' ⟨q,hq⟩
  have pm : p∈T := Finset.min'_mem _ _
  have least : ∀r∈T,p≤r := fun r hr=>Finset.min'_le _ r hr
  refine ⟨p,(least q hq).trans_lt qsmall,lower p pm,(h.large p (Finset.mem_sdiff.mp pm).1).1,
    (Finset.mem_sdiff.mp pm).2,Finset.insert_subset (Finset.mem_sdiff.mp pm).1 sub,?_⟩
  intro r hr
  obtain ⟨rs,rc⟩ := Finset.mem_sdiff.mp hr
  have nt : r≠p ∧ r∉C := by simpa only [Finset.mem_insert,not_or] using rc
  have le := least r (Finset.mem_sdiff.mpr ⟨rs,nt.2⟩)
  omega
end FreiMass

namespace FreiMass

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_17_23_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,17,23,25,29,65,85,55,145,125,143,253,121,275}) (t:=30) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_17_23_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,17,23,25,31,65,85,55,125}) (t:=32) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_19_23_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,29,19,85,55,95,145,125,209,253}) (t:=30) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_29_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,29,31,85,55,145,125,155,253,121}) (t:=32) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_29_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,29,37,85,55,145,125,253,121}) (t:=38) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_29_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,29,41,85,55,145,125,253,121,275,187,115,205,319,391,451,493}) (t:=42) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_29_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,29,43,85,55,145,125,253,121}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_29_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,29,47,85,55,145,125,253,121,275,187,235,115,319}) (t:=48) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_41_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,43,41,85,55,125,253,121,275}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_41_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,41,47,85,55,125,253,121,275,187,235,115,205,391}) (t:=48) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_41_53 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 53 (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))) ⊆ S) (low : ∀r∈S \ (insert 53 (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))), 54≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,41,53,85,55,125,253,121,265,275,187,115,205,391,451}) (t:=54) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_47_53 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 53 (insert 47 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))) ⊆ S) (low : ∀r∈S \ (insert 53 (insert 47 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))), 54≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,47,53,85,55,125,253,121,265,275,187,235,115}) (t:=54) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_29_41_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 41 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 41 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,29,43,41,85,55,145}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_13_17 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))), 18≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,5,11,13,17,25,35,65,85,49,119,55,77,91,125,143,121,245,275,187,221,325,343,175,455,169,539,425,637,605,595,845,289,1225,1105,833,935,1183,875,1001,1547,385,1715,1625,715,1573,1331,1445}) (t:=19) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 19, 18 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_13_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,13,25,35,19,65,49,55,77,95,133,91,125}) (t:=20) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_13_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,5,11,13,23,25,35,65,49,55,77,91,125,143,161,253,121,245,275}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_17_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,17,25,35,19,85,49,119,55,77,95,133,125,209,121,245,275,187,343,175,361,475,323,539,425,605,595,665,289,1225,833}) (t:=20) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_17_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,17,23,25,35,85,49,119,55,77,125,161,253,121,245,275,187,115,343,175,391,539,425,575,605,529,595,289,1225,833,935,875,1127,385,1715,1265,1331,1445,805,847,625}) (t:=28) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 28, 24 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_17_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,17,25,29,35,85,49,119,55,77,145,125,121,245,275,187,203,343,175,319,539,493}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_17_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,17,25,35,31,85,49,119,55,77,125,155,121,245}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_17_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,17,25,35,37,85,49,119,55,77}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_19_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 19 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 19 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,23,25,35,19,49,55,77,95,133,125,209,161,253,121}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_23_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 23 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 23 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,23,25,29,35,49,55,77,145,125,161,253,121,245,275,203}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_23_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 23 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 23 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,23,25,35,31,49,55,77,125,155}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_29_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 29 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 29 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,25,29,35,31,49,55,77}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_13_17_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ)))))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,13,17,25,35,19,65,85,49}) (t:=20) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_17_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,17,25,19,65,85,55,95,125,209,143,247,121,275,187,221,325,361,169,475,323,425,605,845,289,1105,935,1235,1625,715,1573,1331,1445,625,1045,1375,1615}) (t:=20) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_17_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,17,23,25,65,85,55,125,143,253,121,275,187,115,299,221,325,391,169,425,575,605,529,845,289,1105,935,1625,1495,1265,715,1573,1331,1445}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 32, 24 ≤ i.val → i.val.Prime → i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl
  · exact cover_5_11_13_17_23_29 data ins remaining
  · exact cover_5_11_13_17_23_31 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_17_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,17,25,29,65,85,55,145,125,143,121,275,187,221,325,377,319,169,493,425,605,725,845,841}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_17_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,17,25,31,65,85,55,125,155,143,121,275,187}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_17_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,17,25,37,65,85,55,125,143}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_17_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,17,25,41,65,85,55,125,143,121,275,187,221,205,325}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_17_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,17,25,43,65,85,55,125}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_19_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 19 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 19 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,23,25,19,65,55,95,125,209,143,247,253,121}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_23_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,23,25,29,65,55,145,125,143,253,121,275,115,299,325}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_23_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,23,25,31,65,55,125,155}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_23_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,23,25,37,65,55}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_29_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 29 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 29 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,25,29,31,65,55}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_19_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,19,85,55,95,125,209,253,121,275,187,115,391,361,475,323,425,575,605,529,437,289,935,1265,1331,1445,625}) (t:=31) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 31, 24 ≤ i.val → i.val.Prime → i.val=29 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=29 at choices
  rcases choices with rfl
  · exact cover_5_11_17_19_23_29 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_19_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,29,19,85,55,95,145,125,209,121,275,187,319,361,475,323,493,425,605}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_19_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,19,31,85,55,95,125,155,209}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_19_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,19,17,25,37,85,55,95,125}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_19_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,19,41,85,55,95,125,209,121,275,187}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_19_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,43,19,85,55,95}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,29,85,55,145,125,253,121,275,187,115,319,391,493,425,575,605,529,667,725,841,289,935,1265,1331,1445,1595,625}) (t:=53) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 53, 30 ≤ i.val → i.val.Prime → i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact cover_5_11_17_23_29_31 data ins remaining
  · exact cover_5_11_17_23_29_37 data ins remaining
  · exact cover_5_11_17_23_29_41 data ins remaining
  · exact cover_5_11_17_23_29_43 data ins remaining
  · exact cover_5_11_17_23_29_47 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,31,85,55,125,155,253,121,275,187,115,341,391,527,425,575,605,529,713,961,289,935,1705,1265,1331,1445}) (t:=34) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 34, 32 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,37,85,55,125,253,121,185,275,187,115,391,407,425,575,629,605,529}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,41,85,55,125,253,121,275,187,115,205,391,451,425,575,605,529,697,943,289,935,1025,1265,1331,1445,625,1375,1681}) (t:=59) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 59, 42 ≤ i.val → i.val.Prime → i.val=43 ∨ i.val=47 ∨ i.val=53 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=43 ∨ p=47 ∨ p=53 at choices
  rcases choices with rfl|rfl|rfl
  · exact cover_5_11_17_23_41_43 data ins remaining
  · exact cover_5_11_17_23_41_47 data ins remaining
  · exact cover_5_11_17_23_41_53 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,43,85,55,125,253,121,275,187,115,215,391,473,425}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,47,85,55,125,253,121,275,187,235,115,391,425,575,605,529,1175,289,517,935,1265,1331,799,1445,625,1375}) (t:=54) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 54, 48 ≤ i.val → i.val.Prime → i.val=53 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=53 at choices
  rcases choices with rfl
  · exact cover_5_11_17_23_47_53 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_53 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 53 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 53 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 54≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,53,85,55,125,253,121,265,275,187,115,391,425,575,605,529,583,289,1325,935,1265,1331,1445,625,1219,1375,901}) (t:=55) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 55, 54 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_59 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 59 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 59 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 60≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,59,85,55,125,253,121,275,187,295,115,391,425,575,605}) (t:=60) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_61 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 61 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 61 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 62≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,61,85,55,125,253,121,275,187,305,115}) (t:=62) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_67 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 67 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 67 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 68≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,67,85,55,125,253,121,275,187}) (t:=68) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_71 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 71 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 71 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 72≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,71,85,55,125,253,121,275,187,115,391,425,575,605}) (t:=72) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_73 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 73 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 73 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 74≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,73,85,55,125,253,121}) (t:=74) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23_79 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 79 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 79 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 80≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,85,55,125,79,253,121,275,187}) (t:=80) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_29_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,29,31,85,55,145,125,155,121,275,187,341,319,527,493,425,605,725}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_29_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,29,37,85,55,145,125,121,185,275,187,319}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_29_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,29,41,85,55,145,125,121,275,187,205,319,451,493,425,605,697,725,841,289,935,1025,1331,1445,1595,625,1375,1681}) (t:=45) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 45, 42 ≤ i.val → i.val.Prime → i.val=43 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=43 at choices
  rcases choices with rfl
  · exact cover_5_11_17_29_41_43 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_29_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,29,43,85,55,145,125,121,275,187,215}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_29_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,29,47,85,55,145,125,121,275,187,235,319,493,425,605,725,841}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_29_53 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 53 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 53 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 54≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,29,53,85,55,145,125,121,265,275,187,319,493,425,605}) (t:=54) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_29_59 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 59 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 59 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 60≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,29,59,85,55,145,125,121,275,187,295}) (t:=60) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_29_61 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 61 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 61 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 62≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,29,61,85,55,145,125,121,275}) (t:=62) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_31_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,31,37,85,55,125,155}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_31_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,41,31,85,55,125,155,121,275,187,205,341}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_31_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,43,31,85,55,125}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_31_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,47,31,85,55,125,155,121,275}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_37_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,41,37,85,55,125,121,185,275,187,205}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_37_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,43,37,85,55}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_41_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,43,41,85,55,125,121,275,187,215}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_41_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,41,47,85,55,125,121,275,187,235,205,451,425,605,697,1175,289,517,935,1025}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_41_53 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 53 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 53 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 54≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,41,53,85,55,125,121,265,275,187,205,451,425,605,583,697}) (t:=54) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_41_59 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 59 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 59 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 60≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,41,59,85,55,125,121,275,187,295,205}) (t:=60) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_41_61 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 61 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 61 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 62≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,41,61,85,55,125,121,275,187}) (t:=62) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_41_67 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 67 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 67 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 68≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,41,67,85,55,125,121}) (t:=68) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_41_71 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 71 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 71 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 72≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,41,71,85,55,125,121,275,187,205}) (t:=72) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_43_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 43 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 43 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,43,47,85,55,125,121,275}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_47_53 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 53 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 53 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 54≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,47,53,85,55,125,121,265,275,187,235,425,605}) (t:=54) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_47_59 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 59 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 59 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 60≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,47,59,85,55,125,121,275,187,235}) (t:=60) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_47_61 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 61 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 61 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 62≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,47,61,85,55,125,121}) (t:=62) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_53_59 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 59 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 59 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 60≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,59,53,85,55,125,121,265,275,187}) (t:=60) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_53_61 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 61 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 61 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 62≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,61,53,85,55,125,121,265}) (t:=62) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_53_67 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 67 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 67 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))), 68≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,67,53,85,55,125}) (t:=68) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_19_23_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,29,19,55,95,145,125,209,253,121,275}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_19_23_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,19,31,55,95,125}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_19_29_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 29 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 29 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,29,19,31,55}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_29_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,29,31,55,145,125,155,253,121,275,115}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_29_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,29,37,55,145,125,253,121}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_29_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,29,41,55,145,125,253,121,275,115,205,319,451,575}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_29_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,29,43,55,145,125}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_29_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,29,47,55,145,125,253,121,275,235}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_31_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 31 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 31 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,31,37,55}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_41_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,43,41,55,125,253}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_41_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,41,47,55,125,253,121,275,235,115}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_41_53 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 53 (insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 53 (insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))), 54≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,41,53,55,125,253,121,265,275}) (t:=54) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_29_41_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 41 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 41 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,29,43,41,55}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_17_19_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 19 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,17,23,25,19,65,85}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_17_23_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 23 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 23 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,17,23,25,29,65,85,145}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_19_23_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 23 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 23 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ)))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,23,25,29,19,85,95}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_23_29_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 29 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 29 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,23,25,29,31,85}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_23_29_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 29 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 29 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,23,25,29,37}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_13 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))), 14≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,5,11,13,25,35,65,49,55,77,91,125,143,121,245,275,325,343,175,455,169,539,637,605,845,1225,1183,875,1001,385,1715,1625,715}) (t:=27) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 27, 14 ≤ i.val → i.val.Prime → i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl
  · exact cover_5_7_11_13_17 data ins remaining
  · exact cover_5_7_11_13_19 data ins remaining
  · exact cover_5_7_11_13_23 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_17 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))), 18≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,17,25,35,85,49,119,55,77,125,121,245,275,187,343,175,539,425,605,595,289,1225,833,935,875,385,1715,1331,1445}) (t:=41) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 41, 18 ≤ i.val → i.val.Prime → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact cover_5_7_11_17_19 data ins remaining
  · exact cover_5_7_11_17_23 data ins remaining
  · exact cover_5_7_11_17_29 data ins remaining
  · exact cover_5_7_11_17_31 data ins remaining
  · exact cover_5_7_11_17_37 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,25,35,19,49,55,77,95,133,125,209,121,245,275,343,175,361,475,539,605,665,1225,875,385,1715,1331}) (t:=27) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 27, 20 ≤ i.val → i.val.Prime → i.val=23 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=23 at choices
  rcases choices with rfl
  · exact cover_5_7_11_19_23 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,23,25,35,49,55,77,125,161,253,121,245,275,115,343,175,539,575,605,529,1225,875,1127,385,1715,1265}) (t:=36) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 36, 24 ≤ i.val → i.val.Prime → i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl
  · exact cover_5_7_11_23_29 data ins remaining
  · exact cover_5_7_11_23_31 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,25,29,35,49,55,77,145,125,121,245,275,203,343,175,319,539,605,725,841,1225,875,385,1715,1331,1421,1595,847,625,1015}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 32, 30 ≤ i.val → i.val.Prime → i.val=31 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=31 at choices
  rcases choices with rfl
  · exact cover_5_7_11_29_31 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,25,35,31,49,55,77,125,155,121,245,275,343}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,25,35,37,49,55,77,125}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,25,35,41,49,55,77,125,121,245}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_13_17 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 17 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 17 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ))))), 18≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,5,13,17,25,35,65,85,49,119,91,125,245,221,325,343,175,455,169,425,637,595,845,289}) (t:=23) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 23, 18 ≤ i.val → i.val.Prime → i.val=19 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=19 at choices
  rcases choices with rfl
  · exact cover_5_7_13_17_19 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_13_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ))))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,13,25,35,19,65,49,95,133,91,125,247}) (t:=20) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_13_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,5,13,23,25,35,65,49,91,125,161,245,115,299}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_17_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,17,25,35,19,85,49,119,95,133,125,245,343,175,361,475,323,425,595,665,289}) (t:=23) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 23, 20 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_17_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,17,23,25,35,85,49,119,125,161,245,115,343,175,391,425,575,529,595,289,1225,833}) (t:=29) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 29, 24 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_17_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,17,25,29,35,85,49,119,145,125,245,203}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_17_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,17,25,35,31,85,49}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_19_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 19 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 19 (insert 7 (insert 5 (∅:Finset ℕ))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,23,25,35,19,49,95,133,125,161,245}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_23_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 23 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 23 (insert 7 (insert 5 (∅:Finset ℕ))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,23,25,29,35,49,145,125,161}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_23_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 23 (insert 7 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 23 (insert 7 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,23,25,35,31}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_17 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))), 18≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,17,25,65,85,55,125,143,121,275,187,221,325,169,425,605,845,289,1105,935,1625,715,1573,1331,1445,625,1375}) (t:=46) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 46, 18 ≤ i.val → i.val.Prime → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_11_13_17_19 data ins remaining
  · exact cover_5_11_13_17_23 data ins remaining
  · exact cover_5_11_13_17_29 data ins remaining
  · exact cover_5_11_13_17_31 data ins remaining
  · exact cover_5_11_13_17_37 data ins remaining
  · exact cover_5_11_13_17_41 data ins remaining
  · exact cover_5_11_13_17_43 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,25,19,65,55,95,125,209,143,247,121,275,325,361,169,475,605,845,1235,1625}) (t:=28) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 28, 20 ≤ i.val → i.val.Prime → i.val=23 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=23 at choices
  rcases choices with rfl
  · exact cover_5_11_13_19_23 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,23,25,65,55,125,143,253,121,275,115,299,325,169,575,605,529,845,1625,1495,1265,715,1573,1331}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 38, 24 ≤ i.val → i.val.Prime → i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl
  · exact cover_5_11_13_23_29 data ins remaining
  · exact cover_5_11_13_23_31 data ins remaining
  · exact cover_5_11_13_23_37 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,25,29,65,55,145,125,143,121,275,325,377,319,169,605,725,845,841,1625,715,1573,1331,1595,625,1375}) (t:=34) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 34, 30 ≤ i.val → i.val.Prime → i.val=31 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=31 at choices
  rcases choices with rfl
  · exact cover_5_11_13_29_31 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,25,31,65,55,125,155,143,121,275,325,341}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,25,37,65,55,125,143}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,25,41,65,55,125,143,121,275,205}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,25,43,65,55}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,19,85,55,95,125,209,121,275,187,361,475,323,425,605,289,935,1331,1445}) (t:=45) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 45, 20 ≤ i.val → i.val.Prime → i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_11_17_19_23 data ins remaining
  · exact cover_5_11_17_19_29 data ins remaining
  · exact cover_5_11_17_19_31 data ins remaining
  · exact cover_5_11_17_19_37 data ins remaining
  · exact cover_5_11_17_19_41 data ins remaining
  · exact cover_5_11_17_19_43 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,23,25,85,55,125,253,121,275,187,115,391,425,575,605,529,289,935,1265,1331,1445,625,1375}) (t:=82) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 82, 24 ≤ i.val → i.val.Prime → i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 ∨ i.val=73 ∨ i.val=79 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_11_17_23_29 data ins remaining
  · exact cover_5_11_17_23_31 data ins remaining
  · exact cover_5_11_17_23_37 data ins remaining
  · exact cover_5_11_17_23_41 data ins remaining
  · exact cover_5_11_17_23_43 data ins remaining
  · exact cover_5_11_17_23_47 data ins remaining
  · exact cover_5_11_17_23_53 data ins remaining
  · exact cover_5_11_17_23_59 data ins remaining
  · exact cover_5_11_17_23_61 data ins remaining
  · exact cover_5_11_17_23_67 data ins remaining
  · exact cover_5_11_17_23_71 data ins remaining
  · exact cover_5_11_17_23_73 data ins remaining
  · exact cover_5_11_17_23_79 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,29,85,55,145,125,121,275,187,319,493,425,605,725,841,289,935,1331,1445,1595,625,1375}) (t:=66) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 66, 30 ≤ i.val → i.val.Prime → i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_11_17_29_31 data ins remaining
  · exact cover_5_11_17_29_37 data ins remaining
  · exact cover_5_11_17_29_41 data ins remaining
  · exact cover_5_11_17_29_43 data ins remaining
  · exact cover_5_11_17_29_47 data ins remaining
  · exact cover_5_11_17_29_53 data ins remaining
  · exact cover_5_11_17_29_59 data ins remaining
  · exact cover_5_11_17_29_61 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,31,85,55,125,155,121,275,187,341,527,425,605,961,289,935,1705,1331,1445,625}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 48, 32 ≤ i.val → i.val.Prime → i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact cover_5_11_17_31_37 data ins remaining
  · exact cover_5_11_17_31_41 data ins remaining
  · exact cover_5_11_17_31_43 data ins remaining
  · exact cover_5_11_17_31_47 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,37,85,55,125,121,185,275,187,407,425,629,605,925,289,935,1369,1331,1445,625,1375}) (t:=47) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 47, 38 ≤ i.val → i.val.Prime → i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl
  · exact cover_5_11_17_37_41 data ins remaining
  · exact cover_5_11_17_37_43 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,41,85,55,125,121,275,187,205,451,425,605,697,289,935,1025,1331,1445,625}) (t:=72) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 72, 42 ≤ i.val → i.val.Prime → i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_11_17_41_43 data ins remaining
  · exact cover_5_11_17_41_47 data ins remaining
  · exact cover_5_11_17_41_53 data ins remaining
  · exact cover_5_11_17_41_59 data ins remaining
  · exact cover_5_11_17_41_61 data ins remaining
  · exact cover_5_11_17_41_67 data ins remaining
  · exact cover_5_11_17_41_71 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,43,85,55,125,121,275,187,215,473,425,605,731,289,1075,935,1331}) (t:=49) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 49, 44 ≤ i.val → i.val.Prime → i.val=47 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=47 at choices
  rcases choices with rfl
  · exact cover_5_11_17_43_47 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,47,85,55,125,121,275,187,235,425,605,1175,289,517,935,1331,799,1445,625}) (t:=67) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 67, 48 ≤ i.val → i.val.Prime → i.val=53 ∨ i.val=59 ∨ i.val=61 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=53 ∨ p=59 ∨ p=61 at choices
  rcases choices with rfl|rfl|rfl
  · exact cover_5_11_17_47_53 data ins remaining
  · exact cover_5_11_17_47_59 data ins remaining
  · exact cover_5_11_17_47_61 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_53 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))), 54≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,53,85,55,125,121,265,275,187,425,605,583,289,1325,935,1331,1445,625,1375,901}) (t:=68) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 68, 54 ≤ i.val → i.val.Prime → i.val=59 ∨ i.val=61 ∨ i.val=67 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=59 ∨ p=61 ∨ p=67 at choices
  rcases choices with rfl|rfl|rfl
  · exact cover_5_11_17_53_59 data ins remaining
  · exact cover_5_11_17_53_61 data ins remaining
  · exact cover_5_11_17_53_67 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_59 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 59 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 59 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))), 60≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,59,85,55,125,121,275,187,295,425,605,1003,289,935,1475,649,1331,1445,625,1375}) (t:=61) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 61, 60 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_61 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 61 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 61 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))), 62≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,61,85,55,125,121,275,187,305}) (t:=62) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_67 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 67 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 67 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))), 68≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,67,85,55,125,121,275}) (t:=68) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_71 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 71 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 71 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))), 72≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,71,85,55,125,121,275,187,425,605,355,781}) (t:=72) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_73 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 73 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 73 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))), 74≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,73,85,55,125}) (t:=74) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_79 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 79 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 79 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))), 80≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,85,55,125,79,121}) (t:=80) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17_83 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 83 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 83 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))), 84≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,85,55,83,125,121,275,187}) (t:=84) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_19_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,19,55,95,125,209,253,121,275,115,361,475,575,605,529,437,1265,1331,625,1045}) (t:=37) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 37, 24 ≤ i.val → i.val.Prime → i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl
  · exact cover_5_11_19_23_29 data ins remaining
  · exact cover_5_11_19_23_31 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_19_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,29,19,55,95,145,125,209,121,275,319,361,475,605,725,551,841}) (t:=34) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 34, 30 ≤ i.val → i.val.Prime → i.val=31 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=31 at choices
  rcases choices with rfl
  · exact cover_5_11_19_29_31 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_19_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,19,31,55,95,125,155,209,121,275}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_19_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,19,25,37,55,95,125}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_19_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,19,41,55,95,125,209,121}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_19_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,43,19,55}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,29,55,145,125,253,121,275,115,319,575,605,529,667,725,841,1265,1331,1595,625}) (t:=51) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 51, 30 ≤ i.val → i.val.Prime → i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact cover_5_11_23_29_31 data ins remaining
  · exact cover_5_11_23_29_37 data ins remaining
  · exact cover_5_11_23_29_41 data ins remaining
  · exact cover_5_11_23_29_43 data ins remaining
  · exact cover_5_11_23_29_47 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,31,55,125,155,253,121,275,115,341,575,605,529,713,961,1705,1265,1331}) (t:=40) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 40, 32 ≤ i.val → i.val.Prime → i.val=37 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=37 at choices
  rcases choices with rfl
  · exact cover_5_11_23_31_37 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,37,55,125,253,121,185,275,115,407,575,605,529,851,925,1369,1265,1331}) (t:=39) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 39, 38 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,41,55,125,253,121,275,115,205,451,575,605,529,943,1025,1265,1331,625,1375}) (t:=54) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 54, 42 ≤ i.val → i.val.Prime → i.val=43 ∨ i.val=47 ∨ i.val=53 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=43 ∨ p=47 ∨ p=53 at choices
  rcases choices with rfl|rfl|rfl
  · exact cover_5_11_23_41_43 data ins remaining
  · exact cover_5_11_23_41_47 data ins remaining
  · exact cover_5_11_23_41_53 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,43,55,125,253,121,275,115,215,473}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,47,55,125,253,121,275,235,115,575,605,529,1175,517,1265,1331,625,1375,1081}) (t:=51) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 51, 48 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_53 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 53 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 53 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))), 54≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,53,55,125,253,121,265,275,115,575,605,529,583}) (t:=54) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_59 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 59 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 59 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))), 60≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,59,55,125,253,121,275,295}) (t:=60) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23_61 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 61 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 61 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))), 62≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,61,55,125,253}) (t:=62) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_29_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,29,31,55,145,125,155,121,275,341,319,605,725,841,899,961}) (t:=36) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 36, 32 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_29_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,29,37,55,145,125,121,185,275,319,407,605}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_29_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,29,41,55,145,125,121,275,205,319,451,605,725,841,1025,1331,1595,625,1375}) (t:=47) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 47, 42 ≤ i.val → i.val.Prime → i.val=43 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=43 at choices
  rcases choices with rfl
  · exact cover_5_11_29_41_43 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_29_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,29,43,55,145,125,121,275}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_29_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,29,47,55,145,125,121,275,235,319,605}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_29_53 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 53 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 53 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))), 54≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,29,53,55,145,125,121,265,275}) (t:=54) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_31_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 31 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 31 (insert 11 (insert 5 (∅:Finset ℕ))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,31,37,55,125,155}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_31_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 31 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 31 (insert 11 (insert 5 (∅:Finset ℕ))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,41,31,55,125,155,121,275,205}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_31_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 31 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 31 (insert 11 (insert 5 (∅:Finset ℕ))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,43,31,55}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_31_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 31 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 31 (insert 11 (insert 5 (∅:Finset ℕ))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,47,31,55,125}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_37_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,41,37,55,125,121,185,275}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_37_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,43,37}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_37_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,47,37,55,125}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_41_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,43,41,55,125,121,275,215}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_41_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,41,47,55,125,121,275,235,205,451,605,1175,517}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_41_53 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 53 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 53 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))), 54≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,41,53,55,125,121,265,275,205}) (t:=54) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_41_59 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 59 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 59 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))), 60≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,41,59,55,125,121}) (t:=60) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_41_61 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 61 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 61 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))), 62≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,41,61,55}) (t:=62) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_43_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 43 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 43 (insert 11 (insert 5 (∅:Finset ℕ))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,43,47,55,125}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_47_53 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 53 (insert 47 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 53 (insert 47 (insert 11 (insert 5 (∅:Finset ℕ))))), 54≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,47,53,55,125,121,265,275}) (t:=54) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_53_59 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 59 (insert 53 (insert 11 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 59 (insert 53 (insert 11 (insert 5 (∅:Finset ℕ))))), 60≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,59,53,55,125}) (t:=60) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_17_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,17,25,19,65,85,95,125,247,221,325,361,169,475,323,425,845,289,1105}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 24, 20 ≤ i.val → i.val.Prime → i.val=23 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=23 at choices
  rcases choices with rfl
  · exact cover_5_13_17_19_23 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_17_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,17,23,25,65,85,125,115,299,221,325,391,169,425,575,529,845,289,1105,1625,1495,1445}) (t:=31) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 31, 24 ≤ i.val → i.val.Prime → i.val=29 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=29 at choices
  rcases choices with rfl
  · exact cover_5_13_17_23_29 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_17_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,17,25,29,65,85,145,125,221,325,377,169,493,425}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_17_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,17,25,31,65,85}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_17_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,17,25,37,65}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_19_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 19 (insert 13 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 19 (insert 13 (insert 5 (∅:Finset ℕ))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,23,25,19,65,95,125,247,115,299}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_23_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 23 (insert 13 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 23 (insert 13 (insert 5 (∅:Finset ℕ))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,23,25,29,65,145,125,115}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_23_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 23 (insert 13 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 23 (insert 13 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,23,25,31}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_29_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 29 (insert 13 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 29 (insert 13 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,25,29,31}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_19_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,23,25,19,85,95,125,115,391,361,475,323,425,575,529,437,289,1445}) (t:=31) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 31, 24 ≤ i.val → i.val.Prime → i.val=29 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=29 at choices
  rcases choices with rfl
  · exact cover_5_17_19_23_29 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_19_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,29,19,85,95,145,125,361,475,323,493}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_19_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,19,31,85}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_19_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,19,17,25,37}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_23_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,23,25,29,85,145,125,115,391,493,425,575,529,667,725,841,289,1445,625}) (t:=40) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 40, 30 ≤ i.val → i.val.Prime → i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl
  · exact cover_5_17_23_29_31 data ins remaining
  · exact cover_5_17_23_29_37 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_23_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,23,25,31,85,125,155,115,391,527,425,575,529,713,961,289}) (t:=33) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 33, 32 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_23_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,23,25,37,85,125,185}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_23_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,23,25,41,85,125,115,205,391,425,575,529,697,943,289,1025,1445}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_23_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,23,25,43,85,125,115,215,391,425}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_23_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,23,25,47,85,125,235}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_23_53 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 53 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 53 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))), 54≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,23,25,53,85,125}) (t:=54) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_29_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 29 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 29 (insert 17 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,29,31,85,145,125,155,527,493}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_29_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 29 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 29 (insert 17 (insert 5 (∅:Finset ℕ))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,29,37,85,145}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_29_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 29 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 29 (insert 17 (insert 5 (∅:Finset ℕ))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,29,41,85,145,125,205}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_29_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 29 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 29 (insert 17 (insert 5 (∅:Finset ℕ))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,29,43,85,145}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_29_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 29 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 29 (insert 17 (insert 5 (∅:Finset ℕ))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,29,47,85,145}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_31_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 31 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 31 (insert 17 (insert 5 (∅:Finset ℕ))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,31,37}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_41_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 41 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 41 (insert 17 (insert 5 (∅:Finset ℕ))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,43,41,85,125}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_41_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 41 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 41 (insert 17 (insert 5 (∅:Finset ℕ))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,41,47,85}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_43_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 43 (insert 17 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 43 (insert 17 (insert 5 (∅:Finset ℕ))))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,43,47,85}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_19_23_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 23 (insert 19 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 23 (insert 19 (insert 5 (∅:Finset ℕ))))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,23,25,29,19,95,145,125}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_19_23_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 23 (insert 19 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 23 (insert 19 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,23,25,19,31}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_19_29_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 29 (insert 19 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 29 (insert 19 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,29,19}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_23_29_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 29 (insert 23 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 29 (insert 23 (insert 5 (∅:Finset ℕ))))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,23,25,29,31,145,125}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_23_29_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 29 (insert 23 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 29 (insert 23 (insert 5 (∅:Finset ℕ))))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,23,25,29,37}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_23_29_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 29 (insert 23 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 29 (insert 23 (insert 5 (∅:Finset ℕ))))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,23,25,29,41,145}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_23_41_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 41 (insert 23 (insert 5 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 41 (insert 23 (insert 5 (∅:Finset ℕ))))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,23,25,43,41}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_7_11_17_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 17 (insert 11 (insert 7 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 17 (insert 11 (insert 7 (∅:Finset ℕ))))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,11,17,19,49,119,77}) (t:=20) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_11_13_17_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={11,13,17,19,209,143,247}) (t:=20) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_11_17_19_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={11,17,23,19,209,253}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_11 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))), 12≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,11,25,35,49,55,77,125,121,245,275,343,175,539,605,1225,875,385,1715,1331}) (t:=43) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 43, 12 ≤ i.val → i.val.Prime → i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_7_11_13 data ins remaining
  · exact cover_5_7_11_17 data ins remaining
  · exact cover_5_7_11_19 data ins remaining
  · exact cover_5_7_11_23 data ins remaining
  · exact cover_5_7_11_29 data ins remaining
  · exact cover_5_7_11_31 data ins remaining
  · exact cover_5_7_11_37 data ins remaining
  · exact cover_5_7_11_41 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_13 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 13 (insert 7 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 13 (insert 7 (insert 5 (∅:Finset ℕ)))), 14≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,5,13,25,35,65,49,91,125,245,325,343,175,455,169,637,845,1225,1183}) (t:=27) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 27, 14 ≤ i.val → i.val.Prime → i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl
  · exact cover_5_7_13_17 data ins remaining
  · exact cover_5_7_13_19 data ins remaining
  · exact cover_5_7_13_23 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_17 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 17 (insert 7 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 17 (insert 7 (insert 5 (∅:Finset ℕ)))), 18≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,17,25,35,85,49,119,125,245,343,175,425,595,289,1225}) (t:=36) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 36, 18 ≤ i.val → i.val.Prime → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact cover_5_7_17_19 data ins remaining
  · exact cover_5_7_17_23 data ins remaining
  · exact cover_5_7_17_29 data ins remaining
  · exact cover_5_7_17_31 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 7 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 7 (insert 5 (∅:Finset ℕ)))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,25,35,19,49,95,133,125,245,343,175,361,475,665,1225,875,1715,931}) (t:=27) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 27, 20 ≤ i.val → i.val.Prime → i.val=23 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=23 at choices
  rcases choices with rfl
  · exact cover_5_7_19_23 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 7 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 7 (insert 5 (∅:Finset ℕ)))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,23,25,35,49,125,161,245,115,343,175,575,529,1225,875,1127,1715}) (t:=33) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 33, 24 ≤ i.val → i.val.Prime → i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl
  · exact cover_5_7_23_29 data ins remaining
  · exact cover_5_7_23_31 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 7 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 7 (insert 5 (∅:Finset ℕ)))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,25,29,35,49,145,125,245,203,343,175,725,841,1225,875}) (t:=31) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 31, 30 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 7 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 7 (insert 5 (∅:Finset ℕ)))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,25,35,31,49}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 7 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 7 (insert 5 (∅:Finset ℕ)))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,25,35}) (t:=38) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_13 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))), 14≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,13,25,65,55,125,143,121,275,325,169,605,845,1625,715}) (t:=47) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 47, 14 ≤ i.val → i.val.Prime → i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_11_13_17 data ins remaining
  · exact cover_5_11_13_19 data ins remaining
  · exact cover_5_11_13_23 data ins remaining
  · exact cover_5_11_13_29 data ins remaining
  · exact cover_5_11_13_31 data ins remaining
  · exact cover_5_11_13_37 data ins remaining
  · exact cover_5_11_13_41 data ins remaining
  · exact cover_5_11_13_43 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_17 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))), 18≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,17,25,85,55,125,121,275,187,425,605,289,935,1331,1445,625}) (t:=85) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 85, 18 ≤ i.val → i.val.Prime → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 ∨ i.val=73 ∨ i.val=79 ∨ i.val=83 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 ∨ p=83 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_11_17_19 data ins remaining
  · exact cover_5_11_17_23 data ins remaining
  · exact cover_5_11_17_29 data ins remaining
  · exact cover_5_11_17_31 data ins remaining
  · exact cover_5_11_17_37 data ins remaining
  · exact cover_5_11_17_41 data ins remaining
  · exact cover_5_11_17_43 data ins remaining
  · exact cover_5_11_17_47 data ins remaining
  · exact cover_5_11_17_53 data ins remaining
  · exact cover_5_11_17_59 data ins remaining
  · exact cover_5_11_17_61 data ins remaining
  · exact cover_5_11_17_67 data ins remaining
  · exact cover_5_11_17_71 data ins remaining
  · exact cover_5_11_17_73 data ins remaining
  · exact cover_5_11_17_79 data ins remaining
  · exact cover_5_11_17_83 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,19,55,95,125,209,121,275,361,475,605,1331,625}) (t:=45) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 45, 20 ≤ i.val → i.val.Prime → i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_11_19_23 data ins remaining
  · exact cover_5_11_19_29 data ins remaining
  · exact cover_5_11_19_31 data ins remaining
  · exact cover_5_11_19_37 data ins remaining
  · exact cover_5_11_19_41 data ins remaining
  · exact cover_5_11_19_43 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,23,25,55,125,253,121,275,115,575,605,529,1265,1331,625,1375}) (t:=67) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 67, 24 ≤ i.val → i.val.Prime → i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_11_23_29 data ins remaining
  · exact cover_5_11_23_31 data ins remaining
  · exact cover_5_11_23_37 data ins remaining
  · exact cover_5_11_23_41 data ins remaining
  · exact cover_5_11_23_43 data ins remaining
  · exact cover_5_11_23_47 data ins remaining
  · exact cover_5_11_23_53 data ins remaining
  · exact cover_5_11_23_59 data ins remaining
  · exact cover_5_11_23_61 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,29,55,145,125,121,275,319,605,725,841,1331,1595,625,1375}) (t:=59) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 59, 30 ≤ i.val → i.val.Prime → i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_11_29_31 data ins remaining
  · exact cover_5_11_29_37 data ins remaining
  · exact cover_5_11_29_41 data ins remaining
  · exact cover_5_11_29_43 data ins remaining
  · exact cover_5_11_29_47 data ins remaining
  · exact cover_5_11_29_53 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 11 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 11 (insert 5 (∅:Finset ℕ)))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,31,55,125,155,121,275,341,605,961,1705,1331,625}) (t:=48) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 48, 32 ≤ i.val → i.val.Prime → i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact cover_5_11_31_37 data ins remaining
  · exact cover_5_11_31_41 data ins remaining
  · exact cover_5_11_31_43 data ins remaining
  · exact cover_5_11_31_47 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 11 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 11 (insert 5 (∅:Finset ℕ)))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,37,55,125,121,185,275,407,605,925,1369}) (t:=48) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 48, 38 ≤ i.val → i.val.Prime → i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl
  · exact cover_5_11_37_41 data ins remaining
  · exact cover_5_11_37_43 data ins remaining
  · exact cover_5_11_37_47 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 11 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 11 (insert 5 (∅:Finset ℕ)))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,41,55,125,121,275,205,451,605,1025,1331,625,1375,1681}) (t:=62) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 62, 42 ≤ i.val → i.val.Prime → i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact cover_5_11_41_43 data ins remaining
  · exact cover_5_11_41_47 data ins remaining
  · exact cover_5_11_41_53 data ins remaining
  · exact cover_5_11_41_59 data ins remaining
  · exact cover_5_11_41_61 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 11 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 11 (insert 5 (∅:Finset ℕ)))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,43,55,125,121,275,215,473,605,1075}) (t:=49) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 49, 44 ≤ i.val → i.val.Prime → i.val=47 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=47 at choices
  rcases choices with rfl
  · exact cover_5_11_43_47 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 11 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 11 (insert 5 (∅:Finset ℕ)))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,47,55,125,121,275,235,605,1175,517,1331,625}) (t:=59) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 59, 48 ≤ i.val → i.val.Prime → i.val=53 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=53 at choices
  rcases choices with rfl
  · exact cover_5_11_47_53 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_53 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 53 (insert 11 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 53 (insert 11 (insert 5 (∅:Finset ℕ)))), 54≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,53,55,125,121,265,275,605,583,1325,1331}) (t:=60) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 60, 54 ≤ i.val → i.val.Prime → i.val=59 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=59 at choices
  rcases choices with rfl
  · exact cover_5_11_53_59 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_59 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 59 (insert 11 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 59 (insert 11 (insert 5 (∅:Finset ℕ)))), 60≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,59,55,125,121,275,295}) (t:=60) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_61 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 61 (insert 11 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 61 (insert 11 (insert 5 (∅:Finset ℕ)))), 62≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,61,55,125}) (t:=62) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_67 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 67 (insert 11 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 67 (insert 11 (insert 5 (∅:Finset ℕ)))), 68≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,67,55,125,121}) (t:=68) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11_71 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 71 (insert 11 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 71 (insert 11 (insert 5 (∅:Finset ℕ)))), 72≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,71,55,125}) (t:=72) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_17 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))), 18≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,17,25,65,85,125,221,325,169,425,845,289,1105,1625}) (t:=39) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 39, 18 ≤ i.val → i.val.Prime → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact cover_5_13_17_19 data ins remaining
  · exact cover_5_13_17_23 data ins remaining
  · exact cover_5_13_17_29 data ins remaining
  · exact cover_5_13_17_31 data ins remaining
  · exact cover_5_13_17_37 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 13 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 13 (insert 5 (∅:Finset ℕ)))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,25,19,65,95,125,247,325,361,169,475,845,1235}) (t:=28) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 28, 20 ≤ i.val → i.val.Prime → i.val=23 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=23 at choices
  rcases choices with rfl
  · exact cover_5_13_19_23 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 13 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 13 (insert 5 (∅:Finset ℕ)))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,23,25,65,125,115,299,325,169,575,529,845,1625}) (t:=35) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 35, 24 ≤ i.val → i.val.Prime → i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl
  · exact cover_5_13_23_29 data ins remaining
  · exact cover_5_13_23_31 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 13 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 13 (insert 5 (∅:Finset ℕ)))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,25,29,65,145,125,325,377,169,725,845}) (t:=33) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 33, 30 ≤ i.val → i.val.Prime → i.val=31 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=31 at choices
  rcases choices with rfl
  · exact cover_5_13_29_31 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 13 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 13 (insert 5 (∅:Finset ℕ)))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,25,31,65,125}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 13 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 13 (insert 5 (∅:Finset ℕ)))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,25,37}) (t:=38) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 17 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 17 (insert 5 (∅:Finset ℕ)))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,19,85,95,125,361,475,323,425}) (t:=39) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 39, 20 ≤ i.val → i.val.Prime → i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=23 ∨ p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact cover_5_17_19_23 data ins remaining
  · exact cover_5_17_19_29 data ins remaining
  · exact cover_5_17_19_31 data ins remaining
  · exact cover_5_17_19_37 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,23,25,85,125,115,391,425,575,529,289,1445}) (t:=54) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 54, 24 ≤ i.val → i.val.Prime → i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_17_23_29 data ins remaining
  · exact cover_5_17_23_31 data ins remaining
  · exact cover_5_17_23_37 data ins remaining
  · exact cover_5_17_23_41 data ins remaining
  · exact cover_5_17_23_43 data ins remaining
  · exact cover_5_17_23_47 data ins remaining
  · exact cover_5_17_23_53 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 17 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 17 (insert 5 (∅:Finset ℕ)))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,29,85,145,125,493,425,725,841,289}) (t:=49) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 49, 30 ≤ i.val → i.val.Prime → i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact cover_5_17_29_31 data ins remaining
  · exact cover_5_17_29_37 data ins remaining
  · exact cover_5_17_29_41 data ins remaining
  · exact cover_5_17_29_43 data ins remaining
  · exact cover_5_17_29_47 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 17 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 17 (insert 5 (∅:Finset ℕ)))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,31,85,125,155,527,425,961,289}) (t:=41) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 41, 32 ≤ i.val → i.val.Prime → i.val=37 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=37 at choices
  rcases choices with rfl
  · exact cover_5_17_31_37 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 17 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 17 (insert 5 (∅:Finset ℕ)))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,37,85,125,185,425,629,925,289,1369}) (t:=40) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 40, 38 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 17 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 17 (insert 5 (∅:Finset ℕ)))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,41,85,125,205,425,697,289,1025,1445,625}) (t:=50) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 50, 42 ≤ i.val → i.val.Prime → i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl
  · exact cover_5_17_41_43 data ins remaining
  · exact cover_5_17_41_47 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 17 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 17 (insert 5 (∅:Finset ℕ)))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,43,85,125,215,425,731,289}) (t:=48) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 48, 44 ≤ i.val → i.val.Prime → i.val=47 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=47 at choices
  rcases choices with rfl
  · exact cover_5_17_43_47 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 17 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 17 (insert 5 (∅:Finset ℕ)))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,47,85,125,235,425,1175,289,799,1445}) (t:=48) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17_53 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 53 (insert 17 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 53 (insert 17 (insert 5 (∅:Finset ℕ)))), 54≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,53,85,125}) (t:=54) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_19_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 19 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 19 (insert 5 (∅:Finset ℕ)))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,23,25,19,95,125,115,361,475,575,529,437}) (t:=35) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 35, 24 ≤ i.val → i.val.Prime → i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl
  · exact cover_5_19_23_29 data ins remaining
  · exact cover_5_19_23_31 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_19_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 19 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 19 (insert 5 (∅:Finset ℕ)))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,29,19,95,145,125,361,475}) (t:=33) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 33, 30 ≤ i.val → i.val.Prime → i.val=31 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=31 at choices
  rcases choices with rfl
  · exact cover_5_19_29_31 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_19_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 19 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 19 (insert 5 (∅:Finset ℕ)))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,19,31,95}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_19_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 19 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 19 (insert 5 (∅:Finset ℕ)))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,19,25}) (t:=38) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_23_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 23 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 23 (insert 5 (∅:Finset ℕ)))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,23,25,29,145,125,115,575,529,667,725}) (t:=43) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 43, 30 ≤ i.val → i.val.Prime → i.val=31 ∨ i.val=37 ∨ i.val=41 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=31 ∨ p=37 ∨ p=41 at choices
  rcases choices with rfl|rfl|rfl
  · exact cover_5_23_29_31 data ins remaining
  · exact cover_5_23_29_37 data ins remaining
  · exact cover_5_23_29_41 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_23_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 23 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 23 (insert 5 (∅:Finset ℕ)))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,23,25,31,125,155,115,575,529,713}) (t:=37) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 37, 32 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_23_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 23 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 23 (insert 5 (∅:Finset ℕ)))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,23,25,37,125,185,115}) (t:=38) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_23_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 23 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 23 (insert 5 (∅:Finset ℕ)))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,23,25,41,125,115,205,575,529,943,1025,625}) (t:=44) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 44, 42 ≤ i.val → i.val.Prime → i.val=43 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=43 at choices
  rcases choices with rfl
  · exact cover_5_23_41_43 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_23_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 23 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 23 (insert 5 (∅:Finset ℕ)))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,23,25,43,125,115,215}) (t:=44) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_23_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 23 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 23 (insert 5 (∅:Finset ℕ)))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,23,25,47,125}) (t:=48) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_29_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 29 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 29 (insert 5 (∅:Finset ℕ)))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,29,31,145,125,155,725,841,899}) (t:=34) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 34, 32 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_29_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 29 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 29 (insert 5 (∅:Finset ℕ)))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,29,37,145}) (t:=38) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_29_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 29 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 29 (insert 5 (∅:Finset ℕ)))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,29,41,145,125,205}) (t:=42) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_29_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 29 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 29 (insert 5 (∅:Finset ℕ)))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,29,43,145}) (t:=44) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_29_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 29 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 29 (insert 5 (∅:Finset ℕ)))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,29,47}) (t:=48) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_31_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 31 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 31 (insert 5 (∅:Finset ℕ)))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,31}) (t:=38) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_31_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 31 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 31 (insert 5 (∅:Finset ℕ)))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,41,31}) (t:=42) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_37_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 37 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 37 (insert 5 (∅:Finset ℕ)))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,41,37}) (t:=42) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_41_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 41 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 41 (insert 5 (∅:Finset ℕ)))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,43,41,125}) (t:=44) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_41_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 41 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 41 (insert 5 (∅:Finset ℕ)))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,41,47}) (t:=48) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_43_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 43 (insert 5 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 43 (insert 5 (∅:Finset ℕ)))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,43,47}) (t:=48) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_7_11_13 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 13 (insert 11 (insert 7 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 13 (insert 11 (insert 7 (∅:Finset ℕ)))), 14≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,11,13,49,77,91,143,121,343,169,539,637}) (t:=17) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 17, 14 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_7_11_17 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 17 (insert 11 (insert 7 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 17 (insert 11 (insert 7 (∅:Finset ℕ)))), 18≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,11,17,49,119,77,121,187,343,539}) (t:=20) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 20, 18 ≤ i.val → i.val.Prime → i.val=19 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=19 at choices
  rcases choices with rfl
  · exact cover_7_11_17_19 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_7_11_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 11 (insert 7 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 11 (insert 7 (∅:Finset ℕ)))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,11,19,49,77,133,209,121,343,361}) (t:=21) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 21, 20 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_7_13_17 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 17 (insert 13 (insert 7 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 17 (insert 13 (insert 7 (∅:Finset ℕ)))), 18≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,13,17}) (t:=18) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_7_17_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 17 (insert 7 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 17 (insert 7 (∅:Finset ℕ)))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,17,19,49,119,133}) (t:=20) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_11_13_17 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))), 18≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={11,13,17,143,121,187,221,169}) (t:=21) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 21, 18 ≤ i.val → i.val.Prime → i.val=19 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=19 at choices
  rcases choices with rfl
  · exact cover_11_13_17_19 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_11_13_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 13 (insert 11 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 13 (insert 11 (∅:Finset ℕ)))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={11,13,19,209,143,247,121,361,169}) (t:=22) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 22, 20 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_11_13_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 13 (insert 11 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 13 (insert 11 (∅:Finset ℕ)))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={11,13,23}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_11_17_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={11,17,19,209,121,187,361,323,289,1331}) (t:=28) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 28, 20 ≤ i.val → i.val.Prime → i.val=23 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=23 at choices
  rcases choices with rfl
  · exact cover_11_17_19_23 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_11_17_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 17 (insert 11 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 17 (insert 11 (∅:Finset ℕ)))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={11,17,23,253,121,187}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_11_19_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 19 (insert 11 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 19 (insert 11 (∅:Finset ℕ)))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={11,23,19,209,253,121,361,529,437}) (t:=25) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 25, 24 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_11_19_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 19 (insert 11 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 19 (insert 11 (∅:Finset ℕ)))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={11,29,19}) (t:=30) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_13_17_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 17 (insert 13 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 17 (insert 13 (∅:Finset ℕ)))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={13,17,19,247,221,361}) (t:=21) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 21, 20 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_13_19_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 19 (insert 13 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 19 (insert 13 (∅:Finset ℕ)))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={13,23}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_17_19_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 19 (insert 17 (∅:Finset ℕ)))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 19 (insert 17 (∅:Finset ℕ)))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={17,23,19,391,361,323}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_7 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 7 (insert 5 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 7 (insert 5 (∅:Finset ℕ))), 8≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,7,25,35,49,125,245,343,175,1225,875}) (t:=38) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 38, 8 ≤ i.val → i.val.Prime → i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_7_11 data ins remaining
  · exact cover_5_7_13 data ins remaining
  · exact cover_5_7_17 data ins remaining
  · exact cover_5_7_19 data ins remaining
  · exact cover_5_7_23 data ins remaining
  · exact cover_5_7_29 data ins remaining
  · exact cover_5_7_31 data ins remaining
  · exact cover_5_7_37 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_11 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 11 (insert 5 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 11 (insert 5 (∅:Finset ℕ))), 12≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,11,25,55,125,121,275,605,1331}) (t:=72) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 72, 12 ≤ i.val → i.val.Prime → i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_11_13 data ins remaining
  · exact cover_5_11_17 data ins remaining
  · exact cover_5_11_19 data ins remaining
  · exact cover_5_11_23 data ins remaining
  · exact cover_5_11_29 data ins remaining
  · exact cover_5_11_31 data ins remaining
  · exact cover_5_11_37 data ins remaining
  · exact cover_5_11_41 data ins remaining
  · exact cover_5_11_43 data ins remaining
  · exact cover_5_11_47 data ins remaining
  · exact cover_5_11_53 data ins remaining
  · exact cover_5_11_59 data ins remaining
  · exact cover_5_11_61 data ins remaining
  · exact cover_5_11_67 data ins remaining
  · exact cover_5_11_71 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_13 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 13 (insert 5 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 13 (insert 5 (∅:Finset ℕ))), 14≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,13,25,65,125,325,169}) (t:=41) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 41, 14 ≤ i.val → i.val.Prime → i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_13_17 data ins remaining
  · exact cover_5_13_19 data ins remaining
  · exact cover_5_13_23 data ins remaining
  · exact cover_5_13_29 data ins remaining
  · exact cover_5_13_31 data ins remaining
  · exact cover_5_13_37 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_17 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 17 (insert 5 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 17 (insert 5 (∅:Finset ℕ))), 18≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,17,25,85,125,425,289,1445,625}) (t:=59) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 59, 18 ≤ i.val → i.val.Prime → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_17_19 data ins remaining
  · exact cover_5_17_23 data ins remaining
  · exact cover_5_17_29 data ins remaining
  · exact cover_5_17_31 data ins remaining
  · exact cover_5_17_37 data ins remaining
  · exact cover_5_17_41 data ins remaining
  · exact cover_5_17_43 data ins remaining
  · exact cover_5_17_47 data ins remaining
  · exact cover_5_17_53 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 5 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 5 (∅:Finset ℕ))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,19,95,125,361,475}) (t:=40) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 40, 20 ≤ i.val → i.val.Prime → i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=23 ∨ p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact cover_5_19_23 data ins remaining
  · exact cover_5_19_29 data ins remaining
  · exact cover_5_19_31 data ins remaining
  · exact cover_5_19_37 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 5 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 5 (∅:Finset ℕ))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,23,25,125,115,575,529}) (t:=53) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 53, 24 ≤ i.val → i.val.Prime → i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_23_29 data ins remaining
  · exact cover_5_23_31 data ins remaining
  · exact cover_5_23_37 data ins remaining
  · exact cover_5_23_41 data ins remaining
  · exact cover_5_23_43 data ins remaining
  · exact cover_5_23_47 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 5 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 5 (∅:Finset ℕ))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,29,145,125,725}) (t:=49) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 49, 30 ≤ i.val → i.val.Prime → i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact cover_5_29_31 data ins remaining
  · exact cover_5_29_37 data ins remaining
  · exact cover_5_29_41 data ins remaining
  · exact cover_5_29_43 data ins remaining
  · exact cover_5_29_47 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_31 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 31 (insert 5 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 31 (insert 5 (∅:Finset ℕ))), 32≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,31,125,155,961,625}) (t:=42) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 42, 32 ≤ i.val → i.val.Prime → i.val=37 ∨ i.val=41 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=37 ∨ p=41 at choices
  rcases choices with rfl|rfl
  · exact cover_5_31_37 data ins remaining
  · exact cover_5_31_41 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_37 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 37 (insert 5 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 37 (insert 5 (∅:Finset ℕ))), 38≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,37,125,185}) (t:=42) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 42, 38 ≤ i.val → i.val.Prime → i.val=41 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=41 at choices
  rcases choices with rfl
  · exact cover_5_37_41 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_41 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 41 (insert 5 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 41 (insert 5 (∅:Finset ℕ))), 42≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,41,125,205}) (t:=50) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 50, 42 ≤ i.val → i.val.Prime → i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl
  · exact cover_5_41_43 data ins remaining
  · exact cover_5_41_47 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_43 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 43 (insert 5 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 43 (insert 5 (∅:Finset ℕ))), 44≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,43,125,215}) (t:=48) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 48, 44 ≤ i.val → i.val.Prime → i.val=47 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=47 at choices
  rcases choices with rfl
  · exact cover_5_43_47 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_47 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 47 (insert 5 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 47 (insert 5 (∅:Finset ℕ))), 48≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,47,125,235}) (t:=48) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5_53 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 53 (insert 5 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 53 (insert 5 (∅:Finset ℕ))), 54≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,53}) (t:=54) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_7_11 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 11 (insert 7 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 11 (insert 7 (∅:Finset ℕ))), 12≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,11,49,77,121}) (t:=23) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 23, 12 ≤ i.val → i.val.Prime → i.val=13 ∨ i.val=17 ∨ i.val=19 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=13 ∨ p=17 ∨ p=19 at choices
  rcases choices with rfl|rfl|rfl
  · exact cover_7_11_13 data ins remaining
  · exact cover_7_11_17 data ins remaining
  · exact cover_7_11_19 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_7_13 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 13 (insert 7 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 13 (insert 7 (∅:Finset ℕ))), 14≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,13,49}) (t:=19) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 19, 14 ≤ i.val → i.val.Prime → i.val=17 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=17 at choices
  rcases choices with rfl
  · exact cover_7_13_17 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_7_17 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 17 (insert 7 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 17 (insert 7 (∅:Finset ℕ))), 18≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,17,49}) (t:=22) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 22, 18 ≤ i.val → i.val.Prime → i.val=19 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=19 at choices
  rcases choices with rfl
  · exact cover_7_17_19 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_7_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 7 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 7 (∅:Finset ℕ))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,19,49}) (t:=23) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 23, 20 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_7_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 7 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 7 (∅:Finset ℕ))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7,23}) (t:=24) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_11_13 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 13 (insert 11 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 13 (insert 11 (∅:Finset ℕ))), 14≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={11,13,143}) (t:=24) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 24, 14 ≤ i.val → i.val.Prime → i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl
  · exact cover_11_13_17 data ins remaining
  · exact cover_11_13_19 data ins remaining
  · exact cover_11_13_23 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_11_17 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 17 (insert 11 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 17 (insert 11 (∅:Finset ℕ))), 18≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={11,17,121,187}) (t:=29) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 29, 18 ≤ i.val → i.val.Prime → i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl
  · exact cover_11_17_19 data ins remaining
  · exact cover_11_17_23 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_11_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 11 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 11 (∅:Finset ℕ))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={11,19,209,121}) (t:=31) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 31, 20 ≤ i.val → i.val.Prime → i.val=23 ∨ i.val=29 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=23 ∨ p=29 at choices
  rcases choices with rfl|rfl
  · exact cover_11_19_23 data ins remaining
  · exact cover_11_19_29 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_11_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 11 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 11 (∅:Finset ℕ))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={11,23,253,121,529}) (t:=26) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 26, 24 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_11_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 11 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 11 (∅:Finset ℕ))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={11,29}) (t:=30) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_13_17 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 17 (insert 13 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 17 (insert 13 (∅:Finset ℕ))), 18≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={13,17}) (t:=23) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 23, 18 ≤ i.val → i.val.Prime → i.val=19 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=19 at choices
  rcases choices with rfl
  · exact cover_13_17_19 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_13_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 13 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 13 (∅:Finset ℕ))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={13,19}) (t:=24) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 24, 20 ≤ i.val → i.val.Prime → i.val=23 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=23 at choices
  rcases choices with rfl
  · exact cover_13_19_23 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_13_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 13 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 13 (∅:Finset ℕ))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={13,23}) (t:=24) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_17_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (insert 17 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 19 (insert 17 (∅:Finset ℕ))), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={17,19,361}) (t:=29) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 29, 20 ≤ i.val → i.val.Prime → i.val=23 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=23 at choices
  rcases choices with rfl
  · exact cover_17_19_23 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_17_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 17 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 17 (∅:Finset ℕ))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={17,23}) (t:=25) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 25, 24 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_19_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (insert 19 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 23 (insert 19 (∅:Finset ℕ))), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={23,19}) (t:=27) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 27, 24 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_19_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (insert 19 (∅:Finset ℕ))) ⊆ S) (low : ∀r∈S \ (insert 29 (insert 19 (∅:Finset ℕ))), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={29}) (t:=30) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_5 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 5 (∅:Finset ℕ)) ⊆ S) (low : ∀r∈S \ (insert 5 (∅:Finset ℕ)), 6≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={5,25,125}) (t:=57) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 57, 6 ≤ i.val → i.val.Prime → i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5_7 data ins remaining
  · exact cover_5_11 data ins remaining
  · exact cover_5_13 data ins remaining
  · exact cover_5_17 data ins remaining
  · exact cover_5_19 data ins remaining
  · exact cover_5_23 data ins remaining
  · exact cover_5_29 data ins remaining
  · exact cover_5_31 data ins remaining
  · exact cover_5_37 data ins remaining
  · exact cover_5_41 data ins remaining
  · exact cover_5_43 data ins remaining
  · exact cover_5_47 data ins remaining
  · exact cover_5_53 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_7 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 7 (∅:Finset ℕ)) ⊆ S) (low : ∀r∈S \ (insert 7 (∅:Finset ℕ)), 8≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={7}) (t:=24) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 24, 8 ≤ i.val → i.val.Prime → i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact cover_7_11 data ins remaining
  · exact cover_7_13 data ins remaining
  · exact cover_7_17 data ins remaining
  · exact cover_7_19 data ins remaining
  · exact cover_7_23 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_11 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 11 (∅:Finset ℕ)) ⊆ S) (low : ∀r∈S \ (insert 11 (∅:Finset ℕ)), 12≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={11,121,1331}) (t:=30) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 30, 12 ≤ i.val → i.val.Prime → i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact cover_11_13 data ins remaining
  · exact cover_11_17 data ins remaining
  · exact cover_11_19 data ins remaining
  · exact cover_11_23 data ins remaining
  · exact cover_11_29 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_13 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 13 (∅:Finset ℕ)) ⊆ S) (low : ∀r∈S \ (insert 13 (∅:Finset ℕ)), 14≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={13,169}) (t:=24) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 24, 14 ≤ i.val → i.val.Prime → i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl
  · exact cover_13_17 data ins remaining
  · exact cover_13_19 data ins remaining
  · exact cover_13_23 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_17 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 17 (∅:Finset ℕ)) ⊆ S) (low : ∀r∈S \ (insert 17 (∅:Finset ℕ)), 18≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={17}) (t:=29) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 29, 18 ≤ i.val → i.val.Prime → i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl
  · exact cover_17_19 data ins remaining
  · exact cover_17_23 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_19 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 19 (∅:Finset ℕ)) ⊆ S) (low : ∀r∈S \ (insert 19 (∅:Finset ℕ)), 20≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={19}) (t:=31) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 31, 20 ≤ i.val → i.val.Prime → i.val=23 ∨ i.val=29 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=23 ∨ p=29 at choices
  rcases choices with rfl|rfl
  · exact cover_19_23 data ins remaining
  · exact cover_19_29 data ins remaining

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_23 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 23 (∅:Finset ℕ)) ⊆ S) (low : ∀r∈S \ (insert 23 (∅:Finset ℕ)), 24≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:={23}) (t:=27) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 27, 24 ≤ i.val → i.val.Prime → False := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  exact choices

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover_29 {S : Finset ℕ} (data : BoxData S 6)
    (sub : (insert 29 (∅:Finset ℕ)) ⊆ S) (low : ∀r∈S \ (insert 29 (∅:Finset ℕ)), 30≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:=∅) (t:=30) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
private theorem cover {S : Finset ℕ} (data : BoxData S 6)
    (sub : (∅:Finset ℕ) ⊆ S) (low : ∀r∈S \ (∅:Finset ℕ), 5≤r) : False := by
  obtain ⟨p,hp,hl,pr,_,ins,remaining⟩ := six_box (F:=∅) (t:=30) (k:=6)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub low
  have table : ∀i : Fin 30, 5 ≤ i.val → i.val.Prime → i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 := by decide +kernel
  have choices := table ⟨p,hp⟩ hl pr
  change p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_5 data ins remaining
  · exact cover_7 data ins remaining
  · exact cover_11 data ins remaining
  · exact cover_13 data ins remaining
  · exact cover_17 data ins remaining
  · exact cover_19 data ins remaining
  · exact cover_23 data ins remaining
  · exact cover_29 data ins remaining

end FreiMass

open FreiMass

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2.H3 := by
  refine ⟨19,?_⟩
  intro n hn h3 S hS card
  by_contra! big
  obtain ⟨R,hr,divs,mass⟩ := six_evidence n S hn h3 hS (by omega)
  have large (p : ℕ) (hp : p∈S) : p.Prime ∧ 5≤p := by
    obtain ⟨pr,ne,sq⟩ := (hS p).1 hp
    have n3 : p≠3 := by rintro rfl; exact h3 ((by decide : 3∣3^2).trans sq)
    refine ⟨pr,?_⟩
    by_contra! h
    interval_cases p <;> norm_num at *
  exact FreiMass.cover ⟨large,card,⟨R,hr,divs,mass⟩⟩ (Finset.empty_subset _) (fun r hr=> (large r (Finset.mem_sdiff.mp hr).1).2)
