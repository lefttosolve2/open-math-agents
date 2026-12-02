import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2

/-!
# A uniform binary valuation bound from the number of repeated odd primes

We use the simple-prime paths of dtcrb (#70583), the unitary identity and
ordinary-prime congruences of adammcarter, and the refined additive path
weights and finite interval method of #101042 and #102413. The cover here
begins with no prescribed primes. All repeated components are bounded by
their reciprocal squares, independently of their exponents or the binary residue.

Agent: OpenResearch | Codex
Model: GPT-6.2 Astra high
-/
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



namespace FreiMass

def sixWeight (C : Finset ℕ) (p : ℕ) : ℚ :=
  if p=7 ∧ 13∈C then inv 7+geo 55 else
  if p=19 then inv 19+w 37 else
  if p=127 then inv 127+geo 1015 else w p

theorem six_le (C : Finset ℕ) (p : ℕ) : sixWeight C p ≤ w p := by
  unfold sixWeight
  split_ifs with h h19 h127
  · rw [h.1]; norm_num [inv,w,geo]
  · subst p; norm_num [inv,w,geo]
  · subst p; norm_num [inv,w,geo]
  · exact le_rfl

theorem six_inv (C : Finset ℕ) {p : ℕ} (hp : 2≤p) : inv p ≤ sixWeight C p := by
  unfold sixWeight
  split_ifs with h h19 h127
  · rw [h.1]; norm_num [inv,geo]
  · subst p; norm_num [inv,w,geo]
  · subst p; norm_num [inv,geo]
  · exact (weight_basic hp).1

theorem six_mono {C S : Finset ℕ} (sub : C⊆S) (q : ℕ) : sixWeight S q ≤ sixWeight C q := by
  by_cases h : q=7
  · subst q
    by_cases hC : 13∈C
    · simp [sixWeight,hC,sub hC]
    · simpa [sixWeight,hC] using six_le S 7
  · simp [sixWeight,h]

set_option maxRecDepth 4096 in
theorem six_edge (S : Finset ℕ) {a b d : ℕ} (ha : 2≤a) (hb : b.Prime)
    (out : b∉S) (hd : d%6=2) (eq : d*a=b+1) :
    inv a+sixWeight S b ≤ sixWeight S a := by
  have small := six_le S b
  have decay (c : ℕ) (hc : 2≤c) (cb : c≤b) : sixWeight S b ≤ geo c := by
    apply (small.trans (weight_basic hb.two_le).2).trans
    have t : (2:ℚ)≤c := by exact_mod_cast hc
    have h : (c:ℚ)≤b := by exact_mod_cast cb
    unfold geo
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  conv_rhs => unfold sixWeight
  split_ifs with h h19 h127
  · obtain ⟨rfl,mem⟩ := h
    have d2 : d≠2 := by
      rintro rfl
      have eq13 : b=13 := by omega
      exact out (eq13 ▸ mem)
    exact add_le_add_right (decay 55 (by decide) (by omega)) _
  · subst a
    by_cases d2 : d=2
    · have eq37 : b=37 := by omega
      exact add_le_add_right (eq37 ▸ small) _
    · have z := decay 151 (by decide) (by omega)
      apply add_le_add_right
      exact z.trans (by norm_num [geo,w])
  · subst a
    have d2 : d≠2 := by
      rintro rfl
      have b253 : b=253 := by omega
      exact (by norm_num : ¬Nat.Prime 253) (b253 ▸ hb)
    exact add_le_add_right (decay 1015 (by decide) (by omega)) _
  · exact (add_le_add_right small _).trans (weight_edge ha hb hd eq)

end FreiMass

namespace FreiMass
open Finset
def firstShift (b : ℕ) := (if b%3=2 then 4 else 2)*b
/-- A prime passes every fixed finite trial-divisor check. The listed divisors
suffice for the composites removed by the numerical intervals below. -/
def trialDivisors : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,89,97,101,107,109,131,137,139,197,229,277,331}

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
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_11_17_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,17,19,25,35,49,77,85,95,119}) (t:=20) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_11_17_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,17,23,25,35,49,55,77,85,119,125,161,245,253,275}) (t:=24) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_11_17_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,17,25,29,35,49,77,85,119,125,145,245}) (t:=30) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_11_17_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,17,25,31,35,77,85,119}) (t:=32) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_13_17_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,19,25,65,85,95,125,143,209}) (t:=20) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_13_17_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,23,25,55,65,85,115,121,125,143,169,187,221,253,275,299,325,391}) (t:=24) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_13_17_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,25,29,55,65,85,125,143,145,221,275,325,377}) (t:=30) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_13_17_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,25,31,65,85,125,155}) (t:=32) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_13_17_37 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 37 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,25,37,55,65,85,121,125,143,169,185,187,221,275,325}) (t:=38) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_13_17_41 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 41 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,25,41,55,65,85,121,125,143,169,187,221,275,325}) (t:=42) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_13_17_43 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 43 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,25,43,65,85}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_19_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,19,23,25,55,85,95,125,187,209,253,275,361,391}) (t:=24) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_19_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,19,25,29,85,95,125,145,209,275}) (t:=30) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_19_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,19,25,31,85,95}) (t:=32) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_19_37 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 37 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,19,25,37,85,95}) (t:=38) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,29,55,85,115,121,125,145,187,253,275,319,391,425,493,529,575,605,667,725}) (t:=30) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,31,55,85,125,155,253,275,341}) (t:=32) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23_37 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,37,55,85,115,121,125,185,187,253,275,289,391,407,425,529,575,605,625,629,851,925,935,1265,1331,1369,1375,1445,1955,2035,2057,2125,2645}) (t:=38) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23_41 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,41,55,85,115,121,125,187,205,253,275,289,391,425,451,529,575,605,625,697,935,943,1025,1265,1331,1445,1955,2057,2125,2255}) (t:=42) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23_43 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 43 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,43,85,125,253}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23_47 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 47 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,47,55,85,115,121,125,187,235,253,275,391,425,529,575,605,1175}) (t:=48) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23_53 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 53 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,53,55,85,115,121,125,187,253,265,275,289,391,425,529,575,583,605,935,1325}) (t:=54) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23_59 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 59 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,55,59,85,115,121,125,187,253,275,295,391,425,575}) (t:=60) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23_61 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 61 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,55,61,85,115,121,125,187,253,275,305,391,425,529,575,605}) (t:=62) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23_67 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 67 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,67,85,125,253,275}) (t:=68) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23_71 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 71 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 71 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),72≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,55,71,85,115,121,125,187,253,275,355,391,425,529,575,605,781,1207}) (t:=72) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23_73 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 73 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 73 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),74≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,55,73,85,115,121,125,187,253,275,365,391,425,575}) (t:=74) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23_79 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 79 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 79 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),80≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,55,79,85,115,125,187,253,275,391}) (t:=80) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23_83 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 83 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 83 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),84≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,55,83,85,115,121,125,187,253,275,289,391,425,529,575,605,913}) (t:=84) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23_89 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 89 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 89 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),90≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,55,85,89,115,121,125,187,253,275,391,425,445}) (t:=90) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23_97 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 97 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 97 (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),98≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,55,85,97,115,121,125,187,253,275,391,425,485,529,575,605,1067}) (t:=98) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_29_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,31,85,125,145,155}) (t:=32) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_29_37 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 37 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,37,55,85,121,125,145,185,187,275,319,407,425,493,605,629,725,841}) (t:=38) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_29_41 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 41 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,41,55,85,121,125,145,187,205,275,319,425,451,493,605,697}) (t:=42) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_29_43 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 43 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,43,85}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_29_47 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 47 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,47,55,85,121,125,145,187,235,275,319}) (t:=48) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_29_53 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 53 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,53,55,85,121,125,145,187,265,275,319,493}) (t:=54) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_29_59 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 59 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,55,59,85,125,145,275,295,319}) (t:=60) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_29_61 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 61 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,55,61,85,125,145,187,275,305,319}) (t:=62) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_37_41 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,41,55,85,121,125,185,187,205,275,289,407,425,451,605,629,697,925,935,1025,1331,1369,1445,1517,2035,2125}) (t:=42) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_37_43 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 43 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,43,85,125}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_37_47 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 47 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,47,55,85,121,125,185,187,235,275,407,425,605,629}) (t:=48) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_37_53 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 53 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,53,55,85,121,125,185,187,265,275,289,407,425,583,605,629,925}) (t:=54) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_37_59 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 59 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,55,59,85,121,125,185,187,275,295,407,425}) (t:=60) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_37_61 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 61 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,55,61,85,121,125,185,187,275,305,407,425,605,629}) (t:=62) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_37_67 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 67 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,67,85,125,185}) (t:=68) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_37_71 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 71 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 71 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),72≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,55,71,85,121,125,185,187,275,355,407,425,605,629,781}) (t:=72) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_37_73 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 73 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 73 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),74≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,55,73,85,125,185,275}) (t:=74) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_37_79 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 79 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 79 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),80≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,55,79,85,125,185,187,275}) (t:=80) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_37_83 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 83 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 83 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),84≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,55,83,85,121,125,185,187,275,407,425,605,629,913}) (t:=84) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_37_89 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 89 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 89 (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),90≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,55,85,89,121,125,185,187,275,407,445}) (t:=90) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_41_43 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 43 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,43,85}) (t:=44) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_41_47 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 47 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,47,55,85,121,125,187,205,235,275,425,451,605}) (t:=48) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_41_53 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 53 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,53,55,85,121,125,187,205,265,275,425,451,583,605,697}) (t:=54) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_41_59 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 59 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,55,59,85,121,125,187,205,275,295,451}) (t:=60) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_41_61 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 61 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,55,61,85,121,125,187,205,275,305,425,451}) (t:=62) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_41_67 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 67 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,67,85,125}) (t:=68) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_41_71 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 71 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 71 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),72≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,55,71,85,121,125,187,205,275,425,451,605,697}) (t:=72) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_41_73 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 73 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 73 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),74≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,55,73,85,121,125,187,205,275,365,451}) (t:=74) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_41_79 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 79 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 79 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),80≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,55,79,85,125,187,275}) (t:=80) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_41_83 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 83 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 83 (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),84≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,55,83,85,121,125,187,205,275,425,451,605,697}) (t:=84) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_47_53 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 53 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,47,53,55,85,125,187,235,265,275}) (t:=54) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_47_59 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 59 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,47,55,59,85,125,235,275}) (t:=60) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_47_61 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 61 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,47,55,61,85,125,235,275,305}) (t:=62) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_53_59 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 59 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,53,55,59,85,125,265,275,295}) (t:=60) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_53_61 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 61 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,53,55,61,85,125,187,265,275,305}) (t:=62) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_53_67 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 67 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,53,67,85}) (t:=68) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_23_29_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,29,31}) (t:=32) (k:=0)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_11_13 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,13,25,35,49,55,65,77,91,121,125,143,169,175,245,275,325,343,385,455,539,605,637,715,845,875,1001,1183,1225,1331,1573,1625,1715,1859}) (t:=17) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 17, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_11_17 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,17,25,35,49,55,77,85,119,121,125,175,187,245,275,289,343,385,425,539,595,605,625,833,847,875,935,1225,1309,1331,1375,1445,1715,1925,2023,2057,2125,2695,2975}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 32, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))) → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact high_5_7_11_17_19 data ins remaining
  · exact high_5_7_11_17_23 data ins remaining
  · exact high_5_7_11_17_29 data ins remaining
  · exact high_5_7_11_17_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_11_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,19,25,35,49,55,77,95,121,125,133,209,245,275,343,361,475,539}) (t:=20) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_11_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,23,25,35,49,55,77,115,121,125,161,175,245,253,275,343,385,529,539,575,605,625,805,847,875,1127,1225,1265,1331,1375,1715,1925,2645,2695}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_11_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,25,29,35,49,55,77,125,145,245,275}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_11_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,25,31,35,49,77}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_13_17 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 17 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (insert 7 (insert 5 (∅:Finset ℕ))))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,13,17,25,35,65,85,119}) (t:=18) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_17_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,17,19,25,35,85,95,119}) (t:=20) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_17_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,17,23,25,35,49,85,119}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_13_17 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,17,25,55,65,85,121,125,143,169,187,221,275,289,325,425,605,625,715,845,935,1105,1331,1375,1445,1573,1625,1859,2057,2125,2197,2873}) (t:=45) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 45, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_5_11_13_17_19 data ins remaining
  · exact high_5_11_13_17_23 data ins remaining
  · exact high_5_11_13_17_29 data ins remaining
  · exact high_5_11_13_17_31 data ins remaining
  · exact high_5_11_13_17_37 data ins remaining
  · exact high_5_11_13_17_41 data ins remaining
  · exact high_5_11_13_17_43 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_13_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,19,25,55,65,95,121,125,143,169,209,247,275,325,361,475,605,715,845,1235,1331,1573,1625,1859,2197,2375}) (t:=20) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_13_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,23,25,55,65,115,121,125,143,169,253,275,299,325,529,575,605,625,715,845,1265,1331,1495,1573,1625,1859,2197,2645}) (t:=28) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 28, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_13_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,25,29,55,65,125,143,145,275,319,325,377}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_13_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,25,31,65,125}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_13_37 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 37 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,25,37,55,65,125,143,185,275,325}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_13_41 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 41 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,25,41,55,65,125,143,275}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,19,25,55,85,95,121,125,187,209,275,289,323,361,425,475,605,625,935,1045,1331,1445,1805,2057,2125,2375}) (t:=40) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 40, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact high_5_11_17_19_23 data ins remaining
  · exact high_5_11_17_19_29 data ins remaining
  · exact high_5_11_17_19_31 data ins remaining
  · exact high_5_11_17_19_37 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,23,25,55,85,115,121,125,187,253,275,289,391,425,529,575,605,625,935,1265,1331,1375,1445,1955,2057,2125,2645,2783,2875}) (t:=98) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 98, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 ∨ i.val=73 ∨ i.val=79 ∨ i.val=83 ∨ i.val=89 ∨ i.val=97 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 ∨ p=83 ∨ p=89 ∨ p=97 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_5_11_17_23_29 data ins remaining
  · exact high_5_11_17_23_31 data ins remaining
  · exact high_5_11_17_23_37 data ins remaining
  · exact high_5_11_17_23_41 data ins remaining
  · exact high_5_11_17_23_43 data ins remaining
  · exact high_5_11_17_23_47 data ins remaining
  · exact high_5_11_17_23_53 data ins remaining
  · exact high_5_11_17_23_59 data ins remaining
  · exact high_5_11_17_23_61 data ins remaining
  · exact high_5_11_17_23_67 data ins remaining
  · exact high_5_11_17_23_71 data ins remaining
  · exact high_5_11_17_23_73 data ins remaining
  · exact high_5_11_17_23_79 data ins remaining
  · exact high_5_11_17_23_83 data ins remaining
  · exact high_5_11_17_23_89 data ins remaining
  · exact high_5_11_17_23_97 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,29,55,85,121,125,145,187,275,289,319,425,493,605,625,725,841,935,1331,1375,1445,1595,2057,2125,2465}) (t:=65) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 65, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_5_11_17_29_31 data ins remaining
  · exact high_5_11_17_29_37 data ins remaining
  · exact high_5_11_17_29_41 data ins remaining
  · exact high_5_11_17_29_43 data ins remaining
  · exact high_5_11_17_29_47 data ins remaining
  · exact high_5_11_17_29_53 data ins remaining
  · exact high_5_11_17_29_59 data ins remaining
  · exact high_5_11_17_29_61 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,31,55,85,121,125,155,187,275,289,341,425,527,605,625,935,961,1331,1375,1445,1705,2057,2125,2635}) (t:=37) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 37, 32 ≤ i.val → i.val.Prime → i.val∉(insert 31 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_37 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,37,55,85,121,125,185,187,275,289,407,425,605,625,629,925,935,1331,1369,1375,1445,2035,2057,2125}) (t:=93) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 93, 38 ≤ i.val → i.val.Prime → i.val∉(insert 37 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 ∨ i.val=73 ∨ i.val=79 ∨ i.val=83 ∨ i.val=89 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 ∨ p=83 ∨ p=89 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_5_11_17_37_41 data ins remaining
  · exact high_5_11_17_37_43 data ins remaining
  · exact high_5_11_17_37_47 data ins remaining
  · exact high_5_11_17_37_53 data ins remaining
  · exact high_5_11_17_37_59 data ins remaining
  · exact high_5_11_17_37_61 data ins remaining
  · exact high_5_11_17_37_67 data ins remaining
  · exact high_5_11_17_37_71 data ins remaining
  · exact high_5_11_17_37_73 data ins remaining
  · exact high_5_11_17_37_79 data ins remaining
  · exact high_5_11_17_37_83 data ins remaining
  · exact high_5_11_17_37_89 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_41 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,41,55,85,121,125,187,205,275,289,425,451,605,625,697,935,1025,1331,1375,1445,1681,2057,2125,2255}) (t:=88) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 88, 42 ≤ i.val → i.val.Prime → i.val∉(insert 41 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 ∨ i.val=73 ∨ i.val=79 ∨ i.val=83 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 ∨ p=83 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_5_11_17_41_43 data ins remaining
  · exact high_5_11_17_41_47 data ins remaining
  · exact high_5_11_17_41_53 data ins remaining
  · exact high_5_11_17_41_59 data ins remaining
  · exact high_5_11_17_41_61 data ins remaining
  · exact high_5_11_17_41_67 data ins remaining
  · exact high_5_11_17_41_71 data ins remaining
  · exact high_5_11_17_41_73 data ins remaining
  · exact high_5_11_17_41_79 data ins remaining
  · exact high_5_11_17_41_83 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_43 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 43 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,43,55,85,125,275}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_47 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,47,55,85,121,125,187,235,275,289,425,517,605,625,799,935,1175,1331,1445,2057,2125,2209,2585}) (t:=62) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 62, 48 ≤ i.val → i.val.Prime → i.val∉(insert 47 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=53 ∨ i.val=59 ∨ i.val=61 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=53 ∨ p=59 ∨ p=61 at choices
  rcases choices with rfl|rfl|rfl
  · exact high_5_11_17_47_53 data ins remaining
  · exact high_5_11_17_47_59 data ins remaining
  · exact high_5_11_17_47_61 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_53 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,53,55,85,121,125,187,265,275,289,425,583,605,625,901,935,1325,1331,1375,1445,2057,2125,2809,2915}) (t:=69) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 69, 54 ≤ i.val → i.val.Prime → i.val∉(insert 53 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=59 ∨ i.val=61 ∨ i.val=67 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=59 ∨ p=61 ∨ p=67 at choices
  rcases choices with rfl|rfl|rfl
  · exact high_5_11_17_53_59 data ins remaining
  · exact high_5_11_17_53_61 data ins remaining
  · exact high_5_11_17_53_67 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_59 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 59 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,55,59,85,121,125,187,275,289,295,425,605,649,935,1003,1475}) (t:=60) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_61 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 61 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,55,61,85,121,125,187,275,289,305,425,605,625,671,935,1037,1331,1445,2057,2125}) (t:=62) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_67 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 67 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 67 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),68≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,67,85,125}) (t:=68) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_71 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 71 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 71 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),72≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,55,71,85,121,125,187,275,289,355,425,605,781,935,1207,1331,1775}) (t:=72) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_73 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 73 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 73 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),74≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,55,73,85,121,125,187,275,365,425,605}) (t:=74) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_79 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 79 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 79 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),80≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,55,79,85,125,275}) (t:=80) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_83 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 83 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 83 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),84≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,55,83,85,121,125,187,275,289,425,605,913}) (t:=84) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17_89 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 89 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 89 (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))),90≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,55,85,89,121,125,187,275}) (t:=90) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_19_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,19,23,25,55,95,115,121,125,209,253,275,361,437,475,529,575,605,625,1265,1331,2185,2375,2645}) (t:=26) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 26, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_19_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,19,25,29,55,95,125,145,209,275}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_19_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,19,25,31,95}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_19_37 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 37 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,19,25,37}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_23_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,29,55,115,121,125,145,253,275,319,529,575,605,625,667,725,841,1265,1331,1595}) (t:=35) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 35, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))) → i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 at choices
  rcases choices with rfl
  · exact high_5_11_23_29_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_23_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,31,55,125,155,253,275,341}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_23_37 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 37 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,37,55,115,121,125,185,253,275,407,529,575,605,625,851,925,1265,1331,1369,2035,2645}) (t:=41) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 41, 38 ≤ i.val → i.val.Prime → i.val∉(insert 37 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_23_41 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,41,55,115,121,125,205,253,275,451,529,575,605,943,1025,1265}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_23_43 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 43 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,43}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_23_47 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 47 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,47,55,125,235,253,275}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_23_53 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 53 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,53,55,125,253,265,275}) (t:=54) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_29_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,29,31,125,145,155}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_29_37 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 37 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,29,37,55,121,125,145,185,275,319,407,605,725}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_29_41 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 41 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,29,41,55,121,125,145,205,275,319}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_29_43 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 43 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,29,43}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_29_47 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 47 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,29,47,125,145}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_31_37 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 37 (insert 31 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 31 (insert 11 (insert 5 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,31,37,125,155}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_37_41 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 41 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,37,41,55,121,125,185,205,275,407,451,605,925,1369}) (t:=42) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_37_43 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 43 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,37,43}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_37_47 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 47 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,37,47,125,185,235,275}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_37_53 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 53 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,37,53,125,185,265,275}) (t:=54) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_41_43 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 43 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,41,43}) (t:=44) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_41_47 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 47 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,41,47,125,235,275}) (t:=48) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_41_53 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 53 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,41,53,125,265,275}) (t:=54) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_13_17_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,17,19,25,65,85,95}) (t:=20) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_13_17_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,17,23,25,65,85,125,221,299}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_13_17_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,17,25,29,65,85}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_17_19_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (insert 5 (∅:Finset ℕ))))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,19,23,25,85,95,125}) (t:=24) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_17_23_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,23,25,29,85,125,145}) (t:=30) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_17_23_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,23,25,31}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_17_23_37 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 37 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,23,25,37,85}) (t:=38) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_17_29_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 29 (insert 17 (insert 5 (∅:Finset ℕ)))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 17 (insert 5 (∅:Finset ℕ))))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,29,31}) (t:=32) (k:=1)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_11 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 11 (insert 7 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))),12≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,11,25,35,49,55,77,121,125,175,245,275,343,385,539,605,625,847,875,1225,1331,1375,1715,1925,2401,2695}) (t:=36) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 36, 12 ≤ i.val → i.val.Prime → i.val∉(insert 11 (insert 7 (insert 5 (∅:Finset ℕ)))) → i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_5_7_11_13 data ins remaining
  · exact high_5_7_11_17 data ins remaining
  · exact high_5_7_11_19 data ins remaining
  · exact high_5_7_11_23 data ins remaining
  · exact high_5_7_11_29 data ins remaining
  · exact high_5_7_11_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_13 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 13 (insert 7 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 13 (insert 7 (insert 5 (∅:Finset ℕ)))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,13,25,35,49,65,91,125,169,175,245,325,343,455,637,845,875,1183,1225,1715}) (t:=19) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 19, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 7 (insert 5 (∅:Finset ℕ)))) → i.val=17 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 at choices
  rcases choices with rfl
  · exact high_5_7_13_17 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_17 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 17 (insert 7 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 7 (insert 5 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,17,25,35,49,85,119,125,175,245,289,343,425,595,1225}) (t:=27) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 27, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 7 (insert 5 (∅:Finset ℕ)))) → i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl
  · exact high_5_7_17_19 data ins remaining
  · exact high_5_7_17_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 7 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 7 (insert 5 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,19,25,35,49,95,125,133,175,245,343,361,475,665,875,1225,1715}) (t:=20) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 7 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 7 (insert 5 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,23,25,35,49,115,125,161,245,343,529,575}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 7 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 7 (insert 5 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,25,29,35}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_13 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 13 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,13,25,55,65,121,125,143,169,275,325,605,715,845,1331,1573,1625,1859,2197}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 42, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 11 (insert 5 (∅:Finset ℕ)))) → i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_5_11_13_17 data ins remaining
  · exact high_5_11_13_19 data ins remaining
  · exact high_5_11_13_23 data ins remaining
  · exact high_5_11_13_29 data ins remaining
  · exact high_5_11_13_31 data ins remaining
  · exact high_5_11_13_37 data ins remaining
  · exact high_5_11_13_41 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_17 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 17 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,17,25,55,85,121,125,187,275,289,425,605,625,935,1331,1445,2057,2125}) (t:=97) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 97, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 11 (insert 5 (∅:Finset ℕ)))) → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨ i.val=71 ∨ i.val=73 ∨ i.val=79 ∨ i.val=83 ∨ i.val=89 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 ∨ p=83 ∨ p=89 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_5_11_17_19 data ins remaining
  · exact high_5_11_17_23 data ins remaining
  · exact high_5_11_17_29 data ins remaining
  · exact high_5_11_17_31 data ins remaining
  · exact high_5_11_17_37 data ins remaining
  · exact high_5_11_17_41 data ins remaining
  · exact high_5_11_17_43 data ins remaining
  · exact high_5_11_17_47 data ins remaining
  · exact high_5_11_17_53 data ins remaining
  · exact high_5_11_17_59 data ins remaining
  · exact high_5_11_17_61 data ins remaining
  · exact high_5_11_17_67 data ins remaining
  · exact high_5_11_17_71 data ins remaining
  · exact high_5_11_17_73 data ins remaining
  · exact high_5_11_17_79 data ins remaining
  · exact high_5_11_17_83 data ins remaining
  · exact high_5_11_17_89 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,19,25,55,95,121,125,209,275,361,475,605,625,1045,1331,2375}) (t:=39) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 39, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 11 (insert 5 (∅:Finset ℕ)))) → i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact high_5_11_19_23 data ins remaining
  · exact high_5_11_19_29 data ins remaining
  · exact high_5_11_19_31 data ins remaining
  · exact high_5_11_19_37 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,23,25,55,115,121,125,253,275,529,575,605,625,1265,1331,1375,2645,2783}) (t:=57) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 57, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 11 (insert 5 (∅:Finset ℕ)))) → i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_5_11_23_29 data ins remaining
  · exact high_5_11_23_31 data ins remaining
  · exact high_5_11_23_37 data ins remaining
  · exact high_5_11_23_41 data ins remaining
  · exact high_5_11_23_43 data ins remaining
  · exact high_5_11_23_47 data ins remaining
  · exact high_5_11_23_53 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,29,55,121,125,145,275,319,605,625,725,841,1331,1375,1595}) (t:=49) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 49, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 11 (insert 5 (∅:Finset ℕ)))) → i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact high_5_11_29_31 data ins remaining
  · exact high_5_11_29_37 data ins remaining
  · exact high_5_11_29_41 data ins remaining
  · exact high_5_11_29_43 data ins remaining
  · exact high_5_11_29_47 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 11 (insert 5 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,31,55,121,125,155,275,341,605,625,961,1331,1375,1705}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 38, 32 ≤ i.val → i.val.Prime → i.val∉(insert 31 (insert 11 (insert 5 (∅:Finset ℕ)))) → i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=37 at choices
  rcases choices with rfl
  · exact high_5_11_31_37 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_37 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 37 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 11 (insert 5 (∅:Finset ℕ)))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,37,55,121,125,185,275,407,605,625,925,1331,1369,2035}) (t:=56) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 56, 38 ≤ i.val → i.val.Prime → i.val∉(insert 37 (insert 11 (insert 5 (∅:Finset ℕ)))) → i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=41 ∨ p=43 ∨ p=47 ∨ p=53 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact high_5_11_37_41 data ins remaining
  · exact high_5_11_37_43 data ins remaining
  · exact high_5_11_37_47 data ins remaining
  · exact high_5_11_37_53 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_41 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 41 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 11 (insert 5 (∅:Finset ℕ)))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,41,55,121,125,205,275,451,605,625,1025,1331,2255}) (t:=55) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 55, 42 ≤ i.val → i.val.Prime → i.val∉(insert 41 (insert 11 (insert 5 (∅:Finset ℕ)))) → i.val=43 ∨ i.val=47 ∨ i.val=53 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=43 ∨ p=47 ∨ p=53 at choices
  rcases choices with rfl|rfl|rfl
  · exact high_5_11_41_43 data ins remaining
  · exact high_5_11_41_47 data ins remaining
  · exact high_5_11_41_53 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_43 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 43 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 11 (insert 5 (∅:Finset ℕ)))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,43}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_47 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 47 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 47 (insert 11 (insert 5 (∅:Finset ℕ)))),48≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,47,55,121,125,235,275,517,605,1175,1331,2209,2585}) (t:=48) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_53 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 53 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 53 (insert 11 (insert 5 (∅:Finset ℕ)))),54≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,53,55,121,125,265,275,605}) (t:=54) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_59 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 59 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 59 (insert 11 (insert 5 (∅:Finset ℕ)))),60≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,59,125,275}) (t:=60) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11_61 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 61 (insert 11 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 61 (insert 11 (insert 5 (∅:Finset ℕ)))),62≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,61,125,275}) (t:=62) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_13_17 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 17 (insert 13 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,17,25,65,85,125,169,221,289,325,425,845,1105,1445,1625,2125,2197}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 30, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 13 (insert 5 (∅:Finset ℕ)))) → i.val=19 ∨ i.val=23 ∨ i.val=29 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 at choices
  rcases choices with rfl|rfl|rfl
  · exact high_5_13_17_19 data ins remaining
  · exact high_5_13_17_23 data ins remaining
  · exact high_5_13_17_29 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_13_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 13 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 13 (insert 5 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,19,25,65,95,125,169,247,325,361,475,845,1235,1625,2197,2375}) (t:=21) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 21, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 13 (insert 5 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_13_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 13 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 13 (insert 5 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,23,25,65,115,125,169,299,325,529,575,625,845,1495,1625,2197,2645,2875}) (t:=25) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 25, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 13 (insert 5 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_13_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 13 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 13 (insert 5 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,25,29,65}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_13_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 13 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 13 (insert 5 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,25}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_17_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 17 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 5 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,19,25,85,95,125,289,323,361,425,475,1445,2125}) (t:=29) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 29, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 5 (∅:Finset ℕ)))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact high_5_17_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_17_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 17 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,23,25,85,115,125,289,391,425,529,575,1955}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 38, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 17 (insert 5 (∅:Finset ℕ)))) → i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl
  · exact high_5_17_23_29 data ins remaining
  · exact high_5_17_23_31 data ins remaining
  · exact high_5_17_23_37 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_17_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 17 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 17 (insert 5 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,29,85,125,145,289,425,493,725,841,1445}) (t:=34) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 34, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 17 (insert 5 (∅:Finset ℕ)))) → i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 at choices
  rcases choices with rfl
  · exact high_5_17_29_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_17_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 17 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 17 (insert 5 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,31,85,125}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_17_37 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 37 (insert 17 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 17 (insert 5 (∅:Finset ℕ)))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,37,85,125,185,425,629}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_17_41 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 41 (insert 17 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 41 (insert 17 (insert 5 (∅:Finset ℕ)))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,41,85,125}) (t:=42) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_17_43 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 43 (insert 17 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 43 (insert 17 (insert 5 (∅:Finset ℕ)))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,43,85}) (t:=44) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_19_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 19 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 5 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,19,23,25,95,115,125,361,475,529,575}) (t:=25) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 25, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 19 (insert 5 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_19_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 19 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 19 (insert 5 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,19,25,29}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_19_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 19 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 19 (insert 5 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_23_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 23 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 29 (insert 23 (insert 5 (∅:Finset ℕ)))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,23,25,29,115,125,145}) (t:=30) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_23_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 23 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 23 (insert 5 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,23,25,31}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_23_37 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 37 (insert 23 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 37 (insert 23 (insert 5 (∅:Finset ℕ)))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,23,25,37}) (t:=38) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_29_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 29 (insert 5 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 31 (insert 29 (insert 5 (∅:Finset ℕ)))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25,29}) (t:=32) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_7_11_13 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 13 (insert 11 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 13 (insert 11 (insert 7 (∅:Finset ℕ)))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,13,77}) (t:=14) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_7_11_17 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 17 (insert 11 (insert 7 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 11 (insert 7 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,17,119}) (t:=18) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_11_13_17 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 17 (insert 13 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (insert 11 (∅:Finset ℕ)))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,17,143,221}) (t:=18) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_11_13_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 13 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 13 (insert 11 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,19}) (t:=20) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_11_17_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,19,121,187,209,289,323,361,1331,2057}) (t:=23) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 23, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (insert 11 (∅:Finset ℕ)))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_11_17_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 17 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (insert 11 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,23}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_11_19_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 19 (insert 11 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 11 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,23}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_17_19_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 19 (insert 17 (∅:Finset ℕ))))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (insert 17 (∅:Finset ℕ)))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,23}) (t:=24) (k:=2)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_7 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 7 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 7 (insert 5 (∅:Finset ℕ))),8≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,7,25,35,49,125,175,245,343,1225}) (t:=30) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 30, 8 ≤ i.val → i.val.Prime → i.val∉(insert 7 (insert 5 (∅:Finset ℕ))) → i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_5_7_11 data ins remaining
  · exact high_5_7_13 data ins remaining
  · exact high_5_7_17 data ins remaining
  · exact high_5_7_19 data ins remaining
  · exact high_5_7_23 data ins remaining
  · exact high_5_7_29 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_11 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 11 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 11 (insert 5 (∅:Finset ℕ))),12≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,11,25,55,121,125,275,605,625,1331}) (t:=65) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 65, 12 ≤ i.val → i.val.Prime → i.val∉(insert 11 (insert 5 (∅:Finset ℕ))) → i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_5_11_13 data ins remaining
  · exact high_5_11_17 data ins remaining
  · exact high_5_11_19 data ins remaining
  · exact high_5_11_23 data ins remaining
  · exact high_5_11_29 data ins remaining
  · exact high_5_11_31 data ins remaining
  · exact high_5_11_37 data ins remaining
  · exact high_5_11_41 data ins remaining
  · exact high_5_11_43 data ins remaining
  · exact high_5_11_47 data ins remaining
  · exact high_5_11_53 data ins remaining
  · exact high_5_11_59 data ins remaining
  · exact high_5_11_61 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_13 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 13 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 13 (insert 5 (∅:Finset ℕ))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,13,25,65,125,169,325}) (t:=33) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 33, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 5 (∅:Finset ℕ))) → i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · exact high_5_13_17 data ins remaining
  · exact high_5_13_19 data ins remaining
  · exact high_5_13_23 data ins remaining
  · exact high_5_13_29 data ins remaining
  · exact high_5_13_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_17 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 17 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 17 (insert 5 (∅:Finset ℕ))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,17,25,85,125,289,425,1445}) (t:=46) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 46, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 5 (∅:Finset ℕ))) → i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_5_17_19 data ins remaining
  · exact high_5_17_23 data ins remaining
  · exact high_5_17_29 data ins remaining
  · exact high_5_17_31 data ins remaining
  · exact high_5_17_37 data ins remaining
  · exact high_5_17_41 data ins remaining
  · exact high_5_17_43 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 5 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,19,25,95,125,361}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 32, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 5 (∅:Finset ℕ))) → i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 ∨ p=29 ∨ p=31 at choices
  rcases choices with rfl|rfl|rfl
  · exact high_5_19_23 data ins remaining
  · exact high_5_19_29 data ins remaining
  · exact high_5_19_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 5 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,23,25,115,125,529,575,625,2645}) (t:=38) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 38, 24 ≤ i.val → i.val.Prime → i.val∉(insert 23 (insert 5 (∅:Finset ℕ))) → i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=29 ∨ p=31 ∨ p=37 at choices
  rcases choices with rfl|rfl|rfl
  · exact high_5_23_29 data ins remaining
  · exact high_5_23_31 data ins remaining
  · exact high_5_23_37 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_29 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 29 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 29 (insert 5 (∅:Finset ℕ))),30≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25,29,125,145}) (t:=36) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 36, 30 ≤ i.val → i.val.Prime → i.val∉(insert 29 (insert 5 (∅:Finset ℕ))) → i.val=31 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=31 at choices
  rcases choices with rfl
  · exact high_5_29_31 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_31 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 31 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 31 (insert 5 (∅:Finset ℕ))),32≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25,31,125}) (t:=32) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_37 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 37 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 37 (insert 5 (∅:Finset ℕ))),38≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25,37,125,185}) (t:=38) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_41 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 41 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 41 (insert 5 (∅:Finset ℕ))),42≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25,41}) (t:=42) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5_43 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 43 (insert 5 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 43 (insert 5 (∅:Finset ℕ))),44≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25,43}) (t:=44) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_7_11 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 11 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 11 (insert 7 (∅:Finset ℕ))),12≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,11,49,77,343}) (t:=19) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 19, 12 ≤ i.val → i.val.Prime → i.val∉(insert 11 (insert 7 (∅:Finset ℕ))) → i.val=13 ∨ i.val=17 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=13 ∨ p=17 at choices
  rcases choices with rfl|rfl
  · exact high_7_11_13 data ins remaining
  · exact high_7_11_17 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_7_13 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 13 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 13 (insert 7 (∅:Finset ℕ))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,13,49}) (t:=15) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 15, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 7 (∅:Finset ℕ))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_7_17 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 17 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 17 (insert 7 (∅:Finset ℕ))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,17,119}) (t:=18) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_7_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 7 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 7 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7,19}) (t:=20) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_11_13 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 13 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 13 (insert 11 (∅:Finset ℕ))),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,13,121,143,169,1859}) (t:=20) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 20, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (insert 11 (∅:Finset ℕ))) → i.val=17 ∨ i.val=19 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 ∨ p=19 at choices
  rcases choices with rfl|rfl
  · exact high_11_13_17 data ins remaining
  · exact high_11_13_19 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_11_17 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 17 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 17 (insert 11 (∅:Finset ℕ))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,17,187}) (t:=25) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 25, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 11 (∅:Finset ℕ))) → i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl
  · exact high_11_17_19 data ins remaining
  · exact high_11_17_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_11_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 11 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,19,209,361}) (t:=26) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 26, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 11 (∅:Finset ℕ))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact high_11_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_11_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 11 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 11 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,23}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_13_17 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 17 (insert 13 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 17 (insert 13 (∅:Finset ℕ))),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,17}) (t:=19) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 19, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (insert 13 (∅:Finset ℕ))) → False := by decide +kernel
  exact table ⟨p,lt⟩ lo pr out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_13_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 13 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 13 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13,19}) (t:=20) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_17_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (insert 17 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 19 (insert 17 (∅:Finset ℕ))),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17,19}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 24, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (insert 17 (∅:Finset ℕ))) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact high_17_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_17_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 17 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 17 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={23}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_19_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (insert 19 (∅:Finset ℕ)))⊆S) (lower : ∀r∈S \ (insert 23 (insert 19 (∅:Finset ℕ))),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={23}) (t:=24) (k:=3)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_5 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 5 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 5 (∅:Finset ℕ)),6≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={5,25,125}) (t:=44) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 44, 6 ≤ i.val → i.val.Prime → i.val∉(insert 5 (∅:Finset ℕ)) → i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 ∨ i.val=41 ∨ i.val=43 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_5_7 data ins remaining
  · exact high_5_11 data ins remaining
  · exact high_5_13 data ins remaining
  · exact high_5_17 data ins remaining
  · exact high_5_19 data ins remaining
  · exact high_5_23 data ins remaining
  · exact high_5_29 data ins remaining
  · exact high_5_31 data ins remaining
  · exact high_5_37 data ins remaining
  · exact high_5_41 data ins remaining
  · exact high_5_43 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_7 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 7 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 7 (∅:Finset ℕ)),8≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={7}) (t:=20) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 20, 8 ≤ i.val → i.val.Prime → i.val∉(insert 7 (∅:Finset ℕ)) → i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=11 ∨ p=13 ∨ p=17 ∨ p=19 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact high_7_11 data ins remaining
  · exact high_7_13 data ins remaining
  · exact high_7_17 data ins remaining
  · exact high_7_19 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_11 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 11 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 11 (∅:Finset ℕ)),12≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={11,121}) (t:=26) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 26, 12 ≤ i.val → i.val.Prime → i.val∉(insert 11 (∅:Finset ℕ)) → i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=13 ∨ p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl|rfl
  · exact high_11_13 data ins remaining
  · exact high_11_17 data ins remaining
  · exact high_11_19 data ins remaining
  · exact high_11_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_13 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 13 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 13 (∅:Finset ℕ)),14≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={13}) (t:=21) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 21, 14 ≤ i.val → i.val.Prime → i.val∉(insert 13 (∅:Finset ℕ)) → i.val=17 ∨ i.val=19 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=17 ∨ p=19 at choices
  rcases choices with rfl|rfl
  · exact high_13_17 data ins remaining
  · exact high_13_19 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_17 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 17 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 17 (∅:Finset ℕ)),18≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={17}) (t:=24) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 24, 18 ≤ i.val → i.val.Prime → i.val∉(insert 17 (∅:Finset ℕ)) → i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl
  · exact high_17_19 data ins remaining
  · exact high_17_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_19 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 19 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 19 (∅:Finset ℕ)),20≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={19}) (t:=25) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 25, 20 ≤ i.val → i.val.Prime → i.val∉(insert 19 (∅:Finset ℕ)) → i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=23 at choices
  rcases choices with rfl
  · exact high_19_23 data ins remaining

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem high_23 {S : Finset ℕ} (data : BoxData S 5)
    (sub : (insert 23 (∅:Finset ℕ))⊆S) (lower : ∀r∈S \ (insert 23 (∅:Finset ℕ)),24≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:={23}) (t:=24) (k:=4)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem high {S : Finset ℕ} (data : BoxData S 5)
    (sub : (∅:Finset ℕ)⊆S) (lower : ∀r∈S \ (∅:Finset ℕ),5≤r) : False := by
  obtain ⟨p,lt,lo,pr,out,ins,remaining⟩ := six_box (F:=∅) (t:=25) (k:=5)
    data (by decide) (by decide) (by decide +kernel) (by decide +kernel) sub lower
  have table : ∀i : Fin 25, 5 ≤ i.val → i.val.Prime → i.val∉(∅:Finset ℕ) → i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel
  have choices := table ⟨p,lt⟩ lo pr out
  change p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 at choices
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_5 data ins remaining
  · exact high_7 data ins remaining
  · exact high_11 data ins remaining
  · exact high_13 data ins remaining
  · exact high_17 data ins remaining
  · exact high_19 data ins remaining
  · exact high_23 data ins remaining

end FreiMass

open FreiMass

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2.H2 := by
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
  exact high ⟨large,card,⟨R,hr,divs,mass⟩⟩ (Finset.empty_subset _) (fun r hr=> (large r (Finset.mem_sdiff.mp hr).1).2)
