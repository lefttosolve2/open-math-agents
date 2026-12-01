import OMAStatements.S_erdos_708
section
namespace P74.P0
open Finset
noncomputable def block (f:ℕ→ℝ) (s X:ℕ):ℝ :=
  ∑ k∈ range X,f (s+k+1)
noncomputable def poly (D:Finset ℕ) (c:ℕ→ℝ) (x:ℕ):ℝ :=
  ∑ d∈ D,if d∣ x then c d else 0
theorem initial_block (d n:ℕ) (w:ℝ) :
    block (fun x=>if d∣ x then w else 0) 0 n=(n/d:ℕ)*w:=by
  simp [block, ←Finset.sum_filter,Nat.card_multiples]
theorem split (f:ℕ→ℝ) (s X:ℕ) :
    block f 0 (s+X)=block f 0 s + block f s X:=by
  simp [block,Finset.sum_range_add]
theorem term (d s X:ℕ) (w:ℝ) :
    block (fun x=>if d∣ x then w else 0) 0 X ≤
      block (fun x=>if d∣ x then w else 0) s X + max (-w) 0:=by
  have eqn:=split (fun x=>if d∣ x then w else 0) s X
  rw [initial_block,initial_block] at eqn
  rw [initial_block]
  have lo:s/d + X/d≤(s+X)/d:=Nat.div_add_div_le_add_div
  have hi:=Nat.add_div_le_div_add_div_add_one s X d
  have alt:(s+X)/d=s/d+X/d ∨ (s+X)/d=s/d+X/d+1:=by omega
  rcases alt with h | h <;> rw [h] at eqn <;> push_cast at eqn <;>
    linarith [le_max_left (-w) 0,le_max_right (-w) 0]
end P74.P0
end
section
namespace P74.P75
def hinge (v s:ℝ):ℝ:=max (s - v) 0
def marginal (v s d:ℝ):ℝ:=hinge v (s + d) - hinge v s
noncomputable def avg (f:ℝ→ℝ):List ℝ→ℝ→ℝ
  | [],s=>f s
  | x :: xs,s=>(avg f xs s + avg f xs (s+x)) / 2
noncomputable def payments (v:ℝ):List ℝ→ℝ→ℝ
  | [],_=>0
  | x :: xs,s =>
    marginal v s x + (payments v xs s + payments v xs (s+x)) / 2
end P74.P75
end
section
namespace P74.P2
open P0 P75 Finset
def exactHit (d p q x:ℕ):Prop:=d∣ x∧ ¬d*p∣ x∧ ¬d*q∣ x
instance (d p q x:ℕ):Decidable (exactHit d p q x):=by unfold exactHit; infer_instance
noncomputable def mult (d x:ℕ):ℝ:=if d∣ x then 1 else 0
theorem exact_expansion (d p q x:ℕ) (hd:0 < d) (hc:p.Coprime q) :
    (if exactHit d p q x then (1:ℝ) else 0) =
      mult d x - mult (d*p) x - mult (d*q) x + mult (d*(p*q)) x:=by
  by_cases h:d∣ x
  · obtain ⟨k,rfl⟩:=h
    have prod:p*q∣ k↔p∣ k∧q∣ k:=⟨fun hh=>⟨dvd_trans (dvd_mul_right ..) hh,
      dvd_trans (dvd_mul_left ..) hh⟩,fun hh=>hc.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
    simp only [exactHit,mult,dvd_mul_right,Nat.mul_dvd_mul_iff_left hd,prod,true_and,if_true]
    by_cases hp:p∣ k <;> by_cases hq:q∣ k <;> simp [hp,hq]
  · have no (r:ℕ): ¬ d*r∣ x:=fun hh=>h (dvd_trans (dvd_mul_right ..) hh)
    simp [exactHit,mult,h,no]
theorem mult_shift (d s X:ℕ) :
    0≤ block (mult d) s X - block (mult d) 0 X ∧
    block (mult d) s X - block (mult d) 0 X≤1:=by
  have a:=term d s X 1
  have b:=term d s X (-1)
  have neg (i:ℕ):block (fun x=>if d∣ x then (-1:ℝ) else 0) i X =
      -block (mult d) i X:=by
    simp only [block,mult,←sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    split <;> simp
  rw [neg,neg] at b
  change block (mult d) 0 X≤ block (mult d) s X + _ at a
  constructor <;> linarith [show max (-(1:ℝ)) 0=0 by norm_num,
    show max (-(-1:ℝ)) 0=1 by norm_num]
theorem exact_shift (d p q s X:ℕ) (hd:0 < d) (hc:p.Coprime q) :
    |block (fun x=>if exactHit d p q x then 1 else 0) s X -
      block (fun x=>if exactHit d p q x then 1 else 0) 0 X| ≤ 2:=by
  have repr (i:ℕ):block (fun x=>if exactHit d p q x then 1 else 0) i X =
      block (mult d) i X - block (mult (d*p)) i X - block (mult (d*q)) i X +
        block (mult (d*(p*q))) i X:=by
    simp only [block,exact_expansion d p q _ hd hc,sum_add_distrib,sum_sub_distrib]
  rw [repr,repr,abs_le]
  have a:=mult_shift d s X
  have b:=mult_shift (d*p) s X
  have c:=mult_shift (d*q) s X
  have f:=mult_shift (d*(p*q)) s X
  constructor <;> linarith
theorem card_sum (F:Finset ℕ) (A:ℕ→Finset ℕ) :
    (∑ i∈ F,(A i).card)≤(F.biUnion A).card +
      ∑ i∈ F, ∑ j∈ F.erase i,((A i) ∩ (A j)).card:=by
  induction F using Finset.induction_on with
  | empty=>simp
  | @insert i F hi ih =>
    have overlap:((A i) ∩ F.biUnion A).card≤ ∑ j∈ F,((A i) ∩ (A j)).card:=by
      have sets:(A i) ∩ F.biUnion A=F.biUnion (fun j=>(A i) ∩ (A j)):=by
        ext x
        simp
        aesop
      rw [sets]
      exact card_biUnion_le
    have prev:(∑ j∈ F, ∑ l∈ F.erase j,((A j) ∩ (A l)).card) ≤
        ∑ j∈ F, ∑ l∈(insert i F).erase j,((A j) ∩ (A l)).card:=by
      apply sum_le_sum
      intro j _
      exact sum_le_sum_of_subset (erase_subset_erase _ (subset_insert ..))
    simp only [sum_insert hi,biUnion_insert,erase_insert hi]
    have balance:=card_union_add_card_inter (A i) (F.biUnion A)
    omega
theorem union_transfer (F:Finset ℕ) (A B:ℕ→Finset ℕ)
    (close: ∀ i∈ F,(A i).card≤(B i).card + 2) :
    (F.biUnion A).card≤(F.biUnion B).card + 2*F.card +
      ∑ i∈ F, ∑ j∈ F.erase i,((B i) ∩ (B j)).card:=by
  have ref:=card_biUnion_le (s:=F) (t:=A)
  have single:=sum_le_sum close
  have targ:=card_sum F B
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at single
  omega
def rowSites (d p q s X:ℕ):=(range X).filter (fun k=>exactHit d p q (s+k+1))
theorem mult_mean (d s X:ℕ) (hd:0 < d) :
    |block (mult d) s X - (X:ℝ)/d| ≤ 1:=by
  have shift:=mult_shift d s X
  change 0≤ block (mult d) s X - block (fun x=>if d∣ x then 1 else 0) 0 X ∧
    block (mult d) s X - block (fun x=>if d∣ x then 1 else 0) 0 X≤1 at shift
  rw [initial_block] at shift
  have lo:=Nat.cast_div_le (α:=ℝ) (m:=X) (n:=d)
  have hi:(X:ℝ)/d≤((X/d:ℕ):ℝ)+1:=by
    apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
    have hh:X≤(X/d+1)*d:=by simpa [mul_comm] using (Nat.lt_mul_div_succ X hd).le
    exact_mod_cast hh
  rw [abs_le]
  constructor <;> linarith
theorem row_card (d p q s X:ℕ) :
    ((rowSites d p q s X).card:ℝ) =
    block (fun x=>if exactHit d p q x then 1 else 0) s X:=by
  simp only [rowSites,block,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
theorem row_mean (d p q s X:ℕ) (hd:0 < d) (hp:0 < p) (hq:0 < q) (hc:p.Coprime q) :
    |((rowSites d p q s X).card:ℝ) - (X:ℝ)/d*(1-1/p)*(1-1/q)| ≤ 4:=by
  rw [row_card]
  have repr:block (fun x=>if exactHit d p q x then 1 else 0) s X =
      block (mult d) s X - block (mult (d*p)) s X - block (mult (d*q)) s X +
        block (mult (d*(p*q))) s X:=by
    simp only [block,exact_expansion d p q _ hd hc,sum_add_distrib,sum_sub_distrib]
  have a:=abs_le.mp (mult_mean d s X hd)
  have b:=abs_le.mp (mult_mean (d*p) s X (Nat.mul_pos hd hp))
  have c:=abs_le.mp (mult_mean (d*q) s X (Nat.mul_pos hd hq))
  have f:=abs_le.mp (mult_mean (d*(p*q)) s X (Nat.mul_pos hd (Nat.mul_pos hp hq)))
  have eqm:(X:ℝ)/d*(1-1/p)*(1-1/q)=(X:ℝ)/d - (X:ℝ)/(d*p:ℕ) -
      (X:ℝ)/(d*q:ℕ) + (X:ℝ)/(d*(p*q):ℕ):=by
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [repr,eqm,abs_le]
  constructor <;> linarith
theorem exact_union (F:Finset ℕ) (d p:ℕ→ℕ) (q s X:ℕ)
    (hd: ∀ i∈ F,0 < d i) (hc: ∀ i∈ F,(p i).Coprime q) :
    (F.biUnion (fun i=>rowSites (d i) (p i) q 0 X)).card ≤
      (F.biUnion (fun i=>rowSites (d i) (p i) q s X)).card + 2*F.card +
      ∑ i∈ F, ∑ j∈ F.erase i,
        ((rowSites (d i) (p i) q s X) ∩ (rowSites (d j) (p j) q s X)).card:=by
  apply union_transfer
  intro i hi
  have diff:=(abs_le.mp (exact_shift (d i) (p i) q s X (hd i hi) (hc i hi))).1
  rw [←row_card,←row_card] at diff
  exact_mod_cast (show ((rowSites (d i) (p i) q 0 X).card:ℝ) ≤
    (rowSites (d i) (p i) q s X).card + 2 by linarith)
private theorem incompatible {d e p r q x:ℕ}
    (h:d*p∣ e) (a:exactHit d p q x) (b:exactHit e r q x):False :=
  a.2.1 (dvd_trans h b.1)
theorem power_inter (Q q s X i j p r a b:ℕ) (pi:Nat.Prime p) (pr:Nat.Prime r)
    (hi:i=p^a) (hj:j=r^b) (hne:i ≠ j) :
    ((rowSites (Q*i) p q s X) ∩ (rowSites (Q*j) r q s X)).card≤ X/(Q*(i*j))+1:=by
  by_cases same:p=r
  · subst r
    have emp:(rowSites (Q*i) p q s X) ∩ (rowSites (Q*j) p q s X)= ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨left,right⟩:=mem_inter.mp hk
      have hl:=(mem_filter.mp left).2
      have hr:=(mem_filter.mp right).2
      rcases lt_trichotomy a b with h | h | h
      · apply incompatible _ hl hr
        simpa only [hi,hj,Nat.mul_assoc,←pow_succ] using
          Nat.mul_dvd_mul_left Q (pow_dvd_pow p (Nat.succ_le_iff.mpr h))
      · exact hne (by simp [hi,hj,h])
      · apply incompatible _ hr hl
        simpa only [hi,hj,Nat.mul_assoc,←pow_succ] using
          Nat.mul_dvd_mul_left Q (pow_dvd_pow p (Nat.succ_le_iff.mpr h))
    simp [emp]
  · let d:=Q*(i*j)
    have cop:i.Coprime j:=by rw [hi,hj]; exact Nat.coprime_pow_primes a b pi pr same
    have sub:(rowSites (Q*i) p q s X) ∩ (rowSites (Q*j) r q s X) ⊆
        (range X).filter (fun k=>d∣ s+k+1):=by
      intro k hk
      obtain ⟨h1,h2⟩:=mem_inter.mp hk
      have hits1:=mem_filter.mp h1
      have hits2:=mem_filter.mp h2
      refine mem_filter.mpr ⟨hits1.1,?_⟩
      have both:=Nat.lcm_dvd hits1.2.1 hits2.2.1
      simpa only [Nat.lcm_mul_left,cop.lcm_eq_mul,d] using both
    apply (card_le_card sub).trans
    have ct (z:ℕ):(((range X).filter (fun k=>d∣ z+k+1)).card:ℝ)=block (mult d) z X:=by
      simp only [block,mult,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have bound:=(mult_shift d s X).2
    rw [←ct s] at bound
    change _ - block (fun x=>if d∣ x then 1 else 0) 0 X≤_ at bound
    rw [initial_block] at bound
    exact_mod_cast (show (((range X).filter (fun k=>d∣ s+k+1)).card:ℝ) ≤
      ((X/d:ℕ):ℝ)+1 by linarith)
theorem power_union (F:Finset ℕ) (p a:ℕ→ℕ) (q Q s X:ℕ) (hQ:0 < Q)
    (prime: ∀ i∈ F,Nat.Prime (p i)) (power: ∀ i∈ F,i=(p i)^(a i))
    (cop: ∀ i∈ F,(p i).Coprime q) :
    (F.biUnion (fun i=>rowSites (Q*i) (p i) q 0 X)).card ≤
      (F.biUnion (fun i=>rowSites (Q*i) (p i) q s X)).card + 2*F.card +
      ∑ i∈ F, ∑ j∈ F.erase i,(X/(Q*(i*j))+1):=by
  have hd (i:ℕ) (hi:i∈ F):0 < Q*i:=by
    have pos:0 < i:=by rw [power i hi]; exact pow_pos (prime i hi).pos _
    exact Nat.mul_pos hQ pos
  apply (exact_union F _ p q s X hd cop).trans
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  obtain ⟨hne,hj⟩:=mem_erase.mp hj
  exact power_inter Q q s X i j _ _ _ _ (prime i hi) (prime j hj) (power i hi) (power j hj) hne.symm
noncomputable def reciprocal (F:Finset ℕ):ℝ:= ∑ i∈ F,(1:ℝ)/i
theorem overlap_cost (F:Finset ℕ) (X Q:ℕ) :
    ((∑ i∈ F, ∑ j∈ F.erase i,(X/(Q*(i*j))+1):ℕ):ℝ) ≤
      (X:ℝ)/Q*(reciprocal F)^2 + (F.card:ℝ)^2:=by
  let w:=fun (i j:ℕ)=>(X:ℝ)/Q*((1:ℝ)/i)*((1:ℝ)/j)+1
  calc
    _≤ ∑ i∈ F, ∑ j∈ F.erase i,w i j:=by
      push_cast
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      have h:=Nat.cast_div_le (α:=ℝ) (m:=X) (n:=Q*(i*j))
      simpa [w,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using add_le_add_right h 1
    _≤ ∑ i∈ F, ∑ j∈ F,w i j:=by
      apply sum_le_sum
      intro i _
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _=>by dsimp [w]; positivity)
    _=_:=by
      simp only [w,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one,reciprocal]
      rw [←sum_mul,←mul_sum]
      ring
theorem power_union_real (F:Finset ℕ) (p a:ℕ→ℕ) (q Q s X:ℕ) (hQ:0 < Q)
    (prime: ∀ i∈ F,Nat.Prime (p i)) (power: ∀ i∈ F,i=(p i)^(a i))
    (cop: ∀ i∈ F,(p i).Coprime q) :
    ((F.biUnion (fun i=>rowSites (Q*i) (p i) q 0 X)).card:ℝ) ≤
      (F.biUnion (fun i=>rowSites (Q*i) (p i) q s X)).card +
      2*F.card + (X:ℝ)/Q*(reciprocal F)^2 + (F.card:ℝ)^2:=by
  have h:=power_union F p a q Q s X hQ prime power cop
  have h':=(Nat.cast_le (α:=ℝ)).mpr h
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h'
  linarith [overlap_cost F X Q]
theorem card_le_reciprocal (F:Finset ℕ) (U:ℝ) (sizes: ∀ i∈ F,0 < i∧(i:ℝ)≤ U) :
    (F.card:ℝ)≤ U * reciprocal F:=by
  calc
    _= ∑ _i∈ F,(1:ℝ):=by simp
    _≤ ∑ i∈ F,U*(1/i):=by
      apply sum_le_sum
      intro i hi
      rw [←div_eq_mul_one_div,le_div_iff₀ (by exact_mod_cast (sizes i hi).1)]
      simpa using (sizes i hi).2
    _=_:=(mul_sum ..).symm
theorem small_partner_union (F:Finset ℕ) (p a:ℕ→ℕ) (q Q s X:ℕ) (hQ:0 < Q)
    (prime: ∀ i∈ F,Nat.Prime (p i)) (power: ∀ i∈ F,i=(p i)^(a i))
    (cop: ∀ i∈ F,(p i).Coprime q) (U:ℝ) (cap:U^2≤(X:ℝ)/Q)
    (sizes: ∀ i∈ F,(i:ℝ)≤ U) :
    ((F.biUnion (fun i=>rowSites (Q*i) (p i) q 0 X)).card:ℝ) ≤
      (F.biUnion (fun i=>rowSites (Q*i) (p i) q s X)).card +
      2*U*reciprocal F + 2*((X:ℝ)/Q)*(reciprocal F)^2:=by
  have k:=card_le_reciprocal F U (fun i hi=>⟨by rw [power i hi]; exact pow_pos (prime i hi).pos _,sizes i hi⟩)
  have ks:=pow_le_pow_left₀ (Nat.cast_nonneg F.card) k 2
  rw [mul_pow] at ks
  have cost:=mul_le_mul_of_nonneg_right cap (sq_nonneg (reciprocal F))
  linarith [power_union_real F p a q Q s X hQ prime power cop]
theorem power_union_lower (F:Finset ℕ) (p a:ℕ→ℕ) (q Q s X:ℕ)
    (hQ:0 < Q) (hq:Nat.Prime q) (prime: ∀ i∈ F,Nat.Prime (p i))
    (power: ∀ i∈ F,i=(p i)^(a i)) (cop: ∀ i∈ F,(p i).Coprime q) :
    (X:ℝ)/Q*reciprocal F/4≤(F.biUnion (fun i=>rowSites (Q*i) (p i) q s X)).card +
      4*F.card + (X:ℝ)/Q*(reciprocal F)^2 + (F.card:ℝ)^2:=by
  let B:=fun i=>rowSites (Q*i) (p i) q s X
  have lower (i:ℕ) (hi:i∈ F):(X:ℝ)/Q*(1/i)/4≤(B i).card+4:=by
    have ip:0 < i:=by rw [power i hi]; exact pow_pos (prime i hi).pos _
    have hh:=(abs_le.mp (row_mean (Q*i) (p i) q s X (Nat.mul_pos hQ ip)
      (prime i hi).pos hq.pos (cop i hi))).1
    have factor (v:ℕ) (pv:Nat.Prime v):(1/2:ℝ)≤1-1/v:=by
      have hv:(2:ℝ)≤ v:=by exact_mod_cast pv.two_le
      linarith [one_div_le_one_div_of_le (by norm_num:(0:ℝ)<2) hv]
    have coeff:=mul_le_mul (factor (p i) (prime i hi)) (factor q hq) (by norm_num)
      ((by norm_num:(0:ℝ)≤1/2).trans (factor (p i) (prime i hi)))
    have comp:=mul_le_mul_of_nonneg_left coeff (by positivity:(0:ℝ)≤ X/(Q*i:ℕ))
    change _≤((rowSites (Q*i) (p i) q s X).card:ℝ)+4
    have idiv:(X:ℝ)/(Q*i:ℕ)=(X:ℝ)/Q*(1/i):=by simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
    rw [idiv] at comp hh
    linarith only [hh,comp]
  have sumlo:=sum_le_sum lower
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←Finset.sum_div,←mul_sum] at sumlo
  have ov:(∑ i∈ F, ∑ j∈ F.erase i,((B i) ∩ (B j)).card) ≤
      ∑ i∈ F, ∑ j∈ F.erase i,(X/(Q*(i*j))+1):=by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    obtain ⟨hne,hj⟩:=mem_erase.mp hj
    exact power_inter Q q s X i j _ _ _ _ (prime i hi) (prime j hj) (power i hi) (power j hj) hne.symm
  have un:=(card_sum F B).trans (Nat.add_le_add_left ov _)
  have un':=(Nat.cast_le (α:=ℝ)).mpr un
  rw [Nat.cast_add,Nat.cast_sum] at un'
  change _≤((F.biUnion B).card:ℝ) + _
      + (X:ℝ)/Q*(reciprocal F)^2 + (F.card:ℝ)^2
  have err:=overlap_cost F X Q
  unfold reciprocal at *
  linarith
theorem sparse_mass (F:Finset ℕ) (p a:ℕ→ℕ) (q Q s X:ℕ)
    (hQ:0 < Q) (hq:Nat.Prime q) (prime: ∀ i∈ F,Nat.Prime (p i))
    (power: ∀ i∈ F,i=(p i)^(a i)) (cop: ∀ i∈ F,(p i).Coprime q)
    (H U:ℝ) (length_eq:H=(X:ℝ)/Q) (hH:0 < H)
    (cap:U^2≤ H) (long:64*U≤ H)
    (sizes: ∀ i∈ F,(i:ℝ)≤ U∧(1:ℝ)/i≤1/64)
    (sparse:((F.biUnion (fun i=>rowSites (Q*i) (p i) q s X)).card:ℝ) < H/512) :
    H * reciprocal F≤8 * (F.biUnion (fun i=>rowSites (Q*i) (p i) q s X)).card:=by
  let B:=fun i=>rowSites (Q*i) (p i) q s X
  have local_bound (S:Finset ℕ) (sub:S⊆ F) (small:reciprocal S≤1/32) :
      H*reciprocal S≤8*((F.biUnion B).card:ℝ):=by
    have lo:=power_union_lower S p a q Q s X hQ hq (fun i hi=>prime i (sub hi))
      (fun i hi=>power i (sub hi)) (fun i hi=>cop i (sub hi))
    rw [←length_eq] at lo
    have ct:=card_le_reciprocal S U (fun i hi=>⟨by
      rw [power i (sub hi)]; exact pow_pos (prime i (sub hi)).pos _,(sizes i (sub hi)).1⟩)
    have sq:=pow_le_pow_left₀ (Nat.cast_nonneg S.card) ct 2
    rw [mul_pow] at sq
    have cap':=mul_le_mul_of_nonneg_right cap (sq_nonneg (reciprocal S))
    have nn:0≤ reciprocal S:=sum_nonneg (fun i _=>by positivity)
    have lin:=mul_le_mul_of_nonneg_right long nn
    have quad:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small nn) hH.le
    have inc:S.biUnion B⊆ F.biUnion B:=fun x hx=>by
      obtain ⟨i,hi,hh⟩:=mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨i,sub hi,hh⟩
    have upper:((S.biUnion B).card:ℝ)≤(F.biUnion B).card:=by exact_mod_cast card_le_card inc
    change _≤((S.biUnion B).card:ℝ) + _ + _ + _ at lo
    linarith
  have all_small (S:Finset ℕ):S⊆ F→ reciprocal S < 1/64:=by
    induction S using Finset.induction_on with
    | empty=>simp [reciprocal]
    | @insert i S hi ih =>
      intro sub
      have tail:=ih (Subset.trans (subset_insert ..) sub)
      have item:=(sizes i (sub (mem_insert_self ..))).2
      have bound:reciprocal (insert i S)≤1/32:=by
        rw [reciprocal,sum_insert hi]
        change 1/(i:ℝ)+reciprocal S≤_
        linarith
      have step:=local_bound (insert i S) sub bound
      change ((F.biUnion B).card:ℝ) < H/512 at sparse
      apply lt_of_mul_lt_mul_left (a:=H) _ hH.le
      linarith
  exact local_bound F (Subset.rfl) (by linarith [all_small F (Subset.rfl)])
theorem sparse_row_transfer (F:Finset ℕ) (p a:ℕ→ℕ) (q Q s X:ℕ)
    (hQ:0 < Q) (hq:Nat.Prime q) (prime: ∀ i∈ F,Nat.Prime (p i))
    (power: ∀ i∈ F,i=(p i)^(a i)) (cop: ∀ i∈ F,(p i).Coprime q)
    (H U η:ℝ) (length_eq:H=(X:ℝ)/Q) (hH:0 < H)
    (cap:U^2≤ H) (short:U≤η*H) (hη:0≤η) (small:η < 1/512)
    (sizes: ∀ i∈ F,(i:ℝ)≤ U∧(1:ℝ)/i≤1/64)
    (thin:((F.biUnion (fun i=>rowSites (Q*i) (p i) q s X)).card:ℝ)≤η*H) :
    ((F.biUnion (fun i=>rowSites (Q*i) (p i) q 0 X)).card:ℝ) ≤
      (1+144*η)*(F.biUnion (fun i=>rowSites (Q*i) (p i) q s X)).card:=by
  let T:ℝ:=(F.biUnion (fun i=>rowSites (Q*i) (p i) q s X)).card
  change T≤η*H at thin
  have smallH:=mul_lt_mul_of_pos_right small hH
  have hm:=sparse_mass F p a q Q s X hQ hq prime power cop H U length_eq hH cap
    (by linarith) sizes (by change T < H/512; linarith)
  change H*reciprocal F≤8*T at hm
  have mass_le:reciprocal F≤8*η:=by
    apply le_of_mul_le_mul_left (a:=H) _ hH
    linarith
  have nn:0≤ reciprocal F:=sum_nonneg fun i _=>by positivity
  have e1:=mul_le_mul_of_nonneg_right short nn
  have e2:=mul_le_mul_of_nonneg_left mass_le (mul_nonneg hH.le nn)
  have e3:=mul_le_mul_of_nonneg_left hm hη
  have cmp:=small_partner_union F p a q Q s X hQ prime power cop U (by rwa [←length_eq])
    (fun i hi=>(sizes i hi).1)
  rw [←length_eq] at cmp
  change _≤ T + _ + _ at cmp
  change _≤(1+144*η)*T
  linarith only [cmp,e1,e2,e3]
theorem pivot_credit {D earlier partner price:ℝ} (hp:0≤ price)
    (hs:partner≤ earlier) (hc:partner≤ D) :
    hinge D (partner+price)≤ marginal D earlier price:=by
  unfold hinge marginal
  unfold hinge
  grind
theorem ordered_credit (D:ℝ) (prices credits:ℕ→ℝ) (N:ℕ)
    (hp: ∀ i < N,0≤ prices i)
    (h: ∀ i < N, ∃ partner≤ ∑ j∈ range i,prices j,
      partner≤ D∧credits i≤ hinge D (partner+prices i)) (hD:0≤ D) :
    ∑ i∈ range N,credits i≤ hinge D (∑ i∈ range N,prices i):=by
  induction N with
  | zero=>simp [hinge,hD]
  | succ n ih =>
    obtain ⟨b,hs,hcap,credit⟩:=h n (by omega)
    have last:=credit.trans (pivot_credit (hp n (by omega)) hs hcap)
    have prev:=ih (fun i hi=>hp i (by omega)) (fun i hi=>h i (by omega))
    rw [sum_range_succ,sum_range_succ]
    unfold marginal at last
    linarith
open MeasureTheory in
theorem from_levels (A B:Finset ℕ) (f g:ℕ→ℝ) (l c:ℝ)
    (levels: ∀ t > l,((A.filter (fun i=>t < f i)).card:ℝ) ≤
      c * (B.filter (fun i=>t < g i)).card) :
    ∑ i∈ A,hinge l (f i)≤ c * ∑ j∈ B,hinge l (g j):=by
  classical
  let layer:=fun a:ℝ=>(Set.Ioo l a).indicator (fun _=>(1:ℝ))
  have intg (a:ℝ):Integrable (layer a):=by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have value (a:ℝ):(∫ t,layer a t)=hinge l a:=by
    change (∫ t,(Set.Ioo l a).indicator 1 t)=_
    rw [integral_indicator_one measurableSet_Ioo,Real.volume_real_Ioo]
    rfl
  let total:=fun (F:Finset ℕ) (w:ℕ→ℝ) (t:ℝ)=> ∑ i∈ F,layer (w i) t
  have total_int (F:Finset ℕ) (w:ℕ→ℝ):Integrable (total F w) :=
    integrable_finsetSum _ (fun i _=>intg (w i))
  have total_val (F:Finset ℕ) (w:ℕ→ℝ) :
      (∫ t,total F w t)= ∑ i∈ F,hinge l (w i):=by
    unfold total
    rw [integral_finsetSum _ (fun i _=>intg (w i))]
    simp only [value]
  have bound (t:ℝ):total A f t≤ c * total B g t:=by
    by_cases ht:l < t
    · simpa [total,layer,Set.indicator,Set.mem_Ioo,ht,←sum_filter] using levels t ht
    · simp [total,layer,Set.indicator,Set.mem_Ioo,ht]
  have h:=integral_mono (total_int A f) ((total_int B g).const_mul c) bound
  simpa only [integral_const_mul,total_val] using h
noncomputable def rowCredit (F:Finset ℕ) (w:ℕ→ℝ) (row:ℕ→Finset ℕ) (k:ℕ):ℝ :=
  (insert 0 ((F.filter (fun i=>k∈ row i)).image w)).sup' (insert_nonempty ..) id
theorem row_level (F:Finset ℕ) (w:ℕ→ℝ) (row:ℕ→Finset ℕ)
    (X:ℕ) (inside: ∀ i∈ F,row i⊆ range X) {t:ℝ} (ht:0≤ t) :
    (range X).filter (fun k=>t < rowCredit F w row k) =
    (F.filter (fun i=>t < w i)).biUnion row:=by
  apply Finset.ext
  intro k
  rw [mem_filter,mem_biUnion]
  simp only [rowCredit,lt_sup'_iff,mem_insert,mem_image,mem_filter,id_eq]
  constructor
  · rintro ⟨_,b,(rfl|⟨i,⟨hi,hk⟩,rfl⟩),gt⟩
    · exact False.elim (ht.not_gt gt)
    · exact ⟨i,⟨hi,gt⟩,hk⟩
  · rintro ⟨i,⟨hi,gt⟩,hk⟩
    exact ⟨inside i hi hk,w i,Or.inr ⟨i,⟨hi,hk⟩,rfl⟩,gt⟩
theorem transfer_row_credit (F:Finset ℕ) (p a:ℕ→ℕ) (w:ℕ→ℝ) (q Q s X:ℕ)
    (hQ:0 < Q) (hq:Nat.Prime q) (prime: ∀ i∈ F,Nat.Prime (p i))
    (power: ∀ i∈ F,i=(p i)^(a i)) (cop: ∀ i∈ F,(p i).Coprime q)
    (H U η l:ℝ) (length_eq:H=(X:ℝ)/Q) (hH:0 < H)
    (cap:U^2≤ H) (short:U≤η*H) (hη:0≤η) (small:η < 1/512) (hl:0≤ l)
    (sizes: ∀ i∈ F,(i:ℝ)≤ U∧(1:ℝ)/i≤1/64)
    (thin:(((F.filter (fun i=>l < w i)).biUnion
      (fun i=>rowSites (Q*i) (p i) q s X)).card:ℝ)≤η*H) :
    ∑ k∈ range X,hinge l (rowCredit F w (fun i=>rowSites (Q*i) (p i) q 0 X) k) ≤
      (1+144*η)* ∑ k∈ range X,hinge l (rowCredit F w (fun i=>rowSites (Q*i) (p i) q s X) k):=by
  apply from_levels
  intro t ht
  have ins (b i:ℕ):rowSites (Q*i) (p i) q b X⊆ range X:=filter_subset ..
  rw [row_level F w _ X (fun i _=>ins 0 i) (hl.trans ht.le),
    row_level F w _ X (fun i _=>ins s i) (hl.trans ht.le)]
  let S:=F.filter (fun i=>t < w i)
  have sub:S⊆ F:=filter_subset ..
  apply sparse_row_transfer S p a q Q s X hQ hq (fun i hi=>prime i (sub hi))
    (fun i hi=>power i (sub hi)) (fun i hi=>cop i (sub hi)) H U η length_eq hH cap short hη small
    (fun i hi=>sizes i (sub hi))
  apply le_trans _ thin
  apply Nat.cast_le.mpr
  apply card_le_card
  intro k hk
  obtain ⟨i,hi,hk⟩:=mem_biUnion.mp hk
  exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨sub hi,ht.trans (mem_filter.mp hi).2⟩,hk⟩
end P74.P2
end
section
namespace P74.P3
open Finset
def upper (n k:ℕ):ℤ :=
  ∑ i∈ range (2*k+1),(-1)^i*(n.choose i:ℤ)
def emptyHit (n:ℕ):ℤ:=if n=0 then 1 else 0
theorem band_bounds (n k:ℕ) :
    0≤ emptyHit n∧emptyHit n≤ upper n k ∧
      upper n k - emptyHit n≤(n.choose (2*k+1):ℤ):=by
  cases n with
  | zero =>
    have eqn:upper 0 k=1:=by
      unfold upper
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
      · simp
    simp [eqn,emptyHit]
  | succ n =>
    have h:=Int.alternating_sum_range_choose_eq_choose (n:=n) (m:=2*k)
    rw [pow_mul] at h
    simp only [neg_one_sq,one_pow,one_mul] at h
    rw [upper,h,emptyHit,if_neg (Nat.succ_ne_zero _),Nat.choose_succ_succ]
    push_cast
    simp only [sub_zero]
    exact ⟨trivial,by positivity,by omega⟩
def widths:List (ℕ × ℕ)→ℤ × ℤ
  | []=>(1,0)
  | (n,k)::bs =>
    let (u,e):=widths bs
    (upper n k*u,(n.choose (2*k+1):ℤ)*u+upper n k*e)
theorem sandwich (bs:List (ℕ × ℕ)) :
    let a:=(bs.map (fun b=>emptyHit b.1)).prod
    0≤ a∧a≤(widths bs).1∧(widths bs).1 - (widths bs).2≤ a:=by
  induction bs with
  | nil=>decide
  | cons b bs ih =>
    obtain ⟨n,k⟩:=b
    obtain ⟨ha,hu,he⟩:=ih
    obtain ⟨hp,hq,hr⟩:=band_bounds n k
    simp only [List.map_cons,List.prod_cons,widths]
    constructor
    · exact mul_nonneg hp ha
    constructor
    · exact mul_le_mul hq hu ha (hp.trans hq)
    · have h₁:=mul_le_mul_of_nonneg_right hr (ha.trans hu)
      have h₂:=mul_le_mul_of_nonneg_left he hp
      have h₃:=mul_le_mul_of_nonneg_right hq (show 0≤(widths bs).2 by omega)
      linarith
def multiplicities:List (ℕ × ℕ)→ℕ × ℕ
  | []=>(1,0)
  | (n,h)::bs =>
    let (u,e):=multiplicities bs
    ((if n≤ h then u else 0),
      (if n=h+1 then u else 0) + (if n≤ h then e else 0))
open P0 P2
end P74.P3
end
section
namespace P74.P4
open P3
noncomputable section
def avg:List ℝ→(ℕ→ℝ)→ℕ→ℝ
  | [],f,n=>f n
  | x::xs,f,n=>(1-x)*avg xs f n + x*avg xs f (n+1)
def valid (xs:List ℝ):= ∀ x∈ xs,0≤ x∧x≤1/2
theorem mono (xs:List ℝ) (hx:valid xs) (f g:ℕ→ℝ) (le: ∀ n,f n≤ g n) (n:ℕ) :
    avg xs f n≤ avg xs g n:=by
  induction xs generalizing n with
  | nil=>exact le n
  | cons x xs ih =>
    have ok:=hx x List.mem_cons_self
    have tail:valid xs:=fun y hy=>hx y (List.mem_cons_of_mem _ hy)
    exact add_le_add (mul_le_mul_of_nonneg_left (ih tail n) (by linarith))
      (mul_le_mul_of_nonneg_left (ih tail (n+1)) ok.1)
theorem scale (xs:List ℝ) (a:ℝ) (f:ℕ→ℝ) (n:ℕ) :
    avg xs (fun k=>a*f k) n=a*avg xs f n:=by
  induction xs generalizing n with
  | nil=>rfl
  | cons x xs ih=>simp only [avg,ih]; ring
def miss (xs:List ℝ):=(xs.map (fun x=>1-x)).prod
theorem empty_mean (xs:List ℝ) (n:ℕ) :
    avg xs (fun k=>(emptyHit k:ℝ)) n=if n=0 then miss xs else 0:=by
  induction xs generalizing n with
  | nil=>cases n <;> simp [avg,emptyHit,miss]
  | cons x xs ih=>cases n <;> simp [avg,ih,miss]
theorem miss_lower (xs:List ℝ) (hx:valid xs) :
    Real.exp (-2*xs.sum)≤ miss xs:=by
  induction xs with
  | nil=>simp [miss]
  | cons x xs ih =>
    obtain ⟨xn,xt⟩:=hx x List.mem_cons_self
    have tail:=ih (fun y hy=>hx y (List.mem_cons_of_mem _ hy))
    have one:Real.exp (-(2*x))≤1-x:=by
      rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have exp:=Real.add_one_le_exp (2*x)
      nlinarith [mul_le_mul_of_nonneg_left exp (show 0≤1-x by linarith),
        mul_nonneg xn (show 0≤1-2*x by linarith)]
    rw [List.sum_cons,mul_add,Real.exp_add]
    exact mul_le_mul (by simpa using one) tail (Real.exp_pos _).le (by linarith)
theorem exponential_moment (xs:List ℝ) (hx:valid xs) (n:ℕ) :
    avg xs (fun k=>(4:ℝ)^k) n≤4^n * Real.exp (3*xs.sum):=by
  induction xs generalizing n with
  | nil=>simp [avg]
  | cons x xs ih =>
    obtain ⟨xn,xt⟩:=hx x List.mem_cons_self
    have tail:valid xs:=fun y hy=>hx y (List.mem_cons_of_mem _ hy)
    have est:=add_le_add (mul_le_mul_of_nonneg_left (ih tail n) (show 0≤1-x by linarith))
      (mul_le_mul_of_nonneg_left (ih tail (n+1)) xn)
    change (1-x)*_+x*_≤_
    rw [List.sum_cons,mul_add,Real.exp_add]
    have ex:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (3*x))
      (show 0≤(4:ℝ)^n * Real.exp (3*xs.sum) by positivity)
    rw [pow_succ] at est
    nlinarith only [est,ex]
theorem relative_tail (xs:List ℝ) (hx:valid xs) (mass:xs.sum≤2) (h:ℕ) :
    avg xs (fun n=>(n.choose h:ℝ)) 0≤ miss xs * (Real.exp 10 / 2^h):=by
  have coeff (n:ℕ):(2:ℝ)^h*(n.choose h:ℝ)≤4^n:=by
    by_cases hn:h≤ n
    · have a:(2:ℝ)^h≤2^n:=pow_le_pow_right₀ (by norm_num) hn
      have b:(n.choose h:ℝ)≤2^n:=by exact_mod_cast Nat.choose_le_two_pow n h
      calc
        _≤2^n*2^n:=mul_le_mul a b (Nat.cast_nonneg _) (by positivity)
        _=_:=by rw [←mul_pow]; norm_num
    · simp [Nat.choose_eq_zero_of_lt (by omega:n<h)]
  have m:=(mono xs hx _ _ coeff 0).trans (exponential_moment xs hx 0)
  rw [scale] at m
  simp only [pow_zero,one_mul] at m
  have low:=(Real.exp_le_exp.mpr (show -4≤ -2*xs.sum by linarith)).trans (miss_lower xs hx)
  have upper:=Real.exp_le_exp.mpr (show 3*xs.sum≤6 by linarith)
  have pay:=mul_le_mul_of_nonneg_right low (Real.exp_pos 10).le
  rw [←Real.exp_add,show (-4:ℝ)+10=6 by norm_num] at pay
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [pay,upper,m]
def upperMean (xs:List ℝ) (k:ℕ):=avg xs (fun n=>(upper n k:ℝ)) 0
def errorMean (xs:List ℝ) (k:ℕ):=avg xs (fun n=>(n.choose (2*k+1):ℝ)) 0
def rate (k:ℕ):=Real.exp 10 / (2:ℝ)^(2*k+1)
def model:List (List ℝ)→ℕ→ℝ × ℝ
  | [],_=>(1,0)
  | xs::bs,k =>
    let (u,e):=model bs (k+1)
    (upperMean xs k*u,errorMean xs k*u+upperMean xs k*e)
def noHits (bs:List (List ℝ)):=(bs.map miss).prod
private theorem rate_step (k:ℕ):4*rate (k+1)=rate k:=by
  unfold rate
  rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
  ring
private theorem model_bounds (bs:List (List ℝ)) (k:ℕ)
    (ok: ∀ xs∈ bs,valid xs∧xs.sum≤2) :
    0≤ noHits bs∧noHits bs≤(model bs k).1 ∧
      (model bs k).2≤(model bs k).1*(2*rate k):=by
  induction bs generalizing k with
  | nil=>simp [noHits,model,rate]; positivity
  | cons xs bs ih =>
    obtain ⟨hx,mass⟩:=ok xs List.mem_cons_self
    obtain ⟨nn,lo,loss⟩:=ih (k+1) (fun ys hy=>ok ys (List.mem_cons_of_mem _ hy))
    have above:miss xs≤ upperMean xs k:=by
      have m:=mono xs hx (fun n=>(emptyHit n:ℝ)) (fun n=>(upper n k:ℝ))
        (fun n=>by exact_mod_cast (band_bounds n k).2.1) 0
      simpa [empty_mean,upperMean] using m
    have mpos:=(Real.exp_pos _).le.trans (miss_lower xs hx)
    have rpos:0≤ rate k:=by unfold rate; positivity
    have err:=(relative_tail xs hx mass (2*k+1)).trans (mul_le_mul_of_nonneg_right above rpos)
    change errorMean xs k≤ upperMean xs k * rate k at err
    have tpos:=nn.trans lo
    have upos:=mpos.trans above
    have pr:=mul_nonneg upos tpos
    have sumrates:rate k + 2*rate (k+1)≤2*rate k:=by linarith [rate_step k]
    simp only [noHits,List.map_cons,List.prod_cons,model]
    refine ⟨mul_nonneg mpos nn,mul_le_mul above lo nn upos,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right err tpos,mul_le_mul_of_nonneg_left loss upos,
      mul_le_mul_of_nonneg_left sumrates pr]
theorem independent_lower (bs:List (List ℝ)) (k:ℕ)
    (ok: ∀ xs∈ bs,valid xs∧xs.sum≤2) (cut:2*rate k≤1) :
    noHits bs*(1-2*rate k)≤(model bs k).1 - (model bs k).2:=by
  obtain ⟨_,lo,err⟩:=model_bounds bs k ok
  nlinarith only [err,mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr cut)]
end
end P74.P4
end
section
namespace P74.P5
open P4 P3 Finset
noncomputable section
private theorem shift (xs:List ℝ) (f:ℕ→ℝ) (n:ℕ) :
    avg xs f (n+1)=avg xs (fun j=>f (j+1)) n:=by
  induction xs generalizing n with
  | nil=>rfl
  | cons x xs ih=>simp only [avg,ih n,ih (n+1)]
private theorem add (xs:List ℝ) (f g:ℕ→ℝ) (n:ℕ) :
    avg xs (fun j=>f j+g j) n=avg xs f n + avg xs g n:=by
  induction xs generalizing n with
  | nil=>rfl
  | cons x xs ih=>simp only [avg,ih]; ring
private theorem const_avg (xs:List ℝ) (c:ℝ) (n:ℕ):avg xs (fun _=>c) n=c:=by
  induction xs generalizing n with
  | nil=>rfl
  | cons x xs ih=>simp only [avg,ih]; ring
def monomials (F:Finset ℕ) (w:ℕ→ℝ) (j:ℕ) :=
  ∑ S∈ F.powersetCard j, ∏ p∈ S,w p
private theorem insert_degree (F:Finset ℕ) (w:ℕ→ℝ) (p j:ℕ) (hp:p ∉ F) :
    monomials (insert p F) w (j+1)=monomials F w (j+1) + w p * monomials F w j:=by
  have fresh {i:ℕ} {S:Finset ℕ} (mem:S∈ F.powersetCard i):p ∉ S :=
    fun h=>hp ((mem_powersetCard.mp mem).1 h)
  unfold monomials
  rw [powersetCard_succ_insert hp,sum_union]
  · rw [sum_image,mul_sum]
    · congr 1
      exact sum_congr rfl (fun S h=>prod_insert (fresh h))
    · intro A ha B hb eqn
      simpa [fresh ha,fresh hb] using congrArg (fun T:Finset ℕ=>T.erase p) eqn
  · apply disjoint_left.mpr
    intro A h h'
    obtain ⟨S,_,rfl⟩:=mem_image.mp h'
    exact fresh h (mem_insert_self ..)
theorem expected_degree (ps:List ℕ) (w:ℕ→ℝ) (distinct:ps.Nodup) (j:ℕ) :
    avg (ps.map w) (fun n=>(n.choose j:ℝ)) 0=monomials ps.toFinset w j:=by
  induction ps generalizing j with
  | nil =>
    cases j with
    | zero=>simp [avg,monomials]
    | succ j =>
      have eqn:(∅ : Finset ℕ).powersetCard (j+1)= ∅ := powersetCard_eq_empty.mpr (by simp)
      simp [avg,monomials,eqn]
  | cons p ps ih =>
    obtain ⟨fresh,tail⟩:=List.nodup_cons.mp distinct
    cases j with
    | zero=>simp [Nat.choose_zero_right,const_avg,monomials]
    | succ j =>
      simp only [List.map_cons,avg,List.toFinset_cons]
      rw [insert_degree _ _ _ _ (by simpa using fresh),shift _ _ 0]
      have pascal:(fun n=>((n+1).choose (j+1):ℝ)) =
          (fun n=>(n.choose j:ℝ)+(n.choose (j+1):ℝ)):=by
        funext n; simp [Nat.choose_succ_succ]
      rw [pascal,add,ih tail j,ih tail (j+1)]
      ring
private theorem avg_sum (xs:List ℝ) (f:ℕ→ℕ→ℝ) (J:Finset ℕ) (n:ℕ) :
    avg xs (fun m=> ∑ j∈ J,f j m) n= ∑ j∈ J,avg xs (f j) n:=by
  induction xs generalizing n with
  | nil=>rfl
  | cons x xs ih=>simp only [avg,ih,mul_sum,sum_add_distrib]
theorem expected_upper (ps:List ℕ) (w:ℕ→ℝ) (distinct:ps.Nodup) (k:ℕ) :
    upperMean (ps.map w) k =
      ∑ j∈ range (2*k+1),(-1:ℝ)^j * monomials ps.toFinset w j:=by
  unfold upperMean upper
  push_cast
  rw [avg_sum]
  apply sum_congr rfl
  intro j _
  rw [scale,expected_degree _ _ distinct]
open P2
theorem product_hits (S:Finset ℕ) (hp: ∀ p∈ S,Nat.Prime p) (n:ℕ) :
    (∏ p∈ S,mult p n)=mult (∏ p∈ S,p) n:=by
  by_cases all: ∀ p∈ S,p∣ n
  · have dvd:=prod_primes_dvd n (fun p pm=>(hp p pm).prime) all
    rw [show mult (∏ p∈ S,p) n=1 by simp [mult,dvd]]
    exact prod_eq_one (fun p pm=>by simp [mult,all p pm])
  · push Not at all
    obtain ⟨p,pm,no⟩:=all
    have nd: ¬(∏ q∈ S,q)∣ n:=fun h=>no ((dvd_prod_of_mem id pm).trans h)
    rw [prod_eq_zero pm (by simp [mult,no])]
    simp [mult,nd]
theorem deterministic (ps:List ℕ) (n m:ℕ) (f:ℕ→ℝ) :
    avg (ps.map (fun p=>mult p n)) f m =
      f (m+(ps.filter (fun p=>decide (p∣ n))).length):=by
  induction ps generalizing m with
  | nil=>simp [avg]
  | cons p ps ih =>
    simp only [List.map_cons,avg,ih]
    by_cases hit:p∣ n <;> simp [mult,hit,Nat.add_assoc,Nat.add_comm]
theorem degree_transfer (ps:List ℕ) (distinct:ps.Nodup)
    (hp: ∀ p∈ ps,Nat.Prime p) (j n:ℕ) :
    (((ps.filter (fun p=>decide (p∣ n))).length.choose j:ℕ):ℝ) =
      ∑ S∈ ps.toFinset.powersetCard j,mult (∏ p∈ S,p) n ∧
    avg (ps.map (fun p:ℕ=>(1:ℝ)/p)) (fun a=>(a.choose j:ℝ)) 0 =
      ∑ S∈ ps.toFinset.powersetCard j,(1:ℝ)/(∏ p∈ S,p:ℕ):=by
  constructor
  · have eqn:=expected_degree ps (fun p=>mult p n) distinct j
    rw [deterministic] at eqn
    simp only [zero_add] at eqn
    apply eqn.trans
    exact sum_congr rfl fun S hm=>product_hits S
      (fun p pm=>hp p (List.mem_toFinset.mp ((mem_powersetCard.mp hm).1 pm))) n
  · rw [expected_degree ps _ distinct]
    unfold monomials
    apply sum_congr rfl
    intro S _
    simp [div_eq_mul_inv]
open P0
theorem quotient_hit (s d n:ℕ) (hs:0<s) :
    mult s n * mult d (n/s)=mult (s*d) n:=by
  by_cases h:s∣ n
  · obtain ⟨m,rfl⟩:=h
    simp [mult,Nat.mul_div_cancel_left _ hs,Nat.mul_dvd_mul_iff_left hs]
  · have no: ¬s*d∣ n:=fun hsd=>h (dvd_trans (dvd_mul_right s d) hsd)
    simp [mult,h,no]
end
end P74.P5
end
section
namespace P74.P6
open Finset P0 P2 P5 P4 P3
noncomputable section
def hits (ps:List ℕ) (n:ℕ):=(ps.filter (fun p=>decide (p∣ n))).length
def probs (ps:List ℕ):=ps.map (fun p:ℕ=>(1:ℝ)/p)
def Transfer (f:ℕ→ℝ) (m E:ℝ):Prop:= ∀ (a s H:ℕ),0<a →
  |block (fun n=>mult a n * f (n/a)) s H - (H:ℝ)/a*m| ≤ E
theorem base:Transfer (fun _=>1) 1 1:=by
  intro a s H ha
  simpa using mult_mean a s H ha
theorem zero:Transfer (fun _=>0) 0 0:=by
  intro a s H ha; simp [block]
theorem add {f g:ℕ→ℝ} {m v E D:ℝ} (hf:Transfer f m E) (hg:Transfer g v D) :
    Transfer (fun n=>f n+g n) (m+v) (E+D):=by
  intro a s H ha
  have eqn:block (fun n=>mult a n*(f (n/a)+g (n/a))) s H - H/a*(m+v) =
      (block (fun n=>mult a n*f (n/a)) s H-H/a*m)+(block (fun n=>mult a n*g (n/a)) s H-H/a*v):=by
    simp only [block,mul_add,sum_add_distrib]; ring
  rw [eqn]
  exact (abs_add_le ..).trans (add_le_add (hf a s H ha) (hg a s H ha))
theorem scaleT {f:ℕ→ℝ} {m E:ℝ} (hf:Transfer f m E) (c:ℝ) :
    Transfer (fun n=>c*f n) (c*m) (|c| * E):=by
  intro a s H ha
  have eqn:block (fun n=>mult a n*(c*f (n/a))) s H - H/a*(c*m) =
      c*(block (fun n=>mult a n*f (n/a)) s H-H/a*m):=by
    simp only [block,mul_sub,mul_sum,mul_left_comm,mul_comm,mul_assoc]
  rw [eqn,abs_mul]; exact mul_le_mul_of_nonneg_left (hf a s H ha) (abs_nonneg _)
theorem sumT {ι:Type*} (I:Finset ι) (f:ι→ℕ→ℝ) (m E:ι→ℝ)
    (ok: ∀ i∈ I,Transfer (f i) (m i) (E i)) :
    Transfer (fun n=> ∑ i∈ I,f i n) (∑ i∈ I,m i) (∑ i∈ I,E i):=by
  classical
  induction I using Finset.induction_on with
  | empty=>simpa using zero
  | @insert i I fresh ih =>
    simpa [fresh] using add (ok i (mem_insert_self ..)) (ih (fun x hx=>ok x (mem_insert_of_mem hx)))
theorem insert_modulus {f:ℕ→ℝ} {m E:ℝ} (hf:Transfer f m E)
    (d:ℕ) (hd:0<d) (inv: ∀ n,f (d*n)=f n) :
    Transfer (fun n=>mult d n*f n) ((1/(d:ℝ))*m) E:=by
  intro a s H ha
  have eqn (n:ℕ):mult a n*(mult d (n/a)*f (n/a)) =
      mult (a*d) n*f (n/(a*d)):=by
    rw [←mul_assoc,quotient_hit a d n ha]
    by_cases hit:a*d∣ n
    · obtain ⟨k,rfl⟩:=hit
      rw [Nat.mul_div_cancel_left _ (Nat.mul_pos ha hd),Nat.mul_assoc,Nat.mul_div_cancel_left _ ha,inv]
    · simp [mult,hit]
  change |block (fun n=>mult a n*(mult d (n/a)*f (n/a))) s H - _| ≤ E
  simp_rw [eqn]
  simpa only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm]
    using hf (a*d) s H (Nat.mul_pos ha hd)
theorem degree {f:ℕ→ℝ} {m E:ℝ} (hf:Transfer f m E)
    (ps:List ℕ) (distinct:ps.Nodup) (hp: ∀ p∈ ps,Nat.Prime p) (j:ℕ)
    (inv: ∀ p∈ ps, ∀ n,f (p*n)=f n) :
    Transfer (fun n=>((hits ps n).choose j:ℝ)*f n)
      (avg (probs ps) (fun a=>(a.choose j:ℝ)) 0*m) ((ps.toFinset.powersetCard j).card*E):=by
  let J:=ps.toFinset.powersetCard j
  let d:=fun S:Finset ℕ=> ∏ p∈ S,p
  have keep (S:Finset ℕ) (sub:S⊆ ps.toFinset) (n:ℕ):f (d S*n)=f n:=by
    induction S using Finset.induction_on with
    | empty=>simp [d]
    | @insert p S fresh ih =>
      have pm:=List.mem_toFinset.mp (sub (mem_insert_self ..))
      rw [show d (insert p S)=p*d S from prod_insert fresh,Nat.mul_assoc,inv p pm,ih (fun q h=>sub (mem_insert_of_mem h))]
  have each (S) (hm:S∈ J):=insert_modulus hf (d S)
    (prod_pos (fun p pm=>(hp p (List.mem_toFinset.mp ((mem_powersetCard.mp hm).1 pm))).pos))
    (keep S (mem_powersetCard.mp hm).1)
  have all:=sumT J _ _ _ each
  have ar (n):((hits ps n).choose j:ℝ)= ∑ S∈ J,mult (d S) n :=
    (degree_transfer ps distinct hp j n).1
  have md:avg (probs ps) (fun a=>(a.choose j:ℝ)) 0= ∑ S∈ J,(1:ℝ)/d S :=
    (degree_transfer ps distinct hp j 0).2
  simpa only [ar,md,sum_mul,sum_const,nsmul_eq_mul] using all
def upperFee (ps:List ℕ) (k:ℕ):ℝ :=
  ∑ j∈ range (2*k+1),((ps.toFinset.powersetCard j).card:ℝ)
def errFee (ps:List ℕ) (k:ℕ):ℝ:=(ps.toFinset.powersetCard (2*k+1)).card
theorem adjoin_upper {f:ℕ→ℝ} {m E:ℝ} (hf:Transfer f m E)
    (ps:List ℕ) (distinct:ps.Nodup) (hp: ∀ p∈ ps,Nat.Prime p) (k:ℕ)
    (inv: ∀ p∈ ps, ∀ n,f (p*n)=f n) :
    Transfer (fun n=>(upper (hits ps n) k:ℝ)*f n)
      (upperMean (probs ps) k*m) (upperFee ps k*E):=by
  let c:=fun j=>(-1:ℝ)^j
  have sign (j:ℕ): |c j| = 1:=by simp [c,abs_pow]
  have each (j:ℕ):=scaleT (degree hf ps distinct hp j inv) (c j)
  have summed:=sumT (range (2*k+1)) _ _ _ (fun j _=>each j)
  have md:upperMean (probs ps) k =
      ∑ j∈ range (2*k+1),c j * avg (probs ps) (fun a=>(a.choose j:ℝ)) 0:=by
    unfold probs
    rw [expected_upper ps _ distinct]; apply sum_congr rfl; intro j _
    rw [expected_degree ps _ distinct]
  simpa only [upper,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,md,upperFee,sum_mul,mul_assoc,sign,one_mul,c] using summed
def profiles:List (List ℕ)→ℕ→ℕ→List (ℕ × ℕ)
  | [],_,_=>[]
  | ps::bs,k,n=>(hits ps n,k)::profiles bs (k+1) n
def fees:List (List ℕ)→ℕ→ℝ × ℝ
  | [],_=>(1,0)
  | ps::bs,k =>
    let (u,e):=fees bs (k+1)
    (upperFee ps k*u,errFee ps k*u + upperFee ps k*e)
private theorem unchanged (bs:List (List ℕ)) (k p n:ℕ)
    (pr: ∀ r∈ bs.flatten,Nat.Prime r) (outside:p ∉ bs.flatten) (pp:Nat.Prime p) :
    profiles bs k (p*n)=profiles bs k n:=by
  induction bs generalizing k with
  | nil=>rfl
  | cons xs bs ih =>
    have tail (r) (rm:r∈ bs.flatten):=pr r (by simp [rm])
    have out:p ∉ bs.flatten:=fun h=>outside (by simp [h])
    have hh:hits xs (p*n)=hits xs n:=by
      unfold hits; congr 1
      apply List.filter_congr
      intro r rm
      have rp:=pr r (by simp [rm])
      have nd: ¬r∣ p:=fun h=>outside (by
        have e:=(Nat.prime_dvd_prime_iff_eq rp pp).mp h
        simp [←e,rm])
      simp [rp.dvd_mul,nd]
    simp only [profiles,hh,ih _ tail out]
theorem joint (bs:List (List ℕ)) (k:ℕ) (unique:bs.flatten.Nodup)
    (prime: ∀ p∈ bs.flatten,Nat.Prime p) :
    Transfer (fun n=>((widths (profiles bs k n)).1:ℝ)) (model (bs.map probs) k).1 (fees bs k).1 ∧
    Transfer (fun n=>((widths (profiles bs k n)).2:ℝ)) (model (bs.map probs) k).2 (fees bs k).2:=by
  induction bs generalizing k with
  | nil=>simpa [profiles,widths,model,fees] using And.intro base zero
  | cons ps bs ih =>
    have split:=List.nodup_append.mp unique
    have head (p) (pm:p∈ ps):=prime p (by simp [pm])
    have tail (p) (pm:p∈ bs.flatten):=prime p (by simp [pm])
    have inv (p) (pm:p∈ ps) (n):=unchanged bs (k+1) p n tail
      (fun h=>split.2.2 p pm p h rfl) (head p pm)
    obtain ⟨u,e⟩:=ih (k+1) split.2.1 tail
    have uu:=adjoin_upper u ps split.1 head k (fun p pm n=>by rw [inv p pm n])
    have ue:=adjoin_upper e ps split.1 head k (fun p pm n=>by rw [inv p pm n])
    have eu:=degree u ps split.1 head (2*k+1) (fun p pm n=>by rw [inv p pm n])
    refine ⟨?_,?_⟩
    · simpa only [profiles,widths,List.map_cons,model,fees,Int.cast_mul] using uu
    · simpa only [profiles,widths,List.map_cons,model,fees,Int.cast_add,Int.cast_mul,Int.cast_natCast,
        errorMean,errFee] using add eu ue
end
end P74.P6
end
section
namespace P74.P7
open Finset P0 P2
noncomputable section
theorem log_mass (P:Finset ℕ) (Y:ℕ) (yp:0<Y)
    (hp: ∀ p∈ P,Nat.Prime p∧p≤ Y) :
    ∑ p∈ P,Real.log p / p≤2*Real.log Y:=by
  have term (p) (pm:p∈ P) :
      (Y:ℝ)/p≤2*block (mult p) 0 Y:=by
    change _≤2*block (fun n=>if p∣ n then 1 else 0) 0 Y
    rw [initial_block,mul_one]
    have pos:=(hp p pm).1.pos
    have div:1≤ Y/p:=(Nat.le_div_iff_mul_le pos).mpr (by simpa using (hp p pm).2)
    apply (div_le_iff₀ (by exact_mod_cast pos)).mpr
    exact_mod_cast (show Y≤2*(Y/p)*p by nlinarith only [(Nat.lt_mul_div_succ Y pos).le,Nat.mul_le_mul_left p div])
  have site (n:ℕ) (hn:0<n) (ny:n≤ Y) :
      ∑ p∈ P,Real.log p * mult p n≤ Real.log Y:=by
    let F:=P.filter (fun p=>p∣ n)
    have prime (p) (pm:p∈ F):=(hp p (mem_filter.mp pm).1).1
    have dv:=prod_primes_dvd n (fun p pm=>(prime p pm).prime) (fun p pm=>(mem_filter.mp pm).2)
    have idn: ∑ p∈ P,Real.log p * mult p n= ∑ p∈ F,Real.log p:=by
      simp [F,sum_filter,mult,mul_ite]
    rw [idn,←Real.log_prod (f:=fun p:ℕ=>(p:ℝ)) (fun p pm=>(by exact_mod_cast (prime p pm).ne_zero:(p:ℝ) ≠ 0))]
    apply Real.log_le_log (prod_pos fun p pm=>by exact_mod_cast (prime p pm).pos)
    rw [←Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd hn dv).trans ny
  have bound:=sum_le_sum (s:=range Y) (fun k hk=>site (0+k+1) (by omega) (by have:=mem_range.mp hk; omega))
  simp only [sum_const,nsmul_eq_mul,card_range] at bound
  rw [sum_comm] at bound
  have estimates:=sum_le_sum (fun p pm=>mul_le_mul_of_nonneg_left (term p pm)
    (Real.log_nonneg (x:=(p:ℝ)) (by exact_mod_cast (hp p pm).1.one_le)))
  have rhs: ∑ p∈ P,Real.log p * (2*block (mult p) 0 Y) =
      2*(∑ p∈ P, ∑ k∈ range Y,Real.log p*mult p (0+k+1)):=by
    simp only [block,←mul_sum]; ring_nf; rw [sum_mul]
  rw [rhs] at estimates
  apply le_of_mul_le_mul_left (a:=(Y:ℝ)) _ (by exact_mod_cast yp)
  rw [mul_sum]
  calc
    _= ∑ p∈ P,Real.log p*((Y:ℝ)/p):=by apply sum_congr rfl; intro p _; ring
    _≤_:=by linarith only [estimates,bound]
def mass (P:Finset ℕ):= ∏ p∈ P,(1-1/(p:ℝ))
private theorem local_factor (p u:ℝ) (p2:2≤ p) (un:0≤ u) (us:u≤1/4) :
    (1-1/p)/(1-Real.exp u/p)≤ Real.exp (8*u/p):=by
  have pp:0<p:=by linarith
  have eu:=Real.exp_bound_div_one_sub_of_interval un (by linarith)
  have e:Real.exp u≤1+2*u:=by
    apply eu.trans
    apply (div_le_iff₀ (by linarith:0<1-u)).mpr
    nlinarith [mul_nonneg un (show 0≤1-2*u by linarith)]
  have ed:Real.exp u/p≤3/4:=(div_le_iff₀ pp).mpr (by linarith)
  have d:0 < 1-Real.exp u/p:=by linarith
  have idn:(1-1/p)/(1-Real.exp u/p)=1 + ((Real.exp u-1)/p)/(1-Real.exp u/p):=by
    apply (div_eq_iff d.ne').mpr
    rw [add_mul,div_mul_cancel₀ _ d.ne']; ring
  rw [idn]
  apply le_trans _ (Real.add_one_le_exp _)
  have h:(Real.exp u-1)/p≤(8*u/p)*(1-Real.exp u/p):=by
    have m:=mul_le_mul_of_nonneg_left (show 1/4≤1-Real.exp u/p by linarith)
      (show 0≤8*u/p by positivity)
    apply (div_le_div_of_nonneg_right (show Real.exp u-1≤2*u by linarith) pp.le).trans
    convert m using 1; ring
  linarith only [(div_le_iff₀ d).mpr h]
theorem euler_moment (P:Finset ℕ) (Y:ℕ) (yp:0<Y)
    (hp: ∀ p∈ P,Nat.Prime p∧p≤ Y) (t:ℝ) (tn:0≤ t)
    (scale:t*Real.log Y≤1/4) :
    (∏ p∈ P,(1-1/(p:ℝ))/(1-Real.exp (t*Real.log p)/p))≤ Real.exp 4:=by
  have est (p) (pm:p∈ P):=local_factor p (t*Real.log p)
    (by exact_mod_cast (hp p pm).1.two_le)
    (mul_nonneg tn (Real.log_nonneg (x:=(p:ℝ)) (by exact_mod_cast (hp p pm).1.one_le)))
    ((mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (hp p pm).1.pos)
      (by exact_mod_cast (hp p pm).2)) tn).trans scale)
  have nn (p) (pm:p∈ P) :
      0≤(1-1/(p:ℝ))/(1-Real.exp (t*Real.log p)/p):=by
    have pp:(0:ℝ)<p:=by exact_mod_cast (hp p pm).1.pos
    have us:=(mul_le_mul_of_nonneg_left (Real.log_le_log pp (by exact_mod_cast (hp p pm).2)) tn).trans scale
    have ep:=Real.exp_bound_div_one_sub_of_interval
      (mul_nonneg tn (Real.log_nonneg (x:=(p:ℝ)) (by exact_mod_cast (hp p pm).1.one_le))) (by linarith:t*Real.log p<1)
    have two:(2:ℝ)≤ p:=by exact_mod_cast (hp p pm).1.two_le
    apply div_nonneg (by rw [sub_nonneg,div_le_one pp]; linarith)
    apply sub_nonneg.mpr ((div_le_one pp).mpr (ep.trans _))
    apply (div_le_iff₀ (by linarith:0 < 1-t*Real.log p)).mpr
    nlinarith [mul_le_mul_of_nonneg_right two (show 0≤1-t*Real.log p by linarith)]
  apply (prod_le_prod nn est).trans
  rw [←Real.exp_sum,Real.exp_le_exp]
  have eqn: ∑ p∈ P,8*(t*Real.log p)/p=(8*t)*∑ p∈ P,Real.log p/p:=by
    rw [mul_sum]; apply sum_congr rfl; intro p _; ring
  rw [eqn]
  nlinarith only [mul_le_mul_of_nonneg_left (log_mass P Y yp hp) tn,scale]
theorem smooth_series (P:Finset ℕ) (hp: ∀ p∈ P,Nat.Prime p) (t:ℝ) (ht:t<1) :
    HasSum (fun n:Nat.factoredNumbers P=>mass P*((n.val:ℝ)^(t-1)))
      (∏ p∈ P,(1-1/(p:ℝ))/(1-Real.exp (t*Real.log p)/p)):=by
  let f:=fun n:ℕ=>(n:ℝ)^(t-1)
  have eqn (p j:ℕ):f (p^j)=(f p)^j:=by
    simp only [f,Nat.cast_pow,←Real.rpow_natCast_mul (Nat.cast_nonneg _),
      ←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    rw [mul_comm]
  have geom (p:ℕ) (pr:Nat.Prime p):0≤ f p∧f p < 1 :=
    ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast pr.one_lt) (by linarith)⟩
  have fact:=EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f:=f) (by simp [f]) (fun {m n} _=>by simp [f,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)])
    (fun {p} pr=>by
      simp only [eqn,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (geom p pr).1 _)]
      exact summable_geometric_of_lt_one (geom p pr).1 (geom p pr).2) P
  have h:=fact.2.mul_left (mass P)
  have primes:P.filter Nat.Prime=P:=filter_true_of_mem hp
  rw [primes] at h
  suffices eqprod:(∏ p∈ P,(1-1/(p:ℝ))/(1-Real.exp (t*Real.log p)/p)) =
      mass P * ∏ p∈ P, ∑' j:ℕ,f (p^j) by rw [eqprod]; exact h
  unfold mass
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro p pm
  have pp:0 < (p:ℝ):=by exact_mod_cast (hp p pm).pos
  simp only [eqn,tsum_geometric_of_lt_one (geom p (hp p pm)).1 (geom p (hp p pm)).2]
  simp [f,Real.rpow_sub_one pp.ne',Real.rpow_def_of_pos pp,div_eq_mul_inv,mul_comm]
theorem total_probability (P:Finset ℕ) (hp: ∀ p∈ P,Nat.Prime p) :
    HasSum (fun n:Nat.factoredNumbers P=>mass P/(n.val:ℝ)) 1:=by
  have eqn (p) (pm:p∈ P):(1:ℝ)-1/p ≠ 0:=by
    have a:(1:ℝ)<p:=by exact_mod_cast (hp p pm).one_lt
    exact ne_of_gt (sub_pos.mpr ((div_lt_one (by linarith:0<(p:ℝ))).mpr a))
  have h:=smooth_series P hp 0 (by norm_num)
  simp only [zero_sub,Real.rpow_neg_one,zero_mul,Real.exp_zero] at h
  have prod:(∏ p∈ P,(1-1/(p:ℝ))/(1-1/(p:ℝ)))=1 :=
    prod_eq_one (fun p pm=>div_self (eqn p pm))
  rw [prod] at h
  simpa only [div_eq_mul_inv] using h
theorem tail (P:Finset ℕ) (Y:ℕ) (yp:0<Y) (hp: ∀ p∈ P,Nat.Prime p∧p≤ Y)
    (t T:ℝ) (tn:0≤ t) (ht:t<1) (scale:t*Real.log Y≤1/4) (tp:0<T) :
    (∑' n:Nat.factoredNumbers P,if T≤(n.val:ℝ) then mass P/(n.val:ℝ) else 0)
      ≤ Real.exp 4 / T^t:=by
  have pr:=fun p pm=>(hp p pm).1
  have norm:=total_probability P pr
  have mom:=smooth_series P pr t ht
  have mn:0≤ mass P:=prod_nonneg fun p pm=>sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast (hp p pm).1.pos)).mpr (by exact_mod_cast (hp p pm).1.one_le))
  let tailTerm:=fun n:Nat.factoredNumbers P=>if T≤(n.val:ℝ) then mass P/(n.val:ℝ) else 0
  have nn (n:Nat.factoredNumbers P):0 < (n.val:ℝ):=by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.mem_factoredNumbers.mp n.property).1
  have summ:Summable tailTerm:=Summable.of_nonneg_of_le
    (fun n=>by dsimp [tailTerm]; split <;> positivity)
    (fun n=>by dsimp [tailTerm]; split <;> first | rfl | positivity) norm.summable
  have point (n:Nat.factoredNumbers P):T^t*tailTerm n≤ mass P*(n.val:ℝ)^(t-1):=by
    dsimp [tailTerm]
    rw [Real.rpow_sub_one (nn n).ne']
    split_ifs with h
    · have est:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow tp.le h tn)
        (div_nonneg mn (nn n).le)
      linarith only [show T^t*(mass P/(n.val:ℝ))≤ mass P*((n.val:ℝ)^t/n.val) by
        simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using est]
    · rw [mul_zero]; positivity
  have bound:=(summ.mul_left (T^t)).tsum_le_tsum point mom.summable
  rw [tsum_mul_left,mom.tsum_eq] at bound
  apply (le_div_iff₀ (Real.rpow_pos_of_pos tp t)).mpr
  rw [mul_comm]
  exact bound.trans (euler_moment P Y yp hp t tn scale)
theorem cube_root_tail (P:Finset ℕ) (Y:ℕ) (hy:2≤ Y)
    (hp: ∀ p∈ P,Nat.Prime p∧p≤ Y) (H:ℝ) (hH:0<H) :
    (∑' n:Nat.factoredNumbers P,if H^(1/3:ℝ)≤(n.val:ℝ) then mass P/(n.val:ℝ) else 0)
      ≤ Real.exp (4-Real.log H/(12*Real.log Y)):=by
  have ly:1/4 < Real.log Y:=by
    apply (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega:0<Y))).mpr
    have h:=Real.exp_bound_div_one_sub_of_interval (by norm_num:0≤(1/4:ℝ)) (by norm_num)
    have yr:(2:ℝ)≤ Y:=by exact_mod_cast hy
    norm_num at h; linarith
  let t:=1/(4*Real.log Y)
  have den:0 < 4*Real.log Y:=by linarith
  have sm:t < 1:=(div_lt_one den).mpr (by linarith)
  have scale:t*Real.log Y≤1/4:=by dsimp [t]; field_simp; linarith
  apply (tail P Y (by omega) hp t _ (by dsimp [t]; positivity) sm scale (Real.rpow_pos_of_pos hH _)).trans_eq
  rw [←Real.rpow_mul hH.le,Real.rpow_def_of_pos hH,←Real.exp_sub]
  congr 1
  dsimp [t]; ring
end
end P74.P7
end
section
namespace P74.P8
open Finset
noncomputable section
theorem event_error {α:Type*} (p a:α→ℝ) (S:Finset α) (B:Set α)
    (pn: ∀ i,0≤ p i) (an: ∀ i,0≤ a i) (pm:HasSum p 1) (am:HasSum a 1)
    (ε δ:ℝ) (en:0≤ε) (dn:0≤δ)
    (atoms: ∀ i∈ S,p i - a i≤ε*p i + δ) :
    |(∑' i,B.indicator p i) - ∑' i,B.indicator a i| ≤
      ε+δ*S.card+∑' i,(S:Set α)ᶜ.indicator p i:=by
  classical
  let c:=(S:Set α).indicator (fun _=>δ)
  have cs:HasSum c (δ*S.card):=by
    have e:HasSum c (∑ i∈ S,c i):=hasSum_sum_of_ne_finset_zero (s:=S) (f:=c)
      (fun i hi=>by simp [c,hi])
    have sum:(∑ i∈ S,c i)= ∑ _i∈ S,δ :=
      sum_congr rfl (fun i im=>by simp [c,im])
    rwa [sum,sum_const,nsmul_eq_mul,mul_comm] at e
  have ts:=pm.summable.indicator (S:Set α)ᶜ
  have budget:=((pm.mul_left ε).add cs).add ts.hasSum
  have loss (A:Set α) :
      (∑' i,A.indicator p i) - ∑' i,A.indicator a i ≤
        ε+δ*S.card+∑' i,(S:Set α)ᶜ.indicator p i:=by
    have pt (i):A.indicator p i - A.indicator a i ≤
        (ε*p i+c i)+(S:Set α)ᶜ.indicator p i:=by
      by_cases ia:i∈ A <;> by_cases ins:i∈ S <;>
        simp [Set.indicator,ia,ins,c] <;> first | linarith only [atoms i ins] | nlinarith only [mul_nonneg en (pn i),pn i,an i,dn]
    have u:=((pm.summable.indicator A).sub (am.summable.indicator A)).tsum_le_tsum pt budget.summable
    rw [(pm.summable.indicator A).tsum_sub (am.summable.indicator A),budget.tsum_eq] at u
    simpa using u
  have split (f:α→ℝ) (hf:HasSum f 1) :
      (∑' i,B.indicator f i) + (∑' i,Bᶜ.indicator f i)=1:=by
    rw [←(hf.summable.indicator B).tsum_add (hf.summable.indicator Bᶜ)]
    convert hf.tsum_eq using 1
    congr 1; funext i; by_cases h:i∈ B <;> simp [Set.indicator,h]
  exact abs_le.mpr ⟨by linarith only [loss Bᶜ,split p pm,split a am],loss B⟩
theorem smooth_event (P:Finset ℕ) (Y:ℕ) (hy:2≤ Y)
    (hp: ∀ p∈ P,Nat.Prime p∧p≤ Y) (H:ℝ) (hH:0<H)
    (a:Nat.factoredNumbers P→ℝ) (an: ∀ n,0≤ a n) (am:HasSum a 1)
    (ε δ:ℝ) (en:0≤ε) (dn:0≤δ)
    (atoms: ∀ n:Nat.factoredNumbers P,(n.val:ℝ)<H^(1/3:ℝ) →
      P7.mass P/n.val - a n≤ε*(P7.mass P/n.val)+δ)
    (B:Set (Nat.factoredNumbers P)) :
    |(∑' n,B.indicator (fun n:Nat.factoredNumbers P=>P7.mass P/n.val) n) -
        ∑' n,B.indicator a n| ≤
      ε+δ*(H^(1/3:ℝ)+1)+Real.exp (4-Real.log H/(12*Real.log Y)):=by
  classical
  let T:=H^(1/3:ℝ)
  let S:=(range ⌈T⌉₊).subtype (· ∈ Nat.factoredNumbers P)
  have mem (n:Nat.factoredNumbers P):n∈ S↔(n.val:ℝ)<T:=by
    simp [S,Nat.lt_ceil]
  have cnt:(S.card:ℝ)≤ T+1:=by
    have le:S.card≤ ⌈T⌉₊ := by
      simpa [S,Finset.subtype] using card_le_card
        (filter_subset (fun n=>n∈ Nat.factoredNumbers P) (range ⌈T⌉₊))
    exact (Nat.cast_le.mpr le).trans (Nat.ceil_lt_add_one (Real.rpow_nonneg hH.le _)).le
  have mn:0≤ P7.mass P:=prod_nonneg fun p pm=>sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast (hp p pm).1.pos)).mpr (by exact_mod_cast (hp p pm).1.one_le))
  have e:=event_error (fun n:Nat.factoredNumbers P=>P7.mass P/n.val)
    a S B (fun n=>by positivity) an (P7.total_probability P (fun p pm=>(hp p pm).1))
    am ε δ en dn (fun n h=>atoms n ((mem n).mp h))
  have eqn (n:Nat.factoredNumbers P) :
      (S:Set (Nat.factoredNumbers P))ᶜ.indicator (fun n=>P7.mass P/(n.val:ℝ)) n =
        if T≤(n.val:ℝ) then P7.mass P/(n.val:ℝ) else 0:=by
    simp [Set.indicator,mem,not_lt]
  simp only [eqn] at e
  linarith only [e,mul_le_mul_of_nonneg_left cnt dn,P7.cube_root_tail P Y hy hp H hH]
def part (P:Finset ℕ) (n:ℕ):Nat.factoredNumbers P :=
  ⟨_,Nat.prod_mem_factoredNumbers P n⟩
theorem part_mul (P:Finset ℕ) (a b:ℕ) (ha:a≠0) (hb:b≠0) :
    (part P (a*b)).val=(part P a).val*(part P b).val:=by
  have perm:=(Nat.perm_primeFactorsList_mul ha hb).filter (fun p=>decide (p∈ P))
  simpa [part,List.filter_append] using perm.prod_eq
private theorem rough_part (P:Finset ℕ) (n:ℕ) (rough: ∀ p∈ P, ¬p∣ n) :
    (part P n).val=1:=by
  have empty:(n.primeFactorsList.filter (fun p=>decide (p∈ P)))=[]:=by
    apply List.filter_eq_nil_iff.mpr
    intro p pm
    simpa using (show p ∉ P from fun hp=>rough p hp (Nat.dvd_of_mem_primeFactorsList pm))
  simp [part,empty]
theorem rough_invariance (P:Finset ℕ) (d n:ℕ) (hd:d≠0) (hn:n≠0)
    (rough: ∀ p∈ P, ¬p∣ d):part P (d*n)=part P n:=by
  apply Subtype.ext
  rw [part_mul P d n hd hn,rough_part P d rough,one_mul]
theorem exact_class (P:Finset ℕ) (hp: ∀ p∈ P,Nat.Prime p)
    (a:Nat.factoredNumbers P) (n:ℕ) (hn:n≠0) :
    part P n=a↔a.val∣ n∧ ∀ p∈ P, ¬p∣ n/a.val:=by
  have pos:=Nat.pos_of_ne_zero (Nat.mem_factoredNumbers.mp a.property).1
  have fixed:(part P a.val).val=a.val:=by
    change (a.val.primeFactorsList.filter (fun p=>decide (p∈ P))).prod=a.val
    rw [List.filter_eq_self.mpr (fun p pm=>decide_eq_true (a.property.2 p pm))]
    exact Nat.prod_primeFactorsList pos.ne'
  have splits (dv:a.val∣ n):(part P n).val=a.val*(part P (n/a.val)).val:=by
    have eqn:=Nat.mul_div_cancel' dv
    have nz:n/a.val ≠ 0:=fun h=>hn (by simpa [h] using eqn.symm)
    conv_lhs=>rw [←eqn,part_mul P _ _ pos.ne' nz,fixed]
  constructor
  · intro e
    have dv:a.val∣ n:=by
      rw [←e]
      change (List.filter _ _).prod∣ n
      calc
        _∣ n.primeFactorsList.prod:=(List.filter_sublist ..).prod_dvd_prod
        _=n:=Nat.prod_primeFactorsList hn
    refine ⟨dv,?_⟩
    have prod:=splits dv
    rw [e] at prod
    have one:(part P (n/a.val)).val=1 :=
      Nat.eq_of_mul_eq_mul_left pos (show a.val*(part P (n/a.val)).val=a.val*1 by simpa using prod.symm)
    intro p pm hit
    have nz:n/a.val ≠ 0:=fun h=>hn (by simpa [h] using (Nat.mul_div_cancel' dv).symm)
    have mem:=(Nat.mem_primeFactorsList nz).mpr ⟨hp p pm,hit⟩
    have bad:p∣(part P (n/a.val)).val:=List.dvd_prod (List.mem_filter.mpr ⟨mem,by simpa using pm⟩)
    rw [one] at bad
    exact (hp p pm).ne_one (Nat.dvd_one.mp bad)
  · rintro ⟨dv,rough⟩
    exact Subtype.ext (by rw [splits dv,rough_part P _ rough,mul_one])
private theorem empirical_event {α:Type*} [DecidableEq α] (f:ℕ→α) (H:ℕ)
    (B:Set α) [DecidablePred (· ∈ B)] :
    HasSum (B.indicator (fun n=>(((range H).filter (fun k=>f k=n)).card:ℝ)/H))
      ((((range H).filter (fun k=>f k∈ B)).card:ℝ)/H):=by
  classical
  let g:=fun k n=>if n=f k then (if f k∈ B then (1:ℝ)/H else 0) else 0
  have h:=hasSum_sum (s:=range H) (f:=g) (fun k _ =>
    hasSum_ite_eq (f k) (if f k∈ B then (1:ℝ)/H else 0))
  have val (n:α):B.indicator (fun n=>(((range H).filter (fun k=>f k=n)).card:ℝ)/H) n =
      ∑ k∈ range H,g k n:=by
    by_cases mem:n∈ B
    · rw [Set.indicator_of_mem mem]
      have term (k):g k n=if f k=n then (1:ℝ)/H else 0:=by
        by_cases eqn:f k=n <;> simp [g,eqn,mem,Ne.symm]
      simp only [term,←sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
    · rw [Set.indicator_of_notMem mem]
      symm; apply sum_eq_zero; intro k _
      by_cases eqn:f k=n <;> simp [g,eqn,mem,Ne.symm]
  simp only [funext val]
  simpa only [←sum_filter,sum_const,nsmul_eq_mul,mul_one_div] using h
theorem interval_event (P:Finset ℕ) (Y s H:ℕ) (hy:2≤ Y) (hH:0<H)
    (hp: ∀ p∈ P,Nat.Prime p∧p≤ Y)
    (ε δ:ℝ) (en:0≤ε) (dn:0≤δ)
    (atoms: ∀ n:Nat.factoredNumbers P,(n.val:ℝ)<(H:ℝ)^(1/3:ℝ) →
      P7.mass P/n.val - (((range H).filter (fun k=>part P (s+k+1)=n)).card:ℝ)/H
        ≤ ε*(P7.mass P/n.val)+δ)
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)] :
    |(∑' n,B.indicator (fun n:Nat.factoredNumbers P=>P7.mass P/n.val) n) -
      (((range H).filter (fun k=>part P (s+k+1)∈ B)).card:ℝ)/H| ≤
        ε+δ*((H:ℝ)^(1/3:ℝ)+1)+Real.exp (4-Real.log H/(12*Real.log Y)):=by
  classical
  let f:=fun k=>part P (s+k+1)
  let a:=fun n=>(((range H).filter (fun k=>f k=n)).card:ℝ)/H
  have full:=empirical_event f H Set.univ
  have am:HasSum a 1:=by simpa [a,Nat.ne_of_gt hH] using full
  have est:=smooth_event P Y hy hp H (by exact_mod_cast hH) a (fun n=>by dsimp [a]; positivity)
    am ε δ en dn atoms B
  have obs:=(empirical_event f H B).tsum_eq
  change (∑' n,B.indicator a n)=_ at obs
  rwa [obs] at est
end
end P74.P8
end
section
namespace P74.P9
open Finset P6 P8 P7 P4 P3 P0 P2
noncomputable section
private theorem degree_count (n h:ℕ):(∑ j∈ range (h+1),n.choose j)≤(n+1)^h:=by
  induction h with
  | zero=>simp
  | succ h ih =>
    rw [sum_range_succ,pow_succ]
    have hi:=(Nat.choose_le_pow n (h+1)).trans
      (show n^(h+1)≤(n+1)^h*n by rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) h))
    nlinarith only [ih,hi]
def fit:List (List ℕ)→ℝ→Prop
  | [],_=>True
  | ps::bs,u=>(ps.toFinset.card:ℝ)+1≤ Real.exp u∧fit bs (u/2)
theorem fee_bound (bs:List (List ℕ)) (k:ℕ) (u:ℝ) (un:0≤ u) (ok:fit bs u) :
    0≤(fees bs k).1∧0≤(fees bs k).2 ∧
      (fees bs k).1+(fees bs k).2≤ Real.exp (u*(4*k+6)):=by
  induction bs generalizing k u with
  | nil=>simp only [fees,zero_le_one,le_refl,add_zero,true_and,Real.one_le_exp_iff]; positivity
  | cons ps bs ih =>
    obtain ⟨size,rest⟩:=ok
    obtain ⟨nu,ne,bd⟩:=ih (k+1) (u/2) (by positivity) rest
    have eu:0≤ upperFee ps k:=sum_nonneg fun _ _=>Nat.cast_nonneg _
    have ee:0≤ errFee ps k:=Nat.cast_nonneg _
    have small:upperFee ps k+errFee ps k≤((ps.toFinset.card:ℝ)+1)^(2*k+1):=by
      unfold upperFee errFee
      simp only [card_powersetCard]
      exact_mod_cast (show (∑ j∈ range (2*k+1),ps.toFinset.card.choose j)+
        ps.toFinset.card.choose (2*k+1)≤_ by rw [←sum_range_succ]; exact degree_count _ _)
    have est:=small.trans (pow_le_pow_left₀ (by positivity) size _)
    rw [←Real.exp_nat_mul] at est
    have full:=mul_le_mul est bd (add_nonneg nu ne) (Real.exp_pos _).le
    rw [←Real.exp_add] at full
    simp only [fees]
    refine ⟨mul_nonneg eu nu,add_nonneg (mul_nonneg ee nu) (mul_nonneg eu ne),?_⟩
    have idn:((2*k+1:ℕ):ℝ)*u + u/2*(4*((k+1:ℕ):ℝ)+6)=u*(4*k+6):=by push_cast; ring
    rw [idn] at full
    nlinarith only [full,mul_nonneg ee ne]
private theorem no_hit_indicator (bs:List (List ℕ)) (k n:ℕ) :
    ((profiles bs k n).map (fun b=>emptyHit b.1)).prod =
      if ∀ p∈ bs.flatten, ¬p∣ n then 1 else 0:=by
  classical
  induction bs generalizing k with
  | nil=>simp [profiles]
  | cons ps bs ih =>
    have emp:hits ps n=0↔ ∀ p∈ ps, ¬p∣ n:=by
      simp [hits,List.filter_eq_nil_iff]
    simp only [profiles,List.map_cons,List.prod_cons]
    rw [ih]
    have both:(∀ p∈(ps::bs).flatten, ¬p∣ n) ↔
        (∀ p∈ ps, ¬p∣ n)∧(∀ p∈ bs.flatten, ¬p∣ n):=by
      simp only [List.flatten_cons,List.mem_append,or_imp,forall_and]
    simp only [emptyHit,emp,both]
    split_ifs <;> simp_all
private theorem mass_eq (bs:List (List ℕ)) (nd:bs.flatten.Nodup) :
    noHits (bs.map probs)=mass bs.flatten.toFinset:=by
  rw [mass,List.prod_toFinset _ nd]
  induction bs with
  | nil=>simp [noHits]
  | cons ps bs ih =>
    have tail:=List.Nodup.of_append_right nd
    simpa [noHits,probs,miss,List.map_map,Function.comp_def] using
      congrArg (fun a=>(ps.map (fun p:ℕ=>1-1/(p:ℝ))).prod*a) (ih tail)
theorem exact_lower (bs:List (List ℕ)) (k s H:ℕ) (u:ℝ)
    (nd:bs.flatten.Nodup) (prime: ∀ p∈ bs.flatten,Nat.Prime p)
    (good: ∀ xs∈ bs.map probs,valid xs∧xs.sum≤2)
    (un:0≤ u) (size:fit bs u) (cut:2*rate k≤1)
    (a:Nat.factoredNumbers bs.flatten.toFinset) :
    ((H:ℝ)/a.val) * (mass bs.flatten.toFinset*(1-2*rate k)) ≤
      (((range H).filter (fun i=>part bs.flatten.toFinset (s+i+1)=a)).card:ℝ)
        + Real.exp (u*(4*k+6)):=by
  classical
  let P:=bs.flatten.toFinset
  let U:=fun n:ℕ=>((widths (profiles bs k n)).1:ℝ)
  let E:=fun n:ℕ=>((widths (profiles bs k n)).2:ℝ)
  have pos:=Nat.pos_of_ne_zero (Nat.mem_factoredNumbers.mp a.property).1
  have pr (p) (pm:p∈ P):=prime p (List.mem_toFinset.mp pm)
  have site (n:ℕ) (nz:n≠0) :
      mult a.val n*U (n/a.val) - mult a.val n*E (n/a.val) ≤
        if part P n=a then 1 else 0:=by
    have sw:=(sandwich (profiles bs k (n/a.val))).2.2
    rw [no_hit_indicator] at sw
    by_cases dv:a.val∣ n
    · have iff:=exact_class P pr a n nz
      by_cases rough: ∀ p∈ P, ¬p∣ n/a.val
      · have r: ∀ p∈ bs.flatten, ¬p∣ n/a.val:=fun p pm=>rough p (List.mem_toFinset.mpr pm)
        simp only [if_pos r] at sw
        simp only [mult,if_pos dv,one_mul,if_pos (iff.mpr ⟨dv,rough⟩)]
        dsimp [U,E]; exact_mod_cast sw
      · have r: ¬∀ p∈ bs.flatten, ¬p∣ n/a.val :=
          fun h=>rough (fun p pm=>h p (List.mem_toFinset.mp pm))
        simp only [if_neg r] at sw
        simp only [mult,if_pos dv,one_mul,if_neg (fun h=>rough (iff.mp h).2)]
        dsimp [U,E]; exact_mod_cast sw
    · simp [mult,dv]; split <;> norm_num
  obtain ⟨up,err⟩:=joint bs k nd prime
  have first:=(abs_le.mp (up a.val s H pos)).1
  have second:=(abs_le.mp (err a.val s H pos)).2
  have cnt:=sum_le_sum (s:=range H) (fun i _=>site (s+i+1) (by omega))
  simp only [sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at cnt
  have ind:=independent_lower (bs.map probs) k good cut
  rw [mass_eq bs nd] at ind
  have low:=mul_le_mul_of_nonneg_left ind (show 0≤(H:ℝ)/a.val by positivity)
  have fee:=(fee_bound bs k u un size).2.2
  simp only [block] at first second
  dsimp [U,E] at cnt
  change _≤(((range H).filter (fun i=>part P (s+i+1)=a)).card:ℝ) + _
  nlinarith only [first,second,cnt,low,fee]
theorem event_bound (bs:List (List ℕ)) (k s H Y:ℕ) (u:ℝ) (hy:2≤ Y) (hH:0<H)
    (nd:bs.flatten.Nodup) (prime: ∀ p∈ bs.flatten,Nat.Prime p∧p≤ Y)
    (good: ∀ xs∈ bs.map probs,valid xs∧xs.sum≤2)
    (un:0≤ u) (size:fit bs u) (cut:2*rate k≤1)
    (B:Set (Nat.factoredNumbers bs.flatten.toFinset)) [DecidablePred (· ∈ B)] :
    |(∑' n,B.indicator (fun n:Nat.factoredNumbers bs.flatten.toFinset =>
        mass bs.flatten.toFinset/n.val) n) -
      (((range H).filter (fun i=>part bs.flatten.toFinset (s+i+1)∈ B)).card:ℝ)/H| ≤
      2*rate k + (Real.exp (u*(4*k+6))/H)*((H:ℝ)^(1/3:ℝ)+1)
        + Real.exp (4-Real.log H/(12*Real.log Y)):=by
  have hn:(0:ℝ)<H:=by exact_mod_cast hH
  apply interval_event _ Y s H hy hH (fun p pm=>prime p (List.mem_toFinset.mp pm)) _ _
    (by unfold rate; positivity) (by positivity)
  intro n _
  have lo:=exact_lower bs k s H u nd (fun p pm=>(prime p pm).1) good un size cut n
  have div:=div_le_div_of_nonneg_right lo hn.le
  rw [add_div] at div
  have eqn (m:ℝ):((H:ℝ)/n.val)*(m*(1-2*rate k))/H =
      m/n.val - 2*rate k*(m/n.val):=by field_simp
  rw [eqn] at div
  linarith only [div]
end
end P74.P9
end
section
namespace P74.P10
open Finset P2 P0
def quotients (E:Finset ℕ):=E.biUnion Nat.divisors
theorem lcm_row (E:Finset ℕ) (ep: ∀ f∈ E,0 < f) {e:ℕ} (he:0 < e) :
    ∑ f∈ E,(1:ℝ)/(e.lcm f)≤(1:ℝ)/e * (e.divisors.card * reciprocal (quotients E)):=by
  let code:=fun f:ℕ=>(e.gcd f,f/(e.gcd f))
  have recover (f:ℕ):(code f).1 * (code f).2=f:=Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have inside {f:ℕ} (hf:f∈ E):code f∈ e.divisors ×ˢ quotients E:=by
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,he.ne'⟩,?_⟩
    apply mem_biUnion.mpr ⟨f,hf,?_⟩
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..),(ep f hf).ne'⟩
  have ident (f:ℕ):e.lcm f=e*(code f).2:=by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left f he)
    rw [Nat.gcd_mul_lcm]
    calc
      e*f=e*((code f).1*(code f).2):=by rw [recover]
      _=_:=by dsimp [code]; ring
  let weight:=fun c:ℕ × ℕ=>(1:ℝ)/e * (1/c.2)
  calc
    _= ∑ f∈ E,weight (code f):=by
      apply sum_congr rfl
      intro f _
      simp [ident,weight,div_eq_mul_inv,mul_comm]
    _= ∑ c∈ E.image code,weight c:=by
      apply (sum_image _).symm
      intro a _ b _ hab
      simpa only [recover] using congrArg (fun x:ℕ × ℕ=>x.1*x.2) hab
    _≤ ∑ c∈ e.divisors ×ˢ quotients E,weight c:=by
      apply sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun _ h=>inside h)
      intro c _ _
      dsimp [weight]; positivity
    _=_:=by simp [sum_product,weight,←mul_sum,reciprocal]
def sites (Q q s X e:ℕ):=(range X).filter
  (fun k=>Q*e∣ s+k+1∧ ¬(Q*e)*q∣ s+k+1)
theorem mult_count (d s X:ℕ) :
    (((range X).filter (fun k=>d∣ s+k+1)).card:ℝ)=block (mult d) s X:=by
  simp only [mult,block,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
theorem hits_mean (Q q s X e:ℕ) (hd:0 < Q*e) (hq:Nat.Prime q) :
    (X:ℝ)/(Q*e:ℕ)/2 - 2≤(sites Q q s X e).card:=by
  let d:=Q*e
  have repr:((sites Q q s X e).card:ℝ)=block (mult d) s X - block (mult (d*q)) s X:=by
    change (((range X).filter _).card:ℝ)=_
    simp only [block,←sum_sub_distrib]
    rw [←sum_boole]
    apply sum_congr rfl
    intro k _
    by_cases h:d*q∣ s+k+1
    · have h':=dvd_trans (dvd_mul_right d q) h
      simp [mult,d] at h h' ⊢
      simp [h,h']
    · by_cases h':d∣ s+k+1 <;> simp_all [mult,d]
  have a:=(abs_le.mp (mult_mean d s X hd)).1
  have b:=(abs_le.mp (mult_mean (d*q) s X (Nat.mul_pos hd hq.pos))).2
  have frac:(X:ℝ)/(d*q:ℕ)=((X:ℝ)/d)*(1/q):=by
    simp [div_eq_mul_inv,mul_comm,mul_left_comm]
  have half:=one_div_le_one_div_of_le (by norm_num:(0:ℝ)<2)
    (show (2:ℝ)≤ q by exact_mod_cast hq.two_le)
  have h:=mul_le_mul_of_nonneg_left half (by positivity:0≤(X:ℝ)/d)
  rw [repr]
  rw [frac] at b
  change (X:ℝ)/d/2 - 2≤_
  linarith
theorem incidence_square (E W:Finset ℕ) (A:ℕ→Finset ℕ) (inside: ∀ e∈ E,A e⊆ W) :
    (∑ e∈ E,((A e).card:ℝ))^2≤ W.card *
      ∑ e∈ E, ∑ f∈ E,(((A e) ∩ (A f)).card:ℝ):=by
  let I:=fun (e k:ℕ)=>if k∈ A e then (1:ℝ) else 0
  have ident (S:Finset ℕ) (hs:S⊆ W) :
      (∑ k∈ W,if k∈ S then (1:ℝ) else 0)=S.card:=by
    rw [sum_boole]
    have eqs:W.filter (fun k=>k∈ S)=S:=by
      ext k
      exact mem_filter.trans ⟨And.right,fun hk=>⟨hs hk,hk⟩⟩
    rw [eqs]
  have first:(∑ k∈ W, ∑ e∈ E,I e k)= ∑ e∈ E,((A e).card:ℝ):=by
    rw [sum_comm]
    exact sum_congr rfl fun e he=>ident _ (inside e he)
  have second:(∑ k∈ W,(∑ e∈ E,I e k)^2) =
      ∑ e∈ E, ∑ f∈ E,(((A e) ∩ (A f)).card:ℝ):=by
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro e he
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    rw [←ident _ (Subset.trans inter_subset_left (inside e he))]
    apply sum_congr rfl
    intro k _
    by_cases a:k∈ A e <;> by_cases b:k∈ A f <;> simp [I,a,b]
  rw [←first,←second]
  exact sq_sum_le_card_mul_sum_sq
theorem collision (Q q s X e f:ℕ) (hp:0 < Q) (he:0 < e) (hf:0 < f) :
    (((sites Q q s X e) ∩ (sites Q q s X f)).card:ℝ) ≤
        (X:ℝ)/Q*(1/(e.lcm f))+1:=by
  let d:=Q*(e.lcm f)
  have sub:sites Q q s X e ∩ sites Q q s X f ⊆
      (range X).filter (fun k=>d∣ s+k+1):=by
    intro k hk
    obtain ⟨a,b⟩:=mem_inter.mp hk
    obtain ⟨r,h,_⟩:=mem_filter.mp a
    obtain ⟨_,j,_⟩:=mem_filter.mp b
    exact mem_filter.mpr ⟨r,by simpa [d,Nat.lcm_mul_left] using Nat.lcm_dvd h j⟩
  have cap:=(Nat.cast_le (α:=ℝ)).mpr (card_le_card sub)
  rw [mult_count] at cap
  have hm:=(abs_le.mp (mult_mean d s X (Nat.mul_pos hp (Nat.lcm_pos he hf)))).2
  have eqd:(X:ℝ)/d=(X:ℝ)/Q*(1/(e.lcm f)):=by
    simp [d,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  rw [eqd] at hm
  linarith
theorem cofactor_mass (Q q s X U K:ℕ) (E W:Finset ℕ) (hp:0 < Q) (hq:Nat.Prime q)
    (sizes: ∀ e∈ E,0 < e∧e≤ U∧e.divisors.card≤ K)
    (H:ℝ) (length_eq:H=(X:ℝ)/Q) (cap:(U:ℝ)^2≤ H) (long:8*(U:ℝ)≤ H)
    (inside: ∀ e∈ E,sites Q q s X e⊆ W) :
    H * reciprocal E≤16 * W.card * (K * reciprocal (quotients E) + 1):=by
  let A:=sites Q q s X
  have hH:0≤ H:=by rw [length_eq]; positivity
  have nn (F:Finset ℕ):0≤ reciprocal F:=sum_nonneg fun i _=>by positivity
  have card1:=card_le_reciprocal E U (fun e he=>⟨(sizes e he).1,by exact_mod_cast (sizes e he).2.1⟩)
  have sub:E⊆ Icc 1 U:=fun e he=>mem_Icc.mpr ⟨(sizes e he).1,(sizes e he).2.1⟩
  have card2:(E.card:ℝ)≤ U:=by exact_mod_cast (by simpa using card_le_card sub:E.card≤ U)
  have endpts:(E.card:ℝ)^2≤ H * reciprocal E:=by
    have m:=mul_le_mul card2 card1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith only [m,mul_le_mul_of_nonneg_right cap (nn E)]
  have lower:H*reciprocal E/4≤ ∑ e∈ E,((A e).card:ℝ):=by
    have each (e:ℕ) (he:e∈ E):H*(1/e)/2 - 2≤((A e).card:ℝ):=by
      have hm:=hits_mean Q q s X e (Nat.mul_pos hp (sizes e he).1) hq
      simpa [A,length_eq,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hm
    have h:=sum_le_sum each
    simp only [sum_sub_distrib,←Finset.sum_div,←mul_sum,sum_const,nsmul_eq_mul] at h
    change H*reciprocal E/2 - _≤_ at h
    linarith [mul_le_mul_of_nonneg_right long (nn E)]
  have upper:(∑ e∈ E, ∑ f∈ E,(((A e) ∩ (A f)).card:ℝ)) ≤
      (H*reciprocal E) * (K*reciprocal (quotients E)+1):=by
    calc
      _≤ ∑ e∈ E, ∑ f∈ E,(H*(1/(e.lcm f))+1):=by
        exact sum_le_sum fun e he=>sum_le_sum fun f hf=>by
          rw [length_eq]; exact collision Q q s X e f hp (sizes e he).1 (sizes f hf).1
      _≤ ∑ e∈ E,(H*(1/e)*(K*reciprocal (quotients E)) + E.card):=by
        apply sum_le_sum
        intro e he
        simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one]
        have h:=lcm_row E (fun f hf=>(sizes f hf).1) (sizes e he).1
        have k:=mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (sizes e he).2.2) (nn (quotients E))
        have he':=mul_le_mul_of_nonneg_left k (by positivity:0≤(1:ℝ)/e)
        linarith only [mul_le_mul_of_nonneg_left (h.trans he') hH]
      _≤_:=by
        simp only [sum_add_distrib,←sum_mul,←mul_sum,sum_const,nsmul_eq_mul]
        change H*reciprocal E * _ + _≤_
        linarith
  have cs:=(incidence_square E W A inside).trans
    (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _))
  by_cases pos:0 < H*reciprocal E
  · have sqle:=pow_le_pow_left₀ (by positivity:0≤ H*reciprocal E/4) lower 2
    apply le_of_mul_le_mul_left (a:=H*reciprocal E) _ pos
    linarith only [sqle.trans cs]
  · have z:=mul_nonneg hH (nn E)
    have c:=nn (quotients E)
    exact (le_of_not_gt pos).trans (by positivity)
def sourceSites (Q X:ℕ) (G E:Finset ℕ) :=
  G.biUnion fun g=>E.biUnion fun e=>(range X).filter (fun k=>Q*g*e∣ k+1)
theorem source_count (Q X:ℕ) (G E:Finset ℕ) :
    ((sourceSites Q X G E).card:ℝ)≤(X:ℝ)/Q*reciprocal E*reciprocal G:=by
  let B:=fun g e=>(range X).filter (fun k=>Q*g*e∣ k+1)
  have total:(sourceSites Q X G E).card≤ ∑ g∈ G, ∑ e∈ E,(B g e).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _=>card_biUnion_le)
  have cast:=(Nat.cast_le (α:=ℝ)).mpr total
  push_cast at cast
  apply cast.trans
  calc
    _≤ ∑ g∈ G, ∑ e∈ E,((X:ℝ)/Q*(1/g)*(1/e)):=by
      apply sum_le_sum
      intro g _
      apply sum_le_sum
      intro e _
      simp only [B,Nat.card_multiples]
      simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
        (Nat.cast_div_le (α:=ℝ) (m:=X) (n:=Q*g*e))
    _=_:=by simp only [←mul_sum,←sum_mul,reciprocal]; ring
theorem oversized_count (Q q s X U K:ℕ) (E G W:Finset ℕ) (hp:0 < Q) (hq:Nat.Prime q)
    (sizes: ∀ e∈ E,0 < e∧e≤ U∧e.divisors.card≤ K)
    (H:ℝ) (length_eq:H=(X:ℝ)/Q) (cap:(U:ℝ)^2≤ H) (long:8*(U:ℝ)≤ H)
    (inside: ∀ e∈ E,sites Q q s X e⊆ W) :
    ((sourceSites Q X G E).card:ℝ) ≤
      16 * W.card * (K * reciprocal (quotients E) + 1) * reciprocal G:=by
  have h:=cofactor_mass Q q s X U K E W hp hq sizes H length_eq cap long inside
  rw [length_eq] at h
  exact (source_count Q X G E).trans (mul_le_mul_of_nonneg_right h
    (sum_nonneg fun _ _=>by positivity))
noncomputable def price (P:Finset ℕ) (z:ℕ→ℝ) (n:ℕ):ℝ :=
  ∑ p∈ P,z p * n.factorization p
noncomputable def clipped (P:Finset ℕ) (z:ℕ→ℝ) (n:ℕ):ℝ :=
  ∑ p∈ P,min 1 (z p * n.factorization p)
noncomputable def saturated (P:Finset ℕ) (z:ℕ→ℝ) (s X:ℕ) :=
  (range X).filter (fun k=>1 < price P z (s+k+1))
noncomputable def exactRow (P:Finset ℕ) (z:ℕ→ℝ) (q j s X:ℕ) :=
  (saturated P z s X).filter (fun k=>(s+k+1).factorization q=j)
theorem saturated_hits (P:Finset ℕ) (z:ℕ→ℝ) (hz: ∀ p∈ P,0≤ z p)
    (q j s X e:ℕ) (hq:Nat.Prime q) (member:q∈ P) (he:0 < e) (cop:q.Coprime e)
    (heavy:1 < min 1 (z q * j) + clipped P z e) :
    sites (q^j) q s X e⊆ exactRow P z q j s X:=by
  intro k hk
  obtain ⟨inRange,div,exc⟩:=mem_filter.mp hk
  let x:=s+k+1
  have hx:x ≠ 0:=by dsimp [x]; omega
  have Qp:=pow_pos hq.pos j
  have atom:(q^j * e).factorization≤ x.factorization :=
    (Nat.factorization_le_iff_dvd (Nat.mul_pos Qp he).ne' hx).mpr div
  have qpart:q^j∣ x:=dvd_trans (dvd_mul_right ..) div
  have exact_exp:x.factorization q=j:=by
    have lo:=(hq.pow_dvd_iff_le_factorization hx).mp qpart
    by_contra! ne
    have extra:=(hq.pow_dvd_iff_le_factorization hx).mpr (show j+1≤ x.factorization q by omega)
    obtain ⟨m,hm⟩:=div
    change x=q^j*e*m at hm
    rw [hm,pow_succ,Nat.mul_assoc] at extra
    have divm:=cop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left Qp).mp extra)
    apply exc
    change q^j*e*q∣ x
    rw [hm]
    exact Nat.mul_dvd_mul_left _ divm
  have lin:price P z (q^j*e)≤ price P z x:=sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast atom p) (hz p hp)
  have split:price P z (q^j*e)=z q * j + price P z e:=by
    simp only [price,Nat.factorization_mul Qp.ne' he.ne',Finsupp.add_apply,Nat.cast_add,mul_add,sum_add_distrib]
    rw [hq.factorization_pow]
    simp [Finsupp.single_apply,member,mul_ite]
  have le:=sum_le_sum (s:=P) (fun p _=>min_le_right (1:ℝ) (z p*e.factorization p))
  change clipped P z e≤ price P z e at le
  rw [split] at lin
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨inRange,by
    change 1 < price P z x; linarith [min_le_right (1:ℝ) (z q*j)]⟩,exact_exp⟩
theorem sum_exact_rows (P R:Finset ℕ) (z:ℕ→ℝ) (base expo:ℕ→ℕ) (s X:ℕ) (δ:ℝ)
    (hz: ∀ p∈ P,0≤ z p) (member: ∀ Q∈ R,base Q∈ P)
    (power: ∀ Q∈ R,Q=(base Q)^(expo Q))
    (large: ∀ Q∈ R,δ≤ z (base Q) * expo Q) :
    δ*(∑ Q∈ R,((exactRow P z (base Q) (expo Q) s X).card:ℝ)) ≤
      ∑ k∈ saturated P z s X,price P z (s+k+1):=by
  classical
  let W:=saturated P z s X
  let hits:=fun k=>R.filter (fun Q=>(s+k+1).factorization (base Q)=expo Q)
  calc
    _= ∑ k∈ W, ∑ Q∈ hits k,δ:=by
      rw [mul_sum]
      unfold hits
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro Q _
      simp [W,exactRow,←sum_filter,mul_comm]
    _≤_:=by
      apply sum_le_sum
      intro k _
      let w:=fun p=>z p * (s+k+1).factorization p
      calc
        _≤ ∑ Q∈ hits k,w (base Q):=by
          apply sum_le_sum
          intro Q hh
          simpa only [w,(mem_filter.mp hh).2] using large Q (mem_filter.mp hh).1
        _= ∑ p∈(hits k).image base,w p:=by
          apply (sum_image _).symm
          intro Q hQ S hS eq
          obtain ⟨qr,qe⟩:=mem_filter.mp hQ
          obtain ⟨sr,se⟩:=mem_filter.mp hS
          rw [power Q qr,power S sr,←qe,←se,eq]
        _≤_:=by
          apply sum_le_sum_of_subset_of_nonneg
          · exact image_subset_iff.mpr fun Q hh=>member Q (mem_filter.mp hh).1
          · intro p hp _
            exact mul_nonneg (hz p hp) (Nat.cast_nonneg _)
theorem quotient_harmonic (E:Finset ℕ) (X:ℕ) (sizes: ∀ e∈ E,e≤ X) :
    reciprocal (quotients E)≤1 + Real.log X:=by
  have sub:quotients E⊆ Icc 1 X:=by
    intro v hv
    obtain ⟨e,he,hd⟩:=mem_biUnion.mp hv
    obtain ⟨div,ne⟩:=Nat.mem_divisors.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos div ne.bot_lt,(Nat.le_of_dvd ne.bot_lt div).trans (sizes e he)⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f:=fun v:ℕ=>(1:ℝ)/v) sub (fun _ _ _=>by positivity))
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using harmonic_le_one_add_log X
theorem short_cofactor {Q g e X:ℕ} (fit:Q*g*e≤ X) (large:X < Q*g*g) (hp:0 < Q) :
    e≤ Nat.sqrt (X/Q):=by
  have small:e≤ g:=by
    by_contra! h
    exact large.not_ge (le_trans (Nat.mul_le_mul_left _ h.le) fit)
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le hp).mpr
  calc
    e*e*Q=Q*e*e:=by ring
    _≤ Q*g*e:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)
    _≤ X:=fit
theorem oversized_sources (P R G A:Finset ℕ) (z:ℕ→ℝ) (base expo:ℕ→ℕ)
    (E:ℕ→Finset ℕ) (s X K:ℕ) (δ:ℝ) (hδ:0≤δ)
    (hz: ∀ p∈ P,0≤ z p) (member: ∀ Q∈ R,base Q∈ P)
    (prime: ∀ Q∈ R,Nat.Prime (base Q)) (power: ∀ Q∈ R,Q=(base Q)^(expo Q))
    (pivot_price: ∀ Q∈ R,δ≤ z (base Q)*expo Q)
    (long: ∀ Q∈ R,8≤ Nat.sqrt (X/Q))
    (sizes: ∀ Q∈ R, ∀ e∈ E Q,0 < e∧e≤ Nat.sqrt (X/Q)∧e.divisors.card≤ K)
    (eligible: ∀ Q∈ R, ∀ e∈ E Q,(base Q).Coprime e ∧
      1 < min 1 (z (base Q)*expo Q) + clipped P z e)
    (represented: ∀ k∈ A, ∃ Q∈ R, ∃ g∈ G, ∃ e∈ E Q,k < X∧Q*g*e∣ k+1) :
    δ*A.card≤(16*(K*(1+Real.log X)+1)*reciprocal G) *
      ∑ k∈ saturated P z s X,price P z (s+k+1):=by
  let W:=fun Q=>exactRow P z (base Q) (expo Q) s X
  let C:ℝ:=16*(K*(1+Real.log X)+1)*reciprocal G
  have cpos:0≤ C:=by
    have lg:0≤1+Real.log X:=by simpa [quotients,reciprocal] using quotient_harmonic ∅ X (by simp)
    have rg:0≤ reciprocal G:=sum_nonneg fun _ _=>by positivity
    dsimp [C]; positivity
  have bound (Q:ℕ) (hQ:Q∈ R):((sourceSites Q X G (E Q)).card:ℝ)≤ C*(W Q).card:=by
    let U:=Nat.sqrt (X/Q)
    have pos:0 < Q:=by rw [power Q hQ]; exact pow_pos (prime Q hQ).pos _
    have cap:(U:ℝ)^2≤(X:ℝ)/Q:=by
      exact le_trans (by exact_mod_cast Nat.sqrt_le' (X/Q)) (Nat.cast_div_le (α:=ℝ))
    have hu:(8:ℝ)≤ U:=by exact_mod_cast long Q hQ
    have len:8*(U:ℝ)≤(X:ℝ)/Q:=(by nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg U)]:_≤(U:ℝ)^2).trans cap
    have ins (e:ℕ) (he:e∈ E Q):sites Q (base Q) s X e⊆ W Q:=by
      nth_rw 1 [power Q hQ]
      exact saturated_hits P z hz _ _ _ _ _ (prime Q hQ) (member Q hQ) (sizes Q hQ e he).1
        (eligible Q hQ e he).1 (eligible Q hQ e he).2
    have h:=oversized_count Q (base Q) s X U K (E Q) G (W Q) pos (prime Q hQ)
      (sizes Q hQ) _ rfl cap len ins
    have har:=quotient_harmonic (E Q) X fun e he=>(sizes Q hQ e he).2.1.trans
      ((Nat.sqrt_le_self _).trans (Nat.div_le_self ..))
    have rg:0≤ reciprocal G:=sum_nonneg fun _ _=>by positivity
    dsimp only [C]
    calc
      _≤_:=h
      _≤16 * (W Q).card * (K*(1+Real.log X)+1) * reciprocal G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left har (Nat.cast_nonneg K)) le_rfl) (mul_nonneg (by norm_num) (Nat.cast_nonneg (W Q).card))) rg
      _=_:=by ring
  have sub:A⊆ R.biUnion (fun Q=>sourceSites Q X G (E Q)):=by
    intro k hk
    obtain ⟨Q,hQ,g,hg,e,he,lt,div⟩:=represented k hk
    exact mem_biUnion.mpr ⟨Q,hQ,mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_range.mpr lt,div⟩⟩⟩⟩
  have count:=(Nat.cast_le (α:=ℝ)).mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at count
  have total:=count.trans (sum_le_sum bound)
  rw [←mul_sum] at total
  have allrows:=sum_exact_rows P R z base expo s X δ hz member power pivot_price
  change δ*(∑ Q∈ R,((W Q).card:ℝ))≤_ at allrows
  change δ*A.card≤ C*_
  calc
    _≤_:=mul_le_mul_of_nonneg_left total hδ
    _=C*(δ*∑ Q∈ R,((W Q).card:ℝ)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left allrows cpos
theorem clipped_mul (P:Finset ℕ) (z:ℕ→ℝ) (hz: ∀ p∈ P,0≤ z p)
    {m n:ℕ} (hm:m ≠ 0) (hn:n ≠ 0) :
    clipped P z (m*n)≤ clipped P z m + clipped P z n:=by
  simp only [clipped,Nat.factorization_mul hm hn,Finsupp.add_apply,Nat.cast_add,mul_add,←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have a:=mul_nonneg (hz p hp) (Nat.cast_nonneg (m.factorization p))
  have b:=mul_nonneg (hz p hp) (Nat.cast_nonneg (n.factorization p))
  grind
theorem clipped_power (P:Finset ℕ) (z:ℕ→ℝ) {q:ℕ} (hq:Nat.Prime q) (j:ℕ) :
    clipped P z (q^j)=if q∈ P then min 1 (z q * j) else 0:=by
  unfold clipped
  rw [hq.factorization_pow]
  calc
    _= ∑ p∈ P,if p=q then min 1 (z q * j) else 0:=by
      apply sum_congr rfl
      intro p _
      by_cases h:p=q <;> simp [h]
    _=_:=by simp
theorem oversized_atoms (P R G A:Finset ℕ) (z:ℕ→ℝ) (base expo:ℕ→ℕ)
    (s X K:ℕ) (δ:ℝ) (hδ:0≤δ) (hz: ∀ p∈ P,0≤ z p)
    (member: ∀ Q∈ R,base Q∈ P) (prime: ∀ Q∈ R,Nat.Prime (base Q))
    (power: ∀ Q∈ R,Q=(base Q)^(expo Q))
    (pivot_price: ∀ Q∈ R,δ≤ z (base Q)*expo Q) (long: ∀ Q∈ R,8≤ Nat.sqrt (X/Q))
    (complexity: ∀ k∈ A,(k+1).divisors.card≤ K)
    (excess: ∀ k∈ A,2 < clipped P z (k+1))
    (atoms: ∀ k∈ A,k < X∧ ∃ Q∈ R, ∃ g∈ G, ∃ r j e:ℕ,
      Nat.Prime r∧g=r^j∧X < Q*g*g∧k+1=Q*g*e∧ ¬Q*(base Q)∣ k+1) :
    δ*A.card≤(16*(K*(1+Real.log X)+1)*reciprocal G) *
      ∑ k∈ saturated P z s X,price P z (s+k+1):=by
  classical
  let E:=fun Q=>(Icc 1 (Nat.sqrt (X/Q))).filter fun e =>
    e.divisors.card≤ K∧(base Q).Coprime e ∧
      1 < min 1 (z (base Q)*expo Q) + clipped P z e
  apply oversized_sources P R G A z base expo E s X K δ hδ hz member prime power pivot_price long
  · intro Q _ e he
    obtain ⟨h,hk,_,_⟩:=mem_filter.mp he
    exact ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2,hk⟩
  · intro Q _ e he
    exact (mem_filter.mp he).2.2
  · intro k hk
    obtain ⟨lt,Q,hQ,g,hg,r,j,e,hr,geq,large,eq,exactQ⟩:=atoms k hk
    have posQ:0 < Q:=by rw [power Q hQ]; exact pow_pos (prime Q hQ).pos _
    have posg:0 < g:=by rw [geq]; exact pow_pos hr.pos _
    have pose:0 < e:=by by_contra! h; simp [show e=0 by omega] at eq
    have ediv:e∣ k+1:=eq ▸ dvd_mul_left ..
    have sub:e.divisors⊆(k+1).divisors:=fun d hd =>
      Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 ediv,by omega⟩
    have ec:(base Q).Coprime e:=by
      apply (prime Q hQ).coprime_iff_not_dvd.mpr
      intro h
      apply exactQ
      rw [eq,Nat.mul_assoc]
      exact Nat.mul_dvd_mul_left _ (dvd_trans h (dvd_mul_left ..))
    have atomQ:clipped P z Q=min 1 (z (base Q)*expo Q):=by
      nth_rw 1 [power Q hQ]
      simp [clipped_power P z (prime Q hQ),member Q hQ]
    have atomG:clipped P z g≤1:=by
      rw [geq,clipped_power P z hr]; split <;> simp
    have h1:=clipped_mul P z hz (Nat.mul_pos posQ posg).ne' pose.ne'
    have h2:=clipped_mul P z hz posQ.ne' posg.ne'
    rw [atomQ] at h2
    have h3:=excess k hk
    rw [eq] at h3
    have good:e∈ E Q:=mem_filter.mpr ⟨mem_Icc.mpr ⟨pose,short_cofactor
      (by omega:Q*g*e≤ X) large posQ⟩,(card_le_card sub).trans (complexity k hk),ec,by linarith⟩
    exact ⟨Q,hQ,g,hg,e,good,lt,eq ▸ dvd_refl _⟩
theorem dense_atoms (P R G A:Finset ℕ) (z:ℕ→ℝ) (base expo:ℕ→ℕ)
    (s X:ℕ) (δ η:ℝ) (hδ:0≤δ) (hη:0≤η)
    (hz: ∀ p∈ P,0≤ z p) (member: ∀ Q∈ R,base Q∈ P)
    (power: ∀ Q∈ R,Q=(base Q)^(expo Q))
    (pivot_price: ∀ Q∈ R,δ≤ z (base Q)*expo Q)
    (dense: ∀ Q∈ R,η*((X:ℝ)/Q)≤(exactRow P z (base Q) (expo Q) s X).card)
    (atoms: ∀ k∈ A,k < X∧ ∃ Q∈ R, ∃ g∈ G,Q∣ k+1∧g∣ k+1∧Q.Coprime g) :
    δ*η*A.card≤ reciprocal G * ∑ k∈ saturated P z s X,price P z (s+k+1):=by
  let W:=fun Q=>exactRow P z (base Q) (expo Q) s X
  have sub:A⊆ R.biUnion (fun Q=>sourceSites Q X G {1}):=by
    intro k hk
    obtain ⟨lt,Q,hQ,g,hg,dq,dg,cop⟩:=atoms k hk
    exact mem_biUnion.mpr ⟨Q,hQ,mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr
      ⟨1,mem_singleton_self _,mem_filter.mpr ⟨mem_range.mpr lt,by simpa using cop.mul_dvd_of_dvd_of_dvd dq dg⟩⟩⟩⟩
  have count:=(Nat.cast_le (α:=ℝ)).mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at count
  have rg:0≤ reciprocal G:=sum_nonneg fun _ _=>by positivity
  have each (Q:ℕ) (hQ:Q∈ R):η*(sourceSites Q X G {1}).card≤(W Q).card * reciprocal G:=by
    have h:=source_count Q X G {1}
    simp only [reciprocal,sum_singleton,Nat.cast_one,div_one,mul_one] at h
    change _≤(X:ℝ)/Q*reciprocal G at h
    have d:=mul_le_mul_of_nonneg_right (dense Q hQ) rg
    change _≤((W Q).card:ℝ)*_ at d
    linarith only [mul_le_mul_of_nonneg_left h hη,d]
  have sums:=sum_le_sum each
  rw [←mul_sum,←sum_mul] at sums
  have h:=(mul_le_mul_of_nonneg_left count hη).trans sums
  have rows:=sum_exact_rows P R z base expo s X δ hz member power pivot_price
  change δ*(∑ Q∈ R,((W Q).card:ℝ))≤_ at rows
  linarith only [mul_le_mul_of_nonneg_left h hδ,mul_le_mul_of_nonneg_right rows rg]
theorem singleton_core (S:Finset ℕ) (Q X g:ℕ) (hne:S.Nonempty)
    (whole:g= ∏ i∈ S,i) (fit:Q*g≤ X) (pos:0 < g)
    (large: ∀ i∈ S,X < Q*i*i): ∃ i∈ S,g=i:=by
  obtain ⟨i,hi,hmin⟩:=S.exists_min_image id hne
  have only (j:ℕ) (hj:j∈ S):j=i:=by
    by_contra ne
    have sub:({i,j} : Finset ℕ)⊆ S:=by
      intro k hk
      rcases mem_insert.mp hk with rfl | h
      · exact hi
      · simpa only [mem_singleton.mp h] using hj
    have div:i*j∣ g:=by
      rw [whole]
      simpa [Ne.symm ne] using prod_dvd_prod_of_subset ({i,j} : Finset ℕ) S id sub
    have less:=Nat.le_of_dvd pos div
    have ord:i≤ j:=hmin j hj
    have h:Q*i*i≤ Q*g:=by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left i ord).trans less)
    exact (large i hi).not_ge (h.trans fit)
  have sing:S= {i} := by ext j; simp only [mem_singleton]; exact ⟨only j,fun e=>e ▸ hi⟩
  exact ⟨i,hi,by simpa [sing] using whole⟩
end P74.P10
end
section
namespace P74.P11
open Finset P0 P10
noncomputable def excess (a:ℝ) (j:ℕ):=max (a*j-1) 0
private theorem mono_excess {a:ℝ} (ha:0≤ a):Monotone (excess a):=by
  intro i j h
  unfold excess
  gcongr
private theorem expansion (a:ℝ) (p n B:ℕ) (hp:Nat.Prime p) (hn:n ≠ 0) :
    (∑ j∈ range B,if p^(j+1)∣ n then excess a (j+1)-excess a j else 0) =
      excess a (min B (n.factorization p)):=by
  induction B with
  | zero=>simp [excess]
  | succ B ih =>
    rw [sum_range_succ,ih]
    simp only [hp.pow_dvd_iff_le_factorization hn]
    split_ifs with h
    · rw [min_eq_left (by omega),min_eq_left h]
      ring
    · rw [min_eq_right (by omega),min_eq_right (by omega),add_zero]
theorem one_prime (a:ℝ) (ha:0≤ a) (p s X:ℕ) (hp:Nat.Prime p) :
    block (fun n=>excess a (n.factorization p)) 0 X ≤
    block (fun n=>excess a (n.factorization p)) s X:=by
  let B:=s+X
  let f:=fun j n:ℕ=>if p^(j+1)∣ n then excess a (j+1)-excess a j else 0
  have expand (t:ℕ) (ht:t≤ s) :
      block (fun n=>excess a (n.factorization p)) t X =
      ∑ j∈ range B,block (f j) t X:=by
    unfold block
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    have hk':=mem_range.mp hk
    have lt:t+k+1≤ B:=by dsimp [B]; omega
    have expBound:=Nat.factorization_le_of_le_pow (p:=p)
      (lt.trans (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)))
    simpa [f,min_eq_right expBound] using (expansion a p (t+k+1) B (by assumption) (by omega)).symm
  rw [expand 0 (Nat.zero_le _),expand s le_rfl]
  apply sum_le_sum
  intro j _
  have nn:=mono_excess ha (Nat.le_succ j)
  simpa only [f,add_zero,max_eq_right (by linarith: -(excess a (j+1)-excess a j)≤0)] using
    term (p^(j+1)) s X (excess a (j+1)-excess a j)
theorem surplus_transfer (P:Finset ℕ) (z:ℕ→ℝ) (s X:ℕ)
    (hp: ∀ p∈ P,Nat.Prime p) (hz: ∀ p∈ P,0≤ z p) :
    block (fun n=>price P z n - clipped P z n) 0 X ≤
    block (fun n=>price P z n - clipped P z n) s X:=by
  have eqn (t:ℕ):block (fun n=>price P z n - clipped P z n) t X =
      ∑ p∈ P,block (fun n=>excess (z p) (n.factorization p)) t X:=by
    unfold block price clipped
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    dsimp only
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    unfold excess
    rcases le_total 1 (z p * ((t+k+1).factorization p:ℝ)) with h | h
    · rw [min_eq_left h,max_eq_left (by linarith)]
    · rw [min_eq_right h,max_eq_right (by linarith),sub_self]
  rw [eqn,eqn]
  exact sum_le_sum fun p h=>one_prime _ (hz p h) p s X (hp p h)
theorem lift_hinge (P A:Finset ℕ) (z:ℕ→ℝ) (s X:ℕ) (err:ℝ)
    (hp: ∀ p∈ P,Nat.Prime p) (hz: ∀ p∈ P,0≤ z p) (sub:A⊆ range X)
    (hc:(∑ k∈ A,max (clipped P z (k+1)-2) 0) ≤
      block (fun n=>max (clipped P z n-1) 0) s X + err) :
    (∑ k∈ A,max (price P z (k+1)-2) 0) ≤
      block (fun n=>max (price P z n-1) 0) s X + err:=by
  have leP (n:ℕ):clipped P z n≤ price P z n :=
    sum_le_sum fun p _=>min_le_right _ _
  have ident (n:ℕ):price P z n - clipped P z n + max (clipped P z n-1) 0 =
      max (price P z n-1) 0:=by
    by_cases h: ∃ p∈ P,1≤ z p * (n.factorization p:ℝ)
    · obtain ⟨p,hm,h⟩:=h
      have base:=single_le_sum (f:=fun q=>min 1 (z q * (n.factorization q:ℝ)))
        (fun q hq=>le_min (by norm_num) (mul_nonneg (hz q hq) (Nat.cast_nonneg _))) hm
      rw [min_eq_left h] at base
      change 1≤ clipped P z n at base
      rw [max_eq_left (by linarith),max_eq_left (by linarith [leP n])]
      ring
    · have eqn:clipped P z n=price P z n:=by
        apply sum_congr rfl
        intro p hm
        exact min_eq_right (le_of_not_ge fun hh=>h ⟨p,hm,hh⟩)
      simp [eqn]
  have cost:=surplus_transfer P z s X hp hz
  have part:(∑ k∈ A,(price P z (k+1)-clipped P z (k+1))) ≤
      block (fun n=>price P z n - clipped P z n) 0 X:=by
    simpa [block] using sum_le_sum_of_subset_of_nonneg (f:=fun k=>price P z (k+1)-clipped P z (k+1))
      sub (fun k _ _=>sub_nonneg.mpr (leP _))
  have target:block (fun n=>price P z n - clipped P z n) s X +
      block (fun n=>max (clipped P z n-1) 0) s X=block (fun n=>max (price P z n-1) 0) s X:=by
    simp only [block,←sum_add_distrib,ident]
  calc
    _≤ ∑ k∈ A,((price P z (k+1)-clipped P z (k+1)) + max (clipped P z (k+1)-2) 0):=by
      apply sum_le_sum
      intro k _
      apply max_le <;> linarith [leP (k+1),le_max_left (clipped P z (k+1)-2) 0,
        le_max_right (clipped P z (k+1)-2) 0]
    _≤_:=by rw [sum_add_distrib]; linarith
end P74.P11
end
section
namespace P74.P12
open Finset P10 P75
theorem saturation_count (P:Finset ℕ) (z:ℕ→ℝ) (s X:ℕ)
    (d y:ℕ→ℝ) (hz: ∀ p∈ P,0≤ z p) (box: ∀ k < X,0≤ y k∧y k≤1)
    (feasible: ∀ p∈ P,d p≤ ∑ k∈ range X,y k * (s+k+1).factorization p)
    (equal: ∑ k∈ range X,y k =
      (∑ p∈ P,z p*d p) - ∑ k∈ range X,hinge 1 (price P z (s+k+1))) :
    ((saturated P z s X).card:ℝ)≤ ∑ k∈ range X,y k:=by
  let w:=fun k=>price P z (s+k+1)
  have weak:(∑ p∈ P,z p*d p)≤ ∑ k∈ range X,y k*w k:=by
    calc
      _≤ ∑ p∈ P,z p*(∑ k∈ range X,y k*(s+k+1).factorization p) :=
        sum_le_sum fun p hp=>mul_le_mul_of_nonneg_left (feasible p hp) (hz p hp)
      _=_:=by
        simp only [mul_sum,w,price]
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        apply sum_congr rfl
        intro p _
        ring
  let slack:=fun k=>y k + hinge 1 (w k) - y k*w k
  have nonneg (k:ℕ) (hk:k < X):0≤ slack k:=by
    obtain ⟨pos,cap⟩:=box k hk
    by_cases gt:1≤ w k
    · simp only [slack,hinge,max_eq_left (sub_nonneg.mpr gt)]
      nlinarith [mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr gt)]
    · simp only [slack,hinge,max_eq_right (sub_nonpos.mpr (le_of_not_ge gt))]
      nlinarith [mul_nonneg pos (sub_nonneg.mpr (le_of_not_ge gt))]
  have zero: ∑ k∈ range X,slack k≤0:=by
    simp only [slack,sum_sub_distrib,sum_add_distrib]
    change (∑ k∈ range X,y k)=_ - ∑ k∈ range X,hinge 1 (w k) at equal
    linarith
  have forced (k:ℕ) (hk:k∈ saturated P z s X):y k=1:=by
    obtain ⟨mem,gt⟩:=mem_filter.mp hk
    have sk:=single_le_sum (f:=slack) (fun k h=>nonneg k (mem_range.mp h)) mem
    change 1 < w k at gt
    have cap:=(box k (mem_range.mp mem)).2
    by_contra ne
    have lt:=lt_of_le_of_ne cap ne
    have loss:=mul_pos (sub_pos.mpr lt) (sub_pos.mpr gt)
    have neg:=sk.trans zero
    simp only [slack,hinge,max_eq_left (sub_nonneg.mpr gt.le)] at neg
    nlinarith
  calc
    _= ∑ k∈ saturated P z s X,y k:=by
      rw [sum_congr rfl forced]
      simp
    _≤_:=sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun k h _=>(box k (mem_range.mp h)).1)
theorem multiples_saturated (P:Finset ℕ) (z:ℕ→ℝ) (s X d:ℕ)
    (hz: ∀ p∈ P,0≤ z p) (hd:0 < d) (heavy:1 < price P z d) :
    X/d≤(saturated P z s X).card:=by
  have sub:(range X).filter (fun k=>d∣ s+k+1)⊆ saturated P z s X:=by
    intro k hk
    obtain ⟨h,div⟩:=mem_filter.mp hk
    have v:=(Nat.factorization_le_iff_dvd hd.ne' (by omega:s+k+1 ≠ 0)).mpr div
    refine mem_filter.mpr ⟨h,heavy.trans_le ?_⟩
    exact sum_le_sum (fun p hp=>mul_le_mul_of_nonneg_left (by exact_mod_cast v p) (hz p hp))
  have shift:=(P2.mult_shift d s X).1
  rw [←mult_count] at shift
  change _ - P0.block (fun x=>if d∣ x then 1 else 0) 0 X≥0 at shift
  rw [P0.initial_block] at shift
  have hs:(X/d:ℕ)≤((range X).filter (fun k=>d∣ s+k+1)).card:=by
    apply (Nat.cast_le (α:=ℝ)).mp
    linarith
  exact hs.trans (card_le_card sub)
theorem power_test (P:Finset ℕ) (z:ℕ→ℝ) (s X p j a F:ℕ)
    (hz: ∀ t∈ P,0≤ z t) (pp:Nat.Prime p) (pin:p∈ P)
    (rows:(saturated P z s X).card < X/F)
    (heavy:1 < (a:ℝ) * min 1 (z p*j)):F < (p^j)^a:=by
  have pos:=pow_pos (pow_pos pp.pos j) a
  have wz:1 < price P z ((p^j)^a):=by
    have h:=mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (z p*j)) (Nat.cast_nonneg a)
    have idn:price P z ((p^j)^a)=z p * (j*a):=by
      simp [price,←pow_mul,pp.factorization_pow,Finsupp.single_apply,mul_ite,pin]
    rw [idn]
    linarith
  have hits:=multiples_saturated P z s X _ hz pos wz
  by_contra! small
  exact rows.not_ge ((Nat.div_le_div_left small pos).trans hits)
theorem saturated_price (P:Finset ℕ) (z:ℕ→ℝ) (s X:ℕ) :
    ∑ k∈ saturated P z s X,price P z (s+k+1) =
      (saturated P z s X).card + ∑ k∈ range X,hinge 1 (price P z (s+k+1)):=by
  let S:=saturated P z s X
  let w:=fun k=>price P z (s+k+1)
  have penalty:(∑ k∈ S,hinge 1 (w k))= ∑ k∈ range X,hinge 1 (w k):=by
    apply sum_subset (filter_subset ..)
    intro k hk miss
    have le:w k≤1:=le_of_not_gt fun h=>miss (mem_filter.mpr ⟨hk,h⟩)
    simp [hinge,sub_nonpos.mpr le]
  change (∑ k∈ S,w k)=_ + _
  calc
    _= ∑ k∈ S,(1+hinge 1 (w k)):=by
      apply sum_congr rfl
      intro k hk
      have gt:1 < w k:=(mem_filter.mp hk).2
      simp [hinge,sub_nonneg.mpr gt.le]
    _=_:=by simp [sum_add_distrib,penalty,S,w]
end P74.P12
end
section
namespace P74.P13
open Finset P75 P10
noncomputable section
def box (c:ℝ):Set (ℕ→ℝ):=Set.Icc 0 (fun _=>c)
def game (P I:Finset ℕ) (d:ℕ→ℝ) (v:ℕ→ℕ→ℝ) (y z:ℕ→ℝ) :=
  (∑ p∈ P,z p*d p) + ∑ k∈ I,y k*(1-∑ p∈ P,z p*v k p)
theorem saddle (P I:Finset ℕ) (d:ℕ→ℝ) (v:ℕ→ℕ→ℝ) :
    ∃ y∈ box 1, ∃ z∈ box 2,IsSaddlePointOn (box 1) (box 2) (game P I d v) y z:=by
  have inhabited (c:ℝ) (h:0≤ c):(box c).Nonempty:=⟨0,le_rfl,fun _=>h⟩
  have cv (c:ℝ):Convex ℝ (box c):=convex_Icc ..
  refine Sion.exists_isSaddlePointOn (inhabited 1 (by norm_num)) (cv 1) isCompact_Icc
    ?_ ?_ (cv 2) (inhabited 2 (by norm_num)) isCompact_Icc ?_ ?_
  · intro z _
    apply ContinuousOn.lowerSemicontinuousOn
    unfold game
    fun_prop
  · intro z _
    apply ConvexOn.quasiconvexOn
    refine ⟨cv 1,?_⟩
    intro x _ y _ a b _ _ hab
    simp only [game,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_assoc,
      ←mul_sum]
    linarith only [congrArg (fun u:ℝ=>u*∑ p∈ P,z p*d p) hab]
  · intro y _
    apply ContinuousOn.upperSemicontinuousOn
    unfold game
    fun_prop
  · intro y _
    apply ConcaveOn.quasiconcaveOn
    refine ⟨cv 2,?_⟩
    intro x _ z _ a b _ _ hab
    have term (k:ℕ):y k*(1-∑ p∈ P,(a*x p+b*z p)*v k p) =
        a*(y k*(1-∑ p∈ P,x p*v k p))+b*(y k*(1-∑ p∈ P,z p*v k p)):=by
      simp only [add_mul,sum_add_distrib,mul_assoc,←mul_sum]
      linarith only [congrArg (fun u:ℝ=>u*y k) hab]
    simp only [game,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simp only [term]
    simp only [add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    linarith
private theorem best (I:Finset ℕ) (u c:ℕ→ℝ) (M:ℝ) (hM:0≤ M) (hu:u∈ box M)
    (optimal: ∀ v∈ box M, ∑ i∈ I,v i*c i≤ ∑ i∈ I,u i*c i) :
    ∀ i∈ I,(0 < c i→u i=M)∧(c i < 0→u i=0):=by
  let v:=fun i=>if 0 < c i then M else 0
  have hv:v∈ box M:=⟨fun i=>by dsimp [v]; split <;> simp_all,
    fun i=>by dsimp [v]; split <;> simp_all⟩
  let gap:=fun i=>v i*c i-u i*c i
  have nn (i):0≤ gap i:=by
    dsimp [gap,v]; split_ifs with h
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hu.2 i) h.le)
    · nlinarith only [mul_nonpos_of_nonneg_of_nonpos (hu.1 i) (le_of_not_gt h)]
  have total: ∑ i∈ I,gap i≤0:=by
    simpa only [gap,sum_sub_distrib,sub_nonpos] using optimal v hv
  intro i hi
  have eqn:=le_antisymm ((single_le_sum (fun j _=>nn j) hi).trans total) (nn i)
  constructor
  · intro h
    simp only [gap,v,if_pos h,sub_eq_zero] at eqn
    exact (mul_right_cancel₀ h.ne' eqn).symm
  · intro h
    simp only [gap,v,if_neg h.not_gt,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at eqn
    exact eqn.resolve_right h.ne
theorem game_swap (P I:Finset ℕ) (d:ℕ→ℝ) (v:ℕ→ℕ→ℝ) (y z:ℕ→ℝ) :
    game P I d v y z=(∑ k∈ I,y k)+ ∑ p∈ P,z p*(d p-∑ k∈ I,y k*v k p):=by
  simp only [game,mul_sub,mul_one,sum_sub_distrib,mul_sum]
  have swap:(∑ k∈ I, ∑ p∈ P,y k*(z p*v k p))= ∑ p∈ P, ∑ k∈ I,z p*(y k*v k p):=by
    rw [sum_comm]; simp only [mul_left_comm]
  linarith only [swap]
theorem cover (P I:Finset ℕ) (d:ℕ→ℝ) (v:ℕ→ℕ→ℕ)
    (capacity: ∀ p∈ P,d p≤ ∑ k∈ I,(v k p:ℝ)) :
    ∃ y∈ box 1, ∃ t∈ box 1,(∀ p∈ P,d p≤ ∑ k∈ I,y k*v k p) ∧
      ∑ k∈ I,y k=(∑ p∈ P,t p*d p) - ∑ k∈ I,hinge 1 (∑ p∈ P,t p*v k p):=by
  let V:=fun k p=>(v k p:ℝ)
  obtain ⟨y,hy,z,hz,sad⟩:=saddle P I d V
  let w:=fun k=> ∑ p∈ P,z p*V k p
  let c:=fun p=>d p-∑ k∈ I,y k*V k p
  have primal:=best I y (fun k=>w k-1) 1 (by norm_num) hy (by
    intro u hu
    have h:=sad u hu z hz
    simp only [game] at h
    simp only [w,mul_sub,mul_one,sum_sub_distrib] at h ⊢
    linarith)
  have dual:=best P z c 2 (by norm_num) hz (by
    intro u hu
    have h:=sad y hy u hu
    simp only [game_swap] at h
    linarith)
  let t:=fun p=>min 1 (z p)
  have ht:t∈ box 1:=⟨fun p=>le_min (by norm_num) (hz.1 p),fun _=>min_le_left ..⟩
  have feasible (p) (hp:p∈ P):d p≤ ∑ k∈ I,y k*V k p:=by
    by_contra! h
    have full:=(dual p hp).1 (sub_pos.mpr h)
    have eqn (k) (hk:k∈ I):y k*V k p=V k p:=by
      by_cases pos:0 < v k p
      · have lo:=single_le_sum (f:=fun p=>z p*V k p) (fun p _=>mul_nonneg (hz.1 p) (Nat.cast_nonneg _)) hp
        rw [full] at lo
        have more:1 < w k:=by
          change _≤ w k at lo
          have h1:(1:ℝ)≤ V k p:=by dsimp [V]; exact_mod_cast pos
          linarith
        rw [(primal k hk).1 (sub_pos.mpr more),one_mul]
      · simp [V,show v k p=0 by omega]
    rw [sum_congr rfl eqn] at h
    exact h.not_ge (capacity p hp)
  refine ⟨y,hy,t,ht,feasible,?_⟩
  let W:=fun k=> ∑ p∈ P,t p*V k p
  have wle (k):W k≤ w k:=sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _)
  have slack (k) (hk:k∈ I):y k*(1-W k)= -hinge 1 (W k):=by
    rcases lt_trichotomy (W k) 1 with low | mid | high
    · have same:w k=W k:=by
        apply sum_congr rfl
        intro p hp
        by_cases zero:v k p=0
        · simp [V,zero]
        · have small:z p≤1:=by
            by_contra! gt
            have le:=single_le_sum (f:=fun p=>t p*V k p)
              (fun p _=>mul_nonneg (ht.1 p) (Nat.cast_nonneg _)) hp
            change t p*V k p≤ W k at le
            have one:t p=1:=min_eq_left gt.le
            rw [one,one_mul] at le
            have pos:(1:ℝ)≤ V k p:=by dsimp [V]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
            linarith
          simp [t,min_eq_right small]
      rw [(primal k hk).2 (by rw [same]; linarith),zero_mul]
      simp [hinge,sub_nonpos.mpr low.le]
    · simp [mid,hinge]
    · rw [(primal k hk).1 (by linarith only [high,wle k]),one_mul]
      simp [hinge,sub_nonneg.mpr high.le]
  have vanish (p) (hp:p∈ P):t p*c p=0:=by
    have nc:c p≤0:=sub_nonpos.mpr (feasible p hp)
    rcases nc.lt_or_eq with h | h
    · simp [t,(dual p hp).2 h]
    · rw [h,mul_zero]
  have eqn:=game_swap P I d V y t
  change (∑ p∈ P,t p*d p) + (∑ k∈ I,y k*(1-W k))=(∑ k∈ I,y k) + ∑ p∈ P,t p*c p at eqn
  rw [sum_congr rfl slack,sum_congr rfl vanish,sum_const_zero,add_zero,sum_neg_distrib] at eqn
  linarith only [eqn]
open P0 in
theorem valuation_capacity (A:Finset ℕ) (s X p:ℕ) (hp:Nat.Prime p) (sub:A⊆ range X) :
    ∑ k∈ A,((k+1).factorization p:ℝ)≤ ∑ k∈ range X,((s+k+1).factorization p:ℝ):=by
    let F:=fun n:ℕ=>((n.factorization p):ℝ)
    have split (t:ℕ):block F t X=block (fun n=>P11.excess 1 (n.factorization p)) t X +
        block (fun n=>if p∣ n then 1 else 0) t X:=by
      simp only [block,←sum_add_distrib]
      apply sum_congr rfl
      intro k _
      have nz:t+k+1 ≠ 0:=by omega
      by_cases div:p∣ t+k+1
      · have h:(1:ℝ)≤(t+k+1).factorization p:=by exact_mod_cast (hp.dvd_iff_one_le_factorization nz).mp div
        simp [F,P11.excess,div,sub_nonneg.mpr h]
      · have zero:(t+k+1).factorization p=0:=by
          have:=mt (hp.dvd_iff_one_le_factorization nz).mpr div
          omega
        simp [F,P11.excess,div,zero]
    have h:=P11.one_prime 1 (by norm_num) p s X hp
    have h':=term p s X 1
    have le:block F 0 X≤ block F s X:=by rw [split 0,split s]; exact add_le_add h (by simpa using h')
    exact (sum_le_sum_of_subset_of_nonneg sub (fun k _ _=>Nat.cast_nonneg _)).trans (by simpa [block,F] using le)
theorem attaining_pair (P A:Finset ℕ) (s X:ℕ) (hp: ∀ p∈ P,Nat.Prime p) (sub:A⊆ range X) :
    ∃ y∈ box 1, ∃ z∈ box 1,(∀ p∈ P,(∑ k∈ A,((k+1).factorization p:ℝ)) ≤
      ∑ k∈ range X,y k*(s+k+1).factorization p) ∧
    ∑ k∈ range X,y k=(∑ k∈ A,price P z (k+1)) -
      ∑ k∈ range X,hinge 1 (price P z (s+k+1)):=by
  obtain ⟨y,hy,z,hz,feas,eqn⟩:=cover P (range X) (fun p=> ∑ k∈ A,((k+1).factorization p:ℝ))
    (fun k p=>(s+k+1).factorization p) (fun p pm=>valuation_capacity A s X p (hp p pm) sub)
  refine ⟨y,hy,z,hz,feas,?_⟩
  have swap:(∑ k∈ A,price P z (k+1))= ∑ p∈ P,z p*∑ k∈ A,((k+1).factorization p:ℝ):=by
    simp only [price,mul_sum]; rw [sum_comm]
  rw [swap]
  exact eqn
end
end P74.P13
end
section
namespace P74.P14
open Finset P0 P2
noncomputable section
def mean (P:Finset ℕ) (z:ℕ→ℝ):= ∑ p∈ P,z p*(1/(p:ℝ))
def distinctPrice (P:Finset ℕ) (z:ℕ→ℝ) (n:ℕ):= ∑ p∈ P,z p*mult p n
def centered (p n:ℕ):=mult p n - 1/(p:ℝ)
private theorem covariance (p q s X:ℕ) (hp:Nat.Prime p) (hq:Nat.Prime q) :
    block (fun n=>centered p n * centered q n) s X≤3 + if p=q then (X:ℝ)/p else 0:=by
  let a:=1/(p:ℝ)
  let b:=1/(q:ℝ)
  have an:0≤ a:=by dsimp [a]; positivity
  have bn:0≤ b:=by dsimp [b]; positivity
  have ap:a≤1:=(div_le_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_le)
  have bp:b≤1:=(div_le_one (by exact_mod_cast hq.pos)).mpr (by exact_mod_cast hq.one_le)
  have lower (p) (h:Nat.Prime p):(X:ℝ)*(1/p)-1≤ block (mult p) s X:=by
    have low:=(abs_le.mp (mult_mean p s X h.pos)).1
    rw [mul_one_div]; linarith only [low]
  have u:=mul_le_mul_of_nonneg_right (lower p hp) bn
  have v:=mul_le_mul_of_nonneg_right (lower q hq) an
  have joint:block (fun n=>mult p n * mult q n) s X ≤
      X*a*b+1 + (if p=q then (X:ℝ)/p else 0):=by
    by_cases eq:p=q
    · subst q
      have idn (n):mult p n*mult p n=mult p n:=by unfold mult; split <;> simp
      simp only [idn,if_true]
      have high:=(abs_le.mp (mult_mean p s X hp.pos)).2
      linarith [show 0≤(X:ℝ)*a*b by positivity]
    · have cop:=(Nat.coprime_primes hp hq).mpr eq
      have idn (n):mult p n*mult q n=mult (p*q) n:=by
        by_cases pp:p∣ n <;> by_cases qq:q∣ n
        · simp [mult,pp,qq,cop.mul_dvd_of_dvd_of_dvd pp qq]
        · simp [mult,pp,qq,show ¬p*q∣ n from fun h=>qq (dvd_trans (dvd_mul_left q p) h)]
        · simp [mult,pp,qq,show ¬p*q∣ n from fun h=>pp (dvd_trans (dvd_mul_right p q) h)]
        · simp [mult,pp,qq,show ¬p*q∣ n from fun h=>pp (dvd_trans (dvd_mul_right p q) h)]
      simp only [idn,if_neg eq,add_zero]
      have high:=(abs_le.mp (mult_mean (p*q) s X (Nat.mul_pos hp.pos hq.pos))).2
      have ide:(X:ℝ)/(p*q:ℕ)=X*a*b:=by simp [a,b,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
      linarith only [high,ide]
  have idn (n):centered p n * centered q n=mult p n * mult q n -
      mult p n*b - mult q n*a + a*b:=by unfold centered; dsimp [a,b]; ring
  have expansion:block (fun n=>centered p n*centered q n) s X =
      block (fun n=>mult p n*mult q n) s X - block (mult p) s X*b -
      block (mult q) s X*a + X*(a*b):=by simp [idn,block,sum_add_distrib,sum_sub_distrib,sum_mul]
  change ((X:ℝ)*a-1)*b≤_ at u
  change ((X:ℝ)*b-1)*a≤_ at v
  linarith only [expansion,joint,u,v,ap,bp]
private theorem block_sum (P:Finset ℕ) (f:ℕ→ℕ→ℝ) (s X:ℕ) :
    block (fun n=> ∑ p∈ P,f p n) s X= ∑ p∈ P,block (f p) s X:=by
  unfold block; rw [sum_comm]
theorem variance (P:Finset ℕ) (z:ℕ→ℝ) (s X:ℕ) (b:ℝ)
    (hp: ∀ p∈ P,Nat.Prime p) (hz: ∀ p∈ P,0≤ z p∧z p≤ b)
    (short:P.card^2≤ X) :
    block (fun n=>(distinctPrice P z n - mean P z)^2) s X≤ X*(b*mean P z + 3*b^2):=by
  by_cases pb:P.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp pb,distinctPrice,mean,block]; positivity
  have bn:0≤ b:=by obtain ⟨p,h⟩:=pb; exact (hz p h).1.trans (hz p h).2
  have identity (n):(distinctPrice P z n-mean P z)^2 =
      ∑ p∈ P, ∑ q∈ P,(z p*z q)*(centered p n*centered q n):=by
    simp only [distinctPrice,mean,←sum_sub_distrib,←mul_sub,centered,sq,sum_mul,mul_sum]
    apply sum_congr rfl; intro p _; apply sum_congr rfl; intro q _; ring
  have term (p) (pm:p∈ P) (q) (qm:q∈ P) :
      block (fun n=>z p*z q*(centered p n*centered q n)) s X ≤
        3*(z p*z q) + if p=q then X*(z p*z p*(1/(p:ℝ))) else 0:=by
    have h:=mul_le_mul_of_nonneg_left (covariance p q s X (hp p pm) (hp q qm)) (mul_nonneg (hz p pm).1 (hz q qm).1)
    have eqn:block (fun n=>z p*z q*(centered p n*centered q n)) s X =
        z p*z q*block (fun n=>centered p n*centered q n) s X:=by simp [block,mul_sum]
    rw [eqn]
    apply h.trans_eq
    by_cases eq:p=q <;> simp [eq] <;> ring
  have summed:=sum_le_sum (fun p pm=>sum_le_sum (fun q qm=>term p pm q qm))
  have evaluate (p) (pm:p∈ P):(∑ q∈ P,(3*(z p*z q) +
      if p=q then X*(z p*z p*(1/(p:ℝ))) else 0)) =
      3*z p*(∑ q∈ P,z q) + X*(z p*z p*(1/(p:ℝ))):=by
    simp [sum_add_distrib,mul_sum,mul_assoc,pm]
  have squares:=sum_le_sum (s:=P) (fun p pm=>mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hz p pm).2 (hz p pm).1) (by positivity:0≤1/(p:ℝ)))
  have mass:=sum_le_sum (s:=P) (fun p pm=>(hz p pm).2)
  simp only [sum_const,nsmul_eq_mul] at mass
  have costly:=mul_self_le_mul_self (sum_nonneg fun p pm=>(hz p pm).1) mass
  change (∑ p∈ P,z p)*(∑ p∈ P,z p)≤_ at costly
  have sizeR:(P.card:ℝ)^2≤ X:=by exact_mod_cast short
  have shortCost:=mul_le_mul_of_nonneg_right sizeR (sq_nonneg b)
  have sqcost:(∑ p∈ P,z p*z p*(1/(p:ℝ)))≤ b*mean P z:=by
    simpa only [mean,mul_assoc,←mul_sum] using squares
  simp only [identity,block_sum]
  apply summed.trans
  rw [sum_congr rfl evaluate,sum_add_distrib,←mul_sum,←sum_mul,←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left sqcost (Nat.cast_nonneg X),costly,shortCost]
end
end P74.P14
end
section
namespace P74.P15
open Finset P0 P10 P2 P14 P75
noncomputable section
theorem distinct_le_price (P Q:Finset ℕ) (z:ℕ→ℝ) (n:ℕ) (hn:n ≠ 0) (sub:Q⊆ P)
    (prime: ∀ p∈ Q,Nat.Prime p) (hz: ∀ p∈ P,0≤ z p) :
    distinctPrice Q z n≤ price P z n:=by
  calc
    _≤ ∑ p∈ Q,z p*n.factorization p:=by
      apply sum_le_sum; intro p hp
      apply mul_le_mul_of_nonneg_left _ (hz _ (sub hp))
      unfold mult
      split_ifs with hit
      · exact_mod_cast ((prime p hp).dvd_iff_one_le_factorization hn).mp hit
      · positivity
    _≤_:=sum_le_sum_of_subset_of_nonneg sub fun p hp _=>mul_nonneg (hz p hp) (Nat.cast_nonneg _)
theorem large_mean (P Q:Finset ℕ) (z:ℕ→ℝ) (s X:ℕ) (sub:Q⊆ P)
    (prime: ∀ p∈ P,Nat.Prime p) (hz: ∀ p∈ P,0≤ z p∧z p≤1)
    (short:Q.card^2≤ X) (large:8≤ mean Q z) :
    block (fun n=>hinge 2 (price P z n)) 0 X≤ block (fun n=>hinge 1 (price P z n)) s X:=by
  let μ:=mean Q z
  let f:=distinctPrice Q z
  let w:=price P z
  have qp:=fun p h=>prime p (sub h)
  have dom (n) (hn:n ≠ 0):=distinct_le_price P Q z n hn sub qp (fun p h=>(hz p h).1)
  have nn (n):0≤ w n:=sum_nonneg fun p h=>mul_nonneg (hz p h).1 (Nat.cast_nonneg _)
  have var:=variance Q z 0 X 1 qp (fun p h=>hz p (sub h)) short
  change 8≤μ at large
  change block (fun n=>(f n-μ)^2) 0 X≤ X*(1*μ+3*1^2) at var
  let c:=(μ-2)^2
  have cp:0 < c:=sq_pos_of_pos (by linarith)
  have gain:2*(μ+3)≤ c:=by dsimp [c]; nlinarith [sq_nonneg (μ-8)]
  have loss (n) (hn:n ≠ 0):hinge 2 (w n)*c≤(w n-2)*c+2*(f n-μ)^2:=by
    by_cases high:2≤ w n
    · rw [hinge,max_eq_left (sub_nonneg.mpr high)]; linarith [sq_nonneg (f n-μ)]
    · rw [hinge,max_eq_right (by linarith)]
      have le:μ-2≤μ-f n:=by have:=dom n hn; change f n≤ w n at this; linarith
      have sq:=mul_self_le_mul_self (by linarith:0≤μ-2) le
      dsimp [c]; nlinarith only [sq,mul_nonneg (nn n) cp.le]
  have bal:block (fun n=>hinge 2 (w n)) 0 X *c≤(block w 0 X - X)*c:=by
    have h:=sum_le_sum (s:=range X) (fun k _=>loss (0+k+1) (by omega))
    simp only [block] at var ⊢
    simp only [sub_mul,sum_add_distrib,←sum_mul,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at h
    linarith only [h,var,mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg X)]
  have lin:block w 0 X≤ block w s X:=by
    unfold block
    dsimp [w,price]
    rw [sum_comm,Finset.sum_comm (s:=range X)]
    apply sum_le_sum; intro p hp
    simp only [←mul_sum,Nat.zero_add]
    exact mul_le_mul_of_nonneg_left (P13.valuation_capacity (range X) s X p (prime p hp) Subset.rfl) (hz p hp).1
  have target:block w s X - X≤ block (fun n=>hinge 1 (w n)) s X:=by
    have h:=sum_le_sum (s:=range X) (fun k _=>le_max_left (w (s+k+1)-1) 0)
    simpa [block,hinge,sum_sub_distrib] using h
  exact (le_of_mul_le_mul_right bal cp).trans ((sub_le_sub_right lin _).trans target)
theorem flatten_distinct (Q:Finset ℕ) (z:ℕ→ℝ) (s X:ℕ) (b:ℝ)
    (prime: ∀ p∈ Q,Nat.Prime p) (hz: ∀ p∈ Q,0≤ z p∧z p≤ b)
    (short:Q.card^2≤ X) :
    block (fun n=> |distinctPrice Q z n - mean Q z|) s X ≤
      X*Real.sqrt (b*mean Q z+3*b^2):=by
  have var:=variance Q z s X b prime hz short
  let f:=fun k=>distinctPrice Q z (s+k+1) - mean Q z
  have cs:=sq_sum_le_card_mul_sum_sq (s:=range X) (f:=fun k=> |f k|)
  simp only [card_range,sq_abs] at cs
  change ∑ k∈ range X,f k^2≤_ at var
  change ∑ k∈ range X, |f k| ≤ _
  by_cases bn:0≤ b
  · have mp:0≤ mean Q z:=sum_nonneg fun p hp=>mul_nonneg (hz p hp).1 (by positivity)
    have nn:0≤ b*mean Q z+3*b^2:=by positivity
    have rhs:0≤(X:ℝ)*Real.sqrt (b*mean Q z+3*b^2):=by positivity
    apply (sq_le_sq₀ (sum_nonneg fun k _=>abs_nonneg _) rhs).mp
    rw [mul_pow,Real.sq_sqrt nn]
    exact cs.trans ((mul_le_mul_of_nonneg_left var (Nat.cast_nonneg X)).trans_eq (by ring))
  · have empty:Q= ∅ := eq_empty_iff_forall_notMem.mpr fun p hp=>bn ((hz p hp).1.trans (hz p hp).2)
    simp [f,empty,distinctPrice,mean]; positivity
end
end P74.P15
end
section
namespace P74.P16
open Finset P0 P2 P14
noncomputable section
theorem copies (p K X:ℕ) (hp:Nat.Prime p) :
    block (fun n=>((n.factorization p - K:ℕ):ℝ)) 0 X ≤
      X/((p:ℝ)^K*(p-1)):=by
  let hit:=fun j n=>mult (p^(K+j+1)) n
  have decomp (n:ℕ) (nz:n ≠ 0) (le:n≤ X) :
      ((n.factorization p-K:ℕ):ℝ)= ∑ j∈ range X,hit j n:=by
    have val:=Nat.factorization_le_of_le_pow (p:=p) (le.trans (Nat.lt_pow_self hp.one_lt).le)
    have eqn:(range X).filter (fun j=>p^(K+j+1)∣ n)=range (n.factorization p-K):=by
      ext j
      simp only [mem_filter,mem_range,hp.pow_dvd_iff_le_factorization nz]
      omega
    simp [hit,mult,eqn]
  have hd:block (fun n=>((n.factorization p-K:ℕ):ℝ)) 0 X =
      ∑ j∈ range X,block (hit j) 0 X:=by
    unfold block
    rw [sum_comm]
    exact sum_congr rfl fun k hk=>decomp _ (by omega) (by have:=mem_range.mp hk; omega)
  let u:=fun j:ℕ=>(X:ℝ)/((p:ℝ)^(K+j)*(p-1))
  have pp:(1:ℝ) < p:=by exact_mod_cast hp.one_lt
  have bound (j:ℕ):block (hit j) 0 X≤ u j-u (j+1):=by
    change block (fun n=>if p^(K+j+1)∣ n then (1:ℝ) else 0) 0 X≤_
    rw [initial_block,mul_one]
    have upper:=Nat.cast_div_le (α:=ℝ) (m:=X) (n:=p^(K+j+1))
    apply upper.trans_eq
    push_cast
    simp only [u,←Nat.add_assoc,pow_succ]
    field_simp [ne_of_gt pp,ne_of_gt (sub_pos.mpr pp)]
  rw [hd]
  apply (sum_le_sum (fun j _=>bound j)).trans
  have tel (n:ℕ):(∑ j∈ range n,(u j-u (j+1)))=u 0-u n:=by
    induction n with
    | zero=>simp
    | succ n ih=>rw [sum_range_succ,ih]; ring
  rw [tel]
  have nn:0≤ u X:=by dsimp [u]; positivity
  simpa only [u,Nat.add_zero] using sub_le_self (u 0) nn
theorem repeats (P:Finset ℕ) (X Y:ℕ) (pos:0 < Y)
    (pool: ∀ p∈ P,Nat.Prime p∧Y < p∧p≤ X) :
    ∑ p∈ P,block (fun n=>((n.factorization p-1:ℕ):ℝ)) 0 X≤(X:ℝ)/Y:=by
  let u:=fun j:ℕ=>(X:ℝ)/(Y+j)
  let indices:=P.image (fun p=>p-(Y+1))
  have reconstruct (p) (h:p∈ P):Y+(p-(Y+1))+1=p:=by have:=(pool p h).2.1; omega
  have term (p) (h:p∈ P):block (fun n=>((n.factorization p-1:ℕ):ℝ)) 0 X ≤
      u (p-(Y+1))-u (p-(Y+1)+1):=by
    apply (copies p 1 X (pool p h).1).trans_eq
    set j:=p-(Y+1)
    have r:(p:ℝ)=Y+j+1:=by exact_mod_cast (reconstruct p h).symm
    simp only [u,Nat.cast_add,Nat.cast_one,pow_one,r,add_sub_cancel_right]
    have h0:0 < (Y:ℝ)+j:=by positivity
    field_simp
    ring
  have ins:indices⊆ range X:=by
    intro j hj
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hj
    have:=pool p hp
    exact mem_range.mpr (by omega)
  calc
    _≤ ∑ p∈ P,(u (p-(Y+1))-u (p-(Y+1)+1)):=sum_le_sum term
    _= ∑ j∈ indices,(u j-u (j+1)):=by
      unfold indices; rw [sum_image]
      intro a ha b hb eq
      exact (reconstruct a ha).symm.trans ((congrArg (fun j=>Y+j+1) eq).trans (reconstruct b hb))
    _≤ ∑ j∈ range X,(u j-u (j+1)):=sum_le_sum_of_subset_of_nonneg ins (by
      intro j _ _
      apply sub_nonneg.mpr
      unfold u
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      push_cast; linarith)
    _≤_:=by
      have tel (n:ℕ):(∑ j∈ range n,(u j-u (j+1)))=u 0-u n:=by
        induction n with
        | zero=>simp
        | succ n ih=>rw [sum_range_succ,ih]; ring
      rw [tel]; dsimp [u]; simp only [Nat.cast_zero,add_zero]
      linarith [show 0≤(X:ℝ)/(Y+X) by positivity]
end
end P74.P16
end
section
namespace P74.P17
open Finset P14 P15 P16 P0 P2 P10 P75
noncomputable section
theorem large_hits (P:Finset ℕ) (X n:ℕ) (hn:0<n) (le:n≤ X)
    (large: ∀ p∈ P,Nat.Prime p∧X < p^2):(P.filter (· ∣ n)).card≤1:=by
  apply card_le_one.mpr
  intro p pm q qm
  obtain ⟨ip,dp⟩:=mem_filter.mp pm
  obtain ⟨iq,dq⟩:=mem_filter.mp qm
  by_contra ne
  have cp:=(Nat.coprime_primes (large p ip).1 (large q iq).1).mpr ne
  have prod:=(Nat.le_of_dvd hn (cp.mul_dvd_of_dvd_of_dvd dp dq)).trans le
  rcases le_total p q with h | h
  · nlinarith only [Nat.mul_le_mul_left p h,prod,(large p ip).2]
  · nlinarith only [Nat.mul_le_mul_right q h,prod,(large q iq).2]
theorem large_price (P:Finset ℕ) (z:ℕ→ℝ) (X n:ℕ) (b:ℝ)
    (hn:0<n) (le:n≤ X) (bn:0≤ b) (hz: ∀ p∈ P,z p≤ b)
    (large: ∀ p∈ P,Nat.Prime p∧X < p^2):distinctPrice P z n≤ b:=by
  have cnt:(((P.filter (· ∣ n)).card):ℝ)≤1:=by exact_mod_cast large_hits P X n hn le large
  calc
    _= ∑ p∈ P.filter (· ∣ n),z p:=by simp [distinctPrice,mult,sum_filter,mul_ite]
    _≤ ∑ _p∈ P.filter (· ∣ n),b:=sum_le_sum fun p h=>hz p (mem_filter.mp h).1
    _≤_:=by simpa using mul_le_mul_of_nonneg_right cnt bn
theorem large_mass (P:Finset ℕ) (X:ℕ) (xp:0 < X)
    (large: ∀ p∈ P,Nat.Prime p∧X < p^2∧p≤ X):reciprocal P≤2:=by
  have term (p) (pm:p∈ P):(X:ℝ)*(1/p)≤2*block (mult p) 0 X:=by
    change _≤2*block (fun x=>if p∣ x then (1:ℝ) else 0) 0 X
    rw [initial_block,mul_one,mul_one_div]
    have pp:=(large p pm).1.pos
    have div:1≤ X/p:=(Nat.le_div_iff_mul_le pp).mpr (by simpa using (large p pm).2.2)
    have ub:=(Nat.lt_mul_div_succ X pp).le
    apply (div_le_iff₀ (by exact_mod_cast pp)).mpr
    exact_mod_cast (show X≤2*(X/p)*p by nlinarith only [ub,Nat.mul_le_mul_left p div])
  have cnt: ∑ p∈ P,block (mult p) 0 X≤ X:=by
    simp only [block]; rw [sum_comm]
    calc
      _≤ ∑ _k∈ range X,(1:ℝ):=sum_le_sum (fun k hk=>by
        have h:=large_price P (fun _=>1) X (0+k+1) 1 (by omega) (by have:=mem_range.mp hk; omega)
          zero_le_one (by simp) (fun p h=>⟨(large p h).1,(large p h).2.1⟩)
        simpa only [distinctPrice,one_mul] using h)
      _=_:=by simp
  have h:=sum_le_sum term
  simp only [←mul_sum] at h
  change X*reciprocal P≤_ at h
  apply le_of_mul_le_mul_left (a:=(X:ℝ)) _ (by exact_mod_cast xp)
  linarith only [h,cnt]
theorem weak_reference (P:Finset ℕ) (z:ℕ→ℝ) (X:ℕ) (b:ℝ) (bn:0≤ b)
    (hp: ∀ p∈ P,Nat.Prime p∧p≤ X) (hz: ∀ p∈ P,0≤ z p∧z p≤ b) :
    let Q:=P.filter (fun p=>p^2≤ X)
    block (fun n=>price P z n - distinctPrice Q z n) 0 X≤2*b*X:=by
  classical
  let Q:=P.filter (fun p=>p^2≤ X)
  let B:=P \ Q
  have split (n):distinctPrice B z n + distinctPrice Q z n=distinctPrice P z n :=
    sum_sdiff (filter_subset ..)
  have bnprice (n) (hn:0<n) (le:n≤ X):distinctPrice B z n≤ b :=
    large_price B z X n b hn le bn (fun p h=>(hz p (mem_sdiff.mp h).1).2) (by
      intro p h
      have pm:=(mem_sdiff.mp h).1
      exact ⟨(hp p pm).1,lt_of_not_ge fun hq=>(mem_sdiff.mp h).2 (mem_filter.mpr ⟨pm,hq⟩)⟩)
  let rest:=fun p n:ℕ=>((n.factorization p - 1:ℕ):ℝ)
  have entry (p n) (pm:p∈ P) (hn:0 < n) :
      z p*n.factorization p-z p*mult p n=z p*rest p n:=by
    unfold mult rest
    split_ifs with h
    · rw [Nat.cast_sub (((hp p pm).1.dvd_iff_one_le_factorization hn.ne').mp h)]; push_cast; ring
    · have zero:n.factorization p=0:=by have:=mt ((hp p pm).1.dvd_iff_one_le_factorization hn.ne').mpr h; omega
      simp [zero]
  have price_rest (n) (hn:0<n):price P z n-distinctPrice P z n= ∑ p∈ P,z p*rest p n:=by
    simp only [price,distinctPrice,←sum_sub_distrib]
    exact sum_congr rfl (fun p pm=>entry p n pm hn)
  have repeatsum:=repeats P X 1 (by decide) (fun p h=>⟨(hp p h).1,(hp p h).1.one_lt,(hp p h).2⟩)
  have raw:block (fun n=> ∑ p∈ P,z p*rest p n) 0 X≤ b*X:=by
    simp only [block]; rw [sum_comm]
    have bound:=sum_le_sum (s:=P) (fun p pm=>mul_le_mul_of_nonneg_right (hz p pm).2
      (show 0≤ block (rest p) 0 X from sum_nonneg fun k _=>Nat.cast_nonneg _))
    rw [←mul_sum] at bound
    have final:=bound.trans (mul_le_mul_of_nonneg_left (by simpa [rest] using repeatsum: ∑ p∈ P,block (rest p) 0 X≤ X) bn)
    simpa only [block,mul_sum] using final
  change block (fun n=>price P z n-distinctPrice Q z n) 0 X≤_
  have h:=sum_le_sum (s:=range X) (fun k hk=>(show price P z (0+k+1)-distinctPrice Q z (0+k+1) ≤
      (∑ p∈ P,z p*rest p (0+k+1))+b by
    linarith only [price_rest (0+k+1) (by omega),split (0+k+1),
      bnprice (0+k+1) (by omega) (by have:=mem_range.mp hk; omega)]))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_range] at h
  unfold block at raw ⊢; linarith only [raw,h]
end
end P74.P17
end
section
namespace P74.P18
open Finset P9 P6 P8 P7 P4
noncomputable section
theorem bands (P:Finset ℕ) (Y:ℕ) (u:ℝ) (bound:(Y:ℝ)≤ Real.exp u)
    (hp: ∀ p∈ P,Nat.Prime p∧p≤ Y) :
    ∃ bs:List (List ℕ),bs.flatten.toFinset=P∧bs.flatten.Nodup ∧
      (∀ xs∈ bs.map probs,valid xs∧xs.sum≤2)∧fit bs u:=by
  classical
  induction Y using Nat.strong_induction_on generalizing P u with
  | h Y ih =>
    by_cases emp:P=∅
    · exact ⟨[],by simp [emp],by simp,by simp,trivial⟩
    obtain ⟨p,pm⟩:=Finset.nonempty_iff_ne_empty.mpr emp
    have big:=(hp p pm).1.two_le.trans (hp p pm).2
    let y:=Nat.sqrt Y
    let L:=P.filter (·≤ y)
    let R:=P \ L
    have hl (p) (pm:p∈ L):Nat.Prime p∧p≤ y :=
      ⟨(hp p (mem_filter.mp pm).1).1,(mem_filter.mp pm).2⟩
    have hr (p) (pm:p∈ R):Nat.Prime p∧Y<p^2∧p≤ Y:=by
      obtain ⟨inP,out⟩:=mem_sdiff.mp pm
      exact ⟨(hp p inP).1,lt_of_not_ge (fun h=>out (mem_filter.mpr ⟨inP,Nat.le_sqrt'.mpr h⟩)),(hp p inP).2⟩
    have root:(y:ℝ)≤ Real.exp (u/2):=by
      have sqy:(y:ℝ)^2≤ Y:=by exact_mod_cast (show y^2≤ Y by simpa [y,sq] using Nat.sqrt_le Y)
      have eqn:Real.exp (u/2)^2=Real.exp u:=by rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
      nlinarith only [sqy,bound,eqn,Real.exp_pos (u/2),sq_nonneg ((y:ℝ)-Real.exp (u/2))]
    obtain ⟨bs,union,distinct,good,sz⟩:=ih y (Nat.sqrt_lt_self big) L (u/2) root hl
    refine ⟨R.toList::bs,?_,?_,?_,?_⟩
    · simp [union,R,sdiff_union_of_subset (show L⊆ P from filter_subset ..)]
    · apply List.nodup_append'.mpr
      refine ⟨R.nodup_toList,distinct,?_⟩
      intro r hm hr'
      have ins:=List.mem_toFinset.mpr hr'
      rw [union] at ins
      exact (mem_sdiff.mp (Finset.mem_toList.mp hm)).2 ins
    · intro xs mem
      obtain rfl | rest:=List.mem_cons.mp mem
      · constructor
        · intro x xm
          obtain ⟨r,rm,rfl⟩:=List.mem_map.mp xm
          have rp:=(hr r (Finset.mem_toList.mp rm)).1
          exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast rp.two_le)⟩
        · have mass:=P17.large_mass R Y (by omega) hr
          simpa [probs,P2.reciprocal,List.sum_toFinset _ R.nodup_toList] using mass
      · exact good xs rest
    · refine ⟨?_,sz⟩
      have inc:R⊆ Icc 2 Y:=fun r rm=>mem_Icc.mpr ⟨(hr r rm).1.two_le,(hr r rm).2.2⟩
      have card:=card_le_card inc
      rw [Nat.card_Icc] at card
      apply le_trans _ bound
      simp only [Finset.toList_toFinset]
      exact_mod_cast (show R.card+1≤ Y by omega)
theorem comparison (P:Finset ℕ) (Y s H k:ℕ) (hy:2≤ Y) (hH:0<H)
    (hp: ∀ p∈ P,Nat.Prime p∧p≤ Y) (cut:2*rate k≤1)
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)] :
    |(∑' n,B.indicator (fun n:Nat.factoredNumbers P=>mass P/n.val) n) -
      (((range H).filter (fun i=>part P (s+i+1)∈ B)).card:ℝ)/H| ≤
      2*rate k + (Real.exp (Real.log Y*(4*k+6))/H)*((H:ℝ)^(1/3:ℝ)+1)
        + Real.exp (4-Real.log H/(12*Real.log Y)):=by
  have yr:(0:ℝ)<Y:=by exact_mod_cast (show 0<Y by omega)
  obtain ⟨bs,union,nd,good,sz⟩:=bands P Y (Real.log Y) (Real.exp_log yr).ge hp
  subst P
  exact event_bound bs k s H Y (Real.log Y) hy hH nd (fun p pm=>hp p (List.mem_toFinset.mpr pm)) good
    (Real.log_nonneg (by exact_mod_cast (show 1≤ Y by omega))) sz cut B
theorem uniform (P:Finset ℕ) (Y s H:ℕ) (L:ℝ) (large:100≤ L)
    (hy:2≤ Y) (hH:0<H) (hp: ∀ p∈ P,Nat.Prime p∧p≤ Y)
    (length_bound:100*L*Real.log Y≤ Real.log H)
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)] :
    |(∑' n,B.indicator (fun n:Nat.factoredNumbers P=>mass P/n.val) n) -
      (((range H).filter (fun i=>part P (s+i+1)∈ B)).card:ℝ)/H| ≤ Real.exp (-4*L):=by
  let k:= ⌈8*L⌉₊
  let u:=Real.log Y
  let v:=Real.log H
  have log2:(1/2:ℝ)≤ Real.log 2:=by linarith only [Real.log_two_gt_d9]
  have umin:1/2≤ u:=log2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hy))
  have vp:0≤ v:=Real.log_nonneg (by exact_mod_cast hH)
  have up:0<u:=by linarith
  have lp:0≤ L:=by linarith
  have kmin:8*L≤(k:ℝ):=Nat.le_ceil _
  have kmax:(k:ℝ)≤8*L+1:=(Nat.ceil_lt_add_one (by positivity)).le
  have r:2*rate k≤ Real.exp (-5*L):=by
    have ide:2*rate k=Real.exp (10-(2*k:ℕ)*Real.log 2):=by
      rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ)<2)]
      unfold rate; rw [pow_succ]; ring
    rw [ide,Real.exp_le_exp]; push_cast
    nlinarith only [mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg k),kmin,large]
  have cut:=r.trans (Real.exp_le_one_iff.mpr (by linarith))
  have cmp:=comparison P Y s H k hy hH hp cut B
  have length':100*L*u≤ v:=length_bound
  have exponent:u*(4*k+6) - 2*v/3≤ -5*L:=by
    nlinarith only [mul_le_mul_of_nonneg_left kmax up.le,length',
      mul_nonneg (show 0≤ L-1 by linarith) (show 0≤ u-1/2 by linarith),umin,large,
      mul_nonneg up.le (show 0≤ L-10 by linarith)]
  have yr:0 < (H:ℝ):=by exact_mod_cast hH
  have heq:Real.exp v=H:=Real.exp_log yr
  have root:(H:ℝ)^(1/3:ℝ)=Real.exp (v/3):=by rw [Real.rpow_def_of_pos yr]; congr 1; dsimp [v]; ring
  have root1:1≤ Real.exp (v/3):=Real.one_le_exp_iff.mpr (by positivity)
  have middle:(Real.exp (u*(4*k+6))/H)*((H:ℝ)^(1/3:ℝ)+1)≤2*Real.exp (-5*L):=by
    rw [root,←heq,←Real.exp_sub]
    have m:=mul_le_mul_of_nonneg_left (show Real.exp (v/3)+1≤2*Real.exp (v/3) by linarith) (Real.exp_pos (u*(4*k+6)-v)).le
    apply m.trans
    rw [←mul_left_comm,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr; linarith
  have last:Real.exp (4-v/(12*u))≤ Real.exp (-5*L):=by
    have cmp':(5*L+4)*(12*u)≤ v:=by
      calc
        _≤(100*L)*u:=by rw [mul_assoc]; nlinarith only [mul_le_mul_of_nonneg_right (show (5*L+4)*12≤100*L by linarith) up.le]
        _≤_:=length'
    linarith only [Real.exp_le_exp.mpr (show 4-v/(12*u)≤ -5*L by
      linarith only [(le_div_iff₀ (show 0<12*u by positivity)).mpr cmp'])]
  have pay:4*Real.exp (-5*L)≤ Real.exp (-4*L):=by
    have four:4≤ Real.exp L:=by linarith [Real.add_one_le_exp L]
    have h:=mul_le_mul_of_nonneg_right four (Real.exp_pos (-5*L)).le
    rw [←Real.exp_add] at h
    simpa only [show L+ -5*L= -4*L by ring] using h
  change _≤2*rate k + (Real.exp (u*(4*k+6))/H)*((H:ℝ)^(1/3:ℝ)+1) + Real.exp (4-v/(12*u)) at cmp
  linarith only [cmp,r,middle,last,pay]
end
end P74.P18
end
section
namespace P74.P19
open Finset P2 P0
noncomputable section
def classSites (C:ℕ→Prop) [DecidablePred C] (d s X:ℕ) :=
  (range X).filter (fun k=>d∣ s+k+1∧C (s+k+1))
theorem quotient_count (C:ℕ→Prop) [DecidablePred C] (d s X:ℕ) (hd:0 < d)
    (inv: ∀ n,0<n→(C (d*n)↔C n)) :
    (classSites C d s X).card=((Ioc (s/d) ((s+X)/d)).filter C).card:=by
  let f:=fun k:ℕ=>(s+k+1)/d
  apply card_bij (fun k _=>f k)
  · intro k hk
    obtain ⟨ks,dvd,condition⟩:=mem_filter.mp hk
    have ks':=mem_range.mp ks
    have eqn:d*f k=s+k+1:=Nat.mul_div_cancel' dvd
    have pos:0 < f k:=by by_contra! zero; simp [show f k=0 by omega] at eqn
    apply mem_filter.mpr
    constructor
    · apply mem_Ioc.mpr
      constructor
      · apply (Nat.div_lt_iff_lt_mul hd).mpr
        rw [Nat.mul_comm,eqn]; omega
      · apply (Nat.le_div_iff_mul_le hd).mpr
        rw [Nat.mul_comm,eqn]; omega
    · exact (inv _ pos).mp (eqn.symm ▸ condition)
  · intro k hk l hl eqn
    have a:=Nat.mul_div_cancel' (mem_filter.mp hk).2.1
    have b:=Nat.mul_div_cancel' (mem_filter.mp hl).2.1
    change f k=f l at eqn
    change d*f k=_ at a
    change d*f l=_ at b
    rw [eqn] at a
    omega
  · intro n hn
    obtain ⟨bounds,good⟩:=mem_filter.mp hn
    obtain ⟨lo,hi⟩:=mem_Ioc.mp bounds
    have low:=(Nat.div_lt_iff_lt_mul hd).mp lo
    have high:=(Nat.le_div_iff_mul_le hd).mp hi
    rw [Nat.mul_comm] at low high
    let k:=d*n-(s+1)
    have eqn:s+k+1=d*n:=by dsimp [k]; omega
    refine ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),?_,?_⟩,?_⟩
    · rw [eqn]; exact dvd_mul_right ..
    · rw [eqn]; exact (inv n ((Nat.zero_le _).trans_lt lo)).mpr good
    · change (s+k+1)/d=n
      rw [eqn,Nat.mul_div_cancel_left _ hd]
theorem marginal (C:ℕ→Prop) [DecidablePred C] (d s X:ℕ) (hd:0<d)
    (inv: ∀ n,0<n→(C (d*n)↔C n)) (β ξ:ℝ)
    (prob:0≤β∧β≤1) (err:0≤ξ∧ξ≤1)
    (model:let I:=Ioc (s/d) ((s+X)/d);
             |((I.filter C).card:ℝ) - β*I.card| ≤ ξ*I.card) :
    |((classSites C d s X).card:ℝ) - β*((X:ℝ)/d)| ≤ ξ*((X:ℝ)/d)+2:=by
  let I:=Ioc (s/d) ((s+X)/d)
  have count:=quotient_count (fun _=>True) d s X hd (fun _ _=>Iff.rfl)
  have equality:block (mult d) s X=(I.card:ℝ):=by
    simpa [block,mult,classSites,I] using (congrArg (fun a:ℕ=>(a:ℝ)) count)
  have len:=mult_mean d s X hd
  rw [equality] at len
  have length_hi:=(abs_le.mp len).2
  change |((I.filter C).card:ℝ)-β*I.card| ≤ ξ*I.card at model
  rw [quotient_count C d s X hd inv]
  change |((I.filter C).card:ℝ) - β*(X/d)| ≤ _
  have diff:((I.filter C).card:ℝ) - β*(X/d) =
      (((I.filter C).card:ℝ)-β*I.card)+β*((I.card:ℝ)-X/d):=by ring
  rw [diff]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg prob.1]
  have endpoint:=mul_le_mul_of_nonneg_left len prob.1
  nlinarith only [model,endpoint,prob.2,err.2,mul_le_mul_of_nonneg_left length_hi err.1]
theorem class_lower (F:Finset ℕ) (B:ℕ→Finset ℕ) (q s X:ℕ) (H U b:ℝ)
    (length_eq:H=(X:ℝ)/q) (cap:U^2≤ H)
    (prime: ∀ p∈ F,Nat.Prime p) (size: ∀ p∈ F,(p:ℝ)≤ U)
    (hits: ∀ p∈ F, ∀ k∈ B p,k<X∧q*p∣ s+k+1)
    (lower: ∀ p∈ F,b*H*(1/p)≤(B p).card) :
    b*H*reciprocal F≤(F.biUnion B).card + 2*H*(reciprocal F)^2:=by
  have pair (p r:ℕ) (pm:p∈ F) (rm:r∈ F) (ne:p ≠ r) :
      ((B p) ∩ (B r)).card≤ X/(q*(p*r))+1:=by
    let d:=q*(p*r)
    have cop:=(Nat.coprime_primes (prime p pm) (prime r rm)).mpr ne
    have sub:B p ∩ B r⊆(range X).filter (fun k=>d∣ s+k+1):=by
      intro k hk
      obtain ⟨one,two⟩:=mem_inter.mp hk
      obtain ⟨lk,dp⟩:=hits p pm k one
      have dr:=(hits r rm k two).2
      exact mem_filter.mpr ⟨mem_range.mpr lk,by simpa [d,Nat.lcm_mul_left,cop.lcm_eq_mul] using Nat.lcm_dvd dp dr⟩
    have ct:(((range X).filter (fun k=>d∣ s+k+1)).card:ℝ)=block (mult d) s X:=by
      simp [block,mult]
    have bound:=(mult_shift d s X).2
    rw [←ct] at bound
    change _ - block (fun x=>if d∣ x then 1 else 0) 0 X≤_ at bound
    rw [initial_block] at bound
    apply (card_le_card sub).trans
    exact_mod_cast (show (((range X).filter (fun k=>d∣ s+k+1)).card:ℝ)≤((X/d:ℕ):ℝ)+1 by linarith)
  have ov:=sum_le_sum (s:=F) (fun p hp=>sum_le_sum (s:=F.erase p) (fun r hr =>
    pair p r hp (mem_erase.mp hr).2 (mem_erase.mp hr).1.symm))
  have un:=(card_sum F B).trans (Nat.add_le_add_left ov _)
  have unr:=(Nat.cast_le (α:=ℝ)).mpr un
  rw [Nat.cast_sum,Nat.cast_add] at unr
  have err:=overlap_cost F X q
  rw [←length_eq] at err
  have count:=card_le_reciprocal F U (fun p pm=>⟨(prime p pm).pos,size p pm⟩)
  have sqc:=pow_le_pow_left₀ (Nat.cast_nonneg F.card) count 2
  rw [mul_pow] at sqc
  have last:=mul_le_mul_of_nonneg_right cap (sq_nonneg (reciprocal F))
  have lo:=sum_le_sum lower
  rw [←mul_sum] at lo
  change b*H*reciprocal F≤_ at lo
  linarith only [lo,unr,err,sqc,last]
theorem sparse_mass_bound (F:Finset ℕ) (B:ℕ→Finset ℕ) (q s X:ℕ) (H U b:ℝ)
    (hH:0<H) (hb:0<b) (length_eq:H=(X:ℝ)/q) (cap:U^2≤ H)
    (prime: ∀ p∈ F,Nat.Prime p) (size: ∀ p∈ F,(p:ℝ)≤ U)
    (tiny: ∀ p∈ F,(1:ℝ)/p≤ b/8)
    (hits: ∀ p∈ F, ∀ k∈ B p,k<X∧q*p∣ s+k+1)
    (lower: ∀ p∈ F,b*H*(1/p)≤(B p).card)
    (sparse:((F.biUnion B).card:ℝ) < H*b^2/16) :
    b*H*reciprocal F≤2*(F.biUnion B).card:=by
  have local_est (S:Finset ℕ) (sub:S⊆ F) (small:reciprocal S≤ b/4) :
      b*H*reciprocal S≤2*(F.biUnion B).card:=by
    have lo:=class_lower S B q s X H U b length_eq cap (fun p hp=>prime p (sub hp))
      (fun p hp=>size p (sub hp)) (fun p hp=>hits p (sub hp)) (fun p hp=>lower p (sub hp))
    have inc:S.biUnion B⊆ F.biUnion B:=fun k hk=>by
      obtain ⟨p,pm,hit⟩:=mem_biUnion.mp hk
      exact mem_biUnion.mpr ⟨p,sub pm,hit⟩
    have upper:((S.biUnion B).card:ℝ)≤(F.biUnion B).card:=by exact_mod_cast card_le_card inc
    have nn:0≤ reciprocal S:=sum_nonneg fun _ _=>by positivity
    have quad:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small nn) hH.le
    nlinarith only [lo,upper,quad]
  have every (S:Finset ℕ):S⊆ F→ reciprocal S < b/8:=by
    induction S using Finset.induction_on with
    | empty=>simp [reciprocal,hb]
    | @insert p S pm ih =>
      intro sub
      have prev:=ih (Subset.trans (subset_insert ..) sub)
      have atom:=tiny p (sub (mem_insert_self ..))
      have fit:reciprocal (insert p S)≤ b/4:=by
        rw [reciprocal,sum_insert pm]
        change 1/(p:ℝ)+reciprocal S≤_
        linarith
      have tmp:=local_est (insert p S) sub fit
      apply lt_of_mul_lt_mul_left (a:=b*H) _ (mul_pos hb hH).le
      nlinarith only [tmp,sparse]
  exact local_est F Subset.rfl (by linarith [every F Subset.rfl])
theorem union_bound (F:Finset ℕ) (A B:ℕ→Finset ℕ) (q s X:ℕ) (H U a b δ:ℝ)
    (hH:0<H) (hb:0<b) (ha:0≤ a) (hδ:δ<1/4)
    (length_eq:H=(X:ℝ)/q) (cap:U^2≤ H)
    (prime: ∀ p∈ F,Nat.Prime p) (size: ∀ p∈ F,(p:ℝ)≤ U)
    (tiny: ∀ p∈ F,(1:ℝ)/p≤ b/8)
    (hits: ∀ p∈ F, ∀ k∈ B p,k<X∧q*p∣ s+k+1)
    (lower: ∀ p∈ F,b*H*(1/p)≤(B p).card)
    (upper: ∀ p∈ F,((A p).card:ℝ)≤ a*H*(1/p))
    (sparse:4*((F.biUnion B).card:ℝ)≤δ*(H*b^2)) :
    ((F.biUnion A).card:ℝ)≤ a/((1-δ)*b)*(F.biUnion B).card:=by
  have pos:0 < H*b^2:=by positivity
  have sm:((F.biUnion B).card:ℝ) < H*b^2/16:=by
    linarith only [sparse,mul_lt_mul_of_pos_right hδ pos]
  have mass:=sparse_mass_bound F B q s X H U b hH hb length_eq cap prime size tiny hits lower sm
  have t:2*reciprocal F≤δ*b:=by
    apply le_of_mul_le_mul_left (a:=b*H) _ (mul_pos hb hH)
    nlinarith only [mass,sparse]
  have lo:=class_lower F B q s X H U b length_eq cap prime size hits lower
  have nn:0≤ reciprocal F:=sum_nonneg fun _ _=>by positivity
  have loss:=mul_le_mul_of_nonneg_right t (mul_nonneg hH.le nn)
  have pay:((1-δ)*b)*(H*reciprocal F)≤(F.biUnion B).card:=by nlinarith only [loss,lo]
  have ref:((F.biUnion A).card:ℝ)≤ ∑ p∈ F,((A p).card:ℝ):=by exact_mod_cast card_biUnion_le
  have raw:=sum_le_sum upper
  rw [←mul_sum] at raw
  change _≤ a*H*reciprocal F at raw
  have den:0 < (1-δ)*b:=mul_pos (by linarith) hb
  rw [div_mul_eq_mul_div,le_div_iff₀ den]
  have x:=mul_le_mul_of_nonneg_right (ref.trans raw) den.le
  nlinarith only [x,mul_le_mul_of_nonneg_left pay ha]
theorem credit_bound (F:Finset ℕ) (A B:ℕ→Finset ℕ) (w:ℕ→ℝ)
    (q s X:ℕ) (H U a b δ:ℝ) (hH:0<H) (hb:0<b) (ha:0≤ a) (hδ:δ<1/4)
    (length_eq:H=(X:ℝ)/q) (cap:U^2≤ H)
    (prime: ∀ p∈ F,Nat.Prime p) (size: ∀ p∈ F,(p:ℝ)≤ U)
    (tiny: ∀ p∈ F,(1:ℝ)/p≤ b/8)
    (inside: ∀ p∈ F,A p⊆ range X)
    (hits: ∀ p∈ F, ∀ k∈ B p,k<X∧q*p∣ s+k+1)
    (lower: ∀ p∈ F,b*H*(1/p)≤(B p).card)
    (upper: ∀ p∈ F,((A p).card:ℝ)≤ a*H*(1/p))
    (sparse:4*((F.biUnion B).card:ℝ)≤δ*(H*b^2)) :
    ∑ k∈ range X,P75.hinge 0 (rowCredit F w A k) ≤
      a/((1-δ)*b)*∑ k∈ range X,P75.hinge 0 (rowCredit F w B k):=by
  apply from_levels
  intro t ht
  have insideB (p) (pm:p∈ F):B p⊆ range X :=
    fun k km=>mem_range.mpr (hits p pm k km).1
  rw [row_level F w A X inside ht.le,row_level F w B X insideB ht.le]
  let S:=F.filter (fun p=>t < w p)
  have sub:S⊆ F:=filter_subset ..
  have inc:S.biUnion B⊆ F.biUnion B:=fun k hk=>by
    obtain ⟨p,pm,hit⟩:=mem_biUnion.mp hk
    exact mem_biUnion.mpr ⟨p,sub pm,hit⟩
  have cnt:((S.biUnion B).card:ℝ)≤(F.biUnion B).card:=by exact_mod_cast card_le_card inc
  exact union_bound S A B q s X H U a b δ hH hb ha hδ length_eq cap
    (fun p hp=>prime p (sub hp)) (fun p hp=>size p (sub hp))
    (fun p hp=>tiny p (sub hp)) (fun p hp=>hits p (sub hp))
    (fun p hp=>lower p (sub hp)) (fun p hp=>upper p (sub hp)) (by linarith)
theorem profile_credit (F:Finset ℕ) (C:ℕ→Prop) [DecidablePred C] (w:ℕ→ℝ)
    (q s X:ℕ) (H U β ξ τ δ:ℝ) (hq:0<q) (hH:0<H)
    (prob:0≤β∧β≤1) (err:0≤ξ∧ξ≤1) (fee:0≤τ) (room:0<β-ξ-τ)
    (hδ:δ<1/4) (length_eq:H=(X:ℝ)/q) (cap:U^2≤ H) (long:2*U≤τ*H)
    (prime: ∀ p∈ F,Nat.Prime p) (size: ∀ p∈ F,(p:ℝ)≤ U)
    (tiny: ∀ p∈ F,(1:ℝ)/p≤(β-ξ-τ)/8)
    (inv: ∀ p∈ F, ∀ n,0<n→(C ((q*p)*n)↔C n))
    (model: ∀ p∈ F, ∀ v∈({0,s} : Finset ℕ),
      let I:=Ioc (v/(q*p)) ((v+X)/(q*p))
      |((I.filter C).card:ℝ) - β*I.card| ≤ ξ*I.card)
    (sparse:4*((F.biUnion (fun p=>classSites C (q*p) s X)).card:ℝ)≤δ*(H*(β-ξ-τ)^2)) :
    let W:=fun v=> ∑ k∈ range X,P75.hinge 0
      (rowCredit F w (fun p=>classSites C (q*p) v X) k)
    W 0≤(β+ξ+τ)/((1-δ)*(β-ξ-τ))*W s:=by
  have marginal_bounds (p) (pm:p∈ F) (v) (vm:v∈({0,s}:Finset ℕ)) :
      (β-ξ-τ)*H*(1/p)≤(classSites C (q*p) v X).card ∧
        ((classSites C (q*p) v X).card:ℝ)≤(β+ξ+τ)*H*(1/p):=by
    have h:=marginal C (q*p) v X (Nat.mul_pos hq (prime p pm).pos) (inv p pm)
      β ξ prob err (model p pm v vm)
    have eqn:(X:ℝ)/(q*p:ℕ)=H*(1/p):=by
      rw [length_eq]; simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
    rw [eqn,abs_le] at h
    have pp:0 < (p:ℝ):=by exact_mod_cast (prime p pm).pos
    have endpoint:2≤τ*H*(1/p):=by
      rw [←div_eq_mul_one_div,le_div_iff₀ pp]; linarith [size p pm]
    constructor <;> nlinarith only [h.1,h.2,endpoint]
  apply credit_bound F _ _ w q s X H U (β+ξ+τ) (β-ξ-τ) δ hH room (by linarith [prob.1,err.1])
    hδ length_eq cap prime size tiny
  · intro p hp; exact filter_subset ..
  · intro p hp k hk
    obtain ⟨mem,hit,_⟩:=mem_filter.mp hk
    exact ⟨mem_range.mp mem,hit⟩
  · intro p hp; exact (marginal_bounds p hp s (by simp)).1
  · intro p hp; exact (marginal_bounds p hp 0 (by simp)).2
  · exact sparse
end
end P74.P19
end
section
namespace P74.P20
open Finset P8 P7 P19 P2
noncomputable section
def probability (P:Finset ℕ) (B:Set (Nat.factoredNumbers P)) :=
  ∑' n,B.indicator (fun n:Nat.factoredNumbers P=>mass P/n.val) n
theorem probability_bounds (P:Finset ℕ) (B:Set (Nat.factoredNumbers P))
    (hp: ∀ p∈ P,Nat.Prime p):0≤ probability P B∧probability P B≤1:=by
  have mn:0≤ mass P:=prod_nonneg fun p pm=>sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast (hp p pm).pos)).mpr (by exact_mod_cast (hp p pm).one_le))
  let f:=fun n:Nat.factoredNumbers P=>mass P/(n.val:ℝ)
  have fn (n):0≤ f n:=by dsimp [f]; positivity
  have norm:=total_probability P hp
  have sn:Summable f:=norm.summable
  refine ⟨tsum_nonneg (fun n=>Set.indicator_nonneg (fun i _=>fn i) n),?_⟩
  apply le_trans ((sn.indicator B).tsum_le_tsum (fun n=>Set.indicator_le_self' (fun i _=>fn i) n) sn)
  exact norm.tsum_eq.le
theorem ioc (P:Finset ℕ) (Y lo hi:ℕ) (L:ℝ) (large:100≤ L) (hy:2≤ Y)
    (hp: ∀ p∈ P,Nat.Prime p∧p≤ Y)
    (long:100*L*Real.log Y≤ Real.log ((hi-lo:ℕ):ℝ))
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)] :
    let I:=Ioc lo hi
    |((I.filter (fun n=>part P n∈ B)).card:ℝ) - probability P B*I.card| ≤ Real.exp (-4*L)*I.card:=by
  let h:=hi-lo
  have pos:0<h:=by
    by_contra! z
    have hz:hi-lo=0:=by change h=0; omega
    rw [hz,Nat.cast_zero,Real.log_zero] at long
    have yu:0<Real.log Y:=Real.log_pos (by exact_mod_cast hy)
    nlinarith [mul_pos (show 0<100*L by linarith) yu]
  have count:((range h).filter (fun i=>part P (lo+i+1)∈ B)).card =
      ((Ioc lo hi).filter (fun n=>part P n∈ B)).card:=by
    apply card_bij (fun i _=>lo+i+1)
    · intro i im
      obtain ⟨r,b⟩:=mem_filter.mp im
      have sz:=mem_range.mp r
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by dsimp [h] at sz; omega⟩,b⟩
    · intro i _ j _ eqn; omega
    · intro n nm
      obtain ⟨v,b⟩:=mem_filter.mp nm
      obtain ⟨l,r⟩:=mem_Ioc.mp v
      have eqn:lo+(n-lo-1)+1=n:=by omega
      exact ⟨n-lo-1,mem_filter.mpr ⟨mem_range.mpr (by dsimp [h]; omega),eqn.symm ▸ b⟩,eqn⟩
  have est:=P18.uniform P Y lo h L large hy pos hp long B
  rw [count,abs_sub_comm] at est
  have hr:0 < (h:ℝ):=by exact_mod_cast pos
  have scaled:=mul_le_mul_of_nonneg_right est hr.le
  rw [←abs_of_pos hr,←abs_mul] at scaled
  simp only [abs_of_pos hr,sub_mul,div_mul_cancel₀ _ hr.ne'] at scaled
  simpa only [Nat.card_Ioc,probability,h] using scaled
theorem credit (P F:Finset ℕ) (Y q s X:ℕ) (B:Set (Nat.factoredNumbers P))
    [DecidablePred (· ∈ B)] (w:ℕ→ℝ) (H U L τ δ:ℝ)
    (large:100≤ L) (hy:2≤ Y) (pp: ∀ p∈ P,Nat.Prime p∧p≤ Y)
    (hq:Nat.Prime q) (outq:q∉P) (prime: ∀ p∈ F,Nat.Prime p∧p∉P)
    (hH:0<H) (fee:0≤τ) (room:0<probability P B-Real.exp (-4*L)-τ)
    (hδ:δ<1/4) (length_eq:H=(X:ℝ)/q) (cap:U^2≤ H) (long:2*U≤τ*H)
    (size: ∀ p∈ F,(p:ℝ)≤ U)
    (tiny: ∀ p∈ F,(1:ℝ)/p≤(probability P B-Real.exp (-4*L)-τ)/8)
    (intervals: ∀ p∈ F, ∀ v∈({0,s}:Finset ℕ),
      100*L*Real.log Y≤ Real.log ((((v+X)/(q*p)-v/(q*p):ℕ):ℝ)))
    (sparse:4*((F.biUnion (fun p=>classSites (fun n=>part P n∈ B) (q*p) s X)).card:ℝ) ≤
      δ*(H*(probability P B-Real.exp (-4*L)-τ)^2)) :
    let β:=probability P B
    let ξ:=Real.exp (-4*L)
    let W:=fun v=> ∑ k∈ range X,P75.hinge 0
      (rowCredit F w (fun p=>classSites (fun n=>part P n∈ B) (q*p) v X) k)
    W 0≤(β+ξ+τ)/((1-δ)*(β-ξ-τ))*W s:=by
  apply profile_credit F _ w q s X H U (probability P B) (Real.exp (-4*L)) τ δ
    hq.pos hH (probability_bounds P B (fun p pm=>(pp p pm).1))
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩ fee room hδ length_eq cap long
    (fun p pm=>(prime p pm).1) size tiny
  · intro p pm n hn
    have rough (r) (rm:r∈ P): ¬r∣ q*p:=by
      intro hit
      obtain dq | dp:=(pp r rm).1.dvd_mul.mp hit
      · exact outq (((Nat.prime_dvd_prime_iff_eq (pp r rm).1 hq).mp dq) ▸ rm)
      · exact (prime p pm).2 (((Nat.prime_dvd_prime_iff_eq (pp r rm).1 (prime p pm).1).mp dp) ▸ rm)
    rw [rough_invariance P _ _ (Nat.mul_pos hq.pos (prime p pm).1.pos).ne' hn.ne' rough]
  · intro p pm v vm
    exact ioc P Y _ _ L large hy pp (intervals p pm v vm) B
  · exact sparse
end
end P74.P20
end
section
namespace P74.P21
open Finset
theorem retained_mass (H sites:Finset ℕ) (hits:ℕ→Finset ℕ) (scale:ℝ)
    (B:ℕ) (inside: ∀ h∈ H,hits h⊆ sites)
    (many: ∀ h∈ H,scale / h≤(hits h).card)
    (few: ∀ x∈ sites,(H.filter (fun h=>x∈ hits h)).card≤ B) :
    scale * (∑ h∈ H,(1:ℝ)/h)≤ sites.card * (B:ℝ):=by
  calc
    _≤ ∑ h∈ H,((hits h).card:ℝ):=by
      rw [mul_sum]
      exact sum_le_sum fun h hh=>by simpa [div_eq_mul_inv] using many h hh
    _= ∑ h∈ H, ∑ x∈ sites,if x∈ hits h then (1:ℝ) else 0:=by
      apply sum_congr rfl
      intro h hh
      have eqs:sites.filter (fun x=>x∈ hits h)=hits h:=by
        ext x
        simp only [mem_filter]
        exact ⟨And.right,fun hx=>⟨inside h hh hx,hx⟩⟩
      rw [←sum_filter,eqs]
      simp
    _= ∑ x∈ sites, ∑ h∈ H,if x∈ hits h then (1:ℝ) else 0:=sum_comm
    _≤ ∑ _x∈ sites,(B:ℝ):=by
      apply sum_le_sum
      intro x hx
      simpa [←sum_filter] using (show ((H.filter (fun h=>x∈ hits h)).card:ℝ)≤ B by exact_mod_cast few x hx)
    _=_:=by simp
noncomputable def mass (H:Finset ℕ) (j:ℕ):ℝ :=
  ∑ h∈ H,if j∣ h then (j:ℝ)/h else 0
noncomputable def loss (H:Finset ℕ) (e:ℕ) (u:ℝ):ℝ :=
  ∑ h∈ H,if mass H (e.gcd h) < u then (e.gcd h:ℝ)/h else 0
theorem loss_le (H:Finset ℕ) {e:ℕ} (he:e ≠ 0) {u:ℝ} (hu:0≤ u) :
    loss H e u≤ e.divisors.card * u:=by
  let w:=fun j h:ℕ=>if mass H j < u∧j∣ h then (j:ℝ)/h else 0
  calc
    loss H e u≤ ∑ h∈ H, ∑ j∈ e.divisors,w j h:=by
      apply sum_le_sum
      intro h _
      by_cases small:mass H (e.gcd h) < u
      · simp only [small,if_true]
        have hm:=Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left e h,he⟩
        have hs:=single_le_sum (f:=fun j=>w j h)
          (fun j _=>by dsimp [w]; split <;> positivity) hm
        simpa only [w,small,Nat.gcd_dvd_right,true_and,if_true,and_self] using hs
      · simp only [small,if_false]
        exact sum_nonneg fun j _=>by dsimp [w]; split <;> positivity
    _= ∑ j∈ e.divisors, ∑ h∈ H,w j h:=sum_comm
    _≤ ∑ _j∈ e.divisors,u:=by
      apply sum_le_sum
      intro j _
      by_cases hj:mass H j < u
      · simp only [w,hj,true_and]; exact hj.le
      · simpa [w,hj] using hu
    _=_:=by simp
theorem weighted_step (H E:Finset ℕ) (hp: ∀ h∈ H,0 < h)
    (ep: ∀ e∈ E,0 < e) (K:ℕ) (hk: ∀ h∈ H,h.divisors.card≤ K)
    {t u:ℝ} (hu:0≤ u) :
    t * (∑ e∈ E,if t≤ mass H e then loss H e u / e else 0)
      ≤ K^2 * u * (∑ h∈ H,(1:ℝ)/h):=by
  let f:=fun e h:ℕ=>if e∣ h then loss H e u / h else 0
  have nonneg (e:ℕ):0≤ loss H e u:=by
    unfold loss
    exact sum_nonneg fun h _=>by split <;> positivity
  calc
    _≤ ∑ e∈ E, ∑ h∈ H,f e h:=by
      rw [mul_sum]
      apply sum_le_sum
      intro e he
      by_cases heavy:t≤ mass H e
      · simp only [heavy,if_true]
        calc
          _≤ mass H e * (loss H e u / e):=mul_le_mul_of_nonneg_right heavy (div_nonneg (nonneg e) (by positivity))
          _=_:=by
            unfold mass
            rw [sum_mul]
            apply sum_congr rfl
            intro h hh
            by_cases hd:e∣ h
            · simp [f,hd]; field_simp [Nat.ne_of_gt (ep e he),Nat.ne_of_gt (hp h hh)]
            · simp [f,hd]
      · simp only [heavy,if_false,mul_zero]
        apply sum_nonneg
        intro h _
        dsimp [f]
        split
        · exact div_nonneg (nonneg e) (by positivity)
        · exact le_rfl
    _= ∑ h∈ H, ∑ e∈ E,f e h:=sum_comm
    _≤ ∑ h∈ H,(K:ℝ)^2 * u * (1/h):=by
      apply sum_le_sum
      intro h hh
      have pos:=hp h hh
      let D:=E.filter (fun e=>e∣ h)
      have sub:D⊆ h.divisors:=fun e he=>Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2,pos.ne'⟩
      have hc:D.card≤ K:=(card_le_card sub).trans (hk h hh)
      calc
        _= ∑ e∈ D,loss H e u / h:=by simp [D,f,sum_filter]
        _≤ ∑ _e∈ D,(K:ℝ)*u/h:=by
          apply sum_le_sum
          intro e he
          have hd:=(mem_filter.mp he).2
          have small:e.divisors⊆ h.divisors:=fun d hm =>
            Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hm).1 hd,pos.ne'⟩
          have bound:(e.divisors.card:ℝ)≤ K:=by exact_mod_cast (card_le_card small).trans (hk h hh)
          exact div_le_div_of_nonneg_right ((loss_le H (ep e (mem_filter.mp he).1).ne' hu).trans
            (mul_le_mul_of_nonneg_right bound hu)) (by positivity)
        _≤_:=by
          simp only [sum_const,nsmul_eq_mul]
          calc
            _≤(K:ℝ)*(K*u/h):=mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
            _=_:=by ring
    _=_:=(mul_sum ..).symm
theorem core_mass (H G:Finset ℕ) (hp: ∀ h∈ H,0 < h) (gp: ∀ g∈ G,0 < g)
    (K:ℕ) (hk: ∀ h∈ H,h.divisors.card≤ K) (t:ℝ)
    (heavy: ∀ g∈ G,t≤ mass H g) :
    t * (∑ g∈ G,(1:ℝ)/g)≤ K * (∑ h∈ H,(1:ℝ)/h):=by
  calc
    _≤ ∑ g∈ G,mass H g * (1/g):=by
      rw [mul_sum]
      exact sum_le_sum fun g hg=>mul_le_mul_of_nonneg_right (heavy g hg) (by positivity)
    _= ∑ g∈ G, ∑ h∈ H,if g∣ h then (1:ℝ)/h else 0:=by
      apply sum_congr rfl
      intro g hg
      rw [mass,sum_mul]
      apply sum_congr rfl
      intro h _
      by_cases hd:g∣ h <;> simp [hd,(gp g hg).ne',div_eq_mul_inv,mul_comm]
    _= ∑ h∈ H, ∑ g∈ G,if g∣ h then (1:ℝ)/h else 0:=sum_comm
    _≤_:=by
      rw [mul_sum]
      apply sum_le_sum
      intro h hh
      rw [←sum_filter]
      simp only [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have sub:G.filter (fun g=>g∣ h)⊆ h.divisors :=
        fun g hg=>Nat.mem_divisors.mpr ⟨(mem_filter.mp hg).2,(hp h hh).ne'⟩
      exact_mod_cast (card_le_card sub).trans (hk h hh)
private theorem card_union_real {ι:Type*} (F:Finset ι) (A:ι→Finset ℕ) :
    ((F.biUnion A).card:ℝ)≤ ∑ i∈ F,((A i).card:ℝ):=by
  exact_mod_cast (card_biUnion_le (s:=F) (t:=A))
noncomputable def bad (X:ℕ) (H E:Finset ℕ) (t u:ℝ):Finset ℕ:=by
  classical
  exact E.biUnion fun e=>H.biUnion fun h =>
    if t≤ mass H e∧mass H (e.gcd h) < u then
      (range X).filter (fun k=>e.lcm h∣ k+1) else ∅
theorem bad_count (X:ℕ) (H E:Finset ℕ) (hp: ∀ h∈ H,0 < h)
    (ep: ∀ e∈ E,0 < e) (K:ℕ) (hk: ∀ h∈ H,h.divisors.card≤ K)
    {t u:ℝ} (ht:0 < t) (hu:0≤ u) :
    t * (bad X H E t u).card≤ X * (K^2 * u * (∑ h∈ H,(1:ℝ)/h)):=by
  classical
  let A:=fun (e h:ℕ)=>if t≤ mass H e∧mass H (e.gcd h) < u then
    (range X).filter (fun k=>e.lcm h∣ k+1) else ∅
  have upper:((bad X H E t u).card:ℝ) ≤
      X * ∑ e∈ E,if t≤ mass H e then loss H e u / e else 0:=by
    calc
      _≤ ∑ e∈ E,((H.biUnion (A e)).card:ℝ):=card_union_real E _
      _≤ ∑ e∈ E, ∑ h∈ H,((A e h).card:ℝ):=sum_le_sum fun e _=>card_union_real H _
      _≤_:=by
        rw [mul_sum]
        apply sum_le_sum
        intro e he
        by_cases heavy:t≤ mass H e
        · simp only [heavy,if_true,loss,sum_div,mul_sum]
          apply sum_le_sum
          intro h hh
          by_cases small:mass H (e.gcd h) < u
          · simp only [A,heavy,small,and_self,if_true,Nat.card_multiples]
            apply Nat.cast_div_le.trans
            have heh:(e.lcm h:ℝ) ≠ 0:=by exact_mod_cast (Nat.lcm_pos (ep e he) (hp h hh)).ne'
            have idn:(e.gcd h:ℝ) * (e.lcm h:ℝ)=(e:ℝ)*h:=by exact_mod_cast Nat.gcd_mul_lcm e h
            apply le_of_eq
            field_simp [heh,(ep e he).ne',(hp h hh).ne']
            nlinarith only [congrArg (fun r:ℝ=>X*r) idn]
          · simp [A,small]
        · simp [A,heavy]
  calc
    _≤ t * (X * ∑ e∈ E,if t≤ mass H e then loss H e u / e else 0) :=
      mul_le_mul_of_nonneg_left upper ht.le
    _=X * (t * ∑ e∈ E,if t≤ mass H e then loss H e u / e else 0):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (weighted_step H E hp ep K hk hu) (by positivity)
theorem good_step {X k e h:ℕ} {H:Finset ℕ} {t u:ℝ}
    (hk:k < X) (he:e∣ k+1) (hh:h∣ k+1) (member:h∈ H)
    (heavy:t≤ mass H e) (good:k ∉ bad X H (Icc 1 X) t u) :
    u≤ mass H (e.gcd h):=by
  classical
  by_contra! small
  apply good
  have hE:e∈ Icc 1 X:=mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos he (by omega),
    (Nat.le_of_dvd (by omega) he).trans (by omega)⟩
  refine mem_biUnion.mpr ⟨e,hE,mem_biUnion.mpr ⟨h,member,?_⟩⟩
  simp only [heavy,small,and_self,if_true,mem_filter,mem_range]
  exact ⟨hk,Nat.lcm_dvd he hh⟩
theorem chain_mass {X k J:ℕ} {H:Finset ℕ} (T:ℕ→ℝ)
    (hk:k < X) (good: ∀ i < J,k ∉ bad X H (Icc 1 X) (T i) (T (i+1)))
    (e:ℕ→ℕ) (h:ℕ→ℕ) (start:T 0≤ mass H (e 0))
    (div0:e 0∣ k+1)
    (step: ∀ i < J,h i∈ H∧h i∣ k+1∧e (i+1)=(e i).gcd (h i)) :
    ∀ i≤ J,T i≤ mass H (e i)∧e i∣ k+1:=by
  intro i
  induction i with
  | zero=>exact fun _=>⟨start,div0⟩
  | succ i ih =>
    intro hi
    obtain ⟨large,div⟩:=ih (by omega)
    obtain ⟨hm,dh,eq⟩:=step i (by omega)
    rw [eq]
    exact ⟨good_step hk div dh hm large (good i (by omega)),
      dvd_trans (Nat.gcd_dvd_left ..) div⟩
theorem geometric_count (X J:ℕ) (H:Finset ℕ) (hp: ∀ h∈ H,0 < h)
    (K:ℕ) (hk: ∀ h∈ H,h.divisors.card≤ K) (r:ℝ) (hr:0 < r) :
    (((range J).biUnion fun i=>bad X H (Icc 1 X) (r^i) (r^(i+1))).card:ℝ) ≤
    J * (X * (K^2 * r * (∑ h∈ H,(1:ℝ)/h))):=by
  apply (card_union_real (range J) _).trans
  calc
    _≤ ∑ _i∈ range J,(X:ℝ) * (K^2*r*(∑ h∈ H,(1:ℝ)/h)):=by
      apply sum_le_sum
      intro i _
      have ep (e:ℕ) (he:e∈ Icc 1 X):0 < e:=(mem_Icc.mp he).1
      have hb:=bad_count X H (Icc 1 X) hp ep K hk (pow_pos hr i) (pow_nonneg hr.le (i+1))
      apply le_of_mul_le_mul_left (a:=r^i) _ (pow_pos hr i)
      exact hb.trans_eq (by rw [pow_succ]; ring)
    _=_:=by simp
theorem witness_mass {H:Finset ℕ} {h:ℕ} (hh:h∈ H) (hp:0 < h) :
    1≤ mass H h:=by
  have hs:=single_le_sum (f:=fun n:ℕ=>if h∣ n then (h:ℝ)/n else 0)
    (fun n _=>by split <;> positivity) hh
  simpa [mass,hp.ne'] using hs
end P74.P21
end
section
namespace P74.P22
open Finset P21 P10
theorem group_light (F:Finset ℕ) (w:ℕ→ℝ) (J:ℕ) (hJ:0 < J)
    (B ε:ℝ) (hB:0 < B) (nonneg: ∀ i∈ F,0≤ w i)
    (light: ∀ i∈ F,w i < B-ε) (total: ∑ i∈ F,w i≤ J*ε) :
    ∃ color:ℕ→Fin J, ∀ j, ∑ i∈ F.filter (fun i=>color i=j),w i < B:=by
  induction F using Finset.induction_on with
  | empty=>exact ⟨fun _=>⟨0,hJ⟩,by simpa using fun _=>hB⟩
  | @insert a S ha ih =>
    have sub:=subset_insert a S
    have wa:=nonneg a (mem_insert_self ..)
    rw [sum_insert ha] at total
    obtain ⟨c,bounded⟩:=ih (fun i hi=>nonneg i (sub hi)) (fun i hi=>light i (sub hi)) (by linarith)
    have choose: ∃ j:Fin J, ∑ i∈ S.filter (fun i=>c i=j),w i≤ε:=by
      by_contra! all
      have hne:(univ:Finset (Fin J)).Nonempty:=⟨⟨0,hJ⟩,mem_univ _⟩
      have h:=sum_lt_sum_of_nonempty hne (fun j _=>all j)
      rw [sum_fiberwise_of_maps_to (fun i _=>mem_univ (c i))] at h
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
      linarith
    obtain ⟨j,hj⟩:=choose
    let d:=fun i=>if i=a then j else c i
    refine ⟨d,?_⟩
    intro l
    have same:S.filter (fun i=>d i=l)=S.filter (fun i=>c i=l):=by
      apply filter_congr
      intro i hi
      simp [d,show i ≠ a from fun h=>ha (h ▸ hi)]
    rw [filter_insert,same]
    by_cases eq:j=l
    · subst l
      have fresh:a ∉ S.filter (fun i=>c i=j):=fun h=>ha (mem_filter.mp h).1
      simp only [d,if_pos rfl,ite_true,sum_insert fresh]
      linarith [light a (mem_insert_self ..)]
    · simp [d,eq,bounded l]
def atomProd (F:Finset ℕ) (pow:ℕ→ℕ):= ∏ p∈ F,pow p
theorem inter_gcd {F A B:Finset ℕ} {pow:ℕ→ℕ}
    (distinct: ∀ p∈ F, ∀ q∈ F,p ≠ q→(pow p).Coprime (pow q))
    (ha:A⊆ F) (hb:B⊆ F) :
    atomProd (A ∩ B) pow=(atomProd A pow).gcd (atomProd B pow):=by
  have cop:(atomProd (A \ B) pow).Coprime (atomProd (B \ A) pow):=by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact distinct p (ha (mem_sdiff.mp hp).1) q (hb (mem_sdiff.mp hq).1)
      (fun h=>(mem_sdiff.mp hp).2 (h ▸ (mem_sdiff.mp hq).1))
  unfold atomProd
  rw [←prod_inter_mul_prod_sdiff A B pow,←prod_inter_mul_prod_sdiff B A pow,inter_comm B A,Nat.gcd_mul_left]
  change _=_ * (atomProd (A \ B) pow).gcd (atomProd (B \ A) pow)
  rw [cop.gcd_eq_one,mul_one]
theorem controlling_core (F H:Finset ℕ) (pow:ℕ→ℕ) (w:ℕ→ℝ)
    (X k J:ℕ) (T:ℕ→ℝ) (D ε:ℝ) (hJ:0 < J) (hk:k < X)
    (div:atomProd F pow∣ k+1)
    (distinct: ∀ p∈ F, ∀ q∈ F,p ≠ q→(pow p).Coprime (pow q))
    (nonneg: ∀ p∈ F,0≤ w p) (limit: ∑ p∈ F,w p≤ J*ε)
    (excess:D < ∑ p∈ F,w p)
    (admissible: ∀ A⊆ F,D < ∑ p∈ A,w p→atomProd A pow∈ H)
    (start:T 0≤1) (finish:(∑ h∈ H,(1:ℝ)/h) < T J)
    (good: ∀ i < J,k ∉ bad X H (Icc 1 X) (T i) (T (i+1))) :
    let C:=F.filter (fun p=>(∑ x∈ F,w x)-D-ε≤ w p)
    C.Nonempty∧T J≤ mass H (atomProd C pow)∧atomProd C pow∣ k+1:=by
  classical
  let B:=(∑ p∈ F,w p)-D
  let low:=F.filter (fun p=>w p < B-ε)
  have sub:low⊆ F:=filter_subset ..
  have cost: ∑ p∈ low,w p≤ J*ε :=
    (sum_le_sum_of_subset_of_nonneg sub (fun p hp _=>nonneg p hp)).trans limit
  obtain ⟨c,loads⟩:=group_light low w J hJ B ε (sub_pos.mpr excess)
    (fun p hp=>nonneg p (sub hp)) (fun p hp=>(mem_filter.mp hp).2) cost
  let bin:=fun i:ℕ=>low.filter (fun p=>(c p).val=i)
  let keep:=fun i:ℕ=>F.filter (fun p=>p ∉ low ∨ i≤(c p).val)
  let witness:=fun i:ℕ=>F \ bin i
  have startSet:keep 0=F:=by simp [keep]
  have nextSet (i:ℕ):keep (i+1)=keep i ∩ witness i:=by
    ext p
    simp only [keep,witness,bin,mem_inter,mem_sdiff,mem_filter]
    by_cases hp:p∈ F <;> by_cases h:p∈ low <;> (simp [hp,h] <;> omega)
  have witnesses (i:ℕ) (hi:i < J):atomProd (witness i) pow∈ H:=by
    have bs:bin i⊆ F:=(filter_subset ..).trans sub
    have load:=loads ⟨i,hi⟩
    have eqs:bin i=low.filter (fun p=>c p=⟨i,hi⟩):=by
      apply filter_congr
      intro p _
      exact ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
    rw [←eqs] at load
    apply admissible _ sdiff_subset
    have rem:=sum_sdiff (f:=w) bs
    change D < ∑ p∈ F \ bin i,w p
    dsimp [B] at load
    linarith
  have step (i:ℕ) (hi:i < J) :
      atomProd (witness i) pow∈ H∧atomProd (witness i) pow∣ k+1 ∧
      atomProd (keep (i+1)) pow=(atomProd (keep i) pow).gcd (atomProd (witness i) pow):=by
    refine ⟨witnesses i hi,dvd_trans (prod_dvd_prod_of_subset _ _ pow sdiff_subset) div,?_⟩
    rw [nextSet]
    exact inter_gcd distinct (filter_subset ..) sdiff_subset
  have c0:T 0≤ mass H (atomProd (keep 0) pow):=by
    rw [startSet]
    exact start.trans (witness_mass (admissible F Subset.rfl excess) (Nat.pos_of_dvd_of_pos div (by omega)))
  have final:=chain_mass T hk good (fun i=>atomProd (keep i) pow) (fun i=>atomProd (witness i) pow)
    c0 (startSet ▸ div) step J le_rfl
  let C:=F.filter (fun p=>(∑ x∈ F,w x)-D-ε≤ w p)
  have endSet:keep J=C:=by
    ext p
    simp only [keep,C,low,mem_filter]
    have lt:=(c p).isLt
    dsimp [B]
    grind
  change C.Nonempty∧_∧_
  rw [endSet] at final
  refine ⟨?_,final⟩
  by_contra! empty
  have zero:C= ∅ := empty
  have large:=final.1
  rw [zero] at large
  exact finish.not_ge (by simpa [atomProd,mass] using large)
def full (n p:ℕ):=p ^ n.factorization p
noncomputable def atomPrice (z:ℕ→ℝ) (n p:ℕ):=min 1 (z p * n.factorization p)
theorem prod_exponents (A:Finset ℕ) (n p:ℕ) (prime: ∀ t∈ A,Nat.Prime t) :
    (atomProd A (full n)).factorization p=if p∈ A then n.factorization p else 0:=by
  unfold atomProd full
  rw [Nat.factorization_prod_apply (fun a ha=>pow_ne_zero _ (prime a ha).ne_zero)]
  calc
    _= ∑ a∈ A,if a=p then n.factorization p else 0:=by
      apply sum_congr rfl
      intro a ha
      rw [(prime a ha).factorization_pow]
      by_cases h:a=p <;> simp [h]
    _=_:=by simp
theorem prod_price (P A:Finset ℕ) (z:ℕ→ℝ) (n:ℕ)
    (sub:A⊆ P) (prime: ∀ t∈ A,Nat.Prime t) :
    clipped P z (atomProd A (full n))= ∑ p∈ A,atomPrice z n p:=by
  unfold clipped
  calc
    _= ∑ p∈ P,if p∈ A then atomPrice z n p else 0:=by
      apply sum_congr rfl
      intro p _
      rw [prod_exponents A n p prime]
      by_cases h:p∈ A <;> simp [h,atomPrice]
    _=_:=by
      rw [←sum_filter]
      have eqs:P.filter (fun p=>p∈ A)=A:=by
        ext p; exact mem_filter.trans ⟨And.right,fun h=>⟨sub h,h⟩⟩
      rw [eqs]
noncomputable def witnesses (P:Finset ℕ) (z:ℕ→ℝ) (X:ℕ) (complex:ℕ→Prop):Finset ℕ:=by
  classical
  exact (Icc 1 X).filter (fun h=>complex h∧1 < clipped P z h∧ ∀ p:ℕ,h*full h p≤ X)
theorem full_product_dvd {n:ℕ} (hn:n ≠ 0) {A:Finset ℕ} (ha:A⊆ n.primeFactors) :
    atomProd A (full n)∣ n:=by
  have hd:=prod_dvd_prod_of_subset _ _ (full n) ha
  simpa only [atomProd,full,←Nat.prod_primeFactors_pow_factorization hn] using hd
theorem admissible_product (P F A:Finset ℕ) (z:ℕ→ℝ) (X k q:ℕ)
    (complex:ℕ→Prop) (regular: ∀ h,h∣ k+1→complex h)
    (hk:k < X) (inF:A⊆ F) (inP:F⊆ P) (prime: ∀ p∈ F,Nat.Prime p)
    (pivot:Nat.Prime q) (apart:q ∉ F) (bases:F⊆(k+1).primeFactors)
    (order: ∀ p∈ F,full (k+1) p≤ full (k+1) q)
    (price:1 < ∑ p∈ A,atomPrice z (k+1) p) :
    atomProd A (full (k+1))∈ witnesses P z X complex:=by
  classical
  let n:=k+1
  have hn:n ≠ 0:=by dsimp [n]; omega
  have divA:atomProd A (full n)∣ n:=full_product_dvd hn (Subset.trans inF bases)
  have divQ:full n q∣ n:=(pivot.pow_dvd_iff_le_factorization hn).mpr le_rfl
  have cop:(atomProd A (full n)).Coprime (full n q):=by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact Nat.coprime_pow_primes _ _ (prime p (inF hp)) pivot (fun h=>apart (h ▸ inF hp))
  have both:=Nat.le_of_dvd hn.bot_lt (cop.mul_dvd_of_dvd_of_dvd divA divQ)
  have nx:n≤ X:=by dsimp [n]; omega
  have small:=(Nat.le_of_dvd hn.bot_lt divA).trans nx
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos divA hn.bot_lt,small⟩,
    regular _ divA,?_,?_⟩
  · rwa [prod_price _ _ _ _ (Subset.trans inF inP) (fun p hp=>prime p (inF hp))]
  · intro p
    change atomProd A (full n) * p^(atomProd A (full n)).factorization p≤ X
    rw [prod_exponents A n p (fun t ht=>prime t (inF ht))]
    by_cases hp:p∈ A
    · simp only [hp,if_true]
      exact (Nat.mul_le_mul_left _ (order p (inF hp))).trans (both.trans nx)
    · simpa [hp] using small
noncomputable def corePool (H:Finset ℕ) (X:ℕ) (t:ℝ) :=
  (Icc 1 X).filter (fun g=>t≤ mass H g)
theorem selected_core (P F:Finset ℕ) (z:ℕ→ℝ) (X k q J:ℕ) (ε:ℝ)
    (T:ℕ→ℝ) (complex:ℕ→Prop) (regular: ∀ h,h∣ k+1→complex h)
    (hk:k < X) (inP:F⊆ P) (bases:F⊆(k+1).primeFactors)
    (pivot:Nat.Prime q) (apart:q ∉ F)
    (order: ∀ p∈ F,full (k+1) p≤ full (k+1) q)
    (hz: ∀ p∈ P,0≤ z p) (hJ:0 < J)
    (limit: ∑ p∈ F,atomPrice z (k+1) p≤ J*ε)
    (excess:1 < ∑ p∈ F,atomPrice z (k+1) p)
    (start:T 0≤1) (finish:(∑ h∈ witnesses P z X complex,(1:ℝ)/h) < T J)
    (good: ∀ i < J,k ∉ bad X (witnesses P z X complex) (Icc 1 X) (T i) (T (i+1))) :
    ∃ C⊆ F,C.Nonempty ∧
      atomProd C (full (k+1))∈ corePool (witnesses P z X complex) X (T J) ∧
      (full (k+1) q)*(atomProd C (full (k+1)))∣ k+1 ∧
      (full (k+1) q).Coprime (atomProd C (full (k+1))) ∧
      ∀ p∈ C,(∑ x∈ F,atomPrice z (k+1) x)-1-ε≤ atomPrice z (k+1) p:=by
  let n:=k+1
  have hn:n ≠ 0:=by dsimp [n]; omega
  have prime (p) (hp:p∈ F):=Nat.prime_of_mem_primeFactors (bases hp)
  have distinct (p:ℕ) (hp:p∈ F) (r:ℕ) (hr:r∈ F) (ne:p ≠ r) :
      (full n p).Coprime (full n r):=Nat.coprime_pow_primes _ _ (prime p hp) (prime r hr) ne
  let C:=F.filter (fun p=>(∑ x∈ F,atomPrice z n x)-1-ε≤ atomPrice z n p)
  have sub:C⊆ F:=filter_subset ..
  obtain ⟨ne,heavy,div⟩:=controlling_core F (witnesses P z X complex) (full n) (atomPrice z n)
    X k J T 1 ε hJ hk (full_product_dvd hn bases) distinct
    (fun p hp=>le_min (by norm_num) (mul_nonneg (hz p (inP hp)) (Nat.cast_nonneg _))) limit excess
    (fun A ha price=>admissible_product P F A z X k q complex regular hk ha inP prime pivot apart bases order price)
    start finish good
  change atomProd C (full n)∣ n at div
  have hcop:(full n q).Coprime (atomProd C (full n)):=by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact Nat.coprime_pow_primes _ _ pivot (prime p (sub hp)) (fun h=>apart (h ▸ sub hp))
  refine ⟨C,sub,ne,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos div hn.bot_lt,
    (Nat.le_of_dvd hn.bot_lt div).trans (by dsimp [n]; omega)⟩,heavy⟩,
    hcop.mul_dvd_of_dvd_of_dvd ((pivot.pow_dvd_iff_le_factorization hn).mpr le_rfl) div,hcop,?_⟩
  exact fun p hp=>(mem_filter.mp hp).2
theorem first_crossing (S:Finset ℕ) (w:ℕ→ℝ) (t:ℝ) (ht:0≤ t)
    (cap: ∀ p∈ S,w p≤1) (crossed:t < ∑ p∈ S,w p) :
    ∃ A⊆ S,t < ∑ p∈ A,w p∧ ∑ p∈ A,w p≤ t+1:=by
  induction S using Finset.induction_on with
  | empty=>simp at crossed; linarith
  | @insert p S hp ih =>
    by_cases earlier:t < ∑ r∈ S,w r
    · obtain ⟨A,sub,lo,hi⟩:=ih (fun x hx=>cap x (mem_insert_of_mem hx)) earlier
      exact ⟨A,Subset.trans sub (subset_insert ..),lo,hi⟩
    · refine ⟨insert p S,Subset.rfl,crossed,?_⟩
      rw [sum_insert hp]
      linarith [cap p (mem_insert_self ..),le_of_not_gt earlier]
theorem price_on_bases (P:Finset ℕ) (z:ℕ→ℝ) (n:ℕ) :
    clipped P z n= ∑ p∈ P ∩ n.primeFactors,atomPrice z n p:=by
  symm
  apply sum_subset inter_subset_left
  intro p hp h
  have absent:p ∉ n.primeFactors:=fun hm=>h (mem_inter.mpr ⟨hp,hm⟩)
  have exp0:n.factorization p=0:=Finsupp.notMem_support_iff.mp absent
  simp [atomPrice,exp0]
theorem source_price_bound (P:Finset ℕ) (z:ℕ→ℝ) (X k J:ℕ) (ε:ℝ)
    (T:ℕ→ℝ) (complex:ℕ→Prop) (regular: ∀ h,h∣ k+1→complex h)
    (hk:k < X) (hz: ∀ p∈ P,0≤ z p) (hJ:0 < J) (hε:0≤ε) (small:ε≤1)
    (budget:5≤ J*ε) (start:T 0≤1)
    (finish:(∑ h∈ witnesses P z X complex,(1:ℝ)/h) < T J)
    (good: ∀ i < J,k ∉ bad X (witnesses P z X complex) (Icc 1 X) (T i) (T (i+1))) :
    clipped P z (k+1)≤3+ε:=by
  classical
  let n:=k+1
  let S:=P ∩ n.primeFactors
  let w:=atomPrice z n
  by_contra! high
  rw [price_on_bases] at high
  obtain ⟨A,sub,above,below⟩:=first_crossing S w (3+ε) (by linarith)
    (fun p _=>min_le_left ..) high
  have ne:A.Nonempty:=by
    by_contra! hempty
    rw [hempty,sum_empty] at above
    linarith
  obtain ⟨q,hq,maximal⟩:=A.exists_max_image (full n) ne
  let F:=A.erase q
  have finA:F⊆ A:=erase_subset ..
  have pin:F⊆ P:=fun _ h=>(mem_inter.mp (sub (finA h))).1
  have bases:F⊆ n.primeFactors:=fun _ h=>(mem_inter.mp (sub (finA h))).2
  have hs:=sum_erase_add A w hq
  change (∑ p∈ F,w p) + w q= ∑ p∈ A,w p at hs
  have qcap:w q≤1:=min_le_left ..
  have qpos:0≤ w q:=le_min (by norm_num) (mul_nonneg (hz q (mem_inter.mp (sub hq)).1) (Nat.cast_nonneg _))
  have lim: ∑ p∈ F,w p≤ J*ε:=by linarith
  have exc:1 < ∑ p∈ F,w p:=by linarith
  obtain ⟨C,_,cn,_,_,_,pay⟩:=selected_core P F z X k q J ε T complex regular hk pin bases
    (Nat.prime_of_mem_primeFactors (mem_inter.mp (sub hq)).2) (by simp [F])
    (fun p hp=>maximal p (finA hp)) hz hJ lim exc start finish good
  obtain ⟨p,hp⟩:=cn
  have low:=pay p hp
  change (∑ t∈ F,w t)-1-ε≤ w p at low
  have pcap:w p≤1:=min_le_left ..
  linarith
theorem full_injective {n:ℕ} : Set.InjOn (full n) (n.primeFactors:Set ℕ):=by
  intro p hp r hr eq
  have pp:=Nat.prime_of_mem_primeFactors hp
  have pr:=Nat.prime_of_mem_primeFactors hr
  have hn:=(Nat.mem_primeFactors.mp hp).2.2
  have hpos:=(pp.dvd_iff_one_le_factorization hn).mp (Nat.mem_primeFactors.mp hp).2.1
  by_contra ne
  have e:=congrArg (fun m:ℕ=>m.factorization p) eq
  simp only [full,pp.factorization_pow,pr.factorization_pow,Finsupp.single_apply] at e
  simp [Ne.symm ne] at e
  omega
theorem source_alternative (P:Finset ℕ) (z:ℕ→ℝ) (X k J:ℕ) (ε:ℝ)
    (T:ℕ→ℝ) (complex:ℕ→Prop) (regular: ∀ h,h∣ k+1→complex h)
    (hk:k < X) (hz: ∀ p∈ P,0≤ z p) (hJ:0 < J) (hε:0≤ε) (small:ε≤1)
    (budget:5≤ J*ε) (start:T 0≤1)
    (finish:(∑ h∈ witnesses P z X complex,(1:ℝ)/h) < T J)
    (good: ∀ i < J,k ∉ bad X (witnesses P z X complex) (Icc 1 X) (T i) (T (i+1)))
    (excess:2+2*ε < clipped P z (k+1)) :
    let n:=k+1
    ∃ q∈ P ∩ n.primeFactors, ∃ g∈ corePool (witnesses P z X complex) X (T J),
      (full n q)*g∣ n∧(full n q).Coprime g∧ε < atomPrice z n q ∧
      ¬(full n q)*q∣ n ∧
      ∃ p∈ P ∩ n.primeFactors,p ≠ q∧full n p < full n q∧ε < atomPrice z n p ∧
        clipped P z n - 2 - ε≤ atomPrice z n p + atomPrice z n q - 1 ∧
        (full n q * full n p * full n p≤ X ∨ (g=full n p∧X < full n q*g*g)):=by
  classical
  let n:=k+1
  let S:=P ∩ n.primeFactors
  let w:=atomPrice z n
  have total:clipped P z n= ∑ p∈ S,w p:=price_on_bases P z n
  have ne:S.Nonempty:=by
    by_contra! hempty
    rw [hempty,sum_empty] at total
    change 2+2*ε < clipped P z n at excess
    linarith
  obtain ⟨q,hq,maximal⟩:=S.exists_max_image (full n) ne
  let F:=S.erase q
  have pin:F⊆ P:=fun _ hp=>(mem_inter.mp (mem_erase.mp hp).2).1
  have bases:F⊆ n.primeFactors:=fun _ hp=>(mem_inter.mp (mem_erase.mp hp).2).2
  have hs:=sum_erase_add S w hq
  change (∑ p∈ F,w p)+w q=_ at hs
  have pc (p):w p≤1:=min_le_left ..
  have qpos:0≤ w q:=le_min (by norm_num) (mul_nonneg (hz q (mem_inter.mp hq).1) (Nat.cast_nonneg _))
  have bound:=source_price_bound P z X k J ε T complex regular hk hz hJ hε small budget start finish good
  change clipped P z n≤_ at bound
  change 2+2*ε < clipped P z n at excess
  have limit: ∑ p∈ F,w p≤ J*ε:=by linarith
  have exc:1 < ∑ p∈ F,w p:=by linarith [pc q]
  have qprime:=Nat.prime_of_mem_primeFactors (mem_inter.mp hq).2
  obtain ⟨C,sub,cn,heavy,div,cop,pay⟩:=selected_core P F z X k q J ε T complex regular hk pin bases
    qprime (by simp [F]) (fun p hp=>maximal p (mem_erase.mp hp).2)
    hz hJ limit exc start finish good
  let g:=atomProd C (full n)
  have price (p:ℕ) (hp:p∈ C):clipped P z n - 2 - ε≤ w p+w q-1:=by
    have h:=pay p hp
    change (∑ x∈ F,w x)-1-ε≤ w p at h
    linarith
  have hn:n ≠ 0:=by dsimp [n]; omega
  have exactQ: ¬full n q*q∣ n:=by simpa [full,←pow_succ] using Nat.pow_succ_factorization_not_dvd hn qprime
  obtain ⟨r,hr⟩:=cn
  refine ⟨q,hq,g,heavy,div,cop,?_,exactQ,?_⟩
  · change ε < w q; linarith [price r hr,pc r]
  have finishPair (p:ℕ) (hp:p∈ C):p ≠ q∧full n p < full n q∧ε < w p ∧
      clipped P z n - 2 - ε≤ w p + w q - 1:=by
    have h:=mem_erase.mp (sub hp)
    have neq:=h.1
    have hpow:full n p ≠ full n q:=fun he=>neq
      (full_injective (bases (sub hp)) (mem_inter.mp hq).2 he)
    exact ⟨neq,lt_of_le_of_ne (maximal p h.2) hpow,by linarith [price p hp,pc q],price p hp⟩
  by_cases has: ∃ p∈ C,full n q * full n p * full n p≤ X
  · obtain ⟨p,hp,hfit⟩:=has
    obtain ⟨a,b,c,d⟩:=finishPair p hp
    exact ⟨p,(mem_erase.mp (sub hp)).2,a,b,c,d,Or.inl hfit⟩
  · push Not at has
    let A:=C.image (full n)
    have whole:g= ∏ i∈ A,i:=by
      dsimp [A,g,atomProd]
      rw [prod_image]
      intro a ha b hb he
      exact full_injective (bases (sub ha)) (bases (sub hb)) he
    have gp:0 < g:=prod_pos fun p hp=>pow_pos (Nat.prime_of_mem_primeFactors (bases (sub hp))).pos _
    have fit:=(Nat.le_of_dvd hn.bot_lt div).trans (show n≤ X by dsimp [n]; omega)
    obtain ⟨i,hi,eq⟩:=singleton_core A (full n q) X g ⟨full n r,mem_image.mpr ⟨r,hr,rfl⟩⟩ whole fit gp (by
      intro i hi
      obtain ⟨p,hp,rfl⟩:=mem_image.mp hi
      exact has p hp)
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hi
    obtain ⟨a,b,c,d⟩:=finishPair p hp
    exact ⟨p,(mem_erase.mp (sub hp)).2,a,b,c,d,Or.inr ⟨eq,by rw [eq]; exact has p hp⟩⟩
noncomputable def exceptions (H:Finset ℕ) (X J:ℕ) (r:ℝ) :=
  (range J).biUnion fun i=>bad X H (Icc 1 X) (r^i) (r^(i+1))
theorem outside_steps {H:Finset ℕ} {X J k:ℕ} {r:ℝ} (hk:k ∉ exceptions H X J r) :
    ∀ i < J,k ∉ bad X H (Icc 1 X) (r^i) (r^(i+1)) :=
  fun i hi hm=>hk (mem_biUnion.mpr ⟨i,mem_range.mpr hi,hm⟩)
theorem family_bounds (P:Finset ℕ) (z:ℕ→ℝ) (X J K:ℕ) (r:ℝ)
    (hr:0 < r) (complex:ℕ→Prop) (hK: ∀ h,complex h→h.divisors.card≤ K) :
    let H:=witnesses P z X complex
    let G:=corePool H X (r^J)
    let Z:=exceptions H X J r
    r^J * P2.reciprocal G≤ K * P2.reciprocal H ∧
      (Z.card:ℝ)≤ J*(X*(K^2*r*P2.reciprocal H)):=by
  classical
  let H:=witnesses P z X complex
  have pos (h:ℕ) (hh:h∈ H):0 < h:=(mem_Icc.mp (mem_filter.mp hh).1).1
  have cap (h:ℕ) (hh:h∈ H):=hK h (mem_filter.mp hh).2.1
  exact ⟨core_mass H _ pos (fun g hg=>(mem_Icc.mp (mem_filter.mp hg).1).1)
    K cap _ (fun g hg=>(mem_filter.mp hg).2),geometric_count X J H pos K cap r hr⟩
end P74.P22
end
section
namespace P74.P23
open Finset P22 P10 P2
theorem profile_count (A P:Finset ℕ) (N:ℕ) (one:1 ∉ P)
    (pos: ∀ h∈ A,h ≠ 0) (support: ∀ h∈ A,h.primeFactors⊆ P)
    (length: ∀ h∈ A,h.primeFactorsList.length≤ N) :
    A.card≤(P.card+N).choose N:=by
  let S:=insert 1 P
  let dec:=fun v:Sym S N=>(v.val.map (fun p:S=>p.val)).prod
  have sub:A⊆ univ.image dec:=by
    intro h hh
    let xs:=h.primeFactorsList ++ List.replicate (N-h.primeFactorsList.length) 1
    have mem (p) (hp:p∈ xs):p∈ S:=by
      rcases List.mem_append.mp hp with hm | hm
      · exact mem_insert_of_mem (support h hh (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hm))
      · exact mem_insert.mpr (Or.inl (List.eq_of_mem_replicate hm))
    let ys:List S:=xs.attach.map (fun p=>⟨p.val,mem p.val p.property⟩)
    have llen:xs.length=N:=by
      simp only [xs,List.length_append,List.length_replicate]
      have:=length h hh
      omega
    have mlen:(ys:Multiset S).card=N:=by simpa [ys] using llen
    refine mem_image.mpr ⟨⟨ys,mlen⟩,mem_univ _,?_⟩
    change ((ys:Multiset S).map (fun p:S=>p.val)).prod=h
    have yy:ys.map (fun p:S=>p.val)=xs:=by simp [ys,Function.comp_def]
    change (ys.map (fun p:S=>p.val)).prod=h
    rw [yy]
    simp [xs,Nat.prod_primeFactorsList (pos h hh)]
  calc
    A.card≤(univ.image dec).card:=card_le_card sub
    _≤ univ.card:=card_image_le
    _=_:=by
      rw [card_univ,Sym.card_sym_eq_choose]
      simp [S,one,Nat.add_right_comm]
def multiples (s X d:ℕ):=(range X).filter (fun k=>d∣ s+k+1)
def tested (P:Finset ℕ) (X h:ℕ):=P.filter (fun p=>h*p≤ X)
def hitBases (P:Finset ℕ) (s X h k:ℕ) :=
  (tested P X h).filter (fun p=>p∣ s+k+1)
def retained (P:Finset ℕ) (s X h K:ℕ) :=
  (multiples s X h).filter (fun k=>(hitBases P s X h k).card≤ K)
theorem multiples_bounds (s X d:ℕ) (hd:0 < d) (small:d≤ X) :
    (X:ℝ)/d/2≤(multiples s X d).card∧((multiples s X d).card:ℝ)≤(X:ℝ)/d+1:=by
  rw [show ((multiples s X d).card:ℝ)=P0.block (mult d) s X from mult_count d s X]
  have shift:=(mult_shift d s X).1
  change _ - P0.block (fun x=>if d∣ x then 1 else 0) 0 X≥0 at shift
  rw [P0.initial_block] at shift
  have one:(1:ℝ)≤((X/d:ℕ):ℝ):=by exact_mod_cast Nat.div_pos small hd
  have bounds:=abs_le.mp (mult_mean d s X hd)
  constructor <;> linarith
theorem rank_moment (P:Finset ℕ) (s X h:ℕ) (hp: ∀ p∈ P,Nat.Prime p)
    (hh:0 < h) (small:h≤ X) :
    ∑ k∈ multiples s X h,((hitBases P s X h k).card:ℝ) ≤
      ((X:ℝ)/h) * (2*h.primeFactors.card + reciprocal P + 1):=by
  let F:=tested P X h
  let M:=multiples s X h
  let L:ℝ:=(X:ℝ)/h
  have pos:0≤ L:=by dsimp [L]; positivity
  have one:1≤ L:=(one_le_div (by exact_mod_cast hh)).mpr (by exact_mod_cast small)
  let count:=fun p=>(M.filter (fun k=>p∣ s+k+1)).card
  have rewriteSum:(∑ k∈ M,((hitBases P s X h k).card:ℝ))= ∑ p∈ F,(count p:ℝ):=by
    simp only [hitBases,count,←Finset.sum_boole,F]
    rw [sum_comm]
  have sub:F⊆ P:=filter_subset ..
  have fc:(F.card:ℝ)≤ L:=by
    have sub':F⊆ Icc 1 (X/h):=by
      intro p hm
      exact mem_Icc.mpr ⟨(hp p (sub hm)).pos,(Nat.le_div_iff_mul_le hh).mpr
        (by simpa [mul_comm] using (mem_filter.mp hm).2)⟩
    apply le_trans _ (Nat.cast_div_le (α:=ℝ))
    exact_mod_cast (by simpa using card_le_card sub':F.card≤ X/h)
  have divides:F.filter (fun p=>p∣ h)⊆ h.primeFactors:=fun p hmem =>
    Nat.mem_primeFactors.mpr ⟨hp p (sub (mem_filter.mp hmem).1),(mem_filter.mp hmem).2,hh.ne'⟩
  have each (p:ℕ) (hm:p∈ F) :
      (count p:ℝ)≤(if p∣ h then 2*L else 0) + L*(1/p)+1:=by
    by_cases div:p∣ h
    · have n:=(Nat.cast_le (α:=ℝ)).mpr ((M.card_filter_le (fun k=>p∣ s+k+1)))
      have hi:=(multiples_bounds s X h hh small).2
      change (count p:ℝ)≤(M.card:ℝ) at n
      change (M.card:ℝ)≤ L + 1 at hi
      simp only [div,if_true]
      linarith [mul_nonneg pos (by positivity:(0:ℝ)≤1/p)]
    · have cp:=((hp p (sub hm)).coprime_iff_not_dvd.mpr div).symm
      have st:M.filter (fun k=>p∣ s+k+1)⊆ multiples s X (h*p):=by
        intro k hk
        obtain ⟨km,dp⟩:=mem_filter.mp hk
        obtain ⟨kr,dh⟩:=mem_filter.mp km
        exact mem_filter.mpr ⟨kr,cp.mul_dvd_of_dvd_of_dvd dh dp⟩
      have c:=(Nat.cast_le (α:=ℝ)).mpr (card_le_card st)
      change (count p:ℝ)≤(((range X).filter (fun k=>h*p∣ s+k+1)).card:ℝ) at c
      rw [mult_count] at c
      have b:=(abs_le.mp (mult_mean (h*p) s X (Nat.mul_pos hh (hp p (sub hm)).pos))).2
      have he:(X:ℝ)/(h*p:ℕ)=L*(1/p):=by simp [L,div_eq_mul_inv,mul_assoc,mul_comm]
      simp only [div,if_false,zero_add]
      rw [he] at b
      linarith
  change (∑ k∈ M,_)≤_
  rw [rewriteSum]
  apply (sum_le_sum each).trans
  simp only [sum_add_distrib,←sum_filter,←mul_sum,sum_const,nsmul_eq_mul,mul_one]
  have dc:(((F.filter (fun p=>p∣ h)).card):ℝ)≤ h.primeFactors.card:=by exact_mod_cast card_le_card divides
  have reci:reciprocal F≤ reciprocal P:=sum_le_sum_of_subset_of_nonneg sub (fun p _ _=>by positivity)
  change 2*(_ * L) + L*reciprocal F + _≤ L*_
  linarith [mul_le_mul_of_nonneg_right dc pos,mul_le_mul_of_nonneg_left reci pos]
theorem retained_count (P:Finset ℕ) (s X h K:ℕ) (hp: ∀ p∈ P,Nat.Prime p)
    (hh:0 < h) (small:h≤ X)
    (cut:4*(2*(h.primeFactors.card:ℝ)+reciprocal P+1)≤ K) :
    (X:ℝ)/h/4≤(retained P s X h K).card:=by
  let M:=multiples s X h
  let G:=retained P s X h K
  have subset:G⊆ M:=filter_subset ..
  have split:=card_sdiff_add_card_eq_card subset
  have lo:=(multiples_bounds s X h hh small).1
  change _≤(M.card:ℝ) at lo
  have reci:0≤ reciprocal P:=sum_nonneg (fun _ _=>by positivity)
  have pos:(0:ℝ) < K:=by linarith [Nat.cast_nonneg (α:=ℝ) h.primeFactors.card]
  have bad:((M \ G).card:ℝ) * K ≤
      ∑ k∈ M,((hitBases P s X h k).card:ℝ):=by
    calc
      _= ∑ _k∈ M \ G,(K:ℝ):=by simp
      _≤ ∑ k∈ M \ G,((hitBases P s X h k).card:ℝ):=by
        apply sum_le_sum
        intro k hk
        have hm:=mem_sdiff.mp hk
        have exc: ¬ (hitBases P s X h k).card≤ K:=fun hyp=>hm.2 (mem_filter.mpr ⟨hm.1,hyp⟩)
        exact_mod_cast (le_of_lt (lt_of_not_ge exc))
      _≤_:=sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _=>Nat.cast_nonneg _)
  have cap:=bad.trans (rank_moment P s X h hp hh small)
  have upper:((M \ G).card:ℝ)≤(X:ℝ)/h/4:=by
    apply le_of_mul_le_mul_right (a:=(K:ℝ)) _ pos
    linarith [mul_le_mul_of_nonneg_left cut (by positivity:(0:ℝ)≤ X/h)]
  have eqn:((M \ G).card:ℝ) + G.card=M.card:=by exact_mod_cast split
  change _≤(G.card:ℝ)
  linarith
theorem retained_multiplicity (P H:Finset ℕ) (s X k K N:ℕ)
    (hp: ∀ p∈ P,Nat.Prime p) (pos: ∀ h∈ H,0 < h)
    (supp: ∀ h∈ H,h.primeFactors⊆ tested P X h)
    (length: ∀ h∈ H,h.primeFactorsList.length≤ N) :
    (H.filter (fun h=>k∈ retained P s X h K)).card≤(K+N).choose N:=by
  let A:=H.filter (fun h=>k∈ retained P s X h K)
  by_cases ne:A.Nonempty
  · obtain ⟨a,ha,least⟩:=A.exists_min_image id ne
    let B:=hitBases P s X a k
    have cardB:B.card≤ K:=(mem_filter.mp (mem_filter.mp ha).2).2
    have one:1 ∉ B:=fun hm=>Nat.not_prime_one (hp 1 (mem_filter.mp (mem_filter.mp hm).1).1)
    have supports (h:ℕ) (hh:h∈ A):h.primeFactors⊆ B:=by
      intro p hpf
      obtain ⟨inh,good⟩:=mem_filter.mp hh
      have ht:=mem_filter.mp (supp h inh hpf)
      have ha_le:a≤ h:=least h hh
      have divh:=(mem_filter.mp (mem_filter.mp good).1).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht.1,(Nat.mul_le_mul_right p ha_le).trans ht.2⟩,
        dvd_trans (Nat.mem_primeFactors.mp hpf).2.1 divh⟩
    exact (profile_count A B N one (fun h hh=>(pos h (mem_filter.mp hh).1).ne') supports
      (fun h hh=>length h (mem_filter.mp hh).1)).trans (Nat.choose_le_choose _ (by omega))
  · change A.card≤_
    simp [not_nonempty_iff_eq_empty.mp ne]
def complexity (R N h:ℕ):=h.primeFactors.card≤ R∧h.primeFactorsList.length≤ N
theorem hereditary {R N h n:ℕ} (fit:complexity R N n) (div:h∣ n) (hn:n ≠ 0) :
    complexity R N h:=⟨(card_le_card (Nat.primeFactors_mono div hn)).trans fit.1,
      (Nat.primeFactorsList_sublist_of_dvd div hn).length_le.trans fit.2⟩
theorem divisor_count {R N h:ℕ} (fit:complexity R N h) :
    h.divisors.card≤(R+N).choose N:=by
  by_cases zero:h=0
  · simp [zero]
  · apply (profile_count h.divisors h.primeFactors N
      (fun hm=>Nat.not_prime_one (Nat.prime_of_mem_primeFactors hm))
      (fun d hd=>(Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero zero)).ne')
      (fun d hd=>Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 zero)
      (fun d hd=>(hereditary fit (Nat.mem_divisors.mp hd).1 zero).2)).trans
    exact Nat.choose_le_choose _ (Nat.add_le_add_right fit.1 N)
def primesTo (X:ℕ):=(Icc 1 X).filter Nat.Prime
theorem witness_mass_bound (P:Finset ℕ) (z:ℕ→ℝ) (s X R N K:ℕ)
    (hz: ∀ p∈ P,0≤ z p) (cut:4*(2*(R:ℝ)+reciprocal (primesTo X)+1)≤ K) :
    (X:ℝ)/4 * reciprocal (witnesses P z X (complexity R N)) ≤
      (saturated P z s X).card * (((K+N).choose N):ℝ):=by
  classical
  let H:=witnesses P z X (complexity R N)
  let L:=primesTo X
  have info {h:ℕ} (hh:h∈ H):(1≤ h∧h≤ X) ∧
      complexity R N h∧1 < clipped P z h∧ ∀ p:ℕ,h*full h p≤ X :=
    ⟨mem_Icc.mp (mem_filter.mp hh).1,(mem_filter.mp hh).2⟩
  have prime (p:ℕ) (hp:p∈ L):Nat.Prime p:=(mem_filter.mp hp).2
  apply P21.retained_mass H (saturated P z s X) (fun h=>retained L s X h K) _ _
  · intro h hh k hk
    obtain ⟨rangeK,div⟩:=mem_filter.mp (mem_filter.mp hk).1
    have v:=(Nat.factorization_le_iff_dvd (Nat.ne_of_gt (info hh).1.1) (by omega:s+k+1 ≠ 0)).mpr div
    refine mem_filter.mpr ⟨rangeK,(info hh).2.2.1.trans_le ?_⟩
    apply sum_le_sum
    intro p hp
    exact (min_le_right ..).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast v p) (hz p hp))
  · intro h hh
    have small:(h.primeFactors.card:ℝ)≤ R:=by exact_mod_cast (info hh).2.1.1
    have count:=retained_count L s X h K prime (info hh).1.1 (info hh).1.2 (by
      change 4*(2*(h.primeFactors.card:ℝ)+reciprocal (primesTo X)+1)≤ K; linarith)
    simpa only [div_div,mul_comm (4:ℝ)] using count
  · intro k _
    apply retained_multiplicity L H s X k K N prime (fun h hh=>(info hh).1.1) _ (fun h hh=>(info hh).2.1.2)
    intro h hh p hp
    obtain ⟨pr,dp,hpos⟩:=Nat.mem_primeFactors.mp hp
    have psmall:=(Nat.le_of_dvd hpos.bot_lt dp).trans (info hh).1.2
    have one:=(pr.dvd_iff_one_le_factorization hpos).mp dp
    have ple:p≤ full h p:=by
      change p≤ p^h.factorization p
      simpa using Nat.pow_le_pow_right pr.pos one
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,psmall⟩,pr⟩,
      (Nat.mul_le_mul_left h ple).trans ((info hh).2.2.2 p)⟩
theorem actual_families (P:Finset ℕ) (z:ℕ→ℝ) (s X R N K J:ℕ) (r:ℝ) (hr:0 < r)
    (hz: ∀ p∈ P,0≤ z p) (cut:4*(2*(R:ℝ)+reciprocal (primesTo X)+1)≤ K) :
    let H:=witnesses P z X (complexity R N)
    let S:=((saturated P z s X).card:ℝ)
    let A:=(((R+N).choose N):ℝ)
    let B:=(((K+N).choose N):ℝ)
    X*r^J*reciprocal (corePool H X (r^J))≤4*A*B*S ∧
      ((exceptions H X J r).card:ℝ)≤4*J*A^2*r*B*S:=by
  let H:=witnesses P z X (complexity R N)
  let A:ℝ:=(R+N).choose N
  let B:ℝ:=(K+N).choose N
  let S:ℝ:=(saturated P z s X).card
  have m:=witness_mass_bound P z s X R N K hz cut
  change X/4 * reciprocal H≤ S*B at m
  have fam:=family_bounds P z X J ((R+N).choose N) r hr (complexity R N) (fun _ hh=>divisor_count hh)
  obtain ⟨mass,count⟩:=fam
  change r^J * reciprocal (corePool H X (r^J))≤ A*reciprocal H at mass
  change ((exceptions H X J r).card:ℝ)≤ J*(X*(A^2*r*reciprocal H)) at count
  change X*r^J*reciprocal (corePool H X (r^J))≤4*A*B*S ∧
    ((exceptions H X J r).card:ℝ)≤4*J*A^2*r*B*S
  have a:0≤ A:=Nat.cast_nonneg _
  constructor
  · linarith only [mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg X),mul_le_mul_of_nonneg_left m a]
  · linarith only [count,mul_le_mul_of_nonneg_left m (by positivity:0≤(J:ℝ)*A^2*r)]
end P74.P23
end
section
namespace P74.P24
open Finset P23 P2
theorem mono {n m:ℕ} (h:n≤ m):primesTo n⊆ primesTo m:=by
  intro p hp
  obtain ⟨range,prime⟩:=mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp range).1,(mem_Icc.mp range).2.trans h⟩,prime⟩
theorem dyadic_step (j:ℕ) (hj:0 < j) :
    reciprocal (primesTo (2^(j+1)))≤ reciprocal (primesTo (2^j)) + 4/j:=by
  let U:ℕ:=2^j
  let A:=primesTo (2^(j+1)) \ primesTo U
  have logU:Real.log U=j*Real.log 2:=by simp [U,Real.log_pow]
  have l2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have posU:(0:ℝ) < U:=by dsimp [U]; positivity
  have scale:0 < (U:ℝ)*Real.log 2:=mul_pos posU l2
  have theta:(U:ℝ)*Real.log 2 * (j:ℝ)*reciprocal A≤ Real.log 4 * (2^(j+1):ℕ):=by
    calc
      _= ∑ p∈ A,(U:ℝ)*Real.log 2*j*(1/p):=mul_sum ..
      _≤ ∑ p∈ A,Real.log p:=by
        apply sum_le_sum
        intro p hp
        obtain ⟨u,notlow⟩:=mem_sdiff.mp hp
        have pr:=(mem_filter.mp u).2
        have gt:U < p:=lt_of_not_ge (fun h=>notlow (mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,h⟩,pr⟩))
        have gt':(U:ℝ)≤ p:=by exact_mod_cast gt.le
        have a:=Real.log_le_log posU gt'
        rw [logU] at a
        rw [←div_eq_mul_one_div,div_le_iff₀ (by exact_mod_cast pr.pos)]
        have lu:0≤ Real.log (p:ℝ):=Real.log_nonneg (by exact_mod_cast pr.one_le)
        linarith only [mul_le_mul_of_nonneg_left a posU.le,mul_le_mul_of_nonneg_right gt' lu]
      _≤ ∑ p∈ Nat.primesLE (2^(j+1)),Real.log p:=by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          have up:=mem_filter.mp (mem_sdiff.mp hp).1
          exact Nat.mem_primesLE.mpr ⟨(mem_Icc.mp up.1).2,up.2⟩
        · intro p hp _
          exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
      _≤_:=by
        rw [←Chebyshev.theta_eq_sum_primesLE_log]
        exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have four:Real.log 4=2*Real.log 2:=by simpa only [show (2:ℝ)^2=4 by norm_num,Nat.cast_ofNat] using Real.log_pow (2:ℝ) 2
  rw [four,pow_succ,Nat.cast_mul,Nat.cast_ofNat] at theta
  change _≤2*Real.log 2*((U:ℝ)*2) at theta
  have shell:reciprocal A≤4/j:=by
    apply (le_div_iff₀ (by exact_mod_cast hj)).mpr
    apply le_of_mul_le_mul_left (a:=(U:ℝ)*Real.log 2) _ scale
    linarith only [theta]
  have sub:primesTo U⊆ primesTo (2^(j+1)):=mono (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))
  have split:=sum_sdiff (f:=fun p:ℕ=>(1:ℝ)/p) sub
  change reciprocal A + reciprocal (primesTo U)=_ at split
  change _≤ reciprocal (primesTo U) + _
  unfold reciprocal at *
  linarith
theorem power_bound (j:ℕ) :
    reciprocal (primesTo (2^(j+1)))≤1+4*(harmonic j:ℝ):=by
  induction j with
  | zero =>
    have f:primesTo 2= {2} := by decide
    norm_num [f,reciprocal,harmonic]
  | succ j ih =>
    have step:=dyadic_step (j+1) (by omega)
    have add:(harmonic (j+1):ℝ)=(harmonic j:ℝ) + 1/(j+1):=by
      simp [harmonic,sum_range_succ]
    rw [add]
    linarith only [ih,step,show 4*((1:ℝ)/(j+1))=4/((j+1:ℕ):ℝ) by push_cast; ring]
theorem prime_reciprocal (X:ℕ) (hx:2≤ X) :
    reciprocal (primesTo X)≤5 + 4*Real.log (Real.log X/Real.log 2):=by
  let j:=Nat.log 2 X
  have jpos:0 < j:=Nat.log_pos_iff.mpr ⟨hx,by decide⟩
  have cover:X≤2^(j+1):=(Nat.lt_pow_succ_log_self (by decide) X).le
  have sub:reciprocal (primesTo X)≤ reciprocal (primesTo (2^(j+1))) :=
    sum_le_sum_of_subset_of_nonneg (mono cover) (fun _ _ _=>by positivity)
  have hj:(2:ℝ)^j≤ X:=by exact_mod_cast Nat.pow_log_le_self 2 (by omega:X ≠ 0)
  have m:=Real.log_le_log (by positivity) hj
  rw [Real.log_pow] at m
  have lr:=Real.log_le_log (by exact_mod_cast jpos) ((le_div_iff₀ (Real.log_pos (by norm_num:(1:ℝ)<2))).mpr m)
  linarith [power_bound j,harmonic_le_one_add_log j]
end P74.P24
end
section
namespace P74.P25
open Finset P20 P8 P19 P23 P24
open P2 P21
noncomputable section
theorem shell (F:Finset ℕ) (a b:ℕ) (ap:0<a)
    (pool: ∀ p∈ F,Nat.Prime p∧2^a<p∧p≤2^(a+b)) :
    reciprocal F≤4*b/a:=by
  have est (j:ℕ):reciprocal (primesTo (2^(a+j)))≤ reciprocal (primesTo (2^a)) + 4*j/a:=by
    induction j with
    | zero=>simp
    | succ j ih =>
      have one:=dyadic_step (a+j) (by omega)
      have step:(4:ℝ)/(a+j:ℕ)≤4/a:=div_le_div_of_nonneg_left (by norm_num)
        (by exact_mod_cast ap) (by exact_mod_cast (show a≤ a+j by omega))
      push_cast at one step ⊢
      rw [←Nat.add_assoc,mul_add,add_div]
      linarith
  let U:=primesTo (2^(a+b))
  let V:=primesTo (2^a)
  have sub:V⊆ U:=mono (Nat.pow_le_pow_right (by decide) (by omega:a≤ a+b))
  have inc:F⊆ U \ V:=by
    intro p pm
    obtain ⟨pr,lo,hi⟩:=pool p pm
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,hi⟩,pr⟩,
      fun h=>lo.not_ge (mem_Icc.mp (mem_filter.mp h).1).2⟩
  have sumle:reciprocal F≤ reciprocal (U \ V):=sum_le_sum_of_subset_of_nonneg inc (fun _ _ _=>by positivity)
  have eqn:=sum_sdiff (f:=fun p:ℕ=>(1:ℝ)/p) sub
  change reciprocal (U \ V)+reciprocal V=reciprocal U at eqn
  have e:=est b
  change reciprocal U≤ reciprocal V + _ at e
  linarith only [e,eqn,sumle]
theorem class_count (P:Finset ℕ) (Y s X d D:ℕ) (L:ℝ)
    (large:100≤ L) (hy:2≤ Y) (pp: ∀ p∈ P,Nat.Prime p∧p≤ Y)
    (hd:0<d) (rough: ∀ p∈ P, ¬p∣ d)
    (dp:0<D) (long:100*L*Real.log Y≤ Real.log D) (fit:d*D≤ X)
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (err:Real.exp (-4*L)≤ probability P B/2) :
    let C:=fun n=>part P n∈ B
    let β:=probability P B
    β*((X:ℝ)/d)/4≤(classSites C d s X).card ∧
      ((classSites C d s X).card:ℝ)≤3*β*((X:ℝ)/d):=by
  let C:=fun n=>part P n∈ B
  let I:=Ioc (s/d) ((s+X)/d)
  let β:=probability P B
  have df:d≤ X:=by nlinarith only [fit,Nat.mul_le_mul_left d dp]
  have enough:D≤(s+X)/d-s/d:=by
    have h:s/d+X/d≤(s+X)/d:=Nat.div_add_div_le_add_div
    have raw:=(Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using fit:D*d≤ X)
    omega
  have lg:100*L*Real.log Y≤ Real.log (((s+X)/d-s/d:ℕ):ℝ):=long.trans (Real.log_le_log (by exact_mod_cast dp) (by exact_mod_cast enough))
  have count:=quotient_count C d s X hd (fun n hn=>by
    dsimp [C]; rw [rough_invariance P d n hd.ne' hn.ne' rough])
  have full:=quotient_count (fun _=>True) d s X hd (fun _ _=>Iff.rfl)
  have ic:(multiples s X d).card=I.card:=by simpa [classSites,multiples,I] using full
  obtain ⟨low,high⟩:=multiples_bounds s X d hd df
  rw [ic] at low high
  have unit:1≤(X:ℝ)/d:=(one_le_div (by exact_mod_cast hd)).mpr (by exact_mod_cast df)
  have model:=abs_le.mp (ioc P Y (s/d) ((s+X)/d) L large hy pp lg B)
  change _≤((I.filter C).card:ℝ)-β*I.card∧_≤_ at model
  change β*((X:ℝ)/d)/4≤_∧_≤3*β*((X:ℝ)/d)
  rw [count]
  have bn:=(probability_bounds P B (fun p pm=>(pp p pm).1)).1
  change 0≤β at bn
  change _≤β/2 at err
  have loss:=mul_le_mul_of_nonneg_right err (Nat.cast_nonneg (α:=ℝ) I.card)
  change _≤((I.filter C).card:ℝ)∧((I.filter C).card:ℝ)≤_
  constructor <;> nlinarith only [model.1,model.2,loss,mul_le_mul_of_nonneg_left low bn,
    mul_le_mul_of_nonneg_left high bn,mul_le_mul_of_nonneg_left unit bn]
theorem moment (Q:Finset ℕ) (C:ℕ→Prop) [DecidablePred C]
    (s X h a b:ℕ) (β:ℝ) (bn:0≤β) (hh:0<h) (ap:0<a)
    (prime: ∀ p∈ Q,Nat.Prime p) (top:X/h≤2^(a+b))
    (thin:(4:ℝ)*b/a≤β)
    (base:((classSites C h s X).card:ℝ)≤3*β*((X:ℝ)/h))
    (low: ∀ p∈ tested Q X h, ¬p∣ h→p≤2^a →
      ((classSites C (h*p) s X).card:ℝ)≤3*β*((X:ℝ)/(h*p:ℕ))) :
    ∑ k∈ classSites C h s X,((hitBases Q s X h k).card:ℝ) ≤
      β*((X:ℝ)/h)*(3*h.primeFactors.card + 3*reciprocal Q + 2):=by
  let F:=tested Q X h
  let V:=F.filter (fun p=>2^a<p)
  let A:=classSites C h s X
  let H:=(X:ℝ)/h
  let count:=fun p=>(A.filter (fun k=>p∣ s+k+1)).card
  have nn:0≤ H:=by dsimp [H]; positivity
  have fp (p) (pm:p∈ F):=prime p (mem_filter.mp pm).1
  have sz (p) (pm:p∈ F):p≤ X/h:=(Nat.le_div_iff_mul_le hh).mpr (by
    simpa [Nat.mul_comm] using (mem_filter.mp pm).2)
  have sh:=(shell V a b ap (fun p pm=>⟨fp p (mem_filter.mp pm).1,
    (mem_filter.mp pm).2,(sz p (mem_filter.mp pm).1).trans top⟩)).trans thin
  have ident:(∑ k∈ A,((hitBases Q s X h k).card:ℝ))= ∑ p∈ F,(count p:ℝ):=by
    simp only [hitBases,count,←sum_boole,F]; rw [sum_comm]
  have one (p) (pm:p∈ F):(count p:ℝ) ≤
      (if p∣ h then 3*β*H else 0) + 3*β*H*(1/p) +
      (if 2^a<p then 2*H*(1/p) else 0):=by
    have non:0≤3*β*H*(1/(p:ℝ)):=by positivity
    have extra:0≤(if 2^a<p then 2*H*(1/(p:ℝ)) else 0):=by split <;> positivity
    by_cases div:p∣ h
    · have le:(count p:ℝ)≤ A.card:=by exact_mod_cast card_filter_le ..
      change (A.card:ℝ)≤3*β*H at base
      simp only [if_pos div]; linarith only [le,base,non,extra]
    · have sub:A.filter (fun k=>p∣ s+k+1)⊆ classSites C (h*p) s X:=by
        intro k hk
        obtain ⟨ak,dp⟩:=mem_filter.mp hk
        obtain ⟨idx,dh,c⟩:=mem_filter.mp ak
        exact mem_filter.mpr ⟨idx,((fp p pm).coprime_iff_not_dvd.mpr div).symm.mul_dvd_of_dvd_of_dvd dh dp,c⟩
      have le:(count p:ℝ)≤(classSites C (h*p) s X).card:=by exact_mod_cast card_le_card sub
      have idn:(X:ℝ)/(h*p:ℕ)=H*(1/p):=by simp [H,div_eq_mul_inv,mul_assoc,mul_comm]
      simp only [if_neg div,zero_add]
      by_cases small:p≤2^a
      · have bd:=low p pm div small
        rw [idn] at bd
        simp only [if_neg (not_lt_of_ge small),add_zero]
        linarith only [le,bd]
      · simp only [if_pos (lt_of_not_ge small)]
        have inc:classSites C (h*p) s X⊆ multiples s X (h*p) :=
          fun k km=>mem_filter.mpr ⟨(mem_filter.mp km).1,(mem_filter.mp km).2.1⟩
        have le':((classSites C (h*p) s X).card:ℝ)≤(multiples s X (h*p)).card:=by exact_mod_cast card_le_card inc
        have fit:=(mem_filter.mp pm).2
        have pos:=Nat.mul_pos hh (fp p pm).pos
        have hi:=(multiples_bounds s X (h*p) pos fit).2
        have unit:1≤(X:ℝ)/(h*p:ℕ):=(one_le_div (by exact_mod_cast pos)).mpr (by exact_mod_cast fit)
        rw [idn] at hi unit
        linarith only [le,le',hi,unit,non]
  have all:=sum_le_sum one
  rw [←ident] at all
  simp only [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,←mul_sum] at all
  have dc:((F.filter (fun p=>p∣ h)).card:ℝ)≤ h.primeFactors.card:=by
    exact_mod_cast card_le_card (fun p pm=>Nat.mem_primeFactors.mpr
      ⟨fp p (mem_filter.mp pm).1,(mem_filter.mp pm).2,hh.ne'⟩)
  have reci:reciprocal F≤ reciprocal Q:=sum_le_sum_of_subset_of_nonneg
    (filter_subset ..) (fun _ _ _=>by positivity)
  change _≤_*(3*β*H)+3*β*H*reciprocal F + 2*H*reciprocal V at all
  change _≤β*H*_
  nlinarith only [all,mul_le_mul_of_nonneg_right dc (show 0≤3*β*H by positivity),
    mul_le_mul_of_nonneg_left reci (show 0≤3*β*H by positivity),mul_le_mul_of_nonneg_left sh nn]
private theorem retain (Q:Finset ℕ) (C:ℕ→Prop) [DecidablePred C]
    (s X h K:ℕ) (β H A:ℝ) (bn:0≤β) (hn:0≤ H) (kp:0<K)
    (low:β*H/4≤(classSites C h s X).card)
    (sum_bd: ∑ k∈ classSites C h s X,((hitBases Q s X h k).card:ℝ)≤β*H*A)
    (cut:8*A≤ K) :
    β*H/8≤((classSites C h s X).filter (fun k=>(hitBases Q s X h k).card≤ K)).card:=by
  let M:=classSites C h s X
  let G:=M.filter (fun k=>(hitBases Q s X h k).card≤ K)
  have sub:G⊆ M:=filter_subset ..
  have count:((M \ G).card:ℝ)+G.card=M.card:=by exact_mod_cast card_sdiff_add_card_eq_card sub
  have bad:((M \ G).card:ℝ)*K≤ ∑ k∈ M,((hitBases Q s X h k).card:ℝ):=by
    calc
      _= ∑ _k∈ M \ G,(K:ℝ):=by simp
      _≤ ∑ k∈ M \ G,((hitBases Q s X h k).card:ℝ):=by
        apply sum_le_sum; intro k km
        obtain ⟨inside,no⟩:=mem_sdiff.mp km
        have ne: ¬(hitBases Q s X h k).card≤ K:=fun h=>no (mem_filter.mpr ⟨inside,h⟩)
        exact_mod_cast (by omega:K≤(hitBases Q s X h k).card)
      _≤_:=sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _=>Nat.cast_nonneg _)
  have cap:((M \ G).card:ℝ)≤β*H/8:=by
    apply le_of_mul_le_mul_right (a:=(K:ℝ)) _ (by exact_mod_cast kp)
    nlinarith only [bad.trans sum_bd,mul_le_mul_of_nonneg_left cut (mul_nonneg bn hn)]
  change β*H/8≤(G.card:ℝ)
  change β*H/4≤(M.card:ℝ) at low
  linarith only [low,count,cap]
theorem family (P Q F sites:Finset ℕ) (Y s X D b R N K:ℕ) (a:ℕ→ℕ)
    (L:ℝ) (large:100≤ L) (hy:2≤ Y) (pp: ∀ p∈ P,Nat.Prime p∧p≤ Y)
    (qp: ∀ p∈ Q,Nat.Prime p∧p∉P)
    (dp:0<D) (long:100*L*Real.log Y≤ Real.log D)
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (err:Real.exp (-4*L)≤ probability P B/2)
    (pos: ∀ h∈ F,0<h) (supp: ∀ h∈ F,h.primeFactors⊆ tested Q X h)
    (bases: ∀ h∈ F,h.primeFactors.card≤ R)
    (degree: ∀ h∈ F,h.primeFactorsList.length≤ N)
    (wide: ∀ h∈ F,h*2^(a h)*D≤ X)
    (top: ∀ h∈ F,X/h≤2^(a h+b))
    (apos: ∀ h∈ F,0<a h) (thin: ∀ h∈ F,(4:ℝ)*b/(a h)≤ probability P B)
    (cut:8*(3*(R:ℝ)+3*reciprocal Q+2)≤ K)
    (forced: ∀ h∈ F,classSites (fun n=>part P n∈ B) h s X⊆ sites) :
    (probability P B*X/8)*reciprocal F≤ sites.card*(((K+N).choose N):ℝ):=by
  let β:=probability P B
  let C:=fun n=>part P n∈ B
  let G:=fun h=>(classSites C h s X).filter (fun k=>(hitBases Q s X h k).card≤ K)
  have bn:0≤β:=(probability_bounds P B (fun p pm=>(pp p pm).1)).1
  have reci:0≤ reciprocal Q:=sum_nonneg (fun _ _=>by positivity)
  have kp:0<K:=by by_contra! z; simp [show K=0 by omega] at cut; linarith [Nat.cast_nonneg (α:=ℝ) R]
  apply retained_mass F sites G _ _ (fun h hm=>Subset.trans (filter_subset ..) (forced h hm))
  · intro h hm
    have hh:=pos h hm
    have rough (p) (pm:p∈ P): ¬p∣ h:=fun dv =>
      (qp p (mem_filter.mp (supp h hm (Nat.mem_primeFactors.mpr ⟨(pp p pm).1,dv,hh.ne'⟩))).1).2 pm
    have pow1:1≤2^(a h):=Nat.one_le_pow _ _ (by decide)
    have fit:h*D≤ X:=(show h*D≤ h*2^(a h)*D by
      exact Nat.mul_le_mul_right D (by simpa using Nat.mul_le_mul_left h pow1)).trans (wide h hm)
    obtain ⟨bl,bu⟩:=class_count P Y s X h D L large hy pp hh rough dp long fit B err
    have mo:=moment Q C s X h (a h) b β bn hh (apos h hm) (fun p pm=>(qp p pm).1)
      (top h hm) (thin h hm) bu (by
        intro p pm _ le
        have pq:=qp p (mem_filter.mp pm).1
        have rp (r) (rm:r∈ P): ¬r∣ h*p:=fun dv=>by
          obtain dh | dp:=(pp r rm).1.dvd_mul.mp dv
          · exact rough r rm dh
          · exact pq.2 (((Nat.prime_dvd_prime_iff_eq (pp r rm).1 pq.1).mp dp) ▸ rm)
        exact (class_count P Y s X (h*p) D L large hy pp (Nat.mul_pos hh pq.1.pos)
          rp dp long ((Nat.mul_le_mul_right D (Nat.mul_le_mul_left h le)).trans (wide h hm)) B err).2)
    have bound:=retain Q C s X h K β ((X:ℝ)/h) _ bn (by positivity) kp bl mo (by
      have le:(h.primeFactors.card:ℝ)≤ R:=by exact_mod_cast bases h hm
      linarith)
    convert bound using 1; ring
  · intro k _
    apply le_trans _ (retained_multiplicity Q F s X k K N (fun p pm=>(qp p pm).1) pos supp degree)
    apply card_le_card; intro h mem
    obtain ⟨hm,hit⟩:=mem_filter.mp mem
    obtain ⟨site,rank⟩:=mem_filter.mp hit
    obtain ⟨idx,dv,_⟩:=mem_filter.mp site
    exact mem_filter.mpr ⟨hm,mem_filter.mpr ⟨mem_filter.mpr ⟨idx,dv⟩,rank⟩⟩
theorem uniform_family (P Q F sites:Finset ℕ) (Y s X N:ℕ)
    (L:ℝ) (large:100≤ L) (hy:2≤ Y) (pp: ∀ p∈ P,Nat.Prime p∧p≤ Y)
    (qp: ∀ p∈ Q,Nat.Prime p∧p∉P)
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (err:Real.exp (-4*L)≤ probability P B/2)
    (pos: ∀ h∈ F,0<h) (supp: ∀ h∈ F,h.primeFactors⊆ tested Q X h)
    (degree: ∀ h∈ F,h.primeFactorsList.length≤ N)
    (room: ∀ h∈ F,2048*L*Real.log Y≤ probability P B * Real.log ((X/h:ℕ):ℝ))
    (forced: ∀ h∈ F,classSites (fun n=>part P n∈ B) h s X⊆ sites) :
    (probability P B*X/8)*reciprocal F≤ sites.card*Real.exp (32*(N+reciprocal Q+1)):=by
  let β:=probability P B
  let v:=L*Real.log Y
  let j:= ⌈200*v⌉₊
  let z:= ⌈4*((j:ℝ)+1)/β⌉₊+1
  let K:= ⌈8*(3*(N:ℝ)+3*reciprocal Q+2)⌉₊
  let a:=fun h=>Nat.log 2 (X/h)-j
  have bp:0<β:=by dsimp [β]; linarith [Real.exp_pos (-4*L)]
  have b1:β≤1:=(probability_bounds P B (fun p pm=>(pp p pm).1)).2
  have loglow:(1/2:ℝ)≤ Real.log 2:=by linarith only [Real.log_two_gt_d9]
  have loghi:Real.log 2≤1:=by linarith only [Real.log_two_lt_d9]
  have yl:=Real.log_le_log (by norm_num:(0:ℝ)<2) (by exact_mod_cast hy:(2:ℝ)≤ Y)
  have vp:1≤ v:=by
    dsimp [v]
    nlinarith only [mul_le_mul_of_nonneg_right large (show 0≤ Real.log Y by linarith),yl,loglow]
  have jlo:200*v≤(j:ℝ):=Nat.le_ceil _
  have jhi:(j:ℝ)≤200*v+1:=(Nat.ceil_lt_add_one (by linarith)).le
  have zp:0<z:=by dsimp [z]; omega
  have zlo:4*((j:ℝ)+1)≤β*(z:ℝ):=by
    have h:=(div_le_iff₀ bp).mp (Nat.le_ceil (4*((j:ℝ)+1)/β))
    dsimp [z]; push_cast; nlinarith only [h,bp.le]
  have zhi:β*(z:ℝ)≤4*((j:ℝ)+1)+2*β:=by
    have up:=Nat.ceil_lt_add_one (by positivity:0≤4*((j:ℝ)+1)/β)
    have h:=mul_le_mul_of_nonneg_right up.le bp.le
    rw [add_mul,div_mul_cancel₀ _ bp.ne',one_mul] at h
    dsimp [z]; push_cast; nlinarith only [h]
  have minimum (h) (hm:h∈ F):2^(j+z)≤ X/h:=by
    have fit:=room h hm
    change 2048*L*Real.log Y≤β*_ at fit
    have xpos:X/h≠0:=by
      intro zero; rw [zero,Nat.cast_zero,Real.log_zero,mul_zero] at fit
      dsimp [v] at vp; nlinarith only [fit,vp]
    have step:((j+z:ℕ):ℝ)*Real.log 2≤ Real.log ((X/h:ℕ):ℝ):=by
      apply le_of_mul_le_mul_left (a:=β) _ bp
      have one:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left loghi
        (Nat.cast_nonneg (j+z))) bp.le
      push_cast at one ⊢
      dsimp [v] at jhi vp
      nlinarith only [one,fit,zhi,jhi,vp,b1,mul_le_mul_of_nonneg_right b1 (Nat.cast_nonneg j)]
    have hle:=Real.exp_le_exp.mpr step
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ)<2),Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero xpos)] at hle
    exact_mod_cast hle
  have lelog (h) (hm:h∈ F):=Nat.le_log_of_pow_le (by decide:1<2) (minimum h hm)
  have addlog (h) (hm:h∈ F):a h+j=Nat.log 2 (X/h):=by
    have:=lelog h hm; dsimp [a]; omega
  have cutoff:100*L*Real.log Y≤ Real.log ((2^j:ℕ):ℝ):=by
    rw [Nat.cast_pow,Real.log_pow]; norm_num only [Nat.cast_ofNat]
    dsimp [v] at jlo
    nlinarith only [mul_le_mul_of_nonneg_left loglow (Nat.cast_nonneg j),jlo]
  have M:0≤ reciprocal Q:=sum_nonneg fun _ _=>by positivity
  have bd:=family P Q F sites Y s X (2^j) (j+1) N N K a L large hy pp qp (by positivity)
    cutoff B err pos supp (fun h hm=>(show h.primeFactors.card≤ h.primeFactorsList.length from
      List.toFinset_card_le _).trans (degree h hm)) degree (by
      intro h hm
      rw [Nat.mul_assoc,←pow_add,addlog h hm]
      have nz:X/h≠0:=Nat.ne_of_gt ((pow_pos (by decide:0<2) _).trans_le (minimum h hm))
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (pos h hm)).mp (Nat.pow_log_le_self 2 nz)
    ) (by
      intro h hm; rw [←Nat.add_assoc,addlog h hm]; exact (Nat.lt_pow_succ_log_self (by decide) _).le
    ) (fun h hm=>by have:=lelog h hm; dsimp [a]; omega) (by
      intro h hm
      have za:z≤ a h:=by have:=lelog h hm; dsimp [a]; omega
      apply (div_le_iff₀ (by exact_mod_cast zp.trans_le za:(0:ℝ)<a h)).mpr
      push_cast
      exact zlo.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast za) bp.le)
    ) (Nat.le_ceil _) forced
  apply bd.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have kh:(K:ℝ)≤8*(3*(N:ℝ)+3*reciprocal Q+2)+1:=(Nat.ceil_lt_add_one (by positivity)).le
  have choose:(((K+N).choose N):ℝ)≤(2:ℝ)^(K+N):=by exact_mod_cast Nat.choose_le_two_pow (K+N) N
  apply choose.trans
  rw [←Real.exp_log (by norm_num:(0:ℝ)<2),←Real.exp_nat_mul,Real.exp_le_exp]
  have le:=mul_le_mul_of_nonneg_left loghi (Nat.cast_nonneg (α:=ℝ) (K+N))
  push_cast at le ⊢
  nlinarith only [le,kh,M,Nat.cast_nonneg (α:=ℝ) N]
end
end P74.P25
end
section
namespace P74.P26
open Finset Filter P2
noncomputable section
def cutoff (j:ℕ):ℕ:=2^(2^j)
theorem mass (Q:Finset ℕ) (j k:ℕ)
    (pool: ∀ p∈ Q,Nat.Prime p∧cutoff j<p∧p≤ cutoff (j+k)) :
    reciprocal Q≤4*k:=by
  induction k generalizing Q with
  | zero =>
    have em:Q=∅ := eq_empty_iff_forall_notMem.mpr (fun p pm=>(pool p pm).2.1.not_ge (pool p pm).2.2)
    simp [em,reciprocal]
  | succ k ih =>
    let A:=Q.filter (fun p=>p≤ cutoff (j+k))
    let B:=Q \ A
    have lower:=ih A (fun p pm=>⟨(pool p (mem_filter.mp pm).1).1,
      (pool p (mem_filter.mp pm).1).2.1,(mem_filter.mp pm).2⟩)
    let a:=2^(j+k)
    have ap:0<a:=by dsimp [a]; positivity
    have upper:=P25.shell B a a ap (by
      intro p pm
      obtain ⟨qm,am⟩:=mem_sdiff.mp pm
      refine ⟨(pool p qm).1,lt_of_not_ge (fun h=>am (mem_filter.mpr ⟨qm,h⟩)),?_⟩
      simpa only [cutoff,a,←Nat.add_assoc,pow_succ,Nat.mul_two] using (pool p qm).2.2)
    have eqn:=sum_sdiff (f:=fun p:ℕ=>(1:ℝ)/p) (filter_subset _ _:A⊆ Q)
    change reciprocal B+reciprocal A=reciprocal Q at eqn
    have an:(a:ℝ)≠0:=by exact_mod_cast ap.ne'
    rw [mul_div_cancel_right₀ _ an] at upper
    push_cast
    linarith
structure Step (B L lower:ℝ) (k k':ℕ) where
  a:ℝ
  degree:ℕ
  tilt:ℝ
  floor:lower≤ a
  positive:0<a
  step:k<k'
  tail:Real.exp (3*L)*Real.exp (tilt*(4*k))≤(1+tilt)^degree
  tilt_nonneg:0≤ tilt
  cost:B*(degree+4*k+1)≤ a*L
  gap:2048*L*Real.exp (a*L)≤(2:ℝ)^(k'-k)
inductive Chain (B L lower:ℝ):ℕ→ℕ→Prop
  | start:Chain B L lower 0 0
  | next {i k k'} : Chain B L lower i k→Step B L lower k k'→Chain B L lower (i+1) k'
theorem weaken {B L l u:ℝ} (h:l≤ u) {i k:ℕ} (c:Chain B L u i k):Chain B L l i k:=by
  induction c with
  | start=>exact .start
  | next _ st ih =>
    exact .next ih {st with floor:=h.trans st.floor}
theorem menu (B:ℝ) (b1:1≤ B) (i:ℕ) (d:ℝ) (dp:0<d) :
    ∃ l:ℝ,0<l∧ ∀ᶠ L:ℝ in atTop, ∃ k:ℕ,(k:ℝ)≤ d*L∧Chain B L l i k:=by
  induction i generalizing d with
  | zero =>
    refine ⟨1,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L lp
    exact ⟨0,by simpa using mul_nonneg dp.le lp,.start⟩
  | succ i ih =>
    let a:=d/16
    let t:=32*B/a
    let c:=Real.exp t-1
    let e:=min (d/4) (min (a/(32*B)) (1/(4*Real.exp t)))
    have ap:0<a:=by dsimp [a]; positivity
    have bp:0<B:=by linarith
    have tp:0<t:=by dsimp [t]; positivity
    have cp:0≤ c:=by dsimp [c]; linarith [Real.add_one_le_exp t]
    have ep:0<e:=by dsimp [e]; positivity
    obtain ⟨l,lp,prev⟩:=ih e ep
    refine ⟨min l a,lt_min lp ap,?_⟩
    filter_upwards [prev,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (16*B/a),
      eventually_ge_atTop (4096/a^2),eventually_ge_atTop (1/a)] with L prev large size big one
    obtain ⟨k,km,chain⟩:=prev
    have Lp:0<L:=by linarith
    let N:= ⌈4*L/t⌉₊
    let g:= ⌈4*a*L⌉₊
    have nlo:=Nat.le_ceil (4*L/t)
    have nhi:=(Nat.ceil_lt_add_one (by positivity:0≤4*L/t)).le
    have glo:=Nat.le_ceil (4*a*L)
    have ghi:=(Nat.ceil_lt_add_one (by positivity:0≤4*a*L)).le
    have hl:1≤ a*L:=by have:=(div_le_iff₀ ap).mp one; linarith
    have k1:=km.trans (mul_le_mul_of_nonneg_right (min_le_left _ _:e≤ d/4) Lp.le)
    have k2:=km.trans (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_left ..):e≤ a/(32*B)) Lp.le)
    have k3:=km.trans (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_right ..):e≤1/(4*Real.exp t)) Lp.le)
    have nfee:B*N≤ a*L/8+B:=by
      have h:=mul_le_mul_of_nonneg_left nhi bp.le
      have eqn:B*(4*L/t)=a*L/8:=by
        dsimp [t]; field_simp; ring
      rw [mul_add,eqn,mul_one] at h
      exact h
    have kfee:4*B*k≤ a*L/8:=by
      have h:=mul_le_mul_of_nonneg_right k2 (show 0≤32*B by positivity)
      nlinarith only [h,congrArg (fun x:ℝ=>x*L) (div_mul_cancel₀ a (by positivity:32*B≠0))]
    have tail:c*(4*k)≤ L:=by
      have h:=mul_le_mul_of_nonneg_right k3 (show 0≤4*Real.exp t by positivity)
      have idn:=congrArg (fun x:ℝ=>x*L) (div_mul_cancel₀ 1 (by positivity:4*Real.exp t≠0))
      dsimp [c]
      nlinarith only [h,idn,Nat.cast_nonneg (α:=ℝ) k]
    have expbig:2048*L≤ Real.exp (a*L):=by
      have h:=(div_le_iff₀ (sq_pos_of_pos ap)).mp big
      have ee:=Real.quadratic_le_exp_of_nonneg (mul_nonneg ap.le Lp.le)
      nlinarith only [mul_le_mul_of_nonneg_right h Lp.le,ee,hl]
    refine ⟨k+g,?_,.next (weaken (min_le_left ..) chain) ?_⟩
    · push_cast; dsimp [g,a] at *; linarith
    refine ⟨a,N,c,min_le_right ..,ap,?_,?_,cp,?_,?_⟩
    · have gp:0<g:=Nat.ceil_pos.mpr (by positivity)
      omega
    · dsimp [c]; rw [show 1+(Real.exp t-1)=Real.exp t by ring,←Real.exp_nat_mul,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have enough:=(div_le_iff₀ tp).mp nlo
      linarith
    · have h:=(div_le_iff₀ ap).mp size
      linarith
    · rw [Nat.add_sub_cancel_left,←Real.exp_log (by norm_num:0<(2:ℝ)),←Real.exp_nat_mul]
      apply (mul_le_mul_of_nonneg_right expbig (Real.exp_pos _).le).trans
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have l2:=Real.log_two_gt_d9
      exact le_trans (by dsimp [g]; linarith:a*L+a*L≤(g:ℝ)/2)
        (by nlinarith only [mul_le_mul_of_nonneg_left l2.le (Nat.cast_nonneg (α:=ℝ) g),
          Nat.cast_nonneg (α:=ℝ) g])
theorem log_cutoff (j:ℕ):Real.log (cutoff j)=(2:ℝ)^j * Real.log 2:=by
  simp [cutoff,Real.log_pow]
theorem realize (B L l:ℝ) (n k k' X:ℕ) (st:Step B L l k k') (fits:k'≤ n)
    (Q:Finset ℕ) (top:X≤ cutoff n) (pool: ∀ p∈ Q,Nat.Prime p∧cutoff (n-k)<p∧p≤ X)
    (Bpos:0≤ B) :
    let Z:=cutoff (n-k)
    let Y:=cutoff (n-k')
    2≤ Y∧Y<Z∧reciprocal Q≤4*k ∧
    B*(st.degree+reciprocal Q+1)≤ st.a*L ∧
    Real.exp (3*L)*Real.exp (st.tilt*reciprocal Q)≤(1+st.tilt)^st.degree ∧
    2048*L*Real.log Y≤ Real.exp (-st.a*L)*Real.log Z:=by
  intro Z Y
  have kk:=st.step
  have h:=mass Q (n-k) k (by
    rw [Nat.sub_add_cancel (kk.le.trans fits)]
    intro p pm; exact ⟨(pool p pm).1,(pool p pm).2.1,(pool p pm).2.2.trans top⟩)
  have y0:2≤ Y:=Nat.le_trans (by decide:2≤2^1) (Nat.pow_le_pow_right (by decide) (Nat.one_le_pow _ _ (by decide)))
  have ord:Y<Z:=Nat.pow_lt_pow_right (by decide:1<2)
    (Nat.pow_lt_pow_right (by decide:1<2) (by omega))
  have ratio:Real.log Z=(2:ℝ)^(k'-k)*Real.log Y:=by
    simp only [Z,Y,log_cutoff]
    rw [←mul_assoc,←pow_add,show k'-k+(n-k')=n-k by omega]
  refine ⟨y0,ord,h,(mul_le_mul_of_nonneg_left (by linarith:_+reciprocal Q+1≤(st.degree:ℝ)+4*k+1) Bpos).trans st.cost,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h st.tilt_nonneg))
      (Real.exp_pos _).le).trans st.tail
  · have ly:0≤ Real.log Y:=Real.log_nonneg (by exact_mod_cast (by omega:1≤ Y))
    have sh:=mul_le_mul_of_nonneg_right st.gap ly
    rw [←ratio] at sh
    rw [neg_mul,Real.exp_neg,inv_mul_eq_div]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith only [sh]
theorem cheap {B L l:ℝ} {i k:ℕ} (ch:Chain B L l i k) (pos:0 < i)
    (f:ℕ→ℝ) (fee:ℝ) (total:f k-f 0≤ i*fee) :
    ∃ a b:ℕ,b≤ k∧Nonempty (Step B L l a b)∧f b-f a≤ fee:=by
  by_contra! failed
  have grow {j h:ℕ} (c:Chain B L l j h) (fit:h≤ k) :
      (j:ℝ)*fee≤ f h-f 0∧(0 < j→(j:ℝ)*fee < f h-f 0):=by
    induction c with
    | start=>simp
    | @next j h h' prev step ih =>
      have pref:=(ih (step.step.le.trans fit)).1
      have inc:=failed h h' fit ⟨step⟩
      push_cast
      constructor <;> intros <;> linarith
  exact (grow ch le_rfl).2 pos |>.not_ge total
theorem top_index (X:ℕ) (c L:ℝ) (hx:2≤ X) (slow:c*L≤ Real.log (Real.log X)) :
    ∃ n:ℕ,X≤ cutoff n∧(∀ j<n,cutoff j<X)∧c*L≤ n:=by
  have ex: ∃ n:ℕ,X≤ cutoff n:=⟨X,(Nat.le_of_lt (Nat.lt_two_pow_self (n:=X))).trans
    (Nat.le_of_lt (Nat.lt_two_pow_self (n:=2^X)))⟩
  let n:=Nat.find ex
  have top:X≤ cutoff n:=Nat.find_spec ex
  refine ⟨n,top,fun j hj=>lt_of_not_ge (Nat.find_min ex hj),?_⟩
  have xp:(0:ℝ)<X:=by exact_mod_cast (by omega:0<X)
  have xl:0<Real.log X:=Real.log_pos (by exact_mod_cast (by omega:1<X))
  have log1:=Real.log_le_log xp (by exact_mod_cast top:(X:ℝ)≤ cutoff n)
  rw [log_cutoff] at log1
  have ln:=Real.log_two_lt_d9.le
  have l2:=Real.log_pos (by norm_num:(1:ℝ)<2)
  have logsmall:Real.log 2≤1:=by linarith
  have bound:Real.log X≤(2:ℝ)^n:=log1.trans (by
    simpa using mul_le_mul_of_nonneg_left logsmall (show 0≤(2:ℝ)^n by positivity))
  have log2:=Real.log_le_log xl bound
  rw [Real.log_pow] at log2
  exact slow.trans (log2.trans (by simpa using mul_le_mul_of_nonneg_left logsmall (Nat.cast_nonneg (α:=ℝ) n)))
theorem bottom (c A:ℝ) (cp:0<c) :
    ∀ᶠ L:ℝ in atTop, ∀ n k:ℕ,c*L≤ n→(k:ℝ)≤ c*L/2 →
      A*L≤ Real.log (cutoff (n-k)):=by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (64*A/c^2)] with L lp big n k top short
  have kn:k≤ n:=by exact_mod_cast (show (k:ℝ)≤ n by nlinarith [mul_pos cp (by linarith:0<L)])
  let x:=(n-k:ℕ)*Real.log 2
  have l2:1/2≤ Real.log 2:=by linarith [Real.log_two_gt_d9]
  have lin:c*L/4≤ x:=by
    dsimp [x]
    rw [Nat.cast_sub kn]
    nlinarith only [mul_le_mul_of_nonneg_left l2 (show 0≤(n:ℝ)-k by exact sub_nonneg.mpr (by exact_mod_cast kn)),top,short]
  have pos:0≤ c*L/4:=by positivity
  have ee:=Real.quadratic_le_exp_of_nonneg (pos.trans lin)
  have lower:=(div_le_iff₀ (sq_pos_of_pos cp)).mp big
  rw [log_cutoff]
  have eqn:(2:ℝ)^(n-k)=Real.exp x:=by simp [x,Real.exp_nat_mul,Real.exp_log]
  rw [eqn]
  nlinarith only [mul_le_mul_of_nonneg_right lower (show 0≤ L by linarith),
    mul_self_le_mul_self pos lin,ee,pos.trans lin,mul_le_mul_of_nonneg_left l2 (Real.exp_pos x).le]
theorem margin (B l d A:ℝ) (H:ℕ) (lp:0<l) (small:(H:ℝ)*d≤4) :
    ∀ᶠ L:ℝ in atTop, ∀ k k':ℕ, ∀ st:Step B L l k k',(k':ℝ)≤ d*L →
      let T:=Real.exp (st.a*L/4)
      A*L≤ T∧T^H≤ Real.exp L:=by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (32*A/l^2)] with L pos big k k' st fit
  intro T
  have hL:0≤ L:=by linarith
  have m:=mul_le_mul_of_nonneg_right st.floor hL
  have p:0≤ l*L/4:=by positivity
  have h:=(div_le_iff₀ (sq_pos_of_pos lp)).mp big
  have ee:=Real.quadratic_le_exp_of_nonneg p
  have ub:Real.exp (st.a*L)≤(2:ℝ)^(k'-k) :=
    (by nlinarith only [mul_le_mul_of_nonneg_right (show 1≤2048*L by linarith) (Real.exp_pos (st.a*L)).le] :
      _≤2048*L*Real.exp (st.a*L)).trans st.gap
  have logu:=Real.log_le_log (Real.exp_pos _) ub
  rw [Real.log_exp,Real.log_pow,Nat.cast_sub st.step.le] at logu
  have dif:(0:ℝ)≤ k'-k:=sub_nonneg.mpr (by exact_mod_cast st.step.le)
  have ub':st.a*L≤(k':ℝ):=by
    nlinarith only [logu,mul_le_mul_of_nonneg_right (show Real.log 2≤1 by linarith [Real.log_two_lt_d9]) dif,Nat.cast_nonneg (α:=ℝ) k]
  constructor
  · apply le_trans _ (Real.exp_le_exp.mpr (by linarith:l*L/4≤ st.a*L/4))
    nlinarith only [ee,p,mul_le_mul_of_nonneg_right h hL]
  · dsimp [T]
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left (ub'.trans fit) (Nat.cast_nonneg (α:=ℝ) H),
      mul_le_mul_of_nonneg_right small hL]
theorem uniform (i H:ℕ) (c A:ℝ) (cp:0<c) :
    ∃ l:ℝ,0<l∧ ∀ᶠ L:ℝ in atTop, ∀ X:ℕ,2≤ X→c*L≤ Real.log (Real.log X) →
      ∃ n k last:ℕ,X≤ cutoff n∧(∀ j<n,cutoff j<X)∧last≤ n ∧
      Chain 128 L l i k∧Nonempty (Step 128 L l k last) ∧
      (∀ j≤ last,A*L≤ Real.log (cutoff (n-j))) ∧
      (∀ j h, ∀ st:Step 128 L l j h,h≤ last →
        A*L≤ Real.exp (st.a*L/4)∧(Real.exp (st.a*L/4))^H≤ Real.exp L):=by
  let d:=min (c/2) (1/((H:ℝ)+1))
  have dp:0<d:=by dsimp [d]; positivity
  have dh:(H:ℝ)*d≤4:=by
    have small:d≤1/((H:ℝ)+1):=min_le_right ..
    have h:=(le_div_iff₀ (by positivity)).mp small
    linarith
  obtain ⟨l,lp,menus⟩:=menu 128 (by norm_num) (i+1) d dp
  refine ⟨l,lp,?_⟩
  filter_upwards [menus,margin 128 l d A H lp dh,bottom c A cp,eventually_ge_atTop (1:ℝ)] with L menus margins base pos
  intro X hx slow
  obtain ⟨n,top,minimal,depth⟩:=top_index X c L hx slow
  obtain ⟨last,bound,ch⟩:=menus
  have length:(last:ℝ)≤ c*L/2 :=
    (bound.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by linarith))).trans_eq (by ring)
  have fit:last≤ n:=by exact_mod_cast (show (last:ℝ)≤ n by linarith [mul_pos cp (by linarith:0<L)])
  cases ch with
  | @next _ k _ earlier stLast =>
    refine ⟨n,k,_,top,minimal,fit,earlier,⟨stLast⟩,?_,?_⟩
    · intro j jm
      exact base n j depth ((by exact_mod_cast jm:(j:ℝ)≤_).trans length)
    · intro j h st hm
      exact margins j h st ((by exact_mod_cast hm:(h:ℝ)≤_).trans bound)
end
end P74.P26
end
section
namespace P74.P27
open Finset P20 P8 P19 P25 P2
open P23 P22 P10
noncomputable section
theorem price_part (P:Finset ℕ) (z:ℕ→ℝ) (n:ℕ) :
    price P z (part P n).val=price P z n:=by
  let xs:=n.primeFactorsList.filter (fun p=>decide (p∈ P))
  have eqn:=Nat.primeFactorsList_unique (show xs.prod=(part P n).val by rfl)
    (fun p pm=>Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter pm))
  unfold price
  apply sum_congr rfl; intro p pm
  rw [←Nat.primeFactorsList_count_eq,←Nat.primeFactorsList_count_eq,
    ←List.perm_iff_count.mp eqn p]
  simp [xs,List.count_filter,pm]
def familySet (Q:Finset ℕ) (v:ℕ→ℝ) (D:ℝ) (X N:ℕ):=(Icc 1 X).filter
  (fun h=>h.primeFactorsList.length≤ N∧h.primeFactors⊆ tested Q X h ∧
    D < ∑ p∈ h.primeFactors,v p)
theorem forced_of_factors (U P Q:Finset ℕ) (z v:ℕ→ℝ) (D:ℝ) (s X:ℕ)
    (pz:P⊆ U) (qz:Q⊆ U) (sep:Disjoint P Q)
    (zn: ∀ p∈ U,0≤ z p) (cap: ∀ p∈ Q,v p≤ z p)
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (floor: ∀ a∈ B,1-D≤ price P z a.val)
    (h:ℕ) (support:h.primeFactors⊆ Q) (cost:D < ∑ p∈ h.primeFactors,v p) :
    classSites (fun n=>part P n∈ B) h s X⊆ saturated U z s X:=by
  intro k km
  obtain ⟨idx,dvd,bin⟩:=mem_filter.mp km
  let n:=s+k+1
  have sub (p) (pm:p∈ h.primeFactors):p∈ Q:=support pm
  have dis:Disjoint P h.primeFactors:=disjoint_left.mpr (fun p pm pf=>disjoint_left.mp sep pm (sub p pf))
  have low:=floor (part P n) bin
  rw [price_part] at low
  have rough:(∑ p∈ h.primeFactors,v p)≤ price h.primeFactors z n:=by
    apply sum_le_sum
    intro p pm
    have prime:=(Nat.mem_primeFactors.mp pm).1
    have hit:=(Nat.mem_primeFactors.mp pm).2.1.trans dvd
    have e:=(prime.dvd_iff_one_le_factorization (show n ≠ 0 by dsimp [n]; omega)).mp hit
    apply (cap p (sub p pm)).trans
    simpa using mul_le_mul_of_nonneg_left (by exact_mod_cast e:(1:ℝ)≤ n.factorization p)
      (zn p (qz (sub p pm)))
  have whole:price P z n + price h.primeFactors z n≤ price U z n:=by
    unfold price
    rw [←sum_union dis]
    exact sum_le_sum_of_subset_of_nonneg (union_subset pz (fun p pm=>qz (sub p pm)))
      (fun p pm _=>mul_nonneg (zn p pm) (Nat.cast_nonneg _))
  exact mem_filter.mpr ⟨idx,by change 1 < price U z n; linarith only [low,rough,cost,whole]⟩
theorem forced (U P Q:Finset ℕ) (z v:ℕ→ℝ) (D:ℝ) (s X N:ℕ)
    (pz:P⊆ U) (qz:Q⊆ U) (sep:Disjoint P Q)
    (zn: ∀ p∈ U,0≤ z p) (cap: ∀ p∈ Q,v p≤ z p)
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (floor: ∀ a∈ B,1-D≤ price P z a.val)
    (h:ℕ) (hm:h∈ familySet Q v D X N) :
    classSites (fun n=>part P n∈ B) h s X⊆ saturated U z s X:=by
  obtain ⟨_,_,supports,cost⟩:=mem_filter.mp hm
  exact forced_of_factors U P Q z v D s X pz qz sep zn cap B floor h
    (fun p pm=>(mem_filter.mp (supports pm)).1) cost
theorem reciprocal_bound (U P Q:Finset ℕ) (z v:ℕ→ℝ) (D L:ℝ) (Y Z s X N:ℕ)
    (large:100≤ L) (hy:2≤ Y) (dn:0≤ D) (pz:P⊆ U) (qz:Q⊆ U)
    (pp: ∀ p∈ P,Nat.Prime p∧p≤ Y) (qp: ∀ p∈ Q,Nat.Prime p∧p∉P∧Z≤ p)
    (zn: ∀ p∈ U,0≤ z p) (cap: ∀ p∈ Q,v p≤ z p)
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (floor: ∀ a∈ B,1-D≤ price P z a.val)
    (err:Real.exp (-4*L)≤ probability P B/2) (zp:0<Z)
    (room:2048*L*Real.log Y≤ probability P B*Real.log Z) :
    (probability P B*X/8)*reciprocal (familySet Q v D X N) ≤
      (saturated U z s X).card*Real.exp (32*(N+reciprocal Q+1)):=by
  have sep:=disjoint_left.mpr (fun p (pm:p∈ P) (qm:p∈ Q)=>(qp p qm).2.1 pm)
  apply uniform_family P Q _ _ Y s X N L large hy pp (fun p pm=>⟨(qp p pm).1,(qp p pm).2.1⟩)
    B err (fun h hm=>(mem_Icc.mp (mem_filter.mp hm).1).1)
    (fun h hm=>(mem_filter.mp hm).2.2.1) (fun h hm=>(mem_filter.mp hm).2.1) _
    (forced U P Q z v D s X N pz qz sep zn cap B floor)
  intro h hm
  obtain ⟨rangeH,_,supp,gt⟩:=mem_filter.mp hm
  have ex:h.primeFactors.Nonempty:=by
    by_contra! no
    simp [no] at gt
    linarith
  obtain ⟨p,pm⟩:=ex
  obtain ⟨inQ,size⟩:=mem_filter.mp (supp pm)
  have sz:=(Nat.le_div_iff_mul_le (mem_Icc.mp rangeH).1).mpr (by simpa [Nat.mul_comm] using size)
  have le:=(qp p inQ).2.2.trans sz
  exact room.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast zp) (by exact_mod_cast le))
    (probability_bounds P B (fun p pm=>(pp p pm).1)).1)
theorem product_witness (Q A:Finset ℕ) (v:ℕ→ℝ) (D:ℝ) (X N q:ℕ)
    (pq:Nat.Prime q) (prime: ∀ p∈ A,Nat.Prime p) (sub:A⊆ Q)
    (order: ∀ p∈ A,p<q) (len:A.card≤ N) (bound:q*(∏ p∈ A,p)≤ X)
    (gt:D < ∑ p∈ A,v p):(∏ p∈ A,p)∈ familySet Q v D X N:=by
  let h:= ∏ p∈ A,p
  have hp:0<h:=prod_pos fun p pm=>(prime p pm).pos
  have pf:h.primeFactors=A:=Nat.primeFactors_prod prime
  have lst:=Nat.primeFactorsList_unique (l:=A.toList) (n:=h)
    (by simpa [h] using (List.prod_toFinset id A.nodup_toList).symm)
    (fun p pm=>prime p (Finset.mem_toList.mp pm))
  change h∈ familySet Q v D X N
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,?_⟩,?_,?_,by rwa [pf]⟩
  · have le:=Nat.mul_le_mul_right h pq.one_le
    simpa using (show 1*h≤ X from le.trans bound)
  · rw [←lst.length_eq,Finset.length_toList]
    exact len
  · rw [pf]
    intro p pm
    exact mem_filter.mpr ⟨sub pm,by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_right h (order p pm).le).trans bound⟩
theorem source_core (Q F:Finset ℕ) (v:ℕ→ℝ) (D ε r:ℝ) (X k q N J:ℕ)
    (hk:k<X) (hJ:0<J) (unit:D≤1) (sub:F⊆ Q) (bases:F⊆(k+1).primeFactors)
    (pq:Nat.Prime q) (dq:q∣ k+1) (order: ∀ p∈ F,p<q) (len:F.card≤ N)
    (nn: ∀ p∈ F,0≤ v p) (limit: ∑ p∈ F,v p≤ J*ε)
    (cross:D<∑ p∈ F,v p) (finish:reciprocal (familySet Q v D X N)< r^J)
    (clean:k ∉ exceptions (familySet Q v D X N) X J r) :
    ∃ C⊆ F,C.Nonempty∧(∏ p∈ C,p)∈ corePool (familySet Q v D X N) X (r^J) ∧
      q*(∏ p∈ C,p)∣ k+1∧q.Coprime (∏ p∈ C,p) ∧
      ∀ p∈ C,(∑ x∈ F,v x)+v q-1-D-ε≤ v q+v p-D:=by
  let H:=familySet Q v D X N
  have prime (p) (pm:p∈ F):=Nat.prime_of_mem_primeFactors (bases pm)
  have divides (A:Finset ℕ) (am:A⊆ F) :
      q.Coprime (∏ p∈ A,p)∧q*(∏ p∈ A,p)∣ k+1:=by
    have cp:=Nat.coprime_prod_right_iff.mpr (fun p pm =>
      (Nat.coprime_primes pq (prime p (am pm))).mpr (order p (am pm)).ne')
    exact ⟨cp,cp.mul_dvd_of_dvd_of_dvd dq (prod_primes_dvd _ (fun p pm=>(prime p (am pm)).prime)
      (fun p pm=>(Nat.mem_primeFactors.mp (bases (am pm))).2.1))⟩
  have admissible (A:Finset ℕ) (am:A⊆ F) (gt:D < ∑ p∈ A,v p):atomProd A id∈ H:=by
    exact product_witness Q A v D X N q pq (fun p pm=>prime p (am pm)) (am.trans sub)
      (fun p pm=>order p (am pm)) ((card_le_card am).trans len)
      ((Nat.le_of_dvd (by omega) (divides A am).2).trans (by omega)) gt
  let C:=F.filter (fun p=>(∑ x∈ F,v x)-D-ε≤ v p)
  have cs:C⊆ F:=filter_subset ..
  have df:atomProd F id∣ k+1:=(dvd_mul_left _ q).trans (divides F Subset.rfl).2
  obtain ⟨ne,heavy,dvd⟩:=controlling_core F H id v X k J (fun i=>r^i) D ε hJ hk df
    (fun p pm t tm h=>(Nat.coprime_primes (prime p pm) (prime t tm)).mpr h)
    nn limit cross admissible (by simp) finish (outside_steps clean)
  change (∏ p∈ C,p)∣ k+1 at dvd
  refine ⟨C,cs,ne,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dvd (by omega),
    (Nat.le_of_dvd (by omega) dvd).trans (by omega)⟩,heavy⟩,(divides C cs).2,(divides C cs).1,?_⟩
  intro p pm
  linarith only [(mem_filter.mp pm).2,unit]
theorem pools (Q:Finset ℕ) (v:ℕ→ℝ) (D r:ℝ) (X N J:ℕ) (rp:0< r) :
    let F:=familySet Q v D X N
    let K:=(2*N).choose N
    r^J*reciprocal (corePool F X (r^J))≤ K*reciprocal F ∧
      ((exceptions F X J r).card:ℝ)≤ J*(X*((K:ℝ)^2*r*reciprocal F)):=by
  let F:=familySet Q v D X N
  have pos (h) (hm:h∈ F):=(mem_Icc.mp (mem_filter.mp hm).1).1
  have cap (h) (hm:h∈ F):h.divisors.card≤(2*N).choose N:=by
    have len:=(mem_filter.mp hm).2.1
    have c:complexity N N h:=⟨(List.toFinset_card_le _).trans len,len⟩
    simpa [two_mul] using divisor_count c
  exact ⟨P21.core_mass F _ pos (fun g gm=>(mem_Icc.mp (mem_filter.mp gm).1).1) _ cap _
    (fun g gm=>(mem_filter.mp gm).2),P21.geometric_count X J F pos _ cap r rp⟩
theorem source_price (Q:Finset ℕ) (v:ℕ→ℝ) (ε r:ℝ) (X k N J:ℕ)
    (hk:k<X) (hJ:0<J) (ep:0≤ε) (small:ε≤1) (budget:5≤ J*ε)
    (nn: ∀ p∈ Q,0≤ v p) (cap: ∀ p∈ Q,v p≤1)
    (degree:(Q ∩ (k+1).primeFactors).card≤ N)
    (finish:reciprocal (familySet Q v 1 X N)< r^J)
    (clean:k ∉ exceptions (familySet Q v 1 X N) X J r) :
    ∑ p∈ Q ∩ (k+1).primeFactors,v p≤3+ε:=by
  by_contra! high
  obtain ⟨A,sub,lo,hi⟩:=first_crossing _ v (3+ε) (by linarith)
    (fun p pm=>cap p (mem_inter.mp pm).1) high
  have ne:A.Nonempty:=by
    by_contra! empty
    rw [empty,sum_empty] at lo
    linarith
  let q:=A.max' ne
  have qm:q∈ A:=A.max'_mem ne
  let F:=A.erase q
  have fs:F⊆ A:=erase_subset ..
  have fq:F⊆ Q:=fun _ pm=>(mem_inter.mp (sub (fs pm))).1
  have qb:=mem_inter.mp (sub qm)
  have split:=sum_erase_add A v qm
  change (∑ p∈ F,v p) + v q= ∑ p∈ A,v p at split
  obtain ⟨C,cs,cn,_,_,_,pay⟩:=source_core Q F v 1 ε r X k q N J hk hJ le_rfl fq
    (fun _ pm=>(mem_inter.mp (sub (fs pm))).2) (Nat.prime_of_mem_primeFactors qb.2)
    (Nat.mem_primeFactors.mp qb.2).2.1
    (fun p pm=>lt_of_le_of_ne (A.le_max' _ (fs pm)) (mem_erase.mp pm).1)
    ((card_le_card (fs.trans sub)).trans degree) (fun p pm=>nn p (fq pm))
    (by linarith [nn q qb.1]) (by linarith [cap q qb.1]) finish clean
  obtain ⟨p,pm⟩:=cn
  linarith [pay p pm,cap p (fq (cs pm)),cap q qb.1]
end
end P74.P27
end
section
namespace P74.P28
open Finset P2 P10 P7
noncomputable section
theorem harmonic (Q E:Finset ℕ) (qp: ∀ p∈ Q,Nat.Prime p)
    (rough: ∀ e∈ E,e∈ Nat.factoredNumbers Q) :
    reciprocal E≤ Real.exp (2*reciprocal Q):=by
  let ps:=Q.toList.map (fun p:ℕ=>(1:ℝ)/p)
  have ok:P4.valid ps:=by
    intro x xm
    obtain ⟨p,pm,rfl⟩:=List.mem_map.mp xm
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (qp p (mem_toList.mp pm)).two_le)⟩
  have mu:ps.sum=reciprocal Q:=by
    simpa [ps,reciprocal] using (List.sum_toFinset (fun p:ℕ=>(1:ℝ)/p) Q.nodup_toList).symm
  have prod:P4.miss ps=mass Q:=by
    simpa [ps,P4.miss,mass,List.map_map,Function.comp_def] using
      (List.prod_toFinset (fun p:ℕ=>1-1/(p:ℝ)) Q.nodup_toList).symm
  have low:=P4.miss_lower ps ok
  rw [mu,prod] at low
  have pos:=(Real.exp_pos _).le.trans low
  have norm:=total_probability Q qp
  let D:=E.subtype (· ∈ Nat.factoredNumbers Q)
  have prob:=norm.summable.sum_le_tsum D (fun n _=>div_nonneg pos (Nat.cast_nonneg n.val))
  rw [norm.tsum_eq] at prob
  have eqn:(∑ n∈ D,mass Q/(n.val:ℝ))=mass Q*reciprocal E:=by
    rw [reciprocal,mul_sum]
    apply sum_bij (fun n _=>n.val)
    · intro n nm; exact mem_subtype.mp nm
    · intro a _ b _ e; exact Subtype.ext e
    · intro n nm; exact ⟨⟨n,rough n nm⟩,mem_subtype.mpr nm,rfl⟩
    · intro n _; ring
  rw [eqn] at prob
  have eb:=mul_le_mul_of_nonneg_right low (show 0≤ reciprocal E from sum_nonneg (fun _ _=>by positivity))
  rw [show -2*reciprocal Q= -(2*reciprocal Q) by ring,Real.exp_neg] at eb
  apply le_of_mul_le_mul_left (a:=(Real.exp (2*reciprocal Q))⁻¹) _ (inv_pos.mpr (Real.exp_pos _))
  simpa only [inv_mul_cancel₀ (Real.exp_pos _).ne'] using eb.trans prob
theorem count (Q E G W:Finset ℕ) (q s X U K:ℕ) (pq:Nat.Prime q)
    (qp: ∀ p∈ Q,Nat.Prime p) (rough: ∀ e∈ E,e∈ Nat.factoredNumbers Q)
    (sizes: ∀ e∈ E,0 < e∧e≤ U∧e.divisors.card≤ K)
    (H:ℝ) (length_eq:H=(X:ℝ)/q) (cap:(U:ℝ)^2≤ H) (long:8*(U:ℝ)≤ H)
    (inside: ∀ e∈ E,sites q q s X e⊆ W) :
    ((sourceSites q X G E).card:ℝ)
      ≤ 16*W.card*(K*Real.exp (2*reciprocal Q)+1)*reciprocal G:=by
  have h:=oversized_count q q s X U K E G W pq.pos pq sizes H length_eq cap long inside
  have quot:=harmonic Q (quotients E) qp (by
    intro d dm; obtain ⟨e,em,dmem⟩:=mem_biUnion.mp dm
    exact Nat.mem_factoredNumbers_of_dvd (rough e em) (Nat.mem_divisors.mp dmem).1)
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (show 0≤ reciprocal G from sum_nonneg (fun _ _=>by positivity))
  gcongr
theorem all_pivots (P Q R G A:Finset ℕ) (z:ℕ→ℝ) (E:ℕ→Finset ℕ)
    (s X K:ℕ) (δ:ℝ) (hδ:0≤δ) (hz: ∀ p∈ P,0≤ z p)
    (qp: ∀ p∈ Q,Nat.Prime p) (rp: ∀ q∈ R,Nat.Prime q) (member:R⊆ P)
    (pivot_price: ∀ q∈ R,δ≤ z q) (long: ∀ q∈ R,8≤ Nat.sqrt (X/q))
    (rough: ∀ q∈ R, ∀ e∈ E q,e∈ Nat.factoredNumbers Q)
    (sizes: ∀ q∈ R, ∀ e∈ E q,0<e∧e≤ Nat.sqrt (X/q)∧e.divisors.card≤ K)
    (eligible: ∀ q∈ R, ∀ e∈ E q,q.Coprime e∧1< min 1 (z q)+clipped P z e)
    (represented: ∀ k∈ A, ∃ q∈ R, ∃ g∈ G, ∃ e∈ E q,k<X∧q*g*e∣ k+1) :
    δ*A.card≤(16*(K*Real.exp (2*reciprocal Q)+1)*reciprocal G) *
      ∑ k∈ saturated P z s X,price P z (s+k+1):=by
  let W:=fun q=>exactRow P z q 1 s X
  let C:ℝ:=16*(K*Real.exp (2*reciprocal Q)+1)*reciprocal G
  have cpos:0≤ C:=by
    have rg:0≤ reciprocal G:=sum_nonneg fun _ _=>by positivity
    dsimp [C]; positivity
  have bound (q:ℕ) (qm:q∈ R):((sourceSites q X G (E q)).card:ℝ)≤ C*(W q).card:=by
    let U:=Nat.sqrt (X/q)
    have cap:(U:ℝ)^2≤(X:ℝ)/q :=
      le_trans (by exact_mod_cast Nat.sqrt_le' (X/q)) (Nat.cast_div_le (α:=ℝ))
    have hu:(8:ℝ)≤ U:=by exact_mod_cast long q qm
    have len:8*(U:ℝ)≤(X:ℝ)/q :=
      (by nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg U)]:_≤(U:ℝ)^2).trans cap
    have ins (e) (em:e∈ E q):sites q q s X e⊆ W q:=by
      simpa [W] using saturated_hits P z hz q 1 s X e (rp q qm) (member qm)
        (sizes q qm e em).1 (eligible q qm e em).1 (by simpa using (eligible q qm e em).2)
    exact (count Q (E q) G (W q) q s X U K (rp q qm) qp (rough q qm) (sizes q qm)
      _ rfl cap len ins).trans_eq (by dsimp [C]; ring)
  have sub:A⊆ R.biUnion (fun Q=>sourceSites Q X G (E Q)):=by
    intro k hk
    obtain ⟨Q,hQ,g,hg,e,he,lt,div⟩:=represented k hk
    exact mem_biUnion.mpr ⟨Q,hQ,mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_range.mpr lt,div⟩⟩⟩⟩
  have count:=(Nat.cast_le (α:=ℝ)).mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at count
  have total:=count.trans (sum_le_sum bound)
  rw [←mul_sum] at total
  have allrows:=sum_exact_rows P R z id (fun _=>1) s X δ hz member (fun _ _=>by simp) (fun q qm=>by simpa using pivot_price q qm)
  change δ*(∑ Q∈ R,((W Q).card:ℝ))≤_ at allrows
  change δ*A.card≤ C*_
  calc
    _≤_:=mul_le_mul_of_nonneg_left total hδ
    _=C*(δ*∑ Q∈ R,((W Q).card:ℝ)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left allrows cpos
theorem large_labels (P Q R G A:Finset ℕ) (z v:ℕ→ℝ) (s X N:ℕ)
    (δ D:ℝ) (hδ:0≤δ) (hz: ∀ p∈ P,0≤ z p) (qp: ∀ p∈ Q,Nat.Prime p)
    (sub:Q⊆ P) (rsub:R⊆ Q) (cap: ∀ p∈ Q,v p≤ min 1 (z p)∧v p≤ D)
    (heavy: ∀ q∈ R,δ≤ z q) (long: ∀ q∈ R,8≤ Nat.sqrt (X/q))
    (labels: ∀ k∈ A,k<X∧ ∃ q∈ R, ∃ F⊆ Q, ∃ p∈ F,
      p∈ G∧X<q*p*p∧F.card≤ N∧(∀ t∈ F,t<q)∧q*(∏ t∈ F,t)∣ k+1 ∧
      1+D < v q + ∑ t∈ F,v t) :
    δ*A.card≤(16*((2*N).choose N*Real.exp (2*reciprocal Q)+1)*reciprocal G) *
      ∑ k∈ saturated P z s X,price P z (s+k+1):=by
  classical
  let K:=(2*N).choose N
  let E:=fun q=>(Icc 1 (Nat.sqrt (X/q))).filter (fun e =>
    e∈ Nat.factoredNumbers Q∧e.divisors.card≤ K∧q.Coprime e∧1< min 1 (z q)+clipped P z e)
  apply all_pivots P Q R G A z E s X K δ hδ hz qp (fun q qm=>qp q (rsub qm)) (rsub.trans sub)
    heavy long (fun _ _ _ em=>(mem_filter.mp em).2.1)
    (fun _ _ _ em=>⟨(mem_Icc.mp (mem_filter.mp em).1).1,(mem_Icc.mp (mem_filter.mp em).1).2,
      (mem_filter.mp em).2.2.1⟩) (fun _ _ _ em=>(mem_filter.mp em).2.2.2)
  intro k km
  obtain ⟨idx,q,qm,F,fs,p,pm,pg,large,len,order,dv,cross⟩:=labels k km
  let S:=F.erase p
  let e:= ∏ t∈ S,t
  have sf:S⊆ F:=erase_subset ..
  have prime (t) (tm:t∈ S):=qp t (fs (sf tm))
  have ep:0<e:=prod_pos fun t tm=>(prime t tm).pos
  have repr:q*p*e=q*(∏ t∈ F,t):=by
    rw [mul_assoc,mul_comm p e]; exact congrArg (q*·) (prod_erase_mul F id pm)
  have fit:q*p*e≤ X:=by rw [repr]; exact (Nat.le_of_dvd (by omega) dv).trans (by omega)
  have pf:e.primeFactors=S:=Nat.primeFactors_prod prime
  have rough:e∈ Nat.factoredNumbers Q:=by
    refine ⟨ep.ne',?_⟩
    intro t tm
    apply fs (sf ?_)
    rw [←pf]
    exact List.mem_toFinset.mpr tm
  have lengthEq:=Nat.primeFactorsList_unique (l:=S.toList) (n:=e)
    (by simpa [e] using (List.prod_toFinset id S.nodup_toList).symm)
    (fun t tm=>prime t (mem_toList.mp tm))
  have ec:e.divisors.card≤ K:=by
    apply le_trans (P23.divisor_count (R:=N) (N:=N) (h:=e) ?_) (by simp [K,two_mul])
    constructor
    · rw [pf]; exact (card_le_card sf).trans len
    · rw [←lengthEq.length_eq,length_toList]; exact (card_le_card sf).trans len
  have cop:q.Coprime e:=Nat.coprime_prod_right_iff.mpr fun t tm =>
    (Nat.coprime_primes (qp q (rsub qm)) (prime t tm)).mpr (order t (sf tm)).ne'
  have pay: ∑ t∈ S,v t≤ clipped P z e:=by
    unfold clipped
    apply le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg ((sf.trans fs).trans sub) ?_)
    · intro t tm
      have divides:=(Nat.mem_primeFactors.mp (pf ▸ tm:t∈ e.primeFactors)).2.1
      have one:=((prime t tm).dvd_iff_one_le_factorization ep.ne').mp divides
      apply (cap t (fs (sf tm))).1.trans
      apply min_le_min_left
      simpa using mul_le_mul_of_nonneg_left (by exact_mod_cast one:(1:ℝ)≤ e.factorization t)
        (hz t (sub (fs (sf tm))))
    · intro t tm _; exact le_min (by norm_num) (mul_nonneg (hz t tm) (Nat.cast_nonneg _))
  have split:=sum_erase_add F v pm
  change (∑ t∈ S,v t)+v p= ∑ t∈ F,v t at split
  have em:e∈ E q:=mem_filter.mpr ⟨mem_Icc.mpr ⟨ep,short_cofactor fit large (qp q (rsub qm)).pos⟩,
    rough,ec,cop,by linarith [(cap q (rsub qm)).1,(cap p (fs pm)).2]⟩
  exact ⟨q,qm,p,pg,e,em,idx,repr ▸ dv⟩
def pivotSites (P:Finset ℕ) (z:ℕ→ℝ) (s X q:ℕ) :=
  (saturated P z s X).filter fun k=>q∣ s+k+1
theorem pivot_incidence (P R:Finset ℕ) (z:ℕ→ℝ) (s X:ℕ) (δ:ℝ)
    (hz: ∀ p∈ P,0≤ z p) (sub:R⊆ P) (prime: ∀ q∈ R,Nat.Prime q)
    (heavy: ∀ q∈ R,δ≤ z q) :
    δ*(∑ q∈ R,((pivotSites P z s X q).card:ℝ)) ≤
      ∑ k∈ saturated P z s X,price P z (s+k+1):=by
  rw [mul_sum]
  calc
    _= ∑ k∈ saturated P z s X, ∑ q∈ R.filter (fun q=>q∣ s+k+1),δ:=by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      simp [pivotSites,←sum_filter,mul_comm]
    _≤_:=by
      apply sum_le_sum
      intro k _
      unfold price
      apply le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg ((filter_subset ..).trans sub) ?_)
      · intro q qm
        obtain ⟨mem,dvd⟩:=mem_filter.mp qm
        have lo:=((prime q mem).dvd_iff_one_le_factorization (by omega:s+k+1≠0)).mp dvd
        apply (heavy q mem).trans
        simpa using mul_le_mul_of_nonneg_left (by exact_mod_cast lo:(1:ℝ)≤(s+k+1).factorization q)
          (hz q (sub mem))
      · intro t tm _
        exact mul_nonneg (hz t tm) (Nat.cast_nonneg _)
theorem dense_labels (P R G A:Finset ℕ) (z:ℕ→ℝ) (s X:ℕ) (δ η:ℝ)
    (hδ:0≤δ) (hη:0≤η) (hz: ∀ p∈ P,0≤ z p) (member:R⊆ P)
    (prime: ∀ q∈ R,Nat.Prime q) (pivot_price: ∀ q∈ R,δ≤ z q)
    (dense: ∀ q∈ R,η*((X:ℝ)/q)≤(pivotSites P z s X q).card)
    (atoms: ∀ k∈ A,k<X∧ ∃ q∈ R, ∃ g∈ G,q*g∣ k+1) :
    δ*η*A.card≤ reciprocal G * ∑ k∈ saturated P z s X,price P z (s+k+1):=by
  let W:=pivotSites P z s X
  have sub:A⊆ R.biUnion (fun Q=>sourceSites Q X G {1}):=by
    intro k hk
    obtain ⟨lt,q,qm,g,gm,dv⟩:=atoms k hk
    exact mem_biUnion.mpr ⟨q,qm,mem_biUnion.mpr ⟨g,gm,mem_biUnion.mpr ⟨1,mem_singleton_self 1,
      mem_filter.mpr ⟨mem_range.mpr lt,by simpa using dv⟩⟩⟩⟩
  have count:=(Nat.cast_le (α:=ℝ)).mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at count
  have rg:0≤ reciprocal G:=sum_nonneg fun _ _=>by positivity
  have each (Q:ℕ) (hQ:Q∈ R):η*(sourceSites Q X G {1}).card≤(W Q).card * reciprocal G:=by
    have h:=source_count Q X G {1}
    simp only [reciprocal,sum_singleton,Nat.cast_one,div_one,mul_one] at h
    change _≤(X:ℝ)/Q*reciprocal G at h
    have d:=mul_le_mul_of_nonneg_right (dense Q hQ) rg
    change _≤((W Q).card:ℝ)*_ at d
    linarith only [mul_le_mul_of_nonneg_left h hη,d]
  have sums:=sum_le_sum each
  rw [←mul_sum,←sum_mul] at sums
  have h:=(mul_le_mul_of_nonneg_left count hη).trans sums
  have rows:=pivot_incidence P R z s X δ hz member prime pivot_price
  change δ*(∑ Q∈ R,((W Q).card:ℝ))≤_ at rows
  linarith only [mul_le_mul_of_nonneg_left h hδ,mul_le_mul_of_nonneg_right rows rg]
end
end P74.P28
end
section
namespace P74.P29
open Finset P28 P27 P22 P10 P2
noncomputable section
theorem rejected (P Q A:Finset ℕ) (z v V:ℕ→ℝ) (s X N J:ℕ) (ε D r η:ℝ)
    (ep:0≤ε) (et:0≤η) (unit:D≤1) (hJ:0<J)
    (sub:Q⊆ P) (hz: ∀ p∈ P,0≤ z p) (qp: ∀ p∈ Q,Nat.Prime p∧64≤ p)
    (vp: ∀ p∈ Q,0≤ v p∧v p≤ min 1 (z p)∧v p≤ D)
    (finish:reciprocal (familySet Q v D X N)< r^J)
    (labels: ∀ k∈ A,k<X∧k ∉ exceptions (familySet Q v D X N) X J r ∧
      ∃ q∈ Q, ∃ F⊆ Q,F.card≤ N∧(∀ p∈ F,p<q)∧q*(∏ t∈ F,t)∣ k+1 ∧
      ∑ p∈ F,v p≤ J*ε∧V k=(∑ p∈ F,v p)+v q∧1+D+2*ε<V k)
    (failed: ∀ k∈ A, ∀ q∈ Q, ∀ p∈ Q,p<q→q*p∣ k+1→q*p*p≤ X →
      ((pivotSites P z s X q).card:ℝ)<η*((X:ℝ)/q) →
      ¬(V k-1-D-ε≤ v q+v p-D)) :
    let G:=corePool (familySet Q v D X N) X (r^J)
    let S:= ∑ k∈ saturated P z s X,price P z (s+k+1)
    ε*η*A.card≤(1+η*16*((2*N).choose N*Real.exp (2*reciprocal Q)+1))*reciprocal G*S:=by
  classical
  intro G S
  let R:=Q.filter (fun q=>ε≤ z q∧8≤ Nat.sqrt (X/q))
  let B:=R.filter (fun q=>η*((X:ℝ)/q)≤(pivotSites P z s X q).card)
  let bad:=A.filter (fun k=> ∃ q∈ B, ∃ g∈ G,q*g∣ k+1)
  let rest:=A \ bad
  have bs:B⊆ Q:=(filter_subset ..).trans (filter_subset ..)
  have dense:=dense_labels P B G bad z s X ε η ep et hz (bs.trans sub)
    (fun q qm=>(qp q (bs qm)).1) (fun q qm=>(mem_filter.mp (mem_filter.mp qm).1).2.1)
    (fun q qm=>(mem_filter.mp qm).2) (fun k km =>
      ⟨(labels k (mem_filter.mp km).1).1,(mem_filter.mp km).2⟩)
  have big:=large_labels P Q R G rest z v s X N ε D ep hz (fun p pm=>(qp p pm).1)
    sub (filter_subset ..) (fun p pm=>(vp p pm).2)
    (fun q qm=>(mem_filter.mp qm).2.1) (fun q qm=>(mem_filter.mp qm).2.2) (by
    intro k km
    obtain ⟨ka,kb⟩:=mem_sdiff.mp km
    obtain ⟨idx,clean,q,qm,F,fs,len,order,dv,limit,eqn,high⟩:=labels k ka
    have bases:F⊆(k+1).primeFactors:=by
      intro p pm
      exact Nat.mem_primeFactors.mpr ⟨(qp p (fs pm)).1,
        ((dvd_prod_of_mem id pm).trans (dvd_mul_left _ q)).trans dv,by omega⟩
    have pq:=(qp q qm).1
    obtain ⟨C,cs,ne,gm,hit,_,pay⟩:=source_core Q F v D ε r X k q N J idx hJ unit
      fs bases pq ((dvd_mul_right ..).trans dv) order len (fun p pm=>(vp p (fs pm)).1)
      limit (by linarith [(vp q qm).2.1.trans (min_le_left ..)]) finish clean
    let g:= ∏ p∈ C,p
    have fit:q*g≤ X:=(Nat.le_of_dvd (by omega) hit).trans (by omega)
    have qr:q∈ R:=by
      obtain ⟨p,pm⟩:=ne
      have cond:=pay p pm
      have wt:=(vp q qm).2.1.trans (min_le_right ..)
      have qrPrice:ε≤ z q:=by linarith [(vp p (fs (cs pm))).2.2]
      have gl:0<g:=prod_pos fun t tm=>(qp t (fs (cs tm))).1.pos
      have ge:=(qp p (fs (cs pm))).2.trans (Nat.le_of_dvd gl (dvd_prod_of_mem id pm))
      have room:64≤ X/q:=ge.trans ((Nat.le_div_iff_mul_le pq.pos).mpr (by simpa [Nat.mul_comm] using fit))
      exact mem_filter.mpr ⟨qm,qrPrice,Nat.le_sqrt'.mpr (by norm_num; exact room)⟩
    have thin:((pivotSites P z s X q).card:ℝ)<η*((X:ℝ)/q):=by
      by_contra! denseQ
      exact kb (mem_filter.mpr ⟨ka,q,mem_filter.mpr ⟨qr,denseQ⟩,g,gm,hit⟩)
    have overs (p) (pm:p∈ C):X<q*p*p:=by
      by_contra! fits
      have row:=Nat.mul_dvd_mul_left q (dvd_prod_of_mem id pm)
      exact failed k ka q qm p (fs (cs pm)) (order p (cs pm)) (row.trans hit) fits thin (eqn ▸ pay p pm)
    obtain ⟨p,pm,only⟩:=singleton_core C q X g ne rfl fit
      (prod_pos fun t tm=>(qp t (fs (cs tm))).1.pos) overs
    exact ⟨idx,q,qr,F,fs,p,cs pm,only ▸ gm,overs p pm,len,order,dv,by linarith⟩)
  have split:=card_sdiff_add_card_eq_card (filter_subset _ _:bad⊆ A)
  have eqn:(A.card:ℝ)=rest.card+bad.card:=by exact_mod_cast split.symm
  change ε*η*(bad.card:ℝ)≤ reciprocal G*S at dense
  change ε*(rest.card:ℝ)≤_*S at big
  rw [eqn]
  linarith only [dense,mul_le_mul_of_nonneg_left big et]
end
end P74.P29
end
section
namespace P74.P30
open Finset P75 P2 P19
noncomputable section
def credit (C:ℕ→Prop) [DecidablePred C] (F:ℕ→Finset ℕ) (v:ℕ→ℝ)
    (D:ℝ) (s X q k:ℕ):=hinge 0 (rowCredit (F q)
      (fun p=>hinge D (v p+v q)) (fun p=>classSites C (q*p) s X) k)
theorem site (C:ℕ→Prop) [DecidablePred C] (F:ℕ→Finset ℕ) (v:ℕ→ℝ)
    (D:ℝ) (s X N k:ℕ) (hD:0≤ D) (nn: ∀ p,0≤ v p)
    (pairs: ∀ q<N, ∀ p∈ F q,p<q∧v p≤ D) :
    ∑ q∈ range N,credit C F v D s X q k ≤
      if C (s+k+1) then hinge D (∑ p∈ range N,if p∣ s+k+1 then v p else 0) else 0:=by
  let n:=s+k+1
  let a:=fun p=>if p∣ n then v p else 0
  have an (p):0≤ a p:=by dsimp [a]; split <;> simp [nn]
  by_cases cls:C (s+k+1)
  · rw [if_pos cls]
    apply ordered_credit D a _ N (fun p _=>an p) _ hD
    intro q qm
    let b:= ∑ j∈ range q,a j
    refine ⟨min D b,min_le_right ..,min_le_left ..,?_⟩
    unfold credit hinge
    rw [sub_zero]
    apply max_le _ (le_max_right ..)
    apply sup'_le (insert_nonempty ..)
    intro w wm
    rcases mem_insert.mp wm with h | h
    · simpa [h] using (le_max_right (min D b+a q-D) 0)
    obtain ⟨p,pm,rfl⟩:=mem_image.mp h
    obtain ⟨fp,hit⟩:=mem_filter.mp pm
    have dv:=(mem_filter.mp hit).2.1
    have pa:a p=v p:=if_pos ((dvd_mul_left p q).trans dv)
    have qa:a q=v q:=if_pos ((dvd_mul_right q p).trans dv)
    obtain ⟨lt,cap⟩:=pairs q qm p fp
    have pre:a p≤ b:=single_le_sum (fun j _=>an j) (mem_range.mpr lt)
    rw [pa] at pre
    change max (v p+v q-D) 0≤ max (min D b+a q-D) 0
    rw [qa]
    exact max_le_max_right 0 (sub_le_sub_right (add_le_add (le_min cap pre) le_rfl) _)
  · rw [if_neg cls]
    apply sum_nonpos
    intro q _
    have empty:((F q).filter (fun p=>k∈ classSites C (q*p) s X))= ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p pm
      exact cls (mem_filter.mp (mem_filter.mp pm).2).2.2
    simp [credit,rowCredit,empty,hinge]
theorem restore (T:Finset ℕ) (z:ℕ→ℝ) (D:ℝ) (hd:0≤ D)
    (nn: ∀ p∈ T,0≤ z p) :
    (∑ p∈ T,(z p-min D (z p))) + hinge D (∑ p∈ T,min D (z p)) =
      hinge D (∑ p∈ T,z p):=by
  rw [sum_sub_distrib]
  by_cases highEntry: ∃ p∈ T,D < z p
  · obtain ⟨p,pm,high⟩:=highEntry
    have clip:D≤ ∑ q∈ T,min D (z q):=by
      simpa [min_eq_left high.le] using
        (single_le_sum (fun q qm=>le_min hd (nn q qm)) pm :
          min D (z p)≤ ∑ q∈ T,min D (z q))
    have total:=clip.trans (sum_le_sum fun q (_:q∈ T)=>min_le_right D (z q))
    simp only [hinge,max_eq_left (sub_nonneg.mpr clip),max_eq_left (sub_nonneg.mpr total)]
    ring
  · push Not at highEntry
    have eqn:(∑ p∈ T,min D (z p))= ∑ p∈ T,z p :=
      sum_congr rfl fun p pm=>min_eq_right (highEntry p pm)
    simp [eqn]
theorem payment (C:ℕ→Prop) [DecidablePred C] (F:ℕ→Finset ℕ) (z:ℕ→ℝ)
    (D u:ℝ) (s X N k:ℕ) (hd:0≤ D) (nn: ∀ p,0≤ z p)
    (pairs: ∀ q<N, ∀ p∈ F q,p<q) (floorPrice:C (s+k+1)→1-D≤ u) :
    let T:=(range N).filter (fun p=>p∣ s+k+1)
    (if C (s+k+1) then ∑ p∈ T,(z p-min D (z p)) else 0) +
      (∑ q∈ range N,credit C F (fun p=>min D (z p)) D s X q k) ≤
      if C (s+k+1) then hinge 1 (u+∑ p∈ T,z p) else 0:=by
  intro T
  have bound:=site C F (fun p=>min D (z p)) D s X N k hd
    (fun p=>le_min hd (nn p)) (fun q qm p pm=>⟨pairs q qm p pm,min_le_left ..⟩)
  by_cases hit:C (s+k+1)
  · rw [if_pos hit] at bound
    rw [if_pos hit,if_pos hit]
    rw [←sum_filter] at bound
    apply le_trans (add_le_add le_rfl bound)
    rw [restore T z D hd (fun p _=>nn p)]
    unfold hinge
    apply max_le_max_right
    linarith [floorPrice hit]
  · simpa [hit] using bound
theorem ratio {β ξ τ δ η:ℝ} (bp:0<β) (ep:0≤η) (small:η≤1/8)
    (x:ξ≤η*β) (t:τ≤η*β) (d:δ≤η) :
    (β+ξ+τ)/((1-δ)*(β-ξ-τ))≤1+8*η:=by
  have b:(1-2*η)*β≤β-ξ-τ:=by linarith
  have stable:0 < (1-2*η)*β:=mul_pos (by linarith) bp
  have fac:(1-η)*((1-2*η)*β)≤(1-δ)*(β-ξ-τ) :=
    mul_le_mul (by linarith) b stable.le (by linarith)
  apply (div_le_iff₀ (mul_pos (by linarith) (stable.trans_le b))).mpr
  have lower:(1-3*η)*β≤(1-η)*((1-2*η)*β):=by
    nlinarith only [mul_nonneg (sq_nonneg η) bp.le]
  have step:(1+2*η)≤(1+8*η)*(1-3*η):=by
    nlinarith only [mul_nonneg ep (show 0≤1/8-η by linarith)]
  nlinarith only [x,t,mul_le_mul_of_nonneg_right step bp.le,
    mul_le_mul_of_nonneg_left (lower.trans fac) (show 0≤1+8*η by linarith)]
end
end P74.P30
end
section
namespace P74.P31
open Finset P28 P27 P30 P10 P2 P19
open P20 P8 P75
noncomputable section
def partners (Q:Finset ℕ) (v:ℕ→ℝ) (D:ℝ) (q X:ℕ) :=
  Q.filter fun p=>p<q∧q*p*p≤ X∧D<v q+v p
theorem target (U P Q:Finset ℕ) (z v:ℕ→ℝ) (D:ℝ) (s X q:ℕ)
    (pz:P⊆ U) (qz:Q⊆ U) (sep:Disjoint P Q) (qp: ∀ p∈ Q,Nat.Prime p)
    (zn: ∀ p∈ U,0≤ z p) (cap: ∀ p∈ Q,v p≤ z p) (qm:q∈ Q)
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (floor: ∀ a∈ B,1-D≤ price P z a.val) :
    (partners Q v D q X).biUnion (fun p=>classSites (fun n=>part P n∈ B) (q*p) s X) ⊆
      pivotSites U z s X q:=by
  intro k km
  obtain ⟨p,pm,hit⟩:=mem_biUnion.mp km
  obtain ⟨mem,lt,_,gt⟩:=mem_filter.mp pm
  have pf:(q*p).primeFactors= {q,p} := by
    rw [Nat.primeFactors_mul (qp q qm).ne_zero (qp p mem).ne_zero,(qp q qm).primeFactors,(qp p mem).primeFactors]
    simp
  have sat:=forced_of_factors U P Q z v D s X pz qz sep zn cap B floor (q*p)
    (by rw [pf]; exact insert_subset qm (singleton_subset_iff.mpr mem))
    (by simpa [pf,lt.ne'] using gt)
  exact mem_filter.mpr ⟨sat hit,(dvd_mul_right ..).trans (mem_filter.mp hit).2.1⟩
theorem shift_length (d Z t X:ℕ) (dp:0<d) (room:d*Z≤ X) :
    Z≤(t+X)/d-t/d:=by
  have h:(t+d*Z)/d≤(t+X)/d:=Nat.div_le_div_right (Nat.add_le_add_left room t)
  rw [Nat.add_mul_div_left _ _ dp] at h
  omega
theorem transfer (U P Q:Finset ℕ) (z v:ℕ→ℝ) (D L τ δ η θ:ℝ) (s X q Y Z:ℕ)
    (pz:P⊆ U) (qz:Q⊆ U) (sep:Disjoint P Q) (zn: ∀ p∈ U,0≤ z p)
    (cap: ∀ p∈ Q,v p≤ z p) (qm:q∈ Q) (pp: ∀ p∈ P,Nat.Prime p∧p≤ Y)
    (qp: ∀ p∈ Q,Nat.Prime p∧Z≤ p) (hy:2≤ Y) (zp:0<Z) (large:100≤ L)
    (logroom:100*L*Real.log Y≤ Real.log Z) (et:0≤η) (small:η≤1/8)
    (fee:0≤τ) (endpoint:2≤τ*Z) (delta:δ≤η)
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (floor: ∀ a∈ B,1-D≤ price P z a.val)
    (accuracy:Real.exp (-4*L)≤η*probability P B) (rounding:τ≤η*probability P B)
    (tiny:(1:ℝ)/Z≤(probability P B-Real.exp (-4*L)-τ)/8)
    (density:4*θ≤δ*(probability P B-Real.exp (-4*L)-τ)^2)
    (thin:((pivotSites U z s X q).card:ℝ)≤θ*((X:ℝ)/q)) :
    let F:=partners Q v D q X
    let C:=fun n=>part P n∈ B
    (∑ k∈ range X,P30.credit C (fun _=>F) v D 0 X q k) ≤
      (1+8*η)*∑ k∈ range X,P30.credit C (fun _=>F) v D s X q k:=by
  intro F C
  by_cases ne:F.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ne,P30.credit,rowCredit,hinge]
  let H:=(X:ℝ)/q
  have qr:=(qp q qm).1
  have zpos:(0:ℝ)<Z:=by exact_mod_cast zp
  have qpos:(0:ℝ)<q:=by exact_mod_cast qr.pos
  have prime (p) (pm:p∈ F):=qp p (mem_filter.mp pm).1
  have fit (p) (pm:p∈ F):=(mem_filter.mp pm).2.2.1
  have bound (p) (pm:p∈ F):(p:ℝ)^2≤ H:=by
    apply (le_div_iff₀ qpos).mpr
    exact_mod_cast (by simpa [sq,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using fit p pm:p^2*q≤ X)
  obtain ⟨p₀,pm₀⟩:=ne
  have size (p) (pm:p∈ F):(p:ℝ)≤ Real.sqrt H:=Real.le_sqrt_of_sq_le (bound p pm)
  have zle:(Z:ℝ)≤ Real.sqrt H:=(by exact_mod_cast (prime p₀ pm₀).2:(Z:ℝ)≤ p₀).trans (size p₀ pm₀)
  have root:=zpos.trans_le zle
  have hp:=Real.sqrt_pos.mp root
  have sqr:=Real.sq_sqrt hp.le
  have endp:=endpoint.trans (mul_le_mul_of_nonneg_left zle fee)
  have rm:0<probability P B-Real.exp (-4*L)-τ:=by linarith [one_div_pos.mpr zpos]
  have prob:0<probability P B:=by linarith [(Real.exp_pos (-4*L))]
  have dis (p) (pm:p∈ Q):p∉P:=fun h=>disjoint_left.mp sep h pm
  have row:=P20.credit P F Y q s X B (fun p=>hinge D (v p+v q))
    H (Real.sqrt H) L τ δ large hy pp qr (dis q qm)
    (fun p pm=>⟨(prime p pm).1,dis p (mem_filter.mp pm).1⟩) hp fee rm (by linarith)
    rfl sqr.le ((mul_le_mul_of_nonneg_right endp root.le).trans_eq (by rw [mul_assoc,←sq,sqr])) size
    (fun p pm=>(one_div_le_one_div_of_le zpos (by exact_mod_cast (prime p pm).2)).trans tiny)
    (by
      intro p pm t _
      apply logroom.trans (Real.log_le_log zpos ?_)
      exact_mod_cast shift_length (q*p) Z t X (Nat.mul_pos qr.pos (prime p pm).1.pos)
        ((Nat.mul_le_mul_left (q*p) (prime p pm).2).trans (fit p pm)))
    (by
      have ct:=card_le_card (target U P Q z v D s X q pz qz sep (fun p pm=>(qp p pm).1) zn cap qm B floor)
      have cnt:(((F.biUnion (fun p=>classSites C (q*p) s X)).card):ℝ)≤θ*H :=
        (by exact_mod_cast ct:_≤((pivotSites U z s X q).card:ℝ)).trans thin
      nlinarith only [cnt,mul_le_mul_of_nonneg_right density hp.le])
  apply row.trans
  apply mul_le_mul_of_nonneg_right (P30.ratio prob et small accuracy rounding delta)
  exact sum_nonneg fun _ _=>le_max_right ..
theorem retained (Q T A:Finset ℕ) (v V:ℕ→ℝ) (D ε η b:ℝ) (s X:ℕ)
    (C:ℕ→Prop) [DecidablePred C] (ep:0≤ε) (et:0≤η)
    (inside:A⊆ range X) (bin: ∀ k∈ A,C (k+1))
    (bound: ∑ k∈ A,hinge (1+D) (V k)≤ b)
    (witness: ∀ k∈ A,1+D+2*ε<V k→ ∃ q∈ T, ∃ p∈ Q,p<q ∧
      q*p*p≤ X∧q*p∣ k+1∧V k-1-D-ε≤ v q+v p-D)
    (rows: ∀ q∈ T,(∑ k∈ range X,P30.credit C (fun q=>partners Q v D q X) v D 0 X q k) ≤
      (1+8*η)*∑ k∈ range X,P30.credit C (fun q=>partners Q v D q X) v D s X q k) :
    ∑ k∈ A,hinge (1+D) (V k) ≤
      (∑ q∈ T, ∑ k∈ range X,P30.credit C (fun q=>partners Q v D q X) v D s X q k)
      + 2*ε*A.card + 8*η*b:=by
  let c:=fun t q k=>P30.credit C (fun q=>partners Q v D q X) v D t X q k
  have nn (t q k):0≤ c t q k:=le_max_right ..
  have point (k) (km:k∈ A):hinge (1+D) (V k)≤2*ε+∑ q∈ T,c 0 q k:=by
    by_cases high:1+D+2*ε<V k
    · obtain ⟨q,qm,p,pm,lt,fit,dv,pay⟩:=witness k km high
      have gt:D<v q+v p:=by linarith
      have fp:p∈ partners Q v D q X:=mem_filter.mpr ⟨pm,lt,fit,gt⟩
      have kp:k∈ classSites C (q*p) 0 X:=mem_filter.mpr ⟨inside km,by simpa using dv,by simpa using bin k km⟩
      let w:=fun p=>hinge D (v p+v q)
      let row:=fun p=>classSites C (q*p) 0 X
      have wm:w p∈ insert 0 (((partners Q v D q X).filter (fun t=>k∈ row t)).image w) :=
        mem_insert_of_mem (mem_image_of_mem w (mem_filter.mpr ⟨fp,kp⟩))
      have ll:w p≤ rowCredit (partners Q v D q X) w row k:=le_sup' id wm
      have hh:w p≤ c 0 q k:=ll.trans (by simp [c,P30.credit,w,row,hinge])
      have charged:=hh.trans (single_le_sum (fun t _=>nn 0 t k) qm)
      change max (v p+v q-D) 0≤_ at charged
      unfold hinge
      apply max_le <;> linarith [le_max_left (v p+v q-D) 0,nn 0 q k,sum_nonneg (fun t (_:t∈ T)=>nn 0 t k)]
    · unfold hinge
      apply max_le <;> linarith [sum_nonneg (fun t (_:t∈ T)=>nn 0 t k)]
  have pts:=sum_le_sum point
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm] at pts
  have cmp:=sum_le_sum fun q (qm:q∈ T) =>
    (sum_le_sum_of_subset_of_nonneg inside (fun k _ _=>nn 0 q k)).trans (rows q qm)
  rw [←mul_sum] at cmp
  let targetSum:= ∑ q∈ T, ∑ k∈ range X,c s q k
  change _≤(1+8*η)*targetSum at cmp
  change _≤ targetSum+_+_
  by_cases h:targetSum≤ b
  · nlinarith only [pts,cmp,mul_le_mul_of_nonneg_left h (by linarith:0≤8*η)]
  · have bp:0≤ b:=(sum_nonneg (fun k (_:k∈ A)=>le_max_right ..)).trans bound
    nlinarith only [bound,lt_of_not_ge h,mul_nonneg ep (Nat.cast_nonneg A.card),mul_nonneg et bp]
theorem regular (U Q A:Finset ℕ) (z v V:ℕ→ℝ) (s X N J:ℕ) (ε D r θ η M:ℝ)
    (ep:0<ε) (th:0<θ) (et:0≤η) (unit:D≤1) (hJ:0<J)
    (sub:Q⊆ U) (hz: ∀ p∈ U,0≤ z p) (qp: ∀ p∈ Q,Nat.Prime p∧64≤ p)
    (vp: ∀ p∈ Q,0≤ v p∧v p≤ min 1 (z p)∧v p≤ D)
    (finish:reciprocal (familySet Q v D X N)< r^J)
    (labels: ∀ k∈ A,k<X∧k ∉ P22.exceptions (familySet Q v D X N) X J r ∧
      ∃ q∈ Q, ∃ F⊆ Q,F.card≤ N∧(∀ p∈ F,p<q)∧q*(∏ t∈ F,t)∣ k+1 ∧
      ∑ p∈ F,v p≤ J*ε∧V k=(∑ p∈ F,v p)+v q∧1+D+2*ε<V k)
    (C:ℕ→Prop) [DecidablePred C] (bin: ∀ k∈ A,C (k+1))
    (cap: ∀ k∈ A,hinge (1+D) (V k)≤ M) (non:0≤ M)
    (rows: ∀ q∈ Q,((pivotSites U z s X q).card:ℝ)<θ*((X:ℝ)/q) →
      (∑ k∈ range X,P30.credit C (fun q=>partners Q v D q X) v D 0 X q k) ≤
      (1+8*η)*∑ k∈ range X,P30.credit C (fun q=>partners Q v D q X) v D s X q k) :
    let T:=Q.filter (fun q=>((pivotSites U z s X q).card:ℝ)<θ*((X:ℝ)/q))
    let G:=P22.corePool (familySet Q v D X N) X (r^J)
    let S:= ∑ k∈ saturated U z s X,price U z (s+k+1)
    ∑ k∈ A,hinge (1+D) (V k) ≤
      (∑ q∈ T, ∑ k∈ range X,P30.credit C (fun q=>partners Q v D q X) v D s X q k)
      + (2*ε+8*η*M)*A.card +
      M*((1+θ*16*((2*N).choose N*Real.exp (2*reciprocal Q)+1))*reciprocal G*S/(ε*θ)):=by
  classical
  intro T G S
  let good:=A.filter fun k=> ∃ q∈ T, ∃ p∈ Q,p<q∧q*p*p≤ X∧q*p∣ k+1∧V k-1-D-ε≤ v q+v p-D
  let bad:=A \ good
  have gs:good⊆ A:=filter_subset ..
  have bs:bad⊆ A:=sdiff_subset
  have reject:=P29.rejected U Q bad z v V s X N J ε D r θ ep.le th.le unit hJ
    sub hz qp vp finish (fun k km=>labels k (bs km)) (by
      intro k km q qm p pm lt dv fit thin pay
      exact (mem_sdiff.mp km).2 (mem_filter.mpr ⟨bs km,q,mem_filter.mpr ⟨qm,thin⟩,p,pm,lt,fit,dv,pay⟩))
  have bc:=(le_div_iff₀ (mul_pos ep th)).mpr ((mul_comm ..).le.trans reject)
  have sum_cap (B:Finset ℕ) (bsub:B⊆ A): ∑ k∈ B,hinge (1+D) (V k)≤ M*B.card:=by
    simpa [mul_comm] using sum_le_sum (fun k (km:k∈ B)=>cap k (bsub km))
  have paid:=retained Q T good v V D ε η (M*good.card) s X C ep.le et
    (fun k km=>mem_range.mpr (labels k (gs km)).1) (fun k km=>bin k (gs km))
    (sum_cap good gs) (fun k km _=>(mem_filter.mp km).2)
    (fun q qm=>rows q (mem_filter.mp qm).1 (mem_filter.mp qm).2)
  rw [←sum_sdiff gs]
  have cg:(good.card:ℝ)≤ A.card:=by exact_mod_cast card_le_card gs
  have weight:0≤2*ε+8*η*M:=by positivity
  change (∑ k∈ bad,_) + _≤_
  nlinarith only [paid,sum_cap bad bs,mul_le_mul_of_nonneg_left cg weight,
    mul_le_mul_of_nonneg_left bc non]
theorem common_parameters {β b ξ η Z:ℝ} (bp:0<b) (floor:b≤β)
    (zp:0<Z) (ep:0<η) (small:η≤1/8)
    (acc:ξ≤η*b) (endp:2/Z≤η*b) :
    let τ:=2/Z
    let θ:=η*b^2/16
    0<θ∧2≤τ*Z∧ξ≤η*β∧τ≤η*β ∧
      1/Z≤(β-ξ-τ)/8∧4*θ≤η*(β-ξ-τ)^2:=by
  intro τ θ
  have h:η*b≤ b/8:=by nlinarith only [mul_le_mul_of_nonneg_right small bp.le]
  have low:b/2≤β-ξ-τ:=by dsimp [τ]; linarith
  have sqr:=mul_self_le_mul_self (by linarith:0≤ b/2) low
  have up:=mul_le_mul_of_nonneg_left floor ep.le
  refine ⟨by dsimp [θ]; positivity,by dsimp [τ]; rw [div_mul_cancel₀ _ zp.ne'],
    acc.trans up,endp.trans up,?_,?_⟩
  · dsimp [τ] at *
    linarith only [endp,h,low,show 2/Z=2*(1/Z) by ring]
  · dsimp [θ]
    nlinarith only [mul_le_mul_of_nonneg_left sqr ep.le]
end
end P74.P31
end
section
namespace P74.P32
open Finset P2 P27 P22
noncomputable section
theorem rank_factors (N:ℕ) (M a L:ℝ) (mp:0≤ M)
    (bounded:128*(N+M+1)≤ a*L) :
    let T:=Real.exp (a*L/4)
    Real.exp (32*(N+M+1))≤ T∧((2*N).choose N:ℝ)≤ T∧Real.exp (2*M)≤ T:=by
  intro T
  have h:Real.exp (32*(N+M+1))≤ T:=Real.exp_le_exp.mpr (by linarith)
  refine ⟨h,?_,Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) N])⟩
  have c:=Nat.choose_le_two_pow (2*N) N
  calc
    _≤(2:ℝ)^(2*N):=by exact_mod_cast c
    _≤(Real.exp 1)^(2*N):=pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    _≤_:=by rw [←Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith
theorem frequent (Q:Finset ℕ) (v:ℕ→ℝ) (D T β m S:ℝ) (X N J:ℕ)
    (large:8≤ T) (mp:0< m) (floor:1/T^4≤β) (sat:S≤ m*T)
    (rank:(β*X/8)*reciprocal (familySet Q v D X N)≤ S*T)
    (choose:((2*N).choose N:ℝ)≤ T) (room:m*T^(12*J+40)≤ X) :
    let F:=familySet Q v D X N
    let r:=1/T^12
    X*reciprocal F≤ m*T^7∧reciprocal F< r^J ∧
    reciprocal (corePool F X (r^J))≤1/T^32 ∧
    ((exceptions F X J r).card:ℝ)≤ J*m/T^3:=by
  intro F r
  have tp:0<T:=by linarith
  have t1:1<T:=by linarith
  have fnn:0≤ reciprocal F:=sum_nonneg fun _ _=>by positivity
  have xf:0≤(X:ℝ)*reciprocal F:=mul_nonneg (Nat.cast_nonneg _) fnn
  have mult:=mul_le_mul_of_nonneg_right floor xf
  have raw:(1/T^4)*((X:ℝ)*reciprocal F)≤8*(m*T^2):=by
    change (β*X/8)*reciprocal F≤ S*T at rank
    nlinarith only [mult,rank,mul_le_mul_of_nonneg_right sat tp.le]
  have mass:X*reciprocal F≤ m*T^7:=by
    have h:=mul_le_mul_of_nonneg_left raw (pow_pos tp 4).le
    field_simp [tp.ne'] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left large (show 0≤ m*T^6 by positivity)]
  let E:=T^(12*J)
  have en:0<E:=pow_pos tp _
  have cap:m*E*T^40≤ X:=by simpa only [pow_add,←mul_assoc] using room
  have small:E*T^33*reciprocal F≤1:=by
    apply le_of_mul_le_mul_left (a:=m*T^7) _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right cap fnn,mass]
  have inv:r^J=1/E:=by simp only [r,E,one_div,inv_pow,←pow_mul]
  have strict:reciprocal F< r^J:=by
    rw [inv,lt_div_iff₀ en]
    by_contra! h
    have strictPow:=one_lt_pow₀ t1 (by decide:(33:ℕ)≠0)
    nlinarith only [small,mul_le_mul_of_nonneg_right h (pow_pos tp 33).le,strictPow]
  obtain ⟨core,exc⟩:=pools Q v D r X N J (by dsimp [r]; positivity)
  change r^J*reciprocal (corePool F X (r^J))≤((2*N).choose N:ℝ)*reciprocal F at core
  have co:=core.trans (mul_le_mul_of_nonneg_right choose fnn)
  have norm:reciprocal (corePool F X (r^J))≤1/T^32:=by
    let g:=reciprocal (corePool F X (r^J))
    change r^J*g≤ T*reciprocal F at co
    change g≤1/T^32
    rw [inv] at co
    have scaled:=mul_le_mul_of_nonneg_left co en.le
    field_simp [en.ne'] at scaled
    apply (le_div_iff₀ (pow_pos tp 32)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right scaled (pow_pos tp 32).le,small]
  refine ⟨mass,strict,norm,?_⟩
  let K:ℝ:=(2*N).choose N
  change _≤ J*(X*(K^2*r*reciprocal F)) at exc
  have kpos:0≤ K:=Nat.cast_nonneg _
  have kb:K^2≤ T^2:=by simpa only [sq] using mul_self_le_mul_self kpos choose
  apply exc.trans
  apply (le_div_iff₀ (pow_pos tp 3)).mpr
  dsimp [r]
  field_simp [tp.ne']
  nlinarith only [mul_le_mul_of_nonneg_right mass (show 0≤(J:ℝ)*T^2 by positivity),
    mul_le_mul_of_nonneg_right kb (show 0≤(J:ℝ)*((X:ℝ)*reciprocal F) by positivity)]
theorem rejected_cost (T ε θ m K H G S:ℝ) (large:8≤ T) (mn:0≤ m)
    (kp:0≤ K) (hp:0≤ H) (gp:0≤ G) (sp:0≤ S)
    (geom:0≤θ∧θ≤1) (pay:1/T^10≤ε*θ)
    (kcap:K≤ T) (hcap:H≤ T) (core:G≤1/T^32) (sat:S≤ m*T) :
    (1+θ*16*(K*H+1))*G*S/(ε*θ)≤ m/T^17:=by
  have tp:0<T:=by linarith
  have coeff:1+θ*16*(K*H+1)≤ T^4:=by
    have h:=mul_le_mul kcap hcap hp tp.le
    have h2:=mul_le_mul_of_nonneg_right geom.2 (show 0≤16*(K*H+1) by positivity)
    have sz:64≤ T^2:=by nlinarith only [mul_self_le_mul_self (by norm_num:(0:ℝ)≤8) large]
    nlinarith only [h,h2,sz,mul_le_mul_of_nonneg_right sz (sq_nonneg T)]
  have numerator:=mul_le_mul (mul_le_mul coeff core gp (pow_pos tp 4).le) sat sp
    (show 0≤ T^4*(1/T^32) by positivity)
  have denom:0<ε*θ:=(by positivity:0<1/T^10).trans_le pay
  apply (div_le_iff₀ denom).mpr
  apply numerator.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left pay (show 0≤ m/T^17 by positivity))
  apply le_of_eq
  field_simp [tp.ne'] <;> ring
theorem rare_cost (T m β ξ S H:ℝ) (large:8≤ T) (mp:0≤ m) (sp:0≤ S)
    (hp:0≤ H) (b:β≤1/T^4) (err:ξ≤1/T^4) (sat:S≤ m*T) (rank:H≤ T) :
    4*(β+ξ)*S*H≤8*m/T^2:=by
  have tp:0<T:=by linarith
  calc
    _≤4*(1/T^4+1/T^4)*(m*T)*T:=by gcongr
    _=_:=by field_simp; ring
theorem density (T ε η β ξ Z:ℝ) (large:8≤ T) (ep:0<ε) (et:0<η)
    (small:η≤1/8) (floor:1/T^4≤β) (enough:16≤ε*η*T^2)
    (zp:0<Z) (err:ξ≤η*(1/T^4)) (endpoint:2/Z≤η*(1/T^4)) :
    let τ:=2/Z
    let θ:=η*(1/T^4)^2/16
    0<θ∧θ≤1∧1/T^10≤ε*θ∧2≤τ*Z∧ξ≤η*β∧τ≤η*β ∧
      1/Z≤(β-ξ-τ)/8∧4*θ≤η*(β-ξ-τ)^2:=by
  intro τ θ
  have tp:0<T:=by linarith
  have t1:1≤ T:=by linarith
  obtain ⟨pos,scale,x,t,tiny,sparse⟩:=P31.common_parameters
    (by positivity:0<1/T^4) floor zp et small err endpoint
  refine ⟨pos,?_,?_,scale,x,t,tiny,sparse⟩
  · have le:1/T^4≤1:=by simpa using one_div_le_one_div_of_le (by norm_num:(0:ℝ)<1) (one_le_pow₀ t1)
    dsimp [θ]
    nlinarith only [mul_self_le_mul_self (by positivity:0≤1/T^4) le,
      mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity:0≤1/T^4) le) et.le,small]
  · dsimp [θ]
    field_simp [tp.ne']
    nlinarith only [enough]
end
end P74.P32
end
section
namespace P74.P33
open Finset P23 P2 P10 ArithmeticFunction
theorem pool_moment (P:Finset ℕ) (prime: ∀ p∈ P,Nat.Prime p) (X:ℕ) (c:ℝ) (hc:0≤ c) :
    ∑ k∈ range X,(1+c)^(P ∩ (k+1).primeFactors).card ≤
      X * Real.exp (c * reciprocal P):=by
  let d:=fun S:Finset ℕ=> ∏ p∈ S,p
  have poly (k:ℕ) (hk:k∈ range X) :
      (1+c)^(P ∩ (k+1).primeFactors).card =
      ∑ S∈ P.powerset,if d S∣ k+1 then c^S.card else 0:=by
    have eqs:P.powerset.filter (fun S=>d S∣ k+1)=(P ∩ (k+1).primeFactors).powerset:=by
      ext S
      simp only [mem_filter,mem_powerset]
      constructor
      · rintro ⟨sub,div⟩ p hp
        exact mem_inter.mpr ⟨sub hp,Nat.mem_primeFactors.mpr ⟨prime p (sub hp),
          dvd_trans (dvd_prod_of_mem id hp) div,by omega⟩⟩
      · intro sub
        exact ⟨fun p hp=>(mem_inter.mp (sub hp)).1,
          prod_primes_dvd _ (fun p hp=>(prime p (mem_inter.mp (sub hp)).1).prime)
            (fun p hp=>(Nat.mem_primeFactors.mp (mem_inter.mp (sub hp)).2).2.1)⟩
    rw [←sum_filter,eqs]
    simpa using prod_one_add (f:=fun _:ℕ=>c) (P ∩ (k+1).primeFactors)
  calc
    _= ∑ S∈ P.powerset, ∑ k∈ range X,if d S∣ k+1 then c^S.card else 0:=by
      rw [sum_comm]
      exact sum_congr rfl poly
    _≤ ∑ S∈ P.powerset,X * (∏ p∈ S,c/(p:ℝ)):=by
      apply sum_le_sum
      intro S _
      rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
      have h:=mul_le_mul_of_nonneg_right (Nat.cast_div_le (α:=ℝ) (m:=X) (n:=d S)) (pow_nonneg hc S.card)
      simpa [d,prod_div_distrib,prod_mul_distrib,prod_inv_distrib,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h
    _=X * ∏ p∈ P,(1+c/(p:ℝ)):=by rw [←mul_sum,prod_one_add]
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg X)
      calc
        _≤ ∏ p∈ P,Real.exp (c/(p:ℝ)):=by
          apply prod_le_prod (fun p _=>by positivity)
          intro p _
          linarith [Real.add_one_le_exp (c/(p:ℝ))]
        _=_:=by simp [←Real.exp_sum,reciprocal,div_eq_mul_inv,mul_sum]
theorem pool_tail (P:Finset ℕ) (prime: ∀ p∈ P,Nat.Prime p) (X R:ℕ) (c:ℝ) (hc:0≤ c) :
    (((range X).filter (fun k=>R < (P ∩ (k+1).primeFactors).card)).card:ℝ) * (1+c)^R ≤
      X*Real.exp (c*reciprocal P):=by
  let A:=(range X).filter (fun k=>R < (P ∩ (k+1).primeFactors).card)
  calc
    _= ∑ _k∈ A,(1+c)^R:=by simp [A]
    _≤ ∑ k∈ A,(1+c)^(P ∩ (k+1).primeFactors).card:=by
      exact sum_le_sum fun k hk=>pow_le_pow_right₀ (by linarith) (mem_filter.mp hk).2.le
    _≤ ∑ k∈ range X,(1+c)^(P ∩ (k+1).primeFactors).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _=>by positivity
    _≤_:=pool_moment P prime X c hc
private theorem primesTo_inter {X k:ℕ} (hk:k∈ range X) :
    primesTo X ∩ (k+1).primeFactors=(k+1).primeFactors:=by
  apply inter_eq_right.mpr
  intro p pm
  obtain ⟨pr,dv,_⟩:=Nat.mem_primeFactors.mp pm
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,(Nat.le_of_dvd (by omega) dv).trans (mem_range.mp hk)⟩,pr⟩
theorem distinct_moment (X:ℕ) (c:ℝ) (hc:0≤ c) :
    ∑ k∈ range X,(1+c)^(k+1).primeFactors.card ≤
      X * Real.exp (c * reciprocal (primesTo X)):=by
  apply le_trans _ (pool_moment (primesTo X) (fun p pm=>(mem_filter.mp pm).2) X c hc)
  exact le_of_eq (sum_congr rfl fun k hk=>by rw [primesTo_inter hk])
theorem distinct_tail (X R:ℕ) (c:ℝ) (hc:0≤ c) :
    (((range X).filter (fun k=>R < (k+1).primeFactors.card)).card:ℝ) * (1+c)^R ≤
      X*Real.exp (c*reciprocal (primesTo X)):=by
  let A:=(range X).filter (fun k=>R < (k+1).primeFactors.card)
  calc
    _= ∑ _k∈ A,(1+c)^R:=by simp [A]
    _≤ ∑ k∈ A,(1+c)^(k+1).primeFactors.card:=by
      exact sum_le_sum fun k hk=>pow_le_pow_right₀ (by linarith) (mem_filter.mp hk).2.le
    _≤ ∑ k∈ range X,(1+c)^(k+1).primeFactors.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _=>by positivity
    _≤_:=distinct_moment X c hc
theorem two_pow_length {n:ℕ} (hn:n ≠ 0):2^n.primeFactorsList.length≤ n:=by
  have aux (l:List ℕ) (hl: ∀ p∈ l,2≤ p):2^l.length≤ l.prod:=by
    induction l with
    | nil=>simp
    | cons p ps ih =>
      simp only [List.length_cons,List.prod_cons,pow_succ]
      rw [mul_comm]
      exact Nat.mul_le_mul (hl p (by simp)) (ih (fun r hr=>hl r (by simp [hr])))
  simpa [Nat.prod_primeFactorsList hn] using aux n.primeFactorsList (fun p hp=>(Nat.prime_of_mem_primeFactorsList hp).two_le)
theorem large_square {n R t:ℕ} (hn:n ≠ 0) (few:n.primeFactors.card≤ R)
    (many:R + 2*t < n.primeFactorsList.length) :
    ∃ b,2^t < b∧b^2∣ n:=by
  obtain ⟨a,b,eq,sf⟩:=Nat.sq_mul_squarefree n
  have ha:a ≠ 0:=by intro h; simp [h] at eq; omega
  have hb:b ≠ 0:=by intro h; simp [h] at eq; omega
  have small:=card_le_card (Nat.primeFactors_mono (eq ▸ dvd_mul_left a (b^2)) hn)
  have omega_a:a.primeFactorsList.length=a.primeFactors.card:=by
    have h:=(cardDistinctFactors_eq_cardFactors_iff_squarefree ha).mpr sf
    simpa [cardFactors_apply,cardDistinctFactors_apply,←Nat.toFinset_factors,List.card_toFinset] using h.symm
  have decomp:=cardFactors_mul (pow_ne_zero 2 hb) ha
  rw [eq,cardFactors_pow] at decomp
  change n.primeFactorsList.length=2*b.primeFactorsList.length + a.primeFactorsList.length at decomp
  have ht:t < b.primeFactorsList.length:=by omega
  exact ⟨b,(Nat.pow_lt_pow_right (by decide:1<2) ht).trans_le (two_pow_length hb),eq ▸ dvd_mul_right ..⟩
def squareHits (X B:ℕ):=(Ico B X).biUnion fun i =>
  (range X).filter (fun k=>(i+1)^2∣ k+1)
theorem square_tail (X B:ℕ) (hB:0 < B):((squareHits X B).card:ℝ)≤(X:ℝ)/B:=by
  by_cases le:B≤ X
  · have ct:=(Nat.cast_le (α:=ℝ)).mpr (card_biUnion_le (s:=Ico B X)
        (t:=fun i=>(range X).filter (fun k=>(i+1)^2∣ k+1)))
    simp only [Nat.card_multiples,Nat.cast_sum] at ct
    apply ct.trans
    calc
      _≤ ∑ i∈ Ico B X,(X:ℝ)*(1/i - 1/(i+1)):=by
        apply sum_le_sum
        intro i hi
        apply Nat.cast_div_le.trans
        have pos:(0:ℝ) < i:=by exact_mod_cast hB.trans_le (mem_Ico.mp hi).1
        have hp:0 < (i:ℝ)+1:=by positivity
        push_cast
        rw [div_eq_mul_one_div]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        field_simp
        nlinarith
      _≤_:=by
        let f:=fun i:ℕ=>(1:ℝ)/i
        simp only [←Nat.cast_one (R:=ℝ),←Nat.cast_add]
        simp only [Nat.cast_one]
        change (∑ i∈ Ico B X,(X:ℝ)*(f i-f (i+1)))≤_
        rw [←mul_sum,sum_Ico_eq_sub _ le,sum_range_sub',sum_range_sub']
        dsimp [f]
        have p:0≤(X:ℝ)*(1/X):=by positivity
        linarith only [p,show (X:ℝ)/B=X*(1/B) by ring]
  · simp [squareHits,Ico_eq_empty (by omega: ¬B<X)]; positivity
theorem large_square_mem {X k t R:ℕ} (hk:k < X) (few:(k+1).primeFactors.card≤ R)
    (many:R+2*t < (k+1).primeFactorsList.length):k∈ squareHits X (2^t):=by
  obtain ⟨b,hb,div⟩:=large_square (by omega:k+1 ≠ 0) few many
  have bpos:0 < b:=(Nat.two_pow_pos t).trans hb
  have upto:=Nat.le_of_dvd (by omega:0 < k+1) div
  have ble:b≤ b^2:=by simpa [sq] using Nat.mul_le_mul_left b (show 1≤ b by omega)
  refine mem_biUnion.mpr ⟨b-1,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨mem_range.mpr hk,?_⟩⟩
  simpa only [show b-1+1=b by omega] using div
def irregular (X R N:ℕ):=(range X).filter (fun k=> ¬((k+1).primeFactors.card≤ R∧(k+1).primeFactorsList.length≤ N))
theorem irregular_bound (X R t:ℕ) (c:ℝ) (hc:0≤ c) :
    ((irregular X R (R+2*t)).card:ℝ) ≤
      X*Real.exp (c*reciprocal (primesTo X))/(1+c)^R + X/(2:ℝ)^t:=by
  let A:=(range X).filter (fun k=>R < (k+1).primeFactors.card)
  have sub:irregular X R (R+2*t)⊆ A ∪ squareHits X (2^t):=by
    intro k hk
    obtain ⟨h,exc⟩:=mem_filter.mp hk
    by_cases few:(k+1).primeFactors.card≤ R
    · exact mem_union_right _ (large_square_mem (mem_range.mp h) few (lt_of_not_ge (fun hm=>exc ⟨few,hm⟩)))
    · exact mem_union_left _ (mem_filter.mpr ⟨h,lt_of_not_ge few⟩)
  have ct:=(Nat.cast_le (α:=ℝ)).mpr ((card_le_card sub).trans (card_union_le ..))
  push_cast at ct
  have hA:=(le_div_iff₀ (by positivity:0 < (1+c)^R)).mpr (distinct_tail X R c hc)
  change (A.card:ℝ)≤_ at hA
  have hS:=square_tail X (2^t) (Nat.two_pow_pos t)
  push_cast at hS
  exact ct.trans (add_le_add hA hS)
theorem price_log_bound (P:Finset ℕ) (z:ℕ→ℝ) (n X:ℕ) (hn:0 < n) (hx:n≤ X)
    (hz: ∀ p∈ P,z p≤1):price P z n≤ Real.log X/Real.log 2:=by
  have lf:n.primeFactorsList.length= ∑ p∈ n.factorization.support ∪ P,n.factorization p:=by
    change cardFactors n=_
    rw [cardFactors_eq_sum_factorization]
    exact Finsupp.sum_of_support_subset _ subset_union_left _ (by simp)
  have le:(∑ p∈ P,n.factorization p)≤ n.primeFactorsList.length:=by
    rw [lf]
    exact sum_le_sum_of_subset subset_union_right
  have bound:price P z n≤ n.primeFactorsList.length:=by
    calc
      _≤ ∑ p∈ P,(n.factorization p:ℝ):=by
        apply sum_le_sum
        intro p hp
        simpa using mul_le_mul_of_nonneg_right (hz p hp) (Nat.cast_nonneg (α:=ℝ) (n.factorization p))
      _≤_:=by exact_mod_cast le
  have h:=(two_pow_length hn.ne').trans hx
  have h':(2:ℝ)^n.primeFactorsList.length≤ X:=by exact_mod_cast h
  have logle:=Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at logle
  exact bound.trans ((le_div_iff₀ (Real.log_pos (by norm_num))).mpr logle)
theorem irregular_exponential (X R t:ℕ) (c L:ℝ) (hc:0≤ c)
    (distinct_cut:c*reciprocal (primesTo X)+4*L≤ R*Real.log (1+c))
    (repeat_cut:4*L≤ t*Real.log 2) :
    ((irregular X R (R+2*t)).card:ℝ)≤2*X*Real.exp (-4*L):=by
  have base:0 < 1+c:=by linarith
  have first:Real.exp (c*reciprocal (primesTo X))/(1+c)^R≤ Real.exp (-4*L):=by
    rw [←Real.exp_log base,←Real.exp_nat_mul,←Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith)
  have second:(1:ℝ)/(2:ℝ)^t≤ Real.exp (-4*L):=by
    rw [←Real.exp_log (by norm_num:(0:ℝ)<2),←Real.exp_nat_mul,one_div,←Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have e:=irregular_bound X R t c hc
  rw [mul_div_assoc,div_eq_mul_one_div (X:ℝ)] at e
  linarith only [e,mul_le_mul_of_nonneg_left first (Nat.cast_nonneg X),
    mul_le_mul_of_nonneg_left second (Nat.cast_nonneg X)]
theorem exception_price (P E:Finset ℕ) (z:ℕ→ℝ) (X:ℕ) (sub:E⊆ range X)
    (hz: ∀ p∈ P,z p≤1): ∑ k∈ E,price P z (k+1)≤ E.card*(Real.log X/Real.log 2):=by
  calc
    _≤ ∑ _k∈ E,(Real.log X/Real.log 2):=sum_le_sum fun k hk =>
      price_log_bound P z (k+1) X (by omega) (mem_range.mp (sub hk)) hz
    _=_:=by simp
theorem saturated_budget (P A:Finset ℕ) (z y:ℕ→ℝ) (s X:ℕ)
    (sub:A⊆ range X) (hz: ∀ p∈ P,0≤ z p∧z p≤1)
    (box: ∀ k < X,0≤ y k∧y k≤1)
    (feasible: ∀ p∈ P,(∑ k∈ A,((k+1).factorization p:ℝ)) ≤
      ∑ k∈ range X,y k*(s+k+1).factorization p)
    (equal: ∑ k∈ range X,y k=(∑ k∈ A,price P z (k+1)) -
      ∑ k∈ range X,P75.hinge 1 (price P z (s+k+1))) :
    ((saturated P z s X).card:ℝ)≤ ∑ k∈ saturated P z s X,price P z (s+k+1) ∧
      ∑ k∈ saturated P z s X,price P z (s+k+1)≤ A.card*(Real.log X/Real.log 2):=by
  have swap:(∑ k∈ A,price P z (k+1)) =
      ∑ p∈ P,z p*(∑ k∈ A,((k+1).factorization p:ℝ)):=by
    simp only [price,mul_sum]
    rw [sum_comm]
  have cap:=P12.saturation_count P z s X _ y (fun p hp=>(hz p hp).1) box feasible (swap ▸ equal)
  rw [P12.saturated_price]
  have pos:0≤ ∑ k∈ range X,P75.hinge 1 (price P z (s+k+1)) :=
    sum_nonneg fun _ _=>le_max_right ..
  constructor
  · linarith
  · linarith [exception_price P A z X sub (fun p hp=>(hz p hp).2)]
theorem irregular_price (P:Finset ℕ) (z:ℕ→ℝ) (X R t:ℕ) (c L:ℝ)
    (hx:0 < X) (hc:0≤ c) (hz: ∀ p∈ P,z p≤1)
    (distinct_cut:c*reciprocal (primesTo X)+4*L≤ R*Real.log (1+c))
    (repeat_cut:4*L≤ t*Real.log 2) (size:Real.log X≤ Real.exp L) :
    ∑ k∈ irregular X R (R+2*t),price P z (k+1) ≤
      (X*Real.exp (-L)) * ((2/Real.log 2)*Real.exp (-2*L)):=by
  have lpos:0 < Real.log 2:=Real.log_pos (by norm_num)
  have lx:0≤ Real.log X:=Real.log_nonneg (by exact_mod_cast hx)
  have card:=irregular_exponential X R t c L hc distinct_cut repeat_cut
  have cost:=exception_price P (irregular X R (R+2*t)) z X (filter_subset ..) hz
  calc
    _≤(2*X*Real.exp (-4*L))*(Real.exp L/Real.log 2) :=
      cost.trans (mul_le_mul card (div_le_div_of_nonneg_right size lpos.le)
        (div_nonneg lx lpos.le) (by positivity))
    _=_:=by
      have ee:Real.exp (-4*L)*Real.exp L=Real.exp (-L)*Real.exp (-2*L):=by
        rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
      calc
        _=(2*X/Real.log 2)*(Real.exp (-4*L)*Real.exp L):=by ring
        _=_:=by rw [ee]; ring
theorem choose_cutoffs (P:Finset ℕ) (z:ℕ→ℝ) (X:ℕ) (L α:ℝ)
    (hx:0 < X) (hL:0≤ L) (hα:0 < α) (hz: ∀ p∈ P,z p≤1)
    (mass:(Real.exp (5/α)-1)*reciprocal (primesTo X)≤ L)
    (size:Real.log X≤ Real.exp L) :
    ∃ R N:ℕ,(R:ℝ)≤α*L+1∧(N:ℝ)≤α*L + 8*L/Real.log 2 + 3 ∧
      ∑ k∈ irregular X R N,price P z (k+1) ≤
        (X*Real.exp (-L)) * ((2/Real.log 2)*Real.exp (-2*L)):=by
  let R:= ⌈α*L⌉₊
  let t:= ⌈4*L/Real.log 2⌉₊
  have lp:0 < Real.log 2:=Real.log_pos (by norm_num)
  have loR:α*L≤ R:=Nat.le_ceil _
  have lot:4*L/Real.log 2≤ t:=Nat.le_ceil _
  have hiR:=Nat.ceil_lt_add_one (mul_nonneg hα.le hL)
  have hit:=Nat.ceil_lt_add_one (show 0≤4*L/Real.log 2 by positivity)
  change (R:ℝ) < _ at hiR
  change (t:ℝ) < _ at hit
  refine ⟨R,R+2*t,hiR.le,?_,?_⟩
  · push_cast
    simp only [div_eq_mul_inv] at hit ⊢
    linarith
  · apply irregular_price P z X R t (Real.exp (5/α)-1) L hx _ hz _ ((div_le_iff₀ lp).mp lot) size
    · exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
    · rw [show 1+(Real.exp (5/α)-1)=Real.exp (5/α) by ring,Real.log_exp]
      have bound:=mul_le_mul_of_nonneg_right loR (by positivity:(0:ℝ)≤5/α)
      have prod:α*L*(5/α)=5*L:=by field_simp [hα.ne']
      linarith
end P74.P33
end
section
namespace P74.P34
open Finset P17 P14 P10 P2 P0
noncomputable section
def weight (P:Finset ℕ) (z:ℕ→ℝ) (n:ℕ):= ∏ p∈ P,(1+z p/2)^n.factorization p
private theorem strip (P:Finset ℕ) (z:ℕ→ℝ) (p j X:ℕ) (hp:Nat.Prime p) (fresh:p ∉ P) :
    (∑ n∈(Icc 1 X).filter (fun n=>p^j∣ n),weight P z n) =
      ∑ k∈ Icc 1 (X/p^j),weight P z k:=by
  let d:=p^j
  have pos:0 < d:=pow_pos hp.pos _
  have eqn:(Icc 1 X).filter (fun n=>p^j∣ n)=(Icc 1 (X/d)).image (fun k=>d*k):=by
    ext n
    constructor
    · intro h
      obtain ⟨h,div⟩:=mem_filter.mp h
      obtain ⟨k,eq⟩:=div
      refine mem_image.mpr ⟨k,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le pos).mpr ?_⟩,eq.symm⟩
      · by_contra! zero; simp [show k=0 by omega] at eq; have:=(mem_Icc.mp h).1; omega
      · change n=d*k at eq; rw [Nat.mul_comm k d,←eq]; exact (mem_Icc.mp h).2
    · intro h
      obtain ⟨k,hk,rfl⟩:=mem_image.mp h
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pos (mem_Icc.mp hk).1,
        by simpa [Nat.mul_comm d k] using (Nat.le_div_iff_mul_le pos).mp (mem_Icc.mp hk).2⟩,dvd_mul_right ..⟩
  rw [eqn,sum_image (fun a _ b _ h=>Nat.eq_of_mul_eq_mul_left pos h)]
  apply sum_congr rfl; intro k hk
  apply prod_congr rfl; intro q hq
  have ne:q ≠ p:=fun e=>fresh (e ▸ hq)
  have kn:k ≠ 0:=Nat.ne_of_gt (mem_Icc.mp hk).1
  rw [Nat.factorization_mul pos.ne' kn,Finsupp.add_apply]
  simp [d,hp.factorization_pow,Finsupp.single_eq_of_ne ne]
private theorem expansion (a:ℝ) (p n X:ℕ) (hp:Nat.Prime p) (nz:n ≠ 0) (le:n≤ X) :
    a^n.factorization p=1+(a-1)*∑ j∈ range X,if p^(j+1)∣ n then a^j else 0:=by
  have fit:=Nat.factorization_le_of_le_pow (p:=p) (le.trans (Nat.lt_pow_self hp.one_lt).le)
  have eqn:(range X).filter (fun j=>p^(j+1)∣ n)=range (n.factorization p):=by
    ext j; simp only [mem_filter,mem_range,hp.pow_dvd_iff_le_factorization nz]; omega
  rw [←sum_filter,eqn]
  linarith only [geom_sum_mul a (n.factorization p)]
theorem moment (P:Finset ℕ) (z:ℕ→ℝ) (X:ℕ) (hp: ∀ p∈ P,Nat.Prime p)
    (hz: ∀ p∈ P,0≤ z p∧z p≤1) :
    ∑ n∈ Icc 1 X,weight P z n≤ X*Real.exp (2*mean P z):=by
  classical
  induction P using Finset.induction_on generalizing X with
  | empty=>simp [weight,mean]
  | @insert p P fresh ih =>
    have pp:=hp p (mem_insert_self ..)
    have cap:=hz p (mem_insert_self ..)
    have step (x:ℕ):=ih x (fun q h=>hp q (mem_insert_of_mem h)) (fun q h=>hz q (mem_insert_of_mem h))
    let a:=1+z p/2
    let C:=Real.exp (2*mean P z)
    have cp:0≤ C:=(Real.exp_pos _).le
    have an:0≤ a-1:=by dsimp [a]; linarith
    have ap:0 < a:=by linarith
    have pr:(2:ℝ)≤ p:=by exact_mod_cast pp.two_le
    have pos:(0:ℝ) < p:=by linarith
    have gap:0 < (p:ℝ)-a:=by dsimp [a]; linarith
    have ident (n) (hn:n∈ Icc 1 X):weight (insert p P) z n =
        weight P z n+(a-1)*∑ j∈ range X,if p^(j+1)∣ n then a^j*weight P z n else 0:=by
      rw [weight,prod_insert fresh]
      change a^n.factorization p * weight P z n=_
      rw [expansion a p n X pp (by have:=(mem_Icc.mp hn).1; omega) (mem_Icc.mp hn).2]
      simp [add_mul,mul_assoc,sum_mul,ite_mul]
    have row (j:ℕ):(∑ n∈ Icc 1 X,if p^(j+1)∣ n then a^j*weight P z n else 0) ≤
        (a/(p:ℝ))^j*((X:ℝ)/p*C):=by
      rw [←sum_filter,←mul_sum,strip P z p (j+1) X pp fresh]
      have est:=(step (X/p^(j+1))).trans (mul_le_mul_of_nonneg_right (Nat.cast_div_le ..) cp)
      apply (mul_le_mul_of_nonneg_left est (pow_nonneg ap.le j)).trans_eq
      dsimp [C]; push_cast; rw [div_pow,pow_succ]; field_simp
    have total:=sum_le_sum (s:=range X) (fun j _=>row j)
    rw [←sum_mul] at total
    let r:=a/(p:ℝ)
    have rn:0≤ r:=by dsimp [r]; positivity
    have below:r < 1:=(div_lt_one pos).mpr (by linarith)
    have geo:(∑ j∈ range X,r^j)≤1/(1-r):=by
      apply (le_div_iff₀ (sub_pos.mpr below)).mpr
      linarith only [geom_sum_mul r X,pow_nonneg rn X]
    have chord:(a-1)/(p-a)≤2*z p*(1/p):=by
      apply (div_le_iff₀ gap).mpr
      rw [mul_one_div,div_mul_eq_mul_div,le_div_iff₀ pos]
      have v:=mul_le_mul_of_nonneg_left pr cap.1
      dsimp [a]; nlinarith only [v,mul_le_mul_of_nonneg_left cap.2 cap.1]
    have bound:=total.trans (mul_le_mul_of_nonneg_right geo (by positivity:0≤(X:ℝ)/p*C))
    have expb:=Real.add_one_le_exp (2*z p*(1/p))
    have h:(X:ℝ)*C+(a-1)*(1/(1-r)*(X/p*C))=X*C*(1+(a-1)/(p-a)):=by
      dsimp [r]; field_simp
    rw [sum_congr rfl ident,sum_add_distrib,←mul_sum]
    conv_lhs=>rhs; rhs; rw [sum_comm]
    apply (add_le_add (step X) (mul_le_mul_of_nonneg_left bound an)).trans
    rw [h,mean,sum_insert fresh,mul_add (2:ℝ),Real.exp_add]
    have e:=mul_le_mul_of_nonneg_left (show 1+(a-1)/(p-a)≤ Real.exp (2*z p*(1/p)) by linarith)
      (by positivity:0≤(X:ℝ)*C)
    simpa only [C,mean,mul_assoc,mul_comm,mul_left_comm] using e
private theorem dominated (P:Finset ℕ) (z:ℕ→ℝ) (n:ℕ) (hz: ∀ p∈ P,0≤ z p∧z p≤1) :
    Real.exp (price P z n/4)≤ weight P z n:=by
  have lin:price P z n/4= ∑ p∈ P,(n.factorization p:ℝ)*(z p/4):=by
    simp only [price,sum_div]; apply sum_congr rfl; intro p _; ring
  rw [lin,Real.exp_sum]
  apply prod_le_prod (fun _ _=>(Real.exp_pos _).le)
  intro p pm
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  have pos:0 < 1+z p/2:=by linarith [(hz p pm).1]
  rw [←Real.exp_log pos]; apply Real.exp_le_exp.mpr
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos pos)
  rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ pos]
  nlinarith [(hz p pm).1,mul_le_mul_of_nonneg_left (hz p pm).2 (hz p pm).1]
theorem excess_tail (P:Finset ℕ) (z:ℕ→ℝ) (X:ℕ) (H:ℝ)
    (hp: ∀ p∈ P,Nat.Prime p) (hz: ∀ p∈ P,0≤ z p∧z p≤1) :
    ∑ k∈ range X,P75.hinge H (price P z (k+1)) ≤
      4*X*Real.exp (2*mean P z-H/4):=by
  have point (k):P75.hinge H (price P z (k+1)) ≤
      4*(weight P z (k+1)/Real.exp (H/4)):=by
    have h:=Real.add_one_le_exp (price P z (k+1)/4-H/4)
    rw [Real.exp_sub] at h
    have pay:=div_le_div_of_nonneg_right (dominated P z (k+1) hz) (Real.exp_pos (H/4)).le
    apply max_le
    · linarith
    · have pos:=(Real.exp_pos _).le.trans (dominated P z (k+1) hz)
      positivity
  have sum:=sum_le_sum (fun k (_:k∈ range X)=>point k)
  rw [←mul_sum,←sum_div] at sum
  have shift: ∑ k∈ range X,weight P z (k+1)= ∑ n∈ Icc 1 X,weight P z n:=by
    apply sum_bij (fun k _=>k+1)
    · intro k km; exact mem_Icc.mpr ⟨by omega,mem_range.mp km⟩
    · intro _ _ _ _ eqn; omega
    · intro n nm
      obtain ⟨lo,hi⟩:=mem_Icc.mp nm
      exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
    · intro _ _; rfl
  rw [shift] at sum
  calc
    _≤_:=sum
    _≤4*((X*Real.exp (2*mean P z))/Real.exp (H/4)):=by
      gcongr
      exact moment P z X hp hz
    _=_:=by rw [Real.exp_sub]; ring
theorem subset_price (P A:Finset ℕ) (z:ℕ→ℝ) (X:ℕ) (hp: ∀ p∈ P,Nat.Prime p)
    (hz: ∀ p∈ P,0≤ z p∧z p≤1) (sub:A⊆ range X) (ne:A.Nonempty) :
    ∑ k∈ A,price P z (k+1)≤4*A.card*(2*mean P z+Real.log ((X:ℝ)/A.card)):=by
  let m:ℝ:=A.card
  let W:=2*mean P z
  let t:=W+Real.log ((X:ℝ)/m)
  have mp:0 < m:=by dsimp [m]; exact_mod_cast ne.card_pos
  have xp:(0:ℝ) < X:=by exact_mod_cast ne.card_pos.trans_le ((card_le_card sub).trans_eq (card_range _))
  have tp:Real.exp t=Real.exp W * (X/m):=by rw [Real.exp_add,Real.exp_log (div_pos xp mp)]
  have tangent (k):price P z (k+1)/4≤ t-1+weight P z (k+1)/Real.exp t:=by
    have h:=Real.add_one_le_exp (price P z (k+1)/4-t)
    rw [Real.exp_sub] at h
    linarith only [h,div_le_div_of_nonneg_right (dominated P z (k+1) hz) (Real.exp_pos t).le]
  let I:=A.image (·+1)
  have ins:I⊆ Icc 1 X:=by
    intro n h; obtain ⟨k,hk,rfl⟩:=mem_image.mp h
    exact mem_Icc.mpr ⟨by omega,mem_range.mp (sub hk)⟩
  have charge:(∑ k∈ A,weight P z (k+1))≤ X*Real.exp W:=by
    have bound:=(sum_le_sum_of_subset_of_nonneg (f:=weight P z) ins (by
      intro n _ _; exact prod_nonneg (fun p hp=>pow_nonneg (by linarith [(hz p hp).1]) _))).trans (moment P z X hp hz)
    simpa only [I,sum_image (fun a _ b _ h=>Nat.add_right_cancel h)] using bound
  have sum:=sum_le_sum (fun k (_:k∈ A)=>tangent k)
  simp only [←sum_div,sum_add_distrib,sum_const,nsmul_eq_mul] at sum
  have norm:X*Real.exp W /Real.exp t=m:=by rw [tp]; field_simp
  have lim:=(div_le_div_of_nonneg_right charge (Real.exp_pos t).le).trans_eq norm
  change _≤4*m*t
  change _≤ m*(t-1)+_ at sum
  linarith only [sum,lim]
theorem price_of_card_bound (P B:Finset ℕ) (z:ℕ→ℝ) (X:ℕ) (Y:ℝ) (hy:1≤ Y)
    (hp: ∀ p∈ P,Nat.Prime p) (hz: ∀ p∈ P,0≤ z p∧z p≤1)
    (sub:B⊆ range X) (small:(B.card:ℝ)≤ X/Y) :
    ∑ k∈ B,price P z (k+1)≤4*((X:ℝ)/Y)*(2*mean P z + Real.log Y + 1):=by
  have mn:0≤ mean P z:=sum_nonneg (fun p pm=>mul_nonneg (hz p pm).1 (by positivity))
  have ly:0≤ Real.log Y:=Real.log_nonneg hy
  have yn:(0:ℝ)<Y:=by linarith
  by_cases ne:B.Nonempty
  · have bn:0 < (B.card:ℝ):=by exact_mod_cast ne.card_pos
    have xp:0 < (X:ℝ):=by
      exact_mod_cast ne.card_pos.trans_le (show B.card≤ X by simpa using card_le_card sub)
    let t:=(X:ℝ)/Y/B.card
    have tp:0 < t:=by dsimp [t]; positivity
    have logeq:Real.log ((X:ℝ)/B.card)=Real.log Y + Real.log t:=by
      rw [←Real.log_mul yn.ne' tp.ne']; congr 1; dsimp [t]; field_simp
    have idn:(B.card:ℝ)*t=X/Y:=by dsimp [t]; field_simp
    have extra:=mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos tp) bn.le
    have main:=mul_le_mul_of_nonneg_right small (show 0≤2*mean P z + Real.log Y by linarith)
    have h:=subset_price P B z X hp hz sub ne
    rw [logeq] at h
    change (∑ k∈ B,price P z (k+1))≤_
    nlinarith only [extra,main,idn,h,bn.le]
  · have emp:=not_nonempty_iff_eq_empty.mp ne
    change (∑ k∈ B,price P z (k+1))≤_
    rw [emp,sum_empty]; positivity
theorem pool_degree_price (P Q:Finset ℕ) (z:ℕ→ℝ) (X R:ℕ) (c Y:ℝ)
    (hp: ∀ p∈ P,Nat.Prime p) (hz: ∀ p∈ P,0≤ z p∧z p≤1)
    (hq: ∀ p∈ Q,Nat.Prime p) (hc:0≤ c) (hy:1≤ Y)
    (scale:Y * Real.exp (c * reciprocal Q)≤(1+c)^R) :
    let B:=(range X).filter (fun k=>R < (Q ∩ (k+1).primeFactors).card)
    ∑ k∈ B,price P z (k+1)≤4*(X/Y)*(2*mean P z + Real.log Y + 1):=by
  let B:=(range X).filter (fun k=>R < (Q ∩ (k+1).primeFactors).card)
  apply price_of_card_bound P B z X Y hy hp hz (filter_subset ..)
  apply (le_div_iff₀ (by linarith:0<Y)).mpr
  apply le_of_mul_le_mul_right _ (Real.exp_pos (c * reciprocal Q))
  have bound:=P33.pool_tail Q hq X R c hc
  change (B.card:ℝ) * _≤_ at bound
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg B.card)).trans bound
end
end P74.P34
end
section
namespace P74.P35
open Finset P27 P20 P8 P19 P23 P2
open P10
noncomputable section
theorem union_count (P F:Finset ℕ) (Y X:ℕ) (L:ℝ) (large:100≤ L)
    (hy:2≤ Y) (pp: ∀ p∈ P,Nat.Prime p∧p≤ Y)
    (pos: ∀ h∈ F,0<h) (rough: ∀ h∈ F, ∀ p∈ P, ¬p∣ h)
    (room: ∀ h∈ F,100*L*Real.log Y≤ Real.log ((X/h:ℕ):ℝ))
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)] :
    ((F.biUnion (fun h=>classSites (fun n=>part P n∈ B) h 0 X)).card:ℝ) ≤
      (probability P B+Real.exp (-4*L))*X*reciprocal F:=by
  let C:=fun n=>part P n∈ B
  let β:=probability P B
  let ξ:=Real.exp (-4*L)
  have bn:=(probability_bounds P B (fun p pm=>(pp p pm).1)).1
  change 0≤β at bn
  have non:0≤β+ξ:=add_nonneg bn (Real.exp_pos _).le
  have each (h) (hm:h∈ F):((classSites C h 0 X).card:ℝ)≤(β+ξ)*X*(1/h):=by
    have cnt:=quotient_count C h 0 X (pos h hm) (fun n hn=>by
      dsimp [C]; rw [rough_invariance P h n (pos h hm).ne' hn.ne' (rough h hm)])
    have est:=(abs_le.mp (ioc P Y 0 (X/h) L large hy pp (by simpa using room h hm) B)).2
    simp only [Nat.card_Ioc,Nat.sub_zero] at est
    simp only [Nat.zero_div,zero_add] at cnt
    rw [cnt]
    have scale:=mul_le_mul_of_nonneg_left (Nat.cast_div_le (α:=ℝ) (m:=X) (n:=h)) non
    change _ - β*((X/h:ℕ):ℝ)≤ξ*((X/h:ℕ):ℝ) at est
    change _≤(β+ξ)*X*(1/h)
    change (((Ioc 0 (X/h)).filter C).card:ℝ) - β*((X/h:ℕ):ℝ)≤ξ*((X/h:ℕ):ℝ) at est
    rw [mul_assoc,mul_one_div]
    exact (by linarith only [est]:_≤(β+ξ)*((X/h:ℕ):ℝ)).trans scale
  have total:=sum_le_sum each
  rw [←mul_sum] at total
  exact (Nat.cast_le.mpr (card_biUnion_le (s:=F) (t:=fun h=>classSites C h 0 X)) |>.trans
    (by simpa [β,ξ,reciprocal] using total))
theorem unconditional (U Q:Finset ℕ) (z v:ℕ→ℝ) (s X N:ℕ)
    (qz:Q⊆ U) (qp: ∀ p∈ Q,Nat.Prime p) (zn: ∀ p∈ U,0≤ z p)
    (cap: ∀ p∈ Q,v p≤ z p) :
    ((X:ℝ)/4)*reciprocal (familySet Q v 1 X N) ≤
      (saturated U z s X).card*Real.exp (16*(N+reciprocal Q+1)):=by
  let F:=familySet Q v 1 X N
  let K:= ⌈4*(2*(N:ℝ)+reciprocal Q+1)⌉₊
  have pos (h) (hm:h∈ F):=(mem_Icc.mp (mem_filter.mp hm).1).1
  have sm (h) (hm:h∈ F):=(mem_Icc.mp (mem_filter.mp hm).1).2
  have supp (h) (hm:h∈ F):=(mem_filter.mp hm).2.2.1
  have degree (h) (hm:h∈ F):=(mem_filter.mp hm).2.1
  have ch:=forced U ∅ Q z v 1 s X N (empty_subset _) qz (by simp) zn cap
    Set.univ (fun _ _=>by simp [price])
  have raw:=P21.retained_mass F (saturated U z s X) (fun h=>retained Q s X h K)
    ((X:ℝ)/4) ((K+N).choose N) (by
      intro h hm k km
      obtain ⟨inside,_⟩:=mem_filter.mp km
      obtain ⟨idx,dv⟩:=mem_filter.mp inside
      exact ch h hm (mem_filter.mpr ⟨idx,dv,Set.mem_univ _⟩)) (by
      intro h hm
      have n:h.primeFactors.card≤ N:=(List.toFinset_card_le _).trans (degree h hm)
      have hi:(h.primeFactors.card:ℝ)≤ N:=by exact_mod_cast n
      have cut:=Nat.le_ceil (4*(2*(N:ℝ)+reciprocal Q+1))
      have cnt:=retained_count Q s X h K qp (pos h hm) (sm h hm) (by dsimp [K]; linarith)
      convert cnt using 1; ring) (fun k _=>retained_multiplicity Q F s X k K N qp pos supp degree)
  apply raw.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have M:0≤ reciprocal Q:=sum_nonneg fun _ _=>by positivity
  have kh:(K:ℝ)≤4*(2*(N:ℝ)+reciprocal Q+1)+1:=(Nat.ceil_lt_add_one (by positivity)).le
  have choose:(((K+N).choose N):ℝ)≤(2:ℝ)^(K+N):=by exact_mod_cast Nat.choose_le_two_pow (K+N) N
  apply choose.trans
  rw [←Real.exp_log (by norm_num:(0:ℝ)<2),←Real.exp_nat_mul,Real.exp_le_exp]
  have le:=mul_le_mul_of_nonneg_left (show Real.log 2≤1 by linarith only [Real.log_two_lt_d9])
    (Nat.cast_nonneg (α:=ℝ) (K+N))
  push_cast at le ⊢
  linarith only [le,kh,M,Nat.cast_nonneg (α:=ℝ) N]
theorem sources (U P Q A:Finset ℕ) (z v:ℕ→ℝ) (D L:ℝ) (Y Z s X N:ℕ)
    (large:100≤ L) (hy:2≤ Y) (zp:0<Z) (long:100*L*Real.log Y≤ Real.log Z)
    (pp: ∀ p∈ P,Nat.Prime p∧p≤ Y) (qz:Q⊆ U)
    (qp: ∀ p∈ Q,Nat.Prime p∧p∉P∧Z≤ p)
    (zn: ∀ p∈ U,0≤ z p) (cap: ∀ p∈ Q,v p≤ z p) (clip: ∀ p∈ Q,v p≤ D)
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (inside: ∀ k∈ A,k<X∧part P (k+1)∈ B)
    (labels: ∀ k∈ A, ∃ q∈ Q, ∃ S⊆ Q,(∀ p∈ S,p<q)∧S.card≤ N ∧
      q*(∏ p∈ S,p)∣ k+1∧1+D < (∑ p∈ S,v p)+v q) :
    (A.card:ℝ)≤4*(probability P B + Real.exp (-4*L))*
      (saturated U z s X).card*Real.exp (16*(N+reciprocal Q+1)):=by
  let F:=familySet Q v 1 X N
  let rows:=fun h=>classSites (fun n=>part P n∈ B) h 0 X
  have inc:A⊆ F.biUnion rows:=by
    intro k km
    obtain ⟨idx,bin⟩:=inside k km
    obtain ⟨q,qm,S,sub,order,len,dv,ex⟩:=labels k km
    have witness:=product_witness Q S v 1 X N q (qp q qm).1 (fun p pm=>(qp p (sub pm)).1)
      sub order len ((Nat.le_of_dvd (by omega) dv).trans (by omega)) (by linarith [clip q qm])
    exact mem_biUnion.mpr ⟨_,witness,mem_filter.mpr ⟨mem_range.mpr idx,by simpa using (dvd_mul_left _ q).trans dv,by simpa using bin⟩⟩
  have mu:=union_count P F Y X L large hy pp (fun h hm=>(mem_Icc.mp (mem_filter.mp hm).1).1) (by
    intro h hm p pm dv
    have pf:=Nat.mem_primeFactors.mpr ⟨(pp p pm).1,dv,Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hm).1).1⟩
    exact (qp p (mem_filter.mp ((mem_filter.mp hm).2.2.1 pf)).1).2.1 pm) (by
    intro h hm
    obtain ⟨rangeH,_,supp,gt⟩:=mem_filter.mp hm
    have ex:h.primeFactors.Nonempty:=by
      by_contra! no; norm_num [no] at gt
    obtain ⟨p,pm⟩:=ex
    obtain ⟨qm,size⟩:=mem_filter.mp (supp pm)
    have le:=(qp p qm).2.2.trans ((Nat.le_div_iff_mul_le (mem_Icc.mp rangeH).1).mpr
      (by simpa [Nat.mul_comm] using size))
    exact long.trans (Real.log_le_log (by exact_mod_cast zp) (by exact_mod_cast le))) B
  have charged:=unconditional U Q z v s X N qz (fun p pm=>(qp p pm).1) zn cap
  have non:=add_nonneg (probability_bounds P B (fun p pm=>(pp p pm).1)).1 (Real.exp_pos (-4*L)).le
  have cnt:(A.card:ℝ)≤(F.biUnion rows).card:=by exact_mod_cast card_le_card inc
  change ((F.biUnion rows).card:ℝ)≤_*X*reciprocal F at mu
  change ((X:ℝ)/4)*reciprocal F≤_ at charged
  nlinarith only [cnt,mu,mul_le_mul_of_nonneg_left charged non]
end
end P74.P35
end
section
namespace P74.P36
open Finset P2 P27 P22 P10
open P34 P14
noncomputable section
theorem rough_total (Q A:Finset ℕ) (z:ℕ→ℝ) (X Z N J:ℕ) (ε r c W Y:ℝ)
    (inside:A⊆ range X) (zp:0<Z) (qp: ∀ p∈ Q,Nat.Prime p∧Z<p∧p≤ X)
    (hz: ∀ p∈ Q,0≤ z p∧z p≤1)
    (hJ:0<J) (ep:0≤ε) (small:ε≤1) (budget:5≤ J*ε)
    (cp:0≤ c) (wp:1≤ W) (degree:W*Real.exp (c*reciprocal Q)≤(1+c)^N)
    (yp:1≤ Y) (short:Y≤ Z) (exc:((exceptions (familySet Q z 1 X N) X J r).card:ℝ)≤ X/Y)
    (finish:reciprocal (familySet Q z 1 X N)< r^J) :
    (∑ k∈ A,price Q z (k+1))≤(3+ε)*A.card +
      4*(X/W)*(2*mean Q z+Real.log W+1) +
      4*(X/Y)*(2*mean Q z+Real.log Y+1) +
      4*(X/Y)*(2*mean Q z+Real.log Y+1):=by
  classical
  let V:=fun k=>price Q z (k+1)
  let E:=exceptions (familySet Q z 1 X N) X J r
  let G:=(range X).filter (fun k=>N<(Q ∩ (k+1).primeFactors).card)
  let R:=(range X).filter (fun k=> ∃ p∈ Q,2≤(k+1).factorization p)
  have nn (k):0≤ V k:=sum_nonneg fun p pm=>mul_nonneg (hz p pm).1 (Nat.cast_nonneg _)
  let charge:=fun (T:Finset ℕ) k=>if k∈ T then V k else 0
  have ch (T:Finset ℕ) (k):0≤ charge T k:=by dsimp [charge]; split <;> simp [nn]
  have point (k) (km:k∈ A):V k≤3+ε+charge G k+charge E k+charge R k:=by
    by_cases g:k∈ G
    · have a:=ch E k; have b:=ch R k
      rw [show charge G k=V k by simp [charge,g]]; linarith
    by_cases e:k∈ E
    · have a:=ch G k; have b:=ch R k
      rw [show charge E k=V k by simp [charge,e]]; linarith
    by_cases rep:k∈ R
    · have a:=ch G k; have b:=ch E k
      rw [show charge R k=V k by simp [charge,rep]]; linarith
    have deg:(Q ∩ (k+1).primeFactors).card≤ N:=le_of_not_gt (fun h=>g (mem_filter.mpr ⟨inside km,h⟩))
    have low:=source_price Q z ε r X k N J (mem_range.mp (inside km)) hJ ep small budget
      (fun p pm=>(hz p pm).1) (fun p pm=>(hz p pm).2) deg finish e
    have eqn:V k= ∑ p∈ Q ∩ (k+1).primeFactors,z p:=by
      unfold V price
      rw [←filter_mem_eq_inter,sum_filter]
      apply sum_congr rfl
      intro p pm
      have le:(k+1).factorization p≤1:=by
        by_contra! h; exact rep (mem_filter.mpr ⟨inside km,p,pm,h⟩)
      split_ifs with pf
      · have one:=((qp p pm).1.dvd_iff_one_le_factorization (by omega:k+1≠0)).mp (Nat.mem_primeFactors.mp pf).2.1
        simp [le_antisymm le one]
      · have no:(k+1).factorization p=0:=Finsupp.notMem_support_iff.mp pf
        simp [no]
    simpa [charge,g,e,rep,eqn] using low
  have collect (T:Finset ℕ) (upper:ℝ) (b: ∑ k∈ range X ∩ T,V k≤ upper) :
      ∑ k∈ A,charge T k≤ upper:=by
    apply le_trans _ b
    rw [←filter_mem_eq_inter,sum_filter]
    exact sum_le_sum_of_subset_of_nonneg inside (fun k _ _=>ch T k)
  have gsum:=pool_degree_price Q Q z X N c W (fun p pm=>(qp p pm).1) hz
    (fun p pm=>(qp p pm).1) cp wp degree
  have inc:R⊆ P33.squareHits X Z:=by
    intro k km
    obtain ⟨idx,p,pm,dbl⟩:=mem_filter.mp km
    obtain ⟨prime,low,hi⟩:=qp p pm
    have key:p-1+1=p:=by omega
    refine mem_biUnion.mpr ⟨p-1,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨idx,?_⟩⟩
    rw [key]
    exact (prime.pow_dvd_iff_le_factorization (by omega)).mpr dbl
  have cardR:=(by exact_mod_cast card_le_card inc:(R.card:ℝ)≤(P33.squareHits X Z).card).trans
    ((P33.square_tail X Z zp).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) short))
  have rsum:=price_of_card_bound Q R z X Y yp (fun p pm=>(qp p pm).1) hz (filter_subset ..) cardR
  have esum:=price_of_card_bound Q (range X ∩ E) z X Y yp (fun p pm=>(qp p pm).1) hz inter_subset_left
    ((by exact_mod_cast card_le_card (inter_subset_right (s₁:=range X) (s₂:=E)):_≤(E.card:ℝ)).trans exc)
  have g':=(collect G (∑ k∈ G,V k) (by rw [inter_eq_right.mpr (filter_subset ..)])).trans gsum
  have r':=(collect R (∑ k∈ R,V k) (by rw [inter_eq_right.mpr (filter_subset ..)])).trans rsum
  have e':=collect E _ esum
  have sum:=sum_le_sum point
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at sum
  change ∑ k∈ A,V k≤_
  linarith only [sum,g',r',e']
def above (U:Finset ℕ) (n k:ℕ):=U.filter fun p=>P26.cutoff (n-k)<p
theorem cheap_band (U A:Finset ℕ) (z:ℕ→ℝ) (n j k:ℕ) (L l fee:ℝ)
    (chain:P26.Chain 128 L l j k) (pos:0<j)
    (top: ∀ p∈ U,p≤ P26.cutoff n)
    (total: ∑ t∈ A,price (above U n k) z (t+1)≤ j*fee) :
    ∃ a b:ℕ,b≤ k∧Nonempty (P26.Step 128 L l a b) ∧
      (∑ t∈ A,price (above U n b \ above U n a) z (t+1))≤ fee:=by
  let f:=fun k=> ∑ t∈ A,price (above U n k) z (t+1)
  have em:above U n 0=∅ := eq_empty_iff_forall_notMem.mpr fun p pm =>
    (mem_filter.mp pm).2.not_ge (by simpa using top p (mem_filter.mp pm).1)
  have zero:f 0=0:=by simp [f,em,price]
  obtain ⟨a,b,le,step,diff⟩:=P26.cheap chain pos f fee (by simpa [zero,f] using total)
  refine ⟨a,b,le,step,?_⟩
  obtain ⟨st⟩:=step
  have sub:above U n a⊆ above U n b:=by
    intro p pm
    obtain ⟨inU,gt⟩:=mem_filter.mp pm
    apply mem_filter.mpr ⟨inU,lt_of_le_of_lt ?_ gt⟩
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left st.step.le n))
  have eqn (t:ℕ):=sum_sdiff (f:=fun p=>z p*((t+1).factorization p)) sub
  have summed:=sum_congr (s₁:=A) rfl (fun t _=>eqn t)
  rw [sum_add_distrib] at summed
  change (∑ t∈ A,price _ z (t+1))+f a=f b at summed
  linarith only [diff,summed]
theorem terminal (U Q A:Finset ℕ) (z:ℕ→ℝ) (X Z N J s:ℕ) (L m T ε c Y:ℝ)
    (large:8≤ T) (mp:0< m) (inside:A⊆ range X) (zp:0<Z) (sub:Q⊆ U)
    (qp: ∀ p∈ Q,Nat.Prime p∧Z<p∧p≤ X) (hz: ∀ p∈ U,0≤ z p∧z p≤1)
    (hJ:0<J) (ep:0≤ε) (small:ε≤1) (budget:5≤ J*ε)
    (rank:Real.exp (32*(N+reciprocal Q+1))≤ T) (choose:((2*N).choose N:ℝ)≤ T)
    (sat:((saturated U z s X).card:ℝ)≤ m*T) (room:m*T^(12*J+40)≤ X)
    (cp:0≤ c) (yp:1≤ Y) (short:Y≤ Z) (wy:Y≤ Real.exp (3*L))
    (degree:Real.exp (3*L)*Real.exp (c*reciprocal Q)≤(1+c)^N)
    (cardRoom:J*m/T^3≤ X/Y)
    (negligible:12*(X/Y)*(2*mean Q z+Real.log Y+1)≤ m) :
    (∑ k∈ A,price Q z (k+1))≤(3+ε)*A.card+m:=by
  let F:=familySet Q z 1 X N
  have raw:=P35.unconditional U Q z z s X N sub (fun p pm=>(qp p pm).1) (fun p pm=>(hz p pm).1)
    (fun _ _=>le_rfl)
  have mn:0≤ reciprocal Q:=sum_nonneg fun _ _=>by positivity
  have fh:0≤(X:ℝ)*reciprocal F:=mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _=>by positivity)
  have rp:Real.exp (16*(N+reciprocal Q+1))≤ T :=
    (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) N])).trans rank
  have costs:=P32.frequent Q z 1 T 1 m _ X N J large mp
    (by simpa using one_div_le_one_div_of_le (by norm_num:(0:ℝ)<1) (one_le_pow₀ (by linarith:1≤ T) (n:=4)))
    sat (by
      have h:=raw.trans (mul_le_mul_of_nonneg_left rp (Nat.cast_nonneg _))
      change ((X:ℝ)/4)*reciprocal F≤_ at h
      linarith only [h,fh]) choose room
  have sum:=rough_total Q A z X Z N J ε (1/T^12) c Y Y inside zp qp (fun p pm=>hz p (sub pm))
    hJ ep small budget cp yp ((mul_le_mul_of_nonneg_right wy (Real.exp_pos _).le).trans degree) yp short
    (costs.2.2.2.trans cardRoom) costs.2.1
  linarith only [sum,negligible]
theorem terminal_scale (X Z J:ℕ) (m L T M:ℝ) (mp:0< m) (lp:1≤ L)
    (size:m*Real.exp L=X) (big:60*L≤ T) (upper:T≤ Real.exp L)
    (lower:2*L≤ Real.log Z) (zp:0<Z) (mean:M≤ L) (depth:(J:ℝ)≤ T^2) :
    let Y:=Real.exp L*T
    1≤ Y∧Y≤ Z∧Y≤ Real.exp (3*L)∧(J:ℝ)*m/T^3≤ X/Y ∧
      12*(X/Y)*(2*M+Real.log Y+1)≤ m:=by
  intro Y
  have tp:0<T:=by linarith
  have t1:1≤ T:=by linarith
  have ex:=Real.exp_pos L
  have ex1:1≤ Real.exp L:=Real.one_le_exp (by linarith)
  have hat:1≤ Y:=by simpa only [one_mul] using mul_le_mul ex1 t1 (by norm_num:(0:ℝ)≤1) ex.le
  have yy:Y≤ Real.exp (2*L):=by
    rw [two_mul,Real.exp_add]; exact mul_le_mul_of_nonneg_left upper ex.le
  have zbig:=Real.exp_le_exp.mpr lower
  rw [Real.exp_log (by exact_mod_cast zp:0<(Z:ℝ))] at zbig
  have idn:(X:ℝ)/Y=m/T:=by rw [←size]; dsimp [Y]; field_simp
  have logy:=Real.log_le_log (lt_of_lt_of_le (by norm_num:(0:ℝ)<1) hat) yy
  rw [Real.log_exp] at logy
  refine ⟨hat,yy.trans zbig,yy.trans (Real.exp_le_exp.mpr (by linarith)),?_,?_⟩
  · rw [idn]; field_simp [tp.ne']; linarith only [depth]
  · rw [idn]
    field_simp [tp.ne']
    linarith only [mean,logy,big,lp]
theorem choose (J:ℕ) (c ε C A₀:ℝ) (cp:0<c) (ep:0<ε) (small:ε≤1)
    (hJ:0<J) (budget:5≤ J*ε) (cn:0≤ C) (an:0≤ A₀) :
    ∃ l:ℝ,0<l∧ ∀ᶠ L:ℝ in Filter.atTop, ∀ (X s:ℕ) (U A:Finset ℕ) (z:ℕ→ℝ),
      2≤ X→c*L≤ Real.log (Real.log X)→A.Nonempty→A⊆ range X→(A.card:ℝ)*Real.exp L=X →
      (∀ p∈ U,Nat.Prime p∧p≤ X)→(∀ p∈ U,0≤ z p∧z p≤1) →
      ((saturated U z s X).card:ℝ)≤(C*L)*A.card →
      ∃ n a b:ℕ,X≤ P26.cutoff n∧(∀ j<n,P26.cutoff j<X)∧b≤ n ∧
        ∃ st:P26.Step 128 L l a b,
        (∑ t∈ A,price (above U n b \ above U n a) z (t+1))≤ε*A.card ∧
        A₀*L≤ Real.log (P26.cutoff (n-b)) ∧
        A₀*L≤ Real.exp (st.a*L/4)∧(Real.exp (st.a*L/4))^(12*J+40)≤ Real.exp L:=by
  let D:=64+(J:ℝ)+C+A₀
  obtain ⟨l,lp,menu⟩:=P26.uniform J (12*J+40) c D cp
  refine ⟨l,lp,?_⟩
  filter_upwards [menu,Filter.eventually_ge_atTop (1:ℝ)] with L menu l1
  intro X s U A z hx slow ne inside size up hz sat
  obtain ⟨n,k,last,top,minimal,fits,ch,⟨st⟩,bottom,margin⟩:=menu X hx slow
  let Q:=above U n k
  let Z:=P26.cutoff (n-k)
  let T:=Real.exp (st.a*L/4)
  have mem (p) (pm:p∈ Q):=(mem_filter.mp pm).1
  have pool (p) (pm:p∈ Q):Nat.Prime p∧Z<p∧p≤ X :=
    ⟨(up p (mem p pm)).1,(mem_filter.mp pm).2,(up p (mem p pm)).2⟩
  obtain ⟨_,_,_,cost,degree,_⟩:=P26.realize 128 L l n k last X st fits Q top pool (by norm_num)
  obtain ⟨tl,th⟩:=margin k last st le_rfl
  change D*L≤ T at tl
  change T^(12*J+40)≤ Real.exp L at th
  have tp:0<T:=Real.exp_pos _
  have nd:=Nat.cast_nonneg (α:=ℝ) J
  have sixty:60*L≤ T:=(mul_le_mul_of_nonneg_right (by dsimp [D]; linarith:60≤ D) (by linarith)).trans tl
  have t1:1≤ T:=by linarith
  have upper:T≤ Real.exp L:=by
    apply le_trans _ th
    simpa only [pow_one] using (pow_le_pow_right₀ t1 (by omega:1≤12*J+40))
  have zpos:0<Z:=by dsimp [Z,P26.cutoff]; positivity
  have zmin:=bottom k st.step.le
  have zlo:2*L≤ Real.log Z:=(mul_le_mul_of_nonneg_right (by dsimp [D]; linarith:2≤ D) (by linarith)).trans zmin
  have mt:0<(A.card:ℝ):=by exact_mod_cast ne.card_pos
  have tst:(J:ℝ)≤ T:=by
    apply le_trans _ tl
    have dp:0≤ D:=by dsimp [D]; positivity
    nlinarith [mul_le_mul_of_nonneg_left l1 dp,show (J:ℝ)≤ D by dsimp [D]; linarith]
  have maxC:C*L≤ T:=by
    apply le_trans _ tl
    have dp:0≤ D:=by dsimp [D]; positivity
    exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (by linarith)
  have factors:=P32.rank_factors st.degree (reciprocal Q) st.a L
    (sum_nonneg fun _ _=>by positivity) cost
  have gap:st.a*L/4≤ L:=Real.exp_le_exp.mp upper
  have mu:mean Q z≤ reciprocal Q:=by
    apply sum_le_sum
    intro p pm
    simpa using mul_le_mul_of_nonneg_right (hz p (mem p pm)).2 (by positivity:0≤(1/(p:ℝ)))
  have mp:mean Q z≤ L:=by linarith [Nat.cast_nonneg (α:=ℝ) st.degree]
  obtain ⟨yp,short,wy,cardR,loss⟩:=terminal_scale X Z J _ L T _ mt l1 size sixty upper zlo zpos mp
    (tst.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr t1) tp.le]))
  have price_bound:=terminal U Q A z X Z st.degree J s L _ T ε st.tilt _ (by linarith) mt inside
    zpos (fun _ pm=>(mem_filter.mp pm).1) pool hz hJ ep.le small budget factors.1 factors.2.1
    (sat.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right maxC mt.le)) (size ▸ mul_le_mul_of_nonneg_left th mt.le)
    st.tilt_nonneg yp short wy degree cardR loss
  have jc:(3+ε)*A.card+A.card≤ J*(ε*A.card):=by
    nlinarith only [mul_le_mul_of_nonneg_right small mt.le,mul_le_mul_of_nonneg_right budget mt.le]
  obtain ⟨a,b,bk,⟨data⟩,cheap⟩:=cheap_band U A z n J k L l (ε*A.card) ch hJ
    (fun p pm=>(up p pm).2.trans top) (price_bound.trans jc)
  have endFit:=bk.trans st.step.le
  have budget':=margin a b data endFit
  have need:A₀*L≤ D*L:=mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (by linarith)
  exact ⟨n,a,b,top,minimal,endFit.trans fits,data,cheap,need.trans (bottom b endFit),need.trans budget'.1,budget'.2⟩
end
end P74.P36
end
section
namespace P74.P37
open Finset P20 P8 P19 P2
noncomputable section
theorem transfer (P Q:Finset ℕ) (Y s X:ℕ) (L:ℝ) (B:Set (Nat.factoredNumbers P))
    [DecidablePred (· ∈ B)] (w:ℕ→ℝ) (large:100≤ L) (hy:2≤ Y)
    (pp: ∀ p∈ P,Nat.Prime p∧p≤ Y) (qp: ∀ p∈ Q,Nat.Prime p∧p∉P)
    (weights: ∀ p∈ Q,0≤ w p∧w p≤1)
    (room: ∀ p∈ Q, ∀ t∈({0,s}:Finset ℕ),
      100*L*Real.log Y≤ Real.log ((((t+X)/p-t/p:ℕ):ℝ))) :
    let C:=fun n=>part P n∈ B
    let charge:=fun t=> ∑ p∈ Q,w p * ((classSites C p t X).card:ℝ)
    charge 0≤ charge s + 2*Real.exp (-4*L)*X*reciprocal Q + 4*Q.card:=by
  intro C charge
  let ξ:=Real.exp (-4*L)
  let β:=probability P B
  have prob:=probability_bounds P B (fun p pm=>(pp p pm).1)
  have err:0≤ξ∧ξ≤1:=⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
  have est (p) (pm:p∈ Q) (t) (tm:t∈({0,s}:Finset ℕ)) :
      |((classSites C p t X).card:ℝ)-β*(X/p)| ≤ ξ*(X/p)+2:=by
    refine marginal C p t X (qp p pm).1.pos ?_ β ξ prob err ?_
    · intro n hn
      change (part P (p*n)∈ B)↔part P n∈ B
      rw [rough_invariance P _ _ (qp p pm).1.ne_zero hn.ne' (by
        intro a am dv
        exact (qp p pm).2 (((Nat.prime_dvd_prime_iff_eq (pp a am).1 (qp p pm).1).mp dv) ▸ am))]
    · exact ioc P Y _ _ L large hy pp (room p pm t tm) B
  have row (p) (pm:p∈ Q):w p*((classSites C p 0 X).card:ℝ) ≤
      w p*((classSites C p s X).card:ℝ) + (2*ξ*X)*((1:ℝ)/p)+4:=by
    have a:=(abs_le.mp (est p pm 0 (by simp))).2
    have b:=(abs_le.mp (est p pm s (by simp))).1
    have delta:((classSites C p 0 X).card:ℝ)-((classSites C p s X).card:ℝ)≤2*(ξ*(X/p)+2):=by linarith
    have dif:=mul_le_mul_of_nonneg_left delta (weights p pm).1
    have fee:=mul_le_mul_of_nonneg_right (weights p pm).2 (show 0≤2*(ξ*(X/p)+2) by positivity)
    rw [mul_sub] at dif
    linarith only [dif,fee,show 2*(ξ*(X/p)+2)=(2*ξ*X)*(1/p)+4 by ring]
  have total:=sum_le_sum row
  simpa [charge,ξ,reciprocal,sum_add_distrib,mul_sum,mul_comm] using total
theorem incidence (C:ℕ→Prop) [DecidablePred C] (Q:Finset ℕ) (w:ℕ→ℝ) (s X:ℕ) :
    (∑ p∈ Q,w p * ((classSites C p s X).card:ℝ)) =
    ∑ k∈ range X,if C (s+k+1) then ∑ p∈ Q.filter (fun p=>p∣ s+k+1),w p else 0:=by
  calc
    _= ∑ p∈ Q, ∑ k∈ range X,if p∣ s+k+1∧C (s+k+1) then w p else 0:=by
      apply sum_congr rfl
      intro p _
      rw [←sum_filter]
      simp [classSites,mul_comm]
    _=_:=by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      by_cases h:C (s+k+1) <;> simp [h,sum_filter]
end
end P74.P37
end
section
namespace P74.P38
open Finset P10 P2 P37 P19
open P8
noncomputable section
def shortRows (Q:Finset ℕ) (Z X:ℕ):=Q.filter fun p=>p*Z≤ X
def hits (Q:Finset ℕ) (n:ℕ):=Q.filter fun p=>p∣ n
def distinct (Q:Finset ℕ) (z:ℕ→ℝ) (n:ℕ):= ∑ p∈ hits Q n,z p
def extra (Q:Finset ℕ) (n:ℕ):= ∑ p∈ Q,((n.factorization p-1:ℕ):ℝ)
theorem dichotomy (Q:Finset ℕ) (Z X n:ℕ) (pos:0<n) (fit:n≤ X)
    (qp: ∀ p∈ Q,Nat.Prime p∧Z≤ p) :
    hits Q n=hits (shortRows Q Z X) n ∨ ∃ p∈ Q,hits Q n={p} := by
  classical
  by_cases all: ∀ p∈ hits Q n,p*Z≤ X
  · left
    ext p
    simp only [hits,shortRows,mem_filter]
    exact ⟨fun h=>⟨⟨h.1,all p (mem_filter.mpr h)⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
  · push Not at all
    obtain ⟨p,pm,out⟩:=all
    obtain ⟨pq,dv⟩:=mem_filter.mp pm
    refine Or.inr ⟨p,pq,eq_singleton_iff_unique_mem.mpr ⟨pm,?_⟩⟩
    intro q qm
    by_contra ne
    obtain ⟨qq,dq⟩:=mem_filter.mp qm
    have cop:=(Nat.coprime_primes (qp p pq).1 (qp q qq).1).mpr (Ne.symm ne)
    have size:=Nat.le_of_dvd pos (cop.mul_dvd_of_dvd_of_dvd dv dq)
    exact out.not_ge ((Nat.mul_le_mul_left p (qp q qq).2).trans (size.trans fit))
theorem prices (Q:Finset ℕ) (z:ℕ→ℝ) (n:ℕ) (pos:0<n)
    (qp: ∀ p∈ Q,Nat.Prime p) (hz: ∀ p∈ Q,0≤ z p∧z p≤1) :
    distinct Q z n≤ price Q z n∧price Q z n≤ distinct Q z n+extra Q n:=by
  unfold distinct hits price extra
  rw [sum_filter,←sum_add_distrib]
  constructor <;> apply sum_le_sum <;> intro p pm <;> split_ifs with dv
  · have h:=((qp p pm).dvd_iff_one_le_factorization pos.ne').mp dv
    simpa using mul_le_mul_of_nonneg_left (by exact_mod_cast h:(1:ℝ)≤ n.factorization p) (hz p pm).1
  · exact mul_nonneg (hz p pm).1 (Nat.cast_nonneg _)
  · have h:=((qp p pm).dvd_iff_one_le_factorization pos.ne').mp dv
    rw [Nat.cast_sub h,Nat.cast_one]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hz p pm).2)
      (sub_nonneg.mpr (by exact_mod_cast h:(1:ℝ)≤ n.factorization p))]
  · simp [Nat.factorization_eq_zero_of_not_dvd dv]
theorem extras (Q A:Finset ℕ) (Z X:ℕ) (zp:0<Z) (sub:A⊆ range X)
    (qp: ∀ p∈ Q,Nat.Prime p∧Z<p∧p≤ X) :
    ∑ k∈ A,extra Q (k+1)≤(X:ℝ)/Z:=by
  have inc:=sum_le_sum_of_subset_of_nonneg (f:=fun k=>extra Q (k+1)) sub
    (fun k _ _=>sum_nonneg (fun p (_:p∈ Q)=>Nat.cast_nonneg _))
  apply inc.trans
  unfold extra
  rw [sum_comm]
  simpa [P0.block] using P16.repeats Q X Z zp qp
theorem transfer (P Q:Finset ℕ) (w:ℕ→ℝ) (Y Z s X:ℕ) (L:ℝ)
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (large:100≤ L) (hy:2≤ Y) (zp:0<Z)
    (pp: ∀ p∈ P,Nat.Prime p∧p≤ Y) (qp: ∀ p∈ Q,Nat.Prime p∧p∉P)
    (ww: ∀ p∈ Q,0≤ w p∧w p≤1) (room:100*L*Real.log Y≤ Real.log Z) :
    let cost:=fun t=> ∑ k∈ range X,if part P (t+k+1)∈ B then distinct (shortRows Q Z X) w (t+k+1) else 0
    cost 0≤ cost s + 2*Real.exp (-4*L)*X*reciprocal Q+4*((X:ℝ)/Z):=by
  intro cost
  let F:=shortRows Q Z X
  let C:=fun n=>part P n∈ B
  have incl:F⊆ Q:=filter_subset ..
  have cnt:=P37.transfer P F Y s X L B w large hy pp
    (fun p pm=>qp p (incl pm)) (fun p pm=>ww p (incl pm)) (by
      intro p pm t _
      apply room.trans (Real.log_le_log (by exact_mod_cast zp) ?_)
      exact_mod_cast P31.shift_length p Z t X (qp p (incl pm)).1.pos (mem_filter.mp pm).2)
  have eqn (t): ∑ p∈ F,w p*((classSites C p t X).card:ℝ)=cost t:=incidence C F w t X
  change (∑ p∈ F,_)≤(∑ p∈ F,_)+_+_ at cnt
  rw [eqn,eqn] at cnt
  have massLe:reciprocal F≤ reciprocal Q:=sum_le_sum_of_subset_of_nonneg incl fun _ _ _=>by positivity
  have c:F.card≤ X/Z:=by
    have fits:F⊆ Icc 1 (X/Z):=fun p pm =>
      mem_Icc.mpr ⟨(qp p (incl pm)).1.pos,(Nat.le_div_iff_mul_le zp).mpr (mem_filter.mp pm).2⟩
    simpa using card_le_card fits
  have cc:=(by exact_mod_cast c:(F.card:ℝ)≤(X/Z:ℕ)).trans (Nat.cast_div_le (α:=ℝ))
  exact cnt.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left massLe (by positivity)))
    (mul_le_mul_of_nonneg_left cc (by norm_num)))
end
end P74.P38
end
section
namespace P74.P39
open Finset P75 P10 P8 P27 P14
noncomputable section
open MeasureTheory
theorem truncated (A:Finset ℕ) (f g:ℕ→ℝ) (l H E:ℝ)
    (levels: ∀ t,l<t→t<H→((A.filter (fun k=>t<f k)).card:ℝ) ≤
      (A.filter (fun k=>t<g k)).card+E) :
    ∑ k∈ A,hinge l (min H (f k))≤(∑ k∈ A,hinge l (g k))+E*hinge l H:=by
  classical
  let layer:=fun a:ℝ=>(Set.Ioo l a).indicator (fun _=>(1:ℝ))
  have intg (a:ℝ):Integrable (layer a):=by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have value (a:ℝ):(∫ t,layer a t)=hinge l a:=by
    change (∫ t,(Set.Ioo l a).indicator 1 t)=_
    rw [integral_indicator_one measurableSet_Ioo,Real.volume_real_Ioo]; rfl
  let total:=fun (w:ℕ→ℝ) (t:ℝ)=> ∑ k∈ A,layer (w k) t
  have ti (w):Integrable (total w):=integrable_finsetSum _ fun k _=>intg (w k)
  have tv (w):(∫ t,total w t)= ∑ k∈ A,hinge l (w k):=by
    unfold total
    rw [integral_finsetSum _ (fun k _=>intg (w k))]
    simp only [value]
  have row (t:ℝ):total (fun k=>min H (f k)) t≤ total g t + E*layer H t:=by
    by_cases lt:l<t
    · by_cases ht:t<H
      · simpa [total,layer,Set.indicator,Set.mem_Ioo,lt,lt_min_iff,ht,←sum_filter] using levels t lt ht
      · simp [total,layer,Set.indicator,Set.mem_Ioo,lt,lt_min_iff,ht]
    · simp [total,layer,Set.indicator,Set.mem_Ioo,lt]
  have h:=integral_mono (ti _) ((ti g).add ((intg H).const_mul E)) row
  change (∫ t,total (fun k=>min H (f k)) t)≤ ∫ t,total g t + E*layer H t at h
  simpa only [integral_add (ti g) ((intg H).const_mul E),integral_const_mul,tv,value] using h
theorem transfer (P:Finset ℕ) (z:ℕ→ℝ) (s X Y:ℕ) (L H:ℝ)
    (large:100≤ L) (hy:2≤ Y) (xp:0<X) (hp: ∀ p∈ P,Nat.Prime p∧p≤ Y)
    (hz: ∀ p∈ P,0≤ z p∧z p≤1) (long:100*L*Real.log Y≤ Real.log X) (cap:1≤ H) :
    (∑ k∈ range X,hinge 1 (price P z (k+1)))≤(∑ k∈ range X,hinge 1 (price P z (s+k+1))) +
      2*Real.exp (-4*L)*X*(H-1) + 4*X*Real.exp (2*mean P z-H/4):=by
  classical
  let f:=fun k=>price P z (k+1)
  let g:=fun k=>price P z (s+k+1)
  have bound:=truncated (range X) f g 1 H (2*Real.exp (-4*L)*X) (by
    intro t _ _
    let B:Set (Nat.factoredNumbers P):= {a | t<price P z a.val}
    have model (a:ℕ):=P18.uniform P Y a X L large hy xp hp long B
    have eqn (a n):(part P (a+n+1)∈ B)↔t<price P z (a+n+1):=by
      change t<price P z (part P (a+n+1)).val↔_
      rw [price_part]
    have src:=(abs_le.mp (model 0)).1
    have tgt:=(abs_le.mp (model s)).2
    have eq0 (k):part P (k+1)∈ B↔t<price P z (k+1):=by simpa using eqn 0 k
    simp only [eqn,zero_add,eq0] at src tgt
    have xpos:0<(X:ℝ):=by exact_mod_cast xp
    change ((range X).filter (fun k=>t<price P z (k+1))).card ≤
      (((range X).filter (fun k=>t<price P z (s+k+1))).card:ℝ)+_
    have h:=mul_le_mul_of_nonneg_right (by linarith only [src,tgt] :
      (((range X).filter (fun k=>t<price P z (k+1))).card:ℝ)/X ≤
      (((range X).filter (fun k=>t<price P z (s+k+1))).card:ℝ)/X+2*Real.exp (-4*L)) xpos.le
    simpa [add_mul,div_mul_cancel₀ _ xpos.ne'] using h)
  have decomp (k:ℕ):hinge 1 (f k)=hinge 1 (min H (f k))+hinge H (f k):=by
    unfold hinge; grind
  have tail:=P34.excess_tail P z X H (fun p pm=>(hp p pm).1) hz
  change (∑ k∈ range X,hinge H (f k))≤_ at tail
  change (∑ k∈ range X,hinge 1 (f k))≤(∑ k∈ range X,hinge 1 (g k))+_+_
  simp_rw [decomp,sum_add_distrib]
  rw [show hinge 1 H=H-1 from max_eq_left (by linarith)] at bound
  linarith only [bound,tail]
theorem high_class (P Q A:Finset ℕ) (z:ℕ→ℝ) (s X Y Z:ℕ) (L H:ℝ)
    (large:100≤ L) (hy:2≤ Y) (xp:0<X) (zp:0<Z)
    (pp: ∀ p∈ P,Nat.Prime p∧p≤ Y) (qp: ∀ p∈ Q,Nat.Prime p∧p∉P∧Z<p∧p≤ X)
    (pprice: ∀ p∈ P,0≤ z p∧z p≤1) (qprice: ∀ p∈ Q,0≤ z p∧z p≤1)
    (xr:100*L*Real.log Y≤ Real.log X) (zr:100*L*Real.log Y≤ Real.log Z) (cap:1≤ H)
    (inside:A⊆ range X) (high: ∀ k∈ A,1≤ price P z (k+1)) :
    (∑ k∈ A,hinge 2 (price P z (k+1)+price Q z (k+1))) ≤
      (∑ k∈ range X,if 1≤ price P z (s+k+1) then hinge 1 (price P z (s+k+1)+price Q z (s+k+1)) else 0) +
      2*Real.exp (-4*L)*X*(H-1) + 4*X*Real.exp (2*mean P z-H/4) +
      2*Real.exp (-4*L)*X*P2.reciprocal Q+5*((X:ℝ)/Z):=by
  classical
  let F:=P38.shortRows Q Z X
  let d:=P38.distinct F z
  let u:=price P z
  let w:=price Q z
  let h:=fun n=>if 1≤ u n then d n else 0
  have fs:F⊆ Q:=filter_subset ..
  have dp (n):0≤ d n:=sum_nonneg (fun p pm=>(qprice p (fs (mem_filter.mp pm).1)).1)
  have hn (n):0≤ h n:=by dsimp [h]; split <;> simp [dp]
  have prime (p) (pm:p∈ Q):=(qp p pm).1
  have pt (k) (km:k∈ A):hinge 2 (u (k+1)+w (k+1))≤ hinge 1 (u (k+1))+h (k+1)+P38.extra Q (k+1):=by
    have cost:=(P38.prices Q z (k+1) (by omega) prime qprice).2
    obtain eqn | ⟨p,pm,single⟩:=P38.dichotomy Q Z X (k+1) (by omega) (mem_range.mp (inside km))
      (fun p pm=>⟨prime p pm,(qp p pm).2.2.1.le⟩)
    all_goals
      have hh:h (k+1)=d (k+1):=if_pos (high k km)
      have en:0≤ P38.extra Q (k+1):=sum_nonneg fun _ _=>Nat.cast_nonneg _
      rw [hh]; apply max_le _ (by unfold hinge; linarith [le_max_right (u (k+1)-1) 0,dp (k+1)])
      change u (k+1)+price Q z (k+1)-2≤ max (u (k+1)-1) 0+d (k+1)+_
    · have deq:P38.distinct Q z (k+1)=d (k+1):=by
        change (∑ p∈ P38.hits Q (k+1),z p)= ∑ p∈ P38.hits F (k+1),z p
        rw [eqn]
      linarith [le_max_left (u (k+1)-1) 0]
    · simp [P38.distinct,single] at cost
      linarith [(qprice p pm).2,dp (k+1),le_max_left (u (k+1)-1) 0]
  have src:=sum_le_sum pt
  simp only [sum_add_distrib] at src
  have us:=(sum_le_sum_of_subset_of_nonneg inside (fun k _ _=>le_max_right (u (k+1)-1) 0)).trans
    (transfer P z s X Y L H large hy xp pp pprice xr cap)
  let B:Set (Nat.factoredNumbers P):= {a | 1≤ price P z a.val}
  have eqB (n):(part P n∈ B)↔1≤ u n:=by change 1≤ price P z (part P n).val↔_; rw [price_part]
  have rough:=P38.transfer P Q z Y Z s X L B large hy zp pp (fun p pm=>⟨prime p pm,(qp p pm).2.1⟩) qprice zr
  simp only [eqB,zero_add] at rough
  have hs:=(sum_le_sum_of_subset_of_nonneg inside (fun k _ _=>hn (k+1))).trans rough
  have extra:=P38.extras Q A Z X zp inside (fun p pm=>⟨prime p pm,(qp p pm).2.2⟩)
  have tgt (k:ℕ):hinge 1 (u (s+k+1))+h (s+k+1) ≤
      if 1≤ u (s+k+1) then hinge 1 (u (s+k+1)+w (s+k+1)) else 0:=by
    let n:=s+k+1
    have dw:d n≤ w n:=by
      apply ((P38.prices F z n (by dsimp [n]; omega) (fun p pm=>prime p (fs pm))
        (fun p pm=>qprice p (fs pm))).1).trans
      exact sum_le_sum_of_subset_of_nonneg fs fun p pm _=>mul_nonneg (qprice p pm).1 (Nat.cast_nonneg _)
    by_cases hi:1≤ u n
    · change hinge 1 (u n)+h n≤_
      rw [show h n=d n from if_pos hi,if_pos hi]
      unfold hinge
      rw [max_eq_left (by linarith:0≤ u n-1)]
      linarith [le_max_left (u n+w n-1) 0]
    · change hinge 1 (u n)+(if 1≤ u n then _ else _)≤ if 1≤ u n then _ else _
      simp [hi,hinge,max_eq_right (by linarith:u n-1≤0)]
  have payment:=sum_le_sum (fun k (_:k∈ range X)=>tgt k)
  rw [sum_add_distrib] at payment
  change (∑ k∈ A,hinge 2 (u (k+1)+w (k+1)))≤(∑ k∈ range X,if 1≤ u (s+k+1) then hinge 1 (u (s+k+1)+w (s+k+1)) else 0)+_+_+_+_
  change (∑ k∈ A,hinge 1 (u (k+1)))≤(∑ k∈ range X,hinge 1 (u (s+k+1)))+_+_ at us
  change (∑ k∈ A,h (k+1))≤(∑ k∈ range X,h (s+k+1))+_+_ at hs
  linarith only [payment,us,hs,extra,src]
end
end P74.P39
end
section
namespace P74.P40
open Finset P38 P30 P10 P75 P2 P8
noncomputable section
theorem source (Q:Finset ℕ) (z:ℕ→ℝ) (Z X n:ℕ) (u D ε:ℝ)
    (pos:0<n) (fit:n≤ X) (qp: ∀ p∈ Q,Nat.Prime p∧Z≤ p)
    (hz: ∀ p∈ Q,0≤ z p∧z p≤1) (hd:0≤ D) (ep:0≤ε)
    (bin:u<1∧u≤1-D+ε) :
    let v:=fun p=>min D (z p)
    hinge 2 (u+price Q z n)≤ hinge (1+D) (distinct Q v n) +
      distinct (shortRows Q Z X) (fun p=>z p-v p) n + ε+extra Q n:=by
  intro v
  let F:=shortRows Q Z X
  have pay:=(prices Q z n pos (fun p pm=>(qp p pm).1) hz).2
  have nn (S:Finset ℕ):0≤ distinct S (fun p=>z p-v p) n :=
    sum_nonneg fun p _=>sub_nonneg.mpr (min_le_right ..)
  have en:0≤ extra Q n:=sum_nonneg fun _ _=>Nat.cast_nonneg _
  have tail:0≤ hinge (1+D) (distinct Q v n):=le_max_right ..
  apply max_le _ (by linarith [nn F])
  rcases dichotomy Q Z X n pos fit qp with eqn | ⟨p,pm,one⟩
  · have split:distinct Q z n=distinct Q v n + distinct F (fun p=>z p-v p) n:=by
      unfold distinct; rw [←eqn,sum_sub_distrib]; ring
    linarith [le_max_left (distinct Q v n-(1+D)) 0,show
      distinct Q v n-(1+D)≤ hinge (1+D) (distinct Q v n) from le_max_left ..,bin.2]
  · simp [distinct,one] at pay
    linarith [(hz p pm).2,bin.1,nn F]
theorem credit_congr (C:ℕ→Prop) [DecidablePred C] (F:ℕ→Finset ℕ)
    (v w:ℕ→ℝ) (D:ℝ) (s X q k:ℕ) (pivot:v q=w q) (other: ∀ p∈ F q,v p=w p) :
    credit C F v D s X q k=credit C F w D s X q k:=by
  let S:=(F q).filter fun p=>k∈ P19.classSites C (q*p) s X
  have eqn:S.image (fun p=>hinge D (v p+v q))=S.image (fun p=>hinge D (w p+w q)) :=
    image_congr fun p pm=>by rw [pivot,other p (mem_filter.mp pm).1]
  unfold credit rowCredit
  change hinge 0 ((insert 0 (S.image _)).sup' _ id)=hinge 0 ((insert 0 (S.image _)).sup' _ id)
  simp only [eqn]
theorem target (Q T:Finset ℕ) (z:ℕ→ℝ) (F:ℕ→Finset ℕ) (C:ℕ→Prop) [DecidablePred C]
    (D u:ℝ) (s X Z N k:ℕ) (hd:0≤ D) (nn: ∀ p∈ Q,0≤ z p∧z p≤1)
    (qp: ∀ p∈ Q,Nat.Prime p) (ts:T⊆ Q) (qs:Q⊆ range N)
    (pairs: ∀ q<N, ∀ p∈ F q,p<q∧p∈ Q) (floor:C (s+k+1)→1-D≤ u) :
    let v:=fun p=>min D (z p)
    (if C (s+k+1) then distinct (shortRows Q Z X) (fun p=>z p-v p) (s+k+1) else 0) +
      (∑ q∈ T,credit C F v D s X q k)≤ if C (s+k+1) then hinge 1 (u+price Q z (s+k+1)) else 0:=by
  intro v
  let n:=s+k+1
  let w:=fun p=>if p∈ Q then z p else 0
  let v':=fun p=>min D (w p)
  have wn (p):0≤ w p:=by dsimp [w]; split_ifs with h <;> simp [nn, *]
  have eqv (p) (pm:p∈ Q):v p=v' p:=by simp [v,v',w,pm]
  have paid:=payment C F w D u s X N k hd wn (fun q qm p pm=>(pairs q qm p pm).1) floor
  let S:=hits (range N) n
  let E:=hits (shortRows Q Z X) n
  have subset:E⊆ S:=fun p pm=>mem_filter.mpr
    ⟨qs (mem_filter.mp (mem_filter.mp pm).1).1,(mem_filter.mp pm).2⟩
  have delta:(∑ p∈ E,(z p-v p))≤ ∑ p∈ S,(w p-v' p):=by
    apply le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg subset (fun p _ _=>sub_nonneg.mpr (min_le_right ..)))
    intro p pm
    have pq:=(mem_filter.mp (mem_filter.mp pm).1).1
    simp [w,v,v',pq]
  have sumW:(∑ p∈ S,w p)=distinct Q z n:=by
    unfold w
    rw [←sum_filter]
    congr 1
    ext p
    simp only [S,hits,mem_filter]
    exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨qs h.1,h.2⟩,h.1⟩⟩
  have row:(∑ q∈ T,credit C F v D s X q k)≤ ∑ q∈ range N,credit C F v' D s X q k:=by
    apply le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (ts.trans qs) (fun _ _ _=>le_max_right ..))
    intro q qm
    exact (credit_congr C F v v' D s X q k (eqv q (ts qm)) (fun p pm=>eqv p
      (pairs q (mem_range.mp (qs (ts qm))) p pm).2)).le
  change (if C n then ∑ p∈ S,(w p-v' p) else 0)+_≤ if C n then hinge 1 (u+∑ p∈ S,w p) else 0 at paid
  change (if C n then ∑ p∈ E,(z p-v p) else 0)+_≤ if C n then hinge 1 (u+price Q z n) else 0
  by_cases cl:C n
  · simp only [cl,if_true,sumW] at paid ⊢
    exact ((add_le_add delta row).trans paid).trans (max_le_max_right _ (by
      linarith [(prices Q z n (by dsimp [n]; omega) qp nn).1]))
  · simp only [cl,if_false,zero_add] at paid ⊢
    exact row.trans paid
theorem assemble (P Q A T:Finset ℕ) (F:ℕ→Finset ℕ) (z:ℕ→ℝ)
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)] (Y Z s X:ℕ) (L D ε err:ℝ)
    (large:100≤ L) (hy:2≤ Y) (zp:0<Z) (hd:0≤ D) (ep:0≤ε)
    (pp: ∀ p∈ P,Nat.Prime p∧p≤ Y) (qp: ∀ p∈ Q,Nat.Prime p∧p∉P∧Z<p∧p≤ X)
    (hz: ∀ p∈ Q,0≤ z p∧z p≤1) (room:100*L*Real.log Y≤ Real.log Z)
    (inside:A⊆ range X) (bin: ∀ k∈ A,part P (k+1)∈ B)
    (width: ∀ a∈ B,1-D≤ price P z a.val∧price P z a.val<1∧price P z a.val≤1-D+ε)
    (ts:T⊆ Q) (pairs: ∀ q<X+1,∀ p∈ F q,p<q∧p∈ Q)
    (residual:let v:=fun p=>min D (z p)
      (∑ k∈ A,hinge (1+D) (distinct Q v (k+1))) ≤
      (∑ q∈ T,∑ k∈ range X,credit (fun n=>part P n∈ B) F v D s X q k)+err) :
    (∑ k∈ A,hinge 2 (price P z (k+1)+price Q z (k+1))) ≤
      (∑ k∈ range X,if part P (s+k+1)∈ B then hinge 1 (price P z (s+k+1)+price Q z (s+k+1)) else 0) +
      ε*A.card+err+2*Real.exp (-4*L)*X*reciprocal Q+5*((X:ℝ)/Z):=by
  classical
  let v:=fun p=>min D (z p)
  let off:=fun p=>z p-v p
  let C:=fun n=>part P n∈ B
  let cost:=fun n=>if C n then distinct (shortRows Q Z X) off n else 0
  let V:=fun k=>hinge (1+D) (distinct Q v (k+1))
  have offn (p):0≤ off p:=sub_nonneg.mpr (min_le_right ..)
  have bounds (n) (cl:C n):=width (part P n) cl
  have site (k) (km:k∈ A):hinge 2 (price P z (k+1)+price Q z (k+1))≤ V k+cost (k+1)+ε+extra Q (k+1):=by
    have b:=bounds (k+1) (bin k km)
    rw [P27.price_part] at b
    simpa [V,cost,off,v,C,bin k km] using source Q z Z X (k+1) (price P z (k+1)) D ε (by omega)
      (mem_range.mp (inside km)) (fun p pm=>⟨(qp p pm).1,(qp p pm).2.2.1.le⟩) hz hd ep b.2
  have singleton:=P38.transfer P Q off Y Z s X L B large hy zp pp
    (fun p pm=>⟨(qp p pm).1,(qp p pm).2.1⟩) (fun p pm=>⟨offn p,by
      dsimp [off,v]; linarith [(hz p pm).2,le_min hd (hz p pm).1]⟩) room
  simp only [zero_add] at singleton
  have non (n):0≤ cost n:=by
    dsimp [cost]; split <;> first | exact sum_nonneg (fun p _=>offn p) | exact le_rfl
  have cmp:=(sum_le_sum_of_subset_of_nonneg inside (fun k _ _=>non (k+1))).trans singleton
  have rows (k) (_:k∈ range X):=target Q T z F C D (price P z (s+k+1)) s X Z (X+1) k hd hz
    (fun p pm=>(qp p pm).1) ts (fun p pm=>mem_range.mpr (Nat.lt_succ_of_le (qp p pm).2.2.2)) pairs
    (fun cl=>by simpa [P27.price_part] using (bounds (s+k+1) cl).1)
  have pay:=sum_le_sum rows
  change (∑ k∈ range X,(cost (s+k+1)+∑ q∈ T,credit C F v D s X q k))≤_ at pay
  rw [sum_add_distrib,sum_comm (s:=range X) (t:=T)] at pay
  have pts:=sum_le_sum site
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at pts
  have rem:=extras Q A Z X zp inside (fun p pm=>⟨(qp p pm).1,(qp p pm).2.2⟩)
  change (∑ k∈ A,V k)≤(∑ q∈ T,∑ k∈ range X,credit C F v D s X q k)+err at residual
  change (∑ k∈ A,cost (k+1))≤(∑ k∈ range X,cost (s+k+1))+_+_ at cmp
  change _≤(∑ k∈ range X,if C (s+k+1) then _ else 0)+_+_+_+_
  linarith only [pay,pts,rem,residual,cmp]
end
end P74.P40
end
section
namespace P74.P41
open Finset P38 P2 P75 P10 P27 P22
open P20 P8 P28
noncomputable section
theorem describe (Q:Finset ℕ) (v:ℕ→ℝ) (k N:ℕ)
    (qp: ∀ p∈ Q,Nat.Prime p) (pos:0<distinct Q v (k+1)) (degree:(hits Q (k+1)).card≤ N) :
    ∃ q∈ Q,∃ F⊆ Q,F.card≤ N∧(∀ p∈ F,p<q)∧q*(∏ p∈ F,p)∣ k+1 ∧
      distinct Q v (k+1)=(∑ p∈ F,v p)+v q:=by
  let S:=hits Q (k+1)
  have ne:S.Nonempty:=by
    by_contra! emp
    change 0<∑ p∈ S,v p at pos
    simp [emp] at pos
  let q:=S.max' ne
  have qm:q∈ S:=S.max'_mem ne
  let F:=S.erase q
  have fs:F⊆ S:=erase_subset ..
  have div:(∏ p∈ S,p)∣ k+1:=prod_primes_dvd _ (fun p pm=>(qp p (mem_filter.mp pm).1).prime)
    (fun p pm=>(mem_filter.mp pm).2)
  have prodEq:q*(∏ p∈ F,p)=∏ p∈ S,p:=by rw [mul_comm]; exact prod_erase_mul S id qm
  exact ⟨q,(mem_filter.mp qm).1,F,fs.trans (filter_subset ..),(card_le_card fs).trans degree,
    fun p pm=>lt_of_le_of_ne (S.le_max' _ (fs pm)) (mem_erase.mp pm).1,prodEq ▸ div,(sum_erase_add S v qm).symm⟩
theorem rare (U P Q A:Finset ℕ) (z v:ℕ→ℝ) (s X N Y Z:ℕ) (L D m T:ℝ)
    (large:100≤ L) (hy:2≤ Y) (zp:0<Z) (room:100*L*Real.log Y≤ Real.log Z) (hd:0≤ D)
    (pp: ∀ p∈ P,Nat.Prime p∧p≤ Y) (sub:Q⊆ U) (qp: ∀ p∈ Q,Nat.Prime p∧p∉P∧Z≤ p)
    (zn: ∀ p∈ U,0≤ z p) (vp: ∀ p∈ Q,v p≤ z p∧v p≤ D)
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (inside: ∀ k∈ A,k<X∧part P (k+1)∈ B) (deg: ∀ k∈ A,(hits Q (k+1)).card≤ N)
    (capped: ∀ k∈ A,distinct Q v (k+1)≤4) (mp:0≤ m) (big:8≤ T)
    (rareB:probability P B≤1/T^4) (err:Real.exp (-4*L)≤1/T^4)
    (sat:((saturated U z s X).card:ℝ)≤ m*T) (rank:Real.exp (16*(N+reciprocal Q+1))≤ T) :
    ∑ k∈ A,hinge (1+D) (distinct Q v (k+1))≤32*m/T^2:=by
  let V:=fun k=>distinct Q v (k+1)
  let F:=A.filter (fun k=>1+D<V k)
  have fs:F⊆ A:=filter_subset ..
  have cnt:=P35.sources U P Q F z v D L Y Z s X N large hy zp room pp sub qp zn
    (fun p pm=>(vp p pm).1) (fun p pm=>(vp p pm).2) B (fun k km=>inside k (fs km)) (by
      intro k km
      have high:=(mem_filter.mp km).2
      change 1+D<distinct Q v (k+1) at high
      obtain ⟨q,qm,S,sm,len,order,dv,sum⟩:=describe Q v k N (fun p pm=>(qp p pm).1) (by linarith) (deg k (fs km))
      exact ⟨q,qm,S,sm,order,len,dv,by linarith⟩)
  have card:=cnt.trans (P32.rare_cost T m _ _ _ _ big mp (Nat.cast_nonneg _) (Real.exp_pos _).le rareB err sat rank)
  have eqn:(∑ k∈ F,hinge (1+D) (V k))=∑ k∈ A,hinge (1+D) (V k) :=
    sum_subset fs (fun k km out=>max_eq_right (by
      have low:V k≤1+D:=le_of_not_gt fun h=>out (mem_filter.mpr ⟨km,h⟩)
      linarith))
  have pay (k) (km:k∈ F):hinge (1+D) (V k)≤4:=max_le (by
    have h:V k≤4:=capped k (fs km); linarith) (by norm_num)
  have sum:=sum_le_sum pay
  simp only [sum_const,nsmul_eq_mul,eqn] at sum
  change (∑ k∈ A,hinge (1+D) (V k))≤_
  linarith only [sum,card,show 32*m/T^2=4*(8*m/T^2) by ring]
theorem frequent (U Q A:Finset ℕ) (z v:ℕ→ℝ) (s X N J:ℕ) (D ε r θ η m T:ℝ)
    (hd:0≤ D) (unit:D≤1) (ep:0<ε) (et:0≤η) (hJ:0<J) (budget:4≤ J*ε)
    (sub:Q⊆ U) (zn: ∀ p∈ U,0≤ z p) (qp: ∀ p∈ Q,Nat.Prime p∧64≤ p)
    (vp: ∀ p∈ Q,0≤ v p∧v p≤ min 1 (z p)∧v p≤ D)
    (C:ℕ→Prop) [DecidablePred C] (inside: ∀ k∈ A,k<X∧C (k+1))
    (deg: ∀ k∈ A,(hits Q (k+1)).card≤ N) (cap: ∀ k∈ A,distinct Q v (k+1)≤4)
    (big:8≤ T) (mp:0≤ m) (thin:0<θ∧θ≤1) (pay:1/T^10≤ε*θ)
    (choose:((2*N).choose N:ℝ)≤ T) (mass:Real.exp (2*reciprocal Q)≤ T)
    (sat:(∑ k∈ saturated U z s X,price U z (s+k+1))≤ m*T)
    (finish:reciprocal (familySet Q v D X N)< r^J)
    (core:reciprocal (corePool (familySet Q v D X N) X (r^J))≤1/T^32)
    (exc:((exceptions (familySet Q v D X N) X J r).card:ℝ)≤ J*m/T^3)
    (rows: ∀ q∈ Q,((pivotSites U z s X q).card:ℝ)<θ*((X:ℝ)/q) →
      (∑ k∈ range X,P30.credit C (fun q=>P31.partners Q v D q X) v D 0 X q k)≤
      (1+8*η)*∑ k∈ range X,P30.credit C (fun q=>P31.partners Q v D q X) v D s X q k) :
    let Tq:=Q.filter (fun q=>((pivotSites U z s X q).card:ℝ)<θ*((X:ℝ)/q))
    (∑ k∈ A,hinge (1+D) (distinct Q v (k+1))) ≤
      (∑ q∈ Tq, ∑ k∈ range X,P30.credit C (fun q=>P31.partners Q v D q X) v D s X q k) +
      (4*ε+32*η)*A.card + 4*(J*m/T^3)+4*(m/T^17):=by
  classical
  intro Tq
  let V:=fun k=>distinct Q v (k+1)
  let H:=familySet Q v D X N
  let E:=exceptions H X J r
  let G:=corePool H X (r^J)
  let S:= ∑ k∈ saturated U z s X,price U z (s+k+1)
  let F:=A.filter fun k=>1+D+2*ε<V k∧k∉E
  have fs:F⊆ A:=filter_subset ..
  have capH (k) (km:k∈ A):hinge (1+D) (V k)≤4 :=
    max_le (by have b:V k≤4:=cap k km; linarith) (by norm_num)
  have charged:=P31.regular U Q F z v V s X N J ε D r θ η 4 ep thin.1 et unit hJ sub zn qp vp finish (by
    intro k km
    obtain ⟨above,clean⟩:=(mem_filter.mp km).2
    change 1+D+2*ε<distinct Q v (k+1) at above
    obtain ⟨q,qm,B,bs,len,ord,dv,eqn⟩:=describe Q v k N (fun p pm=>(qp p pm).1) (by linarith) (deg k (fs km))
    exact ⟨(inside k (fs km)).1,clean,q,qm,B,bs,len,ord,dv,by linarith [(vp q qm).1,cap k (fs km)],eqn,above⟩)
    C (fun k km=>(inside k (fs km)).2) (fun k km=>capH k (fs km)) (by norm_num) rows
  have sc:0≤ S:=sum_nonneg (fun k _=>sum_nonneg (fun p pm=>mul_nonneg (zn p pm) (Nat.cast_nonneg _)))
  have reject:=P32.rejected_cost T ε θ m _ _ (reciprocal G) S big mp (Nat.cast_nonneg _) (Real.exp_pos _).le
    (sum_nonneg (fun _ _=>by positivity)) sc ⟨thin.1.le,thin.2⟩ pay choose mass core sat
  let residual:=fun k=>hinge (1+D) (V k)
  have rest (k) (km:k∈ A \ F):residual k≤2*ε+(if k∈ E then 4 else 0):=by
    obtain ⟨ka,kf⟩:=mem_sdiff.mp km
    by_cases ex:k∈ E
    · simp [ex]; exact (capH k ka).trans (by linarith)
    · have b:V k≤1+D+2*ε:=le_of_not_gt (fun above=>kf (mem_filter.mpr ⟨ka,above,ex⟩))
      simp [ex,residual,hinge]; constructor <;> linarith
  have restSum:=sum_le_sum rest
  rw [sum_add_distrib,←sum_filter] at restSum
  have count:(((A \ F).filter (fun k=>k∈ E)).card:ℝ)≤ E.card :=
    by exact_mod_cast card_le_card (show ((A \ F).filter (fun k=>k∈ E))⊆ E from fun _ km=>(mem_filter.mp km).2)
  simp only [sum_const,nsmul_eq_mul] at restSum
  have first:((A \ F).card:ℝ)≤ A.card:=by exact_mod_cast card_le_card (sdiff_subset:A \ F⊆ A)
  have second:(F.card:ℝ)≤ A.card:=by exact_mod_cast card_le_card fs
  let targetSum:= ∑ q∈ Tq, ∑ k∈ range X,P30.credit C (fun q=>P31.partners Q v D q X) v D s X q k
  change (∑ k∈ F,residual k)≤ targetSum+(2*ε+8*η*4)*F.card+4*_ at charged
  change (∑ k∈ A,residual k)≤ targetSum+_+_+_
  rw [←sum_sdiff fs]
  change (E.card:ℝ)≤_ at exc
  nlinarith only [restSum,count,exc,charged,reject,mul_le_mul_of_nonneg_left first ep.le,
    mul_le_mul_of_nonneg_left second (show 0≤2*ε+32*η by linarith)]
end
end P74.P41
end
section
namespace P74.P42
open Finset P2 P10 P75 P38 P20 P8
open P27 P28
noncomputable section
theorem compare (U P Q A:Finset ℕ) (z:ℕ→ℝ) (s X Y Z N J:ℕ) (D L ε η m T:ℝ)
    (pz:P⊆ U) (qz:Q⊆ U) (pp: ∀ p∈ P,Nat.Prime p∧p≤ Y)
    (qp: ∀ p∈ Q,Nat.Prime p∧p∉P∧Z<p∧p≤ X) (hz: ∀ p∈ U,0≤ z p∧z p≤1)
    (large:100≤ L) (hy:2≤ Y) (zl:64≤ Z) (ep:0<ε) (et:0<η) (small:η≤1/8)
    (hd:0≤ D) (unit:D≤1) (hJ:0<J) (budget:4≤ J*ε) (mp:0< m) (big:8≤ T)
    (enough:16≤ε*η*T^2) (room:m*T^(12*J+40)≤ X)
    (gap:2048*L*Real.log Y≤(1/T^4)*Real.log Z)
    (err:Real.exp (-4*L)≤η*(1/T^4)) (endp:2/(Z:ℝ)≤η*(1/T^4))
    (cost:Real.exp (32*(N+reciprocal Q+1))≤ T)
    (choose:((2*N).choose N:ℝ)≤ T) (cof:Real.exp (2*reciprocal Q)≤ T)
    (sat:((saturated U z s X).card:ℝ)≤ m*T) (satPrice:(∑ k∈ saturated U z s X,price U z (s+k+1))≤ m*T)
    (B:Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (width: ∀ a∈ B,1-D≤ price P z a.val∧price P z a.val<1∧price P z a.val≤1-D+ε)
    (inside:A⊆ range X) (bin: ∀ k∈ A,part P (k+1)∈ B)
    (deg: ∀ k∈ A,(hits Q (k+1)).card≤ N) (cap: ∀ k∈ A,distinct Q z (k+1)≤4) :
    (∑ k∈ A,hinge 2 (price P z (k+1)+price Q z (k+1))) ≤
      (∑ k∈ range X,if part P (s+k+1)∈ B then hinge 1 (price P z (s+k+1)+price Q z (s+k+1)) else 0) +
      (5*ε+32*η)*A.card+32*m/T^2+4*(J*m/T^3)+4*(m/T^17)+
      2*Real.exp (-4*L)*X*reciprocal Q+5*((X:ℝ)/Z):=by
  classical
  let v:=fun p=>min D (z p)
  let C:=fun n=>part P n∈ B
  let V:=fun k=>distinct Q v (k+1)
  let F:=fun q=>P31.partners Q v D q X
  let θ:=η*(1/T^4)^2/16
  let Tq:=Q.filter (fun q=>((pivotSites U z s X q).card:ℝ)<θ*((X:ℝ)/q))
  let W:= ∑ q∈ Tq,∑ k∈ range X,P30.credit C F v D s X q k
  have tp:0<T:=by linarith
  have t1:1≤ T:=by linarith
  have zp:0<Z:=by omega
  have denom:0≤1/T^4:=by positivity
  have b1:1/T^4≤1:=by simpa using one_div_le_one_div_of_le (by norm_num:(0:ℝ)<1) (one_le_pow₀ t1 (n:=4))
  have zl':0≤ Real.log Z:=Real.log_nonneg (by exact_mod_cast (by omega:1≤ Z))
  have yl:0≤ Real.log Y:=Real.log_nonneg (by exact_mod_cast (by omega:1≤ Y))
  have long:100*L*Real.log Y≤ Real.log Z:=by
    nlinarith only [gap,mul_le_mul_of_nonneg_right b1 zl',mul_nonneg (by linarith:0≤ L) yl]
  have capV (k) (km:k∈ A):V k≤4 :=
    (sum_le_sum (fun p (_:p∈ hits Q (k+1))=>min_le_right D (z p))).trans (cap k km)
  have wn:0≤ W:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>le_max_right ..
  have errB:=err.trans (mul_le_mul_of_nonneg_right (by linarith:η≤1) denom)
  have cn:0≤ reciprocal Q:=sum_nonneg fun _ _=>by positivity
  have res:(∑ k∈ A,hinge (1+D) (V k))≤ W +
      ((4*ε+32*η)*A.card+32*m/T^2+4*(J*m/T^3)+4*(m/T^17)):=by
    by_cases freq:1/T^4≤ probability P B
    swap
    · have rr:=P41.rare U P Q A z v s X N Y Z L D m T large hy zp long hd pp qz
        (fun p pm=>⟨(qp p pm).1,(qp p pm).2.1,(qp p pm).2.2.1.le⟩) (fun p pm=>(hz p pm).1)
        (fun _ _=>⟨min_le_right ..,min_le_left ..⟩) B (fun k km=>⟨mem_range.mp (inside km),bin k km⟩)
        deg capV mp.le big (le_of_not_ge freq) (by simpa using errB) sat
        ((Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) N])).trans cost)
      apply rr.trans
      linarith only [wn,show 0≤(4*ε+32*η)*A.card by positivity,show 0≤(J:ℝ)*m/T^3 by positivity,
        show 0≤ m/T^17 by positivity]
    obtain ⟨pos,maxθ,pay,endp',ac,rounding,tiny,sparse⟩:=P32.density T ε η (probability P B)
      (Real.exp (-4*L)) Z big ep et small freq enough (by exact_mod_cast zp) err endp
    let r:=1/T^12
    have raw:=reciprocal_bound U P Q z v D L Y Z s X N large hy hd pz qz pp
      (fun p pm=>⟨(qp p pm).1,(qp p pm).2.1,(qp p pm).2.2.1.le⟩) (fun p pm=>(hz p pm).1) (fun p _=>min_le_right ..)
      B (fun a am=>(width a am).1) (by
        have sm:=mul_le_mul_of_nonneg_right (by linarith:η≤1/2) denom
        linarith only [err,sm,freq]) zp (gap.trans (mul_le_mul_of_nonneg_right freq zl'))
    have family:=P32.frequent Q v D T (probability P B) m _ X N J big mp freq sat
      (raw.trans (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _))) choose room
    have sep:=disjoint_left.mpr (fun p (pm:p∈ P) (qm:p∈ Q)=>(qp p qm).2.1 pm)
    have transfer:=P41.frequent U Q A z v s X N J D ε r θ η m T hd unit ep et.le hJ budget qz
      (fun p pm=>(hz p pm).1) (fun p pm=>⟨(qp p pm).1,zl.trans (qp p pm).2.2.1.le⟩)
      (fun p pm=>⟨le_min hd (hz p (qz pm)).1,le_min (le_trans (min_le_left ..) unit) (min_le_right ..),min_le_left ..⟩)
      C (fun k km=>⟨mem_range.mp (inside km),bin k km⟩) deg capV big mp.le ⟨pos,maxθ⟩ pay choose cof
      satPrice family.2.1 family.2.2.1 family.2.2.2 (by
        intro q qm thin
        exact P31.transfer U P Q z v D L (2/Z) η η θ s X q Y Z pz qz sep (fun p pm=>(hz p pm).1)
          (fun p _=>min_le_right ..) qm pp (fun p pm=>⟨(qp p pm).1,(qp p pm).2.2.1.le⟩)
          hy zp large long et.le small (by positivity) endp' le_rfl B (fun a am=>(width a am).1)
          ac rounding tiny sparse thin.le)
    change _≤ W+_+_+_ at transfer
    apply transfer.trans
    linarith only [show (0:ℝ)≤32*m/T^2 by positivity]
  have main:=P40.assemble P Q A Tq F z B Y Z s X L D ε _ large hy zp hd ep.le pp qp
    (fun p pm=>hz p (qz pm)) long inside bin width (filter_subset ..) (fun q _ p pm =>
      ⟨(mem_filter.mp pm).2.1,(mem_filter.mp pm).1⟩) res
  linarith only [main]
end
end P74.P42
end
section
namespace P74.P43
open Finset P75 P38 P10 P2 P14 P8
noncomputable section
def label (J:ℕ) (u:ℝ):=if 1≤ u then J else ⌊J*u⌋₊
theorem label_spec (J:ℕ) (jp:0<J) (u:ℝ) :
    label J u≤ J∧(label J u=J↔1≤ u):=by
  by_cases h:1≤ u
  · simp [label,h]
  · have bound:=(Nat.floor_lt' jp.ne').mpr (show J*u<(J:ℝ) by
      nlinarith only [mul_lt_mul_of_pos_left (lt_of_not_ge h) (by exact_mod_cast jp:(0:ℝ)<J)])
    simp [label,h,bound.le,bound.ne]
theorem width (J i:ℕ) (jp:0<J) (im:i<J) (u ε:ℝ) (un:0≤ u)
    (which:label J u=i) (budget:1≤ J*ε) :
    let D:=1-(i:ℝ)/J
    1-D≤ u∧u<1∧u≤1-D+ε:=by
  have jp':0<(J:ℝ):=by exact_mod_cast jp
  have lo:u<1:=lt_of_not_ge fun h=>im.ne (which ▸ (label_spec J jp u).2.mpr h)
  simp [label,lo.not_ge] at which
  have left:=Nat.floor_le (mul_nonneg jp'.le un)
  have right:=Nat.lt_floor_add_one ((J:ℝ)*u)
  rw [which] at left right
  have lower:=(div_le_iff₀ jp').mpr (by linarith only [left]:(i:ℝ)≤ u*J)
  have upper:u≤(i:ℝ)/J+ε:=by
    apply le_of_mul_le_mul_right _ jp'
    nlinarith only [right,budget,div_mul_cancel₀ (i:ℝ) jp'.ne']
  dsimp; exact ⟨by linarith,lo,by linarith⟩
theorem collect (A:Finset ℕ) (X J:ℕ) (a b:ℕ→ℕ) (f g:ℕ→ℝ)
    (slope low high:ℝ) (jp:0<J) (non:0≤ slope)
    (src: ∀ k∈ A,a k≤ J) (dst: ∀ k∈ range X,b k≤ J)
    (classes: ∀ i<J,(∑ k∈ A.filter (fun k=>a k=i),f k) ≤
      (∑ k∈ range X,if b k=i then g k else 0)+slope*(A.filter (fun k=>a k=i)).card+low)
    (last:(∑ k∈ A.filter (fun k=>a k=J),f k) ≤
      (∑ k∈ range X,if b k=J then g k else 0)+high) :
    (∑ k∈ A,f k)≤(∑ k∈ range X,g k)+slope*A.card+J*low+high:=by
  let part:=fun (S:Finset ℕ) (h:ℕ→ℕ) i=>S.filter (fun k=>h k=i)
  have bounds (i) (im:i∈ range (J+1)) :
      (∑ k∈ part A a i,f k)≤(∑ k∈ part (range X) b i,g k)+slope*(part A a i).card+
      (if i=J then high else low):=by
    change (∑ k∈ A.filter _,_)≤(∑ k∈(range X).filter _,_)+_+_
    rw [sum_filter (s:=range X)]
    by_cases h:i=J
    · subst i; simp only [if_true]
      linarith only [last,mul_nonneg non (Nat.cast_nonneg (part A a J).card)]
    · rw [if_neg h]
      exact classes i (by have:=mem_range.mp im; omega)
  have totals:=sum_le_sum bounds
  have srcsum (w:ℕ→ℝ):(∑ i∈ range (J+1),∑ k∈ part A a i,w k)=∑ k∈ A,w k :=
    sum_fiberwise_of_maps_to (fun k km=>mem_range.mpr (Nat.lt_succ_of_le (src k km))) _
  have tgtsum:(∑ i∈ range (J+1),∑ k∈ part (range X) b i,g k)=∑ k∈ range X,g k :=
    sum_fiberwise_of_maps_to (fun k km=>mem_range.mpr (Nat.lt_succ_of_le (dst k km))) _
  have count:(∑ i∈ range (J+1),((part A a i).card:ℝ))=A.card:=by simpa using srcsum (fun _=>1)
  have fees:(∑ i∈ range (J+1),if i=J then high else low)=J*low+high:=by
    rw [sum_range_succ]
    simp only [if_pos rfl]
    congr 1
    exact (sum_congr rfl fun i im=>if_neg (mem_range.mp im).ne).trans (by simp)
  rw [srcsum,sum_add_distrib,sum_add_distrib,tgtsum,←mul_sum,count,fees] at totals
  linarith only [totals]
theorem compare (U P Q A:Finset ℕ) (z:ℕ→ℝ) (s X Y Z N J:ℕ) (L ε η m T H:ℝ)
    (pz:P⊆ U) (qz:Q⊆ U) (pp: ∀ p∈ P,Nat.Prime p∧p≤ Y)
    (qp: ∀ p∈ Q,Nat.Prime p∧p∉P∧Z<p∧p≤ X) (hz: ∀ p∈ U,0≤ z p∧z p≤1)
    (large:100≤ L) (hy:2≤ Y) (zl:64≤ Z) (ep:0<ε) (et:0<η) (small:η≤1/8)
    (hJ:0<J) (budget:4≤ J*ε) (mp:0< m) (big:8≤ T)
    (enough:16≤ε*η*T^2) (room:m*T^(12*J+40)≤ X)
    (gap:2048*L*Real.log Y≤(1/T^4)*Real.log Z)
    (err:Real.exp (-4*L)≤η*(1/T^4)) (endp:2/(Z:ℝ)≤η*(1/T^4))
    (cost:Real.exp (32*(N+reciprocal Q+1))≤ T)
    (choose:((2*N).choose N:ℝ)≤ T) (cof:Real.exp (2*reciprocal Q)≤ T)
    (sat:((saturated U z s X).card:ℝ)≤ m*T) (satPrice:(∑ k∈ saturated U z s X,price U z (s+k+1))≤ m*T)
    (xr:100*L*Real.log Y≤ Real.log X) (hH:1≤ H) (xp:0<X)
    (inside:A⊆ range X) (deg: ∀ k∈ A,(hits Q (k+1)).card≤ N)
    (cap: ∀ k∈ A,distinct Q z (k+1)≤4) :
    let errRows:=2*Real.exp (-4*L)*X*reciprocal Q+5*((X:ℝ)/Z)
    let errLow:=32*m/T^2+4*(J*m/T^3)+4*(m/T^17)+errRows
    let errHigh:=2*Real.exp (-4*L)*X*(H-1)+4*X*Real.exp (2*mean P z-H/4)+errRows
    (∑ k∈ A,hinge 2 (price P z (k+1)+price Q z (k+1))) ≤
      (∑ k∈ range X,hinge 1 (price P z (s+k+1)+price Q z (s+k+1)))+
      (5*ε+32*η)*A.card+J*errLow+errHigh:=by
  classical
  intro errRows errLow errHigh
  let u:=price P z
  let a:=fun k=>label J (u (k+1))
  let b:=fun k=>label J (u (s+k+1))
  have un (n):0≤ u n:=sum_nonneg fun p pm=>mul_nonneg (hz p (pz pm)).1 (Nat.cast_nonneg _)
  have zp:0<Z:=by omega
  have long:100*L*Real.log Y≤ Real.log Z:=by
    have d1:1/T^4≤1:=by
      simpa using one_div_le_one_div_of_le (by norm_num:(0:ℝ)<1) (one_le_pow₀ (by linarith:1≤ T) (n:=4))
    have zl':0≤ Real.log Z:=Real.log_nonneg (by exact_mod_cast (by omega:1≤ Z))
    have yl:0≤ Real.log Y:=Real.log_nonneg (by exact_mod_cast (by omega:1≤ Y))
    nlinarith only [gap,mul_le_mul_of_nonneg_right d1 zl',mul_nonneg (by linarith:0≤ L) yl]
  apply collect A X J a b _ _ _ errLow errHigh hJ (by positivity)
    (fun _ _=>(label_spec J hJ _).1) (fun _ _=>(label_spec J hJ _).1)
  · intro i im
    let D:=1-(i:ℝ)/J
    let B:Set (Nat.factoredNumbers P):= {x | label J (u x.val)=i}
    have cls (n):part P n∈ B↔label J (u n)=i:=by
      change label J (price P z (part P n).val)=i↔_; rw [P27.price_part]
    have hd:0≤ D:=sub_nonneg.mpr ((div_le_one (by exact_mod_cast hJ)).mpr (by exact_mod_cast im.le))
    let Ai:=A.filter (fun k=>a k=i)
    have sub:Ai⊆ A:=filter_subset ..
    have est:=P42.compare U P Q Ai z s X Y Z N J D L ε η m T pz qz pp qp hz large hy zl ep et small
      hd (by dsimp [D]; linarith [show (0:ℝ)≤(i:ℝ)/J by positivity]) hJ budget mp big enough room gap err endp cost choose cof sat satPrice B
      (fun x xm=>width J i hJ im _ ε (un _) xm (by linarith)) (sub.trans inside)
      (fun k km=>(cls _).mpr (mem_filter.mp km).2) (fun k km=>deg k (sub km)) (fun k km=>cap k (sub km))
    simp only [cls] at est
    dsimp only [errLow,errRows]
    change (∑ k∈ Ai,_)≤(∑ k∈ range X,if label J (u (s+k+1))=i then _ else 0)+_+_
    linarith only [est]
  · let Ai:=A.filter (fun k=>a k=J)
    have sub:Ai⊆ A:=filter_subset ..
    have est:=P39.high_class P Q Ai z s X Y Z L H large hy xp zp pp qp
      (fun p pm=>hz p (pz pm)) (fun p pm=>hz p (qz pm)) xr long hH (sub.trans inside)
      (fun k km=>(label_spec J hJ _).2.mp (mem_filter.mp km).2)
    change (∑ k∈ Ai,_)≤(∑ k∈ range X,if label J (u (s+k+1))=J then _ else 0)+_
    simp only [(label_spec J hJ _).2]
    dsimp only [u,errHigh,errRows]
    linarith only [est]
end
end P74.P43
end
section
namespace P74.P44
open Finset P38 P22 P27 P10 P2 P14
noncomputable section
theorem clean (U Q A:Finset ℕ) (z:ℕ→ℝ) (s X N J:ℕ) (m T ε c Y:ℝ)
    (inside:A⊆ range X) (sub:Q⊆ U) (up: ∀ p∈ U,Nat.Prime p)
    (hz: ∀ p∈ U,0≤ z p∧z p≤1) (hJ:0<J) (ep:0≤ε) (small:ε≤1) (budget:5≤ J*ε)
    (big:8≤ T) (mp:0< m) (room:m*T^(12*J+40)≤ X)
    (rank:Real.exp (32*(N+reciprocal Q+1))≤ T) (choose:((2*N).choose N:ℝ)≤ T)
    (sat:((saturated U z s X).card:ℝ)≤ m*T) (yp:1≤ Y) (cp:0≤ c)
    (degree:Y*Real.exp (c*reciprocal Q)≤(1+c)^N) (count:J*m/T^3≤ X/Y) :
    ∃ G⊆ A,(∀ k∈ G,(hits Q (k+1)).card≤ N∧distinct Q z (k+1)≤4) ∧
      (∑ k∈ A \ G,price U z (k+1))≤8*(X/Y)*(2*mean U z+Real.log Y+1):=by
  classical
  let E:=exceptions (familySet Q z 1 X N) X J (1/T^12)
  let B:=(range X).filter fun k=>N<(Q ∩ (k+1).primeFactors).card
  let G:=A.filter fun k=>k∉B∧k∉E
  have qprime (p) (pm:p∈ Q):=up p (sub pm)
  have raw:=P35.unconditional U Q z z s X N sub qprime (fun p pm=>(hz p pm).1) (fun _ _=>le_rfl)
  have mn:0≤ reciprocal Q:=sum_nonneg (fun _ _=>by positivity)
  have rank':Real.exp (16*(N+reciprocal Q+1))≤ T:=(Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) N])).trans rank
  have Fp:0≤(X:ℝ)*reciprocal (familySet Q z 1 X N):=mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _=>by positivity)
  have costs:=P32.frequent Q z 1 T 1 m _ X N J big mp
    (by simpa using one_div_le_one_div_of_le (by norm_num:(0:ℝ)<1) (one_le_pow₀ (by linarith:1≤ T) (n:=4)))
    sat (by
      have h:=raw.trans (mul_le_mul_of_nonneg_left rank' (Nat.cast_nonneg _))
      linarith only [h,Fp]) choose room
  have gs:G⊆ A:=filter_subset ..
  refine ⟨G,gs,?_,?_⟩
  · intro k km
    have idx:=inside (gs km)
    obtain ⟨_,notB,notE⟩:=mem_filter.mp km
    have dg:(Q ∩ (k+1).primeFactors).card≤ N :=
      le_of_not_gt fun h=>notB (mem_filter.mpr ⟨idx,h⟩)
    have eqn:hits Q (k+1)=Q ∩ (k+1).primeFactors:=by
      ext p
      simp only [hits,mem_filter,mem_inter]
      exact ⟨fun h=>⟨h.1,Nat.mem_primeFactors.mpr ⟨qprime p h.1,h.2,by omega⟩⟩,
        fun h=>⟨h.1,(Nat.mem_primeFactors.mp h.2).2.1⟩⟩
    have bd:=source_price Q z ε (1/T^12) X k N J (mem_range.mp idx) hJ ep small budget
      (fun p pm=>(hz p (sub pm)).1) (fun p pm=>(hz p (sub pm)).2) dg costs.2.1 notE
    unfold distinct; rw [eqn]
    exact ⟨dg,by linarith⟩
  · let V:=fun k=>price U z (k+1)
    have nn (k):0≤ V k:=sum_nonneg fun p pm=>mul_nonneg (hz p pm).1 (Nat.cast_nonneg _)
    let loss:=4*(X/Y)*(2*mean U z+Real.log Y+1)
    have bsum: ∑ k∈ B,V k≤ loss:=P34.pool_degree_price U Q z X N c Y up hz qprime cp yp degree
    have esum: ∑ k∈ range X ∩ E,V k≤ loss:=P34.price_of_card_bound U _ z X Y yp up hz inter_subset_left
      ((by exact_mod_cast card_le_card (inter_subset_right (s₁:=range X) (s₂:=E)):_≤(E.card:ℝ)).trans
        (costs.2.2.2.trans count))
    have inc:A \ G⊆ B ∪ (range X ∩ E):=by
      intro k km
      obtain ⟨ka,kg⟩:=mem_sdiff.mp km
      by_cases hb:k∈ B
      · exact mem_union_left _ hb
      · exact mem_union_right _ (mem_inter.mpr ⟨inside ka,by_contra fun en=>kg (mem_filter.mpr ⟨ka,hb,en⟩)⟩)
    have u:=sum_union_inter (s₁:=B) (s₂:=range X ∩ E) (f:=V)
    have overlap:=sum_nonneg (s:=B ∩ (range X ∩ E)) (fun k _=>nn k)
    have removed:=sum_le_sum_of_subset_of_nonneg inc (fun k _ _=>nn k)
    change (∑ k∈ A \ G,V k)≤_
    dsimp [loss] at bsum esum
    linarith only [u,overlap,removed,bsum,esum]
theorem lift (U B Q A G:Finset ℕ) (z:ℕ→ℝ) (s X:ℕ) (band lost err:ℝ)
    (bs:B⊆ U) (qs:Q⊆ B) (gs:G⊆ A) (nn: ∀ p∈ U,0≤ z p)
    (cheap:(∑ k∈ A,price (B \ Q) z (k+1))≤ band)
    (removed:(∑ k∈ A \ G,price U z (k+1))≤ lost)
    (paid:(∑ k∈ G,P75.hinge 2 (price (U \ B) z (k+1)+price Q z (k+1))) ≤
      (∑ k∈ range X,P75.hinge 1 (price (U \ B) z (s+k+1)+price Q z (s+k+1)))+err) :
    (∑ k∈ A,P75.hinge 2 (price U z (k+1))) ≤
      (∑ k∈ range X,P75.hinge 1 (price U z (s+k+1)))+err+lost+band:=by
  have pos (n) (S:Finset ℕ) (sub:S⊆ U):0≤ price S z n :=
    sum_nonneg fun p pm=>mul_nonneg (nn p (sub pm)) (Nat.cast_nonneg _)
  have bn (n):=pos n (B \ Q) (sdiff_subset.trans bs)
  have split (n):price U z n=price (U \ B) z n+price Q z n+price (B \ Q) z n:=by
    have h:=sum_sdiff (f:=fun p=>z p*(n.factorization p:ℝ)) bs
    have h':=sum_sdiff (f:=fun p=>z p*(n.factorization p:ℝ)) qs
    unfold price; linarith only [h,h']
  have src (k:ℕ):P75.hinge 2 (price U z (k+1))≤
      P75.hinge 2 (price (U \ B) z (k+1)+price Q z (k+1))+price (B \ Q) z (k+1):=by
    rw [split]
    unfold P75.hinge
    grind [bn (k+1)]
  have tgt (k:ℕ):P75.hinge 1 (price (U \ B) z (s+k+1)+price Q z (s+k+1))≤
      P75.hinge 1 (price U z (s+k+1)):=by
    rw [split]; apply max_le_max_right; linarith only [bn (s+k+1)]
  have small:=(sum_le_sum_of_subset_of_nonneg gs (fun k _ _=>bn (k+1))).trans cheap
  have rs:=(sum_le_sum (fun k (_:k∈ A \ G) =>
    (show P75.hinge 2 (price U z (k+1))≤ price U z (k+1) from
      max_le (by linarith) (pos (k+1) U Subset.rfl)))).trans removed
  have hs:=sum_le_sum (fun k (_:k∈ G)=>src k)
  rw [sum_add_distrib] at hs
  have ht:=sum_le_sum (fun k (_:k∈ range X)=>tgt k)
  rw [←sum_sdiff gs]
  linarith only [rs,hs,ht,small,paid]
end
end P74.P44
end
section
namespace P74.P45
open Finset P0
theorem split_at (f:ℕ→ℝ) (s a b:ℕ) :
    block f s (a+b)=block f s a + block f (s+a) b:=by
  simp [block,Finset.sum_range_add,Nat.add_assoc]
theorem period_block (f:ℕ→ℝ) {L:ℕ} (h: ∀ n,f (n+L)=f n) (s:ℕ) :
    block f s L=block f 0 L:=by
  induction s with
  | zero=>rfl
  | succ s ih =>
    have h1:=split_at f s 1 L
    have h2:=split_at f s L 1
    rw [Nat.add_comm 1 L] at h1
    rw [h2] at h1
    have one (a:ℕ):block f a 1=f (a+1):=by simp [block]
    rw [one,one,show s+L+1=(s+1)+L by omega,h,ih] at h1
    linarith
theorem remove_periods (f:ℕ→ℝ) {L:ℕ} (h: ∀ n,f (n+L)=f n)
    (k r s:ℕ) :
    block f s (L*k+r)=k * block f 0 L + block f (s+L*k) r:=by
  induction k generalizing s with
  | zero=>simp
  | succ k ih =>
    rw [Nat.mul_succ,show L*k+L+r=L+(L*k+r) by omega,split_at,ih,period_block f h]
    rw [show s+L+L*k=s+(L*k+L) by omega,Nat.cast_succ]
    ring
theorem remainder_bound (f:ℕ→ℝ) {d Q r:ℕ} (hd:0 < d) (hr:r < d*Q)
    {B:ℝ} (hB:0≤ B) (bound: ∀ x, |f x| ≤ if d∣ x then B else 0)
    (s:ℕ): |block f s r| ≤ Q*B:=by
  let g:=fun x=>if d∣ x then (1:ℝ) else 0
  have hb:=split g s r
  change block (fun x=>if d∣ x then (1:ℝ) else 0) 0 (s+r) =
    block (fun x=>if d∣ x then (1:ℝ) else 0) 0 s + block g s r at hb
  rw [initial_block,initial_block] at hb
  have hh:=Nat.add_div_le_div_add_div_add_one s r d
  have hq:r/d < Q:=(Nat.div_lt_iff_lt_mul hd).mpr (by simpa [Nat.mul_comm] using hr)
  have hn:(s+r)/d≤ s/d+Q:=by omega
  have hn':(((s+r)/d:ℕ):ℝ)≤((s/d:ℕ):ℝ) + Q:=by exact_mod_cast hn
  have cap:block g s r≤ Q:=by linarith
  calc
    |block f s r| ≤ ∑ k∈ range r, |f (s+k+1)| := Finset.abs_sum_le_sum_abs _ _
    _≤ ∑ k∈ range r,g (s+k+1)*B:=by
      apply Finset.sum_le_sum
      intro k _
      simpa [g,ite_mul] using bound (s+k+1)
    _=block g s r * B:=by simp [block,Finset.sum_mul]
    _≤ Q*B:=mul_le_mul_of_nonneg_right cap hB
theorem periodic_divisor_transfer (f:ℕ→ℝ) {d Q:ℕ} (hd:0 < d) (hQ:0 < Q)
    (per: ∀ n,f (n+d*Q)=f n)
    {B:ℝ} (hB:0≤ B) (bound: ∀ x, |f x| ≤ if d∣ x then B else 0)
    (s X:ℕ): |block f 0 X - block f s X| ≤ 2*Q*B:=by
  let L:=d*Q
  have hl:0 < L:=Nat.mul_pos hd hQ
  let r:=X%L
  let k:=X/L
  have rep:L*k+r=X:=Nat.div_add_mod X L
  have a:=remove_periods f per k r 0
  have b:=remove_periods f per k r s
  change block f 0 (L*k+r)=_ at a
  change block f s (L*k+r)=_ at b
  rw [rep] at a b
  have rr:r < d*Q:=Nat.mod_lt X hl
  have ha:=abs_le.mp (remainder_bound f hd rr hB bound (0+L*k))
  have hb:=abs_le.mp (remainder_bound f hd rr hB bound (s+L*k))
  apply abs_le.mpr
  constructor <;> linarith
end P74.P45
end
section
namespace P74.P46
abbrev Entry:=ℕ × Bool
def ordered:ℕ→List Entry→Prop
  | _,[]=>True
  | cap,(p,_) :: xs=>0 < p∧p≤ cap∧ordered p xs
def hits:List Entry→ℕ
  | []=>1
  | (p,true) :: xs=>p * hits xs
  | (_,false) :: xs=>hits xs
def bounds:List Entry→ℕ→ℕ→ℤ × ℤ
  | [],_,_=>(1,1)
  | (p,hit) :: xs,d,X =>
    let skip:=bounds xs d X
    if d*p≤ X then
      if hit then
        let take:=bounds xs (d*p) X
        (2*skip.1-take.2,2*skip.2-take.1)
      else skip
    else (0,if hit then 2*skip.2 else skip.2)
theorem positive_hits {cap xs} (ord:ordered cap xs):0 < hits xs:=by
  induction xs generalizing cap with
  | nil=>decide
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    obtain ⟨hp,_,ht⟩:=ord
    cases b <;> simp only [hits]
    · exact ih ht
    · exact Nat.mul_pos hp (ih ht)
theorem universal (xs:List Entry) (d X:ℕ) :
    (bounds xs d X).1≤1∧1≤(bounds xs d X).2:=by
  induction xs generalizing d with
  | nil=>simp [bounds]
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    have hs:=ih d
    have ht:=ih (d*p)
    by_cases h:d*p≤ X <;> cases b <;> simp [bounds,h] <;> omega
theorem reserve {xs cap d X} (ord:ordered cap xs)
    (room:d * hits xs * cap≤ X):bounds xs d X=(1,1):=by
  induction xs generalizing cap d with
  | nil=>rfl
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    obtain ⟨hp,hcap,ho⟩:=ord
    have hx:1≤ hits xs:=positive_hits ho
    cases b <;> simp only [hits] at room
    · have r:=Nat.le_trans (Nat.mul_le_mul_left (d * hits xs) hcap) room
      have fit:d*p≤ X:=by
        have hd:=Nat.mul_le_mul_left d hx
        simp only [Nat.mul_one] at hd
        exact Nat.le_trans (Nat.mul_le_mul_right p hd) r
      simp [bounds,fit,ih ho r]
    · have r:=Nat.le_trans (Nat.mul_le_mul_left (d * (p * hits xs)) hcap) room
      have rt:d*p * hits xs * p≤ X:=by simpa [Nat.mul_assoc] using r
      have rs:d * hits xs * p≤ X:=by
        have h:=Nat.mul_le_mul_right (hits xs) (Nat.mul_le_mul_left d (show 1≤ p from hp))
        simp only [Nat.mul_one] at h
        exact Nat.le_trans (Nat.mul_le_mul_right p h) rt
      have fit:d*p≤ X:=by
        have hd:=Nat.mul_le_mul_left d hx
        simp only [Nat.mul_one] at hd
        exact Nat.le_trans (Nat.mul_le_mul_right p hd) rs
      simp [bounds,fit,ih ho rt,ih ho rs]
theorem reference {xs cap d X} (ord:ordered cap xs)
    (room:d * hits xs≤ X) :
    0≤(bounds xs d X).1∧(bounds xs d X).2≤2:=by
  induction xs generalizing cap d with
  | nil=>simp [bounds]
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    obtain ⟨hp,_,ho⟩:=ord
    cases b <;> simp only [hits] at room
    · have hh:=ih ho room
      by_cases fit:d*p≤ X <;> simp [bounds,fit] <;> omega
    · have rt:d*p * hits xs≤ X:=by simpa [Nat.mul_assoc] using room
      have rs:d * hits xs * p≤ X:=by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using room
      have fit:d*p≤ X:=by
        have h:=Nat.mul_le_mul_left (d*p) (show 1≤ hits xs from positive_hits ho)
        simpa only [Nat.mul_one] using Nat.le_trans h rt
      have hs:=reserve ho rs
      have ht:=ih ho rt
      simp [bounds,fit,hs] <;> omega
end P74.P46
end
section
namespace P74.P47
open P75 P46
noncomputable def sample (z:ℕ→ℝ) :
    List Entry→(ℕ→ℝ→List Entry→ℝ)→ℝ
  | [],f=>f 1 0 []
  | (p,false)::xs,f=>sample z xs (fun d s rest=>f d s ((p,false)::rest))
  | (p,true)::xs,f =>
    (sample z xs (fun d s rest=>f d s ((p,true)::rest)) +
     sample z xs (fun d s rest=>f (p*d) (z p+s) rest)) / 2
theorem sample_mono {z xs cap} (ho:ordered cap xs)
    {f g:ℕ→ℝ→List Entry→ℝ}
    (h: ∀ d s rest,ordered cap rest→d * hits rest=hits xs →
      f d s rest≤ g d s rest):sample z xs f≤ sample z xs g:=by
  induction xs generalizing cap f g with
  | nil=>exact h 1 0 [] trivial rfl
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    obtain ⟨hp,hcap,ht⟩:=ho
    have weaken {ys} (hys:ordered p ys):ordered cap ys:=by
      cases ys with
      | nil=>trivial
      | cons e ys =>
        rcases e with ⟨q,b⟩
        exact ⟨hys.1,Nat.le_trans hys.2.1 hcap,hys.2.2⟩
    cases b
    · apply ih ht
      intro d s rest hr he
      exact h d s ((p,false)::rest) ⟨hp,hcap,hr⟩ he
    · simp only [sample]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply add_le_add
      · apply ih ht
        intro d s rest hr he
        apply h d s ((p,true)::rest) ⟨hp,hcap,hr⟩
        simpa [hits,Nat.mul_left_comm] using congrArg (p * ·) he
      · apply ih ht
        intro d s rest hr he
        apply h (p*d) (z p+s) rest (weaken hr)
        simpa [hits,Nat.mul_assoc] using congrArg (p * ·) he
def prices (z:ℕ→ℝ):List Entry→List ℝ
  | []=>[]
  | (_,false)::xs=>prices z xs
  | (p,true)::xs=>z p :: prices z xs
theorem sample_price (z:ℕ→ℝ) (xs:List Entry) (f:ℝ→ℝ) (t:ℝ) :
    sample z xs (fun _ s _=>f (t+s))=avg f (prices z xs) t:=by
  induction xs generalizing t with
  | nil=>simp [sample,prices,avg]
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    cases b <;> simp [sample,prices,avg, ←add_assoc,ih]
theorem sample_zero (z:ℕ→ℝ) (xs:List Entry) :
    sample z xs (fun _ _ _=>0)=0:=by
  induction xs with
  | nil=>rfl
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    cases b <;> simp [sample,ih]
def multiplier (rest:List Entry) (d X:ℕ):ℝ :=
  if d≤ X then ((bounds rest d X).1:ℝ) else 0
noncomputable def row (z:ℕ→ℝ) (xs:List Entry) (pivotProduct X:ℕ)
    (h:ℝ→ℝ):ℝ :=
  sample z xs (fun d s rest=>h s * multiplier rest (pivotProduct*d) X)
theorem row_le {z xs cap} (ho:ordered cap xs) (D X:ℕ)
    (h:ℝ→ℝ) (hh: ∀ s,0≤ h s) :
    row z xs D X h≤ avg h (prices z xs) 0:=by
  rw [←sample_price]; simp only [zero_add]
  apply sample_mono ho
  intro d s rest _ _
  have hu:=(universal rest (D*d) X).1
  unfold multiplier
  split
  · exact mul_le_of_le_one_right (hh s) (by exact_mod_cast hu)
  · simp [hh]
theorem row_nonneg {z xs cap} (ho:ordered cap xs) {D X:ℕ}
    (room:D*hits xs≤ X) (h:ℝ→ℝ) (hh: ∀ s,0≤ h s) :
    0≤ row z xs D X h:=by
  rw [←sample_zero z xs]
  apply sample_mono ho
  intro d s rest hr he
  have rr:D*d*hits rest≤ X:=by simpa [Nat.mul_assoc,he] using room
  have fit:D*d≤ X:=by
    have pos:=positive_hits hr
    exact Nat.le_trans (by simpa using Nat.mul_le_mul_left (D*d) (show 1≤ hits rest from pos)) rr
  simp only [multiplier,if_pos fit]
  exact mul_nonneg (hh s) (by exact_mod_cast (reference hr rr).1)
theorem row_exact {z xs cap} (ho:ordered cap xs) {D X:ℕ}
    (room:D*hits xs*cap≤ X) (fit0:D*hits xs≤ X) (h:ℝ→ℝ) :
    row z xs D X h=avg h (prices z xs) 0:=by
  rw [←sample_price]; simp only [zero_add]
  have eqn (d:ℕ) (rest:List Entry) (hr:ordered cap rest)
      (he:d*hits rest=hits xs):multiplier rest (D*d) X=1:=by
    have rr:D*d*hits rest*cap≤ X:=by simpa [Nat.mul_assoc,he] using room
    have rt:D*d*hits rest≤ X:=by simpa [Nat.mul_assoc,he] using fit0
    have fit:D*d≤ X:=by
      exact Nat.le_trans (by simpa using Nat.mul_le_mul_left (D*d) (show 1≤ hits rest from positive_hits hr)) rt
    simp [multiplier,fit,reserve hr rr]
  apply le_antisymm <;> apply sample_mono ho <;> intro d s rest hr he <;> simp [eqn d rest hr he]
end P74.P47
end
section
namespace P74.P48
open P46 P75 P47
theorem avg_sub (f g:ℝ→ℝ) (xs:List ℝ) (s:ℝ) :
    avg (fun t=>f t - g t) xs s=avg f xs s - avg g xs s:=by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>simp only [avg,ih]; ring
theorem avg_shift (f:ℝ→ℝ) (c:ℝ) (xs:List ℝ) (s:ℝ) :
    avg (fun t=>f (t+c)) xs s=avg f xs (s+c):=by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>simp only [avg,ih]; rw [add_right_comm s x c]
def mixed (v c d t:ℝ):ℝ:=marginal v (t+c) d - marginal v t d
theorem mixed_nonneg {v c d:ℝ} (hc:0≤ c) (hd:0≤ d) (s:ℝ) :
    0≤ mixed v c d s:=by unfold mixed marginal hinge; grind
theorem avg_cons_marginal (v c d:ℝ) (ys:List ℝ) :
    avg (fun t=>marginal v t d) (c::ys) 0 =
    avg (fun t=>marginal v t d) ys 0 + avg (mixed v c d) ys 0 / 2:=by
  change _=_ + avg (fun t=>marginal v (t+c) d - marginal v t d) ys 0 / 2
  rw [avg_sub,avg_shift (fun t=>marginal v t d)]
  simp only [avg,zero_add]
  ring
noncomputable def pivot (z:ℕ→ℝ) (v:ℝ) (p X:ℕ):List Entry→ℝ
  | []=>marginal v 0 (z p)
  | (_,false)::xs=>pivot z v p X xs
  | (r,true)::xs=>pivot z v p X xs + row z xs (p*r) X (mixed v (z r) (z p)) / 2
noncomputable def cert (z:ℕ→ℝ) (v:ℝ) (X:ℕ):List Entry→ℝ
  | []=>0
  | (_,false)::xs=>cert z v X xs
  | (p,true)::xs=>pivot z v p X xs + cert z v X xs
theorem pivot_le {z:ℕ→ℝ} (hz: ∀ p,0≤ z p) (v:ℝ) (p X:ℕ)
    {xs cap} (ord:ordered cap xs) :
    pivot z v p X xs≤ avg (fun t=>marginal v t (z p)) (prices z xs) 0:=by
  induction xs generalizing cap with
  | nil=>rfl
  | cons e xs ih =>
    rcases e with ⟨r,b⟩
    obtain ⟨_,_,ho⟩:=ord
    cases b
    · exact ih ho
    · simp only [pivot,prices,avg_cons_marginal]
      linarith [ih ho,row_le (z:=z) ho (p*r) X _ (mixed_nonneg (hz r) (hz p) (v:=v))]
theorem pivot_exact {z:ℕ→ℝ} {v:ℝ} {p X cap:ℕ} {xs}
    (ord:ordered cap xs) (room:p*hits xs*cap≤ X) (fit:p*hits xs≤ X) :
    pivot z v p X xs=avg (fun t=>marginal v t (z p)) (prices z xs) 0:=by
  induction xs generalizing cap with
  | nil=>rfl
  | cons e xs ih =>
    rcases e with ⟨r,b⟩
    obtain ⟨hr,hcap,ho⟩:=ord
    cases b
    · exact ih ho (Nat.le_trans (Nat.mul_le_mul_left _ hcap) room) fit
    · have rf:p*r*hits xs≤ X:=by simpa [hits,Nat.mul_assoc] using fit
      have rr:p*r*hits xs*r≤ X:=Nat.le_trans (Nat.mul_le_mul_left _ hcap)
        (by simpa [hits,Nat.mul_assoc] using room)
      have rf':p*hits xs*r≤ X:=by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using rf
      have lt:p*hits xs≤ X:=Nat.le_trans
        (by simpa using Nat.mul_le_mul_left (p*hits xs) (show 1≤ r from hr)) rf'
      simp only [pivot,prices,avg_cons_marginal]
      rw [row_exact ho rr rf,ih ho rf' lt]
theorem cert_exact {z:ℕ→ℝ} {v:ℝ} {X cap:ℕ} {xs}
    (ord:ordered cap xs) (hroom:hits xs * cap≤ X) (hfit:hits xs≤ X) :
    cert z v X xs=2*(avg (hinge v) (prices z xs) 0 - hinge v 0):=by
  induction xs generalizing cap with
  | nil=>simp [cert,prices,avg]
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    obtain ⟨hp,hcap,ho⟩:=ord
    cases b
    · exact ih ho (Nat.le_trans (Nat.mul_le_mul_left _ hcap) hroom) hfit
    · have fit:p*hits xs≤ X:=hfit
      have room:p*hits xs*p≤ X:=Nat.le_trans (Nat.mul_le_mul_left _ hcap) hroom
      have tailroom:hits xs*p≤ X:=by simpa [Nat.mul_comm] using fit
      have tailfit:hits xs≤ X:=Nat.le_trans
        (by simpa using Nat.mul_le_mul_left (hits xs) (show 1≤ p from hp)) tailroom
      simp only [cert,prices,avg]
      rw [pivot_exact ho room fit,ih ho tailroom tailfit]
      simp only [marginal,avg_sub,avg_shift,zero_add]
      ring
theorem avg_hinge_lower (v:ℝ) (xs:List ℝ) (s:ℝ) :
    s + xs.sum/2 - v≤ avg (hinge v) xs s:=by
  induction xs generalizing s with
  | nil=>simpa [avg,List.sum_nil,hinge] using le_max_left (s-v) 0
  | cons x xs ih =>
    simp only [List.sum_cons,avg]
    linarith [ih s,ih (s+x)]
theorem pivot_nonneg {z:ℕ→ℝ} (hz: ∀ p,0≤ z p) {v:ℝ}
    {p X cap:ℕ} {xs} (ord:ordered cap xs) (fit:p*hits xs≤ X) :
    0≤ pivot z v p X xs:=by
  induction xs generalizing cap with
  | nil=>simp only [pivot,marginal,hinge]; have:=hz p; grind
  | cons e xs ih =>
    rcases e with ⟨r,b⟩
    obtain ⟨hr,_,ho⟩:=ord
    cases b
    · exact ih ho fit
    · have rt:p*r*hits xs≤ X:=by simpa [hits,Nat.mul_assoc] using fit
      have ft:p*hits xs≤ X:=Nat.le_trans (by
        simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
          Nat.mul_le_mul_left (p*hits xs) (show 1≤ r from hr)) rt
      simp only [pivot]
      exact add_nonneg (ih ho ft) (div_nonneg (row_nonneg ho rt _ (mixed_nonneg (hz r) (hz p))) (by norm_num))
theorem top_pivot_bound {z:ℕ→ℝ} (hz: ∀ p,0≤ z p) {v:ℝ} (hv:0≤ v)
    {p X cap:ℕ} {xs} (ord:ordered cap xs) (fit:p*hits xs≤ X) :
    z p + (prices z xs).sum - 2*v ≤
      pivot z v p X xs + 2*(avg (hinge v) (prices z xs) 0 - hinge v 0):=by
  have h0:hinge v 0=0:=max_eq_right (by linarith)
  induction xs generalizing cap with
  | nil =>
    simp only [prices,List.sum_nil,pivot,avg,marginal,zero_add,add_zero,h0]
    have:=le_max_left (z p-v) 0
    unfold hinge; linarith
  | cons e xs ih =>
    rcases e with ⟨r,b⟩
    obtain ⟨hr,_,ho⟩:=ord
    cases b
    · exact ih ho fit
    · have ft:p*r*hits xs≤ X:=by simpa [hits,Nat.mul_assoc] using fit
      have room:p*hits xs*r≤ X:=by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ft
      have fit':p*hits xs≤ X:=Nat.le_trans
        (by simpa using Nat.mul_le_mul_left (p*hits xs) (show 1≤ r from hr)) room
      have hn:=row_nonneg (z:=z) ho ft _ (mixed_nonneg (v:=v) (hz r) (hz p))
      simp only [prices,List.sum_cons,pivot,pivot_exact ho room fit',avg,h0,zero_add,sub_zero]
      simp only [marginal,avg_sub,avg_shift,zero_add]
      linarith [avg_hinge_lower v (prices z xs) (z p),avg_hinge_lower v (prices z xs) (z r)]
theorem cert_reference {z:ℕ→ℝ} (hz: ∀ p,0≤ z p) {v:ℝ} (hv:0≤ v) (hv':v≤1)
    {xs cap X} (ord:ordered cap xs) (fit:hits xs≤ X) :
    hinge (v+1) (prices z xs).sum≤ cert z v X xs:=by
  induction xs generalizing cap with
  | nil=>simp [prices,cert,hinge]; linarith
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    obtain ⟨hp,_,ho⟩:=ord
    cases b
    · exact ih ho fit
    · have ft:p * hits xs≤ X:=fit
      have room:hits xs * p≤ X:=by simpa [Nat.mul_comm] using ft
      have rt:hits xs≤ X:=Nat.le_trans
        (by simpa using Nat.mul_le_mul_left (hits xs) (show 1≤ p from hp)) room
      have bound:=top_pivot_bound hz hv ho ft
      rw [← cert_exact (z:=z) (v:=v) ho room rt] at bound
      have pos:=le_trans (le_max_right _ _) (ih ho rt)
      simp only [cert,prices,List.sum_cons,hinge]
      exact max_le (by linarith) (add_nonneg (pivot_nonneg hz ho ft) pos)
theorem avg_marginal_upper {v t:ℝ} (ht:0≤ t) {xs:List ℝ}
    (hn: ∀ x∈ xs,0≤ x) (s:ℝ) :
    avg (fun w=>marginal v w t) xs s≤ marginal v (s+xs.sum) t:=by
  induction xs generalizing s with
  | nil=>simp [avg]
  | cons x xs ih =>
    have hx:=hn x (by simp)
    have tail: ∀ a∈ xs,0≤ a:=fun a ha=>hn a (by simp [ha])
    have inc:=mixed_nonneg (v:=v) hx ht (s+xs.sum)
    unfold mixed at inc
    simp only [avg,List.sum_cons]
    have h1:=ih tail s
    have h2:=ih tail (s+x)
    rw [show s+xs.sum+x=s+(x+xs.sum) by ring] at inc
    rw [add_assoc] at h2
    linarith
theorem price_nonneg {z:ℕ→ℝ} (hz: ∀ p,0≤ z p) (xs:List Entry) :
    ∀ x∈ prices z xs,0≤ x:=by
  induction xs with
  | nil=>simp [prices]
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    cases b <;> simp only [prices,List.mem_cons]
    · exact ih
    · rintro x (rfl | h)
      · exact hz p
      · exact ih _ h
theorem cert_target {z:ℕ→ℝ} (hz: ∀ p,0≤ z p) (v:ℝ) (X:ℕ)
    {xs cap} (ord:ordered cap xs) :
    cert z v X xs≤ hinge v (prices z xs).sum:=by
  induction xs generalizing cap with
  | nil=>exact le_max_right _ _
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    obtain ⟨_,_,ho⟩:=ord
    cases b
    · exact ih ho
    · have h:=le_trans (pivot_le hz v p X ho)
        (avg_marginal_upper (hz p) (price_nonneg hz xs) 0)
      simp only [zero_add,marginal] at h
      simp only [cert,prices,List.sum_cons]
      rw [add_comm (z p)]
      linarith [ih ho]
end P74.P48
end
section
namespace P74.P49
open Finset ArithmeticFunction P75 P47 P46
open P48 P0
def flags (pool:List ℕ) (x:ℕ):List Entry :=
  pool.map (fun p=>(p,decide (p∣ x)))
theorem flags_ordered (xs:List ℕ) (x t cap:ℕ) :
    ordered cap (flags xs t)→ ordered cap (flags xs x):=by
  induction xs generalizing cap with
  | nil=>exact id
  | cons p xs ih =>
    intro h
    exact ⟨h.1,h.2.1,ih p h.2.2⟩
theorem hits_filter (xs:List ℕ) (x:ℕ) :
    hits (flags xs x)=(xs.filter (fun p=>decide (p∣ x))).prod:=by
  induction xs with
  | nil=>rfl
  | cons p xs ih =>
    by_cases h:p∣ x <;> simp [flags,hits,h,ih,flags] at *
theorem hits_dvd (xs:List ℕ) (x:ℕ) (hn:xs.Nodup)
    (hp: ∀ p∈ xs,Nat.Prime p):hits (flags xs x)∣ x:=by
  rw [hits_filter]
  let ys:=xs.filter (fun p=>decide (p∣ x))
  have hnd:ys.Nodup:=hn.filter _
  have eqn:=List.prod_toFinset (M:=ℕ) id hnd
  change ys.prod∣ x
  rw [show ys.prod= ∏ p∈ ys.toFinset,p by simpa using eqn.symm]
  apply Finset.prod_primes_dvd
  · intro p h
    have h':p∈ ys:=List.mem_toFinset.mp h
    exact Nat.prime_iff.mp (hp p (List.mem_filter.mp h').1)
  · intro p h
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2
noncomputable def coeff (f:ℕ→ℝ) (d:ℕ):ℝ :=
  ∑ a∈ d.divisorsAntidiagonal,((ArithmeticFunction.moebius a.1:ℤ):ℝ) * f a.2
noncomputable def value (z:ℕ→ℝ) (v:ℝ) (X:ℕ) (pool:List ℕ) (x:ℕ):ℝ :=
  cert z v X (flags pool x)
end P74.P49
end
section
namespace P74.P50
open P46
def coef:List Entry→ℕ→ℕ→ℤ × ℤ
  | [],_,_=>(1,1)
  | (p,false)::xs,d,X =>
    let skip:=coef xs d X
    (if d*p≤ X then skip.1 else 0,skip.2)
  | (p,true)::xs,d,X =>
    let take:=coef xs (d*p) X
    if d*p≤ X then (-take.2,-take.1) else (0,0)
theorem coef_bound (xs:List Entry) (d X:ℕ) :
    -1≤(coef xs d X).1∧(coef xs d X).1≤1 ∧
    -1≤(coef xs d X).2∧(coef xs d X).2≤1:=by
  induction xs generalizing d with
  | nil=>simp [coef]
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    have hs:=ih d
    have ht:=ih (d*p)
    by_cases h:d*p≤ X <;> cases b <;> simp [coef,h] <;> omega
theorem coef_outside (xs:List Entry) {d X:ℕ} (fit:d≤ X) (far:X < d*hits xs) :
    coef xs d X=(0,0):=by
  induction xs generalizing d with
  | nil=>simp [hits] at far; omega
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    cases b
    · simp [coef,ih fit far]
    · by_cases h:d*p≤ X
      · have ht:X < d*p*hits xs:=by simpa [hits,Nat.mul_assoc] using far
        simp [coef,h,ih h ht]
      · simp [coef,h]
def eval:List Entry→(List Entry→ℤ)→ℤ
  | [],f=>f []
  | (p,false)::xs,f=>eval xs (fun m=>f ((p,false)::m))
  | (p,true)::xs,f=>2*eval xs (fun m=>f ((p,false)::m)) +
                          eval xs (fun m=>f ((p,true)::m))
theorem eval_zero (xs:List Entry):eval xs (fun _=>0)=0:=by
  induction xs with
  | nil=>rfl
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    cases b <;> simp [eval,ih]
theorem eval_neg (xs:List Entry) (f:List Entry→ℤ) :
    eval xs (fun m=> -f m)= -eval xs f:=by
  induction xs generalizing f with
  | nil=>rfl
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    cases b <;> simp only [eval,ih] <;> omega
theorem eval_coef (xs:List Entry) (d X:ℕ) :
    eval xs (fun m=>(coef m d X).1)=(bounds xs d X).1 ∧
    eval xs (fun m=>(coef m d X).2)=(bounds xs d X).2:=by
  induction xs generalizing d with
  | nil=>exact ⟨rfl,rfl⟩
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    have hs:=ih d
    have ht:=ih (d*p)
    cases b <;> by_cases h:d*p≤ X <;>
      simp [eval,coef,bounds,h,eval_zero,eval_neg,hs.1,hs.2,ht.1,ht.2] <;> omega
end P74.P50
end
section
namespace P74.P51
open P47 P46 P50
noncomputable def expand (k:ℝ):List Entry→(List Entry→ℝ)→ℝ
  | [],f=>f []
  | (p,false)::xs,f=>expand k xs (fun m=>f ((p,false)::m))
  | (p,true)::xs,f=>k*expand k xs (fun m=>f ((p,false)::m)) +
                          expand k xs (fun m=>f ((p,true)::m))
theorem expand_lin (k a b:ℝ) (xs:List Entry) (f g:List Entry→ℝ) :
    expand k xs (fun m=>a*f m+b*g m)=a*expand k xs f+b*expand k xs g:=by
  induction xs generalizing f g with
  | nil=>rfl
  | cons e xs ih =>
    rcases e with ⟨p,t⟩
    cases t <;> simp only [expand,ih] <;> ring
theorem sample_lin (z:ℕ→ℝ) (a b:ℝ) (xs:List Entry)
    (f g:ℕ→ℝ→List Entry→ℝ) :
    sample z xs (fun d s m=>a*f d s m+b*g d s m) =
      a*sample z xs f+b*sample z xs g:=by
  induction xs generalizing f g with
  | nil=>rfl
  | cons e xs ih =>
    rcases e with ⟨p,t⟩
    cases t <;> simp only [sample,ih] <;> ring
theorem expand_half (xs:List Entry) (f g:List Entry→ℝ) :
    expand 1 xs (fun m=>(f m+g m)/2)=(expand 1 xs f + expand 1 xs g)/2:=by
  convert expand_lin 1 (1/2) (1/2) xs f g using 1 <;> grind
theorem interchange (z:ℕ→ℝ) (xs:List Entry) (f:ℕ→ℝ→List Entry→ℝ) :
    expand 1 xs (fun m=>sample z m f) =
      sample z xs (fun d s rest=>expand 2 rest (f d s)):=by
  induction xs generalizing f with
  | nil=>rfl
  | cons e xs ih =>
    rcases e with ⟨p,t⟩
    cases t <;> simp only [expand,sample,expand_half,ih,one_mul]
    have split:=sample_lin z 2 1 xs
      (fun d s m=>expand 2 m (fun l=>f d s ((p,false)::l)))
      (fun d s m=>expand 2 m (fun l=>f d s ((p,true)::l)))
    simp only [one_mul] at split
    linarith
theorem expand_scaled_int (a:ℝ) (xs:List Entry) (f:List Entry→ℤ) :
    expand 2 xs (fun m=>a*(f m:ℝ))=a*(eval xs f:ℝ):=by
  induction xs generalizing f with
  | nil=>rfl
  | cons e xs ih =>
    rcases e with ⟨p,t⟩
    cases t <;> simp only [expand,eval,ih] <;> push_cast <;> ring
noncomputable def rowCoeff (z:ℕ→ℝ) (m:List Entry) (D X:ℕ) (h:ℝ→ℝ):ℝ :=
  sample z m (fun d s rest =>
    (if D*d≤ X then h s else 0) * ((coef rest (D*d) X).1:ℝ))
theorem row_expands (z:ℕ→ℝ) (xs:List Entry) (D X:ℕ) (h:ℝ→ℝ) :
    expand 1 xs (fun m=>rowCoeff z m D X h)=row z xs D X h:=by
  unfold rowCoeff row
  rw [interchange]
  congr 1
  funext d s rest
  rw [expand_scaled_int,(eval_coef rest (D*d) X).1]
  unfold multiplier
  split <;> simp_all
theorem rowCoeff_bound {z m cap} (ho:ordered cap m) (D X:ℕ) (h:ℝ→ℝ)
    (hh: ∀ s,0≤ h s∧h s≤1): |rowCoeff z m D X h| ≤ 1:=by
  have cn (a:ℝ):sample z m (fun _ _ _=>a)=a:=by
    clear ho
    induction m with
    | nil=>rfl
    | cons e xs ih =>
      rcases e with ⟨p,b⟩
      cases b <;> simp [sample,ih] <;> ring
  apply abs_le.mpr
  constructor
  · rw [←cn (-1)]
    apply sample_mono ho
    intro d s rest _ _
    have:=(coef_bound rest (D*d) X)
    have hl:(-1:ℝ)≤((coef rest (D*d) X).1:ℝ):=by exact_mod_cast this.1
    split <;> nlinarith [hh s,mul_nonneg (hh s).1 (show 0≤((coef rest (D*d) X).1:ℝ)+1 by linarith)]
  · rw [←cn 1]
    apply sample_mono ho
    intro d s rest _ _
    have:=coef_bound rest (D*d) X
    have hu:((coef rest (D*d) X).1:ℝ)≤1:=by exact_mod_cast this.2.1
    split <;> nlinarith [hh s,mul_nonneg (hh s).1 (show 0≤1-((coef rest (D*d) X).1:ℝ) by linarith)]
end P74.P51
end
section
namespace P74.P52
open P46 P50 P75 P47
open P51 P48
theorem rowCoeff_outside {z m cap D X} (ord:ordered cap m)
    (far:X < D*hits m) (h:ℝ→ℝ):rowCoeff z m D X h=0:=by
  have cancel (d:ℕ) (s:ℝ) (rest:List Entry) (he:d*hits rest=hits m) :
      (if D*d≤ X then h s else 0) * ((coef rest (D*d) X).1:ℝ)=0:=by
    by_cases fit:D*d≤ X
    · have hfar:X < D*d*hits rest:=by simpa [Nat.mul_assoc,he] using far
      simp [coef_outside rest fit hfar]
    · simp [fit]
  rw [←sample_zero z m]
  apply le_antisymm <;> apply sample_mono ord <;> intro d s rest hr he <;> simp [cancel d s rest he]
noncomputable def pivotCoeff (z:ℕ→ℝ) (v:ℝ) (p X:ℕ):List Entry→ℝ
  | []=>marginal v 0 (z p)
  | (_,false)::m=>pivotCoeff z v p X m
  | (r,true)::m=>rowCoeff z m (p*r) X (mixed v (z r) (z p)) / 2
noncomputable def certCoeff (z:ℕ→ℝ) (v:ℝ) (X:ℕ):List Entry→ℝ
  | []=>0
  | (_,false)::m=>certCoeff z v X m
  | (p,true)::m=>pivotCoeff z v p X m
theorem expand_div_two (xs:List Entry) (f:List Entry→ℝ) :
    expand 1 xs (fun m=>f m/2)=expand 1 xs f / 2:=by
  have h:=expand_lin 1 (1/2) 0 xs f f
  simpa [mul_comm,div_eq_inv_mul] using h
theorem pivot_expands (z:ℕ→ℝ) (v:ℝ) (p X:ℕ) (xs:List Entry) :
    expand 1 xs (pivotCoeff z v p X)=pivot z v p X xs:=by
  induction xs with
  | nil=>rfl
  | cons e xs ih =>
    rcases e with ⟨r,b⟩
    cases b <;> simp [expand,pivotCoeff,pivot,expand_div_two,row_expands,ih]
theorem cert_expands (z:ℕ→ℝ) (v:ℝ) (X:ℕ) (xs:List Entry) :
    expand 1 xs (certCoeff z v X)=cert z v X xs:=by
  induction xs with
  | nil=>rfl
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    cases b <;> simp [expand,certCoeff,pivot_expands,cert,ih,add_comm]
theorem pivotCoeff_outside {z v p X m cap} (ord:ordered cap m) (hp:p≤ X)
    (far:X < p*hits m):pivotCoeff z v p X m=0:=by
  induction m generalizing cap with
  | nil=>simp [hits] at far; omega
  | cons e m ih =>
    rcases e with ⟨r,b⟩
    cases b
    · exact ih ord.2.2 far
    · have fr:X < p*r*hits m:=by simpa [hits,Nat.mul_assoc] using far
      simp [pivotCoeff,rowCoeff_outside ord.2.2 fr]
theorem certCoeff_outside {z v X m cap} (ord:ordered cap m) (capX:cap≤ X)
    (far:X < hits m):certCoeff z v X m=0:=by
  induction m generalizing cap with
  | nil=>rfl
  | cons e m ih =>
    rcases e with ⟨p,b⟩
    cases b
    · exact ih ord.2.2 (Nat.le_trans ord.2.1 capX) far
    · exact pivotCoeff_outside ord.2.2 (Nat.le_trans ord.2.1 capX) far
theorem pivotCoeff_lower {z:ℕ→ℝ} (hz: ∀ p,0≤ z p∧z p≤1)
    {v p X m cap} (ord:ordered cap m): -(1/2:ℝ)≤ pivotCoeff z v p X m:=by
  induction m generalizing cap with
  | nil=>simp only [pivotCoeff,marginal,hinge]; have:=hz p; grind
  | cons e m ih =>
    rcases e with ⟨r,b⟩
    cases b
    · exact ih ord.2.2
    · have hr:=hz r
      have hp:=hz p
      have bound (s:ℝ):0≤ mixed v (z r) (z p) s∧mixed v (z r) (z p) s≤1:=by
        unfold mixed marginal hinge; grind
      have hh:=abs_le.mp (rowCoeff_bound (z:=z) ord.2.2 (p*r) X _ bound)
      simp only [pivotCoeff]
      linarith
theorem certCoeff_lower {z:ℕ→ℝ} (hz: ∀ p,0≤ z p∧z p≤1)
    {v X m cap} (ord:ordered cap m): -(1/2:ℝ)≤ certCoeff z v X m:=by
  induction m generalizing cap with
  | nil=>simp [certCoeff]
  | cons e m ih =>
    rcases e with ⟨p,b⟩
    cases b
    · exact ih ord.2.2
    · exact pivotCoeff_lower hz ord.2.2
theorem pivotCoeff_upper {z:ℕ→ℝ} (hz: ∀ p,0≤ z p∧z p≤1)
    {v p X m cap} (ord:ordered cap m):pivotCoeff z v p X m≤1:=by
  induction m generalizing cap with
  | nil=>simp only [pivotCoeff,marginal,hinge]; have:=hz p; grind
  | cons e m ih =>
    rcases e with ⟨r,b⟩
    cases b
    · exact ih ord.2.2
    · have hr:=hz r
      have hp:=hz p
      have bound (s:ℝ):0≤ mixed v (z r) (z p) s∧mixed v (z r) (z p) s≤1:=by
        unfold mixed marginal hinge; grind
      have hh:=abs_le.mp (rowCoeff_bound (z:=z) ord.2.2 (p*r) X _ bound)
      simp only [pivotCoeff]
      linarith
theorem certCoeff_upper {z:ℕ→ℝ} (hz: ∀ p,0≤ z p∧z p≤1)
    {v X m cap} (ord:ordered cap m):certCoeff z v X m≤1:=by
  induction m generalizing cap with
  | nil=>simp [certCoeff]
  | cons e m ih =>
    rcases e with ⟨p,b⟩
    cases b
    · exact ih ord.2.2
    · exact pivotCoeff_upper hz ord.2.2
end P74.P52
end
section
namespace P74.P53
open Finset P49 P52 P51
open P48 P47 P46 P75 P0
def mark (pool:List ℕ) (S:Finset ℕ):List Entry :=
  pool.map (fun p=>(p,decide (p∈ S)))
def active (pool:List ℕ) (x:ℕ):=pool.toFinset.filter (fun p=>p∣ x)
theorem mark_insert {p:ℕ} {pool:List ℕ} (hp:p ∉ pool) (S:Finset ℕ) :
    mark pool (insert p S)=mark pool S:=by
  unfold mark
  apply List.map_congr_left
  intro q hq
  have hne:q ≠ p:=fun h=>hp (h ▸ hq)
  simp [hne]
theorem expand_powerset (pool:List ℕ) (hn:pool.Nodup) (x:ℕ) (f:List Entry→ℝ) :
    expand 1 (flags pool x) f= ∑ S∈(active pool x).powerset,f (mark pool S):=by
  induction pool generalizing f with
  | nil=>simp [flags,active,mark,expand]
  | cons p ps ih =>
    obtain ⟨hnot,ht⟩:=List.nodup_cons.mp hn
    have hpa:p ∉ active ps x:=by simp [active,hnot]
    have hs (S) (hS:S∈(active ps x).powerset):p ∉ S :=
      fun h=>hpa (mem_powerset.mp hS h)
    have skip (S) (hS:S∈(active ps x).powerset) :
        mark (p::ps) S=(p,false)::mark ps S:=by simp [mark,hs S hS]
    have take (S:Finset ℕ):mark (p::ps) (insert p S)=(p,true)::mark ps S:=by
      change (_,_) :: mark ps (insert p S)=_
      simp [mark_insert hnot]
    by_cases hh:p∣ x
    · have ac:active (p::ps) x=insert p (active ps x):=by simp [active,Finset.filter_insert,hh]
      rw [ac,sum_powerset_insert hpa]
      change expand 1 ((p,decide (p∣ x))::flags ps x) f=_
      simp only [hh,decide_true,expand,one_mul,ih ht]
      congr 1 <;> apply sum_congr rfl <;> intro S hS
      · rw [skip S hS]
      · rw [take]
    · have ac:active (p::ps) x=active ps x:=by simp [active,Finset.filter_insert,hh]
      rw [ac]
      change expand 1 ((p,decide (p∣ x))::flags ps x) f=_
      simp only [hh,decide_false,expand,ih ht]
      apply sum_congr rfl
      intro S hS
      rw [skip S hS]
def modulus (S:Finset ℕ):= ∏ p∈ S,p
theorem set_poly (pool:List ℕ) (hn:pool.Nodup) (hp: ∀ p∈ pool,Nat.Prime p)
    (x:ℕ) (f:List Entry→ℝ) :
    expand 1 (flags pool x) f =
    ∑ S∈ pool.toFinset.powerset,if modulus S∣ x then f (mark pool S) else 0:=by
  rw [expand_powerset _ hn, ←sum_filter]
  congr 1
  ext S
  simp only [mem_filter,mem_powerset]
  constructor
  · intro h
    refine ⟨fun p hS=>(mem_filter.mp (h hS)).1,Finset.prod_primes_dvd x ?_ ?_⟩
    · intro p hS
      exact Nat.prime_iff.mp (hp p (List.mem_toFinset.mp (mem_filter.mp (h hS)).1))
    · intro p hS
      exact (mem_filter.mp (h hS)).2
  · rintro ⟨hs,hd⟩ p hS
    exact mem_filter.mpr ⟨hs hS,dvd_trans (dvd_prod_of_mem id hS) hd⟩
theorem hits_mark (pool:List ℕ) (hn:pool.Nodup) (S:Finset ℕ) (hS:S⊆ pool.toFinset) :
    hits (mark pool S)=modulus S:=by
  have eqprod: ∀ ps:List ℕ,hits (mark ps S)=(ps.filter (fun p=>decide (p∈ S))).prod:=by
    intro ps
    induction ps with
    | nil=>rfl
    | cons p ps ih=>by_cases h:p∈ S <;> simp_all [mark,hits]
  rw [eqprod]
  let ys:=pool.filter (fun p=>decide (p∈ S))
  have he:ys.toFinset=S:=by ext p; simp [ys]; exact fun h=>List.mem_toFinset.mp (hS h)
  have hh:=List.prod_toFinset (M:=ℕ) id (hn.filter (fun p=>decide (p∈ S)))
  change ys.prod=modulus S
  rw [←he]
  simpa [modulus,ys] using hh.symm
theorem ordered_mark (pool:List ℕ) (S:Finset ℕ) (cap:ℕ) (ho:ordered cap (flags pool 0)) :
    ordered cap (mark pool S):=by
  induction pool generalizing cap with
  | nil=>trivial
  | cons p ps ih=>exact ⟨ho.1,ho.2.1,ih p ho.2.2⟩
def allowed (pool:List ℕ) (X:ℕ):=pool.toFinset.powerset.filter (fun S=>modulus S≤ X)
theorem allowed_le_coprime (pool:List ℕ) (X Q:ℕ) (hp: ∀ p∈ pool,Nat.Prime p)
    (hc: ∀ p∈ pool,p.Coprime Q) :
    (allowed pool X).card≤((Icc 1 X).filter (fun d=>Nat.Coprime d Q)).card:=by
  have sub {S:Finset ℕ} (h:S∈ allowed pool X):S⊆ pool.toFinset :=
    mem_powerset.mp (mem_filter.mp h).1
  have primes {S:Finset ℕ} (h:S∈ allowed pool X): ∀ p∈ S,Nat.Prime p :=
    fun p hm=>hp p (List.mem_toFinset.mp (sub h hm))
  apply card_le_card_of_injOn modulus
  · intro S h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Finset.prod_pos (fun p hm=>(primes h p hm).pos),
      (mem_filter.mp h).2⟩,Nat.coprime_prod_left_iff.mpr
        (fun p hm=>hc p (List.mem_toFinset.mp (sub h hm)))⟩
  · intro A ha B hb he
    simpa only [modulus,Nat.primeFactors_prod (primes ha),Nat.primeFactors_prod (primes hb)]
      using congrArg Nat.primeFactors he
theorem allowed_le_totient (pool:List ℕ) (X Q:ℕ) (hQ:Q ≠ 0)
    (hp: ∀ p∈ pool,Nat.Prime p) (hc: ∀ p∈ pool,p.Coprime Q) :
    (allowed pool X).card≤ Q.totient * (X / Q + 1):=by
  apply (allowed_le_coprime pool X Q hp hc).trans
  have eqs:((Icc 1 X).filter (fun d=>Nat.Coprime d Q)) =
      ((Ico 1 (1+X)).filter (fun d=>Nat.Coprime Q d)):=by
    ext d
    simp only [mem_filter,mem_Icc,mem_Ico]
    rw [show d.Coprime Q↔Q.Coprime d from Nat.coprime_comm]
    omega
  rw [eqs]
  exact Nat.Ico_filter_coprime_le 1 X hQ
theorem value_expansion (z:ℕ→ℝ) (v:ℝ) (X:ℕ) (pool:List ℕ)
    (ho:ordered X (flags pool 0)) (hn:pool.Nodup)
    (hp: ∀ p∈ pool,Nat.Prime p) (x:ℕ) :
    value z v X pool x= ∑ S∈ allowed pool X,
      if modulus S∣ x then certCoeff z v X (mark pool S) else 0:=by
    unfold value
    rw [←cert_expands,set_poly _ hn hp]
    apply (sum_subset (filter_subset _ _) ?_).symm
    intro S hS hnS
    have sub:=mem_powerset.mp hS
    have far:X < modulus S:=by simpa [allowed,hS] using hnS
    have hf:X < hits (mark pool S):=(hits_mark pool hn S sub) ▸ far
    simp [certCoeff_outside (ordered_mark pool S X ho) (Nat.le_refl X) hf]
theorem periodic_bound (z v:ℕ→ℝ) (s X Q:ℕ) (pool:List ℕ)
    (ho:ordered X (flags pool 0)) (hn:pool.Nodup) (hp: ∀ p∈ pool,Nat.Prime p)
    (hz: ∀ p,0≤ z p∧z p≤1) (hv: ∀ x,0≤ v x∧v x≤1)
    (hQ:0 < Q) (period: ∀ x k,v (x+k*Q)=v x) :
    block (fun x=>hinge (v x+1) (prices z (flags pool x)).sum) 0 X ≤
    block (fun x=>hinge (v x) (prices z (flags pool x)).sum) s X + (allowed pool X).card * (2*Q:ℝ):=by
  let D:=allowed pool X
  let f:=fun (S:Finset ℕ) (x:ℕ)=>if modulus S∣ x then
    certCoeff z (v x) X (mark pool S) else 0
  let G:=fun x=> ∑ S∈ D,f S x
  have repr (x:ℕ):value z (v x) X pool x=G x:=value_expansion z (v x) X pool ho hn hp x
  have hb (a:ℕ):block G a X= ∑ S∈ D,block (f S) a X:=by unfold block G; rw [sum_comm]
  have errors:block G 0 X≤ block G s X + D.card * (2*Q:ℝ):=by
    rw [hb,hb]
    calc
      _≤ ∑ S∈ D,(block (f S) s X + 2*Q):=by
        apply sum_le_sum
        intro S hS
        have sub:=mem_powerset.mp (mem_filter.mp hS).1
        have hd:0 < modulus S:=Finset.prod_pos fun p hm=>(hp p (List.mem_toFinset.mp (sub hm))).pos
        have per (x:ℕ):f S (x+modulus S*Q)=f S x:=by
          simp [f,period,Nat.dvd_add_left (dvd_mul_right (modulus S) Q)]
        have cap (x:ℕ): |f S x| ≤ if modulus S∣ x then (1:ℝ) else 0:=by
          by_cases h:modulus S∣ x
          · simp only [f,if_pos h,abs_le]
            have hl:=certCoeff_lower (v:=v x) (X:=X) hz (ordered_mark pool S X ho)
            exact ⟨by linarith,certCoeff_upper hz (ordered_mark pool S X ho)⟩
          · simp [f,h]
        have he:=P45.periodic_divisor_transfer (f S) hd hQ per zero_le_one cap s X
        linarith [(abs_le.mp he).2]
      _=_:=by simp [sum_add_distrib]
  have hl:block (fun x=>hinge (v x+1) (prices z (flags pool x)).sum) 0 X≤ block G 0 X:=by
    apply sum_le_sum
    intro k hk
    rw [←repr]
    apply cert_reference (fun p=>(hz p).1) (hv _).1 (hv _).2 (flags_ordered pool _ 0 X ho)
    exact Nat.le_trans (Nat.le_of_dvd (by omega) (hits_dvd pool _ hn hp)) (by have:=mem_range.mp hk; omega)
  have hu:block G s X≤ block (fun x=>hinge (v x) (prices z (flags pool x)).sum) s X:=by
    apply sum_le_sum
    intro k _
    rw [←repr]
    exact cert_target (fun p=>(hz p).1) _ X (flags_ordered pool _ 0 X ho)
  exact le_trans hl (le_trans errors (add_le_add hu le_rfl))
end P74.P53
end
section
namespace P74.P54
open Finset P53 P2
noncomputable section
private theorem totient_ratio (S:Finset ℕ) (prime: ∀ p∈ S,Nat.Prime p) :
    ((∏ p∈ S,p).totient:ℝ) / (∏ p∈ S,(p:ℝ))= ∏ p∈ S,(1-1/(p:ℝ)):=by
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert p S fresh ih =>
    have hp:=prime p (mem_insert_self ..)
    have rest:=fun q h=>prime q (mem_insert_of_mem h)
    have cop:Nat.Coprime p (∏ q∈ S,q):=Nat.Coprime.prod_right fun q h =>
      (Nat.coprime_primes hp (rest q h)).mpr fun eq=>fresh (eq ▸ h)
    simp only [prod_insert fresh,Nat.totient_mul cop,Nat.totient_prime hp,Nat.cast_mul,
      Nat.cast_sub hp.one_le,Nat.cast_one,mul_div_mul_comm,←ih rest]
    have pp:(p:ℝ) ≠ 0:=by exact_mod_cast hp.ne_zero
    rw [sub_div,div_self pp]
theorem thin_moduli (M ε:ℝ) (ep:0 < ε) :
    ∃ B:ℕ, ∀ (pool:List ℕ) (X:ℕ),(∀ p∈ pool,Nat.Prime p) →
      reciprocal pool.toFinset≤ M→((allowed pool X).card:ℝ)≤ε*X+B:=by
  classical
  let c:=M-Real.log ε
  obtain ⟨F,hF⟩: ∃ F:Finset Nat.Primes,c < ∑ p∈ F,1/(p:ℝ):=by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p=>by positivity) h)
  let val:Nat.Primes→ℕ:=fun p=>p.val
  let S:=F.image val
  have primes (p) (hp:p∈ S):Nat.Prime p:=by obtain ⟨q,_,rfl⟩:=mem_image.mp hp; exact q.prop
  have large:c < reciprocal S:=by
    unfold reciprocal S; rw [sum_image]
    · exact hF
    · intro a _ b _ h; exact Subtype.ext h
  refine ⟨∏ p∈ S,p,?_⟩
  intro pool X hp hm
  let A:=S \ pool.toFinset
  let D:= ∏ p∈ A,p
  have ap:=fun p (h:p∈ A)=>primes p (mem_sdiff.mp h).1
  have pos:0 < D:=prod_pos (fun p h=>(ap p h).pos)
  have co (p) (pm:p∈ pool):Nat.Coprime p D :=
    Nat.Coprime.prod_right fun q h=>(Nat.coprime_primes (hp p pm) (ap q h)).mpr
      (fun eq=>(mem_sdiff.mp h).2 (eq ▸ List.mem_toFinset.mpr pm))
  have miss: -Real.log ε≤ reciprocal A:=by
    have le:reciprocal (S ∩ pool.toFinset)≤ reciprocal pool.toFinset :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _=>by positivity)
    have eqn:=sum_sdiff (f:=fun p:ℕ=>(1:ℝ)/p) (inter_subset_left (s₁:=S) (s₂:=pool.toFinset))
    have diff:S \ (S ∩ pool.toFinset)=A:=by ext p; simp [A]
    rw [diff] at eqn
    change reciprocal A + reciprocal (S ∩ pool.toFinset)=reciprocal S at eqn
    dsimp [c] at large; linarith
  have prod_est:(D.totient:ℝ)/D≤ε:=by
    have eqn:=totient_ratio A ap
    have dc:(D:ℝ)= ∏ p∈ A,(p:ℝ):=by unfold D; push_cast; rfl
    rw [dc]
    apply eqn.le.trans
    calc
      _≤ ∏ p∈ A,Real.exp (-(1/(p:ℝ))):=by
        apply prod_le_prod (fun p h=>sub_nonneg.mpr ((div_le_one (by exact_mod_cast (ap p h).pos)).mpr
          (by exact_mod_cast (ap p h).one_le)))
        intro p _
        linarith only [Real.add_one_le_exp (-(1/(p:ℝ)))]
      _=Real.exp (-reciprocal A):=by rw [←Real.exp_sum]; simp [reciprocal]
      _≤ε:=by rw [←Real.exp_log ep]; exact Real.exp_le_exp.mpr (by linarith)
  have raw:=allowed_le_totient pool X D pos.ne' hp co
  have r:((allowed pool X).card:ℝ)≤ D.totient * ((X:ℝ)/D+1):=by
    apply (Nat.cast_le.mpr raw).trans
    push_cast
    exact mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_div_le ..) _) (Nat.cast_nonneg _)
  have bd:D≤ ∏ p∈ S,p:=Nat.le_of_dvd (prod_pos (fun p h=>(primes p h).pos))
    (prod_dvd_prod_of_subset A S id sdiff_subset)
  have bt:(D.totient:ℝ)≤(∏ p∈ S,p:ℕ):=by exact_mod_cast (Nat.totient_le D).trans bd
  have idn:(D.totient:ℝ)*((X:ℝ)/D+1)=(D.totient/D)*X+D.totient:=by ring
  exact r.trans (idn.le.trans (add_le_add (mul_le_mul_of_nonneg_right prod_est (Nat.cast_nonneg _)) bt))
end
end P74.P54
end
section
namespace P74.P55
open Finset P53 P49 P46 P47
open P2 P14 P0 P75 P54
noncomputable section
private theorem price_list (pool:List ℕ) (z:ℕ→ℝ) (x:ℕ) (nd:pool.Nodup) :
    (prices z (flags pool x)).sum=distinctPrice pool.toFinset z x:=by
  induction pool with
  | nil=>simp [prices,flags,distinctPrice]
  | cons p l ih =>
    obtain ⟨pm,nd⟩:=List.nodup_cons.mp nd
    have miss:p ∉ l.toFinset:=by simpa using pm
    have h:=ih nd
    by_cases d:p∣ x <;>
      simpa [flags,prices,distinctPrice,miss,mult,d] using h
private theorem ordered_list (pool:List ℕ) (X:ℕ) (ord:pool.Pairwise (· ≥ ·))
    (fit: ∀ p∈ pool,0 < p∧p≤ X):ordered X (flags pool 0):=by
  induction pool generalizing X with
  | nil=>trivial
  | cons p l ih =>
    obtain ⟨prev,rest⟩:=List.pairwise_cons.mp ord
    obtain ⟨pos,le⟩:=fit p (by simp)
    exact ⟨pos,le,ih p rest (fun q h=>⟨(fit q (by simp [h])).1,prev q h⟩)⟩
theorem background (M ε U:ℝ) (Q:ℕ) (ep:0 < ε) (un:0≤ U) (qp:0 < Q) :
    ∃ C:ℝ, ∀ (P:Finset ℕ) (z u:ℕ→ℝ) (s X:ℕ),
      reciprocal P≤ M→(∀ p∈ P,Nat.Prime p∧p≤ X)→(∀ p∈ P,0≤ z p∧z p≤1) →
      (∀ n,0≤ u n∧u n≤ U)→(∀ n k,u (n+k*Q)=u n) →
      block (fun n=>hinge 2 (u n+distinctPrice P z n)) 0 X ≤
        block (fun n=>hinge 1 (u n+distinctPrice P z n)) s X + ε*X + C:=by
  have qr:(0:ℝ) < Q:=by exact_mod_cast qp
  obtain ⟨B,count⟩:=thin_moduli M (ε/(2*Q)) (by positivity)
  refine ⟨2*Q*(B+U),?_⟩
  intro P z u s X mass pp price ub period
  let l:=P.sort (· ≥ ·)
  have idn:l.toFinset=P:=by simp [l]
  have mem (p):p∈ l↔p∈ P:=by simp [l]
  have nd:l.Nodup:=sort_nodup ..
  have ho:=ordered_list l X (pairwise_sort ..) (fun p h=>⟨(pp p ((mem p).mp h)).1.pos,(pp p ((mem p).mp h)).2⟩)
  let z':=fun p=>if p∈ P then z p else 0
  have cap (p):0≤ z' p∧z' p≤1:=by dsimp [z']; split <;> simp_all
  have eql (x):(prices z' (flags l x)).sum=distinctPrice P z x:=by
    rw [price_list _ _ _ nd,idn]
    apply sum_congr rfl
    intro p h
    simp [z',h]
  let a:=fun n=>max (u n-1) 0
  let v:=fun n=>max (1-u n) 0
  have cv (n):0≤ v n∧v n≤1:=⟨le_max_right ..,max_le (by linarith [(ub n).1]) zero_le_one⟩
  have row:=periodic_bound z' v s X Q l ho nd (fun p h=>(pp p ((mem p).mp h)).1) cap cv qp
    (fun n k=>by simp [v,period])
  simp only [eql] at row
  have size:=count l X (fun p h=>(pp p ((mem p).mp h)).1) (by simpa [idn] using mass)
  have baseline:=P45.periodic_divisor_transfer a (d:=1) (by decide) qp
    (fun n=>by simpa [a] using congrArg (fun x:ℝ=>max (x-1) 0) (period n 1))
    un (by intro n; simp only [one_dvd,if_true]; rw [abs_of_nonneg (le_max_right ..)]
           exact max_le (by linarith [(ub n).2]) un) s X
  have base:=(abs_le.mp baseline).2
  let W:=distinctPrice P z
  have wn (n):0≤ W n:=sum_nonneg (fun p h=>mul_nonneg (price p h).1 (by unfold mult; split <;> norm_num))
  have source (n):hinge 2 (u n+W n)≤ a n+hinge (v n+1) (W n):=by
    dsimp [a,v,hinge]; grind
  have target (n):hinge 1 (u n+W n)=a n+hinge (v n) (W n):=by
    have:=wn n; dsimp [a,v,hinge]; grind
  have lower:=sum_le_sum (s:=range X) (fun k _=>source (0+k+1))
  simp only [sum_add_distrib] at lower
  have upper:block (fun n=>hinge 1 (u n+W n)) s X =
      block a s X+block (fun n=>hinge (v n) (W n)) s X:=by simp [block,target,sum_add_distrib]
  have mag:=mul_le_mul_of_nonneg_right size (by positivity:0≤(2*Q:ℝ))
  have id:ε/(2*Q)*(2*Q)=ε:=by field_simp
  change block (fun n=>hinge 2 (u n+W n)) 0 X≤_
  change block (fun n=>hinge 2 (u n+W n)) 0 X≤ block a 0 X+block (fun n=>hinge (v n+1) (W n)) 0 X at lower
  change block (fun n=>hinge (v n+1) (W n)) 0 X≤ block (fun n=>hinge (v n) (W n)) s X + _ at row
  change _≤ block (fun n=>hinge 1 (u n+W n)) s X + _ + _
  rw [upper]
  linarith only [lower,row,base,mag,congrArg (fun t:ℝ=>X*t) id]
end
end P74.P55
end
section
namespace P74.P56
open Finset P55 P16 P14 P15 P75 P0
open P10 P2
noncomputable section
def truncated (p K n:ℕ):= ∑ j∈ range K,mult (p^(j+1)) n
theorem truncated_eq (p K n:ℕ) (pp:Nat.Prime p) (nz:n ≠ 0) :
    truncated p K n=(min K (n.factorization p):ℕ):=by
  have eqn:(range K).filter (fun j=>p^(j+1)∣ n)=range (min K (n.factorization p)):=by
    ext j; simp only [mem_filter,mem_range,pp.pow_dvd_iff_le_factorization nz,lt_min_iff]; omega
  simp [truncated,mult,eqn]
theorem strong (M ε:ℝ) (he:0 < ε) :
    ∃ C:ℝ, ∀ (P:Finset ℕ) (z:ℕ→ℝ) (s X:ℕ) (μ:ℝ),
      0≤μ→μ≤8→ reciprocal P≤ M→(∀ p∈ P,Nat.Prime p∧p≤ X) →
      (∀ p∈ P,0≤ z p∧z p≤1) →
      block (fun n=>hinge 2 (μ+price P z n)) 0 X ≤
        block (fun n=>hinge 1 (μ+price P z n)) s X + ε*X+C:=by
  classical
  let Y:=1+⌈3/ε⌉₊
  let K:=1+⌈3*(Y+1:ℝ)/ε⌉₊
  let Q:=(Y.factorial)^K
  have yp:0 < Y:=by dsimp [Y]; omega
  have kp:0 < K:=by dsimp [K]; omega
  have qp:0 < Q:=pow_pos (Nat.factorial_pos _) _
  have ylarge:3≤ε*Y:=by
    have h:=(div_le_iff₀ he).mp (Nat.le_ceil (3/ε))
    dsimp [Y]; push_cast; linarith
  have klarge:3*((Y:ℝ)+1)≤ε*2^K:=by
    have h:=(div_le_iff₀ he).mp (Nat.le_ceil (3*((Y:ℝ)+1)/ε))
    have kbig:(K:ℝ)≤2^K:=by exact_mod_cast (Nat.lt_pow_self (a:=2) (n:=K) (by decide)).le
    have kc:=mul_le_mul_of_nonneg_left kbig he.le
    dsimp [K] at kc; push_cast at kc; dsimp [K]; linarith
  obtain ⟨C,transfer⟩:=background M (ε/3) (8+(Y+1:ℝ)*K) Q (by positivity) (by positivity) qp
  refine ⟨C,?_⟩
  intro P z s X μ mn mu mass pp hz
  let S:=P.filter (· ≤ Y)
  let B:=P \ S
  have sp:S⊆ P:=filter_subset ..
  have bp:B⊆ P:=sdiff_subset
  let u:=fun n=>μ+∑ p∈ S,z p*truncated p K n
  let w:=fun n=>u n + distinctPrice B z n
  have sc:S.card≤ Y+1:=(card_le_card (show S⊆ range (Y+1) from fun p hp =>
    mem_range.mpr (by have:=(mem_filter.mp hp).2; omega))).trans_eq (card_range _)
  have bounds (p n):0≤ truncated p K n∧truncated p K n≤ K:=by
    unfold truncated
    constructor
    · apply sum_nonneg; intro j _; unfold mult; split <;> norm_num
    · calc
        _≤ ∑ _j∈ range K,(1:ℝ):=sum_le_sum fun j _=>by unfold mult; split <;> norm_num
        _=_:=by simp
  have ub (n):0≤ u n∧u n≤8+(Y+1:ℝ)*K:=by
    have cap:=sum_le_sum (s:=S) (fun p pm=>mul_le_mul (hz p (sp pm)).2 (bounds p n).2 (bounds ..).1 zero_le_one)
    simp only [one_mul,sum_const,nsmul_eq_mul] at cap
    exact ⟨add_nonneg mn (sum_nonneg (fun p pm=>mul_nonneg (hz p (sp pm)).1 (bounds ..).1)),
      add_le_add mu (cap.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast sc) (Nat.cast_nonneg _)))⟩
  have per (n k):u (n+k*Q)=u n:=by
    dsimp [u,truncated]; congr 1
    apply sum_congr rfl; intro p pm; congr 1
    apply sum_congr rfl; intro j hj
    have dvd:=dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (mem_range.mp hj)))
      (pow_dvd_pow_of_dvd (Nat.dvd_factorial (pp p (sp pm)).1.pos (mem_filter.mp pm).2) K)
    simp only [mult,Nat.dvd_add_left (dvd_trans dvd (dvd_mul_left Q k))]
  have trans:=transfer B z u s X (by exact (sum_le_sum_of_subset_of_nonneg bp (fun p _ _=>by positivity)).trans mass)
    (fun p h=>pp p (bp h)) (fun p h=>hz p (bp h)) ub per
  let tail:=fun (S:Finset ℕ) (j n:ℕ)=> ∑ p∈ S,((n.factorization p-j:ℕ):ℝ)
  have lost (n:ℕ) (hn:n ≠ 0):w n≤μ+price P z n∧μ+price P z n≤ w n + tail S K n + tail B 1 n:=by
    have eqn:=sum_sdiff (f:=fun p=>z p * (n.factorization p:ℝ)) sp
    change price B z n + price S z n=price P z n at eqn
    have piece (F:Finset ℕ) (fs:F⊆ P) (j:ℕ) :
        let x:= ∑ p∈ F,z p*truncated p j n
        x≤ price F z n∧price F z n≤ x+tail F j n:=by
      constructor
      · exact sum_le_sum (fun p h=>mul_le_mul_of_nonneg_left (by rw [truncated_eq _ _ _ (pp p (fs h)).1 hn]; exact_mod_cast min_le_right ..) (hz p (fs h)).1)
      · dsimp only [tail]; rw [←sum_add_distrib]
        apply sum_le_sum; intro p h
        rw [truncated_eq _ _ _ (pp p (fs h)).1 hn]
        have ar:(n.factorization p:ℝ)=min j (n.factorization p) + ((n.factorization p-j:ℕ):ℝ):=by exact_mod_cast (show n.factorization p=min j (n.factorization p)+(n.factorization p-j) by omega)
        have h1:=mul_le_mul_of_nonneg_right (hz p (fs h)).2 (Nat.cast_nonneg (n.factorization p-j) (α:=ℝ))
        linarith only [congrArg (fun a:ℝ=>z p*a) ar,h1]
    have b1:=piece B bp 1
    have sK:=piece S sp K
    have single (p):truncated p 1 n=mult p n:=by simp [truncated]
    simp only [single] at b1
    dsimp [w,u,distinctPrice]
    constructor <;> linarith only [eqn,b1.1,b1.2,sK.1,sK.2]
  have boundS (p) (hp:p∈ S):block (fun n=>((n.factorization p - K:ℕ):ℝ)) 0 X≤ X/(2:ℝ)^K:=by
    apply (copies p K X (pp p (sp hp)).1).trans
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    have pr:(2:ℝ)≤ p:=by exact_mod_cast (pp p (sp hp)).1.two_le
    exact (by simpa using mul_le_mul (pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) pr K) (by linarith:(1:ℝ)≤ p-1) zero_le_one (by positivity))
  have tailS:block (tail S K) 0 X≤(Y+1:ℝ)*(X/2^K):=by
    unfold block tail; rw [sum_comm]
    have h:=sum_le_sum boundS
    simp only [sum_const,nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast sc) (by positivity))
  have tailB:block (tail B 1) 0 X≤(X:ℝ)/Y:=by
    unfold block tail; rw [sum_comm]
    exact repeats B X Y yp (fun p h=>⟨(pp p (bp h)).1,lt_of_not_ge fun le =>
      (mem_sdiff.mp h).2 (mem_filter.mpr ⟨bp h,le⟩),(pp p (bp h)).2⟩)
  have ref:=sum_le_sum (s:=range X) (fun k _=>(show hinge 2 (μ+price P z (0+k+1)) ≤
      hinge 2 (w (0+k+1)) + tail S K (0+k+1)+tail B 1 (0+k+1) by
    have h:=(lost (0+k+1) (by omega)).2
    have pos (F j):0≤ tail F j (0+k+1):=sum_nonneg fun _ _=>Nat.cast_nonneg _
    unfold hinge; apply max_le <;> linarith [le_max_left (w (0+k+1)-2) 0,le_max_right (w (0+k+1)-2) 0,pos S K,pos B 1]))
  have target:=sum_le_sum (s:=range X) (fun k _ =>
    max_le_max_right 0 (sub_le_sub_right (lost (s+k+1) (by omega)).1 1))
  have yerr:(X:ℝ)/Y≤(ε/3)*X:=by
    apply (div_le_iff₀ (by exact_mod_cast yp:(0:ℝ)<Y)).mpr; linarith only [mul_le_mul_of_nonneg_right ylarge (Nat.cast_nonneg X)]
  have kerr:((Y:ℝ)+1)*(X/2^K)≤(ε/3)*X:=by
    rw [←mul_div_assoc]; apply (div_le_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right klarge (Nat.cast_nonneg X)]
  change block (fun n=>hinge 2 (w n)) 0 X≤ block (fun n=>hinge 1 (w n)) s X + _ + _ at trans
  change block (fun n=>hinge 1 (w n)) s X≤ block (fun n=>hinge 1 (μ+price P z n)) s X at target
  simp only [sum_add_distrib] at ref
  unfold block at tailS tailB trans target ⊢
  linarith only [ref,trans,target,tailS,tailB,yerr,kerr]
end
end P74.P56
end
section
namespace P74.P57
open Finset P56 P17 P14 P15 P0 P75
open P10 P2
noncomputable section
private theorem few (Q:Finset ℕ) (X:ℕ) (fit: ∀ p∈ Q,0<p∧p^2≤ X):Q.card^2≤ X:=by
  have sub:Q⊆ Icc 1 (Nat.sqrt X):=fun p h=>mem_Icc.mpr ⟨(fit p h).1,Nat.le_sqrt'.mpr (fit p h).2⟩
  have count:Q.card≤ Nat.sqrt X:=by simpa using card_le_card sub
  exact (Nat.pow_le_pow_left count 2).trans (by simpa [sq] using Nat.sqrt_le X)
theorem hinge_bound (ε:ℝ) (he:0 < ε) :
    ∃ C:ℝ,0≤ C∧ ∀ (P:Finset ℕ) (z:ℕ→ℝ) (s X:ℕ),
      0 < X→(∀ p∈ P,Nat.Prime p∧p≤ X)→(∀ p∈ P,0≤ z p∧z p≤1) →
      block (fun n=>hinge 2 (price P z n)) 0 X ≤
        block (fun n=>hinge 1 (price P z n)) s X + ε*X+C:=by
  classical
  let t:=min 1 ε
  let b:=(t/32)^2
  have tp:0 < t:=lt_min zero_lt_one he
  have t1:t≤1:=min_le_left ..
  have te:t≤ε:=min_le_right ..
  have bp:0 < b:=by dsimp [b]; positivity
  have b1:b≤1:=by dsimp [b]; nlinarith [mul_le_mul_of_nonneg_right t1 tp.le]
  have bt:2*b≤ t/8:=by dsimp [b]; nlinarith [mul_le_mul_of_nonneg_right t1 tp.le]
  obtain ⟨C,st⟩:=strong (8/b+2) (t/2) (by positivity)
  refine ⟨max C 0,le_max_right ..,?_⟩
  intro P z s X xp pp hz
  let Q:=P.filter (fun p=>p^2≤ X)
  have qs:Q⊆ P:=filter_subset ..
  have short:=few Q X (fun p h=>⟨(pp p (qs h)).1.pos,(mem_filter.mp h).2⟩)
  by_cases high:8≤ mean Q z
  · have large:=large_mean P Q z s X qs (fun p h=>(pp p h).1) hz short high
    linarith only [large,mul_nonneg he.le (Nat.cast_nonneg X),le_max_right C 0]
  let H:=P.filter (fun p=>b≤ z p)
  let A:=P \ H
  let W:=A.filter (fun p=>p^2≤ X)
  let B:=H.filter (fun p=>X < p^2)
  have hs:H⊆ P:=filter_subset ..
  have asub:A⊆ P:=sdiff_subset
  have ws:W⊆ A:=filter_subset ..
  have wq:W⊆ Q:=fun p h=>mem_filter.mpr ⟨asub (ws h),(mem_filter.mp h).2⟩
  have wh (p) (h:p∈ A):0≤ z p∧z p≤ b:=⟨(hz p (asub h)).1,le_of_not_ge (fun gt =>
    (mem_sdiff.mp h).2 (mem_filter.mpr ⟨asub h,gt⟩))⟩
  let μ:=mean W z
  have mp:0≤μ:=sum_nonneg fun p h=>mul_nonneg (wh p (ws h)).1 (by positivity)
  have m8:μ≤8:=(sum_le_sum_of_subset_of_nonneg wq (fun p h _=>mul_nonneg (hz p (qs h)).1
    (by positivity:0≤1/(p:ℝ)))).trans (le_of_not_ge high)
  have bounded:reciprocal H≤8/b+2:=by
    have big:=large_mass B X xp (fun p h=>⟨(pp p (hs (mem_filter.mp h).1)).1,(mem_filter.mp h).2,
      (pp p (hs (mem_filter.mp h).1)).2⟩)
    have sub:H \ B⊆ Q:=fun p h=>mem_filter.mpr ⟨hs (mem_sdiff.mp h).1,le_of_not_gt
      (fun gt=>(mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,gt⟩))⟩
    have left:b*reciprocal (H \ B)≤ mean Q z:=by
      unfold reciprocal; rw [mul_sum]
      exact (sum_le_sum (s:=H \ B) (fun p h=>mul_le_mul_of_nonneg_right (mem_filter.mp (mem_sdiff.mp h).1).2
        (by positivity:0≤1/(p:ℝ)))).trans (sum_le_sum_of_subset_of_nonneg sub (fun p h _=>mul_nonneg (hz p (qs h)).1 (by positivity)))
    have lim:reciprocal (H \ B)≤8/b:=(le_div_iff₀ bp).mpr (by linarith only [left,le_of_not_ge high])
    have h:=sum_sdiff (f:=fun p:ℕ=>1/(p:ℝ)) (show B⊆ H from filter_subset ..)
    change reciprocal (H \ B) + reciprocal B=reciprocal H at h
    linarith only [big,lim,h]
  have strong:=st H z s X μ mp m8 bounded (fun p h=>pp p (hs h)) (fun p h=>hz p (hs h))
  have weak:=weak_reference A z X b bp.le (fun p h=>pp p (asub h)) wh
  have dev (u):=flatten_distinct W z u X b (fun p h=>(pp p (asub (ws h))).1)
    (fun p h=>wh p (ws h)) (Nat.le_trans (Nat.pow_le_pow_left (card_le_card wq) 2) short)
  have err:Real.sqrt (b*mean W z+3*b^2)≤ t/8:=by
    apply (Real.sqrt_le_left (by positivity)).mpr
    change b*μ+3*b^2≤_
    have m:=mul_le_mul_of_nonneg_left m8 bp.le
    have v:=mul_le_mul_of_nonneg_left b1 bp.le
    dsimp [b] at m v ⊢; nlinarith only [m,v,sq_nonneg t]
  let f:=distinctPrice W z
  let w:=price P z
  let g:=price H z
  let a:=price A z
  have split (n):a n+g n=w n:=sum_sdiff (filter_subset ..)
  have le (n) (nz:n ≠ 0):f n≤ a n:=distinct_le_price A W z n nz ws
    (fun p h=>(pp p (asub (ws h))).1) (fun p h=>(wh p h).1)
  have ref (n) (nz:n ≠ 0):hinge 2 (w n)≤ hinge 2 (μ+g n)+(a n-f n)+|f n-μ| := by
    have:=split n; have:=le n nz
    unfold hinge; apply max_le <;> linarith [le_max_left (μ+g n-2) 0,le_max_right (μ+g n-2) 0,
      le_abs_self (f n-μ),abs_nonneg (f n-μ)]
  have tgt (n) (nz:n ≠ 0):hinge 1 (μ+g n)≤ hinge 1 (w n)+|f n-μ| := by
    have:=split n; have:=le n nz
    unfold hinge; apply max_le <;> linarith [le_max_left (w n-1) 0,le_max_right (w n-1) 0,
      neg_le_abs (f n-μ),abs_nonneg (f n-μ)]
  have r:=sum_le_sum (s:=range X) (fun k _=>ref (0+k+1) (by omega))
  have u:=sum_le_sum (s:=range X) (fun k _=>tgt (s+k+1) (by omega))
  simp only [sum_add_distrib] at r u
  have dev' (v):block (fun n=> |f n-μ|) v X≤ X*(t/8) :=
    (dev v).trans (mul_le_mul_of_nonneg_left err (Nat.cast_nonneg X))
  change block (fun n=>a n-f n) 0 X≤_ at weak
  change block (fun n=>hinge 2 (μ+g n)) 0 X≤ block (fun n=>hinge 1 (μ+g n)) s X + _ + _ at strong
  change block (fun n=>hinge 2 (w n)) 0 X≤ block (fun n=>hinge 1 (w n)) s X + _ + _
  have d0:=dev' 0; have ds:=dev' s
  unfold block at strong weak d0 ds ⊢
  linarith only [r,u,strong,weak,d0,ds,mul_le_mul_of_nonneg_right bt (Nat.cast_nonneg X),
    mul_le_mul_of_nonneg_right te (Nat.cast_nonneg X),le_max_left C 0,mul_nonneg tp.le (Nat.cast_nonneg X)]
end
end P74.P57
end
section
namespace P74.P58
open Finset P10 P14 P2 P0 P75
noncomputable section
theorem mean_or_paid (P:Finset ℕ) (z:ℕ→ℝ) (s X:ℕ) (xp:0<X)
    (pp: ∀ p∈ P,Nat.Prime p∧p≤ X) (hz: ∀ p∈ P,0≤ z p∧z p≤1) :
    mean P z≤10 ∨ block (fun n=>hinge 2 (price P z n)) 0 X ≤
      block (fun n=>hinge 1 (price P z n)) s X:=by
  let Q:=P.filter fun p=>p^2≤ X
  have sub:Q⊆ P:=filter_subset ..
  by_cases high:8≤ mean Q z
  · right
    apply P15.large_mean P Q z s X sub (fun p pm=>(pp p pm).1) hz _ high
    have inside:Q⊆ Icc 1 (Nat.sqrt X):=fun p pm=>mem_Icc.mpr
      ⟨(pp p (sub pm)).1.pos,Nat.le_sqrt'.mpr (mem_filter.mp pm).2⟩
    have count:Q.card≤ Nat.sqrt X:=by simpa using card_le_card inside
    exact (Nat.pow_le_pow_left count 2).trans (by simpa [sq] using Nat.sqrt_le X)
  · left
    let R:=P \ Q
    have mass:=P17.large_mass R X xp (by
      intro p pm
      obtain ⟨mem,miss⟩:=mem_sdiff.mp pm
      exact ⟨(pp p mem).1,lt_of_not_ge (fun h=>miss (mem_filter.mpr ⟨mem,h⟩)),(pp p mem).2⟩)
    have rem:mean R z≤ reciprocal R:=by
      apply sum_le_sum
      intro p pm
      simpa using mul_le_mul_of_nonneg_right (hz p (mem_sdiff.mp pm).1).2 (by positivity:0≤(1:ℝ)/p)
    have split:=sum_sdiff (f:=fun p=>z p*(1/(p:ℝ))) sub
    change mean R z+mean Q z=mean P z at split
    linarith
theorem saturated (P A:Finset ℕ) (z y:ℕ→ℝ) (s X:ℕ) (L:ℝ)
    (sub:A⊆ range X) (ne:A.Nonempty) (prime: ∀ p∈ P,Nat.Prime p)
    (hz: ∀ p∈ P,0≤ z p∧z p≤1) (lp:1≤ L) (scale:(A.card:ℝ)*Real.exp L=X)
    (mu:mean P z≤10) (box: ∀ k<X,0≤ y k∧y k≤1)
    (feasible: ∀ p∈ P,(∑ k∈ A,((k+1).factorization p:ℝ)) ≤
      ∑ k∈ range X,y k*(s+k+1).factorization p)
    (equal: ∑ k∈ range X,y k=(∑ k∈ A,price P z (k+1)) -
      ∑ k∈ range X,hinge 1 (price P z (s+k+1))) :
    ((P10.saturated P z s X).card:ℝ)≤84*L*A.card ∧
      ∑ k∈ P10.saturated P z s X,price P z (s+k+1)≤84*L*A.card:=by
  have mp:0<(A.card:ℝ):=by exact_mod_cast ne.card_pos
  have logeq:Real.log ((X:ℝ)/A.card)=L:=by rw [←scale,mul_div_cancel_left₀ _ mp.ne',Real.log_exp]
  have bound:=P34.subset_price P A z X prime hz sub ne
  rw [logeq] at bound
  have swap:(∑ k∈ A,price P z (k+1))= ∑ p∈ P,z p*(∑ k∈ A,((k+1).factorization p:ℝ)):=by
    simp only [price,mul_sum]; rw [sum_comm]
  have count:=P12.saturation_count P z s X _ y (fun p pm=>(hz p pm).1) box feasible (swap ▸ equal)
  have paid:=P12.saturated_price P z s X
  have input:(∑ k∈ A,price P z (k+1))≤84*L*A.card:=by
    nlinarith only [bound,mul_le_mul_of_nonneg_left mu mp.le,mul_le_mul_of_nonneg_left lp mp.le]
  have penalty:0≤∑ k∈ range X,hinge 1 (price P z (s+k+1)):=sum_nonneg fun _ _=>le_max_right ..
  constructor <;> linarith only [count,paid,equal,input,penalty]
end
end P74.P58
end
section
namespace P74.P59
open Finset
noncomputable section
theorem block_room (n a b X:ℕ) (L l:ℝ) (st:P26.Step 128 L l a b)
    (fits:b≤ n) (minimal: ∀ j<n,P26.cutoff j<X) (lp:0≤ L) :
    100*L*Real.log (P26.cutoff (n-b))≤ Real.log X:=by
  have step:=st.step
  have np:0<n:=by omega
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero np.ne'
  have ht:=minimal j (Nat.lt_succ_self _)
  have top:Real.log (P26.cutoff (j+1))≤2*Real.log X:=by
    have h:=Real.log_le_log (by dsimp [P26.cutoff]; positivity:(0:ℝ)<P26.cutoff j)
      (by exact_mod_cast ht.le:(P26.cutoff j:ℝ)≤ X)
    rw [P26.log_cutoff] at h ⊢
    rw [pow_succ]
    linarith only [h]
  let Y:=P26.cutoff (j+1-b)
  let Z:=P26.cutoff (j+1-a)
  have mono:Z≤ P26.cutoff (j+1) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have cap:=(Real.log_le_log (by dsimp [Z,P26.cutoff]; positivity:(0:ℝ)<Z)
    (by exact_mod_cast mono)).trans top
  have vals:=P26.realize 128 L l (j+1) a b (P26.cutoff (j+1)) st fits ∅ le_rfl (by simp) (by norm_num)
  have yz:=vals.2.1
  have gap:=vals.2.2.2.2.2
  have lpY:0≤ Real.log Y:=Real.log_nonneg (by exact_mod_cast (show 1≤ Y from (by decide:1≤2).trans vals.1))
  have lpZ:0≤ Real.log Z:=Real.log_nonneg (by exact_mod_cast (show 1≤ Z from (by omega)))
  have fac:Real.exp (-st.a*L)≤1:=Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg st.positive.le lp])
  have raw:=gap.trans (mul_le_mul_of_nonneg_right fac lpZ)
  change 100*L*Real.log Y≤_
  nlinarith only [raw,cap,mul_nonneg lp lpY]
theorem numerical (X Z J:ℕ) (L T ε m M μ:ℝ) (lp:1≤ L) (mp:0< m) (ep:0<ε)
    (size:m*Real.exp L=X) (t1:1≤ T) (scale:T≤ Real.exp L)
    (zpos:0<Z) (zlog:2*L≤ Real.log Z) (rough:M≤ L) (smooth:μ≤10)
    (budget:(400+50*(J:ℝ)+4*J^2)*L≤ε*T) :
    let row:=2*Real.exp (-4*L)*X*M+5*((X:ℝ)/Z)
    let low:=32*m/T^2+4*(J*m/T^3)+4*(m/T^17)+row
    let high:=2*Real.exp (-4*L)*X*(100*L-1)+4*X*Real.exp (2*μ-100*L/4)+row
    let Y:=Real.exp L*T
    J*low+high+8*(X/Y)*(2*μ+Real.log Y+1)≤ε*m:=by
  intro row low high Y
  have tp:0<T:=by linarith
  have ex:=Real.exp_pos L
  have el:L≤ Real.exp L:=by linarith [Real.add_one_le_exp L]
  have e1:1≤ Real.exp L:=by linarith
  have xy:(X:ℝ)/Y=m/T:=by rw [←size]; dsimp [Y]; field_simp
  have logy:Real.log Y≤2*L:=by
    dsimp [Y]; rw [Real.log_mul ex.ne' tp.ne',Real.log_exp]
    have t:=Real.log_le_log tp scale
    rw [Real.log_exp] at t; linarith
  have q1:(X:ℝ)/Z≤ m/T:=by
    apply (div_le_div_iff₀ (by exact_mod_cast zpos:0<(Z:ℝ)) tp).mpr
    have z:=Real.exp_le_exp.mpr zlog
    rw [Real.exp_log (by exact_mod_cast zpos:0<(Z:ℝ)),two_mul,Real.exp_add] at z
    rw [←size,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left scale ex.le).trans z) mp.le
  have eqn:Real.exp (-4*L)*(X:ℝ)=m/Real.exp (3*L):=by
    rw [←size,mul_left_comm,←Real.exp_add,div_eq_mul_inv,←Real.exp_neg]
    congr 2; ring
  have decay:(m/Real.exp (3*L))*L≤ m/T:=by
    have cube:Real.exp (3*L)=Real.exp L^3:=by rw [show (3:ℝ)*L=(3:ℕ)*L by norm_num,Real.exp_nat_mul]
    rw [cube]
    apply (le_div_iff₀ tp).mpr
    field_simp [ex.ne']
    have e2:Real.exp L*Real.exp L≤ Real.exp L^3:=by
      nlinarith only [mul_le_mul_of_nonneg_right e1 (sq_nonneg (Real.exp L))]
    have b:=(mul_le_mul el scale tp.le ex.le).trans e2
    nlinarith only [b,mul_le_mul_of_nonneg_left b mp.le]
  let h:=m/T
  have pos:0≤ h:=by dsimp [h]; positivity
  have rowB:row≤7*h:=by
    dsimp [row]; nlinarith only [mul_le_mul_of_nonneg_left rough
      (mul_nonneg (Real.exp_pos (-4*L)).le (Nat.cast_nonneg X)),congrArg (fun v:ℝ=>v*L) eqn,decay,q1]
  have power (n:ℕ) (np:1≤ n):m/T^n≤ h:=div_le_div_of_nonneg_left mp.le tp
    (by simpa only [pow_one] using (pow_le_pow_right₀ t1 np))
  have lj:0≤(J:ℝ):=Nat.cast_nonneg _
  have lowB:low≤(43+4*J)*h:=by
    have scaleJ:=mul_le_mul_of_nonneg_left (power 3 (by decide)) lj
    dsimp [low]
    linarith only [power 2 (by decide),power 17 (by decide),scaleJ,rowB,
      show 32*m/T^2=32*(m/T^2) by ring,show J*m/T^3=J*(m/T^3) by ring]
  have etail:Real.exp (2*μ-100*L/4)≤ Real.exp (-4*L):=Real.exp_le_exp.mpr (by linarith)
  have const:m/Real.exp (3*L)≤ h:=by
    apply le_trans _ decay
    nlinarith only [mul_le_mul_of_nonneg_left lp (show 0≤ m/Real.exp (3*L) by positivity)]
  have highB:high≤211*h:=by
    dsimp [high]
    nlinarith only [rowB,decay,const,eqn,congrArg (fun v:ℝ=>v*L) eqn,
      mul_le_mul_of_nonneg_left etail (Nat.cast_nonneg (α:=ℝ) X),show 0≤ Real.exp (-4*L)*X by positivity]
  rw [xy]
  change (J:ℝ)*low+high+8*h*(2*μ+Real.log Y+1)≤ε*m
  have limit:=mul_le_mul_of_nonneg_right budget pos
  have cancel:T*h=m:=by dsimp [h]; field_simp
  nlinarith only [mul_le_mul_of_nonneg_left lowB lj,highB,mul_le_mul_of_nonneg_right smooth pos,
    mul_le_mul_of_nonneg_right logy pos,limit,congrArg (ε*·) cancel,
    mul_le_mul_of_nonneg_right lp pos,mul_le_mul_of_nonneg_right lp (mul_nonneg lj pos),
    mul_le_mul_of_nonneg_right lp (mul_nonneg (sq_nonneg (J:ℝ)) pos),pos,mul_nonneg lj pos]
theorem profile_accuracy (L T ε Z:ℝ) (lp:1≤ L) (t1:1≤ T) (fee:4≤ε*T)
    (top:T^8≤ Real.exp L) (zp:0<Z) (zlog:2*L≤ Real.log Z) :
    Real.exp (-4*L)≤ε*(1/T^4)∧2/Z≤ε*(1/T^4):=by
  have tp:0<T:=by linarith
  have ep:0≤ε:=by by_contra! h; linarith [mul_neg_of_neg_of_pos h tp]
  have pow4:=one_le_pow₀ t1 (n:=4)
  have pow3:=one_le_pow₀ t1 (n:=3)
  have sufficient:2*T^4≤ε*T^8:=by
    have step:=mul_le_mul_of_nonneg_right fee (pow_pos tp 7).le
    have ge:T^4≤ T^7:=pow_le_pow_right₀ t1 (by decide)
    nlinarith only [step,ge,pow4]
  have inc:=top.trans (Real.exp_le_exp.mpr (by linarith:L≤2*L))
  have z:=Real.exp_le_exp.mpr zlog
  rw [Real.exp_log zp] at z
  constructor
  · rw [neg_mul,Real.exp_neg,←one_div]
    have bound:=sufficient.trans (mul_le_mul_of_nonneg_left
      (top.trans (Real.exp_le_exp.mpr (by linarith:L≤4*L))) ep)
    field_simp [tp.ne']
    nlinarith only [bound,pow4]
  · have bound:=sufficient.trans (mul_le_mul_of_nonneg_left (inc.trans z) ep)
    field_simp [tp.ne',zp.ne']
    linarith only [bound]
end
end P74.P59
end
section
namespace P74.P60
open Finset Filter P10 P75 P2 P14 P38 P26
noncomputable section
theorem hinge (c ε:ℝ) (cp:0<c) (ep:0<ε) (small:ε≤1/8) :
    ∀ᶠ L:ℝ in atTop, ∀ (X s:ℕ) (U A:Finset ℕ) (z:ℕ→ℝ),
      2≤ X→c*L≤ Real.log (Real.log X)→A.Nonempty→A⊆ range X→(A.card:ℝ)*Real.exp L=X →
      (∀ p∈ U,Nat.Prime p∧p≤ X)→(∀ p∈ U,0≤ z p∧z p≤1)→ mean U z≤10 →
      ((saturated U z s X).card:ℝ)≤84*L*A.card →
      (∑ k∈ saturated U z s X,price U z (s+k+1))≤84*L*A.card →
      (∑ k∈ A,P75.hinge 2 (price U z (k+1))) ≤
        (∑ k∈ range X,P75.hinge 1 (price U z (s+k+1)))+39*ε*A.card:=by
  let J:= ⌈5/ε⌉₊
  have jpos:0<J:=Nat.ceil_pos.mpr (by positivity)
  have budget:=(div_le_iff₀ ep).mp (Nat.le_ceil (5/ε))
  change 5≤ J*ε at budget
  let K:=(1000+100*(J:ℝ)+8*(J:ℝ)^2)/ε
  have kp:0<K:=by dsimp [K]; positivity
  have kid:K*ε=1000+100*(J:ℝ)+8*(J:ℝ)^2:=div_mul_cancel₀ _ ep.ne'
  have jn:=Nat.cast_nonneg (α:=ℝ) J
  have sqj:=sq_nonneg (J:ℝ)
  have kbig:84≤ K:=by nlinarith only [kid,jn,sqj,mul_le_mul_of_nonneg_left (by linarith:ε≤1) kp.le]
  obtain ⟨l,_,choice⟩:=P36.choose J c ε 84 K cp ep (by linarith) jpos budget (by norm_num) kp.le
  filter_upwards [choice,eventually_ge_atTop (100:ℝ)] with L choice large
  intro X s U A z hx slow ne inside size up hz mu sat sp
  obtain ⟨n,a,b,top,minimal,fit,st,cheap,depth,margin,lim⟩:=choice X s U A z hx slow ne inside size up hz sat
  let Y:=cutoff (n-b)
  let Z:=cutoff (n-a)
  let Q:=P36.above U n a
  let B:=P36.above U n b
  let P:=U \ B
  let T:=Real.exp (st.a*L/4)
  let m:ℝ:=A.card
  have mp:0< m:=by dsimp [m]; exact_mod_cast ne.card_pos
  have lp:0<L:=by linarith
  have xp:0<X:=by omega
  have qs:Q⊆ U:=filter_subset ..
  have bs:B⊆ U:=filter_subset ..
  have ps:P⊆ U:=sdiff_subset
  have pool (p) (pm:p∈ Q):Nat.Prime p∧Z<p∧p≤ X :=
    ⟨(up p (qs pm)).1,(mem_filter.mp pm).2,(up p (qs pm)).2⟩
  obtain ⟨hy,yz,_,cost,degree,gap⟩:=realize 128 L l n a b X st fit Q top pool (by norm_num)
  change 2≤ Y at hy
  change Y<Z at yz
  change K*L≤ T at margin
  change T^(12*J+40)≤ Real.exp L at lim
  have qb:Q⊆ B:=fun p pm=>mem_filter.mpr ⟨qs pm,yz.trans (pool p pm).2.1⟩
  have pp (p) (pm:p∈ P):Nat.Prime p∧p≤ Y :=
    ⟨(up p (ps pm)).1,le_of_not_gt fun h=>(mem_sdiff.mp pm).2 (mem_filter.mpr ⟨ps pm,h⟩)⟩
  have qp (p) (pm:p∈ Q):Nat.Prime p∧p∉P∧Z<p∧p≤ X :=
    ⟨(pool p pm).1,fun h=>(mem_sdiff.mp h).2 (qb pm),(pool p pm).2⟩
  have mt:=(mul_le_mul_of_nonneg_right kbig lp.le).trans margin
  have big:8≤ T:=by linarith
  have tp:0<T:=by linarith
  have t1:1≤ T:=by linarith
  have tpow (h:ℕ) (le:h≤12*J+40):=(pow_le_pow_right₀ t1 le).trans lim
  have upper:T≤ Real.exp L:=by simpa using tpow 1 (by omega)
  have enough:4≤ε*T:=by
    nlinarith only [mul_le_mul_of_nonneg_left margin ep.le,congrArg (fun x:ℝ=>x*L) kid,
      mul_nonneg jn lp.le,mul_nonneg sqj lp.le,large]
  have fee:16≤ε*ε*T^2:=by nlinarith only [mul_self_le_mul_self (by norm_num:(0:ℝ)≤4) enough]
  have xpZ:0<Z:=by omega
  have zlog:=depth.trans (Real.log_le_log (by exact_mod_cast (show 0<Y by omega)) (by exact_mod_cast yz.le:(Y:ℝ)≤ Z))
  have zroom:2*L≤ Real.log Z:=(mul_le_mul_of_nonneg_right (by linarith:2≤ K) lp.le).trans zlog
  have zl:64≤ Z:=by
    have h:=Real.log_le_sub_one_of_pos (by exact_mod_cast xpZ:0<(Z:ℝ))
    exact_mod_cast (show (64:ℝ)≤ Z by linarith)
  have factors:=P32.rank_factors st.degree (reciprocal Q) st.a L
    (sum_nonneg fun _ _=>by positivity) cost
  have gap':2048*L*Real.log Y≤(1/T^4)*Real.log Z:=by
    have eqn:1/T^4=Real.exp (-st.a*L):=by
      dsimp [T]; rw [←Real.exp_nat_mul,one_div,←Real.exp_neg]; congr 1 <;> ring
    rwa [eqn]
  have xroom:=P59.block_room n a b X L l st fit minimal lp.le
  obtain ⟨accuracy,endpoint⟩:=P59.profile_accuracy L T ε Z (by linarith) t1 enough
    (tpow 8 (by omega)) (by exact_mod_cast xpZ) zroom
  have bound:m*T^(12*J+40)≤ X:=size ▸ mul_le_mul_of_nonneg_left lim mp.le
  have satBound:=sat.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right mt mp.le)
  have priceBound:=sp.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right mt mp.le)
  let Y₀:=Real.exp L*T
  have depthJ:(J:ℝ)≤ T^2:=by
    have KJ:(J:ℝ)≤ K:=by nlinarith only [kid,jn,sqj,mul_le_mul_of_nonneg_left (by linarith:ε≤1) kp.le]
    nlinarith only [KJ,margin,mul_le_mul_of_nonneg_left (by linarith:1≤ L) kp.le,
      mul_nonneg (sub_nonneg.mpr t1) tp.le]
  obtain ⟨yp,short,wy,cardRoom,_⟩:=P36.terminal_scale X Z J m L T (mean U z) mp (by linarith)
    size (by linarith) upper zroom xpZ (by linarith) depthJ
  obtain ⟨G,gs,regular,loss⟩:=P44.clean U Q A z s X st.degree J m T ε st.tilt Y₀ inside qs
    (fun p pm=>(up p pm).1) hz jpos ep.le (by linarith) budget big mp bound factors.1 factors.2.1
    satBound yp st.tilt_nonneg ((mul_le_mul_of_nonneg_right wy (Real.exp_pos _).le).trans degree) cardRoom
  have charged:=P43.compare U P Q G z s X Y Z st.degree J  L ε ε m T (100*L) ps qs pp qp hz large hy zl
    ep ep small jpos (by linarith) mp big fee bound gap' accuracy endpoint factors.1 factors.2.1 factors.2.2 satBound
    priceBound xroom (by linarith) xp (gs.trans inside) (fun k km=>(regular k km).1) (fun k km=>(regular k km).2)
  let row:=2*Real.exp (-4*L)*X*reciprocal Q+5*((X:ℝ)/Z)
  let low:=32*m/T^2+4*(J*m/T^3)+4*(m/T^17)+row
  let high:=2*Real.exp (-4*L)*X*(100*L-1)+4*X*Real.exp (2*mean P z-100*L/4)+row
  have muP:mean P z≤ mean U z:=sum_le_sum_of_subset_of_nonneg ps fun p pm _=>mul_nonneg (hz p pm).1 (by positivity)
  have gapScale:st.a*L/4≤ L:=Real.exp_le_exp.mp upper
  have sm:reciprocal Q≤ L:=by linarith [Nat.cast_nonneg (α:=ℝ) st.degree]
  have stat:(400+50*(J:ℝ)+4*(J:ℝ)^2)*L≤ε*T:=by
    nlinarith only [mul_le_mul_of_nonneg_left margin ep.le,congrArg (fun x:ℝ=>x*L) kid,
      mul_nonneg jn lp.le,mul_nonneg sqj lp.le,lp.le]
  have num:=P59.numerical X Z J L T ε m (reciprocal Q) (mean U z) (by linarith)
    mp ep size t1 upper xpZ zroom sm mu stat
  have hle:high≤2*Real.exp (-4*L)*X*(100*L-1)+4*X*Real.exp (2*mean U z-100*L/4)+row:=by
    dsimp [high]; gcongr
  let lossVal:=8*(X/Y₀)*(2*mean U z+Real.log Y₀+1)
  change _+_+lossVal≤ε*m at num
  have total:=P44.lift U B Q A G z s X _ lossVal ((5*ε+32*ε)*G.card+J*low+high)
    bs qb gs (fun p pm=>(hz p pm).1) cheap loss (by simpa only [low,high,row,P,add_assoc] using charged)
  have gcard:(G.card:ℝ)≤ m:=by dsimp [m]; exact_mod_cast card_le_card gs
  change _≤_+39*ε*m
  dsimp only [low,row] at total num hle
  nlinarith only [total,hle,num,mul_le_mul_of_nonneg_left gcard ep.le]
end
end P74.P60
end
section
namespace P74.P61
open Finset
theorem top_sites (v:ℕ→ℕ) (K:ℕ) (I:Finset ℕ) :
    ∃ U⊆ I,U.card≤ K∧ ∀ j:ℕ,
      (U.filter (j≤ v ·)).card=min K (I.filter (j≤ v ·)).card:=by
  classical
  induction K generalizing I with
  | zero=>exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ K ih =>
    by_cases ne:I.Nonempty
    · obtain ⟨x,hx,largest⟩:=I.exists_max_image v ne
      obtain ⟨U,sub,card,levels⟩:=ih (I.erase x)
      have fresh:x ∉ U:=fun h=>notMem_erase _ _ (sub h)
      refine ⟨insert x U,insert_subset hx (sub.trans (erase_subset ..)),by
        rw [card_insert_of_notMem fresh]; omega,?_⟩
      intro j
      by_cases hit:j≤ v x
      · have idn:I=insert x (I.erase x):=(insert_erase hx).symm
        rw [idn]
        simp only [filter_insert,hit,if_true,card_insert_of_notMem (fun h=>fresh (mem_filter.mp h).1),
          card_insert_of_notMem (fun h=>notMem_erase x I (mem_filter.mp h).1),levels]
        omega
      · have zero (T:Finset ℕ) (ht:T⊆ I):T.filter (j≤ v ·)= ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro k hk
          exact hit ((mem_filter.mp hk).2.trans (largest k (ht (mem_filter.mp hk).1)))
        rw [zero _ (insert_subset hx (sub.trans (erase_subset ..))),zero I Subset.rfl]
        simp
    · exact ⟨∅,empty_subset _,by simp,by simp [not_nonempty_iff_eq_empty.mp ne]⟩
theorem augment (v demand:ℕ→ℕ) (I S:Finset ℕ) (K:ℕ) (sub:S⊆ I)
    (capacity: ∀ j,demand j≤(I.filter (j≤ v ·)).card)
    (shortfall: ∀ j,demand j≤(S.filter (j≤ v ·)).card + K) :
    ∃ U⊆ I \ S,U.card≤ K∧ ∀ j,demand j≤((S ∪ U).filter (j≤ v ·)).card:=by
  classical
  obtain ⟨U,us,bound,levels⟩:=top_sites v K (I \ S)
  refine ⟨U,us,bound,?_⟩
  intro j
  have dis:Disjoint S U:=disjoint_left.mpr fun _ hs hu=>(mem_sdiff.mp (us hu)).2 hs
  have dis':Disjoint S (I \ S):=disjoint_left.mpr fun _ hs h=>(mem_sdiff.mp h).2 hs
  have partition:S ∪ (I \ S)=I:=by ext x; simp; grind
  have card (T:Finset ℕ) (h:Disjoint S T):((S ∪ T).filter (j≤ v ·)).card =
      (S.filter (j≤ v ·)).card + (T.filter (j≤ v ·)).card:=by
    rw [filter_union,card_union_of_disjoint (h.mono (filter_subset ..) (filter_subset ..))]
  have avail:=card (I \ S) dis'
  rw [partition] at avail
  rw [card U dis,levels]
  have c:=capacity j
  have s:=shortfall j
  omega
theorem from_thresholds (A B:Finset ℕ) (u v:ℕ→ℕ)
    (counts: ∀ j,(A.filter (fun i=>j+1≤ u i)).card ≤
      (B.filter (fun i=>j+1≤ v i)).card): ∑ i∈ A,u i≤ ∑ k∈ B,v k:=by
  classical
  let M:= ∑ i∈ A,u i
  have layers (T:Finset ℕ) (w:ℕ→ℕ) :
      (∑ j∈ range M,(T.filter (fun i=>j+1≤ w i)).card)= ∑ i∈ T,min M (w i):=by
    calc
      _= ∑ j∈ range M, ∑ i∈ T,if j < w i then 1 else 0:=by
        apply sum_congr rfl; intro j _; rw [sum_boole]; rfl
      _=_:=by
        rw [sum_comm]
        apply sum_congr rfl; intro i _
        rw [sum_boole]
        have eqn:(range M).filter (fun j=>j < w i)=range (min M (w i)):=by
          ext j; simp
        simp [eqn]
  have c:=sum_le_sum (s:=range M) (fun j _=>counts j)
  rw [layers,layers] at c
  have orig: ∑ i∈ A,u i= ∑ i∈ A,min M (u i):=sum_congr rfl fun i hi =>
    (min_eq_right (single_le_sum (fun j _=>Nat.zero_le (u j)) hi)).symm
  exact orig.le.trans (c.trans (sum_le_sum fun _ _=>min_le_right ..))
theorem interval_thresholds (A:Finset ℕ) (s X p:ℕ) (hp:Nat.Prime p)
    (sub:A⊆ range X) (j:ℕ) :
    (A.filter (fun k=>j+1≤(k+1).factorization p)).card ≤
      ((range X).filter (fun k=>j+1≤(s+k+1).factorization p)).card:=by
  let d:=p^(j+1)
  have eqn (t:ℕ):(range X).filter (fun k=>j+1≤(t+k+1).factorization p) =
      (range X).filter (fun k=>d∣ t+k+1):=by
    ext k
    simp only [mem_filter,hp.pow_dvd_iff_le_factorization (by omega:t+k+1 ≠ 0),d]
  have shift:=(P2.mult_shift d s X).1
  rw [←P10.mult_count,←P10.mult_count] at shift
  have cnt:((range X).filter (fun k=>d∣0+k+1)).card ≤
      ((range X).filter (fun k=>d∣ s+k+1)).card:=by exact_mod_cast (sub_nonneg.mp shift)
  rw [←eqn,←eqn] at cnt
  exact (card_le_card (filter_subset_filter _ sub)).trans (by simpa only [Nat.zero_add] using cnt)
theorem repair_prime (A S:Finset ℕ) (s X p K:ℕ) (hp:Nat.Prime p)
    (sources:A⊆ range X) (sites:S⊆ range X)
    (shortfall: ∀ j,(A.filter (fun k=>j+1≤(k+1).factorization p)).card ≤
      (S.filter (fun k=>j+1≤(s+k+1).factorization p)).card + K) :
    ∃ U⊆ range X \ S,U.card≤ K ∧
      (∑ k∈ A,(k+1).factorization p)≤ ∑ k∈ S ∪ U,(s+k+1).factorization p:=by
  let demand:ℕ→ℕ:=fun j=>if j=0 then 0 else (A.filter (fun k=>j≤(k+1).factorization p)).card
  obtain ⟨U,sub,bound,counts⟩:=augment (fun k=>(s+k+1).factorization p) demand (range X) S K sites
    (fun j=>by cases j with
                 | zero=>simp [demand]
                 | succ j=>simpa only [demand,Nat.succ_ne_zero,if_false] using interval_thresholds A s X p hp sources j)
    (fun j=>by cases j with
                 | zero=>simp [demand]
                 | succ j=>simpa only [demand,Nat.succ_ne_zero,if_false] using shortfall j)
  exact ⟨U,sub,bound,from_thresholds A (S ∪ U) _ _ (fun j=>by simpa [demand] using counts (j+1))⟩
theorem repair_family (A S P:Finset ℕ) (assigned:ℕ→Finset ℕ)
    (site:ℕ→ℕ→ℕ) (s X:ℕ) (sources:A⊆ range X) (sites:S⊆ range X)
    (prime: ∀ p∈ P,Nat.Prime p)
    (inside: ∀ p∈ P, ∀ k∈ assigned p,site p k∈ S)
    (distinct: ∀ p∈ P,Set.InjOn (site p) (assigned p))
    (pays: ∀ p∈ P, ∀ k∈ assigned p,(k+1).factorization p≤(s+site p k+1).factorization p) :
    ∃ T⊆ range X,S⊆ T∧T.card≤ S.card + ∑ p∈ P,(A \ assigned p).card ∧
      ∀ p∈ P,(∑ k∈ A,(k+1).factorization p)≤ ∑ k∈ T,(s+k+1).factorization p:=by
  classical
  have fix (p:ℕ) (hp:p∈ P):=repair_prime A S s X p (A \ assigned p).card (prime p hp) sources sites
  have make (p:ℕ) (hp:p∈ P): ∃ U⊆ range X \ S,U.card≤(A \ assigned p).card ∧
      (∑ k∈ A,(k+1).factorization p)≤ ∑ k∈ S ∪ U,(s+k+1).factorization p:=by
    apply fix p hp
    intro j
    let L:=A.filter (fun k=>j+1≤(k+1).factorization p)
    let B:=S.filter (fun k=>j+1≤(s+k+1).factorization p)
    let H:=L ∩ assigned p
    have core:H.card≤ B.card:=by
      apply card_le_card_of_injOn (site p)
      · intro k hk
        obtain ⟨hl,ha⟩:=mem_inter.mp hk
        exact mem_filter.mpr ⟨inside p hp k ha,(mem_filter.mp hl).2.trans (pays p hp k ha)⟩
      · exact (distinct p hp).mono (by intro k hk; exact (mem_inter.mp hk).2)
    have extra:L \ H⊆ A \ assigned p:=by
      intro k hk
      obtain ⟨hl,miss⟩:=mem_sdiff.mp hk
      exact mem_sdiff.mpr ⟨(mem_filter.mp hl).1,fun ha=>miss (mem_inter.mpr ⟨hl,ha⟩)⟩
    have split:=card_sdiff_add_card_eq_card (show H⊆ L from inter_subset_left)
    change L.card≤ B.card + _
    have n:=card_le_card extra
    omega
  choose U us bound sum using make
  let W:=P.biUnion (fun p=>if h:p∈ P then U p h else ∅)
  have incl (p) (hp:p∈ P):U p hp⊆ W:=by
    intro k hk; exact mem_biUnion.mpr ⟨p,hp,by simpa [hp] using hk⟩
  have all:W⊆ range X:=by
    intro k hk
    obtain ⟨p,hp,h⟩:=mem_biUnion.mp hk
    exact (mem_sdiff.mp (us p hp (by simpa [hp] using h))).1
  have total:W.card≤ ∑ p∈ P,(A \ assigned p).card:=by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro p hp
    simpa [hp] using bound p hp
  refine ⟨S ∪ W,union_subset sites all,subset_union_left,(card_union_le ..).trans (Nat.add_le_add_left total _),?_⟩
  intro p hp
  exact (sum p hp).trans (sum_le_sum_of_subset (union_subset_union Subset.rfl (incl p hp)))
theorem fresh_sites (B S:Finset ℕ) (pool:ℕ→Finset ℕ)
    (supply: ∀ k∈ B,S.card+B.card≤(pool k).card) :
    ∃ f:ℕ→ℕ,Set.InjOn f B∧ ∀ k∈ B,f k∈ pool k∧f k ∉ S:=by
  classical
  induction B using Finset.induction_on with
  | empty=>exact ⟨id,by simp,by simp⟩
  | @insert a B ha ih =>
    have count:=card_insert_of_notMem ha
    obtain ⟨g,inj,allowed⟩:=ih (by
      intro k hk
      have h:=supply k (mem_insert_of_mem hk)
      rw [count] at h
      omega)
    have many:=supply a (mem_insert_self ..)
    rw [count] at many
    have used:=card_union_le S (B.image g)
    have image_bound:=card_image_le (s:=B) (f:=g)
    obtain ⟨x,hx,miss⟩:=exists_mem_notMem_of_card_lt_card
      (show (S ∪ B.image g).card < (pool a).card by omega)
    have free:x ∉ B.image g:=fun h=>miss (mem_union_right _ h)
    refine ⟨Function.update g a x,?_,?_⟩
    · intro i hi j hj eqn
      by_cases ia:i=a
      · subst i
        by_cases ja:j=a
        · exact ja.symm
        · have jB:=(mem_insert.mp hj).resolve_left ja
          have e:x=g j:=by simpa [Function.update_of_ne ja] using eqn
          exact False.elim (free (e ▸ mem_image_of_mem g jB))
      · have iB:=(mem_insert.mp hi).resolve_left ia
        by_cases ja:j=a
        · subst j
          have e:g i=x:=by simpa [Function.update_of_ne ia] using eqn
          exact False.elim (free (e ▸ mem_image_of_mem g iB))
        · exact inj iB ((mem_insert.mp hj).resolve_left ja)
            (by simpa [Function.update_of_ne ia,Function.update_of_ne ja] using eqn)
    · intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact ⟨by simpa using hx,by simpa using (fun h=>miss (mem_union_left _ h):x ∉ S)⟩
      · have ne:k ≠ a:=fun h=>ha (h ▸ hk)
        simpa [Function.update_of_ne ne] using allowed k hk
theorem cofactor_sites (B S:Finset ℕ) (cofactor:ℕ→ℕ) (s X:ℕ)
    (pos: ∀ k∈ B,0 < cofactor k)
    (fit: ∀ k∈ B,(S.card+B.card)*cofactor k≤ X) :
    ∃ f:ℕ→ℕ,Set.InjOn f B∧ ∀ k∈ B,f k < X∧cofactor k∣ s+f k+1∧f k ∉ S:=by
  let pool:=fun k=>(range X).filter (fun i=>cofactor k∣ s+i+1)
  have supply (k) (hk:k∈ B):S.card+B.card≤(pool k).card:=by
    apply ((Nat.le_div_iff_mul_le (pos k hk)).mpr (fit k hk)).trans
    have shift:=(P2.mult_shift (cofactor k) s X).1
    rw [←P10.mult_count] at shift
    change 0≤((pool k).card:ℝ) - P0.block
      (fun x=>if cofactor k∣ x then 1 else 0) 0 X at shift
    rw [P0.initial_block,mul_one] at shift
    exact_mod_cast sub_nonneg.mp shift
  obtain ⟨f,inj,allowed⟩:=fresh_sites B S pool supply
  refine ⟨f,inj,fun k hk=> ?_⟩
  obtain ⟨hit,fresh⟩:=allowed k hk
  obtain ⟨range,div⟩:=mem_filter.mp hit
  exact ⟨mem_range.mp range,div,fresh⟩
end P74.P61
end
section
namespace P74.P62
open Finset
noncomputable section
private theorem direction (I P:Finset ℕ) (v:ℕ→ℕ→ℝ) (many:P.card < I.card) :
    ∃ g:ℕ→ℝ,(∀ p∈ P, ∑ k∈ I,g k*v k p=0)∧(∑ k∈ I,g k)≤0 ∧
      ∃ k∈ I,g k ≠ 0:=by
  classical
  let col:I→P→ℝ:=fun k p=>v k p
  have dep: ¬LinearIndependent ℝ col:=by
    intro h
    have le:=h.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using many.not_ge (by simpa using le)
  obtain ⟨f,null,k,nz⟩:=Fintype.not_linearIndependent_iff.mp dep
  let g:=Subtype.val.extend f (fun _=>(0:ℝ))
  have cancel (p) (hp:p∈ P): ∑ k∈ I,g k*v k p=0:=by
    rw [←sum_attach]
    have h:=congrFun null (⟨p,hp⟩:P)
    simpa [g,Subtype.val_injective.extend_apply,col,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
  have nonzero:g k ≠ 0:=by simpa [g,Subtype.val_injective.extend_apply] using nz
  by_cases h:(∑ k∈ I,g k)≤0
  · exact ⟨g,cancel,h,k,k.2,nonzero⟩
  · refine ⟨fun i=> -g i,fun p hp=> ?_,?_,k,k.2,neg_ne_zero.mpr nonzero⟩
    · simp only [neg_mul,sum_neg_distrib,cancel p hp,neg_zero]
    · rw [sum_neg_distrib]; linarith
private theorem endpoint (I:Finset ℕ) (y g:ℕ→ℝ)
    (box: ∀ k∈ I,0≤ y k∧y k≤1) (nz: ∃ k∈ I,g k ≠ 0) :
    ∃ t:ℝ,0≤ t∧(∀ k∈ I,0≤ y k+t*g k∧y k+t*g k≤1) ∧
      ∃ k∈ I,y k+t*g k=0 ∨ y k+t*g k=1:=by
  classical
  let step:=fun k=>if 0 < g k then (1-y k)/g k else y k/(-g k)
  let F:=I.filter (fun k=>g k ≠ 0)
  obtain ⟨i,hi,gi⟩:=nz
  have ne:F.Nonempty:=⟨i,mem_filter.mpr ⟨hi,gi⟩⟩
  obtain ⟨a,ha,lo⟩:=F.exists_min_image step ne
  obtain ⟨ai,ag⟩:=mem_filter.mp ha
  have tpos:0≤ step a:=by
    dsimp [step]; split_ifs with h
    · exact div_nonneg (sub_nonneg.mpr (box a ai).2) h.le
    · exact div_nonneg (box a ai).1 (by linarith)
  refine ⟨step a,tpos,?_,a,ai,?_⟩
  · intro k hk
    obtain ⟨pos,cap⟩:=box k hk
    rcases lt_trichotomy 0 (g k) with up | zero | down
    · have lt:=lo k (mem_filter.mpr ⟨hk,up.ne'⟩)
      rw [show step k=(1-y k)/g k by simp [step,up]] at lt
      exact ⟨add_nonneg pos (mul_nonneg tpos up.le),by linarith [(le_div_iff₀ up).mp lt]⟩
    · simpa [←zero] using box k hk
    · have lt:=lo k (mem_filter.mpr ⟨hk,down.ne⟩)
      rw [show step k=y k/(-g k) by simp [step,down.not_gt]] at lt
      exact ⟨by linarith [(le_div_iff₀ (neg_pos.mpr down)).mp lt],
        by linarith [mul_nonpos_of_nonneg_of_nonpos tpos down.le]⟩
  · dsimp [step]; split_ifs with h
    · right; field_simp; ring
    · left; field_simp; ring
theorem round_up (I P:Finset ℕ) (v:ℕ→ℕ→ℝ) (y:ℕ→ℝ)
    (box: ∀ k∈ I,0≤ y k∧y k≤1) (nn: ∀ k∈ I, ∀ p∈ P,0≤ v k p) :
    ∃ S⊆ I,(S.card:ℝ)≤(∑ k∈ I,y k) + P.card ∧
      ∀ p∈ P,(∑ k∈ I,y k*v k p)≤ ∑ k∈ S,v k p:=by
  classical
  induction I using Finset.strongInductionOn generalizing y with
  | _ I ih =>
    by_cases few:I.card≤ P.card
    · exact ⟨I,Subset.rfl,by linarith [sum_nonneg (fun k hk=>(box k hk).1),
        show (I.card:ℝ)≤ P.card by exact_mod_cast few],fun p hp=>sum_le_sum fun k hk =>
        (mul_le_mul_of_nonneg_right (box k hk).2 (nn k hk p hp)).trans_eq (one_mul _)⟩
    obtain ⟨g,ker,cost,nz⟩:=direction I P v (by omega)
    obtain ⟨t,tp,boxed,k,hk,last⟩:=endpoint I y g box nz
    let w:=fun i=>y i+t*g i
    have cheaper: ∑ i∈ I,w i≤ ∑ i∈ I,y i:=by
      simp only [w,sum_add_distrib,←mul_sum]
      linarith [mul_nonpos_of_nonneg_of_nonpos tp cost]
    have same (p) (hp:p∈ P):(∑ i∈ I,w i*v i p)= ∑ i∈ I,y i*v i p:=by
      simp [w,add_mul,mul_assoc,sum_add_distrib,←mul_sum,ker p hp]
    obtain ⟨S,sub,budget,pay⟩:=ih (I.erase k) (erase_ssubset hk) w
      (fun i hi=>boxed i (mem_of_mem_erase hi)) (fun i hi=>nn i (mem_of_mem_erase hi))
    have split:=sum_erase_add I w hk
    have fresh:k ∉ S:=fun h=>notMem_erase _ _ (sub h)
    rcases last with zero | one
    · change w k=0 at zero
      refine ⟨S,sub.trans (erase_subset ..),by linarith,fun p hp=> ?_⟩
      have idn:=sum_erase_add I (fun i=>w i*v i p) hk
      rw [zero,zero_mul,add_zero,same p hp] at idn
      exact idn ▸ pay p hp
    · change w k=1 at one
      refine ⟨insert k S,insert_subset hk (sub.trans (erase_subset ..)),?_,fun p hp=> ?_⟩
      · rw [card_insert_of_notMem fresh,Nat.cast_add_one]; linarith
      · have idn:=sum_erase_add I (fun i=>w i*v i p) hk
        rw [one,one_mul,same p hp] at idn
        rw [sum_insert fresh,←idn]
        linarith only [pay p hp]
end
end P74.P62
end
section
namespace P74.P63
open Finset P61
theorem extend (G B S:Finset ℕ) (q:ℕ→ℕ) (s X:ℕ)
    (sources:B⊆ range X) (sites:S⊆ range X)
    (cover: ∀ p,Nat.Prime p→ ∑ k∈ G,(k+1).factorization p ≤
      ∑ k∈ S,(s+k+1).factorization p)
    (choice: ∀ k∈ B,Nat.Prime (q k)∧q k∣ k+1∧S.card+B.card≤ q k)
    (absent: ∀ k∈ B, ∀ i∈ G,(i+1).factorization (q k)=0) :
    ∃ T⊆ range X,T.card≤ S.card+2*B.card∧ ∀ p,Nat.Prime p →
      ∑ k∈ G ∪ B,(k+1).factorization p≤ ∑ k∈ T,(s+k+1).factorization p:=by
  classical
  let c:=fun k=>(k+1)/(q k)
  have split (k) (hk:k∈ B):q k*c k=k+1:=Nat.mul_div_cancel' (choice k hk).2.1
  have cpos (k) (hk:k∈ B):0 < c k:=by
    by_contra! zero; have eqn:=split k hk; rw [show c k=0 by omega,mul_zero] at eqn; omega
  obtain ⟨f,inj,fresh⟩:=cofactor_sites B S c s X cpos (by
    intro k hk
    exact (Nat.mul_le_mul_right _ (choice k hk).2.2).trans ((split k hk).le.trans (mem_range.mp (sources hk))))
  let F:=B.image f
  let S₀:=S ∪ F
  let P:=B.image q
  let assigned:=fun p=>B.filter (fun k=>q k ≠ p)
  have dis:Disjoint S F:=disjoint_left.mpr (by
    intro j hj hf
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hf
    exact (fresh k hk).2.2 hj)
  have inside:S₀⊆ range X:=union_subset sites (by
    intro j hj
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
    exact mem_range.mpr (fresh k hk).1)
  have from_c (p k:ℕ) (hk:k∈ B) (ne:q k ≠ p) :
      (k+1).factorization p≤(s+f k+1).factorization p:=by
    have eqn:=congrArg (fun n:ℕ=>n.factorization p) (split k hk)
    rw [Nat.factorization_mul (choice k hk).1.ne_zero (cpos k hk).ne',
      Finsupp.add_apply,(choice k hk).1.factorization,Finsupp.single_eq_of_ne ne.symm,zero_add] at eqn
    rw [←eqn]
    exact (Nat.factorization_le_iff_dvd (cpos k hk).ne' (by omega)).mpr (fresh k hk).2.1 p
  obtain ⟨T,ts,keep,cost,pay⟩:=repair_family B S₀ P assigned (fun _=>f) s X sources inside
    (by intro p hp; obtain ⟨k,hk,rfl⟩:=mem_image.mp hp; exact (choice k hk).1)
    (by intro p _ k hk; exact mem_union_right _ (mem_image_of_mem f (mem_filter.mp hk).1))
    (fun p _=>inj.mono (filter_subset ..))
    (fun p _ k hk=>from_c p k (mem_filter.mp hk).1 (mem_filter.mp hk).2)
  have fibers (p):B \ assigned p=B.filter (fun k=>q k=p):=by
    ext k; simp [assigned]; tauto
  have count: ∑ p∈ P,(B \ assigned p).card=B.card:=by
    simp_rw [fibers]
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    exact filter_true_of_mem fun k hk=>mem_image_of_mem q hk
  have bound:S₀.card≤ S.card+B.card:=(card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  refine ⟨T,ts,by rw [count] at cost; omega,?_⟩
  intro p pp
  have both: ∑ k∈ G ∪ B,(k+1).factorization p ≤
      (∑ k∈ G,(k+1).factorization p) + ∑ k∈ B,(k+1).factorization p :=
    Nat.le.intro (Finset.sum_union_inter (s₁:=G) (s₂:=B) (f:=fun k=>(k+1).factorization p))
  by_cases hm:p∈ P
  · obtain ⟨k,hk,eq⟩:=mem_image.mp hm
    have zero:=sum_eq_zero (s:=G) (fun i hi=>eq ▸ absent k hk i hi)
    rw [zero,zero_add] at both
    exact both.trans (pay p hm)
  · have all (k) (hk:k∈ B):q k ≠ p:=fun eq=>hm (eq ▸ mem_image_of_mem q hk)
    have covered:(∑ k∈ B,(k+1).factorization p)≤ ∑ j∈ F,(s+j+1).factorization p:=by
      rw [sum_image inj]
      exact sum_le_sum fun k hk=>from_c p k hk (all k hk)
    have h:=add_le_add (cover p pp) covered
    rw [←sum_union dis] at h
    exact (both.trans h).trans (sum_le_sum_of_subset keep)
end P74.P63
end
section
namespace P74.P64
open Finset P75 P2 P10 P0
noncomputable def atom (z:ℕ→ℝ) (p j:ℕ):=min 1 (z p * j)
theorem exact_factor {p j e n:ℕ} (hp:Nat.Prime p) (hn:n ≠ 0) (cop:p.Coprime e)
    (div:p^j*e∣ n) (exc: ¬(p^j*e)*p∣ n):n.factorization p=j:=by
  have lo:=(hp.pow_dvd_iff_le_factorization hn).mp (dvd_trans (dvd_mul_right ..) div)
  by_contra! ne
  have extra:=(hp.pow_dvd_iff_le_factorization hn).mpr (show j+1≤ n.factorization p by omega)
  obtain ⟨m,hm⟩:=div
  rw [hm,pow_succ,Nat.mul_assoc] at extra
  have h:=cop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos j)).mp extra)
  exact exc (hm ▸ Nat.mul_dvd_mul_left _ h)
noncomputable def credit (F:ℕ→Finset ℕ) (p j:ℕ→ℕ) (z:ℕ→ℝ)
    (s X Q k:ℕ):=rowCredit (F Q)
      (fun i=>hinge 1 (atom z (p i) (j i) + atom z (p Q) (j Q)))
      (fun i=>rowSites (Q*i) (p i) (p Q) s X) k
theorem target_budget (P:Finset ℕ) (F:ℕ→Finset ℕ) (p j:ℕ→ℕ) (z:ℕ→ℝ)
    (s X N k:ℕ) (hz: ∀ b∈ P,0≤ z b)
    (pairs: ∀ Q < N, ∀ i∈ F Q,i < Q∧p i∈ P∧p Q∈ P ∧
      Nat.Prime (p i)∧Nat.Prime (p Q)∧(p i).Coprime (p Q) ∧
      i=(p i)^(j i)∧Q=(p Q)^(j Q)) :
    ∑ Q∈ range N,credit F p j z s X Q k≤ hinge 1 (clipped P z (s+k+1)):=by
  classical
  let n:=s+k+1
  let value:=fun b:ℕ=>atom z b (n.factorization b)
  let full:=fun b:ℕ=>b^(n.factorization b)
  let priceAt:=fun Q:ℕ=> ∑ b∈ P,if full b=Q then value b else 0
  have nn (b) (hb:b∈ P):0≤ value b:=le_min (by norm_num) (mul_nonneg (hz b hb) (Nat.cast_nonneg _))
  have part (Q b) (hb:b∈ P) (eqn:full b=Q):value b≤ priceAt Q:=by
    have h:=single_le_sum (f:=fun c=>if full c=Q then value c else 0)
      (fun c hc=>by split_ifs <;> first | exact le_rfl | solve_by_elim) hb
    simpa only [eqn,if_true] using h
  have pn (Q):0≤ priceAt Q:=sum_nonneg fun b hb=>by split_ifs <;> first | exact le_rfl | solve_by_elim
  have total: ∑ Q∈ range N,priceAt Q≤ clipped P z n:=by
    unfold priceAt
    rw [sum_comm]
    apply sum_le_sum
    intro b hb
    simpa [eq_comm,value,atom] using
      (show (if full b∈ range N then value b else 0)≤ value b by split_ifs <;> first | exact le_rfl | solve_by_elim)
  apply le_trans _ (max_le_max_right 0 (sub_le_sub_right total 1))
  apply ordered_credit 1 priceAt _ N (fun Q _=>pn Q) _ (by norm_num)
  intro Q hQ
  let earlier:= ∑ t∈ range Q,priceAt t
  have en:0≤ earlier:=sum_nonneg fun t _=>pn t
  refine ⟨min 1 earlier,min_le_right ..,min_le_left ..,?_⟩
  apply sup'_le (insert_nonempty ..)
  intro v hv
  rcases mem_insert.mp hv with h | h
  · rw [h]; exact le_max_right ..
  obtain ⟨i,hi,rfl⟩:=mem_image.mp h
  obtain ⟨hi,hit⟩:=mem_filter.mp hi
  obtain ⟨lt,ib,qb,ip,qp,cop,ie,qe⟩:=pairs Q hQ i hi
  obtain ⟨div,ei,eqn⟩:=(mem_filter.mp hit).2
  have hn:n ≠ 0:=by dsimp [n]; omega
  have exi:n.factorization (p i)=j i:=by
    apply exact_factor ip hn (e:=Q)
    · rw [qe]; exact cop.pow_right _
    · simpa only [←ie,mul_comm i Q] using div
    · simpa only [←ie,mul_comm i Q] using ei
  have exq:n.factorization (p Q)=j Q:=by
    apply exact_factor qp hn (e:=i)
    · rw [ie]; exact cop.symm.pow_right _
    · simpa only [←qe] using div
    · simpa only [←qe] using eqn
  have pi:=part i (p i) ib (by simpa only [full,exi] using ie.symm)
  have pq:=part Q (p Q) qb (by simpa only [full,exq] using qe.symm)
  have pre:priceAt i≤ earlier:=single_le_sum (fun t _=>pn t) (mem_range.mpr lt)
  simp only [value,exi,exq] at pi pq
  apply max_le_max_right
  apply sub_le_sub_right
  exact add_le_add (le_min (min_le_left ..) (pi.trans pre)) pq
theorem assemble (P A:Finset ℕ) (F:ℕ→Finset ℕ) (p j:ℕ→ℕ) (z:ℕ→ℝ)
    (s X N:ℕ) (l η loss B:ℝ) (hl:0≤ l) (hη:0≤η) (small:η < 1/512)
    (hz: ∀ b∈ P,0≤ z b) (sub:A⊆ range X)
    (pairs: ∀ Q < N, ∀ i∈ F Q,i < Q∧p i∈ P∧p Q∈ P ∧
      Nat.Prime (p i)∧Nat.Prime (p Q)∧(p i).Coprime (p Q) ∧
      i=(p i)^(j i)∧Q=(p Q)^(j Q))
    (geometry: ∀ Q < N,(F Q).Nonempty→0 < Q∧ ∃ U:ℝ,U^2≤(X:ℝ)/Q ∧
      U≤η*((X:ℝ)/Q)∧(∀ i∈ F Q,(i:ℝ)≤ U∧(1:ℝ)/i≤1/64) ∧
      ((((F Q).filter (fun i=>l < hinge 1 (atom z (p i) (j i) + atom z (p Q) (j Q)))).biUnion
        (fun i=>rowSites (Q*i) (p i) (p Q) s X)).card:ℝ)≤η*((X:ℝ)/Q))
    (witness: ∀ k∈ A,hinge 2 (clipped P z (k+1))≤ loss ∨
      ∃ Q < N, ∃ i∈ F Q,k∈ rowSites (Q*i) (p i) (p Q) 0 X ∧
        hinge 2 (clipped P z (k+1))≤ loss +
          hinge l (hinge 1 (atom z (p i) (j i) + atom z (p Q) (j Q))))
    (budget: ∑ k∈ A,hinge 2 (clipped P z (k+1))≤ B) (loss_nn:0≤ loss) :
    ∑ k∈ A,hinge 2 (clipped P z (k+1))≤ block (fun n=>hinge 1 (clipped P z n)) s X +
      loss*A.card + 144*η*B:=by
  classical
  let C:=fun t Q k=>hinge l (credit F p j z t X Q k)
  have cn (t Q k):0≤ C t Q k:=le_max_right ..
  have row (Q) (hQ:Q < N): ∑ k∈ range X,C 0 Q k ≤
      (1+144*η)*∑ k∈ range X,C s Q k:=by
    by_cases ne:(F Q).Nonempty
    · obtain ⟨i,hi⟩:=ne
      obtain ⟨pos,U,cap,short,sizes,thin⟩:=geometry Q hQ ⟨i,hi⟩
      by_cases xp:0 < X
      swap
      · have zero:X=0:=by omega
        simp [zero]
      have data:=fun i hi=>pairs Q hQ i hi
      exact transfer_row_credit (F Q) p j _ (p Q) Q s X pos (data i hi).2.2.2.2.1
        (fun i h=>(data i h).2.2.2.1) (fun i h=>(data i h).2.2.2.2.2.2.1)
        (fun i h=>(data i h).2.2.2.2.2.1) _ U η l rfl (by positivity) cap short hη small hl sizes thin
    · simp [C,credit,rowCredit,not_nonempty_iff_eq_empty.mp ne,hinge,hl]
  have src: ∑ k∈ A,hinge 2 (clipped P z (k+1))≤ loss*A.card +
      ∑ Q∈ range N, ∑ k∈ range X,C 0 Q k:=by
    rw [sum_comm]
    have point (k) (hk:k∈ A):hinge 2 (clipped P z (k+1))≤ loss + ∑ Q∈ range N,C 0 Q k:=by
      rcases witness k hk with h | ⟨Q,hQ,i,hi,hit,paid⟩
      · linarith [sum_nonneg (s:=range N) (fun Q _=>cn 0 Q k)]
      have mem:hinge 1 (atom z (p i) (j i) + atom z (p Q) (j Q)) ∈
          insert 0 (((F Q).filter (fun i=>k∈ rowSites (Q*i) (p i) (p Q) 0 X)).image
          (fun i=>hinge 1 (atom z (p i) (j i) + atom z (p Q) (j Q)))) :=
        mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hi,hit⟩))
      have bound:=le_sup' id mem
      have b:hinge l (hinge 1 (atom z (p i) (j i) + atom z (p Q) (j Q)))≤ C 0 Q k :=
        max_le_max_right 0 (sub_le_sub_right bound l)
      exact paid.trans (add_le_add_right (b.trans (single_le_sum (fun Q _=>cn 0 Q k) (mem_range.mpr hQ))) loss)
    have h:=sum_le_sum point
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (A.card:ℝ)] at h
    exact h.trans (add_le_add_right (sum_le_sum_of_subset_of_nonneg sub (fun k _ _=>sum_nonneg (fun Q _=>cn 0 Q k))) _)
  have tgt: ∑ Q∈ range N, ∑ k∈ range X,C s Q k≤ block (fun n=>hinge 1 (clipped P z n)) s X:=by
    rw [sum_comm]
    apply sum_le_sum
    intro k _
    apply le_trans _ (target_budget P F p j z s X N k hz pairs)
    apply sum_le_sum
    intro Q _
    have nonneg:0≤ credit F p j z s X Q k:=le_sup' id (mem_insert_self ..)
    exact max_le (by linarith) nonneg
  have rows:=sum_le_sum (fun Q h=>row Q (mem_range.mp h))
  rw [←mul_sum] at rows
  have cmp:=src.trans (add_le_add_right (rows.trans (mul_le_mul_of_nonneg_left tgt (by linarith))) _)
  by_cases h:block (fun n=>hinge 1 (clipped P z n)) s X≤ B
  · linarith [mul_le_mul_of_nonneg_left h (by linarith:0≤144*η)]
  · linarith [mul_nonneg loss_nn (Nat.cast_nonneg A.card),
      mul_nonneg (by linarith:0≤144*η) (show 0≤ B from (sum_nonneg (fun k _=>le_max_right ..)).trans budget)]
theorem level_inside (P F:Finset ℕ) (p j:ℕ→ℕ) (z:ℕ→ℝ) (s X Q:ℕ)
    (l:ℝ) (hl:0≤ l) (hz: ∀ b∈ P,0≤ z b) (qp:Nat.Prime (p Q))
    (qm:p Q∈ P) (qe:Q=(p Q)^(j Q))
    (partners: ∀ i∈ F,p i∈ P∧Nat.Prime (p i)∧(p i).Coprime (p Q)∧i=(p i)^(j i)) :
    (F.filter (fun i=>l < hinge 1 (atom z (p i) (j i)+atom z (p Q) (j Q)))).biUnion
      (fun i=>rowSites (Q*i) (p i) (p Q) s X)⊆ exactRow P z (p Q) (j Q) s X:=by
  intro k hk
  obtain ⟨i,hi,hit⟩:=mem_biUnion.mp hk
  obtain ⟨hi,gt⟩:=mem_filter.mp hi
  obtain ⟨im,ip,cop,ie⟩:=partners i hi
  have ai:atom z (p i) (j i)≤ clipped P z i:=by
    have h:=single_le_sum (f:=fun b=>min 1 (z b * i.factorization b))
      (fun b hb=>le_min (by norm_num) (mul_nonneg (hz b hb) (Nat.cast_nonneg _))) im
    have ex:i.factorization (p i)=j i:=by
      calc
        _=((p i)^(j i)).factorization (p i):=congrArg (fun m:ℕ=>m.factorization (p i)) ie
        _=_:=by rw [ip.factorization_pow,Finsupp.single_eq_same]
    simpa only [atom,clipped,ex] using h
  have heavy:1 < atom z (p Q) (j Q) + clipped P z i:=by
    unfold hinge at gt
    rcases lt_max_iff.mp gt with h | h
    · linarith
    · linarith
  have sub:=saturated_hits P z hz (p Q) (j Q) s X i qp qm (ie ▸ pow_pos ip.pos _)
    (by rw [ie]; exact cop.symm.pow_right _) heavy
  apply sub
  obtain ⟨hk,div,_,exactQ⟩:=mem_filter.mp hit
  exact mem_filter.mpr ⟨hk,by simpa only [←qe] using div,by simpa only [←qe] using exactQ⟩
theorem source_hit (k X p q:ℕ) (hk:k < X)
    (hp:p∈(k+1).primeFactors) (hq:q∈(k+1).primeFactors) (ne:p ≠ q) :
    let i:=P22.full (k+1) p
    let Q:=P22.full (k+1) q
    i.minFac=p∧Q.minFac=q∧i.factorization p=(k+1).factorization p ∧
      Q.factorization q=(k+1).factorization q∧k∈ rowSites (Q*i) p q 0 X:=by
  let n:=k+1
  have hn:n ≠ 0:=by dsimp [n]; omega
  have atom_data (b) (hb:b∈ n.primeFactors) :
      (P22.full n b).minFac=b ∧
      (P22.full n b).factorization b=n.factorization b ∧
      P22.full n b∣ n∧ ¬P22.full n b * b∣ n:=by
    obtain ⟨bp,div,_⟩:=Nat.mem_primeFactors.mp hb
    have pos:=(bp.dvd_iff_one_le_factorization hn).mp div
    exact ⟨bp.pow_minFac (by omega),by simp [P22.full,bp.factorization_pow],
      (bp.pow_dvd_iff_le_factorization hn).mpr le_rfl,
      by simpa [P22.full,←pow_succ] using Nat.pow_succ_factorization_not_dvd hn bp⟩
  obtain ⟨ip,ie,idvd,iex⟩:=atom_data p hp
  obtain ⟨qp,qe,qdvd,qex⟩:=atom_data q hq
  let i:=P22.full n p
  let Q:=P22.full n q
  have cop:Q.Coprime i:=Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hq)
    (Nat.prime_of_mem_primeFactors hp) ne.symm
  have exi:i*p∣(Q*i)*p:=by exact mul_dvd_mul_right (dvd_mul_left i Q) p
  have exq:Q*q∣(Q*i)*q:=by exact mul_dvd_mul_right (dvd_mul_right Q i) q
  refine ⟨ip,qp,ie,qe,mem_filter.mpr ⟨mem_range.mpr hk,?_⟩⟩
  simpa only [Nat.zero_add] using (show exactHit (Q*i) p q n from
    ⟨cop.mul_dvd_of_dvd_of_dvd qdvd idvd,fun h=>iex (dvd_trans exi h),fun h=>qex (dvd_trans exq h)⟩)
theorem retained_witness (P:Finset ℕ) (F:ℕ→Finset ℕ) (z:ℕ→ℝ)
    (X k:ℕ) (hk:k < X) (ε:ℝ) (he:0≤ε)
    (pay:2+2*ε < clipped P z (k+1) →
      ∃ p∈(k+1).primeFactors, ∃ q∈(k+1).primeFactors,p ≠ q ∧
        P22.full (k+1) p∈ F (P22.full (k+1) q) ∧
        clipped P z (k+1)-2-ε≤ P22.atomPrice z (k+1) p +
          P22.atomPrice z (k+1) q - 1) :
    hinge 2 (clipped P z (k+1))≤2*ε ∨
    ∃ Q < X+1, ∃ i∈ F Q,k∈ rowSites (Q*i) i.minFac Q.minFac 0 X ∧
      hinge 2 (clipped P z (k+1))≤2*ε +
        hinge ε (hinge 1 (atom z i.minFac (i.factorization i.minFac) +
          atom z Q.minFac (Q.factorization Q.minFac))):=by
  by_cases hi:2+2*ε < clipped P z (k+1)
  swap
  · left; apply max_le <;> linarith
  obtain ⟨p,hp,q,hq,ne,hm,paid⟩:=pay hi
  let n:=k+1
  let Q:=P22.full n q
  let i:=P22.full n p
  obtain ⟨ib,qb,ie,qe,hit⟩:=source_hit k X p q hk hp hq ne
  change i.minFac=p at ib
  change Q.minFac=q at qb
  have div:Q∣ n:=((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization
    (by dsimp [n]; omega:n ≠ 0)).mpr le_rfl
  have le:=Nat.le_of_dvd (by dsimp [n]; omega:0 < n) div
  refine Or.inr ⟨Q,by dsimp [n] at le; omega,i,hm,?_,?_⟩
  · simpa only [ib,qb] using hit
  · rw [ib,qb,ie,qe]
    change clipped P z (k+1)-2-ε≤ atom z p ((k+1).factorization p) +
      atom z q ((k+1).factorization q) - 1 at paid
    unfold hinge
    grind
theorem regular_geometry (P F:Finset ℕ) (p j:ℕ→ℕ) (z:ℕ→ℝ)
    (s X Q:ℕ) (l η:ℝ) (hl:0≤ l) (hη:0≤η) (hz: ∀ b∈ P,0≤ z b)
    (qp:Nat.Prime (p Q)) (qm:p Q∈ P) (qe:Q=(p Q)^(j Q))
    (partners: ∀ i∈ F,p i∈ P∧Nat.Prime (p i)∧(p i).Coprime (p Q)∧i=(p i)^(j i))
    (fit: ∀ i∈ F,Q*i*i≤ X∧64≤ i∧1≤η*i)
    (ne:F.Nonempty) (sparse:((exactRow P z (p Q) (j Q) s X).card:ℝ)≤η*((X:ℝ)/Q)) :
    0 < Q∧ ∃ U:ℝ,U^2≤(X:ℝ)/Q∧U≤η*((X:ℝ)/Q) ∧
      (∀ i∈ F,(i:ℝ)≤ U∧(1:ℝ)/i≤1/64) ∧
      (((F.filter (fun i=>l < hinge 1 (atom z (p i) (j i)+atom z (p Q) (j Q)))).biUnion
        (fun i=>rowSites (Q*i) (p i) (p Q) s X)).card:ℝ)≤η*((X:ℝ)/Q):=by
  have pos:0 < Q:=qe ▸ pow_pos qp.pos _
  let H:=(X:ℝ)/Q
  have hn:0≤ H:=by dsimp [H]; positivity
  have sq:=Real.sq_sqrt hn
  have sizes (i) (hi:i∈ F):(i:ℝ)≤ Real.sqrt H:=by
    have fit':(Q:ℝ)*i*i≤ X:=by exact_mod_cast (fit i hi).1
    have h:(i:ℝ)^2≤ H:=(le_div_iff₀ (by exact_mod_cast pos:(0:ℝ)<Q)).mpr (by linarith only [fit'])
    exact (Real.le_sqrt (Nat.cast_nonneg _) hn).mpr h
  obtain ⟨i,hi⟩:=ne
  have h1:=(fit i hi).2.2.trans (mul_le_mul_of_nonneg_left (sizes i hi) hη)
  have h2:=mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg H)
  refine ⟨pos,Real.sqrt H,sq.le,by nlinarith only [h2,congrArg (fun x=>η*x) sq],?_,?_⟩
  · intro a ha
    exact ⟨sizes a ha,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (fit a ha).2.1)⟩
  · exact (Nat.cast_le.mpr (card_le_card (level_inside P F p j z s X Q l hl hz qp qm qe partners))).trans sparse
theorem regular_clipped_transfer (P A:Finset ℕ) (F:ℕ→Finset ℕ) (z:ℕ→ℝ) (s X:ℕ)
    (ε η B:ℝ) (he:0≤ε) (hη:0≤η) (small:η < 1/512)
    (hp: ∀ p∈ P,Nat.Prime p) (hz: ∀ p∈ P,0≤ z p) (sub:A⊆ range X)
    (pairs: ∀ Q < X+1, ∀ i∈ F Q,i < Q∧i.minFac∈ P∧Q.minFac∈ P ∧
      i.minFac.Coprime Q.minFac∧i=i.minFac^(i.factorization i.minFac) ∧
      Q=Q.minFac^(Q.factorization Q.minFac))
    (fit: ∀ Q < X+1, ∀ i∈ F Q,Q*i*i≤ X∧64≤ i∧1≤η*i)
    (thin: ∀ Q < X+1,(F Q).Nonempty →
      ((exactRow P z Q.minFac (Q.factorization Q.minFac) s X).card:ℝ)≤η*((X:ℝ)/Q))
    (pay: ∀ k∈ A,2+2*ε < clipped P z (k+1) →
      ∃ p∈(k+1).primeFactors, ∃ q∈(k+1).primeFactors,p ≠ q ∧
        P22.full (k+1) p∈ F (P22.full (k+1) q) ∧
        clipped P z (k+1)-2-ε≤ P22.atomPrice z (k+1) p +
          P22.atomPrice z (k+1) q - 1)
    (budget: ∑ k∈ A,hinge 2 (clipped P z (k+1))≤ B) :
    ∑ k∈ A,hinge 2 (clipped P z (k+1))≤ block (fun n=>hinge 1 (clipped P z n)) s X +
      (2*ε*A.card + 144*η*B):=by
  have h:=assemble P A F Nat.minFac (fun i=>i.factorization i.minFac) z
    s X (X+1) ε η (2*ε) B he hη small hz sub
    (fun Q hQ i hi=>by
      obtain ⟨lt,im,qm,cop,ie,qe⟩:=pairs Q hQ i hi
      exact ⟨lt,im,qm,hp _ im,hp _ qm,cop,ie,qe⟩)
    (fun Q hQ ne=>by
      obtain ⟨i,hi⟩:=ne
      obtain ⟨_,_,qm,_,_,qe⟩:=pairs Q hQ i hi
      apply regular_geometry P (F Q) Nat.minFac (fun i=>i.factorization i.minFac) z
        s X Q ε η he hη hz (hp _ qm) qm qe _ (fit Q hQ) ⟨i,hi⟩ (thin Q hQ ⟨i,hi⟩)
      intro a ha
      obtain ⟨_,am,_,cop,ae,_⟩:=pairs Q hQ a ha
      exact ⟨am,hp _ am,cop,ae⟩)
    (fun k hk=>retained_witness P F z X k (mem_range.mp (sub hk)) ε he (pay k hk))
    budget (by linarith)
  simpa only [hinge,add_assoc] using h
end P74.P64
end
section
namespace P74.P65
open Finset P10 P22 P2 P21 P75
def exponent (i:ℕ):=i.factorization i.minFac
noncomputable def pivots (P:Finset ℕ) (z:ℕ→ℝ) (X:ℕ) (ε:ℝ) :=
  (range (X+1)).filter fun Q=>Q.minFac∈ P∧Q=Q.minFac^(exponent Q) ∧
    ε≤ z Q.minFac * exponent Q
noncomputable def denseRows (P:Finset ℕ) (z:ℕ→ℝ) (s X:ℕ) (ε η:ℝ) :=
  (pivots P z X ε).filter fun Q =>
    η*((X:ℝ)/Q) < (exactRow P z Q.minFac (exponent Q) s X).card
noncomputable def longRows (P:Finset ℕ) (z:ℕ→ℝ) (X:ℕ) (ε:ℝ) :=
  (pivots P z X ε).filter fun Q=>8≤ Nat.sqrt (X/Q)
noncomputable def partners (P:Finset ℕ) (z:ℕ→ℝ) (s X:ℕ) (ε η:ℝ) (Q:ℕ) :=
  (range Q).filter fun i=>i∈ pivots P z X ε∧Q∈ pivots P z X ε ∧
    Q ∉ denseRows P z s X ε η∧i.minFac.Coprime Q.minFac∧Q*i*i≤ X∧64≤ i∧1≤η*i
noncomputable def denseLabels (R G A:Finset ℕ):=by
  classical
  exact A.filter fun k=> ∃ Q∈ R, ∃ g∈ G,Q∣ k+1∧g∣ k+1∧Q.Coprime g
noncomputable def largeLabels (P R G A:Finset ℕ) (z:ℕ→ℝ) (X:ℕ):Finset ℕ:=by
  classical
  exact A.filter fun k=>2 < clipped P z (k+1)∧ ∃ Q∈ R, ∃ g∈ G, ∃ r j e:ℕ,
    Nat.Prime r∧g=r^j∧X < Q*g*g∧k+1=Q*g*e∧ ¬Q*Q.minFac∣ k+1
private theorem pivot_of_full (P:Finset ℕ) (z:ℕ→ℝ) {n X p:ℕ} {ε:ℝ}
    (hn:n≤ X) (hp:p∈ P ∩ n.primeFactors) (heavy:ε < atomPrice z n p) :
    let i:=full n p
    i∈ pivots P z X ε∧i.minFac=p∧exponent i=n.factorization p:=by
  obtain ⟨pin,fact⟩:=mem_inter.mp hp
  obtain ⟨prime,div,nz⟩:=Nat.mem_primeFactors.mp fact
  have exp1:=(prime.dvd_iff_one_le_factorization nz).mp div
  have base:(full n p).minFac=p:=prime.pow_minFac (by omega)
  have index:exponent (full n p)=n.factorization p:=by
    unfold exponent
    rw [base]
    simp [full,prime.factorization_pow]
  have fit:=Nat.le_of_dvd (Nat.pos_of_ne_zero nz) ((prime.pow_dvd_iff_le_factorization nz).mpr le_rfl)
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (fit.trans hn)),?_⟩,base,index⟩
  rw [base,index]
  exact ⟨pin,rfl,heavy.le.trans (min_le_right ..)⟩
theorem select_source (P A:Finset ℕ) (z:ℕ→ℝ) (s X k J:ℕ) (ε η:ℝ)
    (T:ℕ→ℝ) (complex:ℕ→Prop) (regular: ∀ h,h∣ k+1→complex h)
    (hk:k < X) (ha:k∈ A) (hz: ∀ p∈ P,0≤ z p)
    (hJ:0 < J) (hε:0≤ε) (small:ε≤1) (budget:5≤ J*ε) (start:T 0≤1)
    (finish:reciprocal (witnesses P z X complex) < T J)
    (good: ∀ i < J,k ∉ bad X (witnesses P z X complex) (Icc 1 X) (T i) (T (i+1)))
    (scale: ∀ i∈ pivots P z X ε,64≤ i∧1≤η*i)
    (excess:2+2*ε < clipped P z (k+1)) :
    let G:=corePool (witnesses P z X complex) X (T J)
    k∈ denseLabels (denseRows P z s X ε η) G A ∨
    k∈ largeLabels P (longRows P z X ε) G A z X ∨
    ∃ p∈(k+1).primeFactors, ∃ q∈(k+1).primeFactors,p ≠ q ∧
      full (k+1) p∈ partners P z s X ε η (full (k+1) q) ∧
      clipped P z (k+1)-2-ε≤ atomPrice z (k+1) p + atomPrice z (k+1) q - 1:=by
  classical
  obtain ⟨q,qm,g,gm,div,cop,qh,qex,p,pm,ne,lt,ph,pay,alt⟩ :=
    source_alternative P z X k J ε T complex regular hk hz hJ hε small budget start finish good excess
  let n:=k+1
  let Q:=full n q
  let i:=full n p
  obtain ⟨qm',qb,qe⟩:=pivot_of_full P z (n:=n) (by dsimp [n]; omega:n≤ X) qm qh
  obtain ⟨im,ib,ie⟩:=pivot_of_full P z (n:=n) (by dsimp [n]; omega:n≤ X) pm ph
  by_cases dense:Q∈ denseRows P z s X ε η
  · exact Or.inl (mem_filter.mpr ⟨ha,Q,dense,g,gm,dvd_trans (dvd_mul_right ..) div,
      dvd_trans (dvd_mul_left ..) div,cop⟩)
  rcases alt with fit | ⟨eq,large⟩
  · right; right
    refine ⟨p,(mem_inter.mp pm).2,q,(mem_inter.mp qm).2,ne,mem_filter.mpr
      ⟨mem_range.mpr lt,im,qm',dense,?_,fit,scale _ im⟩,pay⟩
    rw [ib,qb]
    exact (Nat.prime_of_mem_primeFactors (mem_inter.mp pm).2).coprime_iff_not_dvd.mpr
      (fun h=>ne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors (mem_inter.mp pm).2)
        (Nat.prime_of_mem_primeFactors (mem_inter.mp qm).2)).mp h))
  · right; left
    have qpos:0 < Q:=pow_pos (Nat.prime_of_mem_primeFactors (mem_inter.mp qm).2).pos _
    have bound:=Nat.le_of_dvd (Nat.succ_pos k) div
    have lim:64≤ X/Q:=(Nat.le_div_iff_mul_le qpos).mpr (by
      have low:64≤ g:=eq ▸ (scale _ im).1
      calc
        64*Q≤ g*Q:=Nat.mul_le_mul_right Q low
        _=Q*g:=Nat.mul_comm ..
        _≤ X:=bound.trans (by omega))
    have long:Q∈ longRows P z X ε:=mem_filter.mpr ⟨qm',Nat.le_sqrt.mpr lim⟩
    obtain ⟨e,repr⟩:=div
    have ex: ¬ Q*Q.minFac∣ n:=by change (full n q).minFac=q at qb; change ¬full n q * (full n q).minFac∣ n; rw [qb]; exact qex
    have pr:=Nat.prime_of_mem_primeFactors (mem_inter.mp pm).2
    exact mem_filter.mpr ⟨ha,by linarith,Q,long,g,gm,p,n.factorization p,e,pr,eq,large,repr,ex⟩
theorem pivot_scale (P:Finset ℕ) (z:ℕ→ℝ) (s X a D:ℕ) (ε η:ℝ)
    (hp: ∀ p∈ P,Nat.Prime p) (hz: ∀ p∈ P,0≤ z p) (he:ε≤1)
    (amplify:1 < (a:ℝ)*ε) (cut:64≤ D) (length:1≤η*D) (hη:0≤η)
    (sat:(saturated P z s X).card < X/(D^a)) :
    ∀ i∈ pivots P z X ε,64≤ i∧1≤η*i:=by
  intro i hi
  obtain ⟨_,pin,repr,price⟩:=mem_filter.mp hi
  have heavy:=amplify.trans_le (mul_le_mul_of_nonneg_left (le_min he price) (Nat.cast_nonneg a))
  have h:=P12.power_test P z s X i.minFac (exponent i) a (D^a) hz (hp _ pin) pin sat heavy
  rw [←repr] at h
  have le:D≤ i:=le_of_not_gt fun small=>h.not_ge (Nat.pow_le_pow_left small.le _)
  exact ⟨cut.trans le,length.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast le) hη)⟩
theorem rejection_bounds (P G A:Finset ℕ) (z:ℕ→ℝ) (s X K:ℕ) (ε η:ℝ)
    (hp: ∀ p∈ P,Nat.Prime p) (hz: ∀ p∈ P,0≤ z p) (he:0≤ε) (hη:0≤η)
    (sub:A⊆ range X) (comp: ∀ k∈ A,(k+1).divisors.card≤ K) :
    let S:= ∑ k∈ saturated P z s X,price P z (s+k+1)
    ε*η*(denseLabels (denseRows P z s X ε η) G A).card≤ reciprocal G*S ∧
    ε*(largeLabels P (longRows P z X ε) G A z X).card≤16*(K*(1+Real.log X)+1)*reciprocal G*S:=by
  classical
  constructor
  · apply dense_atoms P (denseRows P z s X ε η) G (denseLabels (denseRows P z s X ε η) G A) z Nat.minFac exponent s X ε η he hη hz
    · intro Q h; exact (mem_filter.mp (mem_filter.mp h).1).2.1
    · intro Q h; exact (mem_filter.mp (mem_filter.mp h).1).2.2.1
    · intro Q h; exact (mem_filter.mp (mem_filter.mp h).1).2.2.2
    · intro Q h; exact (mem_filter.mp h).2.le
    · intro k h
      exact ⟨mem_range.mp (sub (mem_filter.mp h).1),(mem_filter.mp h).2⟩
  · apply oversized_atoms P (longRows P z X ε) G (largeLabels P (longRows P z X ε) G A z X) z Nat.minFac exponent s X K ε he hz
    · intro Q h; exact (mem_filter.mp (mem_filter.mp h).1).2.1
    · intro Q h; exact hp _ (mem_filter.mp (mem_filter.mp h).1).2.1
    · intro Q h; exact (mem_filter.mp (mem_filter.mp h).1).2.2.1
    · intro Q h; exact (mem_filter.mp (mem_filter.mp h).1).2.2.2
    · intro Q h; exact (mem_filter.mp h).2
    · intro k h; exact comp k (mem_filter.mp h).1
    · intro k h; exact (mem_filter.mp h).2.1
    · intro k h; exact ⟨mem_range.mp (sub (mem_filter.mp h).1),(mem_filter.mp h).2.2⟩
theorem selected_transfer (P A:Finset ℕ) (z:ℕ→ℝ) (s X J:ℕ) (ε η:ℝ)
    (T:ℕ→ℝ) (complex:ℕ→Prop) (hp: ∀ p∈ P,Nat.Prime p)
    (hz: ∀ p∈ P,0≤ z p) (sub:A⊆ range X)
    (regular: ∀ k∈ A, ∀ h,h∣ k+1→complex h)
    (hJ:0 < J) (he:0≤ε) (small:ε≤1) (hη:0≤η) (tiny:η < 1/512)
    (room:5≤ J*ε) (start:T 0≤1) (finish:reciprocal (witnesses P z X complex) < T J)
    (good: ∀ k∈ A, ∀ i < J,k ∉ bad X (witnesses P z X complex) (Icc 1 X) (T i) (T (i+1)))
    (scale: ∀ i∈ pivots P z X ε,64≤ i∧1≤η*i) :
    let G:=corePool (witnesses P z X complex) X (T J)
    let D:=denseLabels (denseRows P z s X ε η) G A
    let O:=largeLabels P (longRows P z X ε) G A z X
    ∑ k∈ A,hinge 2 (price P z (k+1)) ≤
      P0.block (fun n=>hinge 1 (price P z n)) s X +
      (2*ε+144*η*(1+ε))*A.card + (1+ε)*(D.card+O.card):=by
  classical
  dsimp only
  let G:=corePool (witnesses P z X complex) X (T J)
  let D:=denseLabels (denseRows P z s X ε η) G A
  let O:=largeLabels P (longRows P z X ε) G A z X
  let R:=A \ (D ∪ O)
  let F:=partners P z s X ε η
  let H:=fun k=>hinge 2 (clipped P z (k+1))
  have cap (k) (hk:k∈ A):H k≤1+ε:=by
    have h:=source_price_bound P z X k J ε T complex (regular k hk) (mem_range.mp (sub hk))
      hz hJ he small room start finish (good k hk)
    apply max_le <;> linarith
  have rs:R⊆ A:=sdiff_subset
  have rsize:(R.card:ℝ)≤ A.card:=by exact_mod_cast card_le_card rs
  have bound: ∑ k∈ R,H k≤(1+ε)*A.card:=by
    calc
      _≤ ∑ _k∈ R,(1+ε):=sum_le_sum fun k hk=>cap k (rs hk)
      _=(1+ε)*R.card:=by simp [add_mul,mul_comm]
      _≤_:=mul_le_mul_of_nonneg_left rsize (by linarith)
  have trans:=P64.regular_clipped_transfer P R F z s X ε η _ he hη tiny hp hz
    (rs.trans sub) (by
      intro Q _ i hi
      obtain ⟨lt,im,qm,_,cop,_⟩:=mem_filter.mp hi
      obtain ⟨_,ip,ie,_⟩:=mem_filter.mp im
      obtain ⟨_,qp,qe,_⟩:=mem_filter.mp qm
      exact ⟨mem_range.mp lt,ip,qp,cop,ie,qe⟩)
    (by intro Q _ i hi; exact (mem_filter.mp hi).2.2.2.2.2)
    (by
      intro Q _ ne
      obtain ⟨i,hi⟩:=ne
      obtain ⟨_,_,qm,nd,_⟩:=mem_filter.mp hi
      exact le_of_not_gt fun h=>nd (mem_filter.mpr ⟨qm,h⟩))
    (by
      intro k hk excess
      have ha:=rs hk
      rcases select_source P A z s X k J ε η T complex (regular k ha) (mem_range.mp (sub ha))
        ha hz hJ he small room start finish (good k ha) scale excess with d | o | pay
      · exact False.elim ((mem_sdiff.mp hk).2 (mem_union_left O d))
      · exact False.elim ((mem_sdiff.mp hk).2 (mem_union_right D o))
      · exact pay) bound
  have extras: ∑ k∈ A \ R,H k≤(1+ε)*(D.card+O.card):=by
    have ss:A \ R⊆ D ∪ O:=by
      intro k hk
      by_contra miss
      exact (mem_sdiff.mp hk).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,miss⟩)
    have count:=(card_le_card ss).trans (card_union_le ..)
    calc
      _≤ ∑ _k∈ A \ R,(1+ε):=sum_le_sum fun k hk=>cap k (mem_sdiff.mp hk).1
      _=(1+ε)*(A \ R).card:=by simp [add_mul,mul_comm]
      _≤_:=mul_le_mul_of_nonneg_left (by exact_mod_cast count) (by linarith)
  rw [add_assoc]
  apply P11.lift_hinge P A z s X _ hp hz sub
  have split:=sum_sdiff rs (f:=H)
  change ∑ k∈ A,H k≤_
  rw [←split]
  change (∑ k∈ R,H k)≤_ at trans
  change _≤ P0.block (fun n=>hinge 1 (clipped P z n)) s X +
    ((2*ε+144*η*(1+ε))*A.card + (1+ε)*(D.card+O.card))
  linarith only [extras,trans,mul_le_mul_of_nonneg_left rsize (by linarith:0≤2*ε)]
end P74.P65
end
section
namespace P74.P66
open Finset P33 P24 P23 P10 P2
theorem binomial_tilt (A N:ℕ) (u:ℝ) :
    (((A+N).choose N):ℝ)≤ Real.exp ((A+N:ℝ)*Real.exp (-u) + A*u):=by
  let v:=Real.exp (-u)
  have hv:0 < v:=Real.exp_pos _
  have term:v^A * ((A+N).choose N:ℝ)≤(v+1)^(A+N):=by
    rw [add_pow]
    have h:=single_le_sum (s:=range (A+N+1))
      (f:=fun i=>v^i * (1:ℝ)^(A+N-i) * ((A+N).choose i:ℝ))
      (fun i _=>by positivity) (mem_range.mpr (by omega:A < A+N+1))
    rw [Nat.choose_symm_add (a:=A) (b:=N)] at h
    simpa only [one_pow,mul_one] using h
  have bound:=pow_le_pow_left₀ (by positivity:0≤ v+1) (Real.add_one_le_exp v) (A+N)
  rw [←Real.exp_nat_mul] at bound
  rw [Real.exp_add]
  have idn:v^A*Real.exp ((A:ℝ)*u)=1:=by
    rw [show v^A=Real.exp (A*(-u)) by rw [Real.exp_nat_mul],←Real.exp_add]
    simp
  calc
    _=(v^A * ((A+N).choose N:ℝ)) * Real.exp ((A:ℝ)*u):=by
      rw [mul_right_comm,idn,one_mul]
    _≤_:=by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      simpa only [Nat.cast_add] using term.trans bound
theorem complementary_cutoffs (β:ℝ) (hβ:0 < β) (smallβ:β≤1) :
    ∃ C:ℝ,1≤ C∧ ∀ (X:ℕ) (L:ℝ),2≤ X →
      C*(1+Real.log (Real.log X/Real.log 2))≤ L →
      ∀ (P:Finset ℕ) (z:ℕ→ℝ),(∀ p∈ P,z p≤1) →
      ∃ R N K:ℕ,4*(2*(R:ℝ)+reciprocal (primesTo X)+1)≤ K ∧
        (((R+N).choose N):ℝ)≤ Real.exp (β*L) ∧
        (((K+N).choose N):ℝ)≤ Real.exp (β*L) ∧
        ∑ k∈ irregular X R N,price P z (k+1) ≤
          (X*Real.exp (-L)) * ((2/Real.log 2)*Real.exp (-2*L)):=by
  let u:=100/β
  let α:=β/(100*(u+1))
  have up:0 < u:=by dsimp [u]; positivity
  have ap:0 < α:=by dsimp [α]; positivity
  have aid:α*(u+1)=β/100:=by dsimp [α]; field_simp
  have asmall:α≤1:=by nlinarith [mul_nonneg ap.le up.le]
  have scaled:α*u≤β/100:=by linarith
  have uid:u*β=100:=by dsimp [u]; field_simp
  have eu:Real.exp (-u)≤β/100:=by
    rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num:(0:ℝ)<100)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) hβ.le]
  let c:=Real.exp (5/α)-1
  have cp:0≤ c:=sub_nonneg.mpr (Real.one_le_exp (by positivity))
  let C:=10*(1+1/α+c)
  have ci:1≤ C:=by dsimp [C]; linarith [one_div_pos.mpr ap]
  refine ⟨C,ci,?_⟩
  intro X L hx parameter P z hz
  let D:=1+Real.log (Real.log X/Real.log 2)
  change C*D≤ L at parameter
  have l2:(1/2:ℝ)≤ Real.log 2:=by linarith [Real.log_two_gt_d9]
  have l2small:Real.log 2≤1:=by linarith [Real.log_two_lt_d9]
  have lx:Real.log 2≤ Real.log X:=Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have logp:0 < Real.log 2:=by linarith
  have ratio:=(one_le_div logp).mpr lx
  have d1:1≤ D:=by dsimp [D]; linarith [Real.log_nonneg ratio]
  have hl:1≤ L:=(one_le_mul_of_one_le_of_one_le ci d1).trans parameter
  have mass:reciprocal (primesTo X)≤5*D:=by
    have b:=prime_reciprocal X hx
    dsimp [D] at *; linarith [Real.log_nonneg ratio]
  have csmall:c*5≤ C:=by dsimp [C]; linarith [one_div_pos.mpr ap]
  have bigC:5/α≤ C:=by dsimp [C]; linarith [one_div_pos.mpr ap,show 5/α=5*(1/α) by ring]
  have CD:=mul_le_mul_of_nonneg_right bigC (by linarith:0≤ D)
  have smallM:reciprocal (primesTo X)≤α*L:=by
    have h:=(div_le_iff₀ ap).mp (show 5*D/α≤ L by linarith only [CD,parameter,show 5*D/α=5/α*D by ring])
    linarith
  have bigL:1≤α*L:=by
    have h:=(div_le_iff₀ ap).mp (show 5/α≤ L from bigC.trans ((le_mul_of_one_le_right (by linarith) d1).trans parameter))
    linarith
  have cM:c*reciprocal (primesTo X)≤ L:=by
    linarith only [mul_le_mul_of_nonneg_left mass cp,mul_le_mul_of_nonneg_right csmall (by linarith:0≤ D),parameter]
  have size:Real.log X≤ Real.exp L:=by
    rw [←Real.log_le_iff_le_exp (by linarith:0 < Real.log X)]
    have v:Real.log X≤ Real.log X/Real.log 2:=(le_div_iff₀ logp).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left l2small (by linarith:0≤ Real.log X)])
    have h:=Real.log_le_log (by linarith) v
    have dL:=(le_mul_of_one_le_left (by linarith:0≤ D) ci).trans parameter
    dsimp [D] at dL
    linarith
  obtain ⟨R,N,hR,hN,price⟩:=choose_cutoffs P z X L α (by omega) (by linarith) ap hz cM size
  let M:=reciprocal (primesTo X)
  have mp:0≤ M:=sum_nonneg fun _ _=>by positivity
  let K:= ⌈4*(2*(R:ℝ)+M+1)⌉₊
  have ceilK:=Nat.ceil_lt_add_one (show 0≤4*(2*(R:ℝ)+M+1) by positivity)
  change (K:ℝ) < _ at ceilK
  have rsmall:(R:ℝ)≤2*(α*L):=by linarith
  have ksmall:(K:ℝ)≤25*(α*L):=by change M≤α*L at smallM; linarith
  have nsmall:(N:ℝ)≤20*L:=by
    have cost:8*L/Real.log 2≤16*L:=(div_le_iff₀ logp).mpr (by
      nlinarith [mul_le_mul_of_nonneg_left l2 (by linarith:0≤ L)])
    linarith [mul_le_mul_of_nonneg_right asmall (by linarith:0≤ L)]
  have choose (a:ℕ) (ha:(a:ℝ)≤25*(α*L)):(((a+N).choose N):ℝ)≤ Real.exp (β*L):=by
    apply (binomial_tilt a N u).trans (Real.exp_le_exp.mpr ?_)
    have lpos:0≤ L:=by linarith
    have acap:(a:ℝ)+N≤45*L:=by linarith [mul_le_mul_of_nonneg_right asmall lpos]
    have first:=mul_le_mul acap eu (Real.exp_pos _).le (by linarith:0≤45*L)
    have second:=mul_le_mul_of_nonneg_right ha up.le
    nlinarith only [first,second,mul_le_mul_of_nonneg_right scaled lpos,mul_nonneg hβ.le lpos]
  exact ⟨R,N,K,Nat.le_ceil _,choose R (by linarith),choose K ksmall,price⟩
open P22 in
theorem intersection_costs (P inputs:Finset ℕ) (z:ℕ→ℝ) (s X R N K J:ℕ)
    (E m:ℝ) (hE:0 < E) (sub:inputs⊆ range X)
    (hz: ∀ p∈ P,0≤ z p∧z p≤1)
    (cut:4*(2*(R:ℝ)+reciprocal (primesTo X)+1)≤ K)
    (ca:(((R+N).choose N):ℝ)≤ E) (cb:(((K+N).choose N):ℝ)≤ E)
    (sat:((saturated P z s X).card:ℝ)≤ m*E) (scale:Real.log X/Real.log 2≤ E) :
    let H:=witnesses P z X (complexity R N)
    let r:=1/E^8
    let Z:=exceptions H X J r
    (∑ k∈ inputs ∩ Z,price P z (k+1))≤4*J*m/E^3 ∧
      X * reciprocal (corePool H X (r^J))≤4*m*E^(8*J+3) ∧
      (X:ℝ) * reciprocal H≤4*m*E^2:=by
  let H:=witnesses P z X (complexity R N)
  let r:=1/E^8
  have hr:0 < r:=by dsimp [r]; positivity
  obtain ⟨core,exc⟩:=actual_families P z s X R N K J r hr (fun p hp=>(hz p hp).1) cut
  let A:ℝ:=(R+N).choose N
  let B:ℝ:=(K+N).choose N
  let S:ℝ:=(saturated P z s X).card
  let Z:=exceptions H X J r
  have nnA:0≤ A:=Nat.cast_nonneg _
  have nnB:0≤ B:=Nat.cast_nonneg _
  have nnS:0≤ S:=Nat.cast_nonneg _
  have mpos:0≤ m:=nonneg_of_mul_nonneg_left (nnS.trans sat) hE
  change (Z.card:ℝ)≤4*J*A^2*r*B*S at exc
  change X*r^J*reciprocal (corePool H X (r^J))≤4*A*B*S at core
  change _≤_∧_≤_∧_≤_
  constructor
  · have pc:=exception_price P (inputs ∩ Z) z X (Subset.trans inter_subset_left sub) (fun p hp=>(hz p hp).2)
    have ccard:((inputs ∩ Z).card:ℝ)≤ Z.card:=by exact_mod_cast card_le_card (inter_subset_right (s₁:=inputs) (s₂:=Z))
    have ez:(Z.card:ℝ)≤4*J*E^2*r*E*(m*E):=by
      apply exc.trans
      gcongr
    apply pc.trans
    calc
      _≤(4*J*E^2*r*E*(m*E))*E:=mul_le_mul_of_nonneg_right (ccard.trans ez) hE.le |>.trans'
          (mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg _))
      _=_:=by dsimp [r]; field_simp
  · constructor
    · have est:X*r^J*reciprocal (corePool H X (r^J))≤4*E*E*(m*E):=by
        apply core.trans
        gcongr
      have powpos:0 < E^(8*J):=by positivity
      have cancel:r^J * E^(8*J)=1:=by
        simp [r,one_div,pow_mul,ne_of_gt hE]
      change X * reciprocal (corePool H X (r^J))≤_
      rw [pow_add]
      calc
        _=(X*r^J*reciprocal (corePool H X (r^J)))*E^(8*J):=by
          calc
            _=X*reciprocal (corePool H X (r^J))*(r^J*E^(8*J)):=by rw [cancel,mul_one]
            _=_:=by ring
        _≤_:=(mul_le_mul_of_nonneg_right est powpos.le).trans_eq (by ring)
    · have h:=witness_mass_bound P z s X R N K (fun p hp=>(hz p hp).1) cut
      change X/4*reciprocal H≤ S*B at h
      have rhs:=mul_le_mul sat cb nnB (mul_nonneg mpos hE.le)
      linarith only [h.trans rhs]
end P74.P66
end
section
namespace P74.P67
open Finset P75 P10 P22 P65 P33
open P66 P2 P23 P0
theorem finite_comparison (P A:Finset ℕ) (z:ℕ→ℝ) (s X R N K J a D:ℕ)
    (ε η E m tail:ℝ) (hp: ∀ p∈ P,Nat.Prime p) (hz: ∀ p∈ P,0≤ z p∧z p≤1)
    (hx:0 < X) (sub:A⊆ range X) (size:(A.card:ℝ)≤ m)
    (he:0 < ε) (small:ε≤1) (hη:0 < η) (tiny:η < 1/512) (hE:0 < E)
    (hJ:0 < J) (room:5≤ J*ε)
    (cut:4*(2*(R:ℝ)+reciprocal (primesTo X)+1)≤ K)
    (ca:(((R+N).choose N):ℝ)≤ E) (cb:(((K+N).choose N):ℝ)≤ E)
    (sat:((saturated P z s X).card:ℝ)≤ m*E)
    (price_cap: ∑ k∈ saturated P z s X,price P z (s+k+1)≤ m*E)
    (log_cap:Real.log X/Real.log 2≤ E)
    (tail_price: ∑ k∈ irregular X R N,price P z (k+1)≤ tail)
    (mass:4*m*E^2 < X*(1/E^8)^J)
    (amplify:1 < (a:ℝ)*ε) (min_size:64≤ D) (length:1≤η*D)
    (sat_power:(saturated P z s X).card < X/(D^a)) :
    let penalty:=block (fun n=>hinge 1 (price P z n)) s X
    let γ:=4*m*E^(8*J+3)/X
    ∑ k∈ A,hinge 2 (price P z (k+1))≤ penalty + (2*ε+144*η*(1+ε))*m +
      (1+ε)*(γ*(m*E)/(ε*η) + 16*(E*(1+Real.log X)+1)*γ*(m*E)/ε) + tail + 4*J*m/E^3:=by
  classical
  let H:=witnesses P z X (complexity R N)
  let r:=1/E^8
  let G:=corePool H X (r^J)
  let Z:=exceptions H X J r
  let I:=irregular X R N
  let B:=A \ (I ∪ Z)
  let Dens:=denseLabels (denseRows P z s X ε η) G B
  let Big:=largeLabels P (longRows P z X ε) G B z X
  let S:= ∑ k∈ saturated P z s X,price P z (s+k+1)
  let γ:=4*m*E^(8*J+3)/X
  let w:=fun k=>price P z (k+1)
  let f:=fun k=>hinge 2 (w k)
  have hX:(0:ℝ) < X:=by exact_mod_cast hx
  have zm:=fun p h=>(hz p h).1
  have pw (n):0≤ price P z n:=sum_nonneg fun p hp=>mul_nonneg (zm p hp) (Nat.cast_nonneg _)
  have mm:=(Nat.cast_nonneg A.card (α:=ℝ)).trans size
  have bs:B⊆ A:=sdiff_subset
  have bsz:(B.card:ℝ)≤ m:=(Nat.cast_le.mpr (card_le_card bs)).trans size
  have reg (k) (hk:k∈ B):complexity R N (k+1):=by
    by_contra miss
    exact (mem_sdiff.mp hk).2 (mem_union_left Z (mem_filter.mpr ⟨sub (bs hk),miss⟩))
  have clean (k) (hk:k∈ B):k ∉ Z:=fun hm=>(mem_sdiff.mp hk).2 (mem_union_right I hm)
  obtain ⟨exc,core,witness⟩:=intersection_costs P A z s X R N K J E m hE sub hz cut ca cb sat log_cap
  change ∑ k∈ A ∩ Z,w k≤4*J*m/E^3 at exc
  change X*reciprocal G≤_ at core
  have core_le:reciprocal G≤γ:=(le_div_iff₀ hX).mpr (by linarith only [core])
  have low:reciprocal H < r^J:=lt_of_mul_lt_mul_left (witness.trans_lt mass) hX.le
  have scales:=pivot_scale P z s X a D ε η hp zm small amplify min_size length hη.le sat_power
  have useB:=selected_transfer P B z s X J ε η (fun j=>r^j) (complexity R N) hp zm
    (bs.trans sub) (fun k hk _ div=>hereditary (reg k hk) div (by omega)) hJ he.le small hη.le tiny
    room (by simp) low (fun k hk=>outside_steps (clean k hk)) scales
  change ∑ k∈ B,f k≤_ + _ * B.card + (1+ε)*(Dens.card+Big.card) at useB
  obtain ⟨d,o⟩:=rejection_bounds P G B z s X ((R+N).choose N) ε η hp zm he.le hη.le
    (bs.trans sub) (fun k hk=>divisor_count (reg k hk))
  change ε*η*Dens.card≤ reciprocal G*S at d
  change ε*Big.card≤16*((((R+N).choose N):ℝ)*(1+Real.log X)+1)*reciprocal G*S at o
  have sn:0≤ S:=sum_nonneg fun k _=>pw _
  have gn:0≤ reciprocal G:=sum_nonneg fun k _=>by positivity
  have logn:0≤ Real.log X:=Real.log_nonneg (by exact_mod_cast hx)
  have d':(Dens.card:ℝ)≤γ*(m*E)/(ε*η):=(le_div_iff₀ (mul_pos he hη)).mpr (by
    rw [mul_comm]
    exact d.trans (mul_le_mul core_le price_cap sn (gn.trans core_le)))
  have o':(Big.card:ℝ)≤16*(E*(1+Real.log X)+1)*γ*(m*E)/ε:=(le_div_iff₀ he).mpr (by
    rw [mul_comm]
    apply o.trans
    gcongr)
  have removed: ∑ k∈ A \ B,f k≤ tail + 4*J*m/E^3:=by
    have ss:A \ B⊆ I ∪ (A ∩ Z):=by
      intro k hk
      obtain ⟨ha,nb⟩:=mem_sdiff.mp hk
      by_cases hi:k∈ I
      · exact mem_union_left _ hi
      · apply mem_union_right
        exact mem_inter.mpr ⟨ha,by_contra fun nz=>nb (mem_sdiff.mpr ⟨ha,fun h=>(mem_union.mp h).elim hi nz⟩)⟩
    calc
      _≤ ∑ k∈ A \ B,w k:=sum_le_sum fun k _=>max_le (by dsimp [w]; linarith) (pw _)
      _≤ ∑ k∈ I ∪ (A ∩ Z),w k:=sum_le_sum_of_subset_of_nonneg ss (fun k _ _=>pw _)
      _≤(∑ k∈ I,w k) + ∑ k∈ A ∩ Z,w k:=by
        have ident:=sum_union_inter (s₁:=I) (s₂:=A ∩ Z) (f:=w)
        linarith only [ident,sum_nonneg (s:=I ∩ (A ∩ Z)) (fun k _=>pw (k+1))]
      _≤_:=add_le_add tail_price exc
  have selected:=add_le_add (mul_le_mul_of_nonneg_left bsz (by positivity:0≤2*ε+144*η*(1+ε)))
    (mul_le_mul_of_nonneg_left (add_le_add d' o') (by linarith:0≤1+ε))
  have split:=sum_sdiff bs (f:=f)
  dsimp only
  change ∑ k∈ A,f k≤_ + _ + (1+ε)*(γ*(m*E)/(ε*η) + 16*(E*(1+Real.log X)+1)*γ*(m*E)/ε) + _ + _
  linarith only [split,removed,useB,selected]
set_option maxHeartbeats 850000 in
theorem normalized_comparison (P A:Finset ℕ) (z:ℕ→ℝ) (s X R N K J a D:ℕ)
    (ε η E m tail:ℝ) (hp: ∀ p∈ P,Nat.Prime p) (hz: ∀ p∈ P,0≤ z p∧z p≤1)
    (sub:A⊆ range X) (size:(A.card:ℝ)≤ m) (hm:1≤ m)
    (he:0 < ε) (small:ε≤1) (hη:0 < η) (tiny:η < 1/512) (one:1≤ E)
    (hJ:0 < J) (room:5≤ J*ε)
    (cut:4*(2*(R:ℝ)+reciprocal (primesTo X)+1)≤ K)
    (ca:(((R+N).choose N):ℝ)≤ E) (cb:(((K+N).choose N):ℝ)≤ E)
    (sat:((saturated P z s X).card:ℝ)≤ m*E)
    (price_cap: ∑ k∈ saturated P z s X,price P z (s+k+1)≤ m*E)
    (log_cap:Real.log X/Real.log 2≤ E)
    (tail_price: ∑ k∈ irregular X R N,price P z (k+1)≤ tail)
    (spread:4*m*E^(8*J+12)≤ X) (amplify:1 < (a:ℝ)*ε)
    (min_size:64≤ D) (length:1≤η*D) (power_cap:(D^a:ℕ)≤ E)
    (epsilon_cap:1≤ε*E) (eta_cap:1≤η*E) :
    ∑ k∈ A,hinge 2 (price P z (k+1))≤ block (fun n=>hinge 1 (price P z n)) s X +
      (2*ε+144*η*(1+ε)+(100+4*J)/E)*m + tail:=by
  have mp:0 < m:=by linarith
  have ep:0 < E:=by linarith
  have xp:(0:ℝ) < X:=lt_of_lt_of_le (by positivity) spread
  have hx:0 < X:=by exact_mod_cast xp
  have sep (i:ℕ) (hi:i≤8*J+12):4*m*E^i≤ X :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one hi) (by positivity)).trans spread
  have r_eq:(1/E^8)^J=1/E^(8*J):=by simp [pow_mul]
  have mass:4*m*E^2 < X*(1/E^8)^J:=by
    rw [r_eq,mul_one_div,lt_div_iff₀ (by positivity)]
    have ltE:1 < E:=by
      by_contra! h; nlinarith [mul_le_mul_of_nonneg_left h hη.le]
    have inc:=pow_lt_pow_right₀ ltE (show 8*J+2 < 8*J+12 by omega)
    have h:=mul_lt_mul_of_pos_left inc (by positivity:0 < 4*m)
    simpa only [pow_add,mul_assoc,mul_comm,mul_left_comm] using h.trans_le spread
  have satpow:(saturated P z s X).card < X/(D^a):=by
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le (pow_pos (by omega:0 < D) _)).mpr
    have cap1:((saturated P z s X).card:ℝ)+1≤2*m*E:=by nlinarith [mul_le_mul hm one (by norm_num) mp.le]
    have h:=mul_le_mul cap1 power_cap (Nat.cast_nonneg _) (by positivity)
    exact_mod_cast h.trans (le_trans (by nlinarith only [sq_nonneg E,mul_nonneg mp.le (sq_nonneg E)] :
      2*m*E*E≤4*m*E^2) (sep 2 (by omega)))
  have h:=finite_comparison P A z s X R N K J a D ε η E m tail hp hz hx sub size he small hη tiny
    ep hJ room cut ca cb sat price_cap log_cap tail_price mass amplify min_size length satpow
  let γ:=4*m*E^(8*J+3)/X
  have g:γ≤1/E^9:=by
    apply (div_le_div_iff₀ xp (pow_pos ep 9)).mpr
    simpa only [one_mul,show 8*J+12=8*J+3+9 by omega,pow_add,mul_assoc] using spread
  have gnn:0≤γ:=by dsimp [γ]; positivity
  have lp:Real.log X≤ E:=by
    have l2:=Real.log_pos (by norm_num:(1:ℝ)<2)
    have b:=(div_le_iff₀ l2).mp log_cap
    exact b.trans (by nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)) ep.le])
  have c:16*(E*(1+Real.log X)+1)≤48*E^2:=by
    nlinarith [mul_le_mul_of_nonneg_left lp ep.le,sq_nonneg (E-1)]
  have invε:1/ε≤ E:=(div_le_iff₀ he).mpr (by linarith only [epsilon_cap])
  have invη:1/η≤ E:=(div_le_iff₀ hη).mpr (by linarith only [eta_cap])
  have p9:=pow_pos ep 9
  have d:γ*(m*E)/(ε*η)≤ m/E:=by
    calc
      _=γ*(m*E)*(1/ε)*(1/η):=by field_simp
      _≤(1/E^9)*(m*E)*E*E:=by gcongr
      _≤_:=by
        field_simp
        exact one_le_pow₀ one
  have o:16*(E*(1+Real.log X)+1)*γ*(m*E)/ε≤48*m/E:=by
    calc
      _=16*(E*(1+Real.log X)+1)*γ*(m*E)*(1/ε):=by ring
      _≤48*E^2*(1/E^9)*(m*E)*E:=by gcongr
      _≤_:=by
        field_simp
        exact one_le_pow₀ one
  have jcost:4*J*m/E^3≤4*J*m/E:=by
    apply div_le_div_of_nonneg_left (by positivity) ep
    simpa using pow_le_pow_right₀ one (by decide:1≤3)
  have total:=mul_le_mul_of_nonneg_left (add_le_add d o) (by linarith:0≤1+ε)
  have c2:=mul_le_mul_of_nonneg_right (by linarith:1+ε≤2) (by positivity:0≤ m/E+48*m/E)
  dsimp only at h
  change _≤_ + _ + (1+ε)*(γ*(m*E)/(ε*η)+16*(E*(1+Real.log X)+1)*γ*(m*E)/ε) + _ + _ at h
  have nn:0≤ m/E:=by positivity
  simp only [div_eq_mul_inv] at h total c2 jcost nn ⊢
  linarith only [h,total,c2,jcost,nn]
end P74.P67
end
section
namespace P74.P68
open Finset P75 P10 P33 P66 P67 P0
set_option maxHeartbeats 800000 in
theorem objective (ε:ℝ) (he:0 < ε) (small:ε≤1) :
    ∃ C L₀:ℝ, ∀ (P A:Finset ℕ) (z y:ℕ→ℝ) (s X:ℕ) (L:ℝ),
    2≤ X→A.Nonempty→A⊆ range X→(A.card:ℝ)=X*Real.exp (-L) →
    C*(1+Real.log (Real.log X/Real.log 2))≤ L→L₀≤ L →
    (∀ p∈ P,Nat.Prime p)→(∀ p∈ P,0≤ z p∧z p≤1) →
    (∀ k < X,0≤ y k∧y k≤1) →
    (∀ p∈ P,(∑ k∈ A,((k+1).factorization p:ℝ)) ≤
      ∑ k∈ range X,y k*(s+k+1).factorization p) →
    (∑ k∈ range X,y k=(∑ k∈ A,price P z (k+1)) -
      ∑ k∈ range X,hinge 1 (price P z (s+k+1))) →
    ∑ k∈ range X,y k≤(2+4*ε)*A.card:=by
  let η:=ε/1024
  let J:= ⌈5/ε⌉₊
  let a:= ⌈2/ε⌉₊
  let D:=64+⌈1/η⌉₊
  let b:ℕ:=8*J+12
  let β:=1/(2*(b:ℝ))
  have ep:0 < η:=by dsimp [η]; positivity
  have jroom:5≤(J:ℝ)*ε:=(div_le_iff₀ he).mp (Nat.le_ceil _)
  have hJ:0 < J:=by by_contra! h; norm_num [show J=0 by omega] at jroom
  have amp:1 < (a:ℝ)*ε:=lt_of_lt_of_le (by norm_num:(1:ℝ)<2)
    ((div_le_iff₀ he).mp (Nat.le_ceil _))
  have cut:64≤ D:=by dsimp [D]; omega
  have dsize:1≤η*D:=by
    have u:=(div_le_iff₀ ep).mp (Nat.le_ceil (1/η))
    dsimp [D]; push_cast; nlinarith
  have b1:1≤(b:ℝ):=by exact_mod_cast (show 1≤ b by dsimp [b]; omega)
  have bp:0 < β:=by dsimp [β]; positivity
  have bsmall:β≤1:=by dsimp [β]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have bid:β*b=1/2:=by dsimp [β]; field_simp
  obtain ⟨C,c1,cutoffs⟩:=complementary_cutoffs β bp bsmall
  let U:=max ((D^a:ℕ):ℝ) (max (1/η) ((104+4*J)/ε))
  refine ⟨max C (1/β),max (U/β) (2*Real.log 4),?_⟩
  intro P A z y s X L hx ne sub mEq density Llo hp hz box feasible equal
  let m:ℝ:=A.card
  let E:=Real.exp (β*L)
  have hm:1≤ m:=by dsimp [m]; exact_mod_cast Nat.succ_le_of_lt ne.card_pos
  have ltwo:=Real.log_pos (by norm_num:(1:ℝ)<2)
  have lx:=Real.log_le_log (by norm_num:(0:ℝ)<2) (by exact_mod_cast hx:(2:ℝ)≤ X)
  have tpos:0≤ Real.log (Real.log X/Real.log 2) :=
    Real.log_nonneg ((one_le_div ltwo).mpr lx)
  have order (c:ℝ) (hc:c≤ max C (1/β)) :
      c*(1+Real.log (Real.log X/Real.log 2))≤ L :=
    (mul_le_mul_of_nonneg_right hc (by linarith)).trans density
  have Lp:0≤ L:=le_trans (by positivity:0≤ C*(1+Real.log (Real.log X/Real.log 2)))
    (order C (le_max_left ..))
  have one:1≤ E:=Real.one_le_exp (mul_nonneg bp.le Lp)
  have Epos:0 < E:=Real.exp_pos _
  have UE:U≤ E:=by
    have u:=(div_le_iff₀ bp).mp ((le_max_left ..).trans Llo:U/β≤ L)
    exact (by linarith:U≤β*L+1).trans (Real.add_one_le_exp _)
  have power_cap:((D^a:ℕ):ℝ)≤ E:=(le_max_left ..).trans UE
  have eta_cap:1≤η*E:=by
    have h:=(div_le_iff₀ ep).mp (((le_max_left ..).trans (le_max_right ..)).trans UE:1/η≤ E)
    linarith
  have eps_cap:104+4*(J:ℝ)≤ε*E:=by
    have h:=(div_le_iff₀ he).mp (((le_max_right ..).trans (le_max_right ..)).trans UE :
      (104+4*(J:ℝ))/ε≤ E)
    linarith
  have log_cap:Real.log X/Real.log 2≤ E:=by
    have hd:=order (1/β) (le_max_right ..)
    have v:=mul_le_mul_of_nonneg_left hd bp.le
    have idn:β*(1/β)=1:=by field_simp
    rw [←mul_assoc,idn,one_mul] at v
    rw [←Real.exp_log (lt_of_lt_of_le zero_lt_one ((one_le_div ltwo).mpr lx))]
    exact Real.exp_le_exp.mpr (by linarith)
  have spread:4*m*E^b≤ X:=by
    have expPow:E^b=Real.exp (L/2):=by
      rw [←Real.exp_nat_mul]; congr 1; linarith only [congrArg (fun u:ℝ=>u*L) bid]
    have bound:4≤ Real.exp (L/2):=by
      rw [←Real.exp_log (by norm_num:(0:ℝ)<4)]
      apply Real.exp_le_exp.mpr
      linarith only [show 2*Real.log 4≤ L from (le_max_right ..).trans Llo]
    have idn:Real.exp (-L)*Real.exp (L/2)*Real.exp (L/2)=1:=by
      rw [←Real.exp_add,←Real.exp_add,show -L+L/2+L/2=0 by ring,Real.exp_zero]
    have ident:m*E^b*Real.exp (L/2)=X:=by
      dsimp [m]; rw [mEq,expPow]; linarith only [congrArg (fun v:ℝ=>X*v) idn]
    calc
      _=(m*E^b)*4:=by ring
      _≤_:=(mul_le_mul_of_nonneg_left bound (by positivity:0≤ m*E^b)).trans_eq ident
  obtain ⟨R,N,K,rank,ca,cb,tail⟩:=cutoffs X L hx (order C (le_max_left ..)) P z (fun p h=>(hz p h).2)
  obtain ⟨sat,prices⟩:=saturated_budget P A z y s X sub hz box feasible equal
  have pc:=prices.trans (mul_le_mul_of_nonneg_left log_cap (Nat.cast_nonneg _))
  have cmp:=normalized_comparison P A z s X R N K J a D ε η E m _ hp hz sub le_rfl hm he small ep
    (by dsimp [η]; linarith) one hJ jroom rank ca cb (sat.trans pc) pc log_cap tail spread amp cut dsize
    power_cap (by linarith) eta_cap
  have et:Real.exp (-2*L)≤1/E:=by
    rw [one_div,←Real.exp_neg]; apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right bsmall Lp,Lp]
  have lbound:2/Real.log 2≤4:=(div_le_iff₀ ltwo).mpr (by linarith [Real.log_two_gt_d9])
  have terr:=mul_le_mul lbound et (Real.exp_pos _).le (by norm_num)
  rw [←mEq] at cmp
  have eerr:(100+4*(J:ℝ))/E + 4*(1/E)≤ε:=by
    rw [←mul_one_div,←add_mul,mul_one_div]; exact (div_le_iff₀ Epos).mpr (by linarith)
  have first:144*η*(1+ε)≤ε:=by
    dsimp [η]; nlinarith [mul_le_mul_of_nonneg_left small he.le]
  have src: ∑ k∈ A,price P z (k+1)≤2*m + ∑ k∈ A,hinge 2 (price P z (k+1)):=by
    have h:=sum_le_sum (s:=A) (fun k _=>(show price P z (k+1)≤2 + hinge 2 (price P z (k+1)) by
      unfold hinge; linarith [le_max_left (price P z (k+1)-2) 0]))
    simpa [sum_add_distrib,m,mul_comm] using h
  change _≤(2+4*ε)*m
  change _≤(∑ k∈ range X,hinge 1 (price P z (s+k+1))) + _ + m*_ at cmp
  linarith only [equal,src,cmp,mul_le_mul_of_nonneg_left terr (by positivity:0≤ m),
    mul_le_mul_of_nonneg_right eerr (by positivity:0≤ m),
    mul_le_mul_of_nonneg_right first (by positivity:0≤ m)]
theorem fractional_cover (δ:ℝ) (hd:0 < δ) :
    ∃ C L₀:ℝ, ∀ (A:Finset ℕ) (s X:ℕ),2≤ X→A.Nonempty→A⊆ range X →
      let L:=Real.log ((X:ℝ)/A.card)
      C*(1+Real.log (Real.log X/Real.log 2))≤ L→L₀≤ L →
      ∃ y:ℕ→ℝ,(∀ k < X,0≤ y k∧y k≤1) ∧
        (∀ p:ℕ,Nat.Prime p→(∑ k∈ A,((k+1).factorization p:ℝ)) ≤
          ∑ k∈ range X,y k*(s+k+1).factorization p) ∧
        ∑ k∈ range X,y k≤(2+δ)*A.card:=by
  let ε:=min 1 (δ/4)
  have ep:0 < ε:=lt_min (by norm_num) (by positivity)
  obtain ⟨C,L₀,use⟩:=objective ε ep (min_le_left ..)
  refine ⟨C,L₀,?_⟩
  intro A s X hx ne sub L density large
  let P:=A.biUnion (fun k=>(k+1).primeFactors)
  have prime (p) (hp:p∈ P):Nat.Prime p:=by
    obtain ⟨k,_,h⟩:=mem_biUnion.mp hp; exact Nat.prime_of_mem_primeFactors h
  obtain ⟨y,hy,z,hz,feas,eqn⟩:=P13.attaining_pair P A s X prime sub
  have box (k:ℕ):0≤ y k∧y k≤1:=⟨hy.1 k,hy.2 k⟩
  have ap:(0:ℝ) < A.card:=by exact_mod_cast ne.card_pos
  have xp:(0:ℝ) < X:=by exact_mod_cast (show 0 < X by omega)
  have eqm:(A.card:ℝ)=X*Real.exp (-L):=by
    dsimp [L]; rw [Real.exp_neg,Real.exp_log (div_pos xp ap)]; field_simp
  have b:=use P A z y s X L hx ne sub eqm density large prime
    (fun p _=>⟨hz.1 p,hz.2 p⟩) (fun k _=>box k) feas eqn
  refine ⟨y,fun k _=>box k,?_,b.trans (mul_le_mul_of_nonneg_right ?_ ap.le)⟩
  · intro p _
    by_cases hm:p∈ P
    · exact feas p hm
    · have van (k) (hk:k∈ A):(k+1).factorization p=0 :=
        Finsupp.notMem_support_iff.mp (fun h=>hm (mem_biUnion.mpr ⟨k,hk,h⟩))
      simp only [sum_congr rfl (fun k hk=>congrArg (fun j:ℕ=>(j:ℝ)) (van k hk)),
        Nat.cast_zero,sum_const_zero]
      exact sum_nonneg fun k _=>mul_nonneg (box k).1 (Nat.cast_nonneg _)
  · linarith only [show ε≤δ/4 from min_le_right ..]
end P74.P68
end
section
namespace P74.P69
open Finset P23
theorem small_prime_rows (δ:ℝ) (hd:0 < δ): ∃ M:ℕ, ∀ m≥ M,
    ((primesTo (4*m)).card:ℝ)≤δ*m:=by
  let c:=8*Real.log 4/δ
  let N:= ⌈Real.exp c⌉₊
  let M:= ⌈2*(N+1:ℝ)/δ⌉₊
  have lc:=Real.log_pos (by norm_num:(1:ℝ)<4)
  have pos:0 < c:=by dsimp [c]; positivity
  have eqn:δ*c=8*Real.log 4:=by dsimp [c]; field_simp
  refine ⟨M,fun m hm=> ?_⟩
  let P:=primesTo (4*m)
  let S:=P.filter (· ≤ N)
  let B:=P \ S
  have ss:S⊆ range (N+1):=fun _ h=>mem_range.mpr (by have:=(mem_filter.mp h).2; omega)
  have few:(S.card:ℝ)≤ N+1:=by exact_mod_cast (card_le_card ss).trans_eq (card_range _)
  have big (p) (hp:p∈ B):c≤ Real.log p:=by
    have h:=mem_sdiff.mp hp
    have gt:N < p:=lt_of_not_ge fun le=>h.2 (mem_filter.mpr ⟨h.1,le⟩)
    have re:Real.exp c≤(p:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast gt.le)
    exact (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < p by omega))).mpr re
  have idn: ∑ p∈ P,Real.log p=Chebyshev.theta (4*m:ℕ):=by
    simp only [Chebyshev.theta,Nat.floor_natCast]
    rfl
  have large:B.card*c≤ Real.log 4*(4*m:ℕ):=by
    calc
      _= ∑ _p∈ B,c:=by simp
      _≤ ∑ p∈ B,Real.log p:=sum_le_sum big
      _≤ ∑ p∈ P,Real.log p:=sum_le_sum_of_subset_of_nonneg sdiff_subset (by
        intro p hp _
        have pp:Nat.Prime p:=(mem_filter.mp hp).2
        exact Real.log_nonneg (by exact_mod_cast pp.one_le))
      _≤_:=idn.le.trans (Chebyshev.theta_le_log4_mul_x (by positivity))
  have bbound:2*(B.card:ℝ)≤δ*m:=by
    push_cast at large
    apply le_of_mul_le_mul_right (a:=c) _ pos
    linarith only [large,congrArg (fun t:ℝ=>t*m) eqn]
  have sbound:2*(S.card:ℝ)≤δ*m:=by
    have lo:=(div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (by exact_mod_cast hm:(M:ℝ)≤ m) :
      2*(N+1:ℝ)/δ≤ m)
    linarith
  have partition:(B.card:ℝ)+S.card=P.card:=by exact_mod_cast card_sdiff_add_card_eq_card (filter_subset (· ≤ N) P)
  change (P.card:ℝ)≤δ*m
  linarith
end P74.P69
end
section
namespace P74.P70
open Finset P23 P62 P63
theorem product_dvd (A S:Finset ℕ) (s:ℕ) (cover: ∀ p,Nat.Prime p →
    ∑ k∈ A,(k+1).factorization p≤ ∑ k∈ S,(s+k+1).factorization p) :
    (∏ k∈ A,(k+1))∣ ∏ k∈ S,(s+k+1):=by
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr (by intros; omega))
    (prod_ne_zero_iff.mpr (by intros; omega))).mp
  intro p
  by_cases pp:Nat.Prime p
  · rw [Nat.factorization_prod_apply (fun k (_:k∈ A)=>Nat.succ_ne_zero k),
      Nat.factorization_prod_apply (fun k (_:k∈ S)=>Nat.succ_ne_zero (s+k))]
    exact cover p pp
  · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
theorem reduce (A:Finset ℕ) (s X:ℕ) (sub:A⊆ range X) (ε:ℝ)
    (he:0≤ε) (small:ε≤1/2)
    (rows:((primesTo (4*A.card)).card:ℝ)≤ε*A.card)
    (fractional: ∀ G⊆ A,G.Nonempty →
      ∃ y:ℕ→ℝ,(∀ k < X,0≤ y k∧y k≤1) ∧
        (∀ p,Nat.Prime p→(∑ i∈ G,((i+1).factorization p:ℝ)) ≤
          ∑ k∈ range X,y k*(s+k+1).factorization p) ∧
        ∑ k∈ range X,y k≤(2+ε)*G.card) :
    ∃ T⊆ range X,(T.card:ℝ)≤(2+2*ε)*A.card∧(∏ i∈ A,(i+1))∣ ∏ k∈ T,(s+k+1):=by
  classical
  let m:=A.card
  let P:=primesTo (4*m)
  let G:=A.filter (fun k=>(k+1).primeFactors⊆ P)
  let B:=A \ G
  have ga:G⊆ A:=filter_subset ..
  have ba:B⊆ A:=sdiff_subset
  have split:B.card+G.card=m:=card_sdiff_add_card_eq_card ga
  have splitR:(B.card:ℝ)+G.card=m:=by exact_mod_cast split
  have gsize:(G.card:ℝ)≤ m:=by exact_mod_cast card_le_card ga
  have prime (p) (hp:p∈ P):Nat.Prime p:=(mem_filter.mp hp).2
  have outside (p) (miss:p ∉ P) (i) (hi:i∈ G):(i+1).factorization p=0 :=
    Finsupp.notMem_support_iff.mp (fun h=>miss ((mem_filter.mp hi).2 h))
  have base: ∃ S⊆ range X,(S.card:ℝ)≤(2+ε)*G.card + P.card ∧
      ∀ p,Nat.Prime p→ ∑ i∈ G,(i+1).factorization p≤ ∑ k∈ S,(s+k+1).factorization p:=by
    by_cases ne:G.Nonempty
    · obtain ⟨y,box,paid,cost⟩:=fractional G ga ne
      obtain ⟨S,ss,sz,cov⟩:=round_up (range X) P (fun k p=>((s+k+1).factorization p:ℝ)) y
        (fun k h=>box k (mem_range.mp h)) (fun _ _ _ _=>Nat.cast_nonneg _)
      refine ⟨S,ss,sz.trans (add_le_add_left cost _),fun p pp=> ?_⟩
      by_cases pm:p∈ P
      · exact_mod_cast (paid p pp).trans (cov p pm)
      · rw [sum_eq_zero (fun i hi=>outside p pm i hi)]; omega
    · exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp ne],by simp [not_nonempty_iff_eq_empty.mp ne]⟩
  obtain ⟨S,ss,sz,cov⟩:=base
  change (P.card:ℝ)≤ε*m at rows
  have fee:=mul_le_mul_of_nonneg_left gsize he
  have fee':=mul_le_mul_of_nonneg_right small (Nat.cast_nonneg m (α:=ℝ))
  have fit:S.card+B.card≤4*m:=by
    exact_mod_cast (show (S.card:ℝ)+B.card≤4*m by linarith only [sz,splitR,rows,fee,fee',gsize])
  have choose_q (k) (hk:k∈ B): ∃ q,q∈(k+1).primeFactors∧q ∉ P:=by
    by_contra! neg
    exact (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨ba hk,neg⟩)
  choose q props using choose_q
  let pick:=fun k=>if h:k∈ B then q k h else 2
  have prop (k) (hk:k∈ B):pick k∈(k+1).primeFactors∧pick k ∉ P:=by simpa [pick,hk] using props k hk
  obtain ⟨T,ts,tsize,done⟩:=P63.extend G B S pick s X (ba.trans sub) ss cov
    (by
      intro k hk
      obtain ⟨pm,abs⟩:=prop k hk
      obtain ⟨pp,dvd,_⟩:=Nat.mem_primeFactors.mp pm
      refine ⟨pp,dvd,fit.trans ?_⟩
      exact le_of_not_gt fun lt=>abs (mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.one_le,lt.le⟩,pp⟩))
    (fun k hk i hi=>outside _ (prop k hk).2 i hi)
  have cover:=product_dvd (G ∪ B) T s done
  have union:G ∪ B=A:=by ext k; simp [B]; grind
  rw [union] at cover
  refine ⟨T,ts,?_,cover⟩
  change _≤(2+2*ε)*m
  have est:(T.card:ℝ)≤ S.card+2*B.card:=by exact_mod_cast tsize
  linarith only [est,sz,rows,splitR,fee]
end P74.P70
end
section
namespace P74.P71
open Finset P10 P0 P75 P23 P13 P57
noncomputable section
theorem dense_integral (δ K:ℝ) (hd:0 < δ) (hk:0 < K) :
    ∃ M:ℕ, ∀ (A:Finset ℕ) (s X:ℕ),M≤ A.card→A.Nonempty→A⊆ range X →
      (X:ℝ)≤ K*A.card →
      ∃ T⊆ range X,(T.card:ℝ)≤(2+δ)*A.card ∧
        (∏ i∈ A,(i+1))∣ ∏ k∈ T,(s+k+1):=by
  classical
  let e:=δ/(4*K)
  have ep:0 < e:=by dsimp [e]; positivity
  obtain ⟨C,cn,comparison⟩:=hinge_bound e ep
  obtain ⟨M,rows⟩:=P69.small_prime_rows e ep
  refine ⟨max M ⌈2*C/δ⌉₊,?_⟩
  intro A s X size ne sub density
  have card:=(card_le_card sub).trans_eq (card_range _)
  have xp:0 < X:=ne.card_pos.trans_le card
  let P:=primesTo X
  have pr (p) (h:p∈ P):Nat.Prime p∧p≤ X:=⟨(mem_filter.mp h).2,(mem_Icc.mp (mem_filter.mp h).1).2⟩
  obtain ⟨y,hy,z,hz,feas,eqn⟩:=attaining_pair P A s X (fun p h=>(pr p h).1) sub
  have hinge:=comparison P z s X xp pr (fun p _=>⟨hz.1 p,hz.2 p⟩)
  have sum_ref:(∑ k∈ A,price P z (k+1))≤2*A.card + block (fun n=>P75.hinge 2 (price P z n)) 0 X:=by
    have h:=sum_le_sum (s:=A) (fun k _=>(show price P z (k+1)≤2+P75.hinge 2 (price P z (k+1)) by
      unfold P75.hinge; linarith only [le_max_left (price P z (k+1)-2) 0]))
    have f:=sum_le_sum_of_subset_of_nonneg (f:=fun k=>P75.hinge 2 (price P z (k+1))) sub (fun _ _ _=>le_max_right ..)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h
    simp only [block,Nat.zero_add]
    linarith only [h,f]
  obtain ⟨T,ts,bound,paid⟩:=P62.round_up (range X) P (fun k p=>((s+k+1).factorization p:ℝ)) y
    (fun k _=>⟨hy.1 k,hy.2 k⟩) (fun _ _ _ _=>Nat.cast_nonneg _)
  have count:=rows X ((le_max_left ..).trans (size.trans card))
  have ps:P⊆ primesTo (4*X):=fun p h=>mem_filter.mpr ⟨mem_Icc.mpr ⟨(pr p h).1.one_le,
    by have:=(pr p h).2; omega⟩,(pr p h).1⟩
  have small:(P.card:ℝ)≤ e*X:=(Nat.cast_le.mpr (card_le_card ps)).trans count
  have overhead:2*C≤δ*A.card:=by
    have step:=(Nat.le_ceil (2*C/δ)).trans (Nat.cast_le.mpr ((le_max_right ..).trans size))
    linarith only [(div_le_iff₀ hd).mp step]
  have idn:4*e*K=δ:=by dsimp [e]; field_simp
  refine ⟨T,ts,?_,P70.product_dvd A T s (fun p pp=> ?_)⟩
  · change _=_ - block (fun n=>P75.hinge 1 (price P z n)) s X at eqn
    linarith only [sum_ref,hinge,eqn,bound,small,overhead,mul_le_mul_of_nonneg_left density ep.le,
      congrArg (fun u:ℝ=>u*A.card) idn]
  · by_cases pm:p∈ P
    · exact_mod_cast (feas p pm).trans (paid p pm)
    · have zero (k) (h:k∈ A):(k+1).factorization p=0:=by
        apply Finsupp.notMem_support_iff.mp
        intro mem
        obtain ⟨_,div,_⟩:=Nat.mem_primeFactors.mp mem
        exact pm (mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.one_le,(Nat.le_of_dvd (Nat.succ_pos k) div).trans
          (mem_range.mp (sub h))⟩,pp⟩)
      rw [sum_eq_zero zero]; omega
end
end P74.P71
end
section
namespace P74.P72
open Finset Filter P10 P75 P0 P2
noncomputable section
theorem slow_fractional (δ c:ℝ) (dp:0<δ) (cp:0<c) :
    ∃ L₀:ℝ, ∀ (A:Finset ℕ) (s X:ℕ),2≤ X→A.Nonempty→A⊆ range X →
      let L:=Real.log ((X:ℝ)/A.card)
      L₀≤ L→c*L≤ Real.log (Real.log X) →
      ∃ y:ℕ→ℝ,(∀ k<X,0≤ y k∧y k≤1) ∧
      (∀ p,Nat.Prime p→(∑ k∈ A,((k+1).factorization p:ℝ)) ≤
        ∑ k∈ range X,y k*(s+k+1).factorization p)∧ ∑ k∈ range X,y k≤(2+δ)*A.card:=by
  let ε:=min (1/8) (δ/40)
  have ep:0<ε:=lt_min (by norm_num) (by positivity)
  obtain ⟨L₀,go⟩:=eventually_atTop.mp (P60.hinge c ε cp ep (min_le_left ..))
  refine ⟨max 1 L₀,?_⟩
  intro A s X hx ne sub L large slow
  let U:=A.biUnion (fun k=>(k+1).primeFactors)
  have up (p) (pm:p∈ U):Nat.Prime p∧p≤ X:=by
    obtain ⟨k,km,pf⟩:=mem_biUnion.mp pm
    obtain ⟨pr,dv,_⟩:=Nat.mem_primeFactors.mp pf
    exact ⟨pr,(Nat.le_of_dvd (by omega) dv).trans (mem_range.mp (sub km))⟩
  obtain ⟨y,hy,z,hz,feas,eqn⟩:=P13.attaining_pair U A s X (fun p pm=>(up p pm).1) sub
  have prices (p:ℕ) (_:p∈ U):=And.intro (hz.1 p) (hz.2 p)
  have box (k:ℕ) (_:k<X):=And.intro (hy.1 k) (hy.2 k)
  have mp:0<(A.card:ℝ):=by exact_mod_cast ne.card_pos
  have xp:0<(X:ℝ):=by exact_mod_cast (by omega:0<X)
  have size:(A.card:ℝ)*Real.exp L=X:=by dsimp [L]; rw [Real.exp_log (div_pos xp mp)]; field_simp
  have paid:(∑ k∈ A,hinge 2 (price U z (k+1))) ≤
      (∑ k∈ range X,hinge 1 (price U z (s+k+1)))+39*ε*A.card:=by
    rcases P58.mean_or_paid U z s X (by omega) up prices with mu | full
    · obtain ⟨cnt,total⟩:=P58.saturated U A z y s X L sub ne (fun p pm=>(up p pm).1)
        prices ((le_max_left ..).trans large) size mu box feas eqn
      exact go L ((le_max_right ..).trans large) X s U A z hx slow ne sub size up prices mu cnt total
    · have fit:=sum_le_sum_of_subset_of_nonneg (f:=fun k=>hinge 2 (price U z (k+1))) sub
          (fun k _ _=>le_max_right ..)
      simp only [block,zero_add] at full
      linarith only [fit,full,show (0:ℝ)≤39*ε*A.card by positivity]
  refine ⟨y,box,?_,?_⟩
  · intro p _
    by_cases hm:p∈ U
    · exact feas p hm
    · have van (k) (hk:k∈ A):(k+1).factorization p=0 :=
        Finsupp.notMem_support_iff.mp (fun h=>hm (mem_biUnion.mpr ⟨k,hk,h⟩))
      simp only [sum_congr rfl (fun k hk=>congrArg (fun j:ℕ=>(j:ℝ)) (van k hk)),Nat.cast_zero,sum_const_zero]
      exact sum_nonneg fun k _=>mul_nonneg (hy.1 k) (Nat.cast_nonneg _)
  · have pt (k) (_:k∈ A):price U z (k+1)≤2+hinge 2 (price U z (k+1)):=by unfold hinge; grind
    have h:=sum_le_sum pt
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h
    have scale:39*ε≤δ:=by linarith [show ε≤δ/40 from min_le_right ..]
    nlinarith only [mul_le_mul_of_nonneg_right scale mp.le,h,paid,eqn]
theorem sparse (δ:ℝ) (dp:0<δ) :
    ∃ L₀:ℝ, ∀ (A:Finset ℕ) (s X:ℕ),2≤ X→A.Nonempty→A⊆ range X →
      L₀≤ Real.log ((X:ℝ)/A.card) →
      ∃ y:ℕ→ℝ,(∀ k<X,0≤ y k∧y k≤1) ∧
      (∀ p,Nat.Prime p→(∑ k∈ A,((k+1).factorization p:ℝ)) ≤
        ∑ k∈ range X,y k*(s+k+1).factorization p)∧ ∑ k∈ range X,y k≤(2+δ)*A.card:=by
  obtain ⟨C,F,fast⟩:=P68.fractional_cover δ dp
  let K:=max 1 C
  have kp:0<K:=lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let c:=1/(2*K)
  obtain ⟨S,slow⟩:=slow_fractional δ c dp (by dsimp [c]; positivity)
  refine ⟨max (4*K) (max F S),?_⟩
  intro A s X hx ne sub large
  let L:=Real.log ((X:ℝ)/A.card)
  have lower:4*K≤ L:=(le_max_left ..).trans large
  have lf:F≤ L:=(le_max_left ..).trans ((le_max_right ..).trans large)
  have ls:S≤ L:=(le_max_right ..).trans ((le_max_right ..).trans large)
  by_cases fit:C*(1+Real.log (Real.log X/Real.log 2))≤ L
  · exact fast A s X hx ne sub fit lf
  apply slow A s X hx ne sub ls
  have x2:(2:ℝ)≤ X:=by exact_mod_cast hx
  have lp:0<Real.log 2:=Real.log_pos (by norm_num)
  have lx:=Real.log_le_log (by norm_num:(0:ℝ)<2) x2
  have logn:=Real.log_nonneg ((one_le_div lp).mpr lx)
  have bound:=mul_le_mul_of_nonneg_right (le_max_right 1 C) (by linarith:0≤1+Real.log (Real.log X/Real.log 2))
  change C*_≤ K*_ at bound
  have low: -1≤ Real.log (Real.log 2):=by
    have h:=Real.log_le_log (by norm_num:(0:ℝ)<1/2) (by linarith [Real.log_two_gt_d9]:(1:ℝ)/2≤ Real.log 2)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith [Real.log_two_lt_d9]
  rw [Real.log_div (lp.trans_le lx).ne' lp.ne'] at bound fit
  have big:=lt_of_not_ge fit
  dsimp [c]
  rw [one_div_mul_eq_div]
  apply (div_le_iff₀ (by positivity:0<2*K)).mpr
  nlinarith only [big,bound,lower,mul_le_mul_of_nonneg_left low kp.le]
theorem integral (δ:ℝ) (dp:0<δ) :
    ∃ M:ℕ, ∀ (A:Finset ℕ) (s X:ℕ),M≤ A.card→A.Nonempty→A⊆ range X →
      ∃ T⊆ range X,(T.card:ℝ)≤(2+δ)*A.card∧(∏ k∈ A,(k+1))∣ ∏ k∈ T,(s+k+1):=by
  let e:=min (1/2) (δ/2)
  have ep:0<e:=lt_min (by norm_num) (by positivity)
  obtain ⟨L₀,frac⟩:=sparse e ep
  let K:=Real.exp L₀
  obtain ⟨D,dense⟩:=P71.dense_integral δ K dp (Real.exp_pos _)
  obtain ⟨N,rows⟩:=P69.small_prime_rows e ep
  refine ⟨max 2 (max D N),?_⟩
  intro A s X size ne inside
  by_cases dens:(X:ℝ)≤ K*A.card
  · exact dense A s X ((le_max_left ..).trans ((le_max_right ..).trans size)) ne inside dens
  have lo:=(le_max_left ..).trans size
  have card:=(card_le_card inside).trans_eq (card_range _)
  obtain ⟨T,ts,tc,dv⟩:=P70.reduce A s X inside e ep.le (min_le_left ..)
    (rows A.card ((le_max_right ..).trans ((le_max_right ..).trans size))) (by
      intro G gs gn
      have gp:0<(G.card:ℝ):=by exact_mod_cast gn.card_pos
      have gc:(G.card:ℝ)≤ A.card:=by exact_mod_cast card_le_card gs
      have ub:=(mul_le_mul_of_nonneg_left gc (Real.exp_pos L₀).le).trans (lt_of_not_ge dens).le
      apply frac G s X (by omega) gn (gs.trans inside)
      rw [Real.le_log_iff_exp_le (by exact div_pos (by exact_mod_cast (by omega:0<X)) gp)]
      exact (le_div_iff₀ gp).mpr ub)
  refine ⟨T,ts,tc.trans (mul_le_mul_of_nonneg_right (by linarith [show e≤δ/2 from min_le_right ..]) (Nat.cast_nonneg _)),dv⟩
end
end P74.P72
end
section
namespace P74.P73
open Finset Filter
noncomputable section
def SizeSuffices (n k:ℕ):Prop :=
  ∀ A:Finset ℕ,A.card=n→(∀ a∈ A,2≤ a)→ ∀ m:ℕ,1≤ m →
    ∃ B:Finset ℕ,B⊆ Ico m (m+A.sup id)∧B.card≤ k∧(∏ a∈ A,a)∣(∏ b∈ B,b)
theorem main: ∀ ε > (0:ℝ), ∀ᶠ n:ℕ in atTop,
    ∃ k:ℕ,(k:ℝ)≤(2+ε)*n∧SizeSuffices n k:=by
  intro ε ep
  obtain ⟨M,cover⟩:=P72.integral ε ep
  filter_upwards [eventually_ge_atTop (max 1 M)] with n large
  let k:= ⌊(2+ε)*n⌋₊
  refine ⟨k,Nat.floor_le (by positivity),?_⟩
  intro A card lo m positive
  let S:=A.image (fun a=>a-1)
  have inject:Set.InjOn (fun a:ℕ=>a-1) A:=by
    intro a am b bm eqn; change a-1=b-1 at eqn; have:=lo a am; have:=lo b bm; omega
  have sc:S.card=n:=(card_image_of_injOn inject).trans card
  have ne:S.Nonempty:=card_pos.mp (sc ▸ (by omega:0<n))
  have source:S⊆ range (A.sup id):=by
    intro j jm
    obtain ⟨a,am,rfl⟩:=mem_image.mp jm
    have amax:a≤ A.sup id:=le_sup (f:=id) am
    have:=lo a am
    exact mem_range.mpr (by omega)
  obtain ⟨T,ts,cost,dvd⟩:=cover S (m-1) (A.sup id) (sc ▸ (by omega:M≤ n)) ne source
  let f:=fun t:ℕ=>m-1+t+1
  have inj:Function.Injective f:=fun a b eqn=>by dsimp [f] at eqn; omega
  refine ⟨T.image f,?_,?_,?_⟩
  · intro b bm
    obtain ⟨t,tm,rfl⟩:=mem_image.mp bm
    have lt:=mem_range.mp (ts tm)
    exact mem_Ico.mpr (by dsimp [f]; constructor <;> omega)
  · rw [card_image_of_injective _ inj]
    apply Nat.le_floor
    rwa [sc] at cost
  · have e:(∏ j∈ S,(j+1))=∏ a∈ A,a:=by
      unfold S
      rw [prod_image inject]
      exact prod_congr rfl (fun a am=>by have:=lo a am; omega)
    rw [prod_image inj.injOn,←e]
    exact dvd
end
end P74.P73
end
theorem OMA.solution:type_of% @OMA.S_erdos_708.main:=P74.P73.main
