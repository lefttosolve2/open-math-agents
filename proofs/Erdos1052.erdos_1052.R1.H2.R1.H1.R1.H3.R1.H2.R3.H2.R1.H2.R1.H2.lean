import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1

/-! An exact interval proof excluding four repeated odd primes. -/

/- Uniform estimates for the part of a three-dimensional geometric series
outside a finite box. The statements apply to arbitrary finite sets. -/

namespace NoFive
open Finset

set_option maxHeartbeats 800000 in
theorem geometric_sum {x : ℚ} (hx : 0 ≤ x) (hlt : x < 1) (n : ℕ) :
    ∀ (s : Finset ℕ) (a : ℕ), s.card=n → (∀ i∈s, a ≤ i) → ∑ i∈s, x^i ≤ x^a/(1-x) := by
  induction n with
  | zero =>
    intro s a h _
    rw [Finset.card_eq_zero.mp h]
    simpa using div_nonneg (pow_nonneg hx a) (by linarith : 0 ≤ 1-x)
  | succ n ih =>
    intro s a h ha
    have ne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.min' ne
    have hm := s.min'_mem ne
    have ham : a ≤ m := ha m hm
    have rest := ih (s.erase m) (m+1) (by rw [Finset.card_erase_of_mem hm,h]; rfl) (by
      intro i hi
      have hl : m ≤ i := s.min'_le _ (Finset.mem_of_mem_erase hi)
      have hne := Finset.ne_of_mem_erase hi
      omega)
    rw [←Finset.add_sum_erase _ _ hm]
    calc
      _ ≤ x^m+x^(m+1)/(1-x) := add_le_add le_rfl rest
      _ = x^m/(1-x) := by rw [pow_succ]; field_simp [ne_of_gt (sub_pos.mpr hlt)] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_of_le_one hx hlt.le ham) (by linarith)

theorem prod_bound_by_sum {ι : Type*} (F : Finset ι) (x : ι → ℚ)
    (hx : ∀ i∈F, 0≤x i) {C : ℚ} (hC : ∑ i∈F,x i ≤ C) (hlt : C<1) :
    ∏ i∈F,(1+x i) ≤ 1/(1-C) := by
  classical
  have main : ∀ G : Finset ι, G ⊆ F → (1-∑ i∈G,x i)*(∏ i∈G,(1+x i)) ≤ 1 := by
    intro G
    induction G using Finset.induction_on with
    | empty => simp
    | @insert t G ht ih =>
      intro hg
      have g : G ⊆ F := (Finset.subset_insert _ _).trans hg
      have v := hx t (hg (Finset.mem_insert_self ..))
      have s : 0≤ ∑ i∈G,x i := Finset.sum_nonneg fun i hi => hx i (g hi)
      have pos : 0 ≤ ∏ i∈G,(1+x i) := Finset.prod_nonneg fun i hi => by have := hx i (g hi); linarith
      have step : (1-(x t+∑ i∈G,x i))*(1+x t) ≤ 1-∑ i∈G,x i := by nlinarith [mul_nonneg v s,sq_nonneg (x t)]
      rw [Finset.sum_insert ht,Finset.prod_insert ht,←mul_assoc]
      exact (mul_le_mul_of_nonneg_right step pos).trans (ih g)
  have pos : 0≤∏ i∈F,(1+x i) := Finset.prod_nonneg fun i hi => by have := hx i hi; linarith
  apply (le_div_iff₀ (by linarith : 0<1-C)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith) pos).trans (main F (Finset.Subset.refl F))

end NoFive

/- The analytic cutoff for the largest of three repeated odd primes. -/

namespace NoFiveThirdTail
open Finset

theorem product_of_projection_sums {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (α×β)) (u : α→ℚ) (v : β→ℚ)
    (hu : ∀ a, 0≤u a) (hv : ∀ b, 0≤v b) :
    ∑ t∈F, u t.1*v t.2 ≤
      (∑ a∈F.image Prod.fst,u a)*(∑ b∈F.image Prod.snd,v b) := by
  have sub : F ⊆ F.image Prod.fst ×ˢ F.image Prod.snd :=
    fun t ht => mem_product.mpr ⟨mem_image_of_mem _ ht,mem_image_of_mem _ ht⟩
  calc
    _ ≤ ∑ t∈F.image Prod.fst ×ˢ F.image Prod.snd, u t.1*v t.2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => mul_nonneg (hu _) (hv _))
    _ = _ := by rw [Finset.sum_mul_sum,Finset.sum_product]

end NoFiveThirdTail

/- Finite product certificate with a geometric remainder. Each cell of U
can be chosen independently. A lower bound for a prime slot may be shared
by several consecutive primes. -/

namespace NoFiveGrid
open Finset

def cell (r z t : ℕ) (v : (ℕ×ℕ)×(ℕ×ℕ)) : ℕ :=
  2^(v.1.1+1)*r^v.1.2*z^v.2.1*t^v.2.2

def mass (r z t : ℕ) : ℚ :=
  ((r:ℚ)/(r-1))*((z:ℚ)/(z-1))*((t:ℚ)/(t-1))

theorem pair_sum (F : Finset (ℕ×ℕ)) {x y : ℚ} (xp : 0≤x) (xl : x<1) (yp : 0≤y) (yl : y<1) :
    ∑ a∈F, x^a.1*y^a.2 ≤ (1/(1-x))*(1/(1-y)) := by
  have hx := NoFive.geometric_sum xp xl (F.image Prod.fst).card (F.image Prod.fst) 0 rfl (fun _ _ => Nat.zero_le _)
  have hy := NoFive.geometric_sum yp yl (F.image Prod.snd).card (F.image Prod.snd) 0 rfl (fun _ _ => Nat.zero_le _)
  simp only [pow_zero] at hx hy
  have h := NoFiveThirdTail.product_of_projection_sums F (fun i => x^i) (fun i => y^i)
    (fun _ => pow_nonneg xp _) (fun _ => pow_nonneg yp _)
  exact h.trans (mul_le_mul hx hy (sum_nonneg fun _ _ => pow_nonneg yp _) (by positivity))

theorem total (F : Finset ((ℕ×ℕ)×(ℕ×ℕ))) {r z t : ℕ} (hr : 2≤r) (hz : 2≤z) (ht : 2≤t) :
    ∑ v∈F, (1:ℚ)/(cell r z t v) ≤ mass r z t := by
  have pr : (1:ℚ)<r := by exact_mod_cast hr
  have pz : (1:ℚ)<z := by exact_mod_cast hz
  have pt : (1:ℚ)<t := by exact_mod_cast ht
  let f := fun v : ℕ×ℕ => (1/2:ℚ)^v.1*(1/(r:ℚ))^v.2
  let g := fun v : ℕ×ℕ => (1/(z:ℚ))^v.1*(1/(t:ℚ))^v.2
  have b := NoFiveThirdTail.product_of_projection_sums F f g
    (fun _ => by dsimp [f]; positivity) (fun _ => by dsimp [g]; positivity)
  have ab := pair_sum (F.image Prod.fst) (x:=1/2) (y:=1/r) (by norm_num) (by norm_num)
    (by positivity) ((div_lt_one (by positivity)).mpr pr)
  have cd := pair_sum (F.image Prod.snd) (x:=1/z) (y:=1/t) (by positivity) ((div_lt_one (by positivity)).mpr pz)
    (by positivity) ((div_lt_one (by positivity)).mpr pt)
  have abpos : (0:ℚ)≤(1/(1-1/2))*(1/(1-1/(r:ℚ))) := by
    apply mul_nonneg (by norm_num)
    apply div_nonneg zero_le_one
    exact sub_nonneg.mpr ((div_lt_one (by positivity)).mpr pr).le
  have both := b.trans (mul_le_mul ab cd (sum_nonneg fun _ _ => by dsimp [g]; positivity) abpos)
  have eq (v) : (1:ℚ)/cell r z t v = (1/2)*(f v.1*g v.2) := by
    simp only [cell,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,f,g,div_pow,one_pow]
    ring
  simp_rw [eq]
  rw [←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left both (by norm_num : (0:ℚ)≤1/2)).trans
  unfold mass
  have ident {q : ℚ} (hq : 1<q) : 1/(1-1/q)=q/(q-1) := by
    field_simp [ne_of_gt (by linarith : 0<q),ne_of_gt (by linarith : 0<q-1)]
  rw [ident pr,ident pz,ident pt]
  ring_nf
  exact le_rfl

/-- An arbitrary finite set U records the cells whose contributions are
known. For every finite set of occupied cells, its remaining product is
bounded using the unused reciprocal mass. -/
theorem grid_bound {α : Type*} [DecidableEq α] (T U : Finset α)
    (w cap cost : α → ℚ) (totalCost : ℚ)
    (total_le : ∀ F : Finset α, ∑ v∈F,cost v ≤ totalCost)
    (nonneg : ∀ v∈T,1≤w v) (cap_lo : ∀ v∈U,1≤cap v)
    (inside : ∀ v∈T,v∈U → w v≤cap v)
    (outside : ∀ v∈T,v∉U → w v-1≤4*cost v)
    (small : 4*(totalCost-∑ v∈U,cost v)<1) :
    ∏ v∈T,w v ≤ (∏ v∈U,cap v)/(1-4*(totalCost-∑ v∈U,cost v)) := by
  classical
  let A := T.filter fun v => v∈U
  let B := T.filter fun v => v∉U
  have sub (v) (h : v∈A) := (mem_filter.mp h).2
  have i1 : (∏ v∈A,w v)≤∏ v∈U,cap v := by
    apply (prod_le_prod (s:=A) (fun v hv => zero_le_one.trans (nonneg v (mem_filter.mp hv).1))
      (fun v hv => inside v (mem_filter.mp hv).1 (sub v hv))).trans
    exact prod_le_prod_of_subset_of_one_le sub (fun v hv => zero_le_one.trans (cap_lo v (sub v hv))) (fun v hv _ => cap_lo v hv)
  have dis : Disjoint B U := disjoint_left.mpr (fun _ h e => (mem_filter.mp h).2 e)
  have costs := total_le (B∪U)
  rw [sum_union dis] at costs
  have mx : ∑ v∈B,(w v-1) ≤ 4*(totalCost-∑ v∈U,cost v) := by
    have h := sum_le_sum (s:=B) (fun v hv => outside v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
    rw [←mul_sum] at h
    linarith
  have i2 := NoFive.prod_bound_by_sum B (fun v => w v-1)
    (fun v hv => sub_nonneg.mpr (nonneg v (mem_filter.mp hv).1)) mx small
  simp only [add_sub_cancel] at i2
  rw [←prod_filter_mul_prod_filter_not T (fun v => v∈U) w]
  change (∏ v∈A,w v)*(∏ v∈B,w v)≤_
  simpa only [mul_one_div] using mul_le_mul i1 i2
    (prod_nonneg fun v hv => zero_le_one.trans (nonneg v (mem_filter.mp hv).1))
    (prod_nonneg fun v hv => zero_le_one.trans (cap_lo v hv))

end NoFiveGrid

/- Computational cells for three sorted repeated primes, with the first k slots fixed. -/

namespace NoFiveGrid
open Finset
abbrev Index := (ℕ×ℕ)×(ℕ×ℕ)

def exps (a K m : ℕ) : List ℕ :=
  (List.range (K.log2+1)).takeWhile fun i => decide (m*a^i≤K)

end NoFiveGrid

/- Simple prime factors and roots of their divisibility paths. -/

namespace NoFiveArbitrary
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_child path_bound kernel_balance two_dvd_of_isUnitaryPerfect two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

theorem forest {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (squares : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (nf : ¬5∣n) (simple : ∀ q ∈ n.primeFactors, q≠2 → n.factorization q=1 → q%3≠2)
    (allowed : ℕ → Prop)
    (allowed_of : ∀ p∈n.primeFactors, p≠2 → p≠3 → p∉S → allowed p)
    (w : ℕ→ℚ)
    (start : ∀ p : ℕ, p.Prime → 7≤p → p%6=1 → p%5≠4 → allowed p → 1+1/(p:ℚ)≤w p)
    (step : ∀ c p : ℕ, c.Prime → 7≤c → c%6=1 → c%5≠4 →
      p.Prime → 7≤p → p%6=1 → p%5≠4 → c∣p+1 → allowed c → allowed p → (1+1/(c:ℚ))*w p≤w c) :
    ∃ L : Finset ℕ, L ⊆ (n.primeFactors.erase 2).filter (fun p => p∉insert 3 S) ∧ (∀ p∈L, p.Prime ∧ 7≤p ∧ p%6=1 ∧ p%5≠4 ∧ p∉S ∧ allowed p ∧
        ∀ q, q.Prime → q∣p+1 → q=2 ∨ q∈S) ∧
      (∏ p∈(n.primeFactors.erase 2).filter (fun p => p ∉ (insert 3 S)), (1+1/(p:ℚ))) ≤
        ∏ p∈L,w p := by
  classical
  let N : Finset ℕ := insert 3 S
  let P := (n.primeFactors.erase 2).filter fun p => p∉N
  have simp_exp : ∀ q∈n.primeFactors, q≠2 → q∉N → n.factorization q=1 := by
    intro q hq hq2 hout
    have pos := fact_pos hq
    by_contra he
    have pp := Nat.prime_of_mem_primeFactors hq
    have mem := (squares q).mpr ⟨pp,hq2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    exact hout (Finset.mem_insert_of_mem mem)
  have hP (p) (hp : p∈P) : p.Prime ∧ 7≤p ∧ p%6=1 ∧ p%5≠4 ∧ p∉S := by
    obtain ⟨he,ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2,hm⟩ := Finset.mem_erase.mp he
    have ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp hm
    have pe := simp_exp p hm h2 ho
    have pm := simple p hm h2 pe
    have h3 : p≠3 := by intro h; subst p; exact ho (by simp [N])
    have hmod : p%3≠0 := by
      intro heq
      exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero heq)).symm
    have oddp := Nat.odd_iff.mp (pp.odd_of_ne_two h2)
    have pbig := pp.two_le
    have pf : p%5≠4 := by
      intro m
      apply nf
      apply Erdos1052H2R3.factor_dvd_n (d:=1) hn pp pn (by decide : Nat.Prime 5) (by decide)
      · simp [pe]
      · rw [pow_one,Nat.dvd_iff_mod_eq_zero]; omega
    exact ⟨pp,by omega,by omega,pf,fun h => ho (Finset.mem_insert_of_mem h)⟩
  have ap {p : ℕ} (hp : p∈P) : allowed p := by
    obtain ⟨he,ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨ntwo,hm⟩ := Finset.mem_erase.mp he
    exact allowed_of p hm ntwo (fun h => ho (by simp [N,h])) (fun h => ho (Finset.mem_insert_of_mem h))
  have E := kernel_balance hn (two_dvd_of_isUnitaryPerfect hn) simp_exp
  have hprime : ∀ p∈P, p.Prime ∧ p≠2 := fun p hp => ⟨(hP p hp).1,by have := (hP p hp).2.1; omega⟩
  have base : ∀ c : ℕ, c.Prime →
      c ∣ (∏ v∈(n.primeFactors.erase 2).filter (fun v => v∈N), v^n.factorization v) → c∈N := by
    intro c hc hd
    obtain ⟨v,hv,hcv⟩ := (hc.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hv',hvn⟩ := Finset.mem_filter.mp hv
    have vp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hv')
    have eq := (Nat.prime_dvd_prime_iff_eq hc vp).mp (hc.dvd_of_dvd_pow hcv)
    exact eq.symm ▸ hvn
  have hf := facts hprime base E
  obtain ⟨g,hg⟩ := exists_child N
  let L := P.filter fun q => g q∉P
  have ge {p} (hp:p∈P) (hn1:g p≠1) : g p∈P := by
    obtain ⟨hgp,hg2,hgN⟩ := (hg p).2.2.1 hn1
    exact hf.1 _ hgp hg2 hgN p hp (hg p).1
  have pbound := path_bound g w _ P rfl (fun p hp => by have := (hP p hp).2.1; omega) (by
    intro p hp hp'
    have cp := (hP _ hp').1
    have pp := (hP _ hp).1
    have le := two_mul_le cp (hprime _ hp').2 pp (hprime _ hp).2 (hg p).1
    have := cp.two_le
    omega) (by
    intro p hp q hq hgP eq
    have cprime := (hP _ hgP).1
    have hn1 := cprime.ne_one
    obtain ⟨_,h2,hN⟩ := (hg p).2.2.1 hn1
    exact hf.2.2.1 _ cprime h2 hN p hp q hq (hg p).1 (eq.symm ▸ (hg q).1)) (by
    intro p hp
    obtain ⟨pp,big,modd,modf,_⟩ := hP p hp
    exact start p pp big modd modf (ap hp)) (by
    intro p hp hgp
    obtain ⟨cp,cb,cm,cf,_⟩ := hP _ hgp
    obtain ⟨pp,pb,pm,pf,_⟩ := hP _ hp
    exact step _ p cp cb cm cf pp pb pm pf (hg p).1 (ap hgp) (ap hp))
  refine ⟨L,Finset.filter_subset _ _,?_,pbound⟩
  intro p hp
  obtain ⟨hpP,hnot⟩ := Finset.mem_filter.mp hp
  obtain ⟨pp,big,modd,modf,outsideS⟩ := hP p hpP
  have hg1 : g p=1 := by by_contra he; exact hnot (ge hpP he)
  refine ⟨pp,big,modd,modf,outsideS,ap hpP,?_⟩
  intro d dp dvd
  by_cases d2 : d=2
  · exact Or.inl d2
  · have H := (hg p).2.1 hg1 d dp d2 dvd
    have hd3 : d≠3 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd dvd; omega
    simpa [N,hd3,d2] using H

end NoFiveArbitrary

/- Unitary abundance and shared root-shift budgets for any repeated-prime set. -/

namespace NoFiveArbitrary
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

theorem general_abundance {n b : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (hb : 1≤b) (ha : b≤padicValNat 2 n)
    (squares : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (E : ℕ → ℕ) (hE : ∀ q∈S,E q≤n.factorization q) :
    2 ≤ (1+(1:ℚ)/2^b)*(4/3)*(∏ q∈S,(1+1/(q:ℚ)^E q))*
      ∏ p∈(n.primeFactors.erase 2).filter (fun p => p∉insert 3 S), (1+1/(p:ℚ)) := by
  classical
  let a := padicValNat 2 n
  let T := (n.primeFactors.erase 2).erase 3
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S)
  let f := fun p : ℕ => (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p
  have st : S⊆T := by
    intro q hq
    obtain ⟨qp,ntwo,dd⟩ := (squares q).mp hq
    have n3 : q≠3 := by
      rintro rfl
      have := (qp.pow_dvd_iff_le_factorization hn.2.ne').mp dd
      omega
    exact mem_erase.mpr ⟨n3,mem_erase.mpr ⟨ntwo,Nat.mem_primeFactors.mpr
      ⟨qp,dvd_trans (dvd_pow_self q (by decide : 2≠0)) dd,hn.2.ne'⟩⟩⟩
  have fs : T.filter (fun q => q∈S)=S := by ext q; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => st h)
  have fp : T.filter (fun q => q∉S)=P := by ext q; simp [T,P,and_left_comm,and_assoc,and_comm]
  have ff {q : ℕ} (qp : 1<q) : f q=1+1/(q:ℚ)^n.factorization q := by
    have pq : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
    dsimp [f]
    field_simp <;> ring
  have same {p} (hp : p∈P) : f p=1+1/(p:ℚ) := by
    obtain ⟨he,hout⟩ := mem_filter.mp hp
    obtain ⟨h2,hm⟩ := mem_erase.mp he
    have pp := Nat.prime_of_mem_primeFactors hm
    have e : n.factorization p=1 := by
      have pos := fact_pos hm
      by_contra hh
      exact hout (mem_insert_of_mem ((squares p).mpr
        ⟨pp,h2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩))
    rw [ff pp.one_lt,e,pow_one]
  have sb {q} (hq : q∈S) : f q≤1+1/(q:ℚ)^E q := by
    have qp := ((squares q).mp hq).1
    have g : (1:ℚ) ≤ q := by exact_mod_cast qp.one_lt.le
    rw [ff qp.one_lt]
    gcongr
    exact hE q hq
  have split := Finset.prod_filter_mul_prod_filter_not T (fun q => q∈S) f
  rw [fs,fp,Finset.prod_congr (s₂:=P) rfl (fun p hp => same hp)] at split
  have exactProd : 2 = (1+(1:ℚ)/2^a)*(4/3)*(∏ p∈T,f p) := by
    change 2 = (1+(1:ℚ)/2^a)*(4/3)*(∏ p∈(n.primeFactors.erase 2).erase 3,
      ((1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p))
    rw [Erdos1052H2R3.weight_R_eq hn h3]
    change 2 = (1+(1:ℚ)/2^a)*(4/3)*(3*2^(a-1)/(1+2^a))
    have aa : a=(a-1)+1 := by dsimp [a]; omega
    have pwr : (2:ℚ)^a = 2*(2:ℚ)^(a-1) := by nth_rw 1 [aa]; rw [pow_succ,mul_comm]
    rw [pwr]
    have pos : (0:ℚ)<2^(a-1) := by positivity
    field_simp <;> ring
  have bin : 1+(1:ℚ)/2^a ≤ 1+1/2^b := by have ba : b≤a := ha; gcongr <;> norm_num
  have rp : (∏ p∈S,f p)≤∏ p∈S,(1+1/(p:ℚ)^E p) :=
    prod_le_prod (fun _ _ => by dsimp [f]; positivity) (fun _ h => sb h)
  have pp : 0≤∏ p∈P,(1+1/(p:ℚ)) := prod_nonneg fun _ _ => by positivity
  have rr : 0≤∏ p∈S,f p := prod_nonneg fun _ _ => by dsimp [f]; positivity
  calc
    2 = _ := exactProd
    _ = (1+(1:ℚ)/2^a)*(4/3)*(∏ p∈S,f p)*(∏ p∈P,(1+1/(p:ℚ))) := by rw [←split]; ring
    _ ≤ _ := by gcongr

theorem root_budget {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (rp : r.Prime) (r2 : r≠2)
    (L : Finset ℕ) (sub : L⊆n.primeFactors) (simple : ∀ p∈L,n.factorization p=1) :
    ∑ p∈L,(p+1).factorization r ≤ n.factorization r := by
  have eq := congrArg (fun x : ℕ => x.factorization r) (prod_eq_two_mul hn)
  change (∏ p∈n.primeFactors, (1+p^n.factorization p)).factorization r=(2*n).factorization r at eq
  have nr2 : ¬r∣2 := fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nr2,zero_add] at eq
  calc
    _ = ∑ p∈L,(1+p^n.factorization p).factorization r := by
      apply sum_congr rfl
      intro p hp
      rw [simple p hp,pow_one,add_comm]
    _ ≤ ∑ p∈n.primeFactors,(1+p^n.factorization p).factorization r :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    _ = _ := eq

end NoFiveArbitrary

/- Divisibility and residue checks for finite certificates of impossible exponents. -/

namespace NoFiveSources
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos fact2_eq cop2 dvd_of_dvd_two_mul le_fact_of_sq)

structure Branch (n : ℕ) (S : Finset ℕ) : Prop where
  perf : Erdos1052.IsUnitaryPerfect n
  three : n.factorization 3=1
  five : ¬5∣n
  odd : padicValNat 2 n%2=1
  squares : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n

end NoFiveSources

/- The component restrictions used throughout the four-prime interval tree. -/

namespace NoFiveFour
open Finset NoFiveSources
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos two_src le_fact_of_sq)

theorem simple_of_out {n q : ℕ} {S : Finset ℕ} (h : Branch n S) (qp : q.Prime) (q2 : q≠2)
    (out : q∉S) (dq : q∣n) : n.factorization q=1 := by
  have pos := fact_pos (Nat.mem_primeFactors.mpr ⟨qp,dq,h.perf.2.ne'⟩)
  by_contra bad
  exact out ((h.squares q).mpr ⟨qp,q2,(qp.pow_dvd_iff_le_factorization h.perf.2.ne').mpr (by omega)⟩)

theorem repeat_data {n q : ℕ} {S : Finset ℕ} (h : Branch n S) (mem : q∈S) :
    q.Prime ∧ q∣n ∧ 2≤n.factorization q := by
  obtain ⟨pr,_,sq⟩ := (h.squares q).mp mem
  exact ⟨pr,(dvd_pow_self q (by decide : 2≠0)).trans sq,(pr.pow_dvd_iff_le_factorization h.perf.2.ne').mp sq⟩

theorem eleven {n : ℕ} {S : Finset ℕ} (h : Branch n S) (mem : 11∈S) :
    n.factorization 11=2 ∨ 4≤n.factorization 11 := by
  have ev := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_odd h.perf h.squares h.three h.odd).2.2.1 11 mem (by decide)
  have b := (repeat_data h mem).2.2
  omega

theorem seventeen {n : ℕ} {S : Finset ℕ} (h : Branch n S) (mem : 17∈S) : 4≤n.factorization 17 := by
  obtain ⟨qp,dq,ge⟩ := repeat_data h mem
  have ev := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_odd h.perf h.squares h.three h.odd).2.2.1 17 mem (by decide)
  by_contra bad
  have eq : n.factorization 17=2 := by omega
  exact h.five (Erdos1052H2R3.factor_dvd_n (d:=2) h.perf qp dq (by decide : Nat.Prime 5) (by decide)
    (by rw [eq]) (by decide))

set_option maxRecDepth 8192 in
theorem nineteen {n : ℕ} {S : Finset ℕ} (h : Branch n S) (mem : 19∈S)
    (out7 : 7∉S) (out13 : 13∉S) (out181 : 181∉S) : 4≤n.factorization 19 := by
  obtain ⟨qp,dq,ge⟩ := repeat_data h mem
  by_contra bad
  rcases (show n.factorization 19=3 ∨ n.factorization 19=2 by omega) with ex|ex
  · exact h.five (Erdos1052H2R3.factor_dvd_n (d:=1) h.perf qp dq (by decide : Nat.Prime 5) (by decide)
      (by rw [ex]) (by decide))
  have d181 := Erdos1052H2R3.factor_dvd_n (d:=2) h.perf qp dq (by decide : Nat.Prime 181) (by decide) (by rw [ex]) (by decide)
  have e181 := simple_of_out h (by decide : Nat.Prime 181) (by decide) out181 d181
  have d13 := Erdos1052H2R3.factor_dvd_n (d:=1) h.perf (by decide : Nat.Prime 181) d181
    (by decide : Nat.Prime 13) (by decide) (by rw [e181]) (by decide)
  have e13 := simple_of_out h (by decide : Nat.Prime 13) (by decide) out13 d13
  have both := two_src (c:=7) h.perf (Nat.mem_primeFactors.mpr ⟨by decide,d181,h.perf.2.ne'⟩)
    (Nat.mem_primeFactors.mpr ⟨by decide,d13,h.perf.2.ne'⟩) (by decide)
    (by rw [e181]; decide) (by rw [e13]; decide)
  have hi := le_fact_of_sq h.perf.2.ne' (by decide : Nat.Prime 7) (by decide) both
  exact out7 ((h.squares 7).mpr ⟨by decide,by decide,((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization h.perf.2.ne').mpr hi⟩)

theorem chain {n : ℕ} {S : Finset ℕ} (h : Branch n S) (m11 : 11∈S) (out31 : 31∉S)
    (out61 : 61∉S) (e11 : n.factorization 11=2) : n.factorization 61=1 ∧ n.factorization 31=1 ∧
    ∀ p∈n.primeFactors,n.factorization p=1 → (¬61∣p+1) ∧ (31∣p+1 → p=61) := by
  obtain ⟨qp,d11,_⟩ := repeat_data h m11
  have m := Nat.mem_primeFactors.mpr ⟨qp,d11,h.perf.2.ne'⟩
  have d61 := Erdos1052H2R3.factor_dvd_n (d:=2) h.perf qp d11 (by decide : Nat.Prime 61) (by decide) (by rw [e11]) (by decide)
  have e61 := simple_of_out h (by decide : Nat.Prime 61) (by decide) out61 d61
  have d31 := Erdos1052H2R3.factor_dvd_n (d:=1) h.perf (by decide : Nat.Prime 61) d61 (by decide : Nat.Prime 31)
    (by decide) (by rw [e61]) (by decide)
  have e31 := simple_of_out h (by decide : Nat.Prime 31) (by decide) out31 d31
  refine ⟨e61,e31,?_⟩
  intro p hp ex
  constructor
  · intro dv
    have neq : 11≠p := by rintro rfl; omega
    have sq := two_src (c:=61) h.perf m hp neq (by rw [e11]; decide) (by simpa [ex,Nat.add_comm] using dv)
    have := le_fact_of_sq h.perf.2.ne' (by decide : Nat.Prime 61) (by decide) sq
    omega
  · intro dv
    by_contra neq
    have sq := two_src (c:=31) h.perf (Nat.mem_primeFactors.mpr ⟨by decide,d61,h.perf.2.ne'⟩) hp
      (fun eq => neq eq.symm) (by rw [e61]; decide) (by simpa [ex,Nat.add_comm] using dv)
    have := le_fact_of_sq h.perf.2.ne' (by decide : Nat.Prime 31) (by decide) sq
    omega

end NoFiveFour

/- Reciprocal mass and the geometric remainder for four sorted prime slots. -/

namespace NoFiveFour
open Finset
abbrev Index := NoFiveGrid.Index × ℕ

def cell (r z t u : ℕ) (v : Index) : ℕ := NoFiveGrid.cell r z t v.1 * u^v.2

def mass (r z t u : ℕ) : ℚ := NoFiveGrid.mass r z t * ((u:ℚ)/(u-1))

theorem total (F : Finset Index) {r z t u : ℕ}
    (hr : 2≤r) (hz : 2≤z) (ht : 2≤t) (hu : 2≤u) :
    ∑ v∈F, (1:ℚ)/(cell r z t u v) ≤ mass r z t u := by
  have pu : (1:ℚ)<u := by exact_mod_cast hu
  let f := fun v : NoFiveGrid.Index => (1:ℚ)/NoFiveGrid.cell r z t v
  let g := fun j : ℕ => (1/(u:ℚ))^j
  have cover := NoFiveThirdTail.product_of_projection_sums F f g
    (fun _ => by dsimp [f]; positivity) (fun _ => by dsimp [g]; positivity)
  have a := NoFiveGrid.total (F.image Prod.fst) hr hz ht
  have b := NoFive.geometric_sum (x:=(1/(u:ℚ))) (by positivity)
    ((div_lt_one (by positivity)).mpr pu) (F.image Prod.snd).card (F.image Prod.snd) 0 rfl (fun _ _ => Nat.zero_le _)
  rw [pow_zero] at b
  have ident : (1:ℚ)/(1-1/(u:ℚ))=(u:ℚ)/(u-1) := by
    field_simp [ne_of_gt (by linarith : (0:ℚ)<u),ne_of_gt (by linarith : (0:ℚ)<u-1)]
  rw [ident] at b
  have pos : 0≤NoFiveGrid.mass r z t := by
    have rp : (1:ℚ)<r := by exact_mod_cast hr
    have zp : (1:ℚ)<z := by exact_mod_cast hz
    have tp : (1:ℚ)<t := by exact_mod_cast ht
    unfold NoFiveGrid.mass
    positivity
  have final := cover.trans (mul_le_mul a b (sum_nonneg fun _ _ => by dsimp [g]; positivity) pos)
  have eq : (∑ v∈F,(1:ℚ)/cell r z t u v) = ∑ v∈F,f v.1*g v.2 := by
    apply sum_congr rfl
    intro v _
    simp only [cell,f,g,Nat.cast_mul,Nat.cast_pow,div_pow,one_pow]
    ring
  rw [eq]
  exact final

theorem product {r z t u : ℕ} (hr : 2≤r) (hz : 2≤z) (ht : 2≤t) (hu : 2≤u)
    (F U : Finset Index) (w cap : Index → ℚ)
    (lo : ∀ v∈F,1≤w v) (cl : ∀ v∈U,1≤cap v)
    (inside : ∀ v∈F,v∈U → w v≤cap v)
    (outside : ∀ v∈F,v∉U → w v-1≤4*((1:ℚ)/cell r z t u v))
    (small : 4*(mass r z t u - ∑ v∈U,(1:ℚ)/cell r z t u v)<1) :
    ∏ v∈F,w v ≤ (∏ v∈U,cap v)/(1-4*(mass r z t u-∑ v∈U,(1:ℚ)/cell r z t u v)) :=
  NoFiveGrid.grid_bound F U w cap _ _ (fun V => total V hr hz ht hu) lo cl inside outside small

end NoFiveFour

/- Sparse tables for path weights. Each row certifies all possible children
below its own cutoff. Above it, the universal path envelope suffices. -/

namespace NoFiveFourWeights
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti B_step one_add_le_B two_mul_le)

structure Row where
  key : ℕ
  value : ℚ
  stop : ℕ
  deriving DecidableEq

inductive Table where
  | empty : Table
  | node (row : Row) (left right : Table) : Table

def Table.get (p : ℕ) : Table → Option Row
  | .empty => none
  | .node a l r => if p=a.key then some a else if p<a.key then l.get p else r.get p

theorem Table.found_key {p : ℕ} {T : Table} {v : Row} (h : T.get p=some v) : p=v.key := by
  induction T with
  | empty => simp [Table.get] at h
  | node a l r hl hr =>
    simp only [Table.get] at h
    split at h
    next eq => cases h; exact eq
    split at h <;> first | exact hl h | exact hr h

def Table.all (f : Row→Bool) : Table → Bool
  | .empty => true
  | .node a l r => f a && l.all f && r.all f

theorem Table.of_all {p : ℕ} {T : Table} {v : Row} {f : Row→Bool}
    (h : T.all f) (found : T.get p=some v) : f v := by
  induction T with
  | empty => simp [Table.get] at found
  | node a l r hl hr =>
    simp only [Table.all,Bool.and_eq_true] at h
    simp only [Table.get] at found
    split at found
    · cases found; exact h.1.1
    split at found <;> first | exact hl h.1.2 found | exact hr h.2 found

def allRows : Table :=
  (.node ⟨6007,111148/111129,444517⟩ (.node ⟨1783,60656/60621,121243⟩ (.node ⟨631,78052/77925,44530⟩ (.node ⟨241,11858/11805,5904⟩ (.node ⟨103,5408/5349,1530⟩ (.node ⟨43,2816/2745,786⟩ (.node ⟨31,14336/13635,109⟩ (.node ⟨13,5824/5349,183⟩ (.node ⟨7,6656/5349,24⟩ .empty .empty) .empty) (.node ⟨37,27664/26541,136⟩ .empty .empty)) (.node ⟨73,26936/26541,1714⟩ (.node ⟨67,335104/329625,1198⟩ (.node ⟨61,13888/13635,942⟩ .empty .empty) .empty) (.node ⟨97,686/675,339⟩ .empty .empty))) (.node ⟨181,32032/31833,2770⟩ (.node ⟨157,80896/80091,548⟩ (.node ⟨151,7448/7395,3699⟩ (.node ⟨127,832/825,3301⟩ .empty .empty) .empty) (.node ⟨163,28864/28665,2494⟩ .empty .empty)) (.node ⟨211,1961/1947,821⟩ (.node ⟨193,679/675,2701⟩ .empty .empty) (.node ⟨223,60928/60621,3466⟩ .empty .empty)))) (.node ⟨463,61712/61569,12315⟩ (.node ⟨313,80384/80091,4331⟩ (.node ⟨283,49984/49803,19923⟩ (.node ⟨277,27244/27135,4935⟩ (.node ⟨271,28288/28125,955⟩ .empty .empty) .empty) (.node ⟨307,52976/52707,1088⟩ .empty .empty)) (.node ⟨373,34034/33939,16971⟩ (.node ⟨367,16192/16125,1404⟩ (.node ⟨331,4648/4623,842⟩ .empty .empty) .empty) (.node ⟨421,7807/7788,31153⟩ .empty .empty))) (.node ⟨577,64736/64563,2118⟩ (.node ⟨541,28184/28125,8037⟩ (.node ⟨523,29344/29283,11715⟩ (.node ⟨487,13664/13635,27271⟩ .empty .empty) .empty) (.node ⟨547,24112/24045,2092⟩ .empty .empty)) (.node ⟨607,4256/4245,2124⟩ (.node ⟨601,2752/2745,2262⟩ .empty .empty) (.node ⟨613,52804/52707,9585⟩ .empty .empty))))) (.node ⟨1213,4249/4245,16981⟩ (.node ⟨967,616/615,3384⟩ (.node ⟨751,111296/111129,11699⟩ (.node ⟨691,35984/35901,2318⟩ (.node ⟨661,4634/4623,2313⟩ (.node ⟨643,31556/31503,15753⟩ .empty .empty) .empty) (.node ⟨733,16148/16125,32251⟩ .empty .empty)) (.node ⟨853,27328/27291,10918⟩ (.node ⟨823,5356/5349,21397⟩ (.node ⟨811,103936/103731,2696⟩ .empty .empty) .empty) (.node ⟨937,330176/329625,3314⟩ .empty .empty))) (.node ⟨1087,243712/243471,28645⟩ (.node ⟨1033,33088/33051,13222⟩ (.node ⟨1021,26572/26541,10618⟩ (.node ⟨991,868/867,13873⟩ .empty .empty) .empty) (.node ⟨1063,23408/23385,46771⟩ .empty .empty)) (.node ⟨1153,64624/64563,25827⟩ (.node ⟨1093,24068/24045,48091⟩ .empty .empty) (.node ⟨1201,19232/19215,38431⟩ .empty .empty)))) (.node ⟨1471,82432/82371,32950⟩ (.node ⟨1321,4627/4623,18493⟩ (.node ⟨1297,134992/134829,4572⟩ (.node ⟨1291,6137/6132,49057⟩ (.node ⟨1231,27104/27081,54163⟩ .empty .empty) .empty) (.node ⟨1303,28688/28665,57331⟩ .empty .empty)) (.node ⟨1423,1246/1245,19921⟩ (.node ⟨1381,35932/35901,14362⟩ (.node ⟨1327,8632/8625,34501⟩ .empty .empty) .empty) (.node ⟨1447,31856/31833,63667⟩ .empty .empty))) (.node ⟨1627,1036/1035,5694⟩ (.node ⟨1597,10387/10380,41521⟩ (.node ⟨1567,482944/482613,41968⟩ (.node ⟨1543,1351/1350,21601⟩ .empty .empty) .empty) (.node ⟨1621,103808/103731,15960⟩ .empty .empty)) (.node ⟨1747,27968/27951,55903⟩ (.node ⟨1693,1573/1572,44017⟩ .empty .empty) (.node ⟨1777,1651/1650,46201⟩ .empty .empty)))))) (.node ⟨3607,2296/2295,12624⟩ (.node ⟨2593,134888/134829,38524⟩ (.node ⟨2221,17776/17763,7107⟩ (.node ⟨1951,101504/101445,28986⟩ (.node ⟨1873,329824/329625,28665⟩ (.node ⟨1861,8246/8241,28845⟩ (.node ⟨1801,46852/46821,18730⟩ .empty .empty) .empty) (.node ⟨1933,6769/6765,27061⟩ .empty .empty)) (.node ⟨2161,7567/7563,30253⟩ (.node ⟨2143,13936/13929,55717⟩ (.node ⟨2113,7399/7395,29581⟩ .empty .empty) .empty) (.node ⟨2203,70528/70491,28198⟩ .empty .empty))) (.node ⟨2383,52448/52425,104851⟩ (.node ⟨2311,64736/64683,5176⟩ (.node ⟨2293,14911/14904,59617⟩ (.node ⟨2281,15974/15963,7983⟩ .empty .empty) .empty) (.node ⟨2377,43993/43974,175897⟩ .empty .empty)) (.node ⟨2503,80128/80091,32038⟩ (.node ⟨2437,15847/15840,63361⟩ .empty .empty) (.node ⟨2551,1624/1623,8928⟩ .empty .empty)))) (.node ⟨3253,11389/11385,45541⟩ (.node ⟨2767,2422/2421,38737⟩ (.node ⟨2683,4697/4695,37561⟩ (.node ⟨2671,5177/5175,165601⟩ (.node ⟨2617,20944/20931,8374⟩ .empty .empty) .empty) (.node ⟨2713,17641/17634,70537⟩ .empty .empty)) (.node ⟨3001,10507/10503,42013⟩ (.node ⟨2887,46208/46191,92383⟩ (.node ⟨2851,19964/19953,9978⟩ .empty .empty) .empty) (.node ⟨3121,162344/162285,46369⟩ .empty .empty))) (.node ⟨3391,23744/23733,11868⟩ (.node ⟨3361,31939/31929,127717⟩ (.node ⟨3343,15884/15879,127033⟩ (.node ⟨3331,23324/23313,11658⟩ .empty .empty) .empty) (.node ⟨3373,11809/11805,47221⟩ .empty .empty)) (.node ⟨3571,6251/6249,49993⟩ (.node ⟨3433,75548/75525,151051⟩ .empty .empty) (.node ⟨3583,448000896/447859375,54219⟩ .empty .empty))))) (.node ⟨4663,102608/102585,205171⟩ (.node ⟨4231,67712/67683,10414⟩ (.node ⟨3877,27146/27135,13569⟩ (.node ⟨3697,70262/70233,14048⟩ (.node ⟨3673,117568/117531,47014⟩ (.node ⟨3637,23647/23640,94561⟩ .empty .empty) .empty) (.node ⟨3853,84788/84765,169531⟩ .empty .empty)) (.node ⟨4027,28196/28185,14094⟩ (.node ⟨3967,31744/31731,12694⟩ (.node ⟨3943,15776/15771,31543⟩ .empty .empty) .empty) (.node ⟨4201,92444/92421,184843⟩ .empty .empty))) (.node ⟨4561,15967/15963,63853⟩ (.node ⟨4447,35584/35571,14230⟩ (.node ⟨4441,17768/17763,35527⟩ (.node ⟨4327,28132/28125,112501⟩ .empty .empty) .empty) (.node ⟨4483,17936/17931,35863⟩ .empty .empty)) (.node ⟨4621,64708/64683,11762⟩ (.node ⟨4597,71269/71253,285013⟩ .empty .empty) (.node ⟨4657,30277/30270,121081⟩ .empty .empty)))) (.node ⟨5323,9317/9315,74521⟩ (.node ⟨5023,4396/4395,70321⟩ (.node ⟨4903,52718/52707,421657⟩ (.node ⟨4831,212608/212541,18483⟩ (.node ⟨4801,148862/148815,18603⟩ .empty .empty) .empty) (.node ⟨4987,279328/279243,19260⟩ .empty .empty)) (.node ⟨5233,20936/20931,41863⟩ (.node ⟨5167,98192/98163,19634⟩ (.node ⟨5101,17857/17853,71413⟩ .empty .empty) .empty) (.node ⟨5281,84512/84495,168991⟩ .empty .empty))) (.node ⟨5791,23168/23163,46327⟩ (.node ⟨5701,19957/19953,79813⟩ (.node ⟨5623,22496/22491,44983⟩ (.node ⟨5503,4816/4815,77041⟩ .empty .empty) .empty) (.node ⟨5737,20083/20079,80317⟩ .empty .empty)) (.node ⟨5851,46816/46803,18723⟩ (.node ⟨5821,23288/23283,46567⟩ .empty .empty) (.node ⟨5881,20587/20583,82333⟩ .empty .empty))))))) (.node ⟨13183,52736/52731,105463⟩ (.node ⟨9511,8323/8322,133153⟩ (.node ⟨7753,27139/27135,108541⟩ (.node ⟨6907,12089/12087,96697⟩ (.node ⟨6481,61579/61569,246277⟩ (.node ⟨6247,137456/137433,274867⟩ (.node ⟨6163,29279/29274,234193⟩ (.node ⟨6067,133496/133473,266947⟩ .empty .empty) .empty) (.node ⟨6271,43904/43893,21948⟩ .empty .empty)) (.node ⟨6781,23737/23733,94933⟩ (.node ⟨6763,43966/43959,175837⟩ (.node ⟨6661,23317/23313,93253⟩ .empty .empty) .empty) (.node ⟨6823,27296/27291,54583⟩ .empty .empty))) (.node ⟨7321,29288/29283,58567⟩ (.node ⟨7207,201824/201795,403591⟩ (.node ⟨6991,27968/27963,55927⟩ (.node ⟨6961,306328/306261,26633⟩ .empty .empty) .empty) (.node ⟨7213,25249/25245,100981⟩ .empty .empty)) (.node ⟨7573,212072/212043,424087⟩ (.node ⟨7393,70243/70233,280933⟩ .empty .empty) (.node ⟨7687,53816/53805,26904⟩ .empty .empty)))) (.node ⟨8581,137312/137295,274591⟩ (.node ⟨8167,26546/26541,30334⟩ (.node ⟨7963,31856/31851,63703⟩ (.node ⟨7933,31736/31731,63463⟩ (.node ⟨7927,6937/6936,110977⟩ .empty .empty) .empty) (.node ⟨8053,28189/28185,112741⟩ .empty .empty)) (.node ⟨8431,33728/33723,67447⟩ (.node ⟨8263,33056/33051,66103⟩ (.node ⟨8191,155648/155619,31125⟩ .empty .empty) .empty) (.node ⟨8461,67696/67683,27075⟩ .empty .empty))) (.node ⟨9001,31507/31503,126013⟩ (.node ⟨8887,248864/248835,497671⟩ (.node ⟨8647,60536/60525,30264⟩ (.node ⟨8623,7546/7545,120721⟩ .empty .empty) .empty) (.node ⟨8893,35576/35571,71143⟩ .empty .empty)) (.node ⟨9241,64694/64683,32343⟩ (.node ⟨9043,15827/15825,126601⟩ .empty .empty) (.node ⟨9343,60736/60729,242917⟩ .empty .empty))))) (.node ⟨11131,19481/19479,155833⟩ (.node ⟨10567,9247/9246,147937⟩ (.node ⟨9973,279272/279243,558487⟩ (.node ⟨9661,212564/212541,425083⟩ (.node ⟨9613,33649/33645,134581⟩ (.node ⟨9601,148831/148815,595261⟩ .empty .empty) .empty) (.node ⟨9697,33943/33939,135757⟩ .empty .empty)) (.node ⟨10333,98173/98163,392653⟩ (.node ⟨10267,71876/71865,35934⟩ (.node ⟨10111,8848/8847,141553⟩ .empty .empty) .empty) (.node ⟨10513,99883/99873,399493⟩ .empty .empty))) (.node ⟨10987,19229/19227,153817⟩ (.node ⟨10753,69901/69894,279577⟩ (.node ⟨10687,171008/170991,341983⟩ (.node ⟨10657,85264/85251,34102⟩ .empty .empty) .empty) (.node ⟨10903,43616/43611,87223⟩ .empty .empty)) (.node ⟨11071,177152/177135,354271⟩ (.node ⟨11047,35906/35901,41031⟩ .empty .empty) (.node ⟨11083,44336/44331,88663⟩ .empty .empty)))) (.node ⟨12037,337064/337035,674071⟩ (.node ⟨11551,54872/54867,438937⟩ (.node ⟨11467,74542/74535,298141⟩ (.node ⟨11383,9961/9960,159361⟩ (.node ⟨11287,36686/36681,41923⟩ .empty .empty) .empty) (.node ⟨11527,92224/92211,36886⟩ .empty .empty)) (.node ⟨11971,20951/20949,167593⟩ (.node ⟨11701,46808/46803,93607⟩ (.node ⟨11593,110143/110133,440533⟩ .empty .empty) .empty) (.node ⟨12007,78052/78045,312181⟩ .empty .empty))) (.node ⟨12967,103744/103731,41494⟩ (.node ⟨12511,59432/59427,475417⟩ (.node ⟨12451,49808/49803,99607⟩ (.node ⟨12343,10801/10800,172801⟩ .empty .empty) .empty) (.node ⟨12541,43897/43893,175573⟩ .empty .empty)) (.node ⟨13063,84916/84909,339637⟩ (.node ⟨13033,12103/12102,338857⟩ .empty .empty) (.node ⟨13147,249812/249783,49958⟩ .empty .empty)))))) (.node ⟨19207,16807/16806,268897⟩ (.node ⟨16183,15028/15027,420757⟩ (.node ⟨14887,57691/57687,922993⟩ (.node ⟨13921,306284/306261,612523⟩ (.node ⟨13687,301136/301113,602227⟩ (.node ⟨13567,88192/88185,352741⟩ (.node ⟨13327,12376/12375,346501⟩ .empty .empty) .empty) (.node ⟨13903,66044/66039,528313⟩ .empty .empty)) (.node ⟨14431,13981/13980,894721⟩ (.node ⟨14407,46826/46821,53511⟩ (.node ⟨14173,56696/56691,113383⟩ .empty .empty) .empty) (.node ⟨14551,909501819/909406250,55002⟩ .empty .empty))) (.node ⟨15607,101452/101445,405781⟩ (.node ⟨15373,53809/53805,215221⟩ (.node ⟨15217,243488/243471,486943⟩ (.node ⟨14983,329648/329625,659251⟩ .empty .empty) .empty) (.node ⟨15583,101296/101289,405157⟩ .empty .empty)) (.node ⟨16111,76532/76527,612217⟩ (.node ⟨15823,63296/63291,126583⟩ .empty .empty) (.node ⟨16141,64568/64563,129127⟩ .empty .empty)))) (.node ⟨17293,60529/60525,242101⟩ (.node ⟨16903,14791/14790,236641⟩ (.node ⟨16411,28721/28719,229753⟩ (.node ⟨16381,155629/155619,622477⟩ (.node ⟨16333,106171/106164,424657⟩ .empty .empty) .empty) (.node ⟨16567,107692/107685,430741⟩ .empty .empty)) (.node ⟨17167,377696/377673,755347⟩ (.node ⟨16927,110032/110025,440101⟩ (.node ⟨16921,67688/67683,135367⟩ .empty .empty) .empty) (.node ⟨17203,68816/68811,137623⟩ .empty .empty))) (.node ⟨18223,15946/15945,255121⟩ (.node ⟨17791,71168/71163,142327⟩ (.node ⟨17623,70496/70491,140983⟩ (.node ⟨17383,15211/15210,243361⟩ .empty .empty) .empty) (.node ⟨18127,15862/15861,253777⟩ .empty .empty)) (.node ⟨18523,32417/32415,259321⟩ (.node ⟨18481,64687/64683,258733⟩ .empty .empty) (.node ⟨19183,16786/16785,268561⟩ .empty .empty))))) (.node ⟨23977,155857/155850,623401⟩ (.node ⟨21487,139672/139665,558661⟩ (.node ⟨20533,71869/71865,287461⟩ (.node ⟨20023,80096/80091,160183⟩ (.node ⟨19927,129532/129525,518101⟩ (.node ⟨19843,128986/128979,515917⟩ .empty .empty) .empty) (.node ⟨20101,80408/80403,160807⟩ .empty .empty)) (.node ⟨21247,18592/18591,297457⟩ (.node ⟨20743,134836/134829,539317⟩ (.node ⟨20593,82376/82371,164743⟩ .empty .empty) .empty) (.node ⟨21313,85256/85251,170503⟩ .empty .empty))) (.node ⟨22381,78337/78333,313333⟩ (.node ⟨22153,88616/88611,177223⟩ (.node ⟨22093,143611/143604,574417⟩ (.node ⟨21937,482636/482613,965227⟩ .empty .empty) .empty) (.node ⟨22303,19516/19515,312241⟩ .empty .empty)) (.node ⟨23053,92216/92211,184423⟩ (.node ⟨22573,146731/146724,586897⟩ .empty .empty) (.node ⟨23473,82159/82155,328621⟩ .empty .empty)))) (.node ⟨26713,93499/93495,373981⟩ (.node ⟨25087,21952/21951,351217⟩ (.node ⟨24877,23101/23100,646801⟩ (.node ⟨24547,42959/42957,343657⟩ (.node ⟨24007,1500503001/1500437500,1000001⟩ .empty .empty) .empty) (.node ⟨24967,162292/162285,649141⟩ .empty .empty)) (.node ⟨26053,24193/24192,677377⟩ (.node ⟨25933,103736/103731,207463⟩ .empty .empty) (.node ⟨26293,249793/249783,999133⟩ .empty .empty))) (.node ⟨28663,1791503583/1791437500,1000001⟩ (.node ⟨27847,181012/181005,724021⟩ (.node ⟨27763,3470506941/3470375000,1000001⟩ (.node ⟨27631,110528/110523,221047⟩ .empty .empty) .empty) (.node ⟨28627,186082/186075,744301⟩ .empty .empty)) (.node ⟨29101,7275514551/7275250000,1000001⟩ (.node ⟨28813,187291/187284,749137⟩ .empty .empty) (.node ⟨29383,117536/117531,235063⟩ .empty .empty))))))))

def skipRows : Table :=
  (.node ⟨4327,28132/28125,112501⟩ (.node ⟨937,330176/329625,3314⟩ (.node ⟨337,37856/37683,1237⟩ (.node ⟨103,5408/5349,1530⟩ (.node ⟨61,13888/13635,942⟩ (.node ⟨37,27664/26541,136⟩ (.node ⟨31,14336/13635,109⟩ (.node ⟨7,784/675,124⟩ .empty .empty) .empty) (.node ⟨43,2816/2745,786⟩ .empty .empty)) (.node ⟨73,26936/26541,1714⟩ (.node ⟨67,335104/329625,1198⟩ .empty .empty) (.node ⟨97,686/675,339⟩ .empty .empty))) (.node ⟨223,60928/60621,3466⟩ (.node ⟨181,32032/31833,2770⟩ (.node ⟨151,7448/7395,3699⟩ (.node ⟨127,832/825,3301⟩ .empty .empty) .empty) (.node ⟨193,679/675,2701⟩ .empty .empty)) (.node ⟨271,28288/28125,955⟩ (.node ⟨241,11858/11805,5904⟩ .empty .empty) (.node ⟨307,52976/52707,1088⟩ .empty .empty)))) (.node ⟨607,4256/4245,2124⟩ (.node ⟨541,28184/28125,8037⟩ (.node ⟨463,61712/61569,12315⟩ (.node ⟨373,34034/33939,16971⟩ (.node ⟨367,16192/16125,1404⟩ .empty .empty) .empty) (.node ⟨487,13664/13635,27271⟩ .empty .empty)) (.node ⟨577,64736/64563,2118⟩ (.node ⟨571,3328/3321,5622⟩ .empty .empty) (.node ⟨601,2752/2745,2262⟩ .empty .empty))) (.node ⟨733,16148/16125,32251⟩ (.node ⟨673,37744/37683,15075⟩ (.node ⟨613,52804/52707,9585⟩ .empty .empty) (.node ⟨727,81536/81363,2669⟩ .empty .empty)) (.node ⟨853,27328/27291,10918⟩ (.node ⟨823,5356/5349,21397⟩ .empty .empty) (.node ⟨883,19448/19425,38851⟩ .empty .empty))))) (.node ⟨1747,27968/27951,55903⟩ (.node ⟨1291,6137/6132,49057⟩ (.node ⟨1153,64624/64563,25827⟩ (.node ⟨1021,26572/26541,10618⟩ (.node ⟨991,868/867,13873⟩ (.node ⟨967,616/615,3384⟩ .empty .empty) .empty) (.node ⟨1087,243712/243471,28645⟩ .empty .empty)) (.node ⟨1213,4249/4245,16981⟩ (.node ⟨1201,19232/19215,38431⟩ .empty .empty) (.node ⟨1231,27104/27081,54163⟩ .empty .empty))) (.node ⟨1543,1351/1350,21601⟩ (.node ⟨1453,81424/81363,32547⟩ (.node ⟨1447,31856/31833,63667⟩ .empty .empty) (.node ⟨1471,82432/82371,32950⟩ .empty .empty)) (.node ⟨1663,10816/10809,43237⟩ (.node ⟨1567,482944/482613,41968⟩ .empty .empty) (.node ⟨1693,1573/1572,44017⟩ .empty .empty)))) (.node ⟨2551,1624/1623,8928⟩ (.node ⟨2113,7399/7395,29581⟩ (.node ⟨1873,329824/329625,28665⟩ (.node ⟨1783,60656/60621,121243⟩ (.node ⟨1777,1651/1650,46201⟩ .empty .empty) .empty) (.node ⟨1933,6769/6765,27061⟩ .empty .empty)) (.node ⟨2287,4433/4431,141793⟩ (.node ⟨2203,70528/70491,28198⟩ .empty .empty) (.node ⟨2311,64736/64683,5176⟩ .empty .empty))) (.node ⟨3373,11809/11805,47221⟩ (.node ⟨3121,162344/162285,46369⟩ (.node ⟨2887,46208/46191,92383⟩ .empty .empty) (.node ⟨3343,15884/15879,127033⟩ .empty .empty)) (.node ⟨4003,7007/7005,56041⟩ (.node ⟨3583,448000896/447859375,54219⟩ .empty .empty) (.node ⟨4231,67712/67683,10414⟩ .empty .empty)))))) (.node ⟨11491,10816/10815,367711⟩ (.node ⟨7573,212072/212043,424087⟩ (.node ⟨5167,98192/98163,19634⟩ (.node ⟨4801,148862/148815,18603⟩ (.node ⟨4621,64708/64683,11762⟩ (.node ⟨4597,71269/71253,285013⟩ (.node ⟨4567,36544/36531,14614⟩ .empty .empty) .empty) (.node ⟨4783,51428/51417,411337⟩ .empty .empty)) (.node ⟨4903,52718/52707,421657⟩ (.node ⟨4861,184756/184689,12739⟩ .empty .empty) (.node ⟨5101,17857/17853,71413⟩ .empty .empty))) (.node ⟨6421,199082/199035,24881⟩ (.node ⟨5407,86528/86511,173023⟩ (.node ⟨5323,9317/9315,74521⟩ .empty .empty) (.node ⟨6271,43904/43893,21948⟩ .empty .empty)) (.node ⟨6823,27296/27291,54583⟩ (.node ⟨6481,61579/61569,246277⟩ .empty .empty) (.node ⟨6991,27968/27963,55927⟩ .empty .empty)))) (.node ⟨9241,64694/64683,32343⟩ (.node ⟨8581,137312/137295,274591⟩ (.node ⟨8191,155648/155619,31125⟩ (.node ⟨8167,26546/26541,30334⟩ (.node ⟨7927,6937/6936,110977⟩ .empty .empty) .empty) (.node ⟨8461,67696/67683,27075⟩ .empty .empty)) (.node ⟨9133,36536/36531,73063⟩ (.node ⟨8623,7546/7545,120721⟩ .empty .empty) (.node ⟨9151,5632/5631,29283⟩ .empty .empty))) (.node ⟨9697,33943/33939,135757⟩ (.node ⟨9463,37856/37851,75703⟩ (.node ⟨9421,37688/37683,75367⟩ .empty .empty) (.node ⟨9601,148831/148815,595261⟩ .empty .empty)) (.node ⟨10333,98173/98163,392653⟩ (.node ⟨9721,184718/184689,36939⟩ .empty .empty) (.node ⟨10867,10582/10581,804157⟩ .empty .empty))))) (.node ⟨16903,14791/14790,236641⟩ (.node ⟨14983,329648/329625,659251⟩ (.node ⟨12583,11011/11010,176161⟩ (.node ⟨12343,10801/10800,172801⟩ (.node ⟨12037,337064/337035,674071⟩ (.node ⟨11551,54872/54867,438937⟩ .empty .empty) .empty) (.node ⟨12541,43897/43893,175573⟩ .empty .empty)) (.node ⟨14143,56576/56571,113143⟩ (.node ⟨12841,199051/199035,796141⟩ .empty .empty) (.node ⟨14173,56696/56691,113383⟩ .empty .empty))) (.node ⟨16333,106171/106164,424657⟩ (.node ⟨15583,101296/101289,405157⟩ (.node ⟨15217,243488/243471,486943⟩ .empty .empty) (.node ⟨16141,64568/64563,129127⟩ .empty .empty)) (.node ⟨16411,28721/28719,229753⟩ (.node ⟨16381,155629/155619,622477⟩ .empty .empty) (.node ⟨16561,4140508281/4140250000,1000001⟩ .empty .empty)))) (.node ⟨20341,81368/81363,162727⟩ (.node ⟨18481,64687/64683,258733⟩ (.node ⟨17623,70496/70491,140983⟩ (.node ⟨16927,110032/110025,440101⟩ (.node ⟨16921,67688/67683,135367⟩ .empty .empty) .empty) (.node ⟨18301,73208/73203,146407⟩ .empty .empty)) (.node ⟨19441,184699/184689,738757⟩ (.node ⟨19207,16807/16806,268897⟩ .empty .empty) (.node ⟨19447,17017/17016,272257⟩ .empty .empty))) (.node ⟨24877,23101/23100,646801⟩ (.node ⟨21937,482636/482613,965227⟩ (.node ⟨20593,82376/82371,164743⟩ .empty .empty) (.node ⟨24547,42959/42957,343657⟩ .empty .empty)) (.node ⟨25087,21952/21951,351217⟩ (.node ⟨24967,162292/162285,649141⟩ .empty .empty) (.node ⟨28663,1791503583/1791437500,1000001⟩ .empty .empty)))))))


def table (skip : Bool) : Table := if skip then skipRows else allRows
def env (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def weight (skip : Bool) (p : ℕ) : ℚ :=
  match (table skip).get p with
  | none => env p
  | some row => row.value

def ok (skip : Bool) (p : ℕ) : Bool :=
  decide (7≤p ∧ p%6=1 ∧ p%5≠4 ∧ (skip=true → p≠13)) &&
    [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251].all (fun d => decide (p=d ∨ p%d≠0))

theorem ok_prime {skip : Bool} {p : ℕ} (pr : p.Prime) (pb : 7≤p) (pm : p%6=1)
    (pf : p%5≠4) (out : skip=true → p≠13) : ok skip p := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨pb,pm,pf,out⟩,?_⟩
  intro q hq
  have gt : ([5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ).all (fun q => decide (1<q)) := by decide
  have big := of_decide_eq_true (List.all_eq_true.mp gt q hq)
  by_cases eq : p=q
  · exact Or.inl eq
  · right
    intro h
    have := (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero h)
    omega

def test (skip : Bool) (a : Row) : Bool :=
  decide (2≤a.stop ∧ 1+1/(a.key:ℚ)≤a.value ∧ a.value≤env a.key ∧
    (1+1/(a.key:ℚ))*env a.stop≤a.value ∧
    ∀ j : Fin (a.stop/(6*a.key)+1),
      let p := (6*j.val+2)*a.key-1
      p<a.stop → ok skip p → (1+1/(a.key:ℚ))*weight skip p≤a.value)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem all_pass : (table false).all (test false) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem skip_pass : (table true).all (test true) := by decide +kernel

theorem bounds {skip : Bool} {c : ℕ} (hb : 7≤c) :
    1+1/(c:ℚ)≤weight skip c ∧ weight skip c≤env c := by
  have all : (table skip).all (test skip) := by cases skip <;> first | exact all_pass | exact skip_pass
  cases hh : (table skip).get c with
  | none =>
    simp only [weight,hh]
    exact ⟨one_add_le_B (by omega),le_rfl⟩
  | some a =>
    have row := Table.of_all all hh
    have key := Table.found_key hh
    simp only [test,decide_eq_true_eq,←key] at row
    exact ⟨by simpa [weight,hh] using row.2.1,by simpa [weight,hh] using row.2.2.1⟩

theorem step {skip : Bool} {c p : ℕ} (cp : c.Prime) (cb : 7≤c) (cm : c%6=1)
    (pp : p.Prime) (pb : 7≤p) (pm : p%6=1) (div : c∣p+1) (op : ok skip p) :
    (1+1/(c:ℚ))*weight skip p≤weight skip c := by
  have all : (table skip).all (test skip) := by cases skip <;> first | exact all_pass | exact skip_pass
  have prop := (bounds (skip:=skip) pb).2
  have pos : 0≤1+1/(c:ℚ) := by positivity
  cases hh : (table skip).get c with
  | none =>
    rw [show weight skip c=env c by simp [weight,hh]]
    exact (mul_le_mul_of_nonneg_left prop pos).trans (B_step (by omega : 2≤c) (two_mul_le cp (by omega) pp (by omega) div))
  | some a =>
    have key := Table.found_key hh
    have row := Table.of_all all hh
    simp only [test,decide_eq_true_eq,←key] at row
    change _ ≤ match (table skip).get c with | none => env c | some v => v.value
    rw [hh]
    by_cases large : a.stop≤p
    · have anti := B_anti (a:=a.stop) (b:=p) row.1 large
      exact (mul_le_mul_of_nonneg_left (prop.trans anti) pos).trans row.2.2.2.1
    obtain ⟨u,hu⟩ := div
    have um : u%6=2 := by
      have eq := congrArg (fun x : ℕ => x%6) hu
      change (p+1)%6=(c*u)%6 at eq
      rw [Nat.add_mod,Nat.mul_mod,cm,pm] at eq
      simpa using eq.symm
    have eq : 6*(u/6)+2=u := by omega
    have small : (u/6)*(6*c) ≤ a.stop := by
      calc
        _ ≤ (6*(u/6)+2)*c := by nlinarith
        _ = p+1 := by rw [eq,mul_comm,←hu]
        _ ≤ _ := by omega
    let j : Fin (a.stop/(6*a.key)+1) := ⟨u/6,by rw [←key]; have := (Nat.le_div_iff_mul_le (by positivity : 0<6*c)).mpr small; omega⟩
    have tab := row.2.2.2.2 j
    have pe : (6*j.val+2)*c-1=p := by dsimp [j]; rw [eq,mul_comm,←hu]; omega
    simp only [←key,pe] at tab
    exact tab (by omega) op

end NoFiveFourWeights

/- Numerical certificates at nodes of the ordered four-prime interval tree. -/

namespace NoFiveFour
open Finset

structure Quad where
  r : ℕ
  z : ℕ
  t : ℕ
  u : ℕ
  deriving DecidableEq

def Quad.set (b : Quad) : Finset ℕ := {b.r,b.z,b.t,b.u}

def known (b : Quad) (k p : ℕ) : Bool :=
  decide ((1≤k ∧ b.r=p) ∨ (2≤k ∧ b.z=p) ∨ (3≤k ∧ b.t=p) ∨ (4≤k ∧ b.u=p))

def excludes (b : Quad) (k p : ℕ) : Bool :=
  decide (((1≤k ∧ b.r≠p) ∨ p<b.r) ∧ ((2≤k ∧ b.z≠p) ∨ p<b.z) ∧
          ((3≤k ∧ b.t≠p) ∨ p<b.t) ∧ ((4≤k ∧ b.u≠p) ∨ p<b.u))

def tight (b : Quad) (k : ℕ) : Bool := known b k 11 && excludes b k 31 && excludes b k 61
def lift19 (b : Quad) (k : ℕ) : Bool := excludes b k 7 && excludes b k 13 && excludes b k 181

def expo (b : Quad) (k i q : ℕ) (large : Bool) : ℕ :=
  if i≤k ∧ ((q=11 ∧ large=true) ∨ q=17 ∨ (q=19 ∧ lift19 b k=true)) then 4 else 2

def charged (b : Quad) (k : ℕ) (v : Index) : ℕ :=
  if 1≤k ∧ b.r=11 then v.1.1.2 else if 2≤k ∧ b.z=11 then v.1.2.1
  else if 3≤k ∧ b.t=11 then v.1.2.2 else if 4≤k ∧ b.u=11 then v.2 else 0

def floating (k : ℕ) (v : Index) : Bool :=
  decide ((k<1 ∧ v.1.1.2≠0) ∨ (k<2 ∧ v.1.2.1≠0) ∨
    (k<3 ∧ v.1.2.2≠0) ∨ (k<4 ∧ v.2≠0))

def M (b : Quad) (v : Index) := cell b.r b.z b.t b.u v

def cells (b : Quad) (K : ℕ) : Finset Index :=
  ((NoFiveGrid.exps 2 K 2).flatMap fun i =>
    let a := 2^(i+1)
    (NoFiveGrid.exps b.r K a).flatMap fun j =>
      let c := a*b.r^j
      (NoFiveGrid.exps b.z K c).flatMap fun l =>
        let d := c*b.z^l
        (NoFiveGrid.exps b.t K d).flatMap fun m =>
          (NoFiveGrid.exps b.u K (d*b.t^m)).map fun n => (((i,j),(l,m)),n)).toFinset

def leading (a b : Quad) (k : ℕ) (large : Bool) : ℚ :=
  (1+(1:ℚ)/2^23)*(4/3)*(1+1/(a.r:ℚ)^expo b k 1 b.r large)*
    (1+1/(a.z:ℚ)^expo b k 2 b.z large)*(1+1/(a.t:ℚ)^expo b k 3 b.t large)*
    (1+1/(a.u:ℚ)^expo b k 4 b.u large)

def price (j : ℕ) : ℚ :=
  match j with
  | 0 => 1003/1000
  | 1 => 1005/1000
  | 2 => 10015/10000
  | _ => 101/100

def rootCap (b : Quad) (k : ℕ) (special : Bool) (x : ℚ) (v : Index) : ℚ :=
  let m := M b v
  let p := m-1
  let bound :=
    if floating k v then (if 4 ≤ m then (m:ℚ)/(m-2) else 10)
    else if NoFiveFourWeights.ok (known b k 13) p && !known b k p then
      if special=true ∧ p=31 then 64/61 else NoFiveFourWeights.weight (known b k 13) p
    else 1
  max 1 (bound/x^charged b k v)

def valid (b : Quad) (k K j : ℕ) : Bool :=
  let U := cells b K
  let d := 4*(mass b.r b.z b.t b.u-∑ v∈U,(1:ℚ)/M b v)
  let large := leading b b k true*(∏ v∈U,rootCap b k false 1 v)
  let small := leading b b k false*(price j)^2*(∏ v∈U,rootCap b k (tight b k) (price j) v)
  decide (d<1 ∧ large<2*(1-d) ∧ (known b k 11=true → small<2*(1-d)))

end NoFiveFour

/- Transport of path-weight and valuation certificates across a prime interval. -/

namespace NoFiveFour
open Finset

structure Covers (b : Quad) (k : ℕ) (a : Quad) : Prop where
  br : 7≤b.r
  bz : 7≤b.z
  bt : 7≤b.t
  bu : 7≤b.u
  lr : b.r≤a.r
  lz : b.z≤a.z
  lt : b.t≤a.t
  lu : b.u≤a.u
  er : 1≤k → a.r=b.r
  ez : 2≤k → a.z=b.z
  et : 3≤k → a.t=b.t
  eu : 4≤k → a.u=b.u

theorem known_mem {a b : Quad} {k p : ℕ} (h : Covers b k a) (kp : known b k p) : p∈a.set := by
  simp only [known,decide_eq_true_eq] at kp
  simp only [Quad.set,mem_insert,mem_singleton]
  obtain ⟨_,_,_,_,_,_,_,_,er,ez,et,eu⟩ := h
  rcases kp with ⟨k1,rfl⟩|⟨k2,rfl⟩|⟨k3,rfl⟩|⟨k4,rfl⟩ <;> omega

theorem excluded {a b : Quad} {k p : ℕ} (h : Covers b k a) (out : excludes b k p) : p∉a.set := by
  simp only [excludes,decide_eq_true_eq] at out
  simp only [Quad.set,mem_insert,mem_singleton]
  obtain ⟨_,_,_,_,lr,lz,lt,lu,er,ez,et,eu⟩ := h
  omega

theorem cell_le {a b : Quad} {k : ℕ} (h : Covers b k a) (v : Index) : M b v≤M a v := by
  unfold M cell NoFiveGrid.cell
  gcongr <;> first | exact h.lr | exact h.lz | exact h.lt | exact h.lu

theorem exact_cell {a b : Quad} {k : ℕ} (h : Covers b k a) (v : Index)
    (nf : ¬floating k v=true) : M a v=M b v := by
  simp only [floating,decide_eq_true_eq] at nf
  have power {c C d i : ℕ} (fixed : i ≤ k → c=C) (zero : k < i → d=0) : c^d=C^d := by
    by_cases hh : i≤k
    · rw [fixed hh]
    · simp [zero (by omega)]
  unfold M cell NoFiveGrid.cell
  rw [power h.er (by omega : k<1 → v.1.1.2=0),power h.ez (by omega : k<2 → v.1.2.1=0),
    power h.et (by omega : k<3 → v.1.2.2=0),power h.eu (by omega : k<4 → v.2=0)]

theorem charge_dvd {a b : Quad} {k : ℕ} (h : Covers b k a) (v : Index) : 11^charged b k v ∣ M a v := by
  rcases v with ⟨⟨⟨i,j⟩,l,m⟩,n⟩
  simp only [charged,M,cell,NoFiveGrid.cell]
  split
  next hh => rw [h.er hh.1,hh.2]; exact ⟨2^(i+1)*a.z^l*a.t^m*a.u^n,by ring⟩
  split
  next hh => rw [h.ez hh.1,hh.2]; exact ⟨2^(i+1)*a.r^j*a.t^m*a.u^n,by ring⟩
  split
  next hh => rw [h.et hh.1,hh.2]; exact ⟨2^(i+1)*a.r^j*a.z^l*a.u^n,by ring⟩
  split
  next hh => rw [h.eu hh.1,hh.2]; exact dvd_mul_left ..
  simp

def fixedWeight (skip special : Bool) (p : ℕ) : ℚ :=
  if special=true ∧ p=31 then 64/61 else NoFiveFourWeights.weight skip p

theorem cap_root {a b : Quad} {k p : ℕ} (h : Covers b k a) (v : Index)
    (x y : ℚ) (xx : 1≤x) (special : Bool) (pb : 7≤p) (out : p∉a.set)
    (ok : NoFiveFourWeights.ok (known b k 13) p) (en : y≤NoFiveFourWeights.env p)
    (fx : y≤fixedWeight (known b k 13) special p) (form : p+1=M a v) :
    max 1 (y/x^charged b k v) ≤ rootCap b k special x v := by
  let m := M b v
  have le : m≤p+1 := (cell_le h v).trans_eq form.symm
  have xpos : 0≤x^charged b k v := pow_nonneg (zero_le_one.trans xx) _
  simp only [rootCap]
  apply max_le_max le_rfl
  apply div_le_div_of_nonneg_right _ xpos
  split
  next fl =>
    change y ≤ if 4 ≤ m then (m:ℚ)/(m-2) else 10
    split
    next big =>
      have anti := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=m-1) (b:=p) (by omega) (by omega)
      apply en.trans (anti.trans ?_)
      rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
      apply le_of_eq
      congr 1 <;> ring
    · have pq : (7:ℚ)≤p := by exact_mod_cast pb
      apply en.trans
      unfold NoFiveFourWeights.env
      apply (div_le_iff₀ (by linarith)).mpr
      linarith
  next nf =>
    have eq := exact_cell h v nf
    have ep : M b v-1=p := by omega
    have no : known b k p=false := by
      cases hh : known b k p with
      | false => rfl
      | true => exact (out (known_mem h hh)).elim
    simp only [ep,ok,no,Bool.not_false,Bool.and_self,if_true]
    exact fx

end NoFiveFour

/- The abundance inequality certified by each leaf. -/

namespace NoFiveFour
open Finset

theorem interval_bound {a b : Quad} {k K B : ℕ} {large special : Bool} {x : ℚ}
    (h : Covers b k a) (xx : 1≤x) (L : Finset ℕ) (w : ℕ→ℚ)
    (roots : ∀ p∈L, 7≤p ∧ p∉a.set ∧ NoFiveFourWeights.ok (known b k 13) p ∧
      1≤w p ∧ w p≤NoFiveFourWeights.env p ∧ w p≤fixedWeight (known b k 13) special p ∧
      ∃ v,p+1=M a v)
    (budget : x=1 ∨ ∑ p∈L,(p+1).factorization 11 ≤ B)
    (check :
      let U := cells b K
      let d := 4*(mass b.r b.z b.t b.u-∑ v∈U,(1:ℚ)/M b v)
      d<1 ∧ leading b b k large*x^B*(∏ v∈U,rootCap b k special x v)<2*(1-d)) :
    leading a b k large*(∏ p∈L,w p)<2 := by
  classical
  let U := cells b K
  let d := 4*(mass b.r b.z b.t b.u-∑ v∈U,(1:ℚ)/M b v)
  change d<1 ∧ _<2*(1-d) at check
  have ex : ∀ p,∃ v : Index,p∈L → p+1=M a v := by
    intro p
    by_cases hp : p∈L
    · obtain ⟨v,eq⟩ := (roots p hp).2.2.2.2.2.2
      exact ⟨v,fun _ => eq⟩
    · exact ⟨(((0,0),(0,0)),0),fun bad => (hp bad).elim⟩
  choose g form using ex
  let F := L.image g
  let adj := fun v => max 1 (w (M a v-1)/x^charged b k v)
  have inj : Set.InjOn g L := by
    intro p hp q hq e
    have ff := form p hp
    rw [e,←form q hq] at ff
    omega
  have eqp {p} (hp:p∈L) : M a (g p)-1=p := by have := form p hp; omega
  have xp : 0<x := by linarith
  have ub := product (r:=b.r) (z:=b.z) (t:=b.t) (u:=b.u) (by have := h.br; omega)
    (by have := h.bz; omega) (by have := h.bt; omega) (by have := h.bu; omega)
    F U adj (rootCap b k special x) (fun _ _ => le_max_left ..) (fun _ _ => le_max_left ..)
    (by
      intro v hv _
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      obtain ⟨pb,out,ok,_,en,fx,_⟩ := roots p hp
      simpa only [adj,eqp hp] using cap_root h (g p) x (w p) xx special pb out ok en fx (form p hp))
    (by
      intro v hv _
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      obtain ⟨pb,_,_,lo,en,_⟩ := roots p hp
      have p7 : (7:ℚ)≤p := by exact_mod_cast pb
      have some : adj (g p)≤w p := by
        simp only [adj,eqp hp,max_le_iff]
        exact ⟨lo,div_le_self (zero_le_one.trans lo) (one_le_pow₀ xx)⟩
      have env : NoFiveFourWeights.env p≤1+4/((p:ℚ)+1) := by
        unfold NoFiveFourWeights.env
        field_simp [(show (0:ℚ)<p-1 by linarith),(show (0:ℚ)<p+1 by linarith)]
        nlinarith
      have le := (cell_le h (g p)).trans_eq (form p hp).symm
      have mq : (M b (g p):ℚ)≤p+1 := by exact_mod_cast le
      have pos : 0<M b (g p) := by
        have := h.br; have := h.bz; have := h.bt; have := h.bu
        unfold M cell NoFiveGrid.cell
        positivity
      change adj (g p)-1≤4*(1/(M b (g p):ℚ))
      rw [mul_one_div]
      have nr : 4/((p:ℚ)+1) ≤ 4/(M b (g p):ℚ) := by gcongr
      linarith)
    check.1
  change (∏ v∈F,adj v)≤(∏ v∈U,rootCap b k special x v)/(1-d) at ub
  dsimp only [F] at ub
  rw [prod_image inj] at ub
  have bp : (∏ p∈L,x^charged b k (g p))≤x^B := by
    rw [prod_pow_eq_pow_sum]
    rcases budget with rfl|hb
    · simp
    apply pow_le_pow_right₀ xx
    apply le_trans _ hb
    apply sum_le_sum
    intro p hp
    apply ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
    rw [form p hp]
    exact charge_dvd h _
  have lb : (∏ p∈L,w p)≤(∏ p∈L,x^charged b k (g p))*(∏ p∈L,adj (g p)) := by
    rw [←prod_mul_distrib]
    apply prod_le_prod (fun p hp => zero_le_one.trans (roots p hp).2.2.2.1)
    intro p hp
    have bd : w p/x^charged b k (g p)≤adj (g p) := by
      simp only [adj,eqp hp]
      exact le_max_right ..
    simpa only [mul_comm] using (div_le_iff₀ (pow_pos xp _)).mp bd
  have est := lb.trans (mul_le_mul bp ub (prod_nonneg fun _ _ => zero_le_one.trans (le_max_left ..)) (by positivity))
  have lead : leading a b k large≤leading b b k large := by
    have br := h.br
    have bz := h.bz
    have bt := h.bt
    have bu := h.bu
    have lr : (b.r:ℚ)≤a.r := by exact_mod_cast h.lr
    have lz : (b.z:ℚ)≤a.z := by exact_mod_cast h.lz
    have lt : (b.t:ℚ)≤a.t := by exact_mod_cast h.lt
    have lu : (b.u:ℚ)≤a.u := by exact_mod_cast h.lu
    unfold leading
    gcongr <;> positivity
  have final := mul_le_mul lead est (prod_nonneg fun p hp => zero_le_one.trans (roots p hp).2.2.2.1)
    (by unfold leading; positivity)
  apply lt_of_le_of_lt final
  rw [←mul_assoc,←mul_div_assoc]
  exact (div_lt_iff₀ (by linarith [check.1])).mpr check.2

end NoFiveFour

/- Ordered prime slots, forced-path weights, and the abundance lower bound. -/

namespace NoFiveFour
open Finset NoFiveSources

def Possible (a : Quad) : Prop :=
  a.r<a.z ∧ a.z<a.t ∧ a.t<a.u ∧ ∃ n,Branch n a.set

theorem five_form {a : Quad} {p : ℕ} (po : Odd p) (br : 7≤a.r)
    (rz : a.r<a.z) (zt : a.z<a.t) (tu : a.t<a.u)
    (fac : ∀ q,q.Prime → q∣p+1 → q=2 ∨ q∈a.set) : ∃ v : Index,p+1=M a v := by
  classical
  let S := insert 2 a.set
  let f := (p+1).factorization
  have hn : p+1≠0 := by omega
  have sub : (p+1).primeFactors⊆S := by
    intro q hq
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
    exact mem_insert.mpr (fac q pr dv)
  have eq : (∏ q∈(p+1).primeFactors,q^f q)=∏ q∈S,q^f q := by
    apply prod_subset sub
    intro q _ nq
    have zero : f q=0 := by
      by_contra bad
      exact nq (by rw [←Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr bad)
    simp [zero]
  obtain ⟨i,hi⟩ := po
  have d : 2∣p+1 := ⟨i+1,by omega⟩
  have pos : 1≤f 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp (by simpa using d)
  refine ⟨(((f 2-1,f a.r),(f a.z,f a.t)),f a.u),?_⟩
  have r2 : 2≠a.r := by omega
  have z2 : 2≠a.z := by omega
  have t2 : 2≠a.t := by omega
  have u2 : 2≠a.u := by omega
  simpa [M,cell,NoFiveGrid.cell,Nat.sub_add_cancel pos,S,Quad.set,r2,z2,t2,u2,
    rz.ne,zt.ne,tu.ne,(rz.trans zt).ne,(zt.trans tu).ne,((rz.trans zt).trans tu).ne,mul_assoc]
    using (Nat.prod_primeFactors_pow_factorization hn).trans eq

def W (skip special : Bool) (p : ℕ) : ℚ :=
  if special=true ∧ p=61 then 62/61 else fixedWeight skip special p

theorem bound31 (skip : Bool) : (64/61:ℚ)≤NoFiveFourWeights.weight skip 31 := by
  cases skip <;> decide +kernel

theorem W_properties {skip special : Bool} {p : ℕ} (pb : 7≤p) :
    1+1/(p:ℚ)≤W skip special p ∧ W skip special p≤fixedWeight skip special p ∧
    W skip special p≤NoFiveFourWeights.weight skip p := by
  have base := (NoFiveFourWeights.bounds (skip:=skip) pb).1
  by_cases s : special=true
  · by_cases p61 : p=61
    · subst p
      simp only [W,fixedWeight,s,and_self,if_true,ne_of_gt (by decide : 31<61),and_false,if_false]
      norm_num at base ⊢
      assumption
    by_cases p31 : p=31
    · subst p
      simp only [W,fixedWeight,s,p61,and_false,if_false,and_self,if_true]
      exact ⟨by norm_num,le_rfl,bound31 skip⟩
    simpa [W,fixedWeight,s,p61,p31] using base
  · simpa [W,fixedWeight,s] using base

theorem W_step {n c p : ℕ} {S : Finset ℕ} {skip special : Bool} (h : Branch n S)
    (force : special=true → 11∈S ∧ 31∉S ∧ 61∉S ∧ n.factorization 11=2)
    (cp : c.Prime) (cb : 7≤c) (cm : c%6=1) (pp : p.Prime) (pb : 7≤p) (pm : p%6=1)
    (div : c∣p+1) (op : NoFiveFourWeights.ok skip p) (mem : p∈n.primeFactors) (pe : n.factorization p=1) :
    (1+1/(c:ℚ))*W skip special p≤W skip special c := by
  have ordinary := NoFiveFourWeights.step cp cb cm pp pb pm div op
  have up := (mul_le_mul_of_nonneg_left (W_properties (skip:=skip) (special:=special) pb).2.2
    (by positivity : 0≤1+1/(c:ℚ))).trans ordinary
  by_cases s : special=true
  · obtain ⟨m,ou,ov,e⟩ := force s
    have which := (chain h m ou ov e).2.2 p mem pe
    by_cases c31 : c=31
    · subst c
      have p61 := which.2 div
      subst p
      norm_num [W,fixedWeight,s]
    by_cases c61 : c=61
    · subst c; exact (which.1 div).elim
    simpa [W,fixedWeight,s,c31,c61] using up
  · simpa [W,fixedWeight,s] using up

theorem exponent_le {a b : Quad} {k n i q v : ℕ} {large : Bool}
    (h : Branch n a.set) (cov : Covers b k a) (mem : q∈a.set) (fixed : i≤k → q=v)
    (mk : i≤k → v=11 → known b k 11)
    (high : large=true → known b k 11=true → 4≤n.factorization 11) :
    expo b k i v large ≤ n.factorization q := by
  simp only [expo]
  split
  next he =>
    obtain ⟨ik,cases⟩ := he
    have eq := fixed ik
    rcases cases with ⟨eq11,hl⟩|eq17|⟨eq19,boost⟩
    · simpa [eq,eq11] using high hl (mk ik eq11)
    · have q17 := eq.trans eq17
      exact q17 ▸ seventeen h (q17 ▸ mem)
    · have q19 := eq.trans eq19
      simp only [lift19,Bool.and_eq_true] at boost
      exact q19 ▸ nineteen h (q19 ▸ mem) (excluded cov boost.1.1) (excluded cov boost.1.2) (excluded cov boost.2)
  exact (repeat_data h mem).2.2

end NoFiveFour

/- Connect each numerical interval to the defining unitary-perfect identity. -/

namespace NoFiveFour
open Finset NoFiveSources

theorem contradicts {a b : Quad} {n k K B : ℕ} {large special : Bool} {x : ℚ}
    (h : Branch n a.set) (cov : Covers b k a) (rz : a.r<a.z) (zt : a.z<a.t) (tu : a.t<a.u)
    (xx : 1≤x) (budget : x=1 ∨ n.factorization 11≤B)
    (force : special=true → 11∈a.set ∧ 31∉a.set ∧ 61∉a.set ∧ n.factorization 11=2)
    (high : large=true → known b k 11=true → 4≤n.factorization 11)
    (check :
      let U := cells b K
      let d := 4*(mass b.r b.z b.t b.u-∑ v∈U,(1:ℚ)/M b v)
      d<1 ∧ leading b b k large*x^B*(∏ v∈U,rootCap b k special x v)<2*(1-d)) : False := by
  classical
  let S := a.set
  let skip := known b k 13
  have hs := h.squares
  have ro := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_odd h.perf hs h.three h.odd
  have hc : 2≤a.set.card := by simp [Quad.set,rz.ne,zt.ne,tu.ne,(rz.trans zt).ne,(zt.trans tu).ne,((rz.trans zt).trans tu).ne]
  have ha := Erdos1052H2R3.a_ge_23_of_not_five h.perf hs hc h.three h.odd ro.1 ro.2.1 h.five
  let E := fun q : ℕ => if q=a.r then expo b k 1 b.r large else if q=a.z then expo b k 2 b.z large
    else if q=a.t then expo b k 3 b.t large else expo b k 4 b.u large
  have exps : ∀ q∈a.set,E q≤n.factorization q := by
    intro q hq
    have choices := hq
    simp only [Quad.set,mem_insert,mem_singleton] at choices
    rcases choices with eq|eq|eq|eq <;> subst q
    · simpa [E] using exponent_le h cov hq cov.er (fun ik eq => by simp [known,ik,eq]) high
    · simpa [E,rz.ne'] using exponent_le h cov hq cov.ez (fun ik eq => by simp [known,ik,eq]) high
    · simpa [E,zt.ne',(rz.trans zt).ne'] using exponent_le h cov hq cov.et (fun ik eq => by simp [known,ik,eq]) high
    · simpa [E,tu.ne',(zt.trans tu).ne',((rz.trans zt).trans tu).ne'] using exponent_le h cov hq cov.eu (fun ik eq => by simp [known,ik,eq]) high
  have low := NoFiveArbitrary.general_abundance (b:=23) h.perf h.three (by decide) ha hs E exps
  let good := fun p : ℕ => p∈n.primeFactors ∧ n.factorization p=1 ∧ p∉a.set
  have ok {p : ℕ} (pp : p.Prime) (pb : 7≤p) (pm : p%6=1) (pf : p%5≠4) (gg : good p) :
      NoFiveFourWeights.ok skip p :=
    NoFiveFourWeights.ok_prime pp pb pm pf (fun hk eq => gg.2.2 (eq ▸ known_mem cov hk))
  obtain ⟨L,sub,roots,fb⟩ := NoFiveArbitrary.forest h.perf hs h.five ro.2.1 good
    (fun p mem nt _ out => ⟨mem,simple_of_out h (Nat.prime_of_mem_primeFactors mem) nt out (Nat.dvd_of_mem_primeFactors mem),out⟩)
    (W skip special) (fun _ _ pb _ _ _ => (W_properties pb).1)
    (fun _ _ cp cb cm _ pp pb pm pf dv _ gp =>
      W_step h force cp cb cm pp pb pm dv (ok pp pb pm pf gp) gp.1 gp.2.1)
  have upper := interval_bound cov xx L (W skip special) (by
    intro p hp
    obtain ⟨pp,pb,pm,pf,oo,gg,supply⟩ := roots p hp
    have wp := W_properties (skip:=skip) (special:=special) pb
    have b0 := cov.br
    have lr := cov.lr
    exact ⟨pb,oo,ok pp pb pm pf gg,(le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/p)).trans wp.1,
      wp.2.2.trans (NoFiveFourWeights.bounds pb).2,wp.2.1,
      five_form (pp.odd_of_ne_two (by omega)) (by omega) rz zt tu supply⟩) (by
    rcases budget with eq|hb
    · exact Or.inl eq
    right
    apply le_trans _ hb
    apply NoFiveArbitrary.root_budget h.perf (by decide : Nat.Prime 11) (by decide) L
    · exact fun p hp => (roots p hp).2.2.2.2.2.1.1
    · exact fun p hp => (roots p hp).2.2.2.2.2.1.2.1) check
  have lower := low.trans (mul_le_mul_of_nonneg_left fb (by positivity))
  apply not_le_of_gt upper
  simpa [leading,Quad.set,E,rz.ne,zt.ne,tu.ne,(rz.trans zt).ne,(zt.trans tu).ne,((rz.trans zt).trans tu).ne,
    rz.ne',zt.ne',tu.ne',(rz.trans zt).ne',(zt.trans tu).ne',((rz.trans zt).trans tu).ne',mul_assoc] using lower

theorem leaf {a b : Quad} {k K j : ℕ} (cov : Covers b k a) (cert : valid b k K j) (hyp : Possible a) : False := by
  obtain ⟨rz,zt,tu,n,h⟩ := hyp
  simp only [valid,decide_eq_true_eq] at cert
  have big (high : known b k 11=true → 4≤n.factorization 11) : False := by
    apply contradicts (K:=K) (B:=0) (x:=1) (special:=false) (large:=true) h cov rz zt tu
      (by norm_num) (Or.inl rfl) (by simp) (fun _ => high)
    simpa only [one_pow,mul_one] using And.intro cert.1 cert.2.1
  by_cases kn : known b k 11=true
  · have mem := known_mem cov kn
    rcases eleven h mem with e|hi
    · have px : 1≤price j := by unfold price; split <;> norm_num
      refine contradicts (K:=K) (B:=2) (x:=price j) (special:=tight b k) (large:=false)
        h cov rz zt tu px (Or.inr e.le) ?_ (by simp) ?_
      · intro tight'
        simp only [tight,Bool.and_eq_true] at tight'
        exact ⟨mem,excluded cov tight'.1.2,excluded cov tight'.2,e⟩
      exact ⟨cert.1,cert.2.2 kn⟩
    exact big (fun _ => hi)
  exact big (fun hh => (kn hh).elim)

end NoFiveFour

/- Exact abundance certificates for the four-prime interval tree. -/

namespace NoFiveFour

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_11_13_17 : valid ⟨7,11,13,17⟩ 3 20000 1 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_11_17_19_23 : valid ⟨7,11,17,19⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_11_17_23 : valid ⟨7,11,17,23⟩ 3 20000 1 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_11_19_23_29 : valid ⟨7,11,19,23⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_11_19_29 : valid ⟨7,11,19,29⟩ 3 20000 1 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_11_23_29 : valid ⟨7,11,23,29⟩ 3 3000 1 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_11_29_31 : valid ⟨7,11,29,31⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_11_31 : valid ⟨7,11,31,37⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_13_17_19 : valid ⟨7,13,17,19⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_13_19 : valid ⟨7,13,19,23⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_17_19_23 : valid ⟨7,17,19,23⟩ 3 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_17_23_29 : valid ⟨7,17,23,29⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_17_29 : valid ⟨7,17,29,31⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_19_23_29 : valid ⟨7,19,23,29⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_19_29_31 : valid ⟨7,19,29,31⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_19_31 : valid ⟨7,19,31,37⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_23_29 : valid ⟨7,23,29,31⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_29_31 : valid ⟨7,29,31,37⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_7_31 : valid ⟨7,31,37,41⟩ 1 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_13_17_19_23 : valid ⟨11,13,17,19⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_13_17_23_29 : valid ⟨11,13,17,23⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_13_17_29 : valid ⟨11,13,17,29⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_13_19_23_29 : valid ⟨11,13,19,23⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_13_19_29_31 : valid ⟨11,13,19,29⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_13_19_31_37 : valid ⟨11,13,19,31⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_13_19_37 : valid ⟨11,13,19,37⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_13_23_29 : valid ⟨11,13,23,29⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_13_29_31 : valid ⟨11,13,29,31⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_13_31_37 : valid ⟨11,13,31,37⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_13_37 : valid ⟨11,13,37,41⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_23_29 : valid ⟨11,17,19,23⟩ 4 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_29_31 : valid ⟨11,17,19,29⟩ 4 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_31_37 : valid ⟨11,17,19,31⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_37_41 : valid ⟨11,17,19,37⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_41_43 : valid ⟨11,17,19,41⟩ 4 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_43_47 : valid ⟨11,17,19,43⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_47_53 : valid ⟨11,17,19,47⟩ 4 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_53_59 : valid ⟨11,17,19,53⟩ 4 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_59_61 : valid ⟨11,17,19,59⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_61_67 : valid ⟨11,17,19,61⟩ 4 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_67_71 : valid ⟨11,17,19,67⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_71_73 : valid ⟨11,17,19,71⟩ 4 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_73_79 : valid ⟨11,17,19,73⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_79_83 : valid ⟨11,17,19,79⟩ 4 8000000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_83_89 : valid ⟨11,17,19,83⟩ 4 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_89_97 : valid ⟨11,17,19,89⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_97_101 : valid ⟨11,17,19,97⟩ 4 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_101_103 : valid ⟨11,17,19,101⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_103_107 : valid ⟨11,17,19,103⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_107_109 : valid ⟨11,17,19,107⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_109_113 : valid ⟨11,17,19,109⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_113_127 : valid ⟨11,17,19,113⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_127_131 : valid ⟨11,17,19,127⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_131_137 : valid ⟨11,17,19,131⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_137_139 : valid ⟨11,17,19,137⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_139_149 : valid ⟨11,17,19,139⟩ 4 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_149_151 : valid ⟨11,17,19,149⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_151_157 : valid ⟨11,17,19,151⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_157_163 : valid ⟨11,17,19,157⟩ 4 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_163_167 : valid ⟨11,17,19,163⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_167_173 : valid ⟨11,17,19,167⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_173_179 : valid ⟨11,17,19,173⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_179_181 : valid ⟨11,17,19,179⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_181_191 : valid ⟨11,17,19,181⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_191_193 : valid ⟨11,17,19,191⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_19_193 : valid ⟨11,17,19,193⟩ 3 8000000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_23_29_31 : valid ⟨11,17,23,29⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_23_31_37 : valid ⟨11,17,23,31⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_23_37_41 : valid ⟨11,17,23,37⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_23_41_43 : valid ⟨11,17,23,41⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_23_43_47 : valid ⟨11,17,23,43⟩ 4 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_23_47 : valid ⟨11,17,23,47⟩ 3 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_29_31_37 : valid ⟨11,17,29,31⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_29_37_41 : valid ⟨11,17,29,37⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_29_41 : valid ⟨11,17,29,41⟩ 3 8000000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_31_37 : valid ⟨11,17,31,37⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_37_41_43 : valid ⟨11,17,37,41⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_37_43_47 : valid ⟨11,17,37,43⟩ 4 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_37_47_53 : valid ⟨11,17,37,47⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_37_53 : valid ⟨11,17,37,53⟩ 3 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_41_43_47 : valid ⟨11,17,41,43⟩ 4 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_41_47 : valid ⟨11,17,41,47⟩ 3 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_43_47 : valid ⟨11,17,43,47⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_47_53 : valid ⟨11,17,47,53⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_53_59 : valid ⟨11,17,53,59⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_59_61 : valid ⟨11,17,59,61⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_61_67 : valid ⟨11,17,61,67⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_67_71 : valid ⟨11,17,67,71⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_71_73 : valid ⟨11,17,71,73⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_17_73 : valid ⟨11,17,73,79⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_23_29_31 : valid ⟨11,19,23,29⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_23_31_37 : valid ⟨11,19,23,31⟩ 4 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_23_37_41 : valid ⟨11,19,23,37⟩ 4 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_23_41_43 : valid ⟨11,19,23,41⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_23_43_47 : valid ⟨11,19,23,43⟩ 4 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_23_47_53 : valid ⟨11,19,23,47⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_23_53_59 : valid ⟨11,19,23,53⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_23_59_61 : valid ⟨11,19,23,59⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_23_61_67 : valid ⟨11,19,23,61⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_23_67_71 : valid ⟨11,19,23,67⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_23_71_73 : valid ⟨11,19,23,71⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_23_73_79 : valid ⟨11,19,23,73⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_23_79 : valid ⟨11,19,23,79⟩ 3 1000000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_29_31_37 : valid ⟨11,19,29,31⟩ 4 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_29_37_41 : valid ⟨11,19,29,37⟩ 4 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_29_41_43 : valid ⟨11,19,29,41⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_29_43_47 : valid ⟨11,19,29,43⟩ 4 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_29_47_53 : valid ⟨11,19,29,47⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_29_53_59 : valid ⟨11,19,29,53⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_29_59_61 : valid ⟨11,19,29,59⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_29_61_67 : valid ⟨11,19,29,61⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_29_67_71 : valid ⟨11,19,29,67⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_29_71 : valid ⟨11,19,29,71⟩ 3 1000000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_31_37 : valid ⟨11,19,31,37⟩ 3 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_37_41 : valid ⟨11,19,37,41⟩ 3 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_41_43_47 : valid ⟨11,19,41,43⟩ 4 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_41_47_53 : valid ⟨11,19,41,47⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_41_53_59 : valid ⟨11,19,41,53⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_41_59_61 : valid ⟨11,19,41,59⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_41_61_67 : valid ⟨11,19,41,61⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_41_67_71 : valid ⟨11,19,41,67⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_41_71_73 : valid ⟨11,19,41,71⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_41_73_79 : valid ⟨11,19,41,73⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_41_79 : valid ⟨11,19,41,79⟩ 3 150000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_43_47 : valid ⟨11,19,43,47⟩ 3 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_47_53_59 : valid ⟨11,19,47,53⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_47_59_61 : valid ⟨11,19,47,59⟩ 4 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_47_61_67 : valid ⟨11,19,47,61⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_47_67 : valid ⟨11,19,47,67⟩ 3 1000000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_53_59_61 : valid ⟨11,19,53,59⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_53_61_67 : valid ⟨11,19,53,61⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_53_67_71 : valid ⟨11,19,53,67⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_53_71_73 : valid ⟨11,19,53,71⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_53_73_79 : valid ⟨11,19,53,73⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_53_79 : valid ⟨11,19,53,79⟩ 3 150000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_59_61_67 : valid ⟨11,19,59,61⟩ 4 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_59_67 : valid ⟨11,19,59,67⟩ 3 150000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_61_67 : valid ⟨11,19,61,67⟩ 3 1000000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_67_71 : valid ⟨11,19,67,71⟩ 3 150000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_71_73 : valid ⟨11,19,71,73⟩ 3 150000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_73_79 : valid ⟨11,19,73,79⟩ 3 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_79_83_89 : valid ⟨11,19,79,83⟩ 4 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_79_89 : valid ⟨11,19,79,89⟩ 3 150000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_83_89 : valid ⟨11,19,83,89⟩ 3 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_89_97 : valid ⟨11,19,89,97⟩ 3 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_97_101 : valid ⟨11,19,97,101⟩ 3 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_101_103 : valid ⟨11,19,101,103⟩ 3 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_103_107 : valid ⟨11,19,103,107⟩ 3 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_107_109 : valid ⟨11,19,107,109⟩ 3 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_109_113 : valid ⟨11,19,109,113⟩ 3 20000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_19_113 : valid ⟨11,19,113,127⟩ 2 150000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_23_29_31 : valid ⟨11,23,29,31⟩ 3 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_23_31_37 : valid ⟨11,23,31,37⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_23_37_41 : valid ⟨11,23,37,41⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_23_41_43 : valid ⟨11,23,41,43⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_23_43_47 : valid ⟨11,23,43,47⟩ 3 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_23_47_53 : valid ⟨11,23,47,53⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_23_53 : valid ⟨11,23,53,59⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_29_31_37 : valid ⟨11,29,31,37⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_29_37_41 : valid ⟨11,29,37,41⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_29_41_43 : valid ⟨11,29,41,43⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_29_43_47 : valid ⟨11,29,43,47⟩ 3 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_29_47_53 : valid ⟨11,29,47,53⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_29_53 : valid ⟨11,29,53,59⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_31_37 : valid ⟨11,31,37,41⟩ 2 1000000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_37_41_43 : valid ⟨11,37,41,43⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_37_43_47 : valid ⟨11,37,43,47⟩ 3 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_37_47_53 : valid ⟨11,37,47,53⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_37_53_59 : valid ⟨11,37,53,59⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_37_59 : valid ⟨11,37,59,61⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_41_43_47 : valid ⟨11,41,43,47⟩ 3 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_41_47_53 : valid ⟨11,41,47,53⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_41_53 : valid ⟨11,41,53,59⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_43_47 : valid ⟨11,43,47,53⟩ 2 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_47_53 : valid ⟨11,47,53,59⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_53_59 : valid ⟨11,53,59,61⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_59_61 : valid ⟨11,59,61,67⟩ 2 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_61_67 : valid ⟨11,61,67,71⟩ 2 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_67_71 : valid ⟨11,67,71,73⟩ 2 3000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_11_71 : valid ⟨11,71,73,79⟩ 1 150000 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_13_17_19_23_29 : valid ⟨13,17,19,23⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_13_17_19_29 : valid ⟨13,17,19,29⟩ 3 1000000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_13_17_23_29 : valid ⟨13,17,23,29⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_13_17_29_31 : valid ⟨13,17,29,31⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_13_17_31 : valid ⟨13,17,31,37⟩ 2 1000000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_13_19_23_29 : valid ⟨13,19,23,29⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_13_19_29_31 : valid ⟨13,19,29,31⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_13_19_31_37 : valid ⟨13,19,31,37⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_13_19_37_41 : valid ⟨13,19,37,41⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_13_19_41 : valid ⟨13,19,41,43⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_13_23_29 : valid ⟨13,23,29,31⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_13_29_31 : valid ⟨13,29,31,37⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_13_31_37 : valid ⟨13,31,37,41⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_13_37 : valid ⟨13,37,41,43⟩ 1 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_23_29_31 : valid ⟨17,19,23,29⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_23_31_37 : valid ⟨17,19,23,31⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_23_37_41 : valid ⟨17,19,23,37⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_23_41_43 : valid ⟨17,19,23,41⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_23_43_47 : valid ⟨17,19,23,43⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_23_47_53 : valid ⟨17,19,23,47⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_23_53_59 : valid ⟨17,19,23,53⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_23_59_61 : valid ⟨17,19,23,59⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_23_61_67 : valid ⟨17,19,23,61⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_23_67 : valid ⟨17,19,23,67⟩ 3 1000000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_29_31_37 : valid ⟨17,19,29,31⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_29_37_41 : valid ⟨17,19,29,37⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_29_41_43 : valid ⟨17,19,29,41⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_29_43_47 : valid ⟨17,19,29,43⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_29_47_53 : valid ⟨17,19,29,47⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_29_53_59 : valid ⟨17,19,29,53⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_29_59 : valid ⟨17,19,29,59⟩ 3 1000000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_31_37 : valid ⟨17,19,31,37⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_37_41 : valid ⟨17,19,37,41⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_41_43_47 : valid ⟨17,19,41,43⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_41_47_53 : valid ⟨17,19,41,47⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_41_53_59 : valid ⟨17,19,41,53⟩ 4 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_41_59_61 : valid ⟨17,19,41,59⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_41_61_67 : valid ⟨17,19,41,61⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_41_67 : valid ⟨17,19,41,67⟩ 3 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_43_47_53 : valid ⟨17,19,43,47⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_43_53_59 : valid ⟨17,19,43,53⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_43_59 : valid ⟨17,19,43,59⟩ 3 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_47_53_59 : valid ⟨17,19,47,53⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_47_59 : valid ⟨17,19,47,59⟩ 3 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_53_59_61 : valid ⟨17,19,53,59⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_53_61_67 : valid ⟨17,19,53,61⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_53_67 : valid ⟨17,19,53,67⟩ 3 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_59_61 : valid ⟨17,19,59,61⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_61_67 : valid ⟨17,19,61,67⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_67_71 : valid ⟨17,19,67,71⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_71_73 : valid ⟨17,19,71,73⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_73_79 : valid ⟨17,19,73,79⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_79_83 : valid ⟨17,19,79,83⟩ 3 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_83_89 : valid ⟨17,19,83,89⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_89_97 : valid ⟨17,19,89,97⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_97_101 : valid ⟨17,19,97,101⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_19_101 : valid ⟨17,19,101,103⟩ 2 1000000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_23_29_31 : valid ⟨17,23,29,31⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_23_31_37 : valid ⟨17,23,31,37⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_23_37_41 : valid ⟨17,23,37,41⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_23_41_43 : valid ⟨17,23,41,43⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_23_43_47 : valid ⟨17,23,43,47⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_23_47 : valid ⟨17,23,47,53⟩ 2 1000000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_29_31_37 : valid ⟨17,29,31,37⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_29_37_41 : valid ⟨17,29,37,41⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_29_41_43 : valid ⟨17,29,41,43⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_29_43_47 : valid ⟨17,29,43,47⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_29_47 : valid ⟨17,29,47,53⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_31_37 : valid ⟨17,31,37,41⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_37_41_43 : valid ⟨17,37,41,43⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_37_43_47 : valid ⟨17,37,43,47⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_37_47_53 : valid ⟨17,37,47,53⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_37_53 : valid ⟨17,37,53,59⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_41_43_47 : valid ⟨17,41,43,47⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_41_47 : valid ⟨17,41,47,53⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_43_47 : valid ⟨17,43,47,53⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_47_53 : valid ⟨17,47,53,59⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_53_59 : valid ⟨17,53,59,61⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_59_61 : valid ⟨17,59,61,67⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_17_61 : valid ⟨17,61,67,71⟩ 1 1000000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_23_29_31_37 : valid ⟨19,23,29,31⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_23_29_37_41 : valid ⟨19,23,29,37⟩ 4 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_23_29_41 : valid ⟨19,23,29,41⟩ 3 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_23_31_37 : valid ⟨19,23,31,37⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_23_37_41 : valid ⟨19,23,37,41⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_23_41_43 : valid ⟨19,23,41,43⟩ 3 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_23_43_47 : valid ⟨19,23,43,47⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_23_47_53 : valid ⟨19,23,47,53⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_23_53_59 : valid ⟨19,23,53,59⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_23_59_61 : valid ⟨19,23,59,61⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_23_61_67 : valid ⟨19,23,61,67⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_23_67_71 : valid ⟨19,23,67,71⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_23_71 : valid ⟨19,23,71,73⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_29_31_37 : valid ⟨19,29,31,37⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_29_37_41 : valid ⟨19,29,37,41⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_29_41_43 : valid ⟨19,29,41,43⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_29_43_47 : valid ⟨19,29,43,47⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_29_47_53 : valid ⟨19,29,47,53⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_29_53_59 : valid ⟨19,29,53,59⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_29_59_61 : valid ⟨19,29,59,61⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_29_61_67 : valid ⟨19,29,61,67⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_29_67 : valid ⟨19,29,67,71⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_31_37_41 : valid ⟨19,31,37,41⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_31_41_43 : valid ⟨19,31,41,43⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_31_43 : valid ⟨19,31,43,47⟩ 2 1000000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_37_41_43 : valid ⟨19,37,41,43⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_37_43_47 : valid ⟨19,37,43,47⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_37_47 : valid ⟨19,37,47,53⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_41_43_47 : valid ⟨19,41,43,47⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_41_47_53 : valid ⟨19,41,47,53⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_41_53_59 : valid ⟨19,41,53,59⟩ 3 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_41_59_61 : valid ⟨19,41,59,61⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_41_61_67 : valid ⟨19,41,61,67⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_41_67 : valid ⟨19,41,67,71⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_43_47_53 : valid ⟨19,43,47,53⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_43_53_59 : valid ⟨19,43,53,59⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_43_59_61 : valid ⟨19,43,59,61⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_43_61 : valid ⟨19,43,61,67⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_47_53_59 : valid ⟨19,47,53,59⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_47_59_61 : valid ⟨19,47,59,61⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_47_61 : valid ⟨19,47,61,67⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_53_59_61 : valid ⟨19,53,59,61⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_53_61_67 : valid ⟨19,53,61,67⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_53_67 : valid ⟨19,53,67,71⟩ 2 1000000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_59_61 : valid ⟨19,59,61,67⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_61_67 : valid ⟨19,61,67,71⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_67_71 : valid ⟨19,67,71,73⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_71_73 : valid ⟨19,71,73,79⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_73_79 : valid ⟨19,73,79,83⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_79_83 : valid ⟨19,79,83,89⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_19_83 : valid ⟨19,83,89,97⟩ 1 1000000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_23_29_31_37 : valid ⟨23,29,31,37⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_23_29_37_41 : valid ⟨23,29,37,41⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_23_29_41 : valid ⟨23,29,41,43⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_23_31_37 : valid ⟨23,31,37,41⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_23_37_41_43 : valid ⟨23,37,41,43⟩ 3 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_23_37_43 : valid ⟨23,37,43,47⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_23_41_43 : valid ⟨23,41,43,47⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_23_43_47 : valid ⟨23,43,47,53⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_23_47_53 : valid ⟨23,47,53,59⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_23_53 : valid ⟨23,53,59,61⟩ 1 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_29_31_37 : valid ⟨29,31,37,41⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_29_37_41 : valid ⟨29,37,41,43⟩ 2 150000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_29_41_43 : valid ⟨29,41,43,47⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_29_43_47 : valid ⟨29,43,47,53⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_29_47_53 : valid ⟨29,47,53,59⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_29_53 : valid ⟨29,53,59,61⟩ 1 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_31_37_41 : valid ⟨31,37,41,43⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_31_41 : valid ⟨31,41,43,47⟩ 1 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_37_41_43 : valid ⟨37,41,43,47⟩ 2 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_37_43_47 : valid ⟨37,43,47,53⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_37_47_53 : valid ⟨37,47,53,59⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_37_53_59 : valid ⟨37,53,59,61⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_37_59 : valid ⟨37,59,61,67⟩ 1 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_41_43_47 : valid ⟨41,43,47,53⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_41_47_53 : valid ⟨41,47,53,59⟩ 2 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_41_53 : valid ⟨41,53,59,61⟩ 1 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_43_47 : valid ⟨43,47,53,59⟩ 1 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_47_53 : valid ⟨47,53,59,61⟩ 1 20000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_53_59 : valid ⟨53,59,61,67⟩ 1 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_59_61 : valid ⟨59,61,67,71⟩ 1 3000 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked_61 : valid ⟨61,67,71,73⟩ 0 20000 0 := by decide +kernel

end NoFiveFour

/- Exhaustion of all four sorted prime slots. -/

namespace NoFiveFour

theorem gap_7 {q : ℕ} (pr : q.Prime) (lo : 7<q) : 11≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_11 {q : ℕ} (pr : q.Prime) (lo : 11<q) : 13≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_13 {q : ℕ} (pr : q.Prime) (lo : 13<q) : 17≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_17 {q : ℕ} (pr : q.Prime) (lo : 17<q) : 19≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_19 {q : ℕ} (pr : q.Prime) (lo : 19<q) : 23≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_23 {q : ℕ} (pr : q.Prime) (lo : 23<q) : 29≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_29 {q : ℕ} (pr : q.Prime) (lo : 29<q) : 31≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_31 {q : ℕ} (pr : q.Prime) (lo : 31<q) : 37≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_37 {q : ℕ} (pr : q.Prime) (lo : 37<q) : 41≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_41 {q : ℕ} (pr : q.Prime) (lo : 41<q) : 43≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_43 {q : ℕ} (pr : q.Prime) (lo : 43<q) : 47≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_47 {q : ℕ} (pr : q.Prime) (lo : 47<q) : 53≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_53 {q : ℕ} (pr : q.Prime) (lo : 53<q) : 59≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_59 {q : ℕ} (pr : q.Prime) (lo : 59<q) : 61≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_61 {q : ℕ} (pr : q.Prime) (lo : 61<q) : 67≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_67 {q : ℕ} (pr : q.Prime) (lo : 67<q) : 71≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_71 {q : ℕ} (pr : q.Prime) (lo : 71<q) : 73≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_73 {q : ℕ} (pr : q.Prime) (lo : 73<q) : 79≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_79 {q : ℕ} (pr : q.Prime) (lo : 79<q) : 83≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_83 {q : ℕ} (pr : q.Prime) (lo : 83<q) : 89≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_89 {q : ℕ} (pr : q.Prime) (lo : 89<q) : 97≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_97 {q : ℕ} (pr : q.Prime) (lo : 97<q) : 101≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_101 {q : ℕ} (pr : q.Prime) (lo : 101<q) : 103≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_103 {q : ℕ} (pr : q.Prime) (lo : 103<q) : 107≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_107 {q : ℕ} (pr : q.Prime) (lo : 107<q) : 109≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_109 {q : ℕ} (pr : q.Prime) (lo : 109<q) : 113≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_113 {q : ℕ} (pr : q.Prime) (lo : 113<q) : 127≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_127 {q : ℕ} (pr : q.Prime) (lo : 127<q) : 131≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_131 {q : ℕ} (pr : q.Prime) (lo : 131<q) : 137≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_137 {q : ℕ} (pr : q.Prime) (lo : 137<q) : 139≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_139 {q : ℕ} (pr : q.Prime) (lo : 139<q) : 149≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_149 {q : ℕ} (pr : q.Prime) (lo : 149<q) : 151≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_151 {q : ℕ} (pr : q.Prime) (lo : 151<q) : 157≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_157 {q : ℕ} (pr : q.Prime) (lo : 157<q) : 163≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_163 {q : ℕ} (pr : q.Prime) (lo : 163<q) : 167≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_167 {q : ℕ} (pr : q.Prime) (lo : 167<q) : 173≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_173 {q : ℕ} (pr : q.Prime) (lo : 173<q) : 179≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_179 {q : ℕ} (pr : q.Prime) (lo : 179<q) : 181≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_181 {q : ℕ} (pr : q.Prime) (lo : 181<q) : 191≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_191 {q : ℕ} (pr : q.Prime) (lo : 191<q) : 193≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem node_7_11_13_17 {u : ℕ} (_Pu : Nat.Prime u) (lo : 17≤u) (hyp : Possible ⟨7,11,13,u⟩) : False := by
  apply leaf (b:=⟨7,11,13,17⟩) (k:=3) (a:=⟨7,11,13,u⟩) _ checked_7_11_13_17 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_11_17_19_23  (hyp : Possible ⟨7,11,17,19⟩) : False := by
  apply leaf (b:=⟨7,11,17,19⟩) (k:=4) (a:=⟨7,11,17,19⟩) _ checked_7_11_17_19_23 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_11_17_23 {u : ℕ} (_Pu : Nat.Prime u) (lo : 23≤u) (hyp : Possible ⟨7,11,17,u⟩) : False := by
  apply leaf (b:=⟨7,11,17,23⟩) (k:=3) (a:=⟨7,11,17,u⟩) _ checked_7_11_17_23 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_11_17_19 {u : ℕ} (Pu : Nat.Prime u) (lo : 19≤u) (hyp : Possible ⟨7,11,17,u⟩) : False := by
  by_cases eq : u=19
  · subst u
    exact node_7_11_17_19_23 hyp
  · exact node_7_11_17_23 Pu (gap_19 Pu (by omega)) hyp

theorem node_7_11_19_23_29  (hyp : Possible ⟨7,11,19,23⟩) : False := by
  apply leaf (b:=⟨7,11,19,23⟩) (k:=4) (a:=⟨7,11,19,23⟩) _ checked_7_11_19_23_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_11_19_29 {u : ℕ} (_Pu : Nat.Prime u) (lo : 29≤u) (hyp : Possible ⟨7,11,19,u⟩) : False := by
  apply leaf (b:=⟨7,11,19,29⟩) (k:=3) (a:=⟨7,11,19,u⟩) _ checked_7_11_19_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_11_19_23 {u : ℕ} (Pu : Nat.Prime u) (lo : 23≤u) (hyp : Possible ⟨7,11,19,u⟩) : False := by
  by_cases eq : u=23
  · subst u
    exact node_7_11_19_23_29 hyp
  · exact node_7_11_19_29 Pu (gap_23 Pu (by omega)) hyp

theorem node_7_11_23_29 {u : ℕ} (_Pu : Nat.Prime u) (lo : 29≤u) (hyp : Possible ⟨7,11,23,u⟩) : False := by
  apply leaf (b:=⟨7,11,23,29⟩) (k:=3) (a:=⟨7,11,23,u⟩) _ checked_7_11_23_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_11_29_31 {u : ℕ} (_Pu : Nat.Prime u) (lo : 31≤u) (hyp : Possible ⟨7,11,29,u⟩) : False := by
  apply leaf (b:=⟨7,11,29,31⟩) (k:=3) (a:=⟨7,11,29,u⟩) _ checked_7_11_29_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_11_31 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨7,11,t,u⟩) : False := by
  have lou := gap_31 Pu (by omega)
  apply leaf (b:=⟨7,11,31,37⟩) (k:=2) (a:=⟨7,11,t,u⟩) _ checked_7_11_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_11_29 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 29≤t) (hyp : Possible ⟨7,11,t,u⟩) : False := by
  by_cases eq : t=29
  · subst t
    exact node_7_11_29_31 Pu (gap_29 Pu (by omega)) hyp
  · exact node_7_11_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp

theorem node_7_11_23 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 23≤t) (hyp : Possible ⟨7,11,t,u⟩) : False := by
  by_cases eq : t=23
  · subst t
    exact node_7_11_23_29 Pu (gap_23 Pu (by omega)) hyp
  · exact node_7_11_29 Pt Pu ltu (gap_23 Pt (by omega)) hyp

theorem node_7_11_19 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 19≤t) (hyp : Possible ⟨7,11,t,u⟩) : False := by
  by_cases eq : t=19
  · subst t
    exact node_7_11_19_23 Pu (gap_19 Pu (by omega)) hyp
  · exact node_7_11_23 Pt Pu ltu (gap_19 Pt (by omega)) hyp

theorem node_7_11_17 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 17≤t) (hyp : Possible ⟨7,11,t,u⟩) : False := by
  by_cases eq : t=17
  · subst t
    exact node_7_11_17_19 Pu (gap_17 Pu (by omega)) hyp
  · exact node_7_11_19 Pt Pu ltu (gap_17 Pt (by omega)) hyp

theorem node_7_11_13 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 13≤t) (hyp : Possible ⟨7,11,t,u⟩) : False := by
  by_cases eq : t=13
  · subst t
    exact node_7_11_13_17 Pu (gap_13 Pu (by omega)) hyp
  · exact node_7_11_17 Pt Pu ltu (gap_13 Pt (by omega)) hyp

theorem node_7_13_17_19 {u : ℕ} (_Pu : Nat.Prime u) (lo : 19≤u) (hyp : Possible ⟨7,13,17,u⟩) : False := by
  apply leaf (b:=⟨7,13,17,19⟩) (k:=3) (a:=⟨7,13,17,u⟩) _ checked_7_13_17_19 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_13_19 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 19≤t) (hyp : Possible ⟨7,13,t,u⟩) : False := by
  have lou := gap_19 Pu (by omega)
  apply leaf (b:=⟨7,13,19,23⟩) (k:=2) (a:=⟨7,13,t,u⟩) _ checked_7_13_19 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_13_17 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 17≤t) (hyp : Possible ⟨7,13,t,u⟩) : False := by
  by_cases eq : t=17
  · subst t
    exact node_7_13_17_19 Pu (gap_17 Pu (by omega)) hyp
  · exact node_7_13_19 Pt Pu ltu (gap_17 Pt (by omega)) hyp

theorem node_7_17_19_23 {u : ℕ} (_Pu : Nat.Prime u) (lo : 23≤u) (hyp : Possible ⟨7,17,19,u⟩) : False := by
  apply leaf (b:=⟨7,17,19,23⟩) (k:=3) (a:=⟨7,17,19,u⟩) _ checked_7_17_19_23 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_17_23_29 {u : ℕ} (_Pu : Nat.Prime u) (lo : 29≤u) (hyp : Possible ⟨7,17,23,u⟩) : False := by
  apply leaf (b:=⟨7,17,23,29⟩) (k:=3) (a:=⟨7,17,23,u⟩) _ checked_7_17_23_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_17_29 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 29≤t) (hyp : Possible ⟨7,17,t,u⟩) : False := by
  have lou := gap_29 Pu (by omega)
  apply leaf (b:=⟨7,17,29,31⟩) (k:=2) (a:=⟨7,17,t,u⟩) _ checked_7_17_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_17_23 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 23≤t) (hyp : Possible ⟨7,17,t,u⟩) : False := by
  by_cases eq : t=23
  · subst t
    exact node_7_17_23_29 Pu (gap_23 Pu (by omega)) hyp
  · exact node_7_17_29 Pt Pu ltu (gap_23 Pt (by omega)) hyp

theorem node_7_17_19 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 19≤t) (hyp : Possible ⟨7,17,t,u⟩) : False := by
  by_cases eq : t=19
  · subst t
    exact node_7_17_19_23 Pu (gap_19 Pu (by omega)) hyp
  · exact node_7_17_23 Pt Pu ltu (gap_19 Pt (by omega)) hyp

theorem node_7_19_23_29 {u : ℕ} (_Pu : Nat.Prime u) (lo : 29≤u) (hyp : Possible ⟨7,19,23,u⟩) : False := by
  apply leaf (b:=⟨7,19,23,29⟩) (k:=3) (a:=⟨7,19,23,u⟩) _ checked_7_19_23_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_19_29_31 {u : ℕ} (_Pu : Nat.Prime u) (lo : 31≤u) (hyp : Possible ⟨7,19,29,u⟩) : False := by
  apply leaf (b:=⟨7,19,29,31⟩) (k:=3) (a:=⟨7,19,29,u⟩) _ checked_7_19_29_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_19_31 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨7,19,t,u⟩) : False := by
  have lou := gap_31 Pu (by omega)
  apply leaf (b:=⟨7,19,31,37⟩) (k:=2) (a:=⟨7,19,t,u⟩) _ checked_7_19_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_19_29 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 29≤t) (hyp : Possible ⟨7,19,t,u⟩) : False := by
  by_cases eq : t=29
  · subst t
    exact node_7_19_29_31 Pu (gap_29 Pu (by omega)) hyp
  · exact node_7_19_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp

theorem node_7_19_23 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 23≤t) (hyp : Possible ⟨7,19,t,u⟩) : False := by
  by_cases eq : t=23
  · subst t
    exact node_7_19_23_29 Pu (gap_23 Pu (by omega)) hyp
  · exact node_7_19_29 Pt Pu ltu (gap_23 Pt (by omega)) hyp

theorem node_7_23_29 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 29≤t) (hyp : Possible ⟨7,23,t,u⟩) : False := by
  have lou := gap_29 Pu (by omega)
  apply leaf (b:=⟨7,23,29,31⟩) (k:=2) (a:=⟨7,23,t,u⟩) _ checked_7_23_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_29_31 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨7,29,t,u⟩) : False := by
  have lou := gap_31 Pu (by omega)
  apply leaf (b:=⟨7,29,31,37⟩) (k:=2) (a:=⟨7,29,t,u⟩) _ checked_7_29_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_31 {z t u : ℕ} (_Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 31≤z) (hyp : Possible ⟨7,z,t,u⟩) : False := by
  have lot := gap_31 Pt (by omega)
  have lou := gap_37 Pu (by omega)
  apply leaf (b:=⟨7,31,37,41⟩) (k:=1) (a:=⟨7,z,t,u⟩) _ checked_7_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_7_29 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 29≤z) (hyp : Possible ⟨7,z,t,u⟩) : False := by
  by_cases eq : z=29
  · subst z
    exact node_7_29_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp
  · exact node_7_31 Pz Pt Pu ltt ltu (gap_29 Pz (by omega)) hyp

theorem node_7_23 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 23≤z) (hyp : Possible ⟨7,z,t,u⟩) : False := by
  by_cases eq : z=23
  · subst z
    exact node_7_23_29 Pt Pu ltu (gap_23 Pt (by omega)) hyp
  · exact node_7_29 Pz Pt Pu ltt ltu (gap_23 Pz (by omega)) hyp

theorem node_7_19 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 19≤z) (hyp : Possible ⟨7,z,t,u⟩) : False := by
  by_cases eq : z=19
  · subst z
    exact node_7_19_23 Pt Pu ltu (gap_19 Pt (by omega)) hyp
  · exact node_7_23 Pz Pt Pu ltt ltu (gap_19 Pz (by omega)) hyp

theorem node_7_17 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 17≤z) (hyp : Possible ⟨7,z,t,u⟩) : False := by
  by_cases eq : z=17
  · subst z
    exact node_7_17_19 Pt Pu ltu (gap_17 Pt (by omega)) hyp
  · exact node_7_19 Pz Pt Pu ltt ltu (gap_17 Pz (by omega)) hyp

theorem node_7_13 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 13≤z) (hyp : Possible ⟨7,z,t,u⟩) : False := by
  by_cases eq : z=13
  · subst z
    exact node_7_13_17 Pt Pu ltu (gap_13 Pt (by omega)) hyp
  · exact node_7_17 Pz Pt Pu ltt ltu (gap_13 Pz (by omega)) hyp

theorem node_7_11 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 11≤z) (hyp : Possible ⟨7,z,t,u⟩) : False := by
  by_cases eq : z=11
  · subst z
    exact node_7_11_13 Pt Pu ltu (gap_11 Pt (by omega)) hyp
  · exact node_7_13 Pz Pt Pu ltt ltu (gap_11 Pz (by omega)) hyp

theorem node_11_13_17_19_23  (hyp : Possible ⟨11,13,17,19⟩) : False := by
  apply leaf (b:=⟨11,13,17,19⟩) (k:=4) (a:=⟨11,13,17,19⟩) _ checked_11_13_17_19_23 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_13_17_23_29  (hyp : Possible ⟨11,13,17,23⟩) : False := by
  apply leaf (b:=⟨11,13,17,23⟩) (k:=4) (a:=⟨11,13,17,23⟩) _ checked_11_13_17_23_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_13_17_29 {u : ℕ} (_Pu : Nat.Prime u) (lo : 29≤u) (hyp : Possible ⟨11,13,17,u⟩) : False := by
  apply leaf (b:=⟨11,13,17,29⟩) (k:=3) (a:=⟨11,13,17,u⟩) _ checked_11_13_17_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_13_17_23 {u : ℕ} (Pu : Nat.Prime u) (lo : 23≤u) (hyp : Possible ⟨11,13,17,u⟩) : False := by
  by_cases eq : u=23
  · subst u
    exact node_11_13_17_23_29 hyp
  · exact node_11_13_17_29 Pu (gap_23 Pu (by omega)) hyp

theorem node_11_13_17_19 {u : ℕ} (Pu : Nat.Prime u) (lo : 19≤u) (hyp : Possible ⟨11,13,17,u⟩) : False := by
  by_cases eq : u=19
  · subst u
    exact node_11_13_17_19_23 hyp
  · exact node_11_13_17_23 Pu (gap_19 Pu (by omega)) hyp

theorem node_11_13_19_23_29  (hyp : Possible ⟨11,13,19,23⟩) : False := by
  apply leaf (b:=⟨11,13,19,23⟩) (k:=4) (a:=⟨11,13,19,23⟩) _ checked_11_13_19_23_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_13_19_29_31  (hyp : Possible ⟨11,13,19,29⟩) : False := by
  apply leaf (b:=⟨11,13,19,29⟩) (k:=4) (a:=⟨11,13,19,29⟩) _ checked_11_13_19_29_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_13_19_31_37  (hyp : Possible ⟨11,13,19,31⟩) : False := by
  apply leaf (b:=⟨11,13,19,31⟩) (k:=4) (a:=⟨11,13,19,31⟩) _ checked_11_13_19_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_13_19_37 {u : ℕ} (_Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨11,13,19,u⟩) : False := by
  apply leaf (b:=⟨11,13,19,37⟩) (k:=3) (a:=⟨11,13,19,u⟩) _ checked_11_13_19_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_13_19_31 {u : ℕ} (Pu : Nat.Prime u) (lo : 31≤u) (hyp : Possible ⟨11,13,19,u⟩) : False := by
  by_cases eq : u=31
  · subst u
    exact node_11_13_19_31_37 hyp
  · exact node_11_13_19_37 Pu (gap_31 Pu (by omega)) hyp

theorem node_11_13_19_29 {u : ℕ} (Pu : Nat.Prime u) (lo : 29≤u) (hyp : Possible ⟨11,13,19,u⟩) : False := by
  by_cases eq : u=29
  · subst u
    exact node_11_13_19_29_31 hyp
  · exact node_11_13_19_31 Pu (gap_29 Pu (by omega)) hyp

theorem node_11_13_19_23 {u : ℕ} (Pu : Nat.Prime u) (lo : 23≤u) (hyp : Possible ⟨11,13,19,u⟩) : False := by
  by_cases eq : u=23
  · subst u
    exact node_11_13_19_23_29 hyp
  · exact node_11_13_19_29 Pu (gap_23 Pu (by omega)) hyp

theorem node_11_13_23_29 {u : ℕ} (_Pu : Nat.Prime u) (lo : 29≤u) (hyp : Possible ⟨11,13,23,u⟩) : False := by
  apply leaf (b:=⟨11,13,23,29⟩) (k:=3) (a:=⟨11,13,23,u⟩) _ checked_11_13_23_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_13_29_31 {u : ℕ} (_Pu : Nat.Prime u) (lo : 31≤u) (hyp : Possible ⟨11,13,29,u⟩) : False := by
  apply leaf (b:=⟨11,13,29,31⟩) (k:=3) (a:=⟨11,13,29,u⟩) _ checked_11_13_29_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_13_31_37 {u : ℕ} (_Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨11,13,31,u⟩) : False := by
  apply leaf (b:=⟨11,13,31,37⟩) (k:=3) (a:=⟨11,13,31,u⟩) _ checked_11_13_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_13_37 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨11,13,t,u⟩) : False := by
  have lou := gap_37 Pu (by omega)
  apply leaf (b:=⟨11,13,37,41⟩) (k:=2) (a:=⟨11,13,t,u⟩) _ checked_11_13_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_13_31 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨11,13,t,u⟩) : False := by
  by_cases eq : t=31
  · subst t
    exact node_11_13_31_37 Pu (gap_31 Pu (by omega)) hyp
  · exact node_11_13_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp

theorem node_11_13_29 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 29≤t) (hyp : Possible ⟨11,13,t,u⟩) : False := by
  by_cases eq : t=29
  · subst t
    exact node_11_13_29_31 Pu (gap_29 Pu (by omega)) hyp
  · exact node_11_13_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp

theorem node_11_13_23 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 23≤t) (hyp : Possible ⟨11,13,t,u⟩) : False := by
  by_cases eq : t=23
  · subst t
    exact node_11_13_23_29 Pu (gap_23 Pu (by omega)) hyp
  · exact node_11_13_29 Pt Pu ltu (gap_23 Pt (by omega)) hyp

theorem node_11_13_19 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 19≤t) (hyp : Possible ⟨11,13,t,u⟩) : False := by
  by_cases eq : t=19
  · subst t
    exact node_11_13_19_23 Pu (gap_19 Pu (by omega)) hyp
  · exact node_11_13_23 Pt Pu ltu (gap_19 Pt (by omega)) hyp

theorem node_11_13_17 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 17≤t) (hyp : Possible ⟨11,13,t,u⟩) : False := by
  by_cases eq : t=17
  · subst t
    exact node_11_13_17_19 Pu (gap_17 Pu (by omega)) hyp
  · exact node_11_13_19 Pt Pu ltu (gap_17 Pt (by omega)) hyp

theorem node_11_17_19_23_29  (hyp : Possible ⟨11,17,19,23⟩) : False := by
  apply leaf (b:=⟨11,17,19,23⟩) (k:=4) (a:=⟨11,17,19,23⟩) _ checked_11_17_19_23_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_29_31  (hyp : Possible ⟨11,17,19,29⟩) : False := by
  apply leaf (b:=⟨11,17,19,29⟩) (k:=4) (a:=⟨11,17,19,29⟩) _ checked_11_17_19_29_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_31_37  (hyp : Possible ⟨11,17,19,31⟩) : False := by
  apply leaf (b:=⟨11,17,19,31⟩) (k:=4) (a:=⟨11,17,19,31⟩) _ checked_11_17_19_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_37_41  (hyp : Possible ⟨11,17,19,37⟩) : False := by
  apply leaf (b:=⟨11,17,19,37⟩) (k:=4) (a:=⟨11,17,19,37⟩) _ checked_11_17_19_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_41_43  (hyp : Possible ⟨11,17,19,41⟩) : False := by
  apply leaf (b:=⟨11,17,19,41⟩) (k:=4) (a:=⟨11,17,19,41⟩) _ checked_11_17_19_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_43_47  (hyp : Possible ⟨11,17,19,43⟩) : False := by
  apply leaf (b:=⟨11,17,19,43⟩) (k:=4) (a:=⟨11,17,19,43⟩) _ checked_11_17_19_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_47_53  (hyp : Possible ⟨11,17,19,47⟩) : False := by
  apply leaf (b:=⟨11,17,19,47⟩) (k:=4) (a:=⟨11,17,19,47⟩) _ checked_11_17_19_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_53_59  (hyp : Possible ⟨11,17,19,53⟩) : False := by
  apply leaf (b:=⟨11,17,19,53⟩) (k:=4) (a:=⟨11,17,19,53⟩) _ checked_11_17_19_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_59_61  (hyp : Possible ⟨11,17,19,59⟩) : False := by
  apply leaf (b:=⟨11,17,19,59⟩) (k:=4) (a:=⟨11,17,19,59⟩) _ checked_11_17_19_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_61_67  (hyp : Possible ⟨11,17,19,61⟩) : False := by
  apply leaf (b:=⟨11,17,19,61⟩) (k:=4) (a:=⟨11,17,19,61⟩) _ checked_11_17_19_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_67_71  (hyp : Possible ⟨11,17,19,67⟩) : False := by
  apply leaf (b:=⟨11,17,19,67⟩) (k:=4) (a:=⟨11,17,19,67⟩) _ checked_11_17_19_67_71 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_71_73  (hyp : Possible ⟨11,17,19,71⟩) : False := by
  apply leaf (b:=⟨11,17,19,71⟩) (k:=4) (a:=⟨11,17,19,71⟩) _ checked_11_17_19_71_73 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_73_79  (hyp : Possible ⟨11,17,19,73⟩) : False := by
  apply leaf (b:=⟨11,17,19,73⟩) (k:=4) (a:=⟨11,17,19,73⟩) _ checked_11_17_19_73_79 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_79_83  (hyp : Possible ⟨11,17,19,79⟩) : False := by
  apply leaf (b:=⟨11,17,19,79⟩) (k:=4) (a:=⟨11,17,19,79⟩) _ checked_11_17_19_79_83 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_83_89  (hyp : Possible ⟨11,17,19,83⟩) : False := by
  apply leaf (b:=⟨11,17,19,83⟩) (k:=4) (a:=⟨11,17,19,83⟩) _ checked_11_17_19_83_89 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_89_97  (hyp : Possible ⟨11,17,19,89⟩) : False := by
  apply leaf (b:=⟨11,17,19,89⟩) (k:=4) (a:=⟨11,17,19,89⟩) _ checked_11_17_19_89_97 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_97_101  (hyp : Possible ⟨11,17,19,97⟩) : False := by
  apply leaf (b:=⟨11,17,19,97⟩) (k:=4) (a:=⟨11,17,19,97⟩) _ checked_11_17_19_97_101 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_101_103  (hyp : Possible ⟨11,17,19,101⟩) : False := by
  apply leaf (b:=⟨11,17,19,101⟩) (k:=4) (a:=⟨11,17,19,101⟩) _ checked_11_17_19_101_103 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_103_107  (hyp : Possible ⟨11,17,19,103⟩) : False := by
  apply leaf (b:=⟨11,17,19,103⟩) (k:=4) (a:=⟨11,17,19,103⟩) _ checked_11_17_19_103_107 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_107_109  (hyp : Possible ⟨11,17,19,107⟩) : False := by
  apply leaf (b:=⟨11,17,19,107⟩) (k:=4) (a:=⟨11,17,19,107⟩) _ checked_11_17_19_107_109 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_109_113  (hyp : Possible ⟨11,17,19,109⟩) : False := by
  apply leaf (b:=⟨11,17,19,109⟩) (k:=4) (a:=⟨11,17,19,109⟩) _ checked_11_17_19_109_113 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_113_127  (hyp : Possible ⟨11,17,19,113⟩) : False := by
  apply leaf (b:=⟨11,17,19,113⟩) (k:=4) (a:=⟨11,17,19,113⟩) _ checked_11_17_19_113_127 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_127_131  (hyp : Possible ⟨11,17,19,127⟩) : False := by
  apply leaf (b:=⟨11,17,19,127⟩) (k:=4) (a:=⟨11,17,19,127⟩) _ checked_11_17_19_127_131 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_131_137  (hyp : Possible ⟨11,17,19,131⟩) : False := by
  apply leaf (b:=⟨11,17,19,131⟩) (k:=4) (a:=⟨11,17,19,131⟩) _ checked_11_17_19_131_137 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_137_139  (hyp : Possible ⟨11,17,19,137⟩) : False := by
  apply leaf (b:=⟨11,17,19,137⟩) (k:=4) (a:=⟨11,17,19,137⟩) _ checked_11_17_19_137_139 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_139_149  (hyp : Possible ⟨11,17,19,139⟩) : False := by
  apply leaf (b:=⟨11,17,19,139⟩) (k:=4) (a:=⟨11,17,19,139⟩) _ checked_11_17_19_139_149 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_149_151  (hyp : Possible ⟨11,17,19,149⟩) : False := by
  apply leaf (b:=⟨11,17,19,149⟩) (k:=4) (a:=⟨11,17,19,149⟩) _ checked_11_17_19_149_151 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_151_157  (hyp : Possible ⟨11,17,19,151⟩) : False := by
  apply leaf (b:=⟨11,17,19,151⟩) (k:=4) (a:=⟨11,17,19,151⟩) _ checked_11_17_19_151_157 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_157_163  (hyp : Possible ⟨11,17,19,157⟩) : False := by
  apply leaf (b:=⟨11,17,19,157⟩) (k:=4) (a:=⟨11,17,19,157⟩) _ checked_11_17_19_157_163 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_163_167  (hyp : Possible ⟨11,17,19,163⟩) : False := by
  apply leaf (b:=⟨11,17,19,163⟩) (k:=4) (a:=⟨11,17,19,163⟩) _ checked_11_17_19_163_167 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_167_173  (hyp : Possible ⟨11,17,19,167⟩) : False := by
  apply leaf (b:=⟨11,17,19,167⟩) (k:=4) (a:=⟨11,17,19,167⟩) _ checked_11_17_19_167_173 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_173_179  (hyp : Possible ⟨11,17,19,173⟩) : False := by
  apply leaf (b:=⟨11,17,19,173⟩) (k:=4) (a:=⟨11,17,19,173⟩) _ checked_11_17_19_173_179 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_179_181  (hyp : Possible ⟨11,17,19,179⟩) : False := by
  apply leaf (b:=⟨11,17,19,179⟩) (k:=4) (a:=⟨11,17,19,179⟩) _ checked_11_17_19_179_181 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_181_191  (hyp : Possible ⟨11,17,19,181⟩) : False := by
  apply leaf (b:=⟨11,17,19,181⟩) (k:=4) (a:=⟨11,17,19,181⟩) _ checked_11_17_19_181_191 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_191_193  (hyp : Possible ⟨11,17,19,191⟩) : False := by
  apply leaf (b:=⟨11,17,19,191⟩) (k:=4) (a:=⟨11,17,19,191⟩) _ checked_11_17_19_191_193 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_193 {u : ℕ} (_Pu : Nat.Prime u) (lo : 193≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  apply leaf (b:=⟨11,17,19,193⟩) (k:=3) (a:=⟨11,17,19,u⟩) _ checked_11_17_19_193 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_19_191 {u : ℕ} (Pu : Nat.Prime u) (lo : 191≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=191
  · subst u
    exact node_11_17_19_191_193 hyp
  · exact node_11_17_19_193 Pu (gap_191 Pu (by omega)) hyp

theorem node_11_17_19_181 {u : ℕ} (Pu : Nat.Prime u) (lo : 181≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=181
  · subst u
    exact node_11_17_19_181_191 hyp
  · exact node_11_17_19_191 Pu (gap_181 Pu (by omega)) hyp

theorem node_11_17_19_179 {u : ℕ} (Pu : Nat.Prime u) (lo : 179≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=179
  · subst u
    exact node_11_17_19_179_181 hyp
  · exact node_11_17_19_181 Pu (gap_179 Pu (by omega)) hyp

theorem node_11_17_19_173 {u : ℕ} (Pu : Nat.Prime u) (lo : 173≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=173
  · subst u
    exact node_11_17_19_173_179 hyp
  · exact node_11_17_19_179 Pu (gap_173 Pu (by omega)) hyp

theorem node_11_17_19_167 {u : ℕ} (Pu : Nat.Prime u) (lo : 167≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=167
  · subst u
    exact node_11_17_19_167_173 hyp
  · exact node_11_17_19_173 Pu (gap_167 Pu (by omega)) hyp

theorem node_11_17_19_163 {u : ℕ} (Pu : Nat.Prime u) (lo : 163≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=163
  · subst u
    exact node_11_17_19_163_167 hyp
  · exact node_11_17_19_167 Pu (gap_163 Pu (by omega)) hyp

theorem node_11_17_19_157 {u : ℕ} (Pu : Nat.Prime u) (lo : 157≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=157
  · subst u
    exact node_11_17_19_157_163 hyp
  · exact node_11_17_19_163 Pu (gap_157 Pu (by omega)) hyp

theorem node_11_17_19_151 {u : ℕ} (Pu : Nat.Prime u) (lo : 151≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=151
  · subst u
    exact node_11_17_19_151_157 hyp
  · exact node_11_17_19_157 Pu (gap_151 Pu (by omega)) hyp

theorem node_11_17_19_149 {u : ℕ} (Pu : Nat.Prime u) (lo : 149≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=149
  · subst u
    exact node_11_17_19_149_151 hyp
  · exact node_11_17_19_151 Pu (gap_149 Pu (by omega)) hyp

theorem node_11_17_19_139 {u : ℕ} (Pu : Nat.Prime u) (lo : 139≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=139
  · subst u
    exact node_11_17_19_139_149 hyp
  · exact node_11_17_19_149 Pu (gap_139 Pu (by omega)) hyp

theorem node_11_17_19_137 {u : ℕ} (Pu : Nat.Prime u) (lo : 137≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=137
  · subst u
    exact node_11_17_19_137_139 hyp
  · exact node_11_17_19_139 Pu (gap_137 Pu (by omega)) hyp

theorem node_11_17_19_131 {u : ℕ} (Pu : Nat.Prime u) (lo : 131≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=131
  · subst u
    exact node_11_17_19_131_137 hyp
  · exact node_11_17_19_137 Pu (gap_131 Pu (by omega)) hyp

theorem node_11_17_19_127 {u : ℕ} (Pu : Nat.Prime u) (lo : 127≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=127
  · subst u
    exact node_11_17_19_127_131 hyp
  · exact node_11_17_19_131 Pu (gap_127 Pu (by omega)) hyp

theorem node_11_17_19_113 {u : ℕ} (Pu : Nat.Prime u) (lo : 113≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=113
  · subst u
    exact node_11_17_19_113_127 hyp
  · exact node_11_17_19_127 Pu (gap_113 Pu (by omega)) hyp

theorem node_11_17_19_109 {u : ℕ} (Pu : Nat.Prime u) (lo : 109≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=109
  · subst u
    exact node_11_17_19_109_113 hyp
  · exact node_11_17_19_113 Pu (gap_109 Pu (by omega)) hyp

theorem node_11_17_19_107 {u : ℕ} (Pu : Nat.Prime u) (lo : 107≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=107
  · subst u
    exact node_11_17_19_107_109 hyp
  · exact node_11_17_19_109 Pu (gap_107 Pu (by omega)) hyp

theorem node_11_17_19_103 {u : ℕ} (Pu : Nat.Prime u) (lo : 103≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=103
  · subst u
    exact node_11_17_19_103_107 hyp
  · exact node_11_17_19_107 Pu (gap_103 Pu (by omega)) hyp

theorem node_11_17_19_101 {u : ℕ} (Pu : Nat.Prime u) (lo : 101≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=101
  · subst u
    exact node_11_17_19_101_103 hyp
  · exact node_11_17_19_103 Pu (gap_101 Pu (by omega)) hyp

theorem node_11_17_19_97 {u : ℕ} (Pu : Nat.Prime u) (lo : 97≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=97
  · subst u
    exact node_11_17_19_97_101 hyp
  · exact node_11_17_19_101 Pu (gap_97 Pu (by omega)) hyp

theorem node_11_17_19_89 {u : ℕ} (Pu : Nat.Prime u) (lo : 89≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=89
  · subst u
    exact node_11_17_19_89_97 hyp
  · exact node_11_17_19_97 Pu (gap_89 Pu (by omega)) hyp

theorem node_11_17_19_83 {u : ℕ} (Pu : Nat.Prime u) (lo : 83≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=83
  · subst u
    exact node_11_17_19_83_89 hyp
  · exact node_11_17_19_89 Pu (gap_83 Pu (by omega)) hyp

theorem node_11_17_19_79 {u : ℕ} (Pu : Nat.Prime u) (lo : 79≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=79
  · subst u
    exact node_11_17_19_79_83 hyp
  · exact node_11_17_19_83 Pu (gap_79 Pu (by omega)) hyp

theorem node_11_17_19_73 {u : ℕ} (Pu : Nat.Prime u) (lo : 73≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=73
  · subst u
    exact node_11_17_19_73_79 hyp
  · exact node_11_17_19_79 Pu (gap_73 Pu (by omega)) hyp

theorem node_11_17_19_71 {u : ℕ} (Pu : Nat.Prime u) (lo : 71≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=71
  · subst u
    exact node_11_17_19_71_73 hyp
  · exact node_11_17_19_73 Pu (gap_71 Pu (by omega)) hyp

theorem node_11_17_19_67 {u : ℕ} (Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=67
  · subst u
    exact node_11_17_19_67_71 hyp
  · exact node_11_17_19_71 Pu (gap_67 Pu (by omega)) hyp

theorem node_11_17_19_61 {u : ℕ} (Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=61
  · subst u
    exact node_11_17_19_61_67 hyp
  · exact node_11_17_19_67 Pu (gap_61 Pu (by omega)) hyp

theorem node_11_17_19_59 {u : ℕ} (Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=59
  · subst u
    exact node_11_17_19_59_61 hyp
  · exact node_11_17_19_61 Pu (gap_59 Pu (by omega)) hyp

theorem node_11_17_19_53 {u : ℕ} (Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=53
  · subst u
    exact node_11_17_19_53_59 hyp
  · exact node_11_17_19_59 Pu (gap_53 Pu (by omega)) hyp

theorem node_11_17_19_47 {u : ℕ} (Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=47
  · subst u
    exact node_11_17_19_47_53 hyp
  · exact node_11_17_19_53 Pu (gap_47 Pu (by omega)) hyp

theorem node_11_17_19_43 {u : ℕ} (Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=43
  · subst u
    exact node_11_17_19_43_47 hyp
  · exact node_11_17_19_47 Pu (gap_43 Pu (by omega)) hyp

theorem node_11_17_19_41 {u : ℕ} (Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=41
  · subst u
    exact node_11_17_19_41_43 hyp
  · exact node_11_17_19_43 Pu (gap_41 Pu (by omega)) hyp

theorem node_11_17_19_37 {u : ℕ} (Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=37
  · subst u
    exact node_11_17_19_37_41 hyp
  · exact node_11_17_19_41 Pu (gap_37 Pu (by omega)) hyp

theorem node_11_17_19_31 {u : ℕ} (Pu : Nat.Prime u) (lo : 31≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=31
  · subst u
    exact node_11_17_19_31_37 hyp
  · exact node_11_17_19_37 Pu (gap_31 Pu (by omega)) hyp

theorem node_11_17_19_29 {u : ℕ} (Pu : Nat.Prime u) (lo : 29≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=29
  · subst u
    exact node_11_17_19_29_31 hyp
  · exact node_11_17_19_31 Pu (gap_29 Pu (by omega)) hyp

theorem node_11_17_19_23 {u : ℕ} (Pu : Nat.Prime u) (lo : 23≤u) (hyp : Possible ⟨11,17,19,u⟩) : False := by
  by_cases eq : u=23
  · subst u
    exact node_11_17_19_23_29 hyp
  · exact node_11_17_19_29 Pu (gap_23 Pu (by omega)) hyp

theorem node_11_17_23_29_31  (hyp : Possible ⟨11,17,23,29⟩) : False := by
  apply leaf (b:=⟨11,17,23,29⟩) (k:=4) (a:=⟨11,17,23,29⟩) _ checked_11_17_23_29_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_23_31_37  (hyp : Possible ⟨11,17,23,31⟩) : False := by
  apply leaf (b:=⟨11,17,23,31⟩) (k:=4) (a:=⟨11,17,23,31⟩) _ checked_11_17_23_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_23_37_41  (hyp : Possible ⟨11,17,23,37⟩) : False := by
  apply leaf (b:=⟨11,17,23,37⟩) (k:=4) (a:=⟨11,17,23,37⟩) _ checked_11_17_23_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_23_41_43  (hyp : Possible ⟨11,17,23,41⟩) : False := by
  apply leaf (b:=⟨11,17,23,41⟩) (k:=4) (a:=⟨11,17,23,41⟩) _ checked_11_17_23_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_23_43_47  (hyp : Possible ⟨11,17,23,43⟩) : False := by
  apply leaf (b:=⟨11,17,23,43⟩) (k:=4) (a:=⟨11,17,23,43⟩) _ checked_11_17_23_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_23_47 {u : ℕ} (_Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨11,17,23,u⟩) : False := by
  apply leaf (b:=⟨11,17,23,47⟩) (k:=3) (a:=⟨11,17,23,u⟩) _ checked_11_17_23_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_23_43 {u : ℕ} (Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨11,17,23,u⟩) : False := by
  by_cases eq : u=43
  · subst u
    exact node_11_17_23_43_47 hyp
  · exact node_11_17_23_47 Pu (gap_43 Pu (by omega)) hyp

theorem node_11_17_23_41 {u : ℕ} (Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨11,17,23,u⟩) : False := by
  by_cases eq : u=41
  · subst u
    exact node_11_17_23_41_43 hyp
  · exact node_11_17_23_43 Pu (gap_41 Pu (by omega)) hyp

theorem node_11_17_23_37 {u : ℕ} (Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨11,17,23,u⟩) : False := by
  by_cases eq : u=37
  · subst u
    exact node_11_17_23_37_41 hyp
  · exact node_11_17_23_41 Pu (gap_37 Pu (by omega)) hyp

theorem node_11_17_23_31 {u : ℕ} (Pu : Nat.Prime u) (lo : 31≤u) (hyp : Possible ⟨11,17,23,u⟩) : False := by
  by_cases eq : u=31
  · subst u
    exact node_11_17_23_31_37 hyp
  · exact node_11_17_23_37 Pu (gap_31 Pu (by omega)) hyp

theorem node_11_17_23_29 {u : ℕ} (Pu : Nat.Prime u) (lo : 29≤u) (hyp : Possible ⟨11,17,23,u⟩) : False := by
  by_cases eq : u=29
  · subst u
    exact node_11_17_23_29_31 hyp
  · exact node_11_17_23_31 Pu (gap_29 Pu (by omega)) hyp

theorem node_11_17_29_31_37  (hyp : Possible ⟨11,17,29,31⟩) : False := by
  apply leaf (b:=⟨11,17,29,31⟩) (k:=4) (a:=⟨11,17,29,31⟩) _ checked_11_17_29_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_29_37_41  (hyp : Possible ⟨11,17,29,37⟩) : False := by
  apply leaf (b:=⟨11,17,29,37⟩) (k:=4) (a:=⟨11,17,29,37⟩) _ checked_11_17_29_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_29_41 {u : ℕ} (_Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨11,17,29,u⟩) : False := by
  apply leaf (b:=⟨11,17,29,41⟩) (k:=3) (a:=⟨11,17,29,u⟩) _ checked_11_17_29_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_29_37 {u : ℕ} (Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨11,17,29,u⟩) : False := by
  by_cases eq : u=37
  · subst u
    exact node_11_17_29_37_41 hyp
  · exact node_11_17_29_41 Pu (gap_37 Pu (by omega)) hyp

theorem node_11_17_29_31 {u : ℕ} (Pu : Nat.Prime u) (lo : 31≤u) (hyp : Possible ⟨11,17,29,u⟩) : False := by
  by_cases eq : u=31
  · subst u
    exact node_11_17_29_31_37 hyp
  · exact node_11_17_29_37 Pu (gap_31 Pu (by omega)) hyp

theorem node_11_17_31_37 {u : ℕ} (_Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨11,17,31,u⟩) : False := by
  apply leaf (b:=⟨11,17,31,37⟩) (k:=3) (a:=⟨11,17,31,u⟩) _ checked_11_17_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_37_41_43  (hyp : Possible ⟨11,17,37,41⟩) : False := by
  apply leaf (b:=⟨11,17,37,41⟩) (k:=4) (a:=⟨11,17,37,41⟩) _ checked_11_17_37_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_37_43_47  (hyp : Possible ⟨11,17,37,43⟩) : False := by
  apply leaf (b:=⟨11,17,37,43⟩) (k:=4) (a:=⟨11,17,37,43⟩) _ checked_11_17_37_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_37_47_53  (hyp : Possible ⟨11,17,37,47⟩) : False := by
  apply leaf (b:=⟨11,17,37,47⟩) (k:=4) (a:=⟨11,17,37,47⟩) _ checked_11_17_37_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_37_53 {u : ℕ} (_Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨11,17,37,u⟩) : False := by
  apply leaf (b:=⟨11,17,37,53⟩) (k:=3) (a:=⟨11,17,37,u⟩) _ checked_11_17_37_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_37_47 {u : ℕ} (Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨11,17,37,u⟩) : False := by
  by_cases eq : u=47
  · subst u
    exact node_11_17_37_47_53 hyp
  · exact node_11_17_37_53 Pu (gap_47 Pu (by omega)) hyp

theorem node_11_17_37_43 {u : ℕ} (Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨11,17,37,u⟩) : False := by
  by_cases eq : u=43
  · subst u
    exact node_11_17_37_43_47 hyp
  · exact node_11_17_37_47 Pu (gap_43 Pu (by omega)) hyp

theorem node_11_17_37_41 {u : ℕ} (Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨11,17,37,u⟩) : False := by
  by_cases eq : u=41
  · subst u
    exact node_11_17_37_41_43 hyp
  · exact node_11_17_37_43 Pu (gap_41 Pu (by omega)) hyp

theorem node_11_17_41_43_47  (hyp : Possible ⟨11,17,41,43⟩) : False := by
  apply leaf (b:=⟨11,17,41,43⟩) (k:=4) (a:=⟨11,17,41,43⟩) _ checked_11_17_41_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_41_47 {u : ℕ} (_Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨11,17,41,u⟩) : False := by
  apply leaf (b:=⟨11,17,41,47⟩) (k:=3) (a:=⟨11,17,41,u⟩) _ checked_11_17_41_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_41_43 {u : ℕ} (Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨11,17,41,u⟩) : False := by
  by_cases eq : u=43
  · subst u
    exact node_11_17_41_43_47 hyp
  · exact node_11_17_41_47 Pu (gap_43 Pu (by omega)) hyp

theorem node_11_17_43_47 {u : ℕ} (_Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨11,17,43,u⟩) : False := by
  apply leaf (b:=⟨11,17,43,47⟩) (k:=3) (a:=⟨11,17,43,u⟩) _ checked_11_17_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_47_53 {u : ℕ} (_Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨11,17,47,u⟩) : False := by
  apply leaf (b:=⟨11,17,47,53⟩) (k:=3) (a:=⟨11,17,47,u⟩) _ checked_11_17_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_53_59 {u : ℕ} (_Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨11,17,53,u⟩) : False := by
  apply leaf (b:=⟨11,17,53,59⟩) (k:=3) (a:=⟨11,17,53,u⟩) _ checked_11_17_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_59_61 {u : ℕ} (_Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨11,17,59,u⟩) : False := by
  apply leaf (b:=⟨11,17,59,61⟩) (k:=3) (a:=⟨11,17,59,u⟩) _ checked_11_17_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_61_67 {u : ℕ} (_Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨11,17,61,u⟩) : False := by
  apply leaf (b:=⟨11,17,61,67⟩) (k:=3) (a:=⟨11,17,61,u⟩) _ checked_11_17_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_67_71 {u : ℕ} (_Pu : Nat.Prime u) (lo : 71≤u) (hyp : Possible ⟨11,17,67,u⟩) : False := by
  apply leaf (b:=⟨11,17,67,71⟩) (k:=3) (a:=⟨11,17,67,u⟩) _ checked_11_17_67_71 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_71_73 {u : ℕ} (_Pu : Nat.Prime u) (lo : 73≤u) (hyp : Possible ⟨11,17,71,u⟩) : False := by
  apply leaf (b:=⟨11,17,71,73⟩) (k:=3) (a:=⟨11,17,71,u⟩) _ checked_11_17_71_73 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_73 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 73≤t) (hyp : Possible ⟨11,17,t,u⟩) : False := by
  have lou := gap_73 Pu (by omega)
  apply leaf (b:=⟨11,17,73,79⟩) (k:=2) (a:=⟨11,17,t,u⟩) _ checked_11_17_73 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_17_71 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 71≤t) (hyp : Possible ⟨11,17,t,u⟩) : False := by
  by_cases eq : t=71
  · subst t
    exact node_11_17_71_73 Pu (gap_71 Pu (by omega)) hyp
  · exact node_11_17_73 Pt Pu ltu (gap_71 Pt (by omega)) hyp

theorem node_11_17_67 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 67≤t) (hyp : Possible ⟨11,17,t,u⟩) : False := by
  by_cases eq : t=67
  · subst t
    exact node_11_17_67_71 Pu (gap_67 Pu (by omega)) hyp
  · exact node_11_17_71 Pt Pu ltu (gap_67 Pt (by omega)) hyp

theorem node_11_17_61 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 61≤t) (hyp : Possible ⟨11,17,t,u⟩) : False := by
  by_cases eq : t=61
  · subst t
    exact node_11_17_61_67 Pu (gap_61 Pu (by omega)) hyp
  · exact node_11_17_67 Pt Pu ltu (gap_61 Pt (by omega)) hyp

theorem node_11_17_59 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 59≤t) (hyp : Possible ⟨11,17,t,u⟩) : False := by
  by_cases eq : t=59
  · subst t
    exact node_11_17_59_61 Pu (gap_59 Pu (by omega)) hyp
  · exact node_11_17_61 Pt Pu ltu (gap_59 Pt (by omega)) hyp

theorem node_11_17_53 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨11,17,t,u⟩) : False := by
  by_cases eq : t=53
  · subst t
    exact node_11_17_53_59 Pu (gap_53 Pu (by omega)) hyp
  · exact node_11_17_59 Pt Pu ltu (gap_53 Pt (by omega)) hyp

theorem node_11_17_47 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨11,17,t,u⟩) : False := by
  by_cases eq : t=47
  · subst t
    exact node_11_17_47_53 Pu (gap_47 Pu (by omega)) hyp
  · exact node_11_17_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp

theorem node_11_17_43 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨11,17,t,u⟩) : False := by
  by_cases eq : t=43
  · subst t
    exact node_11_17_43_47 Pu (gap_43 Pu (by omega)) hyp
  · exact node_11_17_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp

theorem node_11_17_41 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨11,17,t,u⟩) : False := by
  by_cases eq : t=41
  · subst t
    exact node_11_17_41_43 Pu (gap_41 Pu (by omega)) hyp
  · exact node_11_17_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp

theorem node_11_17_37 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨11,17,t,u⟩) : False := by
  by_cases eq : t=37
  · subst t
    exact node_11_17_37_41 Pu (gap_37 Pu (by omega)) hyp
  · exact node_11_17_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp

theorem node_11_17_31 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨11,17,t,u⟩) : False := by
  by_cases eq : t=31
  · subst t
    exact node_11_17_31_37 Pu (gap_31 Pu (by omega)) hyp
  · exact node_11_17_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp

theorem node_11_17_29 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 29≤t) (hyp : Possible ⟨11,17,t,u⟩) : False := by
  by_cases eq : t=29
  · subst t
    exact node_11_17_29_31 Pu (gap_29 Pu (by omega)) hyp
  · exact node_11_17_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp

theorem node_11_17_23 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 23≤t) (hyp : Possible ⟨11,17,t,u⟩) : False := by
  by_cases eq : t=23
  · subst t
    exact node_11_17_23_29 Pu (gap_23 Pu (by omega)) hyp
  · exact node_11_17_29 Pt Pu ltu (gap_23 Pt (by omega)) hyp

theorem node_11_17_19 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 19≤t) (hyp : Possible ⟨11,17,t,u⟩) : False := by
  by_cases eq : t=19
  · subst t
    exact node_11_17_19_23 Pu (gap_19 Pu (by omega)) hyp
  · exact node_11_17_23 Pt Pu ltu (gap_19 Pt (by omega)) hyp

theorem node_11_19_23_29_31  (hyp : Possible ⟨11,19,23,29⟩) : False := by
  apply leaf (b:=⟨11,19,23,29⟩) (k:=4) (a:=⟨11,19,23,29⟩) _ checked_11_19_23_29_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_23_31_37  (hyp : Possible ⟨11,19,23,31⟩) : False := by
  apply leaf (b:=⟨11,19,23,31⟩) (k:=4) (a:=⟨11,19,23,31⟩) _ checked_11_19_23_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_23_37_41  (hyp : Possible ⟨11,19,23,37⟩) : False := by
  apply leaf (b:=⟨11,19,23,37⟩) (k:=4) (a:=⟨11,19,23,37⟩) _ checked_11_19_23_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_23_41_43  (hyp : Possible ⟨11,19,23,41⟩) : False := by
  apply leaf (b:=⟨11,19,23,41⟩) (k:=4) (a:=⟨11,19,23,41⟩) _ checked_11_19_23_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_23_43_47  (hyp : Possible ⟨11,19,23,43⟩) : False := by
  apply leaf (b:=⟨11,19,23,43⟩) (k:=4) (a:=⟨11,19,23,43⟩) _ checked_11_19_23_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_23_47_53  (hyp : Possible ⟨11,19,23,47⟩) : False := by
  apply leaf (b:=⟨11,19,23,47⟩) (k:=4) (a:=⟨11,19,23,47⟩) _ checked_11_19_23_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_23_53_59  (hyp : Possible ⟨11,19,23,53⟩) : False := by
  apply leaf (b:=⟨11,19,23,53⟩) (k:=4) (a:=⟨11,19,23,53⟩) _ checked_11_19_23_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_23_59_61  (hyp : Possible ⟨11,19,23,59⟩) : False := by
  apply leaf (b:=⟨11,19,23,59⟩) (k:=4) (a:=⟨11,19,23,59⟩) _ checked_11_19_23_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_23_61_67  (hyp : Possible ⟨11,19,23,61⟩) : False := by
  apply leaf (b:=⟨11,19,23,61⟩) (k:=4) (a:=⟨11,19,23,61⟩) _ checked_11_19_23_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_23_67_71  (hyp : Possible ⟨11,19,23,67⟩) : False := by
  apply leaf (b:=⟨11,19,23,67⟩) (k:=4) (a:=⟨11,19,23,67⟩) _ checked_11_19_23_67_71 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_23_71_73  (hyp : Possible ⟨11,19,23,71⟩) : False := by
  apply leaf (b:=⟨11,19,23,71⟩) (k:=4) (a:=⟨11,19,23,71⟩) _ checked_11_19_23_71_73 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_23_73_79  (hyp : Possible ⟨11,19,23,73⟩) : False := by
  apply leaf (b:=⟨11,19,23,73⟩) (k:=4) (a:=⟨11,19,23,73⟩) _ checked_11_19_23_73_79 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_23_79 {u : ℕ} (_Pu : Nat.Prime u) (lo : 79≤u) (hyp : Possible ⟨11,19,23,u⟩) : False := by
  apply leaf (b:=⟨11,19,23,79⟩) (k:=3) (a:=⟨11,19,23,u⟩) _ checked_11_19_23_79 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_23_73 {u : ℕ} (Pu : Nat.Prime u) (lo : 73≤u) (hyp : Possible ⟨11,19,23,u⟩) : False := by
  by_cases eq : u=73
  · subst u
    exact node_11_19_23_73_79 hyp
  · exact node_11_19_23_79 Pu (gap_73 Pu (by omega)) hyp

theorem node_11_19_23_71 {u : ℕ} (Pu : Nat.Prime u) (lo : 71≤u) (hyp : Possible ⟨11,19,23,u⟩) : False := by
  by_cases eq : u=71
  · subst u
    exact node_11_19_23_71_73 hyp
  · exact node_11_19_23_73 Pu (gap_71 Pu (by omega)) hyp

theorem node_11_19_23_67 {u : ℕ} (Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨11,19,23,u⟩) : False := by
  by_cases eq : u=67
  · subst u
    exact node_11_19_23_67_71 hyp
  · exact node_11_19_23_71 Pu (gap_67 Pu (by omega)) hyp

theorem node_11_19_23_61 {u : ℕ} (Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨11,19,23,u⟩) : False := by
  by_cases eq : u=61
  · subst u
    exact node_11_19_23_61_67 hyp
  · exact node_11_19_23_67 Pu (gap_61 Pu (by omega)) hyp

theorem node_11_19_23_59 {u : ℕ} (Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨11,19,23,u⟩) : False := by
  by_cases eq : u=59
  · subst u
    exact node_11_19_23_59_61 hyp
  · exact node_11_19_23_61 Pu (gap_59 Pu (by omega)) hyp

theorem node_11_19_23_53 {u : ℕ} (Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨11,19,23,u⟩) : False := by
  by_cases eq : u=53
  · subst u
    exact node_11_19_23_53_59 hyp
  · exact node_11_19_23_59 Pu (gap_53 Pu (by omega)) hyp

theorem node_11_19_23_47 {u : ℕ} (Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨11,19,23,u⟩) : False := by
  by_cases eq : u=47
  · subst u
    exact node_11_19_23_47_53 hyp
  · exact node_11_19_23_53 Pu (gap_47 Pu (by omega)) hyp

theorem node_11_19_23_43 {u : ℕ} (Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨11,19,23,u⟩) : False := by
  by_cases eq : u=43
  · subst u
    exact node_11_19_23_43_47 hyp
  · exact node_11_19_23_47 Pu (gap_43 Pu (by omega)) hyp

theorem node_11_19_23_41 {u : ℕ} (Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨11,19,23,u⟩) : False := by
  by_cases eq : u=41
  · subst u
    exact node_11_19_23_41_43 hyp
  · exact node_11_19_23_43 Pu (gap_41 Pu (by omega)) hyp

theorem node_11_19_23_37 {u : ℕ} (Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨11,19,23,u⟩) : False := by
  by_cases eq : u=37
  · subst u
    exact node_11_19_23_37_41 hyp
  · exact node_11_19_23_41 Pu (gap_37 Pu (by omega)) hyp

theorem node_11_19_23_31 {u : ℕ} (Pu : Nat.Prime u) (lo : 31≤u) (hyp : Possible ⟨11,19,23,u⟩) : False := by
  by_cases eq : u=31
  · subst u
    exact node_11_19_23_31_37 hyp
  · exact node_11_19_23_37 Pu (gap_31 Pu (by omega)) hyp

theorem node_11_19_23_29 {u : ℕ} (Pu : Nat.Prime u) (lo : 29≤u) (hyp : Possible ⟨11,19,23,u⟩) : False := by
  by_cases eq : u=29
  · subst u
    exact node_11_19_23_29_31 hyp
  · exact node_11_19_23_31 Pu (gap_29 Pu (by omega)) hyp

theorem node_11_19_29_31_37  (hyp : Possible ⟨11,19,29,31⟩) : False := by
  apply leaf (b:=⟨11,19,29,31⟩) (k:=4) (a:=⟨11,19,29,31⟩) _ checked_11_19_29_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_29_37_41  (hyp : Possible ⟨11,19,29,37⟩) : False := by
  apply leaf (b:=⟨11,19,29,37⟩) (k:=4) (a:=⟨11,19,29,37⟩) _ checked_11_19_29_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_29_41_43  (hyp : Possible ⟨11,19,29,41⟩) : False := by
  apply leaf (b:=⟨11,19,29,41⟩) (k:=4) (a:=⟨11,19,29,41⟩) _ checked_11_19_29_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_29_43_47  (hyp : Possible ⟨11,19,29,43⟩) : False := by
  apply leaf (b:=⟨11,19,29,43⟩) (k:=4) (a:=⟨11,19,29,43⟩) _ checked_11_19_29_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_29_47_53  (hyp : Possible ⟨11,19,29,47⟩) : False := by
  apply leaf (b:=⟨11,19,29,47⟩) (k:=4) (a:=⟨11,19,29,47⟩) _ checked_11_19_29_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_29_53_59  (hyp : Possible ⟨11,19,29,53⟩) : False := by
  apply leaf (b:=⟨11,19,29,53⟩) (k:=4) (a:=⟨11,19,29,53⟩) _ checked_11_19_29_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_29_59_61  (hyp : Possible ⟨11,19,29,59⟩) : False := by
  apply leaf (b:=⟨11,19,29,59⟩) (k:=4) (a:=⟨11,19,29,59⟩) _ checked_11_19_29_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_29_61_67  (hyp : Possible ⟨11,19,29,61⟩) : False := by
  apply leaf (b:=⟨11,19,29,61⟩) (k:=4) (a:=⟨11,19,29,61⟩) _ checked_11_19_29_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_29_67_71  (hyp : Possible ⟨11,19,29,67⟩) : False := by
  apply leaf (b:=⟨11,19,29,67⟩) (k:=4) (a:=⟨11,19,29,67⟩) _ checked_11_19_29_67_71 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_29_71 {u : ℕ} (_Pu : Nat.Prime u) (lo : 71≤u) (hyp : Possible ⟨11,19,29,u⟩) : False := by
  apply leaf (b:=⟨11,19,29,71⟩) (k:=3) (a:=⟨11,19,29,u⟩) _ checked_11_19_29_71 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_29_67 {u : ℕ} (Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨11,19,29,u⟩) : False := by
  by_cases eq : u=67
  · subst u
    exact node_11_19_29_67_71 hyp
  · exact node_11_19_29_71 Pu (gap_67 Pu (by omega)) hyp

theorem node_11_19_29_61 {u : ℕ} (Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨11,19,29,u⟩) : False := by
  by_cases eq : u=61
  · subst u
    exact node_11_19_29_61_67 hyp
  · exact node_11_19_29_67 Pu (gap_61 Pu (by omega)) hyp

theorem node_11_19_29_59 {u : ℕ} (Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨11,19,29,u⟩) : False := by
  by_cases eq : u=59
  · subst u
    exact node_11_19_29_59_61 hyp
  · exact node_11_19_29_61 Pu (gap_59 Pu (by omega)) hyp

theorem node_11_19_29_53 {u : ℕ} (Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨11,19,29,u⟩) : False := by
  by_cases eq : u=53
  · subst u
    exact node_11_19_29_53_59 hyp
  · exact node_11_19_29_59 Pu (gap_53 Pu (by omega)) hyp

theorem node_11_19_29_47 {u : ℕ} (Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨11,19,29,u⟩) : False := by
  by_cases eq : u=47
  · subst u
    exact node_11_19_29_47_53 hyp
  · exact node_11_19_29_53 Pu (gap_47 Pu (by omega)) hyp

theorem node_11_19_29_43 {u : ℕ} (Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨11,19,29,u⟩) : False := by
  by_cases eq : u=43
  · subst u
    exact node_11_19_29_43_47 hyp
  · exact node_11_19_29_47 Pu (gap_43 Pu (by omega)) hyp

theorem node_11_19_29_41 {u : ℕ} (Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨11,19,29,u⟩) : False := by
  by_cases eq : u=41
  · subst u
    exact node_11_19_29_41_43 hyp
  · exact node_11_19_29_43 Pu (gap_41 Pu (by omega)) hyp

theorem node_11_19_29_37 {u : ℕ} (Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨11,19,29,u⟩) : False := by
  by_cases eq : u=37
  · subst u
    exact node_11_19_29_37_41 hyp
  · exact node_11_19_29_41 Pu (gap_37 Pu (by omega)) hyp

theorem node_11_19_29_31 {u : ℕ} (Pu : Nat.Prime u) (lo : 31≤u) (hyp : Possible ⟨11,19,29,u⟩) : False := by
  by_cases eq : u=31
  · subst u
    exact node_11_19_29_31_37 hyp
  · exact node_11_19_29_37 Pu (gap_31 Pu (by omega)) hyp

theorem node_11_19_31_37 {u : ℕ} (_Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨11,19,31,u⟩) : False := by
  apply leaf (b:=⟨11,19,31,37⟩) (k:=3) (a:=⟨11,19,31,u⟩) _ checked_11_19_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_37_41 {u : ℕ} (_Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨11,19,37,u⟩) : False := by
  apply leaf (b:=⟨11,19,37,41⟩) (k:=3) (a:=⟨11,19,37,u⟩) _ checked_11_19_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_41_43_47  (hyp : Possible ⟨11,19,41,43⟩) : False := by
  apply leaf (b:=⟨11,19,41,43⟩) (k:=4) (a:=⟨11,19,41,43⟩) _ checked_11_19_41_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_41_47_53  (hyp : Possible ⟨11,19,41,47⟩) : False := by
  apply leaf (b:=⟨11,19,41,47⟩) (k:=4) (a:=⟨11,19,41,47⟩) _ checked_11_19_41_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_41_53_59  (hyp : Possible ⟨11,19,41,53⟩) : False := by
  apply leaf (b:=⟨11,19,41,53⟩) (k:=4) (a:=⟨11,19,41,53⟩) _ checked_11_19_41_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_41_59_61  (hyp : Possible ⟨11,19,41,59⟩) : False := by
  apply leaf (b:=⟨11,19,41,59⟩) (k:=4) (a:=⟨11,19,41,59⟩) _ checked_11_19_41_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_41_61_67  (hyp : Possible ⟨11,19,41,61⟩) : False := by
  apply leaf (b:=⟨11,19,41,61⟩) (k:=4) (a:=⟨11,19,41,61⟩) _ checked_11_19_41_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_41_67_71  (hyp : Possible ⟨11,19,41,67⟩) : False := by
  apply leaf (b:=⟨11,19,41,67⟩) (k:=4) (a:=⟨11,19,41,67⟩) _ checked_11_19_41_67_71 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_41_71_73  (hyp : Possible ⟨11,19,41,71⟩) : False := by
  apply leaf (b:=⟨11,19,41,71⟩) (k:=4) (a:=⟨11,19,41,71⟩) _ checked_11_19_41_71_73 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_41_73_79  (hyp : Possible ⟨11,19,41,73⟩) : False := by
  apply leaf (b:=⟨11,19,41,73⟩) (k:=4) (a:=⟨11,19,41,73⟩) _ checked_11_19_41_73_79 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_41_79 {u : ℕ} (_Pu : Nat.Prime u) (lo : 79≤u) (hyp : Possible ⟨11,19,41,u⟩) : False := by
  apply leaf (b:=⟨11,19,41,79⟩) (k:=3) (a:=⟨11,19,41,u⟩) _ checked_11_19_41_79 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_41_73 {u : ℕ} (Pu : Nat.Prime u) (lo : 73≤u) (hyp : Possible ⟨11,19,41,u⟩) : False := by
  by_cases eq : u=73
  · subst u
    exact node_11_19_41_73_79 hyp
  · exact node_11_19_41_79 Pu (gap_73 Pu (by omega)) hyp

theorem node_11_19_41_71 {u : ℕ} (Pu : Nat.Prime u) (lo : 71≤u) (hyp : Possible ⟨11,19,41,u⟩) : False := by
  by_cases eq : u=71
  · subst u
    exact node_11_19_41_71_73 hyp
  · exact node_11_19_41_73 Pu (gap_71 Pu (by omega)) hyp

theorem node_11_19_41_67 {u : ℕ} (Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨11,19,41,u⟩) : False := by
  by_cases eq : u=67
  · subst u
    exact node_11_19_41_67_71 hyp
  · exact node_11_19_41_71 Pu (gap_67 Pu (by omega)) hyp

theorem node_11_19_41_61 {u : ℕ} (Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨11,19,41,u⟩) : False := by
  by_cases eq : u=61
  · subst u
    exact node_11_19_41_61_67 hyp
  · exact node_11_19_41_67 Pu (gap_61 Pu (by omega)) hyp

theorem node_11_19_41_59 {u : ℕ} (Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨11,19,41,u⟩) : False := by
  by_cases eq : u=59
  · subst u
    exact node_11_19_41_59_61 hyp
  · exact node_11_19_41_61 Pu (gap_59 Pu (by omega)) hyp

theorem node_11_19_41_53 {u : ℕ} (Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨11,19,41,u⟩) : False := by
  by_cases eq : u=53
  · subst u
    exact node_11_19_41_53_59 hyp
  · exact node_11_19_41_59 Pu (gap_53 Pu (by omega)) hyp

theorem node_11_19_41_47 {u : ℕ} (Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨11,19,41,u⟩) : False := by
  by_cases eq : u=47
  · subst u
    exact node_11_19_41_47_53 hyp
  · exact node_11_19_41_53 Pu (gap_47 Pu (by omega)) hyp

theorem node_11_19_41_43 {u : ℕ} (Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨11,19,41,u⟩) : False := by
  by_cases eq : u=43
  · subst u
    exact node_11_19_41_43_47 hyp
  · exact node_11_19_41_47 Pu (gap_43 Pu (by omega)) hyp

theorem node_11_19_43_47 {u : ℕ} (_Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨11,19,43,u⟩) : False := by
  apply leaf (b:=⟨11,19,43,47⟩) (k:=3) (a:=⟨11,19,43,u⟩) _ checked_11_19_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_47_53_59  (hyp : Possible ⟨11,19,47,53⟩) : False := by
  apply leaf (b:=⟨11,19,47,53⟩) (k:=4) (a:=⟨11,19,47,53⟩) _ checked_11_19_47_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_47_59_61  (hyp : Possible ⟨11,19,47,59⟩) : False := by
  apply leaf (b:=⟨11,19,47,59⟩) (k:=4) (a:=⟨11,19,47,59⟩) _ checked_11_19_47_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_47_61_67  (hyp : Possible ⟨11,19,47,61⟩) : False := by
  apply leaf (b:=⟨11,19,47,61⟩) (k:=4) (a:=⟨11,19,47,61⟩) _ checked_11_19_47_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_47_67 {u : ℕ} (_Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨11,19,47,u⟩) : False := by
  apply leaf (b:=⟨11,19,47,67⟩) (k:=3) (a:=⟨11,19,47,u⟩) _ checked_11_19_47_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_47_61 {u : ℕ} (Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨11,19,47,u⟩) : False := by
  by_cases eq : u=61
  · subst u
    exact node_11_19_47_61_67 hyp
  · exact node_11_19_47_67 Pu (gap_61 Pu (by omega)) hyp

theorem node_11_19_47_59 {u : ℕ} (Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨11,19,47,u⟩) : False := by
  by_cases eq : u=59
  · subst u
    exact node_11_19_47_59_61 hyp
  · exact node_11_19_47_61 Pu (gap_59 Pu (by omega)) hyp

theorem node_11_19_47_53 {u : ℕ} (Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨11,19,47,u⟩) : False := by
  by_cases eq : u=53
  · subst u
    exact node_11_19_47_53_59 hyp
  · exact node_11_19_47_59 Pu (gap_53 Pu (by omega)) hyp

theorem node_11_19_53_59_61  (hyp : Possible ⟨11,19,53,59⟩) : False := by
  apply leaf (b:=⟨11,19,53,59⟩) (k:=4) (a:=⟨11,19,53,59⟩) _ checked_11_19_53_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_53_61_67  (hyp : Possible ⟨11,19,53,61⟩) : False := by
  apply leaf (b:=⟨11,19,53,61⟩) (k:=4) (a:=⟨11,19,53,61⟩) _ checked_11_19_53_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_53_67_71  (hyp : Possible ⟨11,19,53,67⟩) : False := by
  apply leaf (b:=⟨11,19,53,67⟩) (k:=4) (a:=⟨11,19,53,67⟩) _ checked_11_19_53_67_71 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_53_71_73  (hyp : Possible ⟨11,19,53,71⟩) : False := by
  apply leaf (b:=⟨11,19,53,71⟩) (k:=4) (a:=⟨11,19,53,71⟩) _ checked_11_19_53_71_73 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_53_73_79  (hyp : Possible ⟨11,19,53,73⟩) : False := by
  apply leaf (b:=⟨11,19,53,73⟩) (k:=4) (a:=⟨11,19,53,73⟩) _ checked_11_19_53_73_79 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_53_79 {u : ℕ} (_Pu : Nat.Prime u) (lo : 79≤u) (hyp : Possible ⟨11,19,53,u⟩) : False := by
  apply leaf (b:=⟨11,19,53,79⟩) (k:=3) (a:=⟨11,19,53,u⟩) _ checked_11_19_53_79 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_53_73 {u : ℕ} (Pu : Nat.Prime u) (lo : 73≤u) (hyp : Possible ⟨11,19,53,u⟩) : False := by
  by_cases eq : u=73
  · subst u
    exact node_11_19_53_73_79 hyp
  · exact node_11_19_53_79 Pu (gap_73 Pu (by omega)) hyp

theorem node_11_19_53_71 {u : ℕ} (Pu : Nat.Prime u) (lo : 71≤u) (hyp : Possible ⟨11,19,53,u⟩) : False := by
  by_cases eq : u=71
  · subst u
    exact node_11_19_53_71_73 hyp
  · exact node_11_19_53_73 Pu (gap_71 Pu (by omega)) hyp

theorem node_11_19_53_67 {u : ℕ} (Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨11,19,53,u⟩) : False := by
  by_cases eq : u=67
  · subst u
    exact node_11_19_53_67_71 hyp
  · exact node_11_19_53_71 Pu (gap_67 Pu (by omega)) hyp

theorem node_11_19_53_61 {u : ℕ} (Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨11,19,53,u⟩) : False := by
  by_cases eq : u=61
  · subst u
    exact node_11_19_53_61_67 hyp
  · exact node_11_19_53_67 Pu (gap_61 Pu (by omega)) hyp

theorem node_11_19_53_59 {u : ℕ} (Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨11,19,53,u⟩) : False := by
  by_cases eq : u=59
  · subst u
    exact node_11_19_53_59_61 hyp
  · exact node_11_19_53_61 Pu (gap_59 Pu (by omega)) hyp

theorem node_11_19_59_61_67  (hyp : Possible ⟨11,19,59,61⟩) : False := by
  apply leaf (b:=⟨11,19,59,61⟩) (k:=4) (a:=⟨11,19,59,61⟩) _ checked_11_19_59_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_59_67 {u : ℕ} (_Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨11,19,59,u⟩) : False := by
  apply leaf (b:=⟨11,19,59,67⟩) (k:=3) (a:=⟨11,19,59,u⟩) _ checked_11_19_59_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_59_61 {u : ℕ} (Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨11,19,59,u⟩) : False := by
  by_cases eq : u=61
  · subst u
    exact node_11_19_59_61_67 hyp
  · exact node_11_19_59_67 Pu (gap_61 Pu (by omega)) hyp

theorem node_11_19_61_67 {u : ℕ} (_Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨11,19,61,u⟩) : False := by
  apply leaf (b:=⟨11,19,61,67⟩) (k:=3) (a:=⟨11,19,61,u⟩) _ checked_11_19_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_67_71 {u : ℕ} (_Pu : Nat.Prime u) (lo : 71≤u) (hyp : Possible ⟨11,19,67,u⟩) : False := by
  apply leaf (b:=⟨11,19,67,71⟩) (k:=3) (a:=⟨11,19,67,u⟩) _ checked_11_19_67_71 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_71_73 {u : ℕ} (_Pu : Nat.Prime u) (lo : 73≤u) (hyp : Possible ⟨11,19,71,u⟩) : False := by
  apply leaf (b:=⟨11,19,71,73⟩) (k:=3) (a:=⟨11,19,71,u⟩) _ checked_11_19_71_73 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_73_79 {u : ℕ} (_Pu : Nat.Prime u) (lo : 79≤u) (hyp : Possible ⟨11,19,73,u⟩) : False := by
  apply leaf (b:=⟨11,19,73,79⟩) (k:=3) (a:=⟨11,19,73,u⟩) _ checked_11_19_73_79 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_79_83_89  (hyp : Possible ⟨11,19,79,83⟩) : False := by
  apply leaf (b:=⟨11,19,79,83⟩) (k:=4) (a:=⟨11,19,79,83⟩) _ checked_11_19_79_83_89 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_79_89 {u : ℕ} (_Pu : Nat.Prime u) (lo : 89≤u) (hyp : Possible ⟨11,19,79,u⟩) : False := by
  apply leaf (b:=⟨11,19,79,89⟩) (k:=3) (a:=⟨11,19,79,u⟩) _ checked_11_19_79_89 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_79_83 {u : ℕ} (Pu : Nat.Prime u) (lo : 83≤u) (hyp : Possible ⟨11,19,79,u⟩) : False := by
  by_cases eq : u=83
  · subst u
    exact node_11_19_79_83_89 hyp
  · exact node_11_19_79_89 Pu (gap_83 Pu (by omega)) hyp

theorem node_11_19_83_89 {u : ℕ} (_Pu : Nat.Prime u) (lo : 89≤u) (hyp : Possible ⟨11,19,83,u⟩) : False := by
  apply leaf (b:=⟨11,19,83,89⟩) (k:=3) (a:=⟨11,19,83,u⟩) _ checked_11_19_83_89 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_89_97 {u : ℕ} (_Pu : Nat.Prime u) (lo : 97≤u) (hyp : Possible ⟨11,19,89,u⟩) : False := by
  apply leaf (b:=⟨11,19,89,97⟩) (k:=3) (a:=⟨11,19,89,u⟩) _ checked_11_19_89_97 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_97_101 {u : ℕ} (_Pu : Nat.Prime u) (lo : 101≤u) (hyp : Possible ⟨11,19,97,u⟩) : False := by
  apply leaf (b:=⟨11,19,97,101⟩) (k:=3) (a:=⟨11,19,97,u⟩) _ checked_11_19_97_101 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_101_103 {u : ℕ} (_Pu : Nat.Prime u) (lo : 103≤u) (hyp : Possible ⟨11,19,101,u⟩) : False := by
  apply leaf (b:=⟨11,19,101,103⟩) (k:=3) (a:=⟨11,19,101,u⟩) _ checked_11_19_101_103 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_103_107 {u : ℕ} (_Pu : Nat.Prime u) (lo : 107≤u) (hyp : Possible ⟨11,19,103,u⟩) : False := by
  apply leaf (b:=⟨11,19,103,107⟩) (k:=3) (a:=⟨11,19,103,u⟩) _ checked_11_19_103_107 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_107_109 {u : ℕ} (_Pu : Nat.Prime u) (lo : 109≤u) (hyp : Possible ⟨11,19,107,u⟩) : False := by
  apply leaf (b:=⟨11,19,107,109⟩) (k:=3) (a:=⟨11,19,107,u⟩) _ checked_11_19_107_109 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_109_113 {u : ℕ} (_Pu : Nat.Prime u) (lo : 113≤u) (hyp : Possible ⟨11,19,109,u⟩) : False := by
  apply leaf (b:=⟨11,19,109,113⟩) (k:=3) (a:=⟨11,19,109,u⟩) _ checked_11_19_109_113 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_113 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 113≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  have lou := gap_113 Pu (by omega)
  apply leaf (b:=⟨11,19,113,127⟩) (k:=2) (a:=⟨11,19,t,u⟩) _ checked_11_19_113 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_19_109 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 109≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=109
  · subst t
    exact node_11_19_109_113 Pu (gap_109 Pu (by omega)) hyp
  · exact node_11_19_113 Pt Pu ltu (gap_109 Pt (by omega)) hyp

theorem node_11_19_107 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 107≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=107
  · subst t
    exact node_11_19_107_109 Pu (gap_107 Pu (by omega)) hyp
  · exact node_11_19_109 Pt Pu ltu (gap_107 Pt (by omega)) hyp

theorem node_11_19_103 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 103≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=103
  · subst t
    exact node_11_19_103_107 Pu (gap_103 Pu (by omega)) hyp
  · exact node_11_19_107 Pt Pu ltu (gap_103 Pt (by omega)) hyp

theorem node_11_19_101 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 101≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=101
  · subst t
    exact node_11_19_101_103 Pu (gap_101 Pu (by omega)) hyp
  · exact node_11_19_103 Pt Pu ltu (gap_101 Pt (by omega)) hyp

theorem node_11_19_97 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 97≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=97
  · subst t
    exact node_11_19_97_101 Pu (gap_97 Pu (by omega)) hyp
  · exact node_11_19_101 Pt Pu ltu (gap_97 Pt (by omega)) hyp

theorem node_11_19_89 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 89≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=89
  · subst t
    exact node_11_19_89_97 Pu (gap_89 Pu (by omega)) hyp
  · exact node_11_19_97 Pt Pu ltu (gap_89 Pt (by omega)) hyp

theorem node_11_19_83 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 83≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=83
  · subst t
    exact node_11_19_83_89 Pu (gap_83 Pu (by omega)) hyp
  · exact node_11_19_89 Pt Pu ltu (gap_83 Pt (by omega)) hyp

theorem node_11_19_79 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 79≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=79
  · subst t
    exact node_11_19_79_83 Pu (gap_79 Pu (by omega)) hyp
  · exact node_11_19_83 Pt Pu ltu (gap_79 Pt (by omega)) hyp

theorem node_11_19_73 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 73≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=73
  · subst t
    exact node_11_19_73_79 Pu (gap_73 Pu (by omega)) hyp
  · exact node_11_19_79 Pt Pu ltu (gap_73 Pt (by omega)) hyp

theorem node_11_19_71 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 71≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=71
  · subst t
    exact node_11_19_71_73 Pu (gap_71 Pu (by omega)) hyp
  · exact node_11_19_73 Pt Pu ltu (gap_71 Pt (by omega)) hyp

theorem node_11_19_67 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 67≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=67
  · subst t
    exact node_11_19_67_71 Pu (gap_67 Pu (by omega)) hyp
  · exact node_11_19_71 Pt Pu ltu (gap_67 Pt (by omega)) hyp

theorem node_11_19_61 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 61≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=61
  · subst t
    exact node_11_19_61_67 Pu (gap_61 Pu (by omega)) hyp
  · exact node_11_19_67 Pt Pu ltu (gap_61 Pt (by omega)) hyp

theorem node_11_19_59 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 59≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=59
  · subst t
    exact node_11_19_59_61 Pu (gap_59 Pu (by omega)) hyp
  · exact node_11_19_61 Pt Pu ltu (gap_59 Pt (by omega)) hyp

theorem node_11_19_53 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=53
  · subst t
    exact node_11_19_53_59 Pu (gap_53 Pu (by omega)) hyp
  · exact node_11_19_59 Pt Pu ltu (gap_53 Pt (by omega)) hyp

theorem node_11_19_47 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=47
  · subst t
    exact node_11_19_47_53 Pu (gap_47 Pu (by omega)) hyp
  · exact node_11_19_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp

theorem node_11_19_43 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=43
  · subst t
    exact node_11_19_43_47 Pu (gap_43 Pu (by omega)) hyp
  · exact node_11_19_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp

theorem node_11_19_41 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=41
  · subst t
    exact node_11_19_41_43 Pu (gap_41 Pu (by omega)) hyp
  · exact node_11_19_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp

theorem node_11_19_37 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=37
  · subst t
    exact node_11_19_37_41 Pu (gap_37 Pu (by omega)) hyp
  · exact node_11_19_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp

theorem node_11_19_31 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=31
  · subst t
    exact node_11_19_31_37 Pu (gap_31 Pu (by omega)) hyp
  · exact node_11_19_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp

theorem node_11_19_29 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 29≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=29
  · subst t
    exact node_11_19_29_31 Pu (gap_29 Pu (by omega)) hyp
  · exact node_11_19_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp

theorem node_11_19_23 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 23≤t) (hyp : Possible ⟨11,19,t,u⟩) : False := by
  by_cases eq : t=23
  · subst t
    exact node_11_19_23_29 Pu (gap_23 Pu (by omega)) hyp
  · exact node_11_19_29 Pt Pu ltu (gap_23 Pt (by omega)) hyp

theorem node_11_23_29_31 {u : ℕ} (_Pu : Nat.Prime u) (lo : 31≤u) (hyp : Possible ⟨11,23,29,u⟩) : False := by
  apply leaf (b:=⟨11,23,29,31⟩) (k:=3) (a:=⟨11,23,29,u⟩) _ checked_11_23_29_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_23_31_37 {u : ℕ} (_Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨11,23,31,u⟩) : False := by
  apply leaf (b:=⟨11,23,31,37⟩) (k:=3) (a:=⟨11,23,31,u⟩) _ checked_11_23_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_23_37_41 {u : ℕ} (_Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨11,23,37,u⟩) : False := by
  apply leaf (b:=⟨11,23,37,41⟩) (k:=3) (a:=⟨11,23,37,u⟩) _ checked_11_23_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_23_41_43 {u : ℕ} (_Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨11,23,41,u⟩) : False := by
  apply leaf (b:=⟨11,23,41,43⟩) (k:=3) (a:=⟨11,23,41,u⟩) _ checked_11_23_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_23_43_47 {u : ℕ} (_Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨11,23,43,u⟩) : False := by
  apply leaf (b:=⟨11,23,43,47⟩) (k:=3) (a:=⟨11,23,43,u⟩) _ checked_11_23_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_23_47_53 {u : ℕ} (_Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨11,23,47,u⟩) : False := by
  apply leaf (b:=⟨11,23,47,53⟩) (k:=3) (a:=⟨11,23,47,u⟩) _ checked_11_23_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_23_53 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨11,23,t,u⟩) : False := by
  have lou := gap_53 Pu (by omega)
  apply leaf (b:=⟨11,23,53,59⟩) (k:=2) (a:=⟨11,23,t,u⟩) _ checked_11_23_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_23_47 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨11,23,t,u⟩) : False := by
  by_cases eq : t=47
  · subst t
    exact node_11_23_47_53 Pu (gap_47 Pu (by omega)) hyp
  · exact node_11_23_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp

theorem node_11_23_43 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨11,23,t,u⟩) : False := by
  by_cases eq : t=43
  · subst t
    exact node_11_23_43_47 Pu (gap_43 Pu (by omega)) hyp
  · exact node_11_23_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp

theorem node_11_23_41 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨11,23,t,u⟩) : False := by
  by_cases eq : t=41
  · subst t
    exact node_11_23_41_43 Pu (gap_41 Pu (by omega)) hyp
  · exact node_11_23_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp

theorem node_11_23_37 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨11,23,t,u⟩) : False := by
  by_cases eq : t=37
  · subst t
    exact node_11_23_37_41 Pu (gap_37 Pu (by omega)) hyp
  · exact node_11_23_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp

theorem node_11_23_31 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨11,23,t,u⟩) : False := by
  by_cases eq : t=31
  · subst t
    exact node_11_23_31_37 Pu (gap_31 Pu (by omega)) hyp
  · exact node_11_23_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp

theorem node_11_23_29 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 29≤t) (hyp : Possible ⟨11,23,t,u⟩) : False := by
  by_cases eq : t=29
  · subst t
    exact node_11_23_29_31 Pu (gap_29 Pu (by omega)) hyp
  · exact node_11_23_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp

theorem node_11_29_31_37 {u : ℕ} (_Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨11,29,31,u⟩) : False := by
  apply leaf (b:=⟨11,29,31,37⟩) (k:=3) (a:=⟨11,29,31,u⟩) _ checked_11_29_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_29_37_41 {u : ℕ} (_Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨11,29,37,u⟩) : False := by
  apply leaf (b:=⟨11,29,37,41⟩) (k:=3) (a:=⟨11,29,37,u⟩) _ checked_11_29_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_29_41_43 {u : ℕ} (_Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨11,29,41,u⟩) : False := by
  apply leaf (b:=⟨11,29,41,43⟩) (k:=3) (a:=⟨11,29,41,u⟩) _ checked_11_29_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_29_43_47 {u : ℕ} (_Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨11,29,43,u⟩) : False := by
  apply leaf (b:=⟨11,29,43,47⟩) (k:=3) (a:=⟨11,29,43,u⟩) _ checked_11_29_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_29_47_53 {u : ℕ} (_Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨11,29,47,u⟩) : False := by
  apply leaf (b:=⟨11,29,47,53⟩) (k:=3) (a:=⟨11,29,47,u⟩) _ checked_11_29_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_29_53 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨11,29,t,u⟩) : False := by
  have lou := gap_53 Pu (by omega)
  apply leaf (b:=⟨11,29,53,59⟩) (k:=2) (a:=⟨11,29,t,u⟩) _ checked_11_29_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_29_47 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨11,29,t,u⟩) : False := by
  by_cases eq : t=47
  · subst t
    exact node_11_29_47_53 Pu (gap_47 Pu (by omega)) hyp
  · exact node_11_29_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp

theorem node_11_29_43 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨11,29,t,u⟩) : False := by
  by_cases eq : t=43
  · subst t
    exact node_11_29_43_47 Pu (gap_43 Pu (by omega)) hyp
  · exact node_11_29_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp

theorem node_11_29_41 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨11,29,t,u⟩) : False := by
  by_cases eq : t=41
  · subst t
    exact node_11_29_41_43 Pu (gap_41 Pu (by omega)) hyp
  · exact node_11_29_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp

theorem node_11_29_37 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨11,29,t,u⟩) : False := by
  by_cases eq : t=37
  · subst t
    exact node_11_29_37_41 Pu (gap_37 Pu (by omega)) hyp
  · exact node_11_29_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp

theorem node_11_29_31 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨11,29,t,u⟩) : False := by
  by_cases eq : t=31
  · subst t
    exact node_11_29_31_37 Pu (gap_31 Pu (by omega)) hyp
  · exact node_11_29_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp

theorem node_11_31_37 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨11,31,t,u⟩) : False := by
  have lou := gap_37 Pu (by omega)
  apply leaf (b:=⟨11,31,37,41⟩) (k:=2) (a:=⟨11,31,t,u⟩) _ checked_11_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_37_41_43 {u : ℕ} (_Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨11,37,41,u⟩) : False := by
  apply leaf (b:=⟨11,37,41,43⟩) (k:=3) (a:=⟨11,37,41,u⟩) _ checked_11_37_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_37_43_47 {u : ℕ} (_Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨11,37,43,u⟩) : False := by
  apply leaf (b:=⟨11,37,43,47⟩) (k:=3) (a:=⟨11,37,43,u⟩) _ checked_11_37_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_37_47_53 {u : ℕ} (_Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨11,37,47,u⟩) : False := by
  apply leaf (b:=⟨11,37,47,53⟩) (k:=3) (a:=⟨11,37,47,u⟩) _ checked_11_37_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_37_53_59 {u : ℕ} (_Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨11,37,53,u⟩) : False := by
  apply leaf (b:=⟨11,37,53,59⟩) (k:=3) (a:=⟨11,37,53,u⟩) _ checked_11_37_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_37_59 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 59≤t) (hyp : Possible ⟨11,37,t,u⟩) : False := by
  have lou := gap_59 Pu (by omega)
  apply leaf (b:=⟨11,37,59,61⟩) (k:=2) (a:=⟨11,37,t,u⟩) _ checked_11_37_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_37_53 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨11,37,t,u⟩) : False := by
  by_cases eq : t=53
  · subst t
    exact node_11_37_53_59 Pu (gap_53 Pu (by omega)) hyp
  · exact node_11_37_59 Pt Pu ltu (gap_53 Pt (by omega)) hyp

theorem node_11_37_47 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨11,37,t,u⟩) : False := by
  by_cases eq : t=47
  · subst t
    exact node_11_37_47_53 Pu (gap_47 Pu (by omega)) hyp
  · exact node_11_37_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp

theorem node_11_37_43 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨11,37,t,u⟩) : False := by
  by_cases eq : t=43
  · subst t
    exact node_11_37_43_47 Pu (gap_43 Pu (by omega)) hyp
  · exact node_11_37_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp

theorem node_11_37_41 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨11,37,t,u⟩) : False := by
  by_cases eq : t=41
  · subst t
    exact node_11_37_41_43 Pu (gap_41 Pu (by omega)) hyp
  · exact node_11_37_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp

theorem node_11_41_43_47 {u : ℕ} (_Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨11,41,43,u⟩) : False := by
  apply leaf (b:=⟨11,41,43,47⟩) (k:=3) (a:=⟨11,41,43,u⟩) _ checked_11_41_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_41_47_53 {u : ℕ} (_Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨11,41,47,u⟩) : False := by
  apply leaf (b:=⟨11,41,47,53⟩) (k:=3) (a:=⟨11,41,47,u⟩) _ checked_11_41_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_41_53 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨11,41,t,u⟩) : False := by
  have lou := gap_53 Pu (by omega)
  apply leaf (b:=⟨11,41,53,59⟩) (k:=2) (a:=⟨11,41,t,u⟩) _ checked_11_41_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_41_47 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨11,41,t,u⟩) : False := by
  by_cases eq : t=47
  · subst t
    exact node_11_41_47_53 Pu (gap_47 Pu (by omega)) hyp
  · exact node_11_41_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp

theorem node_11_41_43 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨11,41,t,u⟩) : False := by
  by_cases eq : t=43
  · subst t
    exact node_11_41_43_47 Pu (gap_43 Pu (by omega)) hyp
  · exact node_11_41_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp

theorem node_11_43_47 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨11,43,t,u⟩) : False := by
  have lou := gap_47 Pu (by omega)
  apply leaf (b:=⟨11,43,47,53⟩) (k:=2) (a:=⟨11,43,t,u⟩) _ checked_11_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_47_53 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨11,47,t,u⟩) : False := by
  have lou := gap_53 Pu (by omega)
  apply leaf (b:=⟨11,47,53,59⟩) (k:=2) (a:=⟨11,47,t,u⟩) _ checked_11_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_53_59 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 59≤t) (hyp : Possible ⟨11,53,t,u⟩) : False := by
  have lou := gap_59 Pu (by omega)
  apply leaf (b:=⟨11,53,59,61⟩) (k:=2) (a:=⟨11,53,t,u⟩) _ checked_11_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_59_61 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 61≤t) (hyp : Possible ⟨11,59,t,u⟩) : False := by
  have lou := gap_61 Pu (by omega)
  apply leaf (b:=⟨11,59,61,67⟩) (k:=2) (a:=⟨11,59,t,u⟩) _ checked_11_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_61_67 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 67≤t) (hyp : Possible ⟨11,61,t,u⟩) : False := by
  have lou := gap_67 Pu (by omega)
  apply leaf (b:=⟨11,61,67,71⟩) (k:=2) (a:=⟨11,61,t,u⟩) _ checked_11_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_67_71 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 71≤t) (hyp : Possible ⟨11,67,t,u⟩) : False := by
  have lou := gap_71 Pu (by omega)
  apply leaf (b:=⟨11,67,71,73⟩) (k:=2) (a:=⟨11,67,t,u⟩) _ checked_11_67_71 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_71 {z t u : ℕ} (_Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 71≤z) (hyp : Possible ⟨11,z,t,u⟩) : False := by
  have lot := gap_71 Pt (by omega)
  have lou := gap_73 Pu (by omega)
  apply leaf (b:=⟨11,71,73,79⟩) (k:=1) (a:=⟨11,z,t,u⟩) _ checked_11_71 hyp
  constructor <;> dsimp only <;> omega

theorem node_11_67 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 67≤z) (hyp : Possible ⟨11,z,t,u⟩) : False := by
  by_cases eq : z=67
  · subst z
    exact node_11_67_71 Pt Pu ltu (gap_67 Pt (by omega)) hyp
  · exact node_11_71 Pz Pt Pu ltt ltu (gap_67 Pz (by omega)) hyp

theorem node_11_61 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 61≤z) (hyp : Possible ⟨11,z,t,u⟩) : False := by
  by_cases eq : z=61
  · subst z
    exact node_11_61_67 Pt Pu ltu (gap_61 Pt (by omega)) hyp
  · exact node_11_67 Pz Pt Pu ltt ltu (gap_61 Pz (by omega)) hyp

theorem node_11_59 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 59≤z) (hyp : Possible ⟨11,z,t,u⟩) : False := by
  by_cases eq : z=59
  · subst z
    exact node_11_59_61 Pt Pu ltu (gap_59 Pt (by omega)) hyp
  · exact node_11_61 Pz Pt Pu ltt ltu (gap_59 Pz (by omega)) hyp

theorem node_11_53 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 53≤z) (hyp : Possible ⟨11,z,t,u⟩) : False := by
  by_cases eq : z=53
  · subst z
    exact node_11_53_59 Pt Pu ltu (gap_53 Pt (by omega)) hyp
  · exact node_11_59 Pz Pt Pu ltt ltu (gap_53 Pz (by omega)) hyp

theorem node_11_47 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 47≤z) (hyp : Possible ⟨11,z,t,u⟩) : False := by
  by_cases eq : z=47
  · subst z
    exact node_11_47_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp
  · exact node_11_53 Pz Pt Pu ltt ltu (gap_47 Pz (by omega)) hyp

theorem node_11_43 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 43≤z) (hyp : Possible ⟨11,z,t,u⟩) : False := by
  by_cases eq : z=43
  · subst z
    exact node_11_43_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp
  · exact node_11_47 Pz Pt Pu ltt ltu (gap_43 Pz (by omega)) hyp

theorem node_11_41 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 41≤z) (hyp : Possible ⟨11,z,t,u⟩) : False := by
  by_cases eq : z=41
  · subst z
    exact node_11_41_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp
  · exact node_11_43 Pz Pt Pu ltt ltu (gap_41 Pz (by omega)) hyp

theorem node_11_37 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 37≤z) (hyp : Possible ⟨11,z,t,u⟩) : False := by
  by_cases eq : z=37
  · subst z
    exact node_11_37_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp
  · exact node_11_41 Pz Pt Pu ltt ltu (gap_37 Pz (by omega)) hyp

theorem node_11_31 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 31≤z) (hyp : Possible ⟨11,z,t,u⟩) : False := by
  by_cases eq : z=31
  · subst z
    exact node_11_31_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp
  · exact node_11_37 Pz Pt Pu ltt ltu (gap_31 Pz (by omega)) hyp

theorem node_11_29 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 29≤z) (hyp : Possible ⟨11,z,t,u⟩) : False := by
  by_cases eq : z=29
  · subst z
    exact node_11_29_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp
  · exact node_11_31 Pz Pt Pu ltt ltu (gap_29 Pz (by omega)) hyp

theorem node_11_23 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 23≤z) (hyp : Possible ⟨11,z,t,u⟩) : False := by
  by_cases eq : z=23
  · subst z
    exact node_11_23_29 Pt Pu ltu (gap_23 Pt (by omega)) hyp
  · exact node_11_29 Pz Pt Pu ltt ltu (gap_23 Pz (by omega)) hyp

theorem node_11_19 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 19≤z) (hyp : Possible ⟨11,z,t,u⟩) : False := by
  by_cases eq : z=19
  · subst z
    exact node_11_19_23 Pt Pu ltu (gap_19 Pt (by omega)) hyp
  · exact node_11_23 Pz Pt Pu ltt ltu (gap_19 Pz (by omega)) hyp

theorem node_11_17 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 17≤z) (hyp : Possible ⟨11,z,t,u⟩) : False := by
  by_cases eq : z=17
  · subst z
    exact node_11_17_19 Pt Pu ltu (gap_17 Pt (by omega)) hyp
  · exact node_11_19 Pz Pt Pu ltt ltu (gap_17 Pz (by omega)) hyp

theorem node_11_13 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 13≤z) (hyp : Possible ⟨11,z,t,u⟩) : False := by
  by_cases eq : z=13
  · subst z
    exact node_11_13_17 Pt Pu ltu (gap_13 Pt (by omega)) hyp
  · exact node_11_17 Pz Pt Pu ltt ltu (gap_13 Pz (by omega)) hyp

theorem node_13_17_19_23_29  (hyp : Possible ⟨13,17,19,23⟩) : False := by
  apply leaf (b:=⟨13,17,19,23⟩) (k:=4) (a:=⟨13,17,19,23⟩) _ checked_13_17_19_23_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_13_17_19_29 {u : ℕ} (_Pu : Nat.Prime u) (lo : 29≤u) (hyp : Possible ⟨13,17,19,u⟩) : False := by
  apply leaf (b:=⟨13,17,19,29⟩) (k:=3) (a:=⟨13,17,19,u⟩) _ checked_13_17_19_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_13_17_19_23 {u : ℕ} (Pu : Nat.Prime u) (lo : 23≤u) (hyp : Possible ⟨13,17,19,u⟩) : False := by
  by_cases eq : u=23
  · subst u
    exact node_13_17_19_23_29 hyp
  · exact node_13_17_19_29 Pu (gap_23 Pu (by omega)) hyp

theorem node_13_17_23_29 {u : ℕ} (_Pu : Nat.Prime u) (lo : 29≤u) (hyp : Possible ⟨13,17,23,u⟩) : False := by
  apply leaf (b:=⟨13,17,23,29⟩) (k:=3) (a:=⟨13,17,23,u⟩) _ checked_13_17_23_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_13_17_29_31 {u : ℕ} (_Pu : Nat.Prime u) (lo : 31≤u) (hyp : Possible ⟨13,17,29,u⟩) : False := by
  apply leaf (b:=⟨13,17,29,31⟩) (k:=3) (a:=⟨13,17,29,u⟩) _ checked_13_17_29_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_13_17_31 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨13,17,t,u⟩) : False := by
  have lou := gap_31 Pu (by omega)
  apply leaf (b:=⟨13,17,31,37⟩) (k:=2) (a:=⟨13,17,t,u⟩) _ checked_13_17_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_13_17_29 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 29≤t) (hyp : Possible ⟨13,17,t,u⟩) : False := by
  by_cases eq : t=29
  · subst t
    exact node_13_17_29_31 Pu (gap_29 Pu (by omega)) hyp
  · exact node_13_17_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp

theorem node_13_17_23 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 23≤t) (hyp : Possible ⟨13,17,t,u⟩) : False := by
  by_cases eq : t=23
  · subst t
    exact node_13_17_23_29 Pu (gap_23 Pu (by omega)) hyp
  · exact node_13_17_29 Pt Pu ltu (gap_23 Pt (by omega)) hyp

theorem node_13_17_19 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 19≤t) (hyp : Possible ⟨13,17,t,u⟩) : False := by
  by_cases eq : t=19
  · subst t
    exact node_13_17_19_23 Pu (gap_19 Pu (by omega)) hyp
  · exact node_13_17_23 Pt Pu ltu (gap_19 Pt (by omega)) hyp

theorem node_13_19_23_29 {u : ℕ} (_Pu : Nat.Prime u) (lo : 29≤u) (hyp : Possible ⟨13,19,23,u⟩) : False := by
  apply leaf (b:=⟨13,19,23,29⟩) (k:=3) (a:=⟨13,19,23,u⟩) _ checked_13_19_23_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_13_19_29_31 {u : ℕ} (_Pu : Nat.Prime u) (lo : 31≤u) (hyp : Possible ⟨13,19,29,u⟩) : False := by
  apply leaf (b:=⟨13,19,29,31⟩) (k:=3) (a:=⟨13,19,29,u⟩) _ checked_13_19_29_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_13_19_31_37 {u : ℕ} (_Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨13,19,31,u⟩) : False := by
  apply leaf (b:=⟨13,19,31,37⟩) (k:=3) (a:=⟨13,19,31,u⟩) _ checked_13_19_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_13_19_37_41 {u : ℕ} (_Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨13,19,37,u⟩) : False := by
  apply leaf (b:=⟨13,19,37,41⟩) (k:=3) (a:=⟨13,19,37,u⟩) _ checked_13_19_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_13_19_41 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨13,19,t,u⟩) : False := by
  have lou := gap_41 Pu (by omega)
  apply leaf (b:=⟨13,19,41,43⟩) (k:=2) (a:=⟨13,19,t,u⟩) _ checked_13_19_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_13_19_37 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨13,19,t,u⟩) : False := by
  by_cases eq : t=37
  · subst t
    exact node_13_19_37_41 Pu (gap_37 Pu (by omega)) hyp
  · exact node_13_19_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp

theorem node_13_19_31 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨13,19,t,u⟩) : False := by
  by_cases eq : t=31
  · subst t
    exact node_13_19_31_37 Pu (gap_31 Pu (by omega)) hyp
  · exact node_13_19_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp

theorem node_13_19_29 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 29≤t) (hyp : Possible ⟨13,19,t,u⟩) : False := by
  by_cases eq : t=29
  · subst t
    exact node_13_19_29_31 Pu (gap_29 Pu (by omega)) hyp
  · exact node_13_19_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp

theorem node_13_19_23 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 23≤t) (hyp : Possible ⟨13,19,t,u⟩) : False := by
  by_cases eq : t=23
  · subst t
    exact node_13_19_23_29 Pu (gap_23 Pu (by omega)) hyp
  · exact node_13_19_29 Pt Pu ltu (gap_23 Pt (by omega)) hyp

theorem node_13_23_29 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 29≤t) (hyp : Possible ⟨13,23,t,u⟩) : False := by
  have lou := gap_29 Pu (by omega)
  apply leaf (b:=⟨13,23,29,31⟩) (k:=2) (a:=⟨13,23,t,u⟩) _ checked_13_23_29 hyp
  constructor <;> dsimp only <;> omega

theorem node_13_29_31 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨13,29,t,u⟩) : False := by
  have lou := gap_31 Pu (by omega)
  apply leaf (b:=⟨13,29,31,37⟩) (k:=2) (a:=⟨13,29,t,u⟩) _ checked_13_29_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_13_31_37 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨13,31,t,u⟩) : False := by
  have lou := gap_37 Pu (by omega)
  apply leaf (b:=⟨13,31,37,41⟩) (k:=2) (a:=⟨13,31,t,u⟩) _ checked_13_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_13_37 {z t u : ℕ} (_Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 37≤z) (hyp : Possible ⟨13,z,t,u⟩) : False := by
  have lot := gap_37 Pt (by omega)
  have lou := gap_41 Pu (by omega)
  apply leaf (b:=⟨13,37,41,43⟩) (k:=1) (a:=⟨13,z,t,u⟩) _ checked_13_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_13_31 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 31≤z) (hyp : Possible ⟨13,z,t,u⟩) : False := by
  by_cases eq : z=31
  · subst z
    exact node_13_31_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp
  · exact node_13_37 Pz Pt Pu ltt ltu (gap_31 Pz (by omega)) hyp

theorem node_13_29 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 29≤z) (hyp : Possible ⟨13,z,t,u⟩) : False := by
  by_cases eq : z=29
  · subst z
    exact node_13_29_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp
  · exact node_13_31 Pz Pt Pu ltt ltu (gap_29 Pz (by omega)) hyp

theorem node_13_23 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 23≤z) (hyp : Possible ⟨13,z,t,u⟩) : False := by
  by_cases eq : z=23
  · subst z
    exact node_13_23_29 Pt Pu ltu (gap_23 Pt (by omega)) hyp
  · exact node_13_29 Pz Pt Pu ltt ltu (gap_23 Pz (by omega)) hyp

theorem node_13_19 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 19≤z) (hyp : Possible ⟨13,z,t,u⟩) : False := by
  by_cases eq : z=19
  · subst z
    exact node_13_19_23 Pt Pu ltu (gap_19 Pt (by omega)) hyp
  · exact node_13_23 Pz Pt Pu ltt ltu (gap_19 Pz (by omega)) hyp

theorem node_13_17 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 17≤z) (hyp : Possible ⟨13,z,t,u⟩) : False := by
  by_cases eq : z=17
  · subst z
    exact node_13_17_19 Pt Pu ltu (gap_17 Pt (by omega)) hyp
  · exact node_13_19 Pz Pt Pu ltt ltu (gap_17 Pz (by omega)) hyp

theorem node_17_19_23_29_31  (hyp : Possible ⟨17,19,23,29⟩) : False := by
  apply leaf (b:=⟨17,19,23,29⟩) (k:=4) (a:=⟨17,19,23,29⟩) _ checked_17_19_23_29_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_23_31_37  (hyp : Possible ⟨17,19,23,31⟩) : False := by
  apply leaf (b:=⟨17,19,23,31⟩) (k:=4) (a:=⟨17,19,23,31⟩) _ checked_17_19_23_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_23_37_41  (hyp : Possible ⟨17,19,23,37⟩) : False := by
  apply leaf (b:=⟨17,19,23,37⟩) (k:=4) (a:=⟨17,19,23,37⟩) _ checked_17_19_23_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_23_41_43  (hyp : Possible ⟨17,19,23,41⟩) : False := by
  apply leaf (b:=⟨17,19,23,41⟩) (k:=4) (a:=⟨17,19,23,41⟩) _ checked_17_19_23_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_23_43_47  (hyp : Possible ⟨17,19,23,43⟩) : False := by
  apply leaf (b:=⟨17,19,23,43⟩) (k:=4) (a:=⟨17,19,23,43⟩) _ checked_17_19_23_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_23_47_53  (hyp : Possible ⟨17,19,23,47⟩) : False := by
  apply leaf (b:=⟨17,19,23,47⟩) (k:=4) (a:=⟨17,19,23,47⟩) _ checked_17_19_23_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_23_53_59  (hyp : Possible ⟨17,19,23,53⟩) : False := by
  apply leaf (b:=⟨17,19,23,53⟩) (k:=4) (a:=⟨17,19,23,53⟩) _ checked_17_19_23_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_23_59_61  (hyp : Possible ⟨17,19,23,59⟩) : False := by
  apply leaf (b:=⟨17,19,23,59⟩) (k:=4) (a:=⟨17,19,23,59⟩) _ checked_17_19_23_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_23_61_67  (hyp : Possible ⟨17,19,23,61⟩) : False := by
  apply leaf (b:=⟨17,19,23,61⟩) (k:=4) (a:=⟨17,19,23,61⟩) _ checked_17_19_23_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_23_67 {u : ℕ} (_Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨17,19,23,u⟩) : False := by
  apply leaf (b:=⟨17,19,23,67⟩) (k:=3) (a:=⟨17,19,23,u⟩) _ checked_17_19_23_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_23_61 {u : ℕ} (Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨17,19,23,u⟩) : False := by
  by_cases eq : u=61
  · subst u
    exact node_17_19_23_61_67 hyp
  · exact node_17_19_23_67 Pu (gap_61 Pu (by omega)) hyp

theorem node_17_19_23_59 {u : ℕ} (Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨17,19,23,u⟩) : False := by
  by_cases eq : u=59
  · subst u
    exact node_17_19_23_59_61 hyp
  · exact node_17_19_23_61 Pu (gap_59 Pu (by omega)) hyp

theorem node_17_19_23_53 {u : ℕ} (Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨17,19,23,u⟩) : False := by
  by_cases eq : u=53
  · subst u
    exact node_17_19_23_53_59 hyp
  · exact node_17_19_23_59 Pu (gap_53 Pu (by omega)) hyp

theorem node_17_19_23_47 {u : ℕ} (Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨17,19,23,u⟩) : False := by
  by_cases eq : u=47
  · subst u
    exact node_17_19_23_47_53 hyp
  · exact node_17_19_23_53 Pu (gap_47 Pu (by omega)) hyp

theorem node_17_19_23_43 {u : ℕ} (Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨17,19,23,u⟩) : False := by
  by_cases eq : u=43
  · subst u
    exact node_17_19_23_43_47 hyp
  · exact node_17_19_23_47 Pu (gap_43 Pu (by omega)) hyp

theorem node_17_19_23_41 {u : ℕ} (Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨17,19,23,u⟩) : False := by
  by_cases eq : u=41
  · subst u
    exact node_17_19_23_41_43 hyp
  · exact node_17_19_23_43 Pu (gap_41 Pu (by omega)) hyp

theorem node_17_19_23_37 {u : ℕ} (Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨17,19,23,u⟩) : False := by
  by_cases eq : u=37
  · subst u
    exact node_17_19_23_37_41 hyp
  · exact node_17_19_23_41 Pu (gap_37 Pu (by omega)) hyp

theorem node_17_19_23_31 {u : ℕ} (Pu : Nat.Prime u) (lo : 31≤u) (hyp : Possible ⟨17,19,23,u⟩) : False := by
  by_cases eq : u=31
  · subst u
    exact node_17_19_23_31_37 hyp
  · exact node_17_19_23_37 Pu (gap_31 Pu (by omega)) hyp

theorem node_17_19_23_29 {u : ℕ} (Pu : Nat.Prime u) (lo : 29≤u) (hyp : Possible ⟨17,19,23,u⟩) : False := by
  by_cases eq : u=29
  · subst u
    exact node_17_19_23_29_31 hyp
  · exact node_17_19_23_31 Pu (gap_29 Pu (by omega)) hyp

theorem node_17_19_29_31_37  (hyp : Possible ⟨17,19,29,31⟩) : False := by
  apply leaf (b:=⟨17,19,29,31⟩) (k:=4) (a:=⟨17,19,29,31⟩) _ checked_17_19_29_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_29_37_41  (hyp : Possible ⟨17,19,29,37⟩) : False := by
  apply leaf (b:=⟨17,19,29,37⟩) (k:=4) (a:=⟨17,19,29,37⟩) _ checked_17_19_29_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_29_41_43  (hyp : Possible ⟨17,19,29,41⟩) : False := by
  apply leaf (b:=⟨17,19,29,41⟩) (k:=4) (a:=⟨17,19,29,41⟩) _ checked_17_19_29_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_29_43_47  (hyp : Possible ⟨17,19,29,43⟩) : False := by
  apply leaf (b:=⟨17,19,29,43⟩) (k:=4) (a:=⟨17,19,29,43⟩) _ checked_17_19_29_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_29_47_53  (hyp : Possible ⟨17,19,29,47⟩) : False := by
  apply leaf (b:=⟨17,19,29,47⟩) (k:=4) (a:=⟨17,19,29,47⟩) _ checked_17_19_29_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_29_53_59  (hyp : Possible ⟨17,19,29,53⟩) : False := by
  apply leaf (b:=⟨17,19,29,53⟩) (k:=4) (a:=⟨17,19,29,53⟩) _ checked_17_19_29_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_29_59 {u : ℕ} (_Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨17,19,29,u⟩) : False := by
  apply leaf (b:=⟨17,19,29,59⟩) (k:=3) (a:=⟨17,19,29,u⟩) _ checked_17_19_29_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_29_53 {u : ℕ} (Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨17,19,29,u⟩) : False := by
  by_cases eq : u=53
  · subst u
    exact node_17_19_29_53_59 hyp
  · exact node_17_19_29_59 Pu (gap_53 Pu (by omega)) hyp

theorem node_17_19_29_47 {u : ℕ} (Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨17,19,29,u⟩) : False := by
  by_cases eq : u=47
  · subst u
    exact node_17_19_29_47_53 hyp
  · exact node_17_19_29_53 Pu (gap_47 Pu (by omega)) hyp

theorem node_17_19_29_43 {u : ℕ} (Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨17,19,29,u⟩) : False := by
  by_cases eq : u=43
  · subst u
    exact node_17_19_29_43_47 hyp
  · exact node_17_19_29_47 Pu (gap_43 Pu (by omega)) hyp

theorem node_17_19_29_41 {u : ℕ} (Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨17,19,29,u⟩) : False := by
  by_cases eq : u=41
  · subst u
    exact node_17_19_29_41_43 hyp
  · exact node_17_19_29_43 Pu (gap_41 Pu (by omega)) hyp

theorem node_17_19_29_37 {u : ℕ} (Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨17,19,29,u⟩) : False := by
  by_cases eq : u=37
  · subst u
    exact node_17_19_29_37_41 hyp
  · exact node_17_19_29_41 Pu (gap_37 Pu (by omega)) hyp

theorem node_17_19_29_31 {u : ℕ} (Pu : Nat.Prime u) (lo : 31≤u) (hyp : Possible ⟨17,19,29,u⟩) : False := by
  by_cases eq : u=31
  · subst u
    exact node_17_19_29_31_37 hyp
  · exact node_17_19_29_37 Pu (gap_31 Pu (by omega)) hyp

theorem node_17_19_31_37 {u : ℕ} (_Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨17,19,31,u⟩) : False := by
  apply leaf (b:=⟨17,19,31,37⟩) (k:=3) (a:=⟨17,19,31,u⟩) _ checked_17_19_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_37_41 {u : ℕ} (_Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨17,19,37,u⟩) : False := by
  apply leaf (b:=⟨17,19,37,41⟩) (k:=3) (a:=⟨17,19,37,u⟩) _ checked_17_19_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_41_43_47  (hyp : Possible ⟨17,19,41,43⟩) : False := by
  apply leaf (b:=⟨17,19,41,43⟩) (k:=4) (a:=⟨17,19,41,43⟩) _ checked_17_19_41_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_41_47_53  (hyp : Possible ⟨17,19,41,47⟩) : False := by
  apply leaf (b:=⟨17,19,41,47⟩) (k:=4) (a:=⟨17,19,41,47⟩) _ checked_17_19_41_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_41_53_59  (hyp : Possible ⟨17,19,41,53⟩) : False := by
  apply leaf (b:=⟨17,19,41,53⟩) (k:=4) (a:=⟨17,19,41,53⟩) _ checked_17_19_41_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_41_59_61  (hyp : Possible ⟨17,19,41,59⟩) : False := by
  apply leaf (b:=⟨17,19,41,59⟩) (k:=4) (a:=⟨17,19,41,59⟩) _ checked_17_19_41_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_41_61_67  (hyp : Possible ⟨17,19,41,61⟩) : False := by
  apply leaf (b:=⟨17,19,41,61⟩) (k:=4) (a:=⟨17,19,41,61⟩) _ checked_17_19_41_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_41_67 {u : ℕ} (_Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨17,19,41,u⟩) : False := by
  apply leaf (b:=⟨17,19,41,67⟩) (k:=3) (a:=⟨17,19,41,u⟩) _ checked_17_19_41_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_41_61 {u : ℕ} (Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨17,19,41,u⟩) : False := by
  by_cases eq : u=61
  · subst u
    exact node_17_19_41_61_67 hyp
  · exact node_17_19_41_67 Pu (gap_61 Pu (by omega)) hyp

theorem node_17_19_41_59 {u : ℕ} (Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨17,19,41,u⟩) : False := by
  by_cases eq : u=59
  · subst u
    exact node_17_19_41_59_61 hyp
  · exact node_17_19_41_61 Pu (gap_59 Pu (by omega)) hyp

theorem node_17_19_41_53 {u : ℕ} (Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨17,19,41,u⟩) : False := by
  by_cases eq : u=53
  · subst u
    exact node_17_19_41_53_59 hyp
  · exact node_17_19_41_59 Pu (gap_53 Pu (by omega)) hyp

theorem node_17_19_41_47 {u : ℕ} (Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨17,19,41,u⟩) : False := by
  by_cases eq : u=47
  · subst u
    exact node_17_19_41_47_53 hyp
  · exact node_17_19_41_53 Pu (gap_47 Pu (by omega)) hyp

theorem node_17_19_41_43 {u : ℕ} (Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨17,19,41,u⟩) : False := by
  by_cases eq : u=43
  · subst u
    exact node_17_19_41_43_47 hyp
  · exact node_17_19_41_47 Pu (gap_43 Pu (by omega)) hyp

theorem node_17_19_43_47_53  (hyp : Possible ⟨17,19,43,47⟩) : False := by
  apply leaf (b:=⟨17,19,43,47⟩) (k:=4) (a:=⟨17,19,43,47⟩) _ checked_17_19_43_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_43_53_59  (hyp : Possible ⟨17,19,43,53⟩) : False := by
  apply leaf (b:=⟨17,19,43,53⟩) (k:=4) (a:=⟨17,19,43,53⟩) _ checked_17_19_43_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_43_59 {u : ℕ} (_Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨17,19,43,u⟩) : False := by
  apply leaf (b:=⟨17,19,43,59⟩) (k:=3) (a:=⟨17,19,43,u⟩) _ checked_17_19_43_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_43_53 {u : ℕ} (Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨17,19,43,u⟩) : False := by
  by_cases eq : u=53
  · subst u
    exact node_17_19_43_53_59 hyp
  · exact node_17_19_43_59 Pu (gap_53 Pu (by omega)) hyp

theorem node_17_19_43_47 {u : ℕ} (Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨17,19,43,u⟩) : False := by
  by_cases eq : u=47
  · subst u
    exact node_17_19_43_47_53 hyp
  · exact node_17_19_43_53 Pu (gap_47 Pu (by omega)) hyp

theorem node_17_19_47_53_59  (hyp : Possible ⟨17,19,47,53⟩) : False := by
  apply leaf (b:=⟨17,19,47,53⟩) (k:=4) (a:=⟨17,19,47,53⟩) _ checked_17_19_47_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_47_59 {u : ℕ} (_Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨17,19,47,u⟩) : False := by
  apply leaf (b:=⟨17,19,47,59⟩) (k:=3) (a:=⟨17,19,47,u⟩) _ checked_17_19_47_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_47_53 {u : ℕ} (Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨17,19,47,u⟩) : False := by
  by_cases eq : u=53
  · subst u
    exact node_17_19_47_53_59 hyp
  · exact node_17_19_47_59 Pu (gap_53 Pu (by omega)) hyp

theorem node_17_19_53_59_61  (hyp : Possible ⟨17,19,53,59⟩) : False := by
  apply leaf (b:=⟨17,19,53,59⟩) (k:=4) (a:=⟨17,19,53,59⟩) _ checked_17_19_53_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_53_61_67  (hyp : Possible ⟨17,19,53,61⟩) : False := by
  apply leaf (b:=⟨17,19,53,61⟩) (k:=4) (a:=⟨17,19,53,61⟩) _ checked_17_19_53_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_53_67 {u : ℕ} (_Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨17,19,53,u⟩) : False := by
  apply leaf (b:=⟨17,19,53,67⟩) (k:=3) (a:=⟨17,19,53,u⟩) _ checked_17_19_53_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_53_61 {u : ℕ} (Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨17,19,53,u⟩) : False := by
  by_cases eq : u=61
  · subst u
    exact node_17_19_53_61_67 hyp
  · exact node_17_19_53_67 Pu (gap_61 Pu (by omega)) hyp

theorem node_17_19_53_59 {u : ℕ} (Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨17,19,53,u⟩) : False := by
  by_cases eq : u=59
  · subst u
    exact node_17_19_53_59_61 hyp
  · exact node_17_19_53_61 Pu (gap_59 Pu (by omega)) hyp

theorem node_17_19_59_61 {u : ℕ} (_Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨17,19,59,u⟩) : False := by
  apply leaf (b:=⟨17,19,59,61⟩) (k:=3) (a:=⟨17,19,59,u⟩) _ checked_17_19_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_61_67 {u : ℕ} (_Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨17,19,61,u⟩) : False := by
  apply leaf (b:=⟨17,19,61,67⟩) (k:=3) (a:=⟨17,19,61,u⟩) _ checked_17_19_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_67_71 {u : ℕ} (_Pu : Nat.Prime u) (lo : 71≤u) (hyp : Possible ⟨17,19,67,u⟩) : False := by
  apply leaf (b:=⟨17,19,67,71⟩) (k:=3) (a:=⟨17,19,67,u⟩) _ checked_17_19_67_71 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_71_73 {u : ℕ} (_Pu : Nat.Prime u) (lo : 73≤u) (hyp : Possible ⟨17,19,71,u⟩) : False := by
  apply leaf (b:=⟨17,19,71,73⟩) (k:=3) (a:=⟨17,19,71,u⟩) _ checked_17_19_71_73 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_73_79 {u : ℕ} (_Pu : Nat.Prime u) (lo : 79≤u) (hyp : Possible ⟨17,19,73,u⟩) : False := by
  apply leaf (b:=⟨17,19,73,79⟩) (k:=3) (a:=⟨17,19,73,u⟩) _ checked_17_19_73_79 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_79_83 {u : ℕ} (_Pu : Nat.Prime u) (lo : 83≤u) (hyp : Possible ⟨17,19,79,u⟩) : False := by
  apply leaf (b:=⟨17,19,79,83⟩) (k:=3) (a:=⟨17,19,79,u⟩) _ checked_17_19_79_83 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_83_89 {u : ℕ} (_Pu : Nat.Prime u) (lo : 89≤u) (hyp : Possible ⟨17,19,83,u⟩) : False := by
  apply leaf (b:=⟨17,19,83,89⟩) (k:=3) (a:=⟨17,19,83,u⟩) _ checked_17_19_83_89 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_89_97 {u : ℕ} (_Pu : Nat.Prime u) (lo : 97≤u) (hyp : Possible ⟨17,19,89,u⟩) : False := by
  apply leaf (b:=⟨17,19,89,97⟩) (k:=3) (a:=⟨17,19,89,u⟩) _ checked_17_19_89_97 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_97_101 {u : ℕ} (_Pu : Nat.Prime u) (lo : 101≤u) (hyp : Possible ⟨17,19,97,u⟩) : False := by
  apply leaf (b:=⟨17,19,97,101⟩) (k:=3) (a:=⟨17,19,97,u⟩) _ checked_17_19_97_101 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_101 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 101≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  have lou := gap_101 Pu (by omega)
  apply leaf (b:=⟨17,19,101,103⟩) (k:=2) (a:=⟨17,19,t,u⟩) _ checked_17_19_101 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_19_97 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 97≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=97
  · subst t
    exact node_17_19_97_101 Pu (gap_97 Pu (by omega)) hyp
  · exact node_17_19_101 Pt Pu ltu (gap_97 Pt (by omega)) hyp

theorem node_17_19_89 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 89≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=89
  · subst t
    exact node_17_19_89_97 Pu (gap_89 Pu (by omega)) hyp
  · exact node_17_19_97 Pt Pu ltu (gap_89 Pt (by omega)) hyp

theorem node_17_19_83 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 83≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=83
  · subst t
    exact node_17_19_83_89 Pu (gap_83 Pu (by omega)) hyp
  · exact node_17_19_89 Pt Pu ltu (gap_83 Pt (by omega)) hyp

theorem node_17_19_79 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 79≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=79
  · subst t
    exact node_17_19_79_83 Pu (gap_79 Pu (by omega)) hyp
  · exact node_17_19_83 Pt Pu ltu (gap_79 Pt (by omega)) hyp

theorem node_17_19_73 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 73≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=73
  · subst t
    exact node_17_19_73_79 Pu (gap_73 Pu (by omega)) hyp
  · exact node_17_19_79 Pt Pu ltu (gap_73 Pt (by omega)) hyp

theorem node_17_19_71 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 71≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=71
  · subst t
    exact node_17_19_71_73 Pu (gap_71 Pu (by omega)) hyp
  · exact node_17_19_73 Pt Pu ltu (gap_71 Pt (by omega)) hyp

theorem node_17_19_67 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 67≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=67
  · subst t
    exact node_17_19_67_71 Pu (gap_67 Pu (by omega)) hyp
  · exact node_17_19_71 Pt Pu ltu (gap_67 Pt (by omega)) hyp

theorem node_17_19_61 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 61≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=61
  · subst t
    exact node_17_19_61_67 Pu (gap_61 Pu (by omega)) hyp
  · exact node_17_19_67 Pt Pu ltu (gap_61 Pt (by omega)) hyp

theorem node_17_19_59 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 59≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=59
  · subst t
    exact node_17_19_59_61 Pu (gap_59 Pu (by omega)) hyp
  · exact node_17_19_61 Pt Pu ltu (gap_59 Pt (by omega)) hyp

theorem node_17_19_53 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=53
  · subst t
    exact node_17_19_53_59 Pu (gap_53 Pu (by omega)) hyp
  · exact node_17_19_59 Pt Pu ltu (gap_53 Pt (by omega)) hyp

theorem node_17_19_47 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=47
  · subst t
    exact node_17_19_47_53 Pu (gap_47 Pu (by omega)) hyp
  · exact node_17_19_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp

theorem node_17_19_43 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=43
  · subst t
    exact node_17_19_43_47 Pu (gap_43 Pu (by omega)) hyp
  · exact node_17_19_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp

theorem node_17_19_41 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=41
  · subst t
    exact node_17_19_41_43 Pu (gap_41 Pu (by omega)) hyp
  · exact node_17_19_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp

theorem node_17_19_37 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=37
  · subst t
    exact node_17_19_37_41 Pu (gap_37 Pu (by omega)) hyp
  · exact node_17_19_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp

theorem node_17_19_31 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=31
  · subst t
    exact node_17_19_31_37 Pu (gap_31 Pu (by omega)) hyp
  · exact node_17_19_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp

theorem node_17_19_29 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 29≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=29
  · subst t
    exact node_17_19_29_31 Pu (gap_29 Pu (by omega)) hyp
  · exact node_17_19_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp

theorem node_17_19_23 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 23≤t) (hyp : Possible ⟨17,19,t,u⟩) : False := by
  by_cases eq : t=23
  · subst t
    exact node_17_19_23_29 Pu (gap_23 Pu (by omega)) hyp
  · exact node_17_19_29 Pt Pu ltu (gap_23 Pt (by omega)) hyp

theorem node_17_23_29_31 {u : ℕ} (_Pu : Nat.Prime u) (lo : 31≤u) (hyp : Possible ⟨17,23,29,u⟩) : False := by
  apply leaf (b:=⟨17,23,29,31⟩) (k:=3) (a:=⟨17,23,29,u⟩) _ checked_17_23_29_31 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_23_31_37 {u : ℕ} (_Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨17,23,31,u⟩) : False := by
  apply leaf (b:=⟨17,23,31,37⟩) (k:=3) (a:=⟨17,23,31,u⟩) _ checked_17_23_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_23_37_41 {u : ℕ} (_Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨17,23,37,u⟩) : False := by
  apply leaf (b:=⟨17,23,37,41⟩) (k:=3) (a:=⟨17,23,37,u⟩) _ checked_17_23_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_23_41_43 {u : ℕ} (_Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨17,23,41,u⟩) : False := by
  apply leaf (b:=⟨17,23,41,43⟩) (k:=3) (a:=⟨17,23,41,u⟩) _ checked_17_23_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_23_43_47 {u : ℕ} (_Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨17,23,43,u⟩) : False := by
  apply leaf (b:=⟨17,23,43,47⟩) (k:=3) (a:=⟨17,23,43,u⟩) _ checked_17_23_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_23_47 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨17,23,t,u⟩) : False := by
  have lou := gap_47 Pu (by omega)
  apply leaf (b:=⟨17,23,47,53⟩) (k:=2) (a:=⟨17,23,t,u⟩) _ checked_17_23_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_23_43 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨17,23,t,u⟩) : False := by
  by_cases eq : t=43
  · subst t
    exact node_17_23_43_47 Pu (gap_43 Pu (by omega)) hyp
  · exact node_17_23_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp

theorem node_17_23_41 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨17,23,t,u⟩) : False := by
  by_cases eq : t=41
  · subst t
    exact node_17_23_41_43 Pu (gap_41 Pu (by omega)) hyp
  · exact node_17_23_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp

theorem node_17_23_37 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨17,23,t,u⟩) : False := by
  by_cases eq : t=37
  · subst t
    exact node_17_23_37_41 Pu (gap_37 Pu (by omega)) hyp
  · exact node_17_23_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp

theorem node_17_23_31 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨17,23,t,u⟩) : False := by
  by_cases eq : t=31
  · subst t
    exact node_17_23_31_37 Pu (gap_31 Pu (by omega)) hyp
  · exact node_17_23_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp

theorem node_17_23_29 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 29≤t) (hyp : Possible ⟨17,23,t,u⟩) : False := by
  by_cases eq : t=29
  · subst t
    exact node_17_23_29_31 Pu (gap_29 Pu (by omega)) hyp
  · exact node_17_23_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp

theorem node_17_29_31_37 {u : ℕ} (_Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨17,29,31,u⟩) : False := by
  apply leaf (b:=⟨17,29,31,37⟩) (k:=3) (a:=⟨17,29,31,u⟩) _ checked_17_29_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_29_37_41 {u : ℕ} (_Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨17,29,37,u⟩) : False := by
  apply leaf (b:=⟨17,29,37,41⟩) (k:=3) (a:=⟨17,29,37,u⟩) _ checked_17_29_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_29_41_43 {u : ℕ} (_Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨17,29,41,u⟩) : False := by
  apply leaf (b:=⟨17,29,41,43⟩) (k:=3) (a:=⟨17,29,41,u⟩) _ checked_17_29_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_29_43_47 {u : ℕ} (_Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨17,29,43,u⟩) : False := by
  apply leaf (b:=⟨17,29,43,47⟩) (k:=3) (a:=⟨17,29,43,u⟩) _ checked_17_29_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_29_47 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨17,29,t,u⟩) : False := by
  have lou := gap_47 Pu (by omega)
  apply leaf (b:=⟨17,29,47,53⟩) (k:=2) (a:=⟨17,29,t,u⟩) _ checked_17_29_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_29_43 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨17,29,t,u⟩) : False := by
  by_cases eq : t=43
  · subst t
    exact node_17_29_43_47 Pu (gap_43 Pu (by omega)) hyp
  · exact node_17_29_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp

theorem node_17_29_41 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨17,29,t,u⟩) : False := by
  by_cases eq : t=41
  · subst t
    exact node_17_29_41_43 Pu (gap_41 Pu (by omega)) hyp
  · exact node_17_29_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp

theorem node_17_29_37 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨17,29,t,u⟩) : False := by
  by_cases eq : t=37
  · subst t
    exact node_17_29_37_41 Pu (gap_37 Pu (by omega)) hyp
  · exact node_17_29_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp

theorem node_17_29_31 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨17,29,t,u⟩) : False := by
  by_cases eq : t=31
  · subst t
    exact node_17_29_31_37 Pu (gap_31 Pu (by omega)) hyp
  · exact node_17_29_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp

theorem node_17_31_37 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨17,31,t,u⟩) : False := by
  have lou := gap_37 Pu (by omega)
  apply leaf (b:=⟨17,31,37,41⟩) (k:=2) (a:=⟨17,31,t,u⟩) _ checked_17_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_37_41_43 {u : ℕ} (_Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨17,37,41,u⟩) : False := by
  apply leaf (b:=⟨17,37,41,43⟩) (k:=3) (a:=⟨17,37,41,u⟩) _ checked_17_37_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_37_43_47 {u : ℕ} (_Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨17,37,43,u⟩) : False := by
  apply leaf (b:=⟨17,37,43,47⟩) (k:=3) (a:=⟨17,37,43,u⟩) _ checked_17_37_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_37_47_53 {u : ℕ} (_Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨17,37,47,u⟩) : False := by
  apply leaf (b:=⟨17,37,47,53⟩) (k:=3) (a:=⟨17,37,47,u⟩) _ checked_17_37_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_37_53 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨17,37,t,u⟩) : False := by
  have lou := gap_53 Pu (by omega)
  apply leaf (b:=⟨17,37,53,59⟩) (k:=2) (a:=⟨17,37,t,u⟩) _ checked_17_37_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_37_47 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨17,37,t,u⟩) : False := by
  by_cases eq : t=47
  · subst t
    exact node_17_37_47_53 Pu (gap_47 Pu (by omega)) hyp
  · exact node_17_37_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp

theorem node_17_37_43 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨17,37,t,u⟩) : False := by
  by_cases eq : t=43
  · subst t
    exact node_17_37_43_47 Pu (gap_43 Pu (by omega)) hyp
  · exact node_17_37_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp

theorem node_17_37_41 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨17,37,t,u⟩) : False := by
  by_cases eq : t=41
  · subst t
    exact node_17_37_41_43 Pu (gap_41 Pu (by omega)) hyp
  · exact node_17_37_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp

theorem node_17_41_43_47 {u : ℕ} (_Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨17,41,43,u⟩) : False := by
  apply leaf (b:=⟨17,41,43,47⟩) (k:=3) (a:=⟨17,41,43,u⟩) _ checked_17_41_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_41_47 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨17,41,t,u⟩) : False := by
  have lou := gap_47 Pu (by omega)
  apply leaf (b:=⟨17,41,47,53⟩) (k:=2) (a:=⟨17,41,t,u⟩) _ checked_17_41_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_41_43 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨17,41,t,u⟩) : False := by
  by_cases eq : t=43
  · subst t
    exact node_17_41_43_47 Pu (gap_43 Pu (by omega)) hyp
  · exact node_17_41_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp

theorem node_17_43_47 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨17,43,t,u⟩) : False := by
  have lou := gap_47 Pu (by omega)
  apply leaf (b:=⟨17,43,47,53⟩) (k:=2) (a:=⟨17,43,t,u⟩) _ checked_17_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_47_53 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨17,47,t,u⟩) : False := by
  have lou := gap_53 Pu (by omega)
  apply leaf (b:=⟨17,47,53,59⟩) (k:=2) (a:=⟨17,47,t,u⟩) _ checked_17_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_53_59 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 59≤t) (hyp : Possible ⟨17,53,t,u⟩) : False := by
  have lou := gap_59 Pu (by omega)
  apply leaf (b:=⟨17,53,59,61⟩) (k:=2) (a:=⟨17,53,t,u⟩) _ checked_17_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_59_61 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 61≤t) (hyp : Possible ⟨17,59,t,u⟩) : False := by
  have lou := gap_61 Pu (by omega)
  apply leaf (b:=⟨17,59,61,67⟩) (k:=2) (a:=⟨17,59,t,u⟩) _ checked_17_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_61 {z t u : ℕ} (_Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 61≤z) (hyp : Possible ⟨17,z,t,u⟩) : False := by
  have lot := gap_61 Pt (by omega)
  have lou := gap_67 Pu (by omega)
  apply leaf (b:=⟨17,61,67,71⟩) (k:=1) (a:=⟨17,z,t,u⟩) _ checked_17_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_17_59 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 59≤z) (hyp : Possible ⟨17,z,t,u⟩) : False := by
  by_cases eq : z=59
  · subst z
    exact node_17_59_61 Pt Pu ltu (gap_59 Pt (by omega)) hyp
  · exact node_17_61 Pz Pt Pu ltt ltu (gap_59 Pz (by omega)) hyp

theorem node_17_53 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 53≤z) (hyp : Possible ⟨17,z,t,u⟩) : False := by
  by_cases eq : z=53
  · subst z
    exact node_17_53_59 Pt Pu ltu (gap_53 Pt (by omega)) hyp
  · exact node_17_59 Pz Pt Pu ltt ltu (gap_53 Pz (by omega)) hyp

theorem node_17_47 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 47≤z) (hyp : Possible ⟨17,z,t,u⟩) : False := by
  by_cases eq : z=47
  · subst z
    exact node_17_47_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp
  · exact node_17_53 Pz Pt Pu ltt ltu (gap_47 Pz (by omega)) hyp

theorem node_17_43 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 43≤z) (hyp : Possible ⟨17,z,t,u⟩) : False := by
  by_cases eq : z=43
  · subst z
    exact node_17_43_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp
  · exact node_17_47 Pz Pt Pu ltt ltu (gap_43 Pz (by omega)) hyp

theorem node_17_41 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 41≤z) (hyp : Possible ⟨17,z,t,u⟩) : False := by
  by_cases eq : z=41
  · subst z
    exact node_17_41_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp
  · exact node_17_43 Pz Pt Pu ltt ltu (gap_41 Pz (by omega)) hyp

theorem node_17_37 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 37≤z) (hyp : Possible ⟨17,z,t,u⟩) : False := by
  by_cases eq : z=37
  · subst z
    exact node_17_37_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp
  · exact node_17_41 Pz Pt Pu ltt ltu (gap_37 Pz (by omega)) hyp

theorem node_17_31 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 31≤z) (hyp : Possible ⟨17,z,t,u⟩) : False := by
  by_cases eq : z=31
  · subst z
    exact node_17_31_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp
  · exact node_17_37 Pz Pt Pu ltt ltu (gap_31 Pz (by omega)) hyp

theorem node_17_29 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 29≤z) (hyp : Possible ⟨17,z,t,u⟩) : False := by
  by_cases eq : z=29
  · subst z
    exact node_17_29_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp
  · exact node_17_31 Pz Pt Pu ltt ltu (gap_29 Pz (by omega)) hyp

theorem node_17_23 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 23≤z) (hyp : Possible ⟨17,z,t,u⟩) : False := by
  by_cases eq : z=23
  · subst z
    exact node_17_23_29 Pt Pu ltu (gap_23 Pt (by omega)) hyp
  · exact node_17_29 Pz Pt Pu ltt ltu (gap_23 Pz (by omega)) hyp

theorem node_17_19 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 19≤z) (hyp : Possible ⟨17,z,t,u⟩) : False := by
  by_cases eq : z=19
  · subst z
    exact node_17_19_23 Pt Pu ltu (gap_19 Pt (by omega)) hyp
  · exact node_17_23 Pz Pt Pu ltt ltu (gap_19 Pz (by omega)) hyp

theorem node_19_23_29_31_37  (hyp : Possible ⟨19,23,29,31⟩) : False := by
  apply leaf (b:=⟨19,23,29,31⟩) (k:=4) (a:=⟨19,23,29,31⟩) _ checked_19_23_29_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_23_29_37_41  (hyp : Possible ⟨19,23,29,37⟩) : False := by
  apply leaf (b:=⟨19,23,29,37⟩) (k:=4) (a:=⟨19,23,29,37⟩) _ checked_19_23_29_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_23_29_41 {u : ℕ} (_Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨19,23,29,u⟩) : False := by
  apply leaf (b:=⟨19,23,29,41⟩) (k:=3) (a:=⟨19,23,29,u⟩) _ checked_19_23_29_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_23_29_37 {u : ℕ} (Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨19,23,29,u⟩) : False := by
  by_cases eq : u=37
  · subst u
    exact node_19_23_29_37_41 hyp
  · exact node_19_23_29_41 Pu (gap_37 Pu (by omega)) hyp

theorem node_19_23_29_31 {u : ℕ} (Pu : Nat.Prime u) (lo : 31≤u) (hyp : Possible ⟨19,23,29,u⟩) : False := by
  by_cases eq : u=31
  · subst u
    exact node_19_23_29_31_37 hyp
  · exact node_19_23_29_37 Pu (gap_31 Pu (by omega)) hyp

theorem node_19_23_31_37 {u : ℕ} (_Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨19,23,31,u⟩) : False := by
  apply leaf (b:=⟨19,23,31,37⟩) (k:=3) (a:=⟨19,23,31,u⟩) _ checked_19_23_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_23_37_41 {u : ℕ} (_Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨19,23,37,u⟩) : False := by
  apply leaf (b:=⟨19,23,37,41⟩) (k:=3) (a:=⟨19,23,37,u⟩) _ checked_19_23_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_23_41_43 {u : ℕ} (_Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨19,23,41,u⟩) : False := by
  apply leaf (b:=⟨19,23,41,43⟩) (k:=3) (a:=⟨19,23,41,u⟩) _ checked_19_23_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_23_43_47 {u : ℕ} (_Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨19,23,43,u⟩) : False := by
  apply leaf (b:=⟨19,23,43,47⟩) (k:=3) (a:=⟨19,23,43,u⟩) _ checked_19_23_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_23_47_53 {u : ℕ} (_Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨19,23,47,u⟩) : False := by
  apply leaf (b:=⟨19,23,47,53⟩) (k:=3) (a:=⟨19,23,47,u⟩) _ checked_19_23_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_23_53_59 {u : ℕ} (_Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨19,23,53,u⟩) : False := by
  apply leaf (b:=⟨19,23,53,59⟩) (k:=3) (a:=⟨19,23,53,u⟩) _ checked_19_23_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_23_59_61 {u : ℕ} (_Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨19,23,59,u⟩) : False := by
  apply leaf (b:=⟨19,23,59,61⟩) (k:=3) (a:=⟨19,23,59,u⟩) _ checked_19_23_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_23_61_67 {u : ℕ} (_Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨19,23,61,u⟩) : False := by
  apply leaf (b:=⟨19,23,61,67⟩) (k:=3) (a:=⟨19,23,61,u⟩) _ checked_19_23_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_23_67_71 {u : ℕ} (_Pu : Nat.Prime u) (lo : 71≤u) (hyp : Possible ⟨19,23,67,u⟩) : False := by
  apply leaf (b:=⟨19,23,67,71⟩) (k:=3) (a:=⟨19,23,67,u⟩) _ checked_19_23_67_71 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_23_71 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 71≤t) (hyp : Possible ⟨19,23,t,u⟩) : False := by
  have lou := gap_71 Pu (by omega)
  apply leaf (b:=⟨19,23,71,73⟩) (k:=2) (a:=⟨19,23,t,u⟩) _ checked_19_23_71 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_23_67 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 67≤t) (hyp : Possible ⟨19,23,t,u⟩) : False := by
  by_cases eq : t=67
  · subst t
    exact node_19_23_67_71 Pu (gap_67 Pu (by omega)) hyp
  · exact node_19_23_71 Pt Pu ltu (gap_67 Pt (by omega)) hyp

theorem node_19_23_61 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 61≤t) (hyp : Possible ⟨19,23,t,u⟩) : False := by
  by_cases eq : t=61
  · subst t
    exact node_19_23_61_67 Pu (gap_61 Pu (by omega)) hyp
  · exact node_19_23_67 Pt Pu ltu (gap_61 Pt (by omega)) hyp

theorem node_19_23_59 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 59≤t) (hyp : Possible ⟨19,23,t,u⟩) : False := by
  by_cases eq : t=59
  · subst t
    exact node_19_23_59_61 Pu (gap_59 Pu (by omega)) hyp
  · exact node_19_23_61 Pt Pu ltu (gap_59 Pt (by omega)) hyp

theorem node_19_23_53 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨19,23,t,u⟩) : False := by
  by_cases eq : t=53
  · subst t
    exact node_19_23_53_59 Pu (gap_53 Pu (by omega)) hyp
  · exact node_19_23_59 Pt Pu ltu (gap_53 Pt (by omega)) hyp

theorem node_19_23_47 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨19,23,t,u⟩) : False := by
  by_cases eq : t=47
  · subst t
    exact node_19_23_47_53 Pu (gap_47 Pu (by omega)) hyp
  · exact node_19_23_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp

theorem node_19_23_43 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨19,23,t,u⟩) : False := by
  by_cases eq : t=43
  · subst t
    exact node_19_23_43_47 Pu (gap_43 Pu (by omega)) hyp
  · exact node_19_23_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp

theorem node_19_23_41 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨19,23,t,u⟩) : False := by
  by_cases eq : t=41
  · subst t
    exact node_19_23_41_43 Pu (gap_41 Pu (by omega)) hyp
  · exact node_19_23_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp

theorem node_19_23_37 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨19,23,t,u⟩) : False := by
  by_cases eq : t=37
  · subst t
    exact node_19_23_37_41 Pu (gap_37 Pu (by omega)) hyp
  · exact node_19_23_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp

theorem node_19_23_31 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨19,23,t,u⟩) : False := by
  by_cases eq : t=31
  · subst t
    exact node_19_23_31_37 Pu (gap_31 Pu (by omega)) hyp
  · exact node_19_23_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp

theorem node_19_23_29 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 29≤t) (hyp : Possible ⟨19,23,t,u⟩) : False := by
  by_cases eq : t=29
  · subst t
    exact node_19_23_29_31 Pu (gap_29 Pu (by omega)) hyp
  · exact node_19_23_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp

theorem node_19_29_31_37 {u : ℕ} (_Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨19,29,31,u⟩) : False := by
  apply leaf (b:=⟨19,29,31,37⟩) (k:=3) (a:=⟨19,29,31,u⟩) _ checked_19_29_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_29_37_41 {u : ℕ} (_Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨19,29,37,u⟩) : False := by
  apply leaf (b:=⟨19,29,37,41⟩) (k:=3) (a:=⟨19,29,37,u⟩) _ checked_19_29_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_29_41_43 {u : ℕ} (_Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨19,29,41,u⟩) : False := by
  apply leaf (b:=⟨19,29,41,43⟩) (k:=3) (a:=⟨19,29,41,u⟩) _ checked_19_29_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_29_43_47 {u : ℕ} (_Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨19,29,43,u⟩) : False := by
  apply leaf (b:=⟨19,29,43,47⟩) (k:=3) (a:=⟨19,29,43,u⟩) _ checked_19_29_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_29_47_53 {u : ℕ} (_Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨19,29,47,u⟩) : False := by
  apply leaf (b:=⟨19,29,47,53⟩) (k:=3) (a:=⟨19,29,47,u⟩) _ checked_19_29_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_29_53_59 {u : ℕ} (_Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨19,29,53,u⟩) : False := by
  apply leaf (b:=⟨19,29,53,59⟩) (k:=3) (a:=⟨19,29,53,u⟩) _ checked_19_29_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_29_59_61 {u : ℕ} (_Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨19,29,59,u⟩) : False := by
  apply leaf (b:=⟨19,29,59,61⟩) (k:=3) (a:=⟨19,29,59,u⟩) _ checked_19_29_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_29_61_67 {u : ℕ} (_Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨19,29,61,u⟩) : False := by
  apply leaf (b:=⟨19,29,61,67⟩) (k:=3) (a:=⟨19,29,61,u⟩) _ checked_19_29_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_29_67 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 67≤t) (hyp : Possible ⟨19,29,t,u⟩) : False := by
  have lou := gap_67 Pu (by omega)
  apply leaf (b:=⟨19,29,67,71⟩) (k:=2) (a:=⟨19,29,t,u⟩) _ checked_19_29_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_29_61 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 61≤t) (hyp : Possible ⟨19,29,t,u⟩) : False := by
  by_cases eq : t=61
  · subst t
    exact node_19_29_61_67 Pu (gap_61 Pu (by omega)) hyp
  · exact node_19_29_67 Pt Pu ltu (gap_61 Pt (by omega)) hyp

theorem node_19_29_59 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 59≤t) (hyp : Possible ⟨19,29,t,u⟩) : False := by
  by_cases eq : t=59
  · subst t
    exact node_19_29_59_61 Pu (gap_59 Pu (by omega)) hyp
  · exact node_19_29_61 Pt Pu ltu (gap_59 Pt (by omega)) hyp

theorem node_19_29_53 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨19,29,t,u⟩) : False := by
  by_cases eq : t=53
  · subst t
    exact node_19_29_53_59 Pu (gap_53 Pu (by omega)) hyp
  · exact node_19_29_59 Pt Pu ltu (gap_53 Pt (by omega)) hyp

theorem node_19_29_47 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨19,29,t,u⟩) : False := by
  by_cases eq : t=47
  · subst t
    exact node_19_29_47_53 Pu (gap_47 Pu (by omega)) hyp
  · exact node_19_29_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp

theorem node_19_29_43 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨19,29,t,u⟩) : False := by
  by_cases eq : t=43
  · subst t
    exact node_19_29_43_47 Pu (gap_43 Pu (by omega)) hyp
  · exact node_19_29_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp

theorem node_19_29_41 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨19,29,t,u⟩) : False := by
  by_cases eq : t=41
  · subst t
    exact node_19_29_41_43 Pu (gap_41 Pu (by omega)) hyp
  · exact node_19_29_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp

theorem node_19_29_37 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨19,29,t,u⟩) : False := by
  by_cases eq : t=37
  · subst t
    exact node_19_29_37_41 Pu (gap_37 Pu (by omega)) hyp
  · exact node_19_29_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp

theorem node_19_29_31 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨19,29,t,u⟩) : False := by
  by_cases eq : t=31
  · subst t
    exact node_19_29_31_37 Pu (gap_31 Pu (by omega)) hyp
  · exact node_19_29_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp

theorem node_19_31_37_41 {u : ℕ} (_Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨19,31,37,u⟩) : False := by
  apply leaf (b:=⟨19,31,37,41⟩) (k:=3) (a:=⟨19,31,37,u⟩) _ checked_19_31_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_31_41_43 {u : ℕ} (_Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨19,31,41,u⟩) : False := by
  apply leaf (b:=⟨19,31,41,43⟩) (k:=3) (a:=⟨19,31,41,u⟩) _ checked_19_31_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_31_43 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨19,31,t,u⟩) : False := by
  have lou := gap_43 Pu (by omega)
  apply leaf (b:=⟨19,31,43,47⟩) (k:=2) (a:=⟨19,31,t,u⟩) _ checked_19_31_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_31_41 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨19,31,t,u⟩) : False := by
  by_cases eq : t=41
  · subst t
    exact node_19_31_41_43 Pu (gap_41 Pu (by omega)) hyp
  · exact node_19_31_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp

theorem node_19_31_37 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨19,31,t,u⟩) : False := by
  by_cases eq : t=37
  · subst t
    exact node_19_31_37_41 Pu (gap_37 Pu (by omega)) hyp
  · exact node_19_31_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp

theorem node_19_37_41_43 {u : ℕ} (_Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨19,37,41,u⟩) : False := by
  apply leaf (b:=⟨19,37,41,43⟩) (k:=3) (a:=⟨19,37,41,u⟩) _ checked_19_37_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_37_43_47 {u : ℕ} (_Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨19,37,43,u⟩) : False := by
  apply leaf (b:=⟨19,37,43,47⟩) (k:=3) (a:=⟨19,37,43,u⟩) _ checked_19_37_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_37_47 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨19,37,t,u⟩) : False := by
  have lou := gap_47 Pu (by omega)
  apply leaf (b:=⟨19,37,47,53⟩) (k:=2) (a:=⟨19,37,t,u⟩) _ checked_19_37_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_37_43 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨19,37,t,u⟩) : False := by
  by_cases eq : t=43
  · subst t
    exact node_19_37_43_47 Pu (gap_43 Pu (by omega)) hyp
  · exact node_19_37_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp

theorem node_19_37_41 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨19,37,t,u⟩) : False := by
  by_cases eq : t=41
  · subst t
    exact node_19_37_41_43 Pu (gap_41 Pu (by omega)) hyp
  · exact node_19_37_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp

theorem node_19_41_43_47 {u : ℕ} (_Pu : Nat.Prime u) (lo : 47≤u) (hyp : Possible ⟨19,41,43,u⟩) : False := by
  apply leaf (b:=⟨19,41,43,47⟩) (k:=3) (a:=⟨19,41,43,u⟩) _ checked_19_41_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_41_47_53 {u : ℕ} (_Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨19,41,47,u⟩) : False := by
  apply leaf (b:=⟨19,41,47,53⟩) (k:=3) (a:=⟨19,41,47,u⟩) _ checked_19_41_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_41_53_59 {u : ℕ} (_Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨19,41,53,u⟩) : False := by
  apply leaf (b:=⟨19,41,53,59⟩) (k:=3) (a:=⟨19,41,53,u⟩) _ checked_19_41_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_41_59_61 {u : ℕ} (_Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨19,41,59,u⟩) : False := by
  apply leaf (b:=⟨19,41,59,61⟩) (k:=3) (a:=⟨19,41,59,u⟩) _ checked_19_41_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_41_61_67 {u : ℕ} (_Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨19,41,61,u⟩) : False := by
  apply leaf (b:=⟨19,41,61,67⟩) (k:=3) (a:=⟨19,41,61,u⟩) _ checked_19_41_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_41_67 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 67≤t) (hyp : Possible ⟨19,41,t,u⟩) : False := by
  have lou := gap_67 Pu (by omega)
  apply leaf (b:=⟨19,41,67,71⟩) (k:=2) (a:=⟨19,41,t,u⟩) _ checked_19_41_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_41_61 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 61≤t) (hyp : Possible ⟨19,41,t,u⟩) : False := by
  by_cases eq : t=61
  · subst t
    exact node_19_41_61_67 Pu (gap_61 Pu (by omega)) hyp
  · exact node_19_41_67 Pt Pu ltu (gap_61 Pt (by omega)) hyp

theorem node_19_41_59 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 59≤t) (hyp : Possible ⟨19,41,t,u⟩) : False := by
  by_cases eq : t=59
  · subst t
    exact node_19_41_59_61 Pu (gap_59 Pu (by omega)) hyp
  · exact node_19_41_61 Pt Pu ltu (gap_59 Pt (by omega)) hyp

theorem node_19_41_53 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨19,41,t,u⟩) : False := by
  by_cases eq : t=53
  · subst t
    exact node_19_41_53_59 Pu (gap_53 Pu (by omega)) hyp
  · exact node_19_41_59 Pt Pu ltu (gap_53 Pt (by omega)) hyp

theorem node_19_41_47 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨19,41,t,u⟩) : False := by
  by_cases eq : t=47
  · subst t
    exact node_19_41_47_53 Pu (gap_47 Pu (by omega)) hyp
  · exact node_19_41_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp

theorem node_19_41_43 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨19,41,t,u⟩) : False := by
  by_cases eq : t=43
  · subst t
    exact node_19_41_43_47 Pu (gap_43 Pu (by omega)) hyp
  · exact node_19_41_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp

theorem node_19_43_47_53 {u : ℕ} (_Pu : Nat.Prime u) (lo : 53≤u) (hyp : Possible ⟨19,43,47,u⟩) : False := by
  apply leaf (b:=⟨19,43,47,53⟩) (k:=3) (a:=⟨19,43,47,u⟩) _ checked_19_43_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_43_53_59 {u : ℕ} (_Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨19,43,53,u⟩) : False := by
  apply leaf (b:=⟨19,43,53,59⟩) (k:=3) (a:=⟨19,43,53,u⟩) _ checked_19_43_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_43_59_61 {u : ℕ} (_Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨19,43,59,u⟩) : False := by
  apply leaf (b:=⟨19,43,59,61⟩) (k:=3) (a:=⟨19,43,59,u⟩) _ checked_19_43_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_43_61 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 61≤t) (hyp : Possible ⟨19,43,t,u⟩) : False := by
  have lou := gap_61 Pu (by omega)
  apply leaf (b:=⟨19,43,61,67⟩) (k:=2) (a:=⟨19,43,t,u⟩) _ checked_19_43_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_43_59 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 59≤t) (hyp : Possible ⟨19,43,t,u⟩) : False := by
  by_cases eq : t=59
  · subst t
    exact node_19_43_59_61 Pu (gap_59 Pu (by omega)) hyp
  · exact node_19_43_61 Pt Pu ltu (gap_59 Pt (by omega)) hyp

theorem node_19_43_53 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨19,43,t,u⟩) : False := by
  by_cases eq : t=53
  · subst t
    exact node_19_43_53_59 Pu (gap_53 Pu (by omega)) hyp
  · exact node_19_43_59 Pt Pu ltu (gap_53 Pt (by omega)) hyp

theorem node_19_43_47 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨19,43,t,u⟩) : False := by
  by_cases eq : t=47
  · subst t
    exact node_19_43_47_53 Pu (gap_47 Pu (by omega)) hyp
  · exact node_19_43_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp

theorem node_19_47_53_59 {u : ℕ} (_Pu : Nat.Prime u) (lo : 59≤u) (hyp : Possible ⟨19,47,53,u⟩) : False := by
  apply leaf (b:=⟨19,47,53,59⟩) (k:=3) (a:=⟨19,47,53,u⟩) _ checked_19_47_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_47_59_61 {u : ℕ} (_Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨19,47,59,u⟩) : False := by
  apply leaf (b:=⟨19,47,59,61⟩) (k:=3) (a:=⟨19,47,59,u⟩) _ checked_19_47_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_47_61 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 61≤t) (hyp : Possible ⟨19,47,t,u⟩) : False := by
  have lou := gap_61 Pu (by omega)
  apply leaf (b:=⟨19,47,61,67⟩) (k:=2) (a:=⟨19,47,t,u⟩) _ checked_19_47_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_47_59 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 59≤t) (hyp : Possible ⟨19,47,t,u⟩) : False := by
  by_cases eq : t=59
  · subst t
    exact node_19_47_59_61 Pu (gap_59 Pu (by omega)) hyp
  · exact node_19_47_61 Pt Pu ltu (gap_59 Pt (by omega)) hyp

theorem node_19_47_53 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨19,47,t,u⟩) : False := by
  by_cases eq : t=53
  · subst t
    exact node_19_47_53_59 Pu (gap_53 Pu (by omega)) hyp
  · exact node_19_47_59 Pt Pu ltu (gap_53 Pt (by omega)) hyp

theorem node_19_53_59_61 {u : ℕ} (_Pu : Nat.Prime u) (lo : 61≤u) (hyp : Possible ⟨19,53,59,u⟩) : False := by
  apply leaf (b:=⟨19,53,59,61⟩) (k:=3) (a:=⟨19,53,59,u⟩) _ checked_19_53_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_53_61_67 {u : ℕ} (_Pu : Nat.Prime u) (lo : 67≤u) (hyp : Possible ⟨19,53,61,u⟩) : False := by
  apply leaf (b:=⟨19,53,61,67⟩) (k:=3) (a:=⟨19,53,61,u⟩) _ checked_19_53_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_53_67 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 67≤t) (hyp : Possible ⟨19,53,t,u⟩) : False := by
  have lou := gap_67 Pu (by omega)
  apply leaf (b:=⟨19,53,67,71⟩) (k:=2) (a:=⟨19,53,t,u⟩) _ checked_19_53_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_53_61 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 61≤t) (hyp : Possible ⟨19,53,t,u⟩) : False := by
  by_cases eq : t=61
  · subst t
    exact node_19_53_61_67 Pu (gap_61 Pu (by omega)) hyp
  · exact node_19_53_67 Pt Pu ltu (gap_61 Pt (by omega)) hyp

theorem node_19_53_59 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 59≤t) (hyp : Possible ⟨19,53,t,u⟩) : False := by
  by_cases eq : t=59
  · subst t
    exact node_19_53_59_61 Pu (gap_59 Pu (by omega)) hyp
  · exact node_19_53_61 Pt Pu ltu (gap_59 Pt (by omega)) hyp

theorem node_19_59_61 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 61≤t) (hyp : Possible ⟨19,59,t,u⟩) : False := by
  have lou := gap_61 Pu (by omega)
  apply leaf (b:=⟨19,59,61,67⟩) (k:=2) (a:=⟨19,59,t,u⟩) _ checked_19_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_61_67 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 67≤t) (hyp : Possible ⟨19,61,t,u⟩) : False := by
  have lou := gap_67 Pu (by omega)
  apply leaf (b:=⟨19,61,67,71⟩) (k:=2) (a:=⟨19,61,t,u⟩) _ checked_19_61_67 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_67_71 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 71≤t) (hyp : Possible ⟨19,67,t,u⟩) : False := by
  have lou := gap_71 Pu (by omega)
  apply leaf (b:=⟨19,67,71,73⟩) (k:=2) (a:=⟨19,67,t,u⟩) _ checked_19_67_71 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_71_73 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 73≤t) (hyp : Possible ⟨19,71,t,u⟩) : False := by
  have lou := gap_73 Pu (by omega)
  apply leaf (b:=⟨19,71,73,79⟩) (k:=2) (a:=⟨19,71,t,u⟩) _ checked_19_71_73 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_73_79 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 79≤t) (hyp : Possible ⟨19,73,t,u⟩) : False := by
  have lou := gap_79 Pu (by omega)
  apply leaf (b:=⟨19,73,79,83⟩) (k:=2) (a:=⟨19,73,t,u⟩) _ checked_19_73_79 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_79_83 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 83≤t) (hyp : Possible ⟨19,79,t,u⟩) : False := by
  have lou := gap_83 Pu (by omega)
  apply leaf (b:=⟨19,79,83,89⟩) (k:=2) (a:=⟨19,79,t,u⟩) _ checked_19_79_83 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_83 {z t u : ℕ} (_Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 83≤z) (hyp : Possible ⟨19,z,t,u⟩) : False := by
  have lot := gap_83 Pt (by omega)
  have lou := gap_89 Pu (by omega)
  apply leaf (b:=⟨19,83,89,97⟩) (k:=1) (a:=⟨19,z,t,u⟩) _ checked_19_83 hyp
  constructor <;> dsimp only <;> omega

theorem node_19_79 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 79≤z) (hyp : Possible ⟨19,z,t,u⟩) : False := by
  by_cases eq : z=79
  · subst z
    exact node_19_79_83 Pt Pu ltu (gap_79 Pt (by omega)) hyp
  · exact node_19_83 Pz Pt Pu ltt ltu (gap_79 Pz (by omega)) hyp

theorem node_19_73 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 73≤z) (hyp : Possible ⟨19,z,t,u⟩) : False := by
  by_cases eq : z=73
  · subst z
    exact node_19_73_79 Pt Pu ltu (gap_73 Pt (by omega)) hyp
  · exact node_19_79 Pz Pt Pu ltt ltu (gap_73 Pz (by omega)) hyp

theorem node_19_71 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 71≤z) (hyp : Possible ⟨19,z,t,u⟩) : False := by
  by_cases eq : z=71
  · subst z
    exact node_19_71_73 Pt Pu ltu (gap_71 Pt (by omega)) hyp
  · exact node_19_73 Pz Pt Pu ltt ltu (gap_71 Pz (by omega)) hyp

theorem node_19_67 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 67≤z) (hyp : Possible ⟨19,z,t,u⟩) : False := by
  by_cases eq : z=67
  · subst z
    exact node_19_67_71 Pt Pu ltu (gap_67 Pt (by omega)) hyp
  · exact node_19_71 Pz Pt Pu ltt ltu (gap_67 Pz (by omega)) hyp

theorem node_19_61 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 61≤z) (hyp : Possible ⟨19,z,t,u⟩) : False := by
  by_cases eq : z=61
  · subst z
    exact node_19_61_67 Pt Pu ltu (gap_61 Pt (by omega)) hyp
  · exact node_19_67 Pz Pt Pu ltt ltu (gap_61 Pz (by omega)) hyp

theorem node_19_59 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 59≤z) (hyp : Possible ⟨19,z,t,u⟩) : False := by
  by_cases eq : z=59
  · subst z
    exact node_19_59_61 Pt Pu ltu (gap_59 Pt (by omega)) hyp
  · exact node_19_61 Pz Pt Pu ltt ltu (gap_59 Pz (by omega)) hyp

theorem node_19_53 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 53≤z) (hyp : Possible ⟨19,z,t,u⟩) : False := by
  by_cases eq : z=53
  · subst z
    exact node_19_53_59 Pt Pu ltu (gap_53 Pt (by omega)) hyp
  · exact node_19_59 Pz Pt Pu ltt ltu (gap_53 Pz (by omega)) hyp

theorem node_19_47 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 47≤z) (hyp : Possible ⟨19,z,t,u⟩) : False := by
  by_cases eq : z=47
  · subst z
    exact node_19_47_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp
  · exact node_19_53 Pz Pt Pu ltt ltu (gap_47 Pz (by omega)) hyp

theorem node_19_43 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 43≤z) (hyp : Possible ⟨19,z,t,u⟩) : False := by
  by_cases eq : z=43
  · subst z
    exact node_19_43_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp
  · exact node_19_47 Pz Pt Pu ltt ltu (gap_43 Pz (by omega)) hyp

theorem node_19_41 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 41≤z) (hyp : Possible ⟨19,z,t,u⟩) : False := by
  by_cases eq : z=41
  · subst z
    exact node_19_41_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp
  · exact node_19_43 Pz Pt Pu ltt ltu (gap_41 Pz (by omega)) hyp

theorem node_19_37 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 37≤z) (hyp : Possible ⟨19,z,t,u⟩) : False := by
  by_cases eq : z=37
  · subst z
    exact node_19_37_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp
  · exact node_19_41 Pz Pt Pu ltt ltu (gap_37 Pz (by omega)) hyp

theorem node_19_31 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 31≤z) (hyp : Possible ⟨19,z,t,u⟩) : False := by
  by_cases eq : z=31
  · subst z
    exact node_19_31_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp
  · exact node_19_37 Pz Pt Pu ltt ltu (gap_31 Pz (by omega)) hyp

theorem node_19_29 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 29≤z) (hyp : Possible ⟨19,z,t,u⟩) : False := by
  by_cases eq : z=29
  · subst z
    exact node_19_29_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp
  · exact node_19_31 Pz Pt Pu ltt ltu (gap_29 Pz (by omega)) hyp

theorem node_19_23 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 23≤z) (hyp : Possible ⟨19,z,t,u⟩) : False := by
  by_cases eq : z=23
  · subst z
    exact node_19_23_29 Pt Pu ltu (gap_23 Pt (by omega)) hyp
  · exact node_19_29 Pz Pt Pu ltt ltu (gap_23 Pz (by omega)) hyp

theorem node_23_29_31_37 {u : ℕ} (_Pu : Nat.Prime u) (lo : 37≤u) (hyp : Possible ⟨23,29,31,u⟩) : False := by
  apply leaf (b:=⟨23,29,31,37⟩) (k:=3) (a:=⟨23,29,31,u⟩) _ checked_23_29_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_23_29_37_41 {u : ℕ} (_Pu : Nat.Prime u) (lo : 41≤u) (hyp : Possible ⟨23,29,37,u⟩) : False := by
  apply leaf (b:=⟨23,29,37,41⟩) (k:=3) (a:=⟨23,29,37,u⟩) _ checked_23_29_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_23_29_41 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨23,29,t,u⟩) : False := by
  have lou := gap_41 Pu (by omega)
  apply leaf (b:=⟨23,29,41,43⟩) (k:=2) (a:=⟨23,29,t,u⟩) _ checked_23_29_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_23_29_37 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨23,29,t,u⟩) : False := by
  by_cases eq : t=37
  · subst t
    exact node_23_29_37_41 Pu (gap_37 Pu (by omega)) hyp
  · exact node_23_29_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp

theorem node_23_29_31 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 31≤t) (hyp : Possible ⟨23,29,t,u⟩) : False := by
  by_cases eq : t=31
  · subst t
    exact node_23_29_31_37 Pu (gap_31 Pu (by omega)) hyp
  · exact node_23_29_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp

theorem node_23_31_37 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨23,31,t,u⟩) : False := by
  have lou := gap_37 Pu (by omega)
  apply leaf (b:=⟨23,31,37,41⟩) (k:=2) (a:=⟨23,31,t,u⟩) _ checked_23_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_23_37_41_43 {u : ℕ} (_Pu : Nat.Prime u) (lo : 43≤u) (hyp : Possible ⟨23,37,41,u⟩) : False := by
  apply leaf (b:=⟨23,37,41,43⟩) (k:=3) (a:=⟨23,37,41,u⟩) _ checked_23_37_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_23_37_43 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨23,37,t,u⟩) : False := by
  have lou := gap_43 Pu (by omega)
  apply leaf (b:=⟨23,37,43,47⟩) (k:=2) (a:=⟨23,37,t,u⟩) _ checked_23_37_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_23_37_41 {t u : ℕ} (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨23,37,t,u⟩) : False := by
  by_cases eq : t=41
  · subst t
    exact node_23_37_41_43 Pu (gap_41 Pu (by omega)) hyp
  · exact node_23_37_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp

theorem node_23_41_43 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨23,41,t,u⟩) : False := by
  have lou := gap_43 Pu (by omega)
  apply leaf (b:=⟨23,41,43,47⟩) (k:=2) (a:=⟨23,41,t,u⟩) _ checked_23_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_23_43_47 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨23,43,t,u⟩) : False := by
  have lou := gap_47 Pu (by omega)
  apply leaf (b:=⟨23,43,47,53⟩) (k:=2) (a:=⟨23,43,t,u⟩) _ checked_23_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_23_47_53 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨23,47,t,u⟩) : False := by
  have lou := gap_53 Pu (by omega)
  apply leaf (b:=⟨23,47,53,59⟩) (k:=2) (a:=⟨23,47,t,u⟩) _ checked_23_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_23_53 {z t u : ℕ} (_Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 53≤z) (hyp : Possible ⟨23,z,t,u⟩) : False := by
  have lot := gap_53 Pt (by omega)
  have lou := gap_59 Pu (by omega)
  apply leaf (b:=⟨23,53,59,61⟩) (k:=1) (a:=⟨23,z,t,u⟩) _ checked_23_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_23_47 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 47≤z) (hyp : Possible ⟨23,z,t,u⟩) : False := by
  by_cases eq : z=47
  · subst z
    exact node_23_47_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp
  · exact node_23_53 Pz Pt Pu ltt ltu (gap_47 Pz (by omega)) hyp

theorem node_23_43 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 43≤z) (hyp : Possible ⟨23,z,t,u⟩) : False := by
  by_cases eq : z=43
  · subst z
    exact node_23_43_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp
  · exact node_23_47 Pz Pt Pu ltt ltu (gap_43 Pz (by omega)) hyp

theorem node_23_41 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 41≤z) (hyp : Possible ⟨23,z,t,u⟩) : False := by
  by_cases eq : z=41
  · subst z
    exact node_23_41_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp
  · exact node_23_43 Pz Pt Pu ltt ltu (gap_41 Pz (by omega)) hyp

theorem node_23_37 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 37≤z) (hyp : Possible ⟨23,z,t,u⟩) : False := by
  by_cases eq : z=37
  · subst z
    exact node_23_37_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp
  · exact node_23_41 Pz Pt Pu ltt ltu (gap_37 Pz (by omega)) hyp

theorem node_23_31 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 31≤z) (hyp : Possible ⟨23,z,t,u⟩) : False := by
  by_cases eq : z=31
  · subst z
    exact node_23_31_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp
  · exact node_23_37 Pz Pt Pu ltt ltu (gap_31 Pz (by omega)) hyp

theorem node_23_29 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 29≤z) (hyp : Possible ⟨23,z,t,u⟩) : False := by
  by_cases eq : z=29
  · subst z
    exact node_23_29_31 Pt Pu ltu (gap_29 Pt (by omega)) hyp
  · exact node_23_31 Pz Pt Pu ltt ltu (gap_29 Pz (by omega)) hyp

theorem node_29_31_37 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 37≤t) (hyp : Possible ⟨29,31,t,u⟩) : False := by
  have lou := gap_37 Pu (by omega)
  apply leaf (b:=⟨29,31,37,41⟩) (k:=2) (a:=⟨29,31,t,u⟩) _ checked_29_31_37 hyp
  constructor <;> dsimp only <;> omega

theorem node_29_37_41 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨29,37,t,u⟩) : False := by
  have lou := gap_41 Pu (by omega)
  apply leaf (b:=⟨29,37,41,43⟩) (k:=2) (a:=⟨29,37,t,u⟩) _ checked_29_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_29_41_43 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨29,41,t,u⟩) : False := by
  have lou := gap_43 Pu (by omega)
  apply leaf (b:=⟨29,41,43,47⟩) (k:=2) (a:=⟨29,41,t,u⟩) _ checked_29_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_29_43_47 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨29,43,t,u⟩) : False := by
  have lou := gap_47 Pu (by omega)
  apply leaf (b:=⟨29,43,47,53⟩) (k:=2) (a:=⟨29,43,t,u⟩) _ checked_29_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_29_47_53 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨29,47,t,u⟩) : False := by
  have lou := gap_53 Pu (by omega)
  apply leaf (b:=⟨29,47,53,59⟩) (k:=2) (a:=⟨29,47,t,u⟩) _ checked_29_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_29_53 {z t u : ℕ} (_Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 53≤z) (hyp : Possible ⟨29,z,t,u⟩) : False := by
  have lot := gap_53 Pt (by omega)
  have lou := gap_59 Pu (by omega)
  apply leaf (b:=⟨29,53,59,61⟩) (k:=1) (a:=⟨29,z,t,u⟩) _ checked_29_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_29_47 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 47≤z) (hyp : Possible ⟨29,z,t,u⟩) : False := by
  by_cases eq : z=47
  · subst z
    exact node_29_47_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp
  · exact node_29_53 Pz Pt Pu ltt ltu (gap_47 Pz (by omega)) hyp

theorem node_29_43 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 43≤z) (hyp : Possible ⟨29,z,t,u⟩) : False := by
  by_cases eq : z=43
  · subst z
    exact node_29_43_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp
  · exact node_29_47 Pz Pt Pu ltt ltu (gap_43 Pz (by omega)) hyp

theorem node_29_41 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 41≤z) (hyp : Possible ⟨29,z,t,u⟩) : False := by
  by_cases eq : z=41
  · subst z
    exact node_29_41_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp
  · exact node_29_43 Pz Pt Pu ltt ltu (gap_41 Pz (by omega)) hyp

theorem node_29_37 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 37≤z) (hyp : Possible ⟨29,z,t,u⟩) : False := by
  by_cases eq : z=37
  · subst z
    exact node_29_37_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp
  · exact node_29_41 Pz Pt Pu ltt ltu (gap_37 Pz (by omega)) hyp

theorem node_29_31 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 31≤z) (hyp : Possible ⟨29,z,t,u⟩) : False := by
  by_cases eq : z=31
  · subst z
    exact node_29_31_37 Pt Pu ltu (gap_31 Pt (by omega)) hyp
  · exact node_29_37 Pz Pt Pu ltt ltu (gap_31 Pz (by omega)) hyp

theorem node_31_37_41 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 41≤t) (hyp : Possible ⟨31,37,t,u⟩) : False := by
  have lou := gap_41 Pu (by omega)
  apply leaf (b:=⟨31,37,41,43⟩) (k:=2) (a:=⟨31,37,t,u⟩) _ checked_31_37_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_31_41 {z t u : ℕ} (_Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 41≤z) (hyp : Possible ⟨31,z,t,u⟩) : False := by
  have lot := gap_41 Pt (by omega)
  have lou := gap_43 Pu (by omega)
  apply leaf (b:=⟨31,41,43,47⟩) (k:=1) (a:=⟨31,z,t,u⟩) _ checked_31_41 hyp
  constructor <;> dsimp only <;> omega

theorem node_31_37 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 37≤z) (hyp : Possible ⟨31,z,t,u⟩) : False := by
  by_cases eq : z=37
  · subst z
    exact node_31_37_41 Pt Pu ltu (gap_37 Pt (by omega)) hyp
  · exact node_31_41 Pz Pt Pu ltt ltu (gap_37 Pz (by omega)) hyp

theorem node_37_41_43 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 43≤t) (hyp : Possible ⟨37,41,t,u⟩) : False := by
  have lou := gap_43 Pu (by omega)
  apply leaf (b:=⟨37,41,43,47⟩) (k:=2) (a:=⟨37,41,t,u⟩) _ checked_37_41_43 hyp
  constructor <;> dsimp only <;> omega

theorem node_37_43_47 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨37,43,t,u⟩) : False := by
  have lou := gap_47 Pu (by omega)
  apply leaf (b:=⟨37,43,47,53⟩) (k:=2) (a:=⟨37,43,t,u⟩) _ checked_37_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_37_47_53 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨37,47,t,u⟩) : False := by
  have lou := gap_53 Pu (by omega)
  apply leaf (b:=⟨37,47,53,59⟩) (k:=2) (a:=⟨37,47,t,u⟩) _ checked_37_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_37_53_59 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 59≤t) (hyp : Possible ⟨37,53,t,u⟩) : False := by
  have lou := gap_59 Pu (by omega)
  apply leaf (b:=⟨37,53,59,61⟩) (k:=2) (a:=⟨37,53,t,u⟩) _ checked_37_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_37_59 {z t u : ℕ} (_Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 59≤z) (hyp : Possible ⟨37,z,t,u⟩) : False := by
  have lot := gap_59 Pt (by omega)
  have lou := gap_61 Pu (by omega)
  apply leaf (b:=⟨37,59,61,67⟩) (k:=1) (a:=⟨37,z,t,u⟩) _ checked_37_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_37_53 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 53≤z) (hyp : Possible ⟨37,z,t,u⟩) : False := by
  by_cases eq : z=53
  · subst z
    exact node_37_53_59 Pt Pu ltu (gap_53 Pt (by omega)) hyp
  · exact node_37_59 Pz Pt Pu ltt ltu (gap_53 Pz (by omega)) hyp

theorem node_37_47 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 47≤z) (hyp : Possible ⟨37,z,t,u⟩) : False := by
  by_cases eq : z=47
  · subst z
    exact node_37_47_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp
  · exact node_37_53 Pz Pt Pu ltt ltu (gap_47 Pz (by omega)) hyp

theorem node_37_43 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 43≤z) (hyp : Possible ⟨37,z,t,u⟩) : False := by
  by_cases eq : z=43
  · subst z
    exact node_37_43_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp
  · exact node_37_47 Pz Pt Pu ltt ltu (gap_43 Pz (by omega)) hyp

theorem node_37_41 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 41≤z) (hyp : Possible ⟨37,z,t,u⟩) : False := by
  by_cases eq : z=41
  · subst z
    exact node_37_41_43 Pt Pu ltu (gap_41 Pt (by omega)) hyp
  · exact node_37_43 Pz Pt Pu ltt ltu (gap_41 Pz (by omega)) hyp

theorem node_41_43_47 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 47≤t) (hyp : Possible ⟨41,43,t,u⟩) : False := by
  have lou := gap_47 Pu (by omega)
  apply leaf (b:=⟨41,43,47,53⟩) (k:=2) (a:=⟨41,43,t,u⟩) _ checked_41_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_41_47_53 {t u : ℕ} (_Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltu : t<u) (lo : 53≤t) (hyp : Possible ⟨41,47,t,u⟩) : False := by
  have lou := gap_53 Pu (by omega)
  apply leaf (b:=⟨41,47,53,59⟩) (k:=2) (a:=⟨41,47,t,u⟩) _ checked_41_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_41_53 {z t u : ℕ} (_Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 53≤z) (hyp : Possible ⟨41,z,t,u⟩) : False := by
  have lot := gap_53 Pt (by omega)
  have lou := gap_59 Pu (by omega)
  apply leaf (b:=⟨41,53,59,61⟩) (k:=1) (a:=⟨41,z,t,u⟩) _ checked_41_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_41_47 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 47≤z) (hyp : Possible ⟨41,z,t,u⟩) : False := by
  by_cases eq : z=47
  · subst z
    exact node_41_47_53 Pt Pu ltu (gap_47 Pt (by omega)) hyp
  · exact node_41_53 Pz Pt Pu ltt ltu (gap_47 Pz (by omega)) hyp

theorem node_41_43 {z t u : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 43≤z) (hyp : Possible ⟨41,z,t,u⟩) : False := by
  by_cases eq : z=43
  · subst z
    exact node_41_43_47 Pt Pu ltu (gap_43 Pt (by omega)) hyp
  · exact node_41_47 Pz Pt Pu ltt ltu (gap_43 Pz (by omega)) hyp

theorem node_43_47 {z t u : ℕ} (_Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 47≤z) (hyp : Possible ⟨43,z,t,u⟩) : False := by
  have lot := gap_47 Pt (by omega)
  have lou := gap_53 Pu (by omega)
  apply leaf (b:=⟨43,47,53,59⟩) (k:=1) (a:=⟨43,z,t,u⟩) _ checked_43_47 hyp
  constructor <;> dsimp only <;> omega

theorem node_47_53 {z t u : ℕ} (_Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 53≤z) (hyp : Possible ⟨47,z,t,u⟩) : False := by
  have lot := gap_53 Pt (by omega)
  have lou := gap_59 Pu (by omega)
  apply leaf (b:=⟨47,53,59,61⟩) (k:=1) (a:=⟨47,z,t,u⟩) _ checked_47_53 hyp
  constructor <;> dsimp only <;> omega

theorem node_53_59 {z t u : ℕ} (_Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 59≤z) (hyp : Possible ⟨53,z,t,u⟩) : False := by
  have lot := gap_59 Pt (by omega)
  have lou := gap_61 Pu (by omega)
  apply leaf (b:=⟨53,59,61,67⟩) (k:=1) (a:=⟨53,z,t,u⟩) _ checked_53_59 hyp
  constructor <;> dsimp only <;> omega

theorem node_59_61 {z t u : ℕ} (_Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltt : z<t) (ltu : t<u) (lo : 61≤z) (hyp : Possible ⟨59,z,t,u⟩) : False := by
  have lot := gap_61 Pt (by omega)
  have lou := gap_67 Pu (by omega)
  apply leaf (b:=⟨59,61,67,71⟩) (k:=1) (a:=⟨59,z,t,u⟩) _ checked_59_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_61 {r z t u : ℕ} (_Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltz : r<z) (ltt : z<t) (ltu : t<u) (lo : 61≤r) (hyp : Possible ⟨r,z,t,u⟩) : False := by
  have loz := gap_61 Pz (by omega)
  have lot := gap_67 Pt (by omega)
  have lou := gap_71 Pu (by omega)
  apply leaf (b:=⟨61,67,71,73⟩) (k:=0) (a:=⟨r,z,t,u⟩) _ checked_61 hyp
  constructor <;> dsimp only <;> omega

theorem node_59 {r z t u : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltz : r<z) (ltt : z<t) (ltu : t<u) (lo : 59≤r) (hyp : Possible ⟨r,z,t,u⟩) : False := by
  by_cases eq : r=59
  · subst r
    exact node_59_61 Pz Pt Pu ltt ltu (gap_59 Pz (by omega)) hyp
  · exact node_61 Pr Pz Pt Pu ltz ltt ltu (gap_59 Pr (by omega)) hyp

theorem node_53 {r z t u : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltz : r<z) (ltt : z<t) (ltu : t<u) (lo : 53≤r) (hyp : Possible ⟨r,z,t,u⟩) : False := by
  by_cases eq : r=53
  · subst r
    exact node_53_59 Pz Pt Pu ltt ltu (gap_53 Pz (by omega)) hyp
  · exact node_59 Pr Pz Pt Pu ltz ltt ltu (gap_53 Pr (by omega)) hyp

theorem node_47 {r z t u : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltz : r<z) (ltt : z<t) (ltu : t<u) (lo : 47≤r) (hyp : Possible ⟨r,z,t,u⟩) : False := by
  by_cases eq : r=47
  · subst r
    exact node_47_53 Pz Pt Pu ltt ltu (gap_47 Pz (by omega)) hyp
  · exact node_53 Pr Pz Pt Pu ltz ltt ltu (gap_47 Pr (by omega)) hyp

theorem node_43 {r z t u : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltz : r<z) (ltt : z<t) (ltu : t<u) (lo : 43≤r) (hyp : Possible ⟨r,z,t,u⟩) : False := by
  by_cases eq : r=43
  · subst r
    exact node_43_47 Pz Pt Pu ltt ltu (gap_43 Pz (by omega)) hyp
  · exact node_47 Pr Pz Pt Pu ltz ltt ltu (gap_43 Pr (by omega)) hyp

theorem node_41 {r z t u : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltz : r<z) (ltt : z<t) (ltu : t<u) (lo : 41≤r) (hyp : Possible ⟨r,z,t,u⟩) : False := by
  by_cases eq : r=41
  · subst r
    exact node_41_43 Pz Pt Pu ltt ltu (gap_41 Pz (by omega)) hyp
  · exact node_43 Pr Pz Pt Pu ltz ltt ltu (gap_41 Pr (by omega)) hyp

theorem node_37 {r z t u : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltz : r<z) (ltt : z<t) (ltu : t<u) (lo : 37≤r) (hyp : Possible ⟨r,z,t,u⟩) : False := by
  by_cases eq : r=37
  · subst r
    exact node_37_41 Pz Pt Pu ltt ltu (gap_37 Pz (by omega)) hyp
  · exact node_41 Pr Pz Pt Pu ltz ltt ltu (gap_37 Pr (by omega)) hyp

theorem node_31 {r z t u : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltz : r<z) (ltt : z<t) (ltu : t<u) (lo : 31≤r) (hyp : Possible ⟨r,z,t,u⟩) : False := by
  by_cases eq : r=31
  · subst r
    exact node_31_37 Pz Pt Pu ltt ltu (gap_31 Pz (by omega)) hyp
  · exact node_37 Pr Pz Pt Pu ltz ltt ltu (gap_31 Pr (by omega)) hyp

theorem node_29 {r z t u : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltz : r<z) (ltt : z<t) (ltu : t<u) (lo : 29≤r) (hyp : Possible ⟨r,z,t,u⟩) : False := by
  by_cases eq : r=29
  · subst r
    exact node_29_31 Pz Pt Pu ltt ltu (gap_29 Pz (by omega)) hyp
  · exact node_31 Pr Pz Pt Pu ltz ltt ltu (gap_29 Pr (by omega)) hyp

theorem node_23 {r z t u : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltz : r<z) (ltt : z<t) (ltu : t<u) (lo : 23≤r) (hyp : Possible ⟨r,z,t,u⟩) : False := by
  by_cases eq : r=23
  · subst r
    exact node_23_29 Pz Pt Pu ltt ltu (gap_23 Pz (by omega)) hyp
  · exact node_29 Pr Pz Pt Pu ltz ltt ltu (gap_23 Pr (by omega)) hyp

theorem node_19 {r z t u : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltz : r<z) (ltt : z<t) (ltu : t<u) (lo : 19≤r) (hyp : Possible ⟨r,z,t,u⟩) : False := by
  by_cases eq : r=19
  · subst r
    exact node_19_23 Pz Pt Pu ltt ltu (gap_19 Pz (by omega)) hyp
  · exact node_23 Pr Pz Pt Pu ltz ltt ltu (gap_19 Pr (by omega)) hyp

theorem node_17 {r z t u : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltz : r<z) (ltt : z<t) (ltu : t<u) (lo : 17≤r) (hyp : Possible ⟨r,z,t,u⟩) : False := by
  by_cases eq : r=17
  · subst r
    exact node_17_19 Pz Pt Pu ltt ltu (gap_17 Pz (by omega)) hyp
  · exact node_19 Pr Pz Pt Pu ltz ltt ltu (gap_17 Pr (by omega)) hyp

theorem node_13 {r z t u : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltz : r<z) (ltt : z<t) (ltu : t<u) (lo : 13≤r) (hyp : Possible ⟨r,z,t,u⟩) : False := by
  by_cases eq : r=13
  · subst r
    exact node_13_17 Pz Pt Pu ltt ltu (gap_13 Pz (by omega)) hyp
  · exact node_17 Pr Pz Pt Pu ltz ltt ltu (gap_13 Pr (by omega)) hyp

theorem node_11 {r z t u : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltz : r<z) (ltt : z<t) (ltu : t<u) (lo : 11≤r) (hyp : Possible ⟨r,z,t,u⟩) : False := by
  by_cases eq : r=11
  · subst r
    exact node_11_13 Pz Pt Pu ltt ltu (gap_11 Pz (by omega)) hyp
  · exact node_13 Pr Pz Pt Pu ltz ltt ltu (gap_11 Pr (by omega)) hyp

theorem node_7 {r z t u : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (Pu : Nat.Prime u) (ltz : r<z) (ltt : z<t) (ltu : t<u) (lo : 7≤r) (hyp : Possible ⟨r,z,t,u⟩) : False := by
  by_cases eq : r=7
  · subst r
    exact node_7_11 Pz Pt Pu ltt ltu (gap_7 Pz (by omega)) hyp
  · exact node_11 Pr Pz Pt Pu ltz ltt ltu (gap_7 Pr (by omega)) hyp

end NoFiveFour

/- Exclude four repeated odd primes for every odd binary exponent in the no-five branch. -/

namespace NoFiveFour
open Finset NoFiveSources

theorem card_ne_four {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3=1)
    (nf : ¬5∣n) (odd : padicValNat 2 n%2=1) (sqrs : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) :
    S.card≠4 := by
  intro card
  let v := S.orderIsoOfFin card
  let a : Quad := ⟨(v 0).val,(v 1).val,(v 2).val,(v 3).val⟩
  have rz : a.r<a.z := v.strictMono (by decide : (0:Fin 4)<1)
  have zt : a.z<a.t := v.strictMono (by decide : (1:Fin 4)<2)
  have tu : a.t<a.u := v.strictMono (by decide : (2:Fin 4)<3)
  have eq : S=a.set := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi⟩ := v.surjective ⟨p,hp⟩
      have val := congrArg Subtype.val hi
      fin_cases i <;> simp_all [a,Quad.set]
    · intro hp
      simp only [a,Quad.set,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl
      · exact (v 0).property
      · exact (v 1).property
      · exact (v 2).property
      · exact (v 3).property
  have prime (q) (mem : q∈S) := ((sqrs q).mp mem).1
  have ge {r : ℕ} (mem : r∈S) : 7≤r := by
    obtain ⟨rp,r2,rd⟩ := (sqrs r).mp mem
    by_contra bad
    have r5 : r≠5 := by intro e; rw [e] at rd; exact nf (dvd_trans (by decide : 5∣5^2) rd)
    have r3 : r≠3 := by
      intro e; rw [e] at rd
      have := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp rd
      omega
    interval_cases r <;> first | omega | norm_num at rp
  have hyp : Possible a := ⟨rz,zt,tu,n,hn,h3,nf,odd,eq ▸ sqrs⟩
  exact node_7 (prime a.r (v 0).property) (prime a.z (v 1).property) (prime a.t (v 2).property) (prime a.u (v 3).property)
    rz zt tu (ge (v 0).property) hyp

end NoFiveFour

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro n S hn h3 nf odd sqrs
  exact NoFiveFour.card_ne_four hn h3 nf odd sqrs
