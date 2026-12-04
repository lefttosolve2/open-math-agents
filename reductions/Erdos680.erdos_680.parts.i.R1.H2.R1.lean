import OMAReductions.R_Erdos680_erdos_680_parts_i_R1
import Mathlib

/-! The least-prime-factor witness exists for a set of integers of natural
density one. The proof bounds the second moment of coprime counts over a
full residue period and proves an elementary lower bound for their mean.
For the pointwise conjecture only the anchors missed by the prime and
residue tests remain. These require composite witnesses below the fourth
root. -/
-- Credit: @ordinarybob
namespace OMA.R_Erdos680_erdos_680_parts_i_R1_H2_R1
open Finset
private def period (S : Finset ℕ) := ∏ r ∈ S,r
private def units (S : Finset ℕ) := ∏ r ∈ S,(r-1)
private def corr (S : Finset ℕ) (i j : ℕ) : ℚ :=
  ∏ r ∈ S, ((r:ℚ)-2+(if i≡j [MOD r] then 1 else 0))
private def weight (S T : Finset ℕ) : ℚ := ∏ r ∈ S\T,((r:ℚ)-2)

private theorem mod_product (S : Finset ℕ) (pr : ∀ r ∈ S,r.Prime) (i j : ℕ) :
    (∀ r∈S,i ≡ j [MOD r]) ↔ i ≡ j [MOD period S] := by
  induction S using Finset.induction_on with
  | empty => simp [period,Nat.ModEq,Nat.mod_one]
  | @insert r S no ih =>
    have pp := pr r (mem_insert_self ..)
    have old (u) (hu : u∈S) := pr u (mem_insert_of_mem hu)
    have cop : r.Coprime (period S) := Nat.coprime_prod_right_iff.mpr (fun u hu =>
      (Nat.coprime_primes pp (old u hu)).mpr (fun e => no (e ▸ hu)))
    rw [show period (insert r S)=r*period S by simp [period,no],
      ←Nat.modEq_and_modEq_iff_modEq_mul cop,←ih old]
    simp

private theorem corr_expand (S : Finset ℕ) (pr : ∀ r ∈ S,r.Prime) (i j : ℕ) :
    corr S i j = ∑ T ∈ S.powerset, weight S T * (if i≡j[MOD period T] then 1 else 0) := by
  unfold corr
  simp_rw [add_comm ((_:ℚ)-2)]
  rw [Finset.prod_add]
  apply sum_congr rfl
  intro T hT
  have sub := mem_powerset.mp hT
  let f := fun r : ℕ => if i≡j[MOD r] then (1:ℚ) else 0
  have e : (∏ r ∈ T,f r) = if i≡j[MOD period T] then 1 else 0 := by
    by_cases h : i≡j[MOD period T]
    · have all := (mod_product T (fun r hr => pr r (sub hr)) i j).mpr h
      rw [if_pos h];exact prod_eq_one (fun r hr => if_pos (all r hr))
    · rw [if_neg h]
      have fail : ¬ ∀ r∈T,i≡j[MOD r] := fun all => h ((mod_product T (fun r hr => pr r (sub hr)) i j).mp all)
      push Not at fail
      obtain ⟨r,hr,neq⟩:=fail
      exact Finset.prod_eq_zero hr (if_neg neq)
  change (∏ r ∈ T,f r)*weight S T=_
  rw [e,mul_comm]

private theorem pair_count (K d : ℕ) (hd : 0 < d) :
    (∑ i ∈ range K, ∑ j ∈ range K, (if i ≡ j [MOD d] then (1:ℚ) else 0)) ≤ (K:ℚ)^2/d+K := by
  have one (i : ℕ) : (∑ j ∈ range K, (if i≡j[MOD d] then (1:ℚ) else 0)) ≤ (K:ℚ)/d+1 := by
    have eq : (∑ j ∈ range K, (if i≡j[MOD d] then (1:ℚ) else 0)) =
        (K.count (· ≡ i [MOD d]):ℚ) := by
      simp [Nat.count_eq_card_filter_range,Nat.ModEq.comm]
    rw [eq]
    let x : ℚ := ((K:ℚ)-(i%d:ℕ))/d
    have hv : (K.count (· ≡ i [MOD d]):ℤ)=⌈x⌉ := Nat.count_modEq_card_eq_ceil K hd i
    have hc : (K.count (· ≡ i [MOD d]):ℚ)=(⌈x⌉:ℤ) := by exact_mod_cast hv
    rw [hc]
    have lo : x ≤ (K:ℚ)/d := div_le_div_of_nonneg_right (by simp) (by positivity)
    exact (Int.ceil_lt_add_one x).le.trans (by linarith)
  calc
    _ ≤ ∑ _i ∈ range K, ((K:ℚ)/d+1) := sum_le_sum (fun i _ => one i)
    _ = _ := by simp;ring

/-- Pair correlations of a coprime window over a squarefree full period. -/
theorem second_bound (S : Finset ℕ) (pr : ∀ r∈S,r.Prime) (K : ℕ) :
    (∑ i ∈ range K, ∑ j ∈ range K, corr S i j) ≤
      (K:ℚ)^2*(units S:ℚ)^2/(period S:ℚ)+K*units S := by
  have pos (T : Finset ℕ) (ht : T⊆S) : 0 < period T :=
    Finset.prod_pos (fun r hr => (pr r (ht hr)).pos)
  have wn (T : Finset ℕ) : 0 ≤ weight S T :=
    Finset.prod_nonneg (fun r hr => sub_nonneg.mpr (by exact_mod_cast (pr r (mem_sdiff.mp hr).1).two_le))
  have e1 : ∑ T ∈ S.powerset, weight S T=(units S:ℚ) := by
    have h := Finset.prod_add (fun _ : ℕ => (1:ℚ)) (fun r => (r:ℚ)-2) S
    simp only [prod_const_one,one_mul] at h
    unfold weight
    rw [←h]
    unfold units
    push_cast
    apply prod_congr rfl
    intro r hr
    rw [Nat.cast_sub (pr r hr).one_le];push_cast;ring
  have e2 : ∑ T ∈ S.powerset, weight S T/(period T:ℚ)=(units S:ℚ)^2/(period S:ℚ) := by
    have h := Finset.prod_add (fun r : ℕ => (r:ℚ)⁻¹) (fun r => (r:ℚ)-2) S
    simp only [prod_inv_distrib] at h
    have left : (∑ T ∈ S.powerset, weight S T/(period T:ℚ))=∏ r ∈ S, ((r:ℚ)⁻¹+((r:ℚ)-2)) := by
      rw [h];apply sum_congr rfl;intro T _;simp [weight,period,div_eq_mul_inv,mul_comm]
    rw [left]
    unfold units period
    push_cast
    rw [←Finset.prod_pow,←Finset.prod_div_distrib]
    apply prod_congr rfl
    intro r hr
    have rz : (r:ℚ)≠0 := by exact_mod_cast (pr r hr).ne_zero
    rw [Nat.cast_sub (pr r hr).one_le];push_cast;field_simp;ring
  have id : (∑ i ∈ range K, ∑ j ∈ range K, corr S i j) =
      ∑ T ∈ S.powerset, weight S T * ∑ i ∈ range K, ∑ j ∈ range K, (if i≡j[MOD period T] then (1:ℚ) else 0) := by
    simp_rw [corr_expand S pr,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply sum_congr rfl;intro i _
    exact Finset.sum_comm
  rw [id]
  calc
    _ ≤ ∑ T ∈ S.powerset, weight S T*((K:ℚ)^2/(period T:ℚ)+K) := sum_le_sum (fun T ht =>
      mul_le_mul_of_nonneg_left (pair_count K (period T) (pos T (mem_powerset.mp ht))) (wn T))
    _ = (K:ℚ)^2*(∑ T ∈ S.powerset, weight S T/(period T:ℚ))+K*(∑ T ∈ S.powerset, weight S T) := by
      rw [mul_sum,mul_sum,←sum_add_distrib];apply sum_congr rfl;intros;ring
    _ = _ := by rw [e1,e2];ring

private abbrev Box (S : Finset ℕ) := (r : S) → Fin r.val
private def localEvent (r : ℕ) (hr : 0 < r) (i : ℕ) : Finset (Fin r) :=
  univ.erase ⟨i%r,Nat.mod_lt _ hr⟩
private def event (S : Finset ℕ) (pr : ∀ r∈S,r.Prime) (i : ℕ) : Finset (Box S) :=
  Fintype.piFinset (fun r : S => localEvent r (pr r r.prop).pos i)

private theorem event_card (S : Finset ℕ) (pr : ∀ r∈S,r.Prime) (i : ℕ) :
    (event S pr i).card=units S := by
  unfold event units localEvent
  simp only [Fintype.card_piFinset,Finset.card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  exact Finset.prod_attach S (fun r => r-1)

private theorem local_pair (r : ℕ) (rp : r.Prime) (i j : ℕ) :
    ((localEvent r rp.pos i ∩ localEvent r rp.pos j).card:ℚ)=
      (r:ℚ)-2+(if i≡j[MOD r] then 1 else 0) := by
  unfold localEvent
  let u : Fin r := ⟨i%r,Nat.mod_lt _ rp.pos⟩
  let v : Fin r := ⟨j%r,Nat.mod_lt _ rp.pos⟩
  change (((univ.erase u) ∩ (univ.erase v)).card:ℚ)=_
  have h : (univ.erase u) ∩ (univ.erase v)=(univ.erase u).erase v := by ext a;simp [and_comm]
  rw [h]
  by_cases e : i≡j[MOD r]
  · have uv : u=v := Fin.ext e
    rw [uv,if_pos e,Finset.erase_idem,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_sub rp.one_le]
    push_cast;ring
  · have uv : v≠u := fun eq => e (congrArg Fin.val eq.symm)
    have vin : v∈univ.erase u := mem_erase.mpr ⟨uv,mem_univ _⟩
    rw [if_neg e,card_erase_of_mem vin,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    have lo := rp.two_le
    have hn : 1≤r-1 := by omega
    rw [Nat.cast_sub hn,Nat.cast_sub rp.one_le];push_cast;ring

private theorem joint_card (S : Finset ℕ) (pr : ∀ r∈S,r.Prime) (i j : ℕ) :
    ((event S pr i ∩ event S pr j).card:ℚ)=corr S i j := by
  unfold event corr
  rw [←Fintype.piFinset_inter,Fintype.card_piFinset,Nat.cast_prod]
  trans ∏ r : S, ((r.val:ℚ)-2+(if i≡j[MOD r.val] then 1 else 0))
  · apply prod_congr rfl;intro r _;exact local_pair r.val (pr r.val r.prop) i j
  · exact Finset.prod_attach S (fun r => ((r:ℚ)-2+(if i≡j[MOD r] then 1 else 0)))

private theorem hit_sum {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    (∑ x : α, (if x∈s then (1:ℚ) else 0))=s.card := by simp

private theorem hit2_sum {α : Type*} [Fintype α] [DecidableEq α] (s t : Finset α) :
    (∑ x : α, (if x∈s then (1:ℚ) else 0)*(if x∈t then 1 else 0))=(s∩t).card := by
  rw [←hit_sum (s∩t)];apply sum_congr rfl;intro x _
  by_cases a : x∈s <;> by_cases b : x∈t <;> simp [a,b]

private def countHits (S : Finset ℕ) (pr : ∀ r∈S,r.Prime) (K : ℕ) (x : Box S) : ℚ :=
  ∑ i ∈ range K, if x∈event S pr i then 1 else 0

private theorem first_moment (S : Finset ℕ) (pr : ∀ r∈S,r.Prime) (K : ℕ) :
    ∑ x : Box S, countHits S pr K x = (K:ℚ)*units S := by
  unfold countHits;rw [Finset.sum_comm]
  simp_rw [hit_sum,event_card]
  simp

private theorem second_moment (S : Finset ℕ) (pr : ∀ r∈S,r.Prime) (K : ℕ) :
    ∑ x : Box S, (countHits S pr K x)^2 ≤ (K:ℚ)^2*(units S:ℚ)^2/(period S:ℚ)+K*units S := by
  have e : ∑ x : Box S, (countHits S pr K x)^2 = ∑ i ∈ range K, ∑ j ∈ range K, corr S i j := by
    unfold countHits
    simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm];apply sum_congr rfl;intro i _
    rw [Finset.sum_comm];apply sum_congr rfl;intro j _
    rw [hit2_sum,joint_card]
  rw [e];exact second_bound S pr K

private theorem box_card (S : Finset ℕ) : Fintype.card (Box S)=period S := by
  unfold Box period;simp only [Fintype.card_pi,Fintype.card_fin];exact Finset.prod_attach S id

/-- Over one complete residue period, the fraction of windows without a
sifted integer is at most the reciprocal of the mean number of hits. -/
theorem empty_bound (S : Finset ℕ) (pr : ∀ r∈S,r.Prime) (K : ℕ) (hk : 0 < K) :
    ((univ.filter (fun x : Box S => countHits S pr K x=0)).card:ℚ)*K*units S ≤ (period S:ℚ)^2 := by
  classical
  let N : ℚ := period S
  let U : ℚ := units S
  let mean := K*U/N
  have np : 0 < N := by dsimp only [N];exact_mod_cast (Finset.prod_pos (fun r hr => (pr r hr).pos) : 0 < period S)
  have up : 0 < U := by
    dsimp only [U]; exact_mod_cast (Finset.prod_pos (fun r hr => Nat.sub_pos_of_lt (pr r hr).one_lt) : 0 < units S)
  have mp : 0 < mean := by dsimp [mean];positivity
  let bad := univ.filter (fun x : Box S => countHits S pr K x=0)
  have low : (bad.card:ℚ)*mean^2 ≤ ∑ x : Box S,(countHits S pr K x-mean)^2 := by
    calc
      _ = ∑ x ∈ bad,(countHits S pr K x-mean)^2 := by
        rw [← show (∑ _x ∈ bad,mean^2)=(bad.card:ℚ)*mean^2 by simp]
        apply sum_congr rfl;intro x hx;rw [(mem_filter.mp hx).2];ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have expand : (∑ x : Box S,(countHits S pr K x-mean)^2) =
      (∑ x : Box S,(countHits S pr K x)^2) - 2*mean*(K*U)+N*mean^2 := by
    rw [←first_moment S pr K]
    rw [Finset.mul_sum,←sum_sub_distrib]
    rw [←show (∑ _x : Box S, mean^2)=N*mean^2 by simp only [sum_const,card_univ,nsmul_eq_mul,box_card];rfl]
    rw [←sum_add_distrib];apply sum_congr rfl;intros;ring
  have sec := second_moment S pr K
  have ident : (K:ℚ)^2*U^2/N-2*mean*(K*U)+N*mean^2=0 := by dsimp [mean];field_simp;ring
  have fin : (bad.card:ℚ)*mean^2 ≤ K*U := by
    rw [expand] at low
    change _ ≤ (K:ℚ)^2*U^2/N+K*U at sec
    linarith only [low,sec,ident]
  have eq : (bad.card:ℚ)*mean^2*N^2 = ((bad.card:ℚ)*K*U)*(K*U) := by dsimp [mean];field_simp
  have lim := mul_le_mul_of_nonneg_right fin (sq_nonneg N)
  rw [eq] at lim
  have positive : (0:ℚ) < K*U := by positivity
  change (bad.card:ℚ)*K*U ≤ N^2
  exact (le_of_mul_le_mul_right (by simpa [mul_comm (K*U) (N^2)] using lim) positive)

open Finset
private def primesBelow (n : ℕ) := (range n).filter Nat.Prime
private def block (t : ℕ) := (Ico (30*t) (30*(t+1))).filter Nat.Prime
private def density (S : Finset ℕ) : ℚ := ∏ r ∈ S, (1-1/(r:ℚ))

private theorem blocks (t : ℕ) : primesBelow (30*(t+1))=primesBelow (30*t) ∪ block t := by
  ext r;by_cases pp : r.Prime <;> simp [primesBelow,block,pp] <;> omega

private theorem separate (t : ℕ) : Disjoint (primesBelow (30*t)) (block t) := by
  apply Finset.disjoint_left.mpr
  intro r h h'
  have a := mem_range.mp (mem_filter.mp h).1
  have b := (mem_Ico.mp (mem_filter.mp h').1).1
  omega

private theorem few (t : ℕ) (ht : 4 ≤ t) : (block t).card ≤ 8 := by
  let R := (range 30).filter (fun r : ℕ => r.Coprime 30)
  have exact8 : R.card=8 := by decide
  have sub : block t⊆R.image (fun r => 30*t+r) := by
    intro p hp
    obtain ⟨bound,pp⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ico.mp bound
    have cop : p.Coprime 30 := pp.coprime_iff_not_dvd.mpr (fun dv => by
      have := Nat.le_of_dvd (by decide : 0 < 30) dv;omega)
    have modc : (p%30).Coprime 30 := by
      change Nat.gcd (p%30) 30=1
      rw [←Nat.gcd_rec];exact cop.symm.gcd_eq_one
    have modp : 30*t+p%30=p := by omega
    exact mem_image.mpr ⟨p%30,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),modc⟩,modp⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq exact8)

private theorem density_pos (S : Finset ℕ) (hp : ∀ r∈S,r.Prime) : 0 < density S := by
  apply Finset.prod_pos;intro r hr
  have pp := hp r hr
  have rpos : (0:ℚ) < r := by exact_mod_cast pp.pos
  have gt : (1:ℚ)<r := by exact_mod_cast pp.one_lt
  have := (div_lt_one rpos).mpr gt
  linarith

private theorem block_lower (t : ℕ) (ht : 4 ≤ t) : (t:ℚ)/(t+1) ≤ density (block t)^3 := by
  let x : ℚ := 1/(30*t)
  have tp : (0:ℚ) < t := by exact_mod_cast (show 0 < t by omega)
  have xp : 0 ≤ x := by dsimp [x];positivity
  have xl : x ≤ 1 := by dsimp [x];rw [div_le_one (by positivity)];linarith [show (4:ℚ) ≤ t by exact_mod_cast ht]
  have nonneg : 0 ≤ 1-x := by linarith
  have low : (1-x)^(block t).card ≤ density (block t) := by
    unfold density;rw [←Finset.prod_const];apply Finset.prod_le_prod (fun _ _ => nonneg)
    intro r hr
    have lo := (mem_Ico.mp (mem_filter.mp hr).1).1
    have b : (30:ℚ)*t ≤ (r:ℚ) := by exact_mod_cast lo
    have h := one_div_le_one_div_of_le (show (0:ℚ)<30*t by positivity) b
    dsimp [x];linarith
  have pwr := pow_le_pow_left₀ (pow_nonneg nonneg _) low 3
  rw [←pow_mul] at pwr
  have le : (1-x)^24 ≤ (1-x)^((block t).card*3) :=
    pow_le_pow_of_le_one nonneg (by linarith) (by have :=few t ht;omega)
  have bern := one_add_mul_le_pow (a := -x) (by linarith : -2 ≤ -x) 24
  have simple : (t:ℚ)/(t+1) ≤ 1-24*x := by
    dsimp [x]
    field_simp
    have tq : (4:ℚ) ≤ t := by exact_mod_cast ht
    nlinarith
  apply simple.trans
  apply le_trans _ (le.trans pwr)
  simpa only [Nat.cast_ofNat,sub_eq_add_neg,mul_neg] using bern

/-- For primes below 30t the cube of their coprime density is at least a
fixed positive constant divided by t. This uses only the eight allowable
residue classes of primes in a block of thirty. -/
theorem density_floor (t : ℕ) (ht : 4 ≤ t) :
    4*density (primesBelow 120)^3 ≤ t*density (primesBelow (30*t))^3 := by
  induction t,ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [blocks,show density (primesBelow (30*t) ∪ block t)=density (primesBelow (30*t))*density (block t)
        from Finset.prod_union (separate t),mul_pow,Nat.cast_succ]
    have tp : (0:ℚ)<t+1 := by positivity
    have b := (div_le_iff₀ tp).mp (block_lower t ht)
    have d := density_pos (primesBelow (30*t)) (fun r hr => (mem_filter.mp hr).2)
    have mul := mul_le_mul_of_nonneg_right b (show (0:ℚ) ≤ density (primesBelow (30*t))^3 by positivity)
    linarith

private theorem period_pos (S : Finset ℕ) (pr : ∀ r∈S,r.Prime) : 0 < period S :=
  Finset.prod_pos (fun r hr => (pr r hr).pos)
private theorem units_pos (S : Finset ℕ) (pr : ∀ r∈S,r.Prime) : 0 < units S :=
  Finset.prod_pos (fun r hr => Nat.sub_pos_of_lt (pr r hr).one_lt)

private def good (n : ℕ) : Prop := ∃ k ≠ 0, (n+k).minFac > k^2+1
private def reverse (S : Finset ℕ) (n : ℕ) := period S-1-n%period S
private def pattern (S : Finset ℕ) (pr : ∀ r∈S,r.Prime) (n : ℕ) : Box S :=
  fun r => ⟨reverse S n % r.val,Nat.mod_lt _ (pr r.val r.prop).pos⟩
private def exc (S : Finset ℕ) (pr : ∀ r∈S,r.Prime) (K : ℕ) : Finset ℕ :=
  (range (period S)).filter (fun n => countHits S pr K (pattern S pr n)=0)

private theorem residue_bound (S : Finset ℕ) (pr : ∀ r∈S,r.Prime) (K : ℕ) (hk : 0 < K) :
    ((exc S pr K).card:ℚ)*K*units S ≤ (period S:ℚ)^2 := by
  classical
  have c := empty_bound S pr K hk
  have inc : (exc S pr K).card ≤ (univ.filter (fun x : Box S => countHits S pr K x=0)).card := by
    apply card_le_card_of_injOn (pattern S pr)
    · intro n hn;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hn).2⟩
    · intro a ha b hb eq
      have ax := mem_range.mp (mem_filter.mp ha).1
      have bx := mem_range.mp (mem_filter.mp hb).1
      have P := period_pos S pr
      have m : reverse S a ≡ reverse S b [MOD period S] := (mod_product S pr _ _).mp (fun r hr => congrArg Fin.val (congrFun eq (⟨r,hr⟩:S)))
      have ea : a%period S=a := Nat.mod_eq_of_lt ax
      have eb : b%period S=b := Nat.mod_eq_of_lt bx
      have ra : reverse S a < period S := by unfold reverse;omega
      have rb : reverse S b < period S := by unfold reverse;omega
      change reverse S a%period S=reverse S b%period S at m
      rw [Nat.mod_eq_of_lt ra,Nat.mod_eq_of_lt rb] at m
      unfold reverse at m;omega
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast inc) (Nat.cast_nonneg K)) (Nat.cast_nonneg (units S))).trans c

private theorem good_of_hit (n K : ℕ) (hn : 0 < n) (S : Finset ℕ) (pr : ∀ r∈S,r.Prime)
    (cover : ∀ r, r.Prime → r ≤ K^2+1 → r ∈ S) (hit : countHits S pr K (pattern S pr n)≠0) : good n := by
  obtain ⟨i,hi,he⟩ : ∃ i ∈ range K, pattern S pr n ∈ event S pr i := by
    by_contra! no;apply hit;apply Finset.sum_eq_zero;intro i hi;exact if_neg (no i hi)
  have ik := mem_range.mp hi
  refine ⟨i+1,by omega,?_⟩
  by_contra! small
  let r := (n+(i+1)).minFac
  have rp : r.Prime := Nat.minFac_prime (by omega)
  have bound := Nat.pow_le_pow_left (show i+1 ≤ K by omega) 2
  have rs := cover r rp (by dsimp [r];omega)
  have rd : r ∣ period S := Finset.dvd_prod_of_mem id rs
  have P := period_pos S pr
  have ar : n%period S+1+reverse S n=period S := by unfold reverse;have :=Nat.mod_lt n P;omega
  have zr : n+1+reverse S n ≡ 0 [MOD r] := by
    have rel := ((Nat.mod_modEq n (period S)).symm.of_dvd rd).add_right 1 |>.add_right (reverse S n)
    rw [ar] at rel;exact rel.trans (Nat.modEq_zero_iff_dvd.mpr rd)
  have zi : n+1+i ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.mpr (by simpa [Nat.add_assoc,add_comm 1 i] using Nat.minFac_dvd (n+(i+1)))
  have eq := Nat.ModEq.add_left_cancel' (n+1) (zr.trans zi.symm)
  have loc := Fintype.mem_piFinset.mp he (⟨r,rs⟩:S)
  have neq := (mem_erase.mp loc).1
  exact neq (Fin.ext eq)

private theorem frac_eq (S : Finset ℕ) (pr : ∀ r∈S,r.Prime) :
    density S=(units S:ℚ)/(period S:ℚ) := by
  unfold density units period
  push_cast;rw [←Finset.prod_div_distrib]
  apply prod_congr rfl;intro r hr
  have rn : (r:ℚ)≠0 := by exact_mod_cast (pr r hr).ne_zero
  rw [Nat.cast_sub (pr r hr).one_le];push_cast;field_simp

private theorem large_mean (L : ℕ) : ∃ K : ℕ, 0 < K ∧
    (2:ℚ)*L ≤ K*density (primesBelow (30*(K^2+4))) := by
  let c := 4*density (primesBelow 120)^3
  have dp := density_pos (primesBelow 120) (fun r hr => (mem_filter.mp hr).2)
  have cp : (0:ℚ)<c := by dsimp [c];positivity
  obtain ⟨K,hk⟩ := exists_nat_gt (max (1:ℚ) (5*(2*L)^3/c))
  have kp : (1:ℚ)<K := (le_max_left _ _).trans_lt hk
  have ka : 0 < K := by exact_mod_cast (show (0:ℚ)<K by linarith)
  refine ⟨K,ka,?_⟩
  let σ := density (primesBelow (30*(K^2+4)))
  have sp : (0:ℚ)<σ := density_pos _ (fun r hr => (mem_filter.mp hr).2)
  have h1 := (div_lt_iff₀ cp).mp ((le_max_right _ _).trans_lt hk)
  have h2 := density_floor (K^2+4) (by omega)
  change c ≤ ((K^2+4:ℕ):ℚ)*σ^3 at h2;push_cast at h2
  have ku : ((K:ℚ)^2+4)*K ≤ 5*K^3 := by
    nlinarith [sq_nonneg ((K:ℚ)-1),mul_nonneg (show (0:ℚ)≤K by positivity) (sq_nonneg ((K:ℚ)-1))]
  change 2*(L:ℚ) ≤ (K:ℚ)*σ
  by_contra! more
  have cube := pow_lt_pow_left₀ more (show (0:ℚ)≤(K:ℚ)*σ by positivity) (by decide : (3:ℕ)≠0)
  nlinarith only [cube,h1,mul_le_mul_of_nonneg_right h2 (show (0:ℚ)≤K by positivity),
    mul_le_mul_of_nonneg_right ku (show (0:ℚ)≤σ^3 by positivity)]

private noncomputable def misses (X : ℕ) : Finset ℕ := by classical exact (range X).filter (fun n => ¬good n)

private theorem residue_count (X d r : ℕ) (dd : 0 < d) (rr : r < d) :
    (((range X).filter (fun n => n%d=r)).card:ℚ) ≤ (X:ℚ)/d+1 := by
  have eq : ((range X).filter (fun n => n%d=r)).card=X.count (· ≡ r [MOD d]) := by
    simp [Nat.count_eq_card_filter_range,Nat.ModEq,Nat.mod_eq_of_lt rr]
  rw [eq]
  let x : ℚ := ((X:ℚ)-(r%d:ℕ))/d
  have hv : (X.count (· ≡ r [MOD d]):ℤ)=⌈x⌉ := Nat.count_modEq_card_eq_ceil X dd r
  have hc : (X.count (· ≡ r [MOD d]):ℚ)=(⌈x⌉:ℤ) := by exact_mod_cast hv
  rw [hc]
  have lo : x≤(X:ℚ)/d := div_le_div_of_nonneg_right (by simp) (by positivity)
  exact (Int.ceil_lt_add_one x).le.trans (by linarith)

private theorem initial_count (S : Finset ℕ) (pr : ∀ r∈S,r.Prime) (K X : ℕ)
    (cover : ∀ r, r.Prime → r ≤ K^2+1 → r∈S) :
    ((misses X).card:ℚ) ≤ 1+(exc S pr K).card*((X:ℚ)/period S+1) := by
  classical
  let B := exc S pr K
  let P := period S
  let T := (range X).filter (fun n => n%P∈B)
  have pp : 0 < P := period_pos S pr
  have sub : misses X ⊆ {0} ∪ T := by
    intro n hn
    obtain ⟨rangeN,fails⟩ := mem_filter.mp hn
    by_cases z : n=0
    · exact mem_union.mpr (Or.inl (mem_singleton.mpr z))
    · apply mem_union.mpr; right
      refine mem_filter.mpr ⟨rangeN,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n pp),?_⟩⟩
      have fail : countHits S pr K (pattern S pr n)=0 := by
        by_contra h;exact fails (good_of_hit n K (Nat.pos_of_ne_zero z) S pr cover h)
      have pe : pattern S pr (n%P)=pattern S pr n := by
        funext r;apply Fin.ext;simp only [pattern,reverse,P,Nat.mod_mod]
      rw [pe];exact fail
  have s : (misses X).card ≤ 1+T.card := (card_le_card sub).trans (by simpa using (card_union_le ({0}:Finset ℕ) T))
  have eq : T.card=∑ r∈B,((range X).filter (fun i => i%P=r)).card :=
    (sum_card_fiberwise_eq_card_filter (range X) B (· %P)).symm
  have eqQ : (T.card:ℚ)=∑ r∈B,(((range X).filter (fun i => i%P=r)).card:ℚ) := by exact_mod_cast eq
  have bound : (T.card:ℚ) ≤ B.card*((X:ℚ)/P+1) := by
    rw [eqQ]
    calc
      _ ≤ ∑ _r ∈ B, ((X:ℚ)/P+1) := sum_le_sum (fun r hr => residue_count X P r pp (mem_range.mp (mem_filter.mp hr).1))
      _ = _ := by simp;ring
  have sn : ((misses X).card:ℚ) ≤ 1+T.card := by exact_mod_cast s
  change _ ≤ 1+B.card*((X:ℚ)/P+1);linarith only [sn,bound]

/-- The set of exceptions to the full least-prime-factor problem has natural
density zero. The estimate holds for every large prefix, without restricting
n to an arithmetic progression. -/
theorem density_one (L : ℕ) : ∃ X0 : ℕ, ∀ X ≥ X0, L*(misses X).card ≤ X := by
  obtain ⟨K,kp,large⟩ := large_mean L
  let S := primesBelow (30*(K^2+4))
  have pr (r) (hr : r∈S) : r.Prime := (mem_filter.mp hr).2
  have cover (r) (rp:r.Prime) (hr:r ≤ K^2+1) : r∈S :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),rp⟩
  let B := exc S pr K
  let P : ℚ := period S
  let U : ℚ := units S
  have pp : 0 < P := by dsimp only [P];exact_mod_cast period_pos S pr
  have cap := residue_bound S pr K kp
  change (B.card:ℚ)*K*U ≤ P^2 at cap
  change (2:ℚ)*L ≤ K*density S at large
  rw [frac_eq S pr] at large
  have raw : (2:ℚ)*L*P ≤ K*U := by
    apply (le_div_iff₀ pp).mp
    simpa [mul_div_assoc,P,U] using large
  have rare : (2:ℚ)*L*B.card ≤ P := by
    apply (le_of_mul_le_mul_right _ pp)
    nlinarith only [mul_le_mul_of_nonneg_right raw (Nat.cast_nonneg B.card),cap]
  refine ⟨2*L*(B.card+1),?_⟩
  intro X hx
  have xx : (2:ℚ)*L*(B.card+1) ≤ X := by exact_mod_cast hx
  have count := initial_count S pr K X cover
  change ((misses X).card:ℚ) ≤ 1+B.card*((X:ℚ)/P+1) at count
  have term : (2:ℚ)*L*B.card*((X:ℚ)/P) ≤ X := by
    calc
      _ ≤ P*((X:ℚ)/P) := mul_le_mul_of_nonneg_right rare (by positivity)
      _ = _ := by field_simp
  have result : (L:ℚ)*(misses X).card ≤ X := by
    nlinarith only [mul_le_mul_of_nonneg_left count (show (0:ℚ)≤2*L by positivity),term,xx]
  exact_mod_cast result

open scoped Classical in
/-- For any positive integer multiplier, the prefix exception count times
that multiplier is eventually at most the prefix length. -/
theorem exceptions_have_density_zero (L : ℕ) : ∃ X0 : ℕ, ∀ X ≥ X0,
    L*((range X).filter (fun n => ¬∃ k ≠ 0, (n+k).minFac > k^2+1)).card ≤ X := density_one L
private theorem has_next (n : ℕ) : ∃ k : ℕ, 0 < k ∧ (n+k).Prime := by
  obtain ⟨p,lo,pp⟩ := Nat.exists_infinite_primes (n+1)
  refine ⟨p-n,by omega,?_⟩
  rwa [show n+(p-n)=p by omega]

private noncomputable def nextGap (n : ℕ) := Nat.find (has_next n)
private def room (n k : ℕ) : Prop := k^2+1 < n+k

private theorem first_prime (n : ℕ) : 0 < nextGap n ∧ (n+nextGap n).Prime := Nat.find_spec (has_next n)

private theorem first_prime_iff (n : ℕ) :
    room n (nextGap n) ↔ ∃ k : ℕ, 0 < k ∧ (n+k).Prime ∧ room n k := by
  constructor
  · intro h;exact ⟨_,(first_prime n).1,(first_prime n).2,h⟩
  · rintro ⟨k,hk,pk,poss⟩
    have le : nextGap n ≤ k := Nat.find_min' (has_next n) ⟨hk,pk⟩
    have mono : nextGap n*(nextGap n-1) ≤ k*(k-1) := Nat.mul_le_mul le (by omega)
    have eq (x : ℕ) (pos : 0 < x) : x*(x-1)+x=x^2 := by
      rw [←Nat.mul_succ,show (x-1).succ=x by omega,pow_two]
    have e1 := eq (nextGap n) (first_prime n).1
    have e2 := eq k hk
    unfold room at *;omega

private def window (n : ℕ) := Nat.log 2 (n+1)+1
private def sieveSet (n : ℕ) := primesBelow (30*((window n)^2+4))
private theorem sievePrime (n r : ℕ) (hr : r∈sieveSet n) : r.Prime := (mem_filter.mp hr).2

private noncomputable def hard (n : ℕ) : Prop :=
  ¬room n (nextGap n) ∧ countHits (sieveSet n) (sievePrime n) (window n) (pattern (sieveSet n) (sievePrime n) n)=0

private theorem easy (n : ℕ) (hn : 0 < n) (h : ¬hard n) : good n := by
  by_cases next : room n (nextGap n)
  · exact ⟨_,(first_prime n).1.ne',by rw [(first_prime n).2.minFac_eq];exact next⟩
  · apply good_of_hit n _ hn (sieveSet n) (sievePrime n) _ (fun e => h ⟨next,e⟩)
    intro r rp hr
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),rp⟩

private def shortComposite (n : ℕ) : Prop := ∃ k : ℕ, 4 ≤ k ∧ k % 2=0 ∧ k % 10≠2 ∧
  k^4 < n ∧ ¬(n+k).Prime ∧ ∀ r∈(n+k).primeFactors, k^2+1 < r

/-- A hard anchor in the designated residue class is resolved precisely by
a short composite shift with all prime divisors above the shift threshold. -/
theorem composite_iff {n : ℕ} (res : n%10=3) (hh : hard n) :
    good n ↔ shortComposite n := by
  constructor
  · rintro ⟨k,hk,win⟩
    have positive : 0 < k := Nat.pos_of_ne_zero hk
    have composite : ¬(n+k).Prime := by
      intro prime; exact hh.1 ((first_prime_iff n).mpr ⟨k,positive,prime,by simpa [room,prime.minFac_eq] using win⟩)
    have low : 2 ≤ k^2+1 := by nlinarith [show 1≤k by omega]
    have k2 : k%2=0 := by
      by_contra fail
      have dv : 2∣n+k := Nat.dvd_of_mod_eq_zero (by omega)
      have v := Nat.minFac_le_of_dvd (by decide : 2≤2) dv
      omega
    have k5 : k%10≠2 := by
      intro invalid
      have dv : 5∣n+k := Nat.dvd_of_mod_eq_zero (by omega)
      have v := Nat.minFac_le_of_dvd (by decide : 2≤5) dv
      have ge : 2≤k := by omega
      nlinarith [Nat.pow_le_pow_left ge 2]
    have sq := Nat.minFac_sq_le_self (show 0 < n+k by omega) composite
    have grow := Nat.pow_lt_pow_left win (by decide : (2:ℕ)≠0)
    have fourth : k^4 < n := by nlinarith only [sq,grow,positive,Nat.mul_le_mul_left k positive]
    exact ⟨k,by omega,k2,k5,fourth,composite,fun r hr =>
      win.trans_le (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hr).two_le (Nat.dvd_of_mem_primeFactors hr))⟩
  · rintro ⟨k,hk,_,_,_,_,all⟩
    have m : 1 < n+k := by omega
    exact ⟨k,by omega,all _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩)⟩

/-- When n+4 is a multiple of three, the first available even shift is
already obstructed. Only anchors missed by both prime and periodic screens remain. -/
def H1 : Prop := ∀ᶠ n : ℕ in Filter.atTop, n%10=3 → n%3=2 → hard n → shortComposite n
/-- The complementary residue classes retain the four-shift candidate and
are subject to the same two screens and fourth-root bound. -/
def H2 : Prop := ∀ᶠ n : ℕ in Filter.atTop, n%10=3 → n%3≠2 → hard n → shortComposite n

theorem main : H1 → H2 → OMA.R_Erdos680_erdos_680_parts_i_R1.H2 := by
  intro h1 h2
  filter_upwards [h1,h2] with n a b
  intro res
  by_cases difficult : hard n
  · apply (composite_iff res difficult).mpr
    by_cases cl : n%3=2
    · exact a res cl difficult
    · exact b res cl difficult
  · exact easy n (by omega) difficult

end OMA.R_Erdos680_erdos_680_parts_i_R1_H2_R1
