import OMAStatements.S_oeis_a350359

/-! A350359. The greedy-history and first-divisor lemmas in `facts` are from
@jh005479-sudo, PR 163762, commit 6d4db27e96a0fa752130fce37625688edf8d708a.
Sycamore proposed the sequence and the prime-order conjecture. -/
namespace SycamoreComposite
open OMA.S_oeis_a350359 Nat Finset
set_option maxHeartbeats 3500000 in
theorem greedy_facts :
    let value := fun k : ℕ => a (k+1)
    (∀ i, 0 < value i) ∧
    (Function.Injective value) ∧
    (Set.MapsTo a {n : ℕ | 1≤n} {n : ℕ | 1≤n}) ∧
    (Set.InjOn a {n : ℕ | 1≤n}) ∧
    (∀ j m, m ∈ terms j ↔ ∃ i < j+3, value i = m) ∧
    (∀ j, OMA.S_oeis_a350359.next (terms j) = value (j+3)) ∧
    (∀ p : ℕ, p.Prime → ∃ i, p ∣ value i) ∧
    (∀ j x, x ∈ terms j → ∀ q : ℕ, q.Prime → q ∣ x →
      ∀ p : ℕ, p.Prime → p < q → ∃ y ∈ terms j, p ∣ y) ∧
    (∀ j q : ℕ, q.Prime → (∀ z ∈ terms j, ¬ q ∣ z) → q ∣ value (j+3) →
      value (j+3) = (value (j+1)).minFac*q) ∧
    (∀ j q : ℕ, q.Prime → (∀ z ∈ terms j, ¬ q ∣ z) → q ∣ value (j+3) →
      value (j+5)=q ∨ (value (j+5)<q ∧ (value (j+1)).minFac ∣ value (j+5) ∧
      ∃ s : ℕ, s.Prime ∧ s ≠ (value (j+1)).minFac ∧ s ∣ value j ∧ s ∣ value (j+5))) ∧
    (∀ j, 1 < value (j+1)) := by
  let value := fun k : ℕ => a (k+1)
  change (∀ i, 0 < value i) ∧
    (Function.Injective value) ∧
    (Set.MapsTo a {n : ℕ | 1≤n} {n : ℕ | 1≤n}) ∧
    (Set.InjOn a {n : ℕ | 1≤n}) ∧
    (∀ j m, m ∈ terms j ↔ ∃ i < j+3, value i = m) ∧
    (∀ j, OMA.S_oeis_a350359.next (terms j) = value (j+3)) ∧
    (∀ p : ℕ, p.Prime → ∃ i, p ∣ value i) ∧
    (∀ j x, x ∈ terms j → ∀ q : ℕ, q.Prime → q ∣ x →
      ∀ p : ℕ, p.Prime → p < q → ∃ y ∈ terms j, p ∣ y) ∧
    (∀ j q : ℕ, q.Prime → (∀ z ∈ terms j, ¬ q ∣ z) → q ∣ value (j+3) →
      value (j+3) = (value (j+1)).minFac*q) ∧
    (∀ j q : ℕ, q.Prime → (∀ z ∈ terms j, ¬ q ∣ z) → q ∣ value (j+3) →
      value (j+5)=q ∨ (value (j+5)<q ∧ (value (j+1)).minFac ∣ value (j+5) ∧
      ∃ s : ℕ, s.Prime ∧ s ≠ (value (j+1)).minFac ∧ s ∣ value j ∧ s ∣ value (j+5))) ∧
    (∀ j, 1 < value (j+1))
  let v (n : ℕ) : ℕ := Nat.casesOn n 1 (fun i => Nat.casesOn i 2 (fun j => Nat.casesOn j 3 (fun k => OMA.S_oeis_a350359.next (terms k))))

  have reverse_history (n : ℕ) : (terms n).reverse = (List.range (n+3)).map v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (OMA.S_oeis_a350359.next (terms n)::terms n).reverse=_
      rw [List.reverse_cons,ih,show n+1+3=(n+3)+1 by omega,(List.range_succ : List.range (n+3+1)=_),List.map_append]
      rfl

  have original (n : ℕ) : a (n+1)=v n := by
    unfold a
    rw [if_neg (by omega),reverse_history,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)]
    simp

  have membership (k m : ℕ) : m∈terms k ↔ ∃i<k+3,v i=m := by
    rw [←List.mem_reverse,reverse_history,List.mem_map]
    simp only [List.mem_range]

  have length_history (k : ℕ) : (terms k).length=k+3 := by
    simpa using congrArg List.length (reverse_history k)

  have shape (j : ℕ) : ∃L,terms j=v (j+2)::v (j+1)::v j::L := by
    induction j with
    | zero => exact ⟨[],rfl⟩
    | succ j ih =>
      obtain ⟨L,h⟩ := ih
      exact ⟨v j::L,by change v (j+3)::terms j=_; rw [h]⟩

  let Legal (j k : ℕ) : Prop :=
    0<k ∧ k∉terms j ∧ (v j).Coprime k ∧ 1<Nat.gcd (v (j+1)) k ∧ (v (j+2)).Coprime k

  have step_min {j : ℕ} (ex : ∃k,Legal j k) :
      Legal j (v (j+3)) ∧ ∀k,Legal j k → v (j+3)≤k := by
    obtain ⟨L,h⟩ := shape j
    change Legal j (OMA.S_oeis_a350359.next (terms j)) ∧ ∀k,Legal j k → OMA.S_oeis_a350359.next (terms j)≤k
    have expr : OMA.S_oeis_a350359.next (terms j)=sInf {k : ℕ | Legal j k} := by
      unfold OMA.S_oeis_a350359.next
      dsimp only [Legal]
      rw [h]; rfl
    rw [expr]
    exact ⟨Nat.sInf_mem ex,fun k hk => Nat.sInf_le hk⟩

  have shares {p x y : ℕ} (pp : p.Prime) (px : p∣x) (py : p∣y) (y0 : 0<y) :
      1<Nat.gcd x y :=
    lt_of_lt_of_le pp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ y0) (Nat.dvd_gcd px py))

  have witness (j : ℕ) (pos : ∀x∈terms j,0<x) (hb : 1<v (j+1))
      (ab : (v j).Coprime (v (j+1))) (bc : (v (j+1)).Coprime (v (j+2))) :
      ∃k,Legal j k := by
    let b := v (j+1)
    let r := b.minFac
    have rp : r.Prime := Nat.minFac_prime (by change v (j+1)≠1;omega)
    have rb : r∣v (j+1) := Nat.minFac_dvd b
    let U := (terms j).sum
    obtain ⟨q,high,qp⟩ := Nat.exists_infinite_primes (U+1)
    have fresh (x : ℕ) (hx : x∈terms j) : ¬q∣x := by
      intro qx
      have := Nat.le_of_dvd (pos x hx) qx
      have := List.le_sum_of_mem hx
      omega
    have mem (i : ℕ) (hi : i<j+3) : v i∈terms j := (membership j _).mpr ⟨i,hi,rfl⟩
    let x := r*q
    have xp : 0<x := Nat.mul_pos rp.pos qp.pos
    have cand : Legal j x := by
      refine ⟨xp,fun hx => fresh _ hx (dvd_mul_left q r),?_,shares rp rb (dvd_mul_right r q) xp,?_⟩
      · exact (ab.of_dvd_right rb).mul_right (qp.coprime_iff_not_dvd.mpr (fresh _ (mem j (by omega)))).symm
      · exact (bc.symm.of_dvd_right rb).mul_right (qp.coprime_iff_not_dvd.mpr (fresh _ (mem (j+2) (by omega)))).symm
    exact ⟨x,cand⟩

  have history (j : ℕ) : (terms j).Nodup ∧ (∀x∈terms j,0<x) ∧
      1<v (j+1) ∧ 1<v (j+2) ∧ (v j).Coprime (v (j+1)) ∧ (v (j+1)).Coprime (v (j+2)) := by
    induction j with
    | zero => decide
    | succ j ih =>
      obtain ⟨nd,pos,hb,hc,ab,bc⟩ := ih
      obtain ⟨law,_⟩ := step_min (witness j pos hb ab bc)
      obtain ⟨tp,unused,_,sharesb,ct⟩ := law
      have tk : 1<v (j+3) := lt_of_lt_of_le sharesb (Nat.gcd_le_right _ tp)
      exact ⟨List.nodup_cons.mpr ⟨unused,nd⟩,fun x hx => (List.mem_cons.mp hx).elim (fun eqn => eqn ▸ tp) (pos x),hc,tk,bc,ct⟩

  have actual (j : ℕ) : Legal j (v (j+3)) ∧ ∀k,Legal j k → v (j+3)≤k := by
    obtain ⟨_,pos,hb,_,ab,bc⟩ := history j
    exact step_min (witness j pos hb ab bc)

  have positive (i : ℕ) : 0<v i :=
    (history i).2.1 _ ((membership i _).mpr ⟨i,by omega,rfl⟩)

  have distinct : Function.Injective v := by
    intro i j eqn
    let B := max i j
    have nd : (terms B).reverse.Nodup := List.nodup_reverse.mpr (history B).1
    rw [reverse_history] at nd
    have ii : i∈List.range (B+3) := List.mem_range.mpr (by have := le_max_left i j;dsimp [B];omega)
    have jj : j∈List.range (B+3) := List.mem_range.mpr (by have := le_max_right i j;dsimp [B];omega)
    exact (List.nodup_map_iff_inj_on List.nodup_range).mp nd i ii j jj eqn

  have positive_injection : Set.MapsTo a {n : ℕ | 1≤n} {n : ℕ | 1≤n} ∧
      Set.InjOn a {n : ℕ | 1≤n} := by
    constructor
    · rintro (_|i) hi
      · simp at hi
      · change 1≤a (i+1)
        rw [original]
        have := positive i
        omega
    · rintro (_|i) hi (_|j) hj h <;> simp_all [distinct.eq_iff]

  have prior_subset {i j : ℕ} (ij : i≤j) : terms i ⊆ terms j := by
    intro x hx
    obtain ⟨k,hk,vk⟩ := (membership i x).mp hx
    exact (membership j x).mpr ⟨k,by omega,vk⟩

  have local_mem (j : ℕ) (i : ℕ) (hi : i<j+3) : v i∈terms j :=
    (membership j _).mpr ⟨i,hi,rfl⟩

  have offer {j q : ℕ} (qp : q.Prime) (miss : ∀z∈terms j,¬q∣z) :
      v (j+3) ≤ (v (j+1)).minFac*q := by
    obtain ⟨_,_,hb,_,ab,bc⟩ := history j
    let r := (v (j+1)).minFac
    have rp : r.Prime := Nat.minFac_prime (by omega)
    have rb : r∣v (j+1) := Nat.minFac_dvd _
    have pos := Nat.mul_pos rp.pos qp.pos
    apply (actual j).2
    refine ⟨pos,fun hx => miss _ hx (dvd_mul_left q r),?_,shares rp rb (dvd_mul_right r q) pos,?_⟩
    · exact (ab.of_dvd_right rb).mul_right (qp.coprime_iff_not_dvd.mpr (miss _ (local_mem j j (by omega)))).symm
    · exact (bc.symm.of_dvd_right rb).mul_right (qp.coprime_iff_not_dvd.mpr (miss _ (local_mem j (j+2) (by omega)))).symm

  have first_factors {j q : ℕ} (qp : q.Prime) (miss : ∀z∈terms j,¬q∣z) (hit : q∣v (j+3)) :
      v (j+3)=(v (j+1)).minFac*q := by
    let b := v (j+1)
    let t := v (j+3)
    have bg : 1<b := (history j).2.2.1
    have share : 1<Nat.gcd b t := (actual j).1.2.2.2.1
    obtain ⟨r,rp,rb,rt⟩ := Nat.Prime.not_coprime_iff_dvd.mp (show ¬b.Coprime t by
      intro h;change Nat.gcd b t=1 at h;omega)
    have neq : r≠q := fun he => miss _ (local_mem j (j+1) (by omega)) (he ▸ rb)
    have rq : r*q∣t := ((Nat.coprime_primes rp qp).mpr neq).mul_dvd_of_dvd_of_dvd rt hit
    have lo := Nat.le_of_dvd (positive (j+3)) rq
    have rs : b.minFac≤r := Nat.minFac_le_of_dvd rp.two_le rb
    have low := (Nat.mul_le_mul_right q rs).trans lo
    exact le_antisymm (offer qp miss) low

  have prime_order (j : ℕ) : ∀x∈terms j,∀p : ℕ,p.Prime → p∣x →
      ∀r : ℕ,r.Prime → r<p → ∃y∈terms j,r∣y := by
    induction j with
    | zero =>
      intro x hx p pp px r rp less
      have xm : x∈([3,2,1]:List ℕ) := hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at xm
      have small : x≤3 := by rcases xm with rfl|rfl|rfl <;> decide
      have pos := (history 0).2.1 x hx
      have cap := (Nat.le_of_dvd pos px).trans small
      have := rp.two_le
      have eqn : r=2 := by omega
      exact ⟨2,by decide,eqn ▸ dvd_rfl⟩
    | succ j ih =>
      intro x hx p pp px r rp less
      change x∈v (j+3)::terms j at hx
      by_contra! no
      have absent (z : ℕ) (hz : z∈terms j) : ¬r∣z := no z (List.mem_cons_of_mem _ hz)
      have newp (z : ℕ) (hz : z∈terms j) : ¬p∣z := by
        intro pz
        obtain ⟨w,hw,rw⟩ := ih z hz p pp pz r rp less
        exact absent w hw rw
      rcases List.mem_cons.mp hx with rfl|hx
      · have eqn := first_factors pp newp px
        have cap := offer rp absent
        have bg := (history j).2.2.1
        have pos := (Nat.minFac_prime (by omega : v (j+1)≠1)).pos
        have lt := Nat.mul_lt_mul_of_pos_left less pos
        omega
      · exact newp _ hx px

  have bounds_when_missing {j p : ℕ} (pp : p.Prime) (miss : ∀z∈terms j,¬p∣z) :
      ∀ x∈terms j, x≤(p-1)*p := by
    induction j with
    | zero =>
      intro x hx
      have xm : x∈([3,2,1]:List ℕ) := hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at xm
      have three : 3≤p := by
        have := pp.two_le
        have n2 := miss 2 (show 2∈terms 0 by decide)
        by_contra! small
        have eqn : p=2 := by omega
        exact n2 (eqn ▸ dvd_rfl)
      have edge := Nat.mul_le_mul (by omega : 2≤p-1) three
      rcases xm with rfl|rfl|rfl <;> omega
    | succ j ih =>
      have earlier : ∀z∈terms j,¬p∣z := fun z hz => miss z (List.mem_cons_of_mem _ hz)
      intro x hx
      change x∈v (j+3)::terms j at hx
      rcases List.mem_cons.mp hx with rfl|prev
      · let b := v (j+1)
        let r := b.minFac
        have bg : 1<b := (history j).2.2.1
        have rp : r.Prime := Nat.minFac_prime (by omega)
        have rb : r∣b := Nat.minFac_dvd _
        have bm := local_mem j (j+1) (by omega)
        have small : r<p := by
          by_contra! high
          rcases high.eq_or_lt with eq|lt
          · exact earlier _ bm (eq ▸ rb)
          · obtain ⟨z,hz,pz⟩ := prime_order j b bm r rp rb p pp lt
            exact earlier z hz pz
        exact (offer pp earlier).trans (Nat.mul_le_mul_right p (by change r≤p-1;omega))
      · exact ih earlier _ prev

  have missing_length {j p : ℕ} (pp : p.Prime) (missing : ∀x∈terms j,¬p∣x) :
      j+3≤(p-1)^2 := by
    let N := (p-1)*p
    have size := bounds_when_missing pp missing
    have cover : (terms j).toFinset ⊆ (Ioc 0 N).filter (fun x => ¬p∣x) := by
      intro x hx
      have xt := List.mem_toFinset.mp hx
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(history j).2.1 x xt,size x xt⟩,missing x xt⟩
    have ct := card_le_card cover
    rw [List.toFinset_card_of_nodup (history j).1,length_history] at ct
    have total := Finset.card_filter_add_card_filter_not (s:=Ioc 0 N) (fun x => p∣x)
    rw [Nat.Ioc_filter_dvd_card_eq_div,Nat.card_Ioc,Nat.sub_zero] at total
    have div : N/p=p-1 := Nat.mul_div_cancel _ pp.pos
    rw [div] at total
    have e : p-1+1=p := by have := pp.pos;omega
    have num : N=(p-1)^2+(p-1) := by change (p-1)*p=_;nth_rw 2 [←e];ring
    omega

  have prime_by_square {p : ℕ} (pp : p.Prime) : ∃i≤(p-1)^2,p∣v i := by
    by_cases two : p=2
    · exact ⟨1,by simp [two],by simp [two,v]⟩
    let B := (p-1)^2
    have large : 2≤ B := by
      have p3 : 3≤ p := by have := pp.two_le;omega
      have t : 2≤ p-1 := by omega
      have pow := Nat.pow_le_pow_left t 2
      dsimp [B];omega
    classical
    by_contra! none
    have abs : ∀x∈terms (B-2),¬p∣x := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := (membership (B-2) x).mp hx
      exact none i (by change i≤ B;omega)
    have bad := missing_length pp abs
    change B-2+3≤ B at bad
    omega

  have two_after {j q : ℕ} (qp : q.Prime) (fresh : ∀x∈terms j,¬q∣x) (hit : q∣v (j+3)) :
      v (j+5)=q ∨ (v (j+5)< q ∧ (v (j+1)).minFac∣v (j+5) ∧
        ∃s : ℕ,s.Prime ∧ s≠(v (j+1)).minFac ∧ s∣v j ∧ s∣v (j+5)) := by
    let r := (v (j+1)).minFac
    have rb : r∣v (j+1) := Nat.minFac_dvd _
    obtain ⟨_,_,hb,_,ab,_⟩ := history j
    have rp : r.Prime := Nat.minFac_prime (by omega)
    have eqn : v (j+3)=r*q := first_factors qp fresh hit
    obtain ⟨_,_,_,_,ct,tu⟩ := history (j+2)
    have ctq := ct.of_dvd_right hit
    have utq := tu.symm.of_dvd_right hit
    have no : q∉terms (j+2) := by
      change q∉v (j+4)::v (j+3)::terms j
      intro seen
      simp only [List.mem_cons] at seen
      rcases seen with u|t|prev
      · exact (qp.coprime_iff_not_dvd.mp utq.symm) (u ▸ dvd_rfl)
      · have big := Nat.mul_lt_mul_of_pos_right rp.one_lt qp.pos
        rw [one_mul] at big;omega
      · exact fresh q prev dvd_rfl
    have cap := (actual (j+2)).2 q ⟨qp.pos,no,ctq,shares qp hit dvd_rfl qp.pos,utq⟩
    by_cases iss : v (j+5)=q
    · exact Or.inl iss
    have small : v (j+5)< q := by change v (j+5)≤ q at cap;omega
    let x := v (j+5)
    have xpos : 0< x := positive (j+5)
    have notq : ¬q∣x := fun d => (not_le_of_gt small) (Nat.le_of_dvd xpos d)
    have law := (actual (j+2)).1
    have gs : 1< Nat.gcd (v (j+3)) x := law.2.2.2.1
    have nc : ¬(v (j+3)).Coprime x := by intro h;change Nat.gcd (v (j+3)) x=1 at h;omega
    obtain ⟨s,sp,st,sx⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
    rw [eqn] at st
    have rx : r∣x := by
      rcases sp.dvd_mul.mp st with sr|sq
      · exact ((rp.eq_one_or_self_of_dvd s sr).resolve_left sp.ne_one) ▸ sx
      · exact False.elim (notq (((qp.eq_one_or_self_of_dvd s sq).resolve_left sp.ne_one) ▸ sx))
    have xa : ¬(v j).Coprime x := by
      intro ax
      have newx : x∉terms j := fun hx => law.2.1 (prior_subset (by omega : j≤ j+2) hx)
      have bound := (actual j).2 x ⟨xpos,newx,ax,shares rp rb rx xpos,law.2.2.1⟩
      have leq := Nat.le_mul_of_pos_left q rp.pos
      change x< q at small;omega
    obtain ⟨s,sp,sa,sx⟩ := Nat.Prime.not_coprime_iff_dvd.mp xa
    have nr : s≠r := by
      intro eq
      exact (rp.coprime_iff_not_dvd.mp (ab.of_dvd_right rb).symm) (eq ▸ sa)
    exact Or.inr ⟨small,rx,s,sp,nr,sa,sx⟩


  have rep (i : ℕ) : value i = v i := original i
  refine ⟨?_, ?_, positive_injection.1, positive_injection.2, ?_, ?_, ?_, prime_order, ?_, ?_, ?_⟩
  · simpa only [rep] using positive
  · intro i j h
    exact @distinct i j (by simpa only [rep] using h)
  · simpa only [rep] using membership
  · intro j
    rw [rep]
  · intro p hp
    obtain ⟨i, _, hit⟩ := prime_by_square hp
    exact ⟨i, by simpa only [rep] using hit⟩
  · simp only [rep]
    exact fun _ _ h f d => first_factors h f d
  · simp only [rep]
    exact fun _ _ h f d => two_after h f d
  · intro j
    rw [rep]
    exact (history j).2.2.1
theorem next_as_value (j : ℕ) : OMA.S_oeis_a350359.next (terms j) = a (j+4) :=
  greedy_facts.2.2.2.2.2.1 j
end SycamoreComposite

namespace OMA.R_oeis_a350359_R2
open OMA.S_oeis_a350359 SycamoreComposite Nat

/-- The six prime values through 13 occur, with smaller primes at all earlier prime positions. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≤ 13 → ∃ j : ℕ, 1 ≤ j ∧ a j = p ∧
    ∀ i : ℕ, 1 ≤ i → i < j → (a i).Prime → a i < p

/-- At the first introduction of a prime q > 13, every smaller composite is already a value. -/
def H2 : Prop := ∀ j q : ℕ, q.Prime → 13 < q → (∀ z ∈ terms j, ¬ q ∣ z) →
    q ∣ OMA.S_oeis_a350359.next (terms j) →
    ∀ x : ℕ, 1 < x → ¬ x.Prime → x < q → x ∈ terms j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350359.main := by
  intro small frontier
  let value := fun k : ℕ => a (k+1)
  have g : (∀ i, 0 < value i) ∧
    (Function.Injective value) ∧
    (Set.MapsTo a {n : ℕ | 1≤n} {n : ℕ | 1≤n}) ∧
    (Set.InjOn a {n : ℕ | 1≤n}) ∧
    (∀ j m, m ∈ terms j ↔ ∃ i < j+3, value i = m) ∧
    (∀ j, OMA.S_oeis_a350359.next (terms j) = value (j+3)) ∧
    (∀ p : ℕ, p.Prime → ∃ i, p ∣ value i) ∧
    (∀ j x, x ∈ terms j → ∀ q : ℕ, q.Prime → q ∣ x →
      ∀ p : ℕ, p.Prime → p < q → ∃ y ∈ terms j, p ∣ y) ∧
    (∀ j q : ℕ, q.Prime → (∀ z ∈ terms j, ¬ q ∣ z) → q ∣ value (j+3) →
      value (j+3) = (value (j+1)).minFac*q) ∧
    (∀ j q : ℕ, q.Prime → (∀ z ∈ terms j, ¬ q ∣ z) → q ∣ value (j+3) →
      value (j+5)=q ∨ (value (j+5)<q ∧ (value (j+1)).minFac ∣ value (j+5) ∧
      ∃ s : ℕ, s.Prime ∧ s ≠ (value (j+1)).minFac ∧ s ∣ value j ∧ s ∣ value (j+5))) ∧
    (∀ j, 1 < value (j+1)) := greedy_facts
  obtain ⟨f_positive, f_injective, f_maps, f_injOn, f_member, f_next_eq, f_hits, f_ordered, f_first, f_later, f_middle⟩ := g
  let firstAt (q : ℕ) (hq : q.Prime) : ℕ := Nat.find (f_hits q hq)
  have introduction {q : ℕ} (hq : q.Prime) (large : 13 < q) :
      ∃ j, firstAt q hq = j+3 ∧ (∀ z ∈ terms j, ¬ q ∣ z) ∧ q ∣ value (j+3) := by
    let n := firstAt q hq
    have hit : q ∣ value n := Nat.find_spec (f_hits q hq)
    have bound : 3 ≤ n := by
      by_contra! early
      have mem := (f_member 0 _).mpr ⟨n, by omega, rfl⟩
      change value n ∈ ([3,2,1] : List ℕ) at mem
      have small : value n ≤ 3 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        omega
      have := Nat.le_of_dvd (f_positive n) hit
      omega
    let j := n-3
    have hn : n=j+3 := by dsimp [j]; omega
    refine ⟨j, hn, ?_, hn ▸ hit⟩
    intro z hz hdiv
    obtain ⟨i, hi, rfl⟩ := (f_member j z).mp hz
    have least : n ≤ i := Nat.find_min' (f_hits q hq) hdiv
    omega

  -- A late emission would require a previously unused smaller composite.
  have synchronized (h : H2) {q : ℕ} (hq : q.Prime) (large : 13 < q) :
      value (firstAt q hq + 2) = q := by
    obtain ⟨j, atFirst, fresh, hit⟩ := introduction hq large
    rw [atFirst]
    rcases f_later j q hq fresh hit with done | ⟨ltq, rx, s, sp, ne, _, sx⟩
    · exact done
    have rp := Nat.minFac_prime (by have := f_middle j; omega : value (j+1) ≠ 1)
    have xbig := (Nat.le_of_dvd (f_positive (j+5)) rx)
    have composite : ¬ (value (j+5)).Prime := by
      intro xp
      have rEq := (xp.eq_one_or_self_of_dvd _ rx).resolve_left rp.ne_one
      have sEq := (xp.eq_one_or_self_of_dvd _ sx).resolve_left sp.ne_one
      exact ne (sEq.trans rEq.symm)
    have earlier := h j q hq large fresh (by rwa [f_next_eq]) _
      (lt_of_lt_of_le rp.one_lt xbig) composite ltq
    obtain ⟨i, hi, eq⟩ := (f_member j _).mp earlier
    have ij := @f_injective i (j+5) eq
    omega

  have first_strict {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
      (large : 13 < q) : firstAt p hp < firstAt q hq := by
    obtain ⟨j, atFirst, fresh, hit⟩ := introduction hq large
    have visited := (f_member (j+1) _).mpr ⟨j+3, by omega, rfl⟩
    obtain ⟨y, hy, py⟩ := f_ordered (j+1) _ visited q hq hit p hp pq
    obtain ⟨i, hi, rfl⟩ := (f_member (j+1) y).mp hy
    have least : firstAt p hp ≤ i := Nat.find_min' (f_hits p hp) py
    by_cases eq : i=j+3
    · subst i
      rw [f_first j q hq fresh hit] at py
      have pr := (hp.dvd_mul.mp py).resolve_right
        (fun d => (Nat.ne_of_lt pq) ((hq.eq_one_or_self_of_dvd _ d).resolve_left hp.ne_one))
      have pb := dvd_trans pr (Nat.minFac_dvd (value (j+1)))
      have small : firstAt p hp ≤ j+1 := Nat.find_min' (f_hits p hp) pb
      omega
    · omega

  refine ⟨⟨f_maps, f_injOn, ?_⟩, ?_⟩
  · intro x hx
    change 1 ≤ x at hx
    by_cases one : x=1
    · exact ⟨1, by decide, by subst x; rfl⟩
    by_cases prime : x.Prime
    · by_cases initial : x ≤ 13
      · obtain ⟨j, hj, found, _⟩ := small x prime initial
        exact ⟨j,hj,found⟩
      · exact ⟨firstAt x prime+3, by change 1 ≤ _; omega, synchronized frontier prime (by omega)⟩
    · obtain ⟨q, lower, hq⟩ := Nat.exists_infinite_primes (max x 13 + 1)
      have xq : x < q := by have := le_max_left x 13; omega
      have large : 13 < q := by have := le_max_right x 13; omega
      obtain ⟨j, _, fresh, hit⟩ := introduction hq large
      have mem := frontier j q hq large fresh (by rwa [f_next_eq]) x (by omega) prime xq
      obtain ⟨i, _, eq⟩ := (f_member j x).mp mem
      exact ⟨i+1, by change 1 ≤ _; omega, eq⟩
  · intro i j hi hij pi pj
    by_cases low : a j ≤ 13
    · obtain ⟨k, hk, eq, before⟩ := small _ pj low
      have same : k=j := f_injOn hk (by change 1 ≤ j; omega) eq
      subst k
      exact before i hi hij pi
    · by_contra! wrong
      have diff : a j ≠ a i := fun eq => (by have := f_injOn (show 1≤j by omega) hi eq; omega)
      have ji : a j < a i := lt_of_le_of_ne wrong diff
      have fj := synchronized frontier pj (by omega)
      have fi := synchronized frontier pi (by omega)
      have ej : firstAt (a j) pj + 3 = j := f_injOn (show 1 ≤ firstAt (a j) pj + 3 by omega) (show 1 ≤ j by omega) fj
      have ei : firstAt (a i) pi + 3 = i := f_injOn (show 1 ≤ firstAt (a i) pi + 3 by omega) hi fi
      have ord := first_strict pj pi ji (by omega)
      omega

end OMA.R_oeis_a350359_R2
