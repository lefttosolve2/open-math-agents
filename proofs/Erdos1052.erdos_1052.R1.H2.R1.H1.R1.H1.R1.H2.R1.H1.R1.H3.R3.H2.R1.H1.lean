import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1

/-! The finite abundance estimates refine the terminal-path bound of @VestigeClub in #52757. The finite sieve for the first two residual primes follows the observation of @GodParticle72774 on this step. The three exclusion trees are specific to this quotient. -/

namespace Even37Cert
namespace E5RemainderLeaves
open Finset

def abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
def cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

def smallMersenne : Finset ℕ := {3,7,31,127,8191,131071,524287}
def roots (K : Finset ℕ) : Finset ℕ := K.filter (fun q => ∀ p∈K,¬q∣p+1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem small_mersenne {p e : ℕ} (h : p.Prime) (eq : p+1=2^e)
    (small : p<2^31-1) : p∈smallMersenne := by
  have bound : e≤30 := by
    by_contra! large
    have w : (2:ℕ)^31≤2^e := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have pform : p=2^e-1 := by omega
  rw [pform] at h ⊢
  have cases : ∀i:Fin 31, let n:ℕ:=2^i.val-1
      n∈smallMersenne ∨ n≤1 ∨ ∃d∈({3,7,23,31,47,127,233}:Finset ℕ),1<d ∧ d<n ∧ d∣n := by
    decide +kernel
  rcases cases ⟨e,by omega⟩ with member|tiny|⟨d,_,lo,hi,dvd⟩
  · exact member
  · have hn : 1<2^e-1 := h.one_lt
    change 2^e-1≤1 at tiny
    omega
  · change d<2^e-1 at hi
    rcases (Nat.dvd_prime h).mp dvd with l|r <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cap_anti {p q : ℕ} (hp : 2≤p) (h : p≤q) : cap q≤cap p := by
  have a : (2:ℚ)≤p := by exact_mod_cast hp
  have b : (p:ℚ)≤q := by exact_mod_cast h
  apply (div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) (by linarith : 0<(p:ℚ)-1)).2
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem one_cap {p : ℕ} (h : 2≤p) : 1≤cap p := by
  have a : (2:ℚ)≤p := by exact_mod_cast h
  apply (one_le_div (by linarith : 0<(p:ℚ)-1)).2
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem base_product {Q K : Finset ℕ} (sub : K⊆Q) (valid : ∀p∈Q,0<p)
    {p : ℕ} (mem : p∈Q) (outside : p∉K) :
    abundance K*(((p:ℚ)+1)/p) ≤ abundance Q := by
  have inclusion : insert p K⊆Q := insert_subset_iff.mpr ⟨mem,sub⟩
  have good (q : ℕ) (hq : q∈Q) : 1≤((q:ℚ)+1)/q := by
    apply (one_le_div (show (0:ℚ)<q by exact_mod_cast valid q hq)).2
    linarith
  have h := prod_le_prod_of_subset_of_one_le (f:=fun q:ℕ => ((q:ℚ)+1)/q) inclusion
    (fun _ hm => zero_le_one.trans (good _ (inclusion hm))) (fun _ hm _ => good _ hm)
  rw [prod_insert outside, mul_comm] at h
  exact h

private def trivialFactor (n : ℕ) : Bool :=
  ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]:List ℕ).any
    (fun d => decide (1<d ∧ d<n ∧ d∣n))

private theorem trivialFactor_composite {n : ℕ} (hit : trivialFactor n=true) : ¬n.Prime := by
  intro pr
  obtain ⟨d,_,yes⟩ := List.any_eq_true.mp hit
  obtain ⟨lo,hi,dvd⟩ := of_decide_eq_true yes
  rcases (Nat.dvd_prime pr).mp dvd with one|full <;> omega

private def seekParent (c : ℕ) : ℕ → ℕ → ℕ
  | 0,k => (2*k)*c-1
  | t+1,k => if trivialFactor ((2*k)*c-1) then seekParent c t (k+1) else (2*k)*c-1

private theorem seekParent_min (c fuel k : ℕ) : (2*k)*c-1 ≤ seekParent c fuel k := by
  induction fuel generalizing k with
  | zero => exact le_rfl
  | succ f ih =>
    simp only [seekParent]
    split
    · have t : (2*k)*c≤(2*(k+1))*c := Nat.mul_le_mul_right c (by omega)
      exact (Nat.sub_le_sub_right t 1).trans (ih (k+1))
    · exact le_rfl

private theorem seekParent_le (c fuel j : ℕ) (pr : ((2*j)*c-1).Prime) (k : ℕ) (le : k≤j) :
    seekParent c fuel k≤(2*j)*c-1 := by
  induction fuel generalizing k with
  | zero => exact Nat.sub_le_sub_right (Nat.mul_le_mul_right c (by omega)) 1
  | succ f ih =>
    simp only [seekParent]
    split
    next hit =>
      have ne : k≠j := fun e => trivialFactor_composite (e ▸ hit) pr
      exact ih (k+1) (by omega)
    next => exact Nat.sub_le_sub_right (Nat.mul_le_mul_right c (by omega)) 1

def nextCap (p : ℕ) : ℚ := (1+1/(p:ℚ))*cap (seekParent p 32 1)

private theorem seek_big (p : ℕ) (pos : 2≤p) : 2*p ≤ seekParent p 32 1+1 := by
  have bound := seekParent_min p 32 1
  simp only [Nat.mul_one] at bound
  omega

private theorem nextCap_bound {p : ℕ} (pos : 2≤p) :
    1+1/(p:ℚ)≤nextCap p ∧ nextCap p≤cap p := by
  have size := seek_big p pos
  have w : 0≤1+1/(p:ℚ) := by positivity
  refine ⟨?_,?_⟩
  · calc 1+1/(p:ℚ) = (1+1/(p:ℚ))*1 := by ring
         _ ≤ nextCap p := mul_le_mul_of_nonneg_left (one_cap (by omega)) w
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_step pos size

private theorem nextCap_pos {p : ℕ} (pos : 2≤p) : 0≤nextCap p := by
  exact le_trans (by positivity) (nextCap_bound pos).1

private theorem nextCap_step {p c : ℕ} (pr : p.Prime) (p2 : p≠2) (cr : c.Prime) (c2 : c≠2)
    (dvd : c∣p+1) : (1+1/(c:ℚ))*nextCap p ≤ nextCap c := by
  have even : 2∣p+1 := by
    rcases pr.eq_two_or_odd with eq|odd
    · exact (p2 eq).elim
    · omega
  have cp : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two cr).mpr (Ne.symm c2)
  obtain ⟨j,form⟩ := cp.mul_dvd_of_dvd_of_dvd even dvd
  have pos : 1≤j := by
    by_contra! nope
    have zero:j=0 := by omega
    simp [zero] at form
  have eq : (2*j)*c-1=p := by
    have f : (2*j)*c=(2*c)*j := by ring
    omega
  have s := seekParent_le c 32 j (eq.symm ▸ pr) 1 pos
  rw [eq] at s
  have lo := seek_big c cr.two_le
  have b : nextCap p≤cap (seekParent c 32 1) :=
    (nextCap_bound pr.two_le).2.trans (cap_anti (by have := cr.two_le; omega) s)
  exact mul_le_mul_of_nonneg_left b (by positivity)

end E5RemainderLeaves

namespace E5RemainderLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime tail_bound)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem multi_remainder {Q K : Finset ℕ} (sub : K⊆Q)
    (valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀ q∈Q,∀ p∈Q,∀ x∈Q,q∣p+1 → q∣x+1 → p=x) :
    ∃ H M : Finset ℕ, H⊆Q\K ∧ M⊆Q\K ∧
      (∀ p∈H,(∃ q∈insert 3 K,q∣p+1) ∧ ∀ q,q.Prime → q≠2 → q∣p+1 → q∈insert 3 K) ∧
      (∀ p∈M,∃ e : ℕ,p+1=2^e) ∧
      (∀ p∈H,∀ r∈H,∀ q∈K,q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈H,∀ q∈K,q∣p+1 → ∀ r∈K,¬q∣r+1) ∧
      abundance Q ≤ abundance K*((∏p∈H,nextCap p)*(∏p∈M,cap p)) := by
  classical
  let R := Q\K
  let N := insert 3 K
  obtain ⟨g,hg⟩ := exists_child N
  let L := R.filter (fun p => g p∉R)
  let F := fun p : ℕ => ∃ q∈insert 3 K,q∣p+1
  let H := L.filter F
  let M := L.filter (fun p => ¬F p)
  have hL : L⊆R := filter_subset _ _
  have hH : H⊆R := (filter_subset _ _).trans hL
  have hM : M⊆R := (filter_subset _ _).trans hL
  have rQ : R⊆Q := sdiff_subset
  have path : (∏p∈R,(1+1/(p:ℚ)))≤∏p∈L,nextCap p := by
    apply path_bound g nextCap R.card R rfl
    · intro p hp; exact (valid p (rQ hp)).1.pos
    · intro p hp hc
      have hh := two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1
      have := (valid _ (rQ hc)).1.two_le
      omega
    · intro p hp x hx hc eq
      exact unique _ (rQ hc) p (rQ hp) x (rQ hx) (hg p).1 (eq ▸ (hg x).1)
    · intro p hp; exact (nextCap_bound (valid p (rQ hp)).1.two_le).1
    · intro p hp hc
      exact nextCap_step (valid p (rQ hp)).1 (valid p (rQ hp)).2.1
        (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1 (hg p).1
  have support (p : ℕ) (hp : p∈L) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (hd : q∣p+1) : q∈insert 3 K := by
    obtain ⟨hpR, hout⟩ := mem_filter.mp hp
    have he : g p=1 := by
      by_contra hn
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 hn
      have sep : g p≠3 ∧ g p∉K := by simpa [N] using gn
      exact hout (mem_sdiff.mpr ⟨closed p (rQ hpR) _ gp g2 sep.1 (hg p).1,sep.2⟩)
    exact (hg p).2.1 he q pr q2 hd
  have hr (p : ℕ) (hp : p∈M) : ∃ e : ℕ,p+1=2^e := by
    obtain ⟨pl,no⟩:=mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c pr c2 d
    exact no ⟨c,support p pl c pr c2 d,d⟩
  refine ⟨H,M,hH,hM,?_,hr,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,support p (mem_filter.mp hp).1⟩
  · intro p hp r hr q hq dp dr
    exact unique q (sub hq) p (rQ (hH hp)) r (rQ (hH hr)) dp dr
  · intro p hp q hq hd r hkr d
    have eq := unique q (sub hq) p (rQ (hH hp)) r (sub hkr) hd d
    exact (mem_sdiff.mp (hH hp)).2 (eq ▸ hkr)
  · have ident : abundance R=∏p∈R,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      have nz : (p:ℚ)≠0 := by exact_mod_cast (valid p (rQ hp)).1.ne_zero
      field_simp
    have split : (∏p∈H,nextCap p)*(∏p∈M,nextCap p)=∏p∈L,nextCap p :=
      prod_filter_mul_prod_filter_not _ _ _
    have larger : (∏p∈M,nextCap p)≤∏p∈M,cap p := prod_le_prod
      (fun p hp => nextCap_pos (valid p (rQ (hM hp))).1.two_le)
      (fun p hp => (nextCap_bound (valid p (rQ (hM hp))).1.two_le).2)
    have mult : abundance R*abundance K=abundance Q := prod_sdiff sub
    rw [←mult,mul_comm (abundance R),ident]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p hp => by positivity)
    rw [←split] at path
    exact path.trans (mul_le_mul_of_nonneg_left larger (prod_nonneg
      (fun p hp => nextCap_pos (valid p (rQ (hH hp))).1.two_le)))


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem multi_powers {p : ℕ} (pr : p.Prime) (ne : p≠2)
    (simplicity : ∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) :
    let W := ((p+1).primeFactors.erase 2).erase 3
    p+1=2^(p+1).factorization 2*3^(p+1).factorization 3*(∏q∈W,q) := by
  classical
  have pos : p+1≠0 := by omega
  have even : 2∣p+1 := by rcases pr.eq_two_or_odd with h|h; exact False.elim (ne h); omega
  let S := (p+1).primeFactors.erase 2
  let W := S.erase 3
  let f (q : ℕ) := q^(p+1).factorization q
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,pos⟩
  have all := Nat.prod_factorization_pow_eq_self pos
  rw [Finsupp.prod,Nat.support_factorization] at all
  have two := mul_prod_erase (p+1).primeFactors f h2
  change f 2*(∏q∈S,f q)=∏q∈(p+1).primeFactors,q^(p+1).factorization q at two
  rw [all] at two
  have three : f 3*(∏q∈W,f q)=∏q∈S,f q := by
    by_cases h3 : 3∈S
    · exact mul_prod_erase S f h3
    · have z : (p+1).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (fun d =>
        h3 (mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d,pos⟩⟩))
      simp [f,W,erase_eq_of_notMem h3,z]
  have ww : (∏q∈W,f q)=∏q∈W,q := by
    apply prod_congr rfl
    intro q hq
    obtain ⟨q3,hS⟩ := mem_erase.mp hq
    obtain ⟨q2,hf⟩ := mem_erase.mp hS
    have qp := Nat.prime_of_mem_primeFactors hf
    have d := Nat.dvd_of_mem_primeFactors hf
    have lo := qp.factorization_pos_of_dvd pos d
    have hi : ¬2≤(p+1).factorization q := fun h => simplicity q qp q2 q3 d ((qp.pow_dvd_iff_le_factorization pos).2 h)
    have eq : (p+1).factorization q=1 := by omega
    simp [f,eq]
  rw [←three,ww] at two
  change p+1=f 2*f 3*(∏q∈W,q)
  simpa [mul_assoc] using two.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem multi_upper {Q K D J : Finset ℕ} {hi : ℚ} {t g : ℕ} (f : ℕ→ℕ)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (budget : (∑p∈Q\K,(p+1).factorization 3)≤t)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀x∈Q,q∣p+1 → q∣x+1 → p=x)
    (square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1)
    (high : abundance Q≤hi) (Jpos : ∀p∈J,2≤p)
    (sizes : ∀k∈roots K,2≤f k ∧ f k≤2^34) (gsize : 2≤g ∧ g≤2^34)
    (mers : ∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ hi<abundance K*(((p:ℚ)+1)/p))
    (cert : ∀W∈(roots K).powerset,∀c : Fin (t+1),∀e : Fin 36,
      let p:=2^e.val*3^c.val*(∏q∈W,q)-1
      (if wn : W.Nonempty then f (W.min' wn) else g)≤p ∨ (W=∅ ∧ c.val=0) ∨
      p∈K ∨ p∈D ∨ hi<abundance K*(((p:ℚ)+1)/p) ∨ ¬p.Prime ∨ nextCap p≤cap (if wn : W.Nonempty then f (W.min' wn) else g)) :
    abundance Q≤abundance K*(((∏q∈roots K,cap (f q))*cap g^t)*
      ((∏p∈J,cap p)*(2147483648/2147483644))) := by
  classical
  obtain ⟨H,M,subH,subM,support,mp,uniq,unused,estimate⟩ := multi_remainder sub valid closed unique
  have vpos (p : ℕ) (hp : p∈Q) := (valid p hp).1.pos
  have ok (p : ℕ) (hp : p∈Q\K) : p∉K ∧ p∉D ∧ abundance K*(((p:ℚ)+1)/p)≤hi := by
    obtain ⟨hq,hk⟩ := mem_sdiff.mp hp
    exact ⟨hk,fun h => disjoint_left.mp ban hq h,(base_product sub vpos hq hk).trans high⟩
  have lempr (p : ℕ) (hp : p∈H) : p.Prime := (valid p (mem_sdiff.mp (subH hp)).1).1
  let W (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3
  let v (p : ℕ) := (p+1).factorization 3
  have ws (p : ℕ) (hp : p∈H) : W p⊆roots K := by
    intro q hq
    obtain ⟨q3,h2⟩ := mem_erase.mp hq
    obtain ⟨q2,hf⟩ := mem_erase.mp h2
    have d := Nat.dvd_of_mem_primeFactors hf
    have hk := (mem_insert.mp ((support p hp).2 q (Nat.prime_of_mem_primeFactors hf) q2 d)).resolve_left q3
    exact mem_filter.mpr ⟨hk,unused p hp q hk d⟩
  have mixed (p : ℕ) (hp : p∈H) : (W p).Nonempty ∨ 0<v p := by
    obtain ⟨q,hq,div⟩ := (support p hp).1
    rcases mem_insert.mp hq with rfl|hk
    · exact Or.inr (Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) div)
    · have e := valid q (sub hk)
      exact Or.inl ⟨q,mem_erase.mpr ⟨e.2.2,mem_erase.mpr ⟨e.2.1,Nat.mem_primeFactors.mpr ⟨e.1,div,by omega⟩⟩⟩⟩
  have minimum (p : ℕ) (hp : p∈H) :
      nextCap p≤cap (if wn : (W p).Nonempty then f ((W p).min' wn) else g) := by
    let b := if wn : (W p).Nonempty then f ((W p).min' wn) else g
    have bs : b≤2^34 := by
      dsimp only [b]; split
      next wn => exact (sizes _ (ws p hp ((W p).min'_mem wn))).2
      next => exact gsize.2
    have rem := subH hp
    have pq := (mem_sdiff.mp rem).1
    have vp := valid p pq
    have cv : v p≤t := (single_le_sum (f:=v) (fun x _ => Nat.zero_le _) rem).trans budget
    have form := multi_powers vp.1 vp.2.1 (square p pq)
    change p+1=2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q) at form
    have posW : 0<∏q∈W p,q := prod_pos (fun q hq =>
      (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hq))).pos)
    have hpower : 2^(p+1).factorization 2≤p+1 := by
      calc _ ≤ 2^(p+1).factorization 2*3^(v p) := Nat.le_mul_of_pos_right _ (by positivity : (0:ℕ)<3^(v p))
           _ ≤ 2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q) := Nat.le_mul_of_pos_right _ posW
           _ = _ := form.symm
    change nextCap p≤cap b
    have bpos : 2≤b := by
      dsimp only [b]; split
      next wn => exact (sizes _ (ws p hp ((W p).min'_mem wn))).1
      next => exact gsize.1
    by_cases le : b≤p
    · exact (nextCap_bound vp.1.two_le).2.trans (cap_anti bpos le)
    have small : p<b := by omega
    have eBound : (p+1).factorization 2<36 := by
      by_contra! hh
      have h := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hh
      omega
    have h := cert (W p) (mem_powerset.mpr (ws p hp)) ⟨v p,by omega⟩ ⟨_,eBound⟩
    change b≤2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q)-1 ∨ _ at h
    have eq : 2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q)-1=p := by omega
    simp only [eq] at h
    rcases h with z|z|z|z|z|z|z
    · omega
    · exfalso
      have non := mixed p hp
      obtain ⟨noW,zero⟩ := z
      change v p=0 at zero
      exact non.elim (fun w => w.ne_empty noW) (fun vv => by omega)
    · exact ((ok p rem).1 z).elim
    · exact ((ok p rem).2.1 z).elim
    · exact ((not_lt_of_ge (ok p rem).2.2) z).elim
    · exact (z vp.1).elim
    · exact z
  let O := H.filter (fun p => (W p).Nonempty)
  let Vt := H.filter (fun p => ¬(W p).Nonempty)
  have sO : O⊆H := filter_subset _ _
  have sT : Vt⊆H := filter_subset _ _
  have rg (p : ℕ) (hp : p∈O) :
      ∃q∈roots K,q∣p+1 ∧ nextCap p≤cap (f q) := by
    have wn := (mem_filter.mp hp).2
    have mem := (W p).min'_mem wn
    have lim := minimum p (sO hp)
    rw [dif_pos wn] at lim
    exact ⟨_,ws p (sO hp) mem,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase mem)),lim⟩
  choose! code lab dvd thresh using rg
  have inj : Set.InjOn code ↑O := by
    intro x hx y hy eq
    exact uniq x (sO hx) y (sO hy) (code x) (mem_filter.mp (lab x hx)).1 (dvd x hx) (eq ▸ dvd y hy)
  have image_mem : O.image code⊆roots K := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact lab q hq
  have aOrd : (∏p∈O,nextCap p)≤∏q∈roots K,cap (f q) := by
    calc _ ≤ ∏p∈O,cap (f (code p)) := prod_le_prod
          (fun p hp => nextCap_pos (lempr p (sO hp)).two_le)
          (fun p hp => thresh p hp)
         _ = ∏q∈O.image code,cap (f q) := (prod_image (f:=fun q : ℕ => cap (f q)) inj).symm
         _ ≤ _ := prod_le_prod_of_subset_of_one_le image_mem
           (fun _ h => zero_le_one.trans (one_cap (sizes _ (image_mem h)).1))
           (fun _ h _ => one_cap (sizes _ h).1)
  have vt : Vt⊆Q\K := sT.trans subH
  have aT : (∏p∈Vt,nextCap p)≤cap g^t := by
    have card : Vt.card≤t := by
      calc _ = ∑_∈Vt,(1:ℕ) := by simp
           _ ≤ ∑p∈Vt,v p := sum_le_sum (fun p hp => (mixed p (sT hp)).resolve_left (mem_filter.mp hp).2)
           _ ≤ ∑p∈Q\K,v p := sum_le_sum_of_subset_of_nonneg vt (fun _ _ _ => Nat.zero_le _)
           _ ≤ _ := budget
    calc _ ≤ ∏_∈Vt,cap g := prod_le_prod
           (fun p hp => nextCap_pos (lempr p (sT hp)).two_le)
           (fun p hp => by simpa only [dif_neg (mem_filter.mp hp).2] using minimum p (sT hp))
         _ = cap g^Vt.card := by simp
         _ ≤ _ := pow_le_pow_right₀ (one_cap gsize.1) card
  have op : 0≤∏q∈roots K,cap (f q) := prod_nonneg (fun _ h => zero_le_one.trans (one_cap (sizes _ h).1))
  have tp : 0≤∏p∈Vt,nextCap p := prod_nonneg (fun p h => nextCap_pos (lempr p (sT h)).two_le)
  have hpBound := mul_le_mul aOrd aT tp op
  have st : (∏p∈O,nextCap p)*(∏p∈Vt,nextCap p)=∏p∈H,nextCap p := prod_filter_mul_prod_filter_not _ _ _
  rw [st] at hpBound
  let U := M.filter (fun p => p<2^31-1)
  let V := M.filter (fun p => ¬p<2^31-1)
  have sm : U⊆J := by
    intro p hp
    obtain ⟨hm,lt⟩:=mem_filter.mp hp
    obtain ⟨e,eq⟩:=mp p hm
    have h:=mers p (small_mersenne (valid p (mem_sdiff.mp (subM hm)).1).1 eq lt)
    have rest:=ok p (subM hm)
    exact ((h.resolve_left rest.1).resolve_left rest.2.1).resolve_right (not_lt_of_ge rest.2.2)
  have hU := prod_le_prod_of_subset_of_one_le (f:=cap) sm
    (fun _ hx => zero_le_one.trans (one_cap (Jpos _ (sm hx)))) (fun _ hx _ => one_cap (Jpos _ hx))
  have hV := tail_bound V.card V (2^31-1) rfl (by decide)
    (fun p hp => by have := (mem_filter.mp hp).2; omega)
    (fun p hp q hq lt => by
      obtain ⟨e,he⟩:=mp p (mem_filter.mp hp).1
      obtain ⟨d,hd⟩:=mp q (mem_filter.mp hq).1
      have ed : e<d := by
        by_contra! h
        have pr := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) h
        omega
      have fit := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show e+1≤d by omega)
      rw [pow_succ] at fit
      omega)
  have tiny : (∏p∈V,cap p)≤(2147483648/2147483644:ℚ) := by
    exact hV.trans (by norm_num)
  have msplit : (∏p∈U,cap p)*(∏p∈V,cap p)=∏p∈M,cap p := prod_filter_mul_prod_filter_not _ _ _
  have mpos : 0≤∏p∈V,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM (mem_filter.mp hp).1)).1).1.two_le))
  have jp : 0≤∏p∈J,cap p := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (Jpos p hp)))
  have mB := mul_le_mul hU tiny mpos jp
  rw [msplit] at mB
  have zeroM : 0≤∏p∈M,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM hp)).1).1.two_le))
  have zeroRoots : 0≤(∏q∈roots K,cap (f q))*cap g^t := mul_nonneg op (pow_nonneg (zero_le_one.trans (one_cap gsize.1)) _)
  exact estimate.trans (mul_le_mul_of_nonneg_left (mul_le_mul hpBound mB zeroM zeroRoots)
    (prod_nonneg fun p hp => by positivity))

end E5RemainderLeaves

namespace E11BalancedNumeric
open Finset E5RemainderLeaves

def lowerAt (target : ℚ) : ℚ := target-1/(2:ℚ)^50
def upperAt (target : ℚ) : ℚ := target+1/(2:ℚ)^50
abbrev low := lowerAt (81/64)
abbrev high := upperAt (81/64)

structure ComponentInputs (target : ℚ) (Q : Finset ℕ) (v : ℕ) : Prop where
  valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3
  cost : (∑p∈Q,(p+1).factorization 3)≤v
  closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q
  unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r
  square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1
  lower : lowerAt target≤abundance Q
  upper : abundance Q≤upperAt target

/-- A finite lower bound for the known 3-adic charge. The total budget is six. -/
private def priorCharge (p : ℕ) : ℕ :=
  if 3^6∣p+1 then 6 else if 3^5∣p+1 then 5 else if 3^4∣p+1 then 4 else
  if 3^3∣p+1 then 3 else if 3^2∣p+1 then 2 else if 3∣p+1 then 1 else 0

private theorem priorCharge_le (p : ℕ) : priorCharge p≤(p+1).factorization 3 := by
  apply (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
  unfold priorCharge
  split_ifs <;> simp_all only [pow_zero,pow_one,one_dvd]

abbrev Inputs (Q : Finset ℕ) (v : ℕ) := ComponentInputs (81/64) Q v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem low_node_full {target : ℚ} {Q K D : Finset ℕ} {v : ℕ} (h : ComponentInputs target Q v)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (J R factors : Finset ℕ) (t g z : ℕ) (f : ℕ→ℕ)
    (root : roots K=R)
    (cost : (∑p∈K,priorCharge p)+t=v)
    (jpos : ∀p∈J,2≤p) (sz : ∀q∈R,2≤f q ∧ f q≤2^34) (gs : 2≤g ∧ g≤2^34)
    (ms : ∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ (upperAt target)<abundance K*(((p:ℚ)+1)/p))
    (zp : 0<z) (cut : (upperAt target)<abundance K*(((z:ℚ)+1)/z))
    (cert : ∀W∈R.powerset,∀c : Fin (t+1),∀e : Fin 36,
      let p:=2^e.val*3^c.val*(∏q∈W,q)-1
      (if wn : W.Nonempty then f (W.min' wn) else g)≤p ∨ (W=∅ ∧ c.val=0) ∨
      p∈K ∨ p∈D ∨ (0<p ∧ p≤z) ∨ (∃d∈factors,1<d ∧ d<p ∧ d∣p) ∨ nextCap p≤cap (if wn : W.Nonempty then f (W.min' wn) else g))
    (gap : abundance K*(((∏q∈R,cap (f q))*cap g^t)*((∏p∈J,cap p)*(2147483648/2147483644)))<(lowerAt target)) :
    False := by
  have budget : (∑p∈Q\K,(p+1).factorization 3)≤t := by
    have dif : (∑p∈Q\K,(p+1).factorization 3)+(∑p∈K,(p+1).factorization 3)=∑p∈Q,(p+1).factorization 3 :=
      sum_sdiff sub
    have total := h.cost
    have charged : (∑p∈K,priorCharge p) ≤ ∑p∈K,(p+1).factorization 3 :=
      sum_le_sum (fun p _ => priorCharge_le p)
    omega
  have s : ∀q∈roots K,2≤f q ∧ f q≤2^34 := root ▸ sz
  have ready := E5RemainderLeaves.multi_upper (K:=K) (D:=D) (J:=J) (hi:=(upperAt target)) (t:=t) (g:=g)
    f sub ban h.valid budget h.closed h.unique h.square h.upper jpos s gs ms (by
      rw [root]
      intro W hw c e
      let p := 2^e.val*3^c.val*(∏q∈W,q)-1
      rcases cert W hw c e with a|a|a|a|a|⟨d,_,above,below,dvd⟩|a
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cut.trans_le ?_)))))
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun x _ => by positivity))
        have hz : (0:ℚ)<z := by exact_mod_cast zp
        have hp : (0:ℚ)<p := by exact_mod_cast a.1
        apply (div_le_div_iff₀ hz hp).2
        have q : (p:ℚ)≤z := by exact_mod_cast a.2
        change ((z:ℚ)+1)*p≤((p:ℚ)+1)*z
        nlinarith only [q]
      · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
        left
        intro hp
        rcases (Nat.dvd_prime hp).mp dvd with d1|de <;> omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr a))))))
  rw [root] at ready
  exact (not_lt_of_ge h.lower) (ready.trans_lt gap)


/-- Enumerate just those subsets whose product is at most the search bound. -/
private def boundedSubsets (bound : ℕ) : List ℕ → List (Finset ℕ)
  | [] => [∅]
  | p::rest =>
      let subs := boundedSubsets bound rest
      subs ++ (subs.map (insert p)).filter (fun W => decide ((∏q∈W,q)≤bound))

private theorem bounded_complete (bound : ℕ) (xs : List ℕ)
    (pos : ∀p∈xs, 0<p) (W : Finset ℕ) (sub : W⊆xs.toFinset)
    (under : (∏q∈W,q)≤bound) : W∈boundedSubsets bound xs := by
  induction xs generalizing W with
  | nil =>
    have eq : W=∅ := by simpa using sub
    simp [eq,boundedSubsets]
  | cons x xs ih =>
    have pos' (p : ℕ) (hp : p∈xs) := pos p (List.mem_cons_of_mem x hp)
    by_cases here : x∈W
    · let U := W.erase x
      have hu : U⊆xs.toFinset := by
        intro p hp
        obtain ⟨hne,hw⟩ := mem_erase.mp hp
        have e := sub hw
        simpa [List.toFinset_cons,hne] using e
      have hp : 0<∏p∈W,p := prod_pos (fun p h => pos p (by simpa using sub h))
      have less : (∏p∈U,p)≤∏p∈W,p := Nat.le_of_dvd hp
        (prod_dvd_prod_of_subset U W id (erase_subset x W))
      have member := ih pos' U hu (less.trans under)
      rw [boundedSubsets,List.mem_append]
      right
      apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨U,member,?_⟩,by simpa using under⟩
      exact insert_erase here
    · have hu : W⊆xs.toFinset := by
        intro p hp
        have hne : p≠x := fun e => here (e ▸ hp)
        have e := sub hp
        simpa [List.toFinset_cons,hne] using e
      exact List.mem_append_left _ (ih pos' W hu under)

structure BoundRow where
  known : Finset ℕ
  absent : Finset ℕ
  terminals : Finset ℕ
  parents : Finset ℕ
  divisors : Finset ℕ
  budget : ℕ
  remaining : ℕ
  outsideBound : ℕ
  cutoff : ℕ
  exponentCount : ℕ
  parentBound : ℕ → ℕ
  parentList : List ℕ

/- The known odd part already scales every candidate. Only exponents up to the
first power of two that passes the particular parent threshold need testing. -/
def BoundRow.validAt (row : BoundRow) (target : ℚ) : Prop :=
  let K := row.known
  let D := row.absent
  let J := row.terminals
  let R := row.parents
  let factors := row.divisors
  let t := row.remaining
  let g := row.outsideBound
  let z := row.cutoff
  let f := row.parentBound
  roots K=R ∧
  (∑p∈K,priorCharge p)+t=row.budget ∧
  (∀p∈J,2≤p) ∧ (∀q∈R,2≤f q ∧ f q≤2^34) ∧ (2≤g ∧ g≤2^34) ∧
  (∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ upperAt target<abundance K*(((p:ℚ)+1)/p)) ∧
  0<z ∧ upperAt target<abundance K*(((z:ℚ)+1)/z) ∧
  row.parentList.toFinset=R ∧ (g≤2^row.exponentCount ∧ ∀q∈R, f q≤2^row.exponentCount) ∧ (∀W∈boundedSubsets (2^row.exponentCount) row.parentList,∀c : Fin (t+1),
    let scale := 3^c.val*(∏q∈W,q)
    let limit := if wn : W.Nonempty then f (W.min' wn) else g
    let endExp := min row.exponentCount ((limit/scale).log2+1)
    limit<scale ∨ limit<2^endExp*scale ∧
      ∀e : Fin endExp, let p:=2^e.val*scale-1
        limit≤p ∨ (W=∅ ∧ c.val=0) ∨ p∈K ∨ p∈D ∨
        (0<p ∧ p≤z) ∨ (∃d∈factors,1<d ∧ d<p ∧ d∣p) ∨ nextCap p≤cap limit) ∧
  abundance K*(((∏q∈R,cap (f q))*cap g^t)*((∏p∈J,cap p)*(2147483648/2147483644)))<lowerAt target

instance (row : BoundRow) (target : ℚ) : Decidable (row.validAt target) := by
  unfold BoundRow.validAt
  dsimp only
  infer_instance

abbrev BoundRow.valid (row : BoundRow) : Prop := row.validAt (81/64)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclude_at (row : BoundRow) {Q : Finset ℕ} {target : ℚ}
    (h : ComponentInputs target Q row.budget) (inc : row.known⊆Q)
    (ban : Disjoint Q row.absent) (ok : row.validAt target) : False := by
  obtain ⟨r,c,j,s,g,m,z,b,parentEq,boundSize,verified,gap⟩ := ok
  apply low_node_full h inc ban row.terminals row.parents row.divisors
    row.remaining row.outsideBound row.cutoff row.parentBound r c j s g m z b ?_ gap
  intro W hw c e
  let scale := 3^c.val*(∏q∈W,q)
  let limit := if wn : W.Nonempty then row.parentBound (W.min' wn) else row.outsideBound
  let endExp := min row.exponentCount ((limit/scale).log2+1)
  let maximum := 2^row.exponentCount
  have wsub : W⊆row.parents := mem_powerset.mp hw
  have lim : limit ≤ maximum := by
    dsimp only [limit,maximum]
    split
    next wn => exact boundSize.2 _ (wsub (W.min'_mem wn))
    next => exact boundSize.1
  have scaled : (∏q∈W,q) ≤ scale := Nat.le_mul_of_pos_left _ (by positivity : 0<(3:ℕ)^c.val)
  have powered : scale≤2^e.val*scale := Nat.le_mul_of_pos_left _ (by positivity)
  simp only [Nat.mul_assoc]
  by_cases admissible : (∏q∈W,q) ≤ maximum
  · have pr (p : ℕ) (hp : p∈row.parentList) : 0<p := by
      have hR : p∈row.parents := parentEq ▸ List.mem_toFinset.mpr hp
      rw [←r] at hR
      exact (h.valid p (inc (mem_filter.mp hR).1)).1.pos
    have belongs : W⊆row.parentList.toFinset := parentEq.symm ▸ wsub
    have filtered := bounded_complete maximum row.parentList pr W belongs admissible
    have localCover := verified W filtered c
    change limit<scale ∨ limit<2^endExp*scale ∧ _ at localCover
    rcases localCover with early|deeper
    · left
      change limit≤2^e.val*scale-1
      omega
    by_cases inside : e.val<endExp
    · exact deeper.2 ⟨e.val,inside⟩
    · left
      have grow : (2:ℕ)^endExp*scale≤2^e.val*scale :=
        Nat.mul_le_mul_right scale (Nat.pow_le_pow_right (by decide) (by omega))
      have lt : limit<2^e.val*scale := lt_of_lt_of_le deeper.1 grow
      change limit≤2^e.val*scale-1
      omega
  · left
    change limit≤2^e.val*scale-1
    omega

theorem exclude_row (row : BoundRow) {Q : Finset ℕ} (h : Inputs Q row.budget)
    (inc : row.known⊆Q) (ban : Disjoint Q row.absent) (ok : row.valid) : False :=
  exclude_at row h inc ban ok

end E11BalancedNumeric
namespace E11EvenEight
open Finset E5RemainderLeaves E11BalancedNumeric

set_option maxRecDepth 10000 in
set_option maxHeartbeats 500000 in
theorem profile {a : ℕ} {R : Finset ℕ} (large : 262≤a)
    (shape : ∀p∈R,p.Prime ∧ p≠2 ∧ p∉insert 3 ({7,17,67,83,331,661,257,43,11}:Finset ℕ))
    (spent : ∀p∈R,¬257∣p+1)
    (E : (2^a+1)*2^18*(∏p∈R,(p+1)) = 2^(a+1)*(3^6*257)*(∏p∈R,p))
    (budget : (∑p∈R,(p+1).factorization 3)≤6)
    (forest : ∀ {m K K' : ℕ} {N P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
      (∀c : ℕ,c.Prime → c∣K → c∈N) →
      (2^m+1)*K'*(∏p∈P,(p+1))=2^(m+1)*K*(∏p∈P,p) →
      (∀c : ℕ,c.Prime → c≠2 → c∉N → ∀p∈P,c∣p+1 → c∈P) ∧
      (∀c : ℕ,c.Prime → c≠2 → c∉N → ∀p∈P,∀r∈P,c∣p+1 → c∣r+1 → p=r) ∧
      (∀c : ℕ,c.Prime → c≠2 → c∉N → ∀p∈P,¬c*c∣p+1)) :
    ComponentInputs (3^6*257/2^17) R 6 := by
  classical
  have valid (p : ℕ) (hp : p∈R) : p.Prime ∧ p≠2 ∧ p≠3 := by
    obtain ⟨pr,two,out⟩ := shape p hp
    exact ⟨pr,two,fun e => out (e ▸ by simp)⟩
  have kernel (p : ℕ) (pr : p.Prime) (hd : p∣3^6*257) : p∈({3,257}:Finset ℕ) := by
    rcases pr.dvd_mul.mp hd with h|h
    · have eq := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow h)
      simp [eq]
    · have eq := (Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp h
      simp [eq]
  have away {q p : ℕ} (q3 : q≠3) (hp : p∈R) (hd : q∣p+1) : q∉({3,257}:Finset ℕ) := by
    have q257 : q≠257 := fun e => spent p hp (e ▸ hd)
    simp [q3,q257]
  obtain ⟨down,uniq,sq⟩ := forest (fun p hp => ⟨(shape p hp).1,(shape p hp).2.1⟩) kernel E
  have denPos : (0:ℚ)<((∏p∈R,p : ℕ):ℚ) := by
    exact_mod_cast (Finset.prod_pos (fun p hp => (valid p hp).1.pos))
  have asRat : abundance R = ((∏p∈R,(p+1) : ℕ):ℚ) / ((∏p∈R,p : ℕ):ℚ) := by
    simp [abundance, Finset.prod_div_distrib, Nat.cast_prod]
  have qE : ((2:ℚ)^a+1)*2^18*((∏p∈R,(p+1) : ℕ):ℚ) =
      (2:ℚ)^(a+1)*(3^6*257)*((∏p∈R,p : ℕ):ℚ) := by exact_mod_cast E
  rw [pow_succ (2:ℚ) a] at qE
  have identity : abundance R*((2:ℚ)^a+1) = (3^6*257/2^17)*(2:ℚ)^a := by
    rw [asRat]
    field_simp [ne_of_gt denPos]
    nlinarith only [qE]
  have size : (2:ℚ)^51≤2^a := pow_le_pow_right₀ (by norm_num) (by omega)
  have pos : 0<(2:ℚ)^a+1 := by positivity
  have hi : abundance R≤(3^6*257/2^17:ℚ) := by
    apply (le_of_mul_le_mul_right _ pos : _)
    nlinarith only [identity]
  refine ⟨valid,budget,?_,?_,?_,?_,?_⟩
  · intro p hp q pr q2 q3 hd
    exact down q pr q2 (away q3 hp hd) p hp hd
  · intro q hq p hp r hr dp dr
    exact uniq q (valid q hq).1 (valid q hq).2.1 (away (valid q hq).2.2 hp dp) p hp r hr dp dr
  · intro p hp q pr q2 q3 dp
    simpa only [pow_two] using sq q pr q2 (away q3 hp dp) p hp
  · unfold lowerAt
    apply (le_of_mul_le_mul_right _ pos : _)
    nlinarith only [identity,size]
  · unfold upperAt
    linarith only [hi]

end E11EvenEight

namespace Even37First
open Finset E5RemainderLeaves E11BalancedNumeric

private def collection1 : Finset ℕ := ({2,5} : Finset ℕ)
private def collection2 : Finset ℕ := ({2,3,5} : Finset ℕ)
private def collection3 : Finset ℕ := ({5,19,37} : Finset ℕ)
private def collection4 : Finset ℕ := ({2,3,5,11} : Finset ℕ)
private def collection5 : Finset ℕ := insert 47 collection3
private def collection6 : Finset ℕ := insert 53 collection3
private def collection7 : Finset ℕ := insert 71 collection3
private def collection8 : Finset ℕ := ({127,8191,131071,524287} : Finset ℕ)
private def collection9 : Finset ℕ := insert 53 collection5
private def collection10 : Finset ℕ := insert 71 collection5
private def collection11 : Finset ℕ := insert 107 collection5
private def collection12 : Finset ℕ := insert 71 collection6
private def collection13 : Finset ℕ := ({3,7,11,17,23,31,43,67,83,257,331,661} : Finset ℕ)
private def collection14 : Finset ℕ := insert 47 collection13
private def collection15 : Finset ℕ := insert 53 collection13
private def collection16 : Finset ℕ := insert 53 collection14
private def collection17 : Finset ℕ := insert 71 collection14
private def collection18 : Finset ℕ := insert 71 collection15
private def collection19 : Finset ℕ := insert 71 collection16
private def collection20 : Finset ℕ := insert 107 collection18

private def row14 : BoundRow :=
  ⟨collection3, collection19, collection8, ({37} : Finset ℕ), collection1, 6, 5, 154, 9, 8, (fun q : ℕ => if q=37 then 128 else 2), [37]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row14_valid : row14.validAt (3^6*257/2^17) := by decide +kernel

private theorem n14 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection3⊆Q)
    (ban : Disjoint Q collection19) : False :=
  exclude_at row14 h inc ban row14_valid

private def row13 : BoundRow :=
  ⟨collection7, collection16, collection8, ({37,71} : Finset ℕ), collection2, 6, 3, 156, 11, 8, (fun q : ℕ => if q=37 then 128 else if q=71 then 156 else 2), [37,71]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row13_valid : row13.validAt (3^6*257/2^17) := by decide +kernel

private theorem n13 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection7⊆Q)
    (ban : Disjoint Q collection16) : False :=
  exclude_at row13 h inc ban row13_valid

private theorem n12 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection3⊆Q)
    (ban : Disjoint Q collection16) : False := by
  by_cases isMember : 71∈Q
  · apply n13 h ?_ ban
    rw [show collection7=insert 71 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n14 h inc
    rw [show collection19=insert 71 collection16 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row11 : BoundRow :=
  ⟨collection6, collection17, collection8, ({37,53} : Finset ℕ), collection1, 6, 2, 129, 12, 8, (fun q : ℕ => if q=37 then 128 else if q=53 then 129 else 2), [37,53]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row11_valid : row11.validAt (3^6*257/2^17) := by decide +kernel

private theorem n11 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection6⊆Q)
    (ban : Disjoint Q collection17) : False :=
  exclude_at row11 h inc ban row11_valid

private def row10 : BoundRow :=
  ⟨collection12, collection14, collection8, ({37,53,71} : Finset ℕ), ({2} : Finset ℕ), 6, 0, 2, 15, 7, (fun q : ℕ => if q=37 then 125 else if q=53 then 125 else if q=71 then 125 else 2), [37,53,71]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row10_valid : row10.validAt (3^6*257/2^17) := by decide +kernel

private theorem n10 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection12⊆Q)
    (ban : Disjoint Q collection14) : False :=
  exclude_at row10 h inc ban row10_valid

private theorem n9 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection6⊆Q)
    (ban : Disjoint Q collection14) : False := by
  by_cases isMember : 71∈Q
  · apply n10 h ?_ ban
    rw [show collection12=insert 71 collection6 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n11 h inc
    rw [show collection17=insert 71 collection14 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n8 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection3⊆Q)
    (ban : Disjoint Q collection14) : False := by
  by_cases isMember : 53∈Q
  · apply n9 h ?_ ban
    rw [show collection6=insert 53 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n12 h inc
    rw [show collection16=insert 53 collection14 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row7 : BoundRow :=
  ⟨collection5, collection20, collection8, ({37,47} : Finset ℕ), ({2,3,5,7,11} : Finset ℕ), 6, 4, 226, 12, 8, (fun q : ℕ => if q=37 then 128 else if q=47 then 226 else 2), [37,47]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row7_valid : row7.validAt (3^6*257/2^17) := by decide +kernel

private theorem n7 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection5⊆Q)
    (ban : Disjoint Q collection20) : False :=
  exclude_at row7 h inc ban row7_valid

private def row6 : BoundRow :=
  ⟨collection11, collection18, collection8, ({37,47,107} : Finset ℕ), collection2, 6, 1, 172, 14, 8, (fun q : ℕ => if q=37 then 128 else if q=47 then 172 else if q=107 then 172 else 2), [37,47,107]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row6_valid : row6.validAt (3^6*257/2^17) := by decide +kernel

private theorem n6 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection11⊆Q)
    (ban : Disjoint Q collection18) : False :=
  exclude_at row6 h inc ban row6_valid

private theorem n5 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection5⊆Q)
    (ban : Disjoint Q collection18) : False := by
  by_cases isMember : 107∈Q
  · apply n6 h ?_ ban
    rw [show collection11=insert 107 collection5 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n7 h inc
    rw [show collection20=insert 107 collection18 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row4 : BoundRow :=
  ⟨collection10, collection15, collection8, ({37,47,71} : Finset ℕ), collection4, 6, 2, 265, 15, 9, (fun q : ℕ => if q=37 then 128 else if q=47 then 265 else if q=71 then 265 else 2), [37,47,71]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row4_valid : row4.validAt (3^6*257/2^17) := by decide +kernel

private theorem n4 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection10⊆Q)
    (ban : Disjoint Q collection15) : False :=
  exclude_at row4 h inc ban row4_valid

private theorem n3 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection5⊆Q)
    (ban : Disjoint Q collection15) : False := by
  by_cases isMember : 71∈Q
  · apply n4 h ?_ ban
    rw [show collection10=insert 71 collection5 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n5 h inc
    rw [show collection18=insert 71 collection15 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row2 : BoundRow :=
  ⟨collection9, collection13, collection8, ({37,47,53} : Finset ℕ), collection4, 6, 1, 249, 16, 8, (fun q : ℕ => if q=37 then 128 else if q=47 then 249 else if q=53 then 211 else 2), [37,47,53]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row2_valid : row2.validAt (3^6*257/2^17) := by decide +kernel

private theorem n2 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection9⊆Q)
    (ban : Disjoint Q collection13) : False :=
  exclude_at row2 h inc ban row2_valid

private theorem n1 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection5⊆Q)
    (ban : Disjoint Q collection13) : False := by
  by_cases isMember : 53∈Q
  · apply n2 h ?_ ban
    rw [show collection9=insert 53 collection5 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n3 h inc
    rw [show collection15=insert 53 collection13 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n0 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection3⊆Q)
    (ban : Disjoint Q collection13) : False := by
  by_cases isMember : 47∈Q
  · apply n1 h ?_ ban
    rw [show collection5=insert 47 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n8 h inc
    rw [show collection14=insert 47 collection13 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

theorem exclusion {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6)
    (inc : ({5,19,37} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,7,11,17,23,31,43,67,83,257,331,661} : Finset ℕ)) : False :=
  n0 h (by rw [show collection3=({5,19,37} : Finset ℕ) by decide]; exact inc) (by rw [show collection13=({3,7,11,17,23,31,43,67,83,257,331,661} : Finset ℕ) by decide]; exact ban)

end Even37First

namespace Even37Second
open Finset E5RemainderLeaves E11BalancedNumeric

private def collection1 : Finset ℕ := ({131071,524287} : Finset ℕ)
private def collection2 : Finset ℕ := ({8191,131071,524287} : Finset ℕ)
private def collection3 : Finset ℕ := ({2,3,5,7} : Finset ℕ)
private def collection4 : Finset ℕ := ({2,3,5,11} : Finset ℕ)
private def collection5 : Finset ℕ := ({3,5,7,11} : Finset ℕ)
private def collection6 : Finset ℕ := ({5,19,23,37} : Finset ℕ)
private def collection7 : Finset ℕ := ({127,8191,131071,524287} : Finset ℕ)
private def collection8 : Finset ℕ := ({2,3,5,7,11} : Finset ℕ)
private def collection9 : Finset ℕ := insert 53 collection6
private def collection10 : Finset ℕ := insert 71 collection6
private def collection11 : Finset ℕ := insert 73 collection6
private def collection12 : Finset ℕ := insert 107 collection6
private def collection13 : Finset ℕ := ({2,3,5,7,11,13} : Finset ℕ)
private def collection14 : Finset ℕ := ({2,3,5,7,11,17} : Finset ℕ)
private def collection15 : Finset ℕ := ({2,3,5,7,11,19} : Finset ℕ)
private def collection16 : Finset ℕ := insert 73 collection9
private def collection17 : Finset ℕ := insert 127 collection9
private def collection18 : Finset ℕ := insert 73 collection10
private def collection19 : Finset ℕ := insert 127 collection10
private def collection20 : Finset ℕ := insert 107 collection11
private def collection21 : Finset ℕ := insert 127 collection11
private def collection22 : Finset ℕ := insert 127 collection16
private def collection23 : Finset ℕ := insert 137 collection16
private def collection24 : Finset ℕ := insert 137 collection17
private def collection25 : Finset ℕ := insert 127 collection18
private def collection26 : Finset ℕ := insert 137 collection18
private def collection27 : Finset ℕ := insert 127 collection20
private def collection28 : Finset ℕ := insert 137 collection21
private def collection29 : Finset ℕ := insert 137 collection22
private def collection30 : Finset ℕ := insert 191 collection22
private def collection31 : Finset ℕ := insert 211 collection22
private def collection32 : Finset ℕ := insert 317 collection22
private def collection33 : Finset ℕ := insert 137 collection25
private def collection34 : Finset ℕ := insert 191 collection25
private def collection35 : Finset ℕ := insert 367 collection25
private def collection36 : Finset ℕ := insert 211 collection29
private def collection37 : Finset ℕ := insert 211 collection30
private def collection38 : Finset ℕ := insert 367 collection31
private def collection39 : Finset ℕ := insert 191 collection33
private def collection40 : Finset ℕ := insert 283 collection33
private def collection41 : Finset ℕ := insert 283 collection34
private def collection42 : Finset ℕ := insert 547 collection36
private def collection43 : Finset ℕ := insert 367 collection37
private def collection44 : Finset ℕ := insert 383 collection38
private def collection45 : Finset ℕ := insert 283 collection39
private def collection46 : Finset ℕ := insert 383 collection40
private def collection47 : Finset ℕ := insert 383 collection41
private def collection48 : Finset ℕ := insert 733 collection43
private def collection49 : Finset ℕ := insert 421 collection44
private def collection50 : Finset ℕ := insert 547 collection45
private def collection51 : Finset ℕ := ({3,7,11,17,31,43,47,67,83,257,331,661} : Finset ℕ)
private def collection52 : Finset ℕ := insert 8191 collection48
private def collection53 : Finset ℕ := insert 733 collection49
private def collection54 : Finset ℕ := insert 9343 collection49
private def collection55 : Finset ℕ := insert 1093 collection50
private def collection56 : Finset ℕ := insert 53 collection51
private def collection57 : Finset ℕ := insert 73 collection51
private def collection58 : Finset ℕ := insert 127 collection51
private def collection59 : Finset ℕ := insert 137 collection51
private def collection60 : Finset ℕ := insert 211 collection51
private def collection61 : Finset ℕ := insert 547 collection51
private def collection62 : Finset ℕ := insert 9343 collection52
private def collection63 : Finset ℕ := insert 16381 collection52
private def collection64 : Finset ℕ := insert 18541 collection52
private def collection65 : Finset ℕ := insert 8191 collection55
private def collection66 : Finset ℕ := insert 71 collection56
private def collection67 : Finset ℕ := insert 73 collection56
private def collection68 : Finset ℕ := insert 127 collection56
private def collection69 : Finset ℕ := insert 137 collection56
private def collection70 : Finset ℕ := insert 191 collection56
private def collection71 : Finset ℕ := insert 283 collection56
private def collection72 : Finset ℕ := insert 547 collection56
private def collection73 : Finset ℕ := insert 1093 collection56
private def collection74 : Finset ℕ := insert 8191 collection56
private def collection75 : Finset ℕ := insert 16381 collection56
private def collection76 : Finset ℕ := insert 71881 collection56
private def collection77 : Finset ℕ := insert 131071 collection56
private def collection78 : Finset ℕ := insert 524287 collection56
private def collection79 : Finset ℕ := insert 4194271 collection56
private def collection80 : Finset ℕ := insert 16777183 collection56
private def collection81 : Finset ℕ := insert 33548287 collection56
private def collection82 : Finset ℕ := insert 33554167 collection56
private def collection83 : Finset ℕ := insert 127 collection57
private def collection84 : Finset ℕ := insert 137 collection57
private def collection85 : Finset ℕ := insert 137 collection58
private def collection86 : Finset ℕ := insert 191 collection59
private def collection87 : Finset ℕ := insert 211 collection59
private def collection88 : Finset ℕ := insert 367 collection59
private def collection89 : Finset ℕ := insert 733 collection59
private def collection90 : Finset ℕ := insert 8191 collection59
private def collection91 : Finset ℕ := insert 9343 collection59
private def collection92 : Finset ℕ := insert 53593 collection63
private def collection93 : Finset ℕ := insert 16381 collection65
private def collection94 : Finset ℕ := insert 18541 collection65
private def collection95 : Finset ℕ := insert 73 collection66
private def collection96 : Finset ℕ := insert 107 collection66
private def collection97 : Finset ℕ := insert 127 collection66
private def collection98 : Finset ℕ := insert 127 collection67
private def collection99 : Finset ℕ := insert 137 collection68
private def collection100 : Finset ℕ := insert 191 collection69
private def collection101 : Finset ℕ := insert 283 collection69
private def collection102 : Finset ℕ := insert 383 collection69
private def collection103 : Finset ℕ := insert 283 collection70
private def collection104 : Finset ℕ := insert 383 collection70
private def collection105 : Finset ℕ := insert 18541 collection75
private def collection106 : Finset ℕ := insert 131071 collection75
private def collection107 : Finset ℕ := insert 74167 collection76
private def collection108 : Finset ℕ := insert 131071 collection76
private def collection109 : Finset ℕ := insert 524287 collection76
private def collection110 : Finset ℕ := insert 2474551 collection76
private def collection111 : Finset ℕ := insert 4194271 collection76
private def collection112 : Finset ℕ := insert 16777183 collection76
private def collection113 : Finset ℕ := insert 33548287 collection76
private def collection114 : Finset ℕ := insert 33554167 collection76
private def collection115 : Finset ℕ := insert 56663587 collection76
private def collection116 : Finset ℕ := insert 113327173 collection76
private def collection117 : Finset ℕ := insert 149503 collection77
private def collection118 : Finset ℕ := insert 524287 collection77
private def collection119 : Finset ℕ := insert 1048573 collection77
private def collection120 : Finset ℕ := insert 33548287 collection80
private def collection121 : Finset ℕ := insert 33554167 collection80
private def collection122 : Finset ℕ := insert 36803071 collection80
private def collection123 : Finset ℕ := insert 33554167 collection81
private def collection124 : Finset ℕ := insert 36803071 collection81
private def collection125 : Finset ℕ := insert 36803071 collection82
private def collection126 : Finset ℕ := insert 211 collection86
private def collection127 : Finset ℕ := insert 367 collection86
private def collection128 : Finset ℕ := insert 383 collection86
private def collection129 : Finset ℕ := insert 421 collection86
private def collection130 : Finset ℕ := insert 733 collection86
private def collection131 : Finset ℕ := insert 16381 collection91
private def collection132 : Finset ℕ := insert 53593 collection91
private def collection133 : Finset ℕ := insert 71881 collection93
private def collection134 : Finset ℕ := insert 74167 collection93
private def collection135 : Finset ℕ := insert 131071 collection93
private def collection136 : Finset ℕ := insert 216211 collection93
private def collection137 : Finset ℕ := insert 131071 collection94
private def collection138 : Finset ℕ := insert 107 collection95
private def collection139 : Finset ℕ := insert 127 collection96
private def collection140 : Finset ℕ := insert 137 collection96
private def collection141 : Finset ℕ := insert 367 collection100
private def collection142 : Finset ℕ := insert 131071 collection107
private def collection143 : Finset ℕ := insert 149503 collection107
private def collection144 : Finset ℕ := insert 216211 collection107
private def collection145 : Finset ℕ := insert 524287 collection107
private def collection146 : Finset ℕ := insert 216211 collection108
private def collection147 : Finset ℕ := insert 579583 collection109
private def collection148 : Finset ℕ := insert 317 collection126
private def collection149 : Finset ℕ := insert 9343 collection130
private def collection150 : Finset ℕ := insert 18541 collection131
private def collection151 : Finset ℕ := insert 131071 collection133
private def collection152 : Finset ℕ := insert 149503 collection133
private def collection153 : Finset ℕ := insert 131071 collection134
private def collection154 : Finset ℕ := insert 216211 collection134
private def collection155 : Finset ℕ := insert 149503 collection135
private def collection156 : Finset ℕ := insert 216211 collection135
private def collection157 : Finset ℕ := insert 223087 collection135
private def collection158 : Finset ℕ := insert 216211 collection142
private def collection159 : Finset ℕ := insert 216211 collection143
private def collection160 : Finset ℕ := insert 388111 collection144
private def collection161 : Finset ℕ := insert 524287 collection144
private def collection162 : Finset ℕ := insert 579583 collection144
private def collection163 : Finset ℕ := insert 776221 collection144
private def collection164 : Finset ℕ := insert 618637 collection147
private def collection165 : Finset ℕ := insert 1237273 collection147
private def collection166 : Finset ℕ := insert 4194271 collection147
private def collection167 : Finset ℕ := insert 33548287 collection147
private def collection168 : Finset ℕ := insert 524287 collection151
private def collection169 : Finset ℕ := insert 524287 collection152
private def collection170 : Finset ℕ := insert 524287 collection153
private def collection171 : Finset ℕ := insert 579583 collection153
private def collection172 : Finset ℕ := insert 618637 collection153
private def collection173 : Finset ℕ := insert 216211 collection155
private def collection174 : Finset ℕ := insert 388111 collection155
private def collection175 : Finset ℕ := insert 223087 collection159
private def collection176 : Finset ℕ := insert 618637 collection162
private def collection177 : Finset ℕ := insert 776221 collection162
private def collection178 : Finset ℕ := insert 1048573 collection162
private def collection179 : Finset ℕ := insert 1237273 collection162
private def collection180 : Finset ℕ := insert 33548287 collection162
private def collection181 : Finset ℕ := insert 33554167 collection167
private def collection182 : Finset ℕ := insert 4194271 collection168
private def collection183 : Finset ℕ := insert 1048573 collection169
private def collection184 : Finset ℕ := insert 2474551 collection170
private def collection185 : Finset ℕ := insert 1237273 collection172
private def collection186 : Finset ℕ := insert 524287 collection173
private def collection187 : Finset ℕ := insert 524287 collection174
private def collection188 : Finset ℕ := insert 16777183 collection182
private def collection189 : Finset ℕ := insert 33548287 collection182
private def collection190 : Finset ℕ := insert 4194271 collection184
private def collection191 : Finset ℕ := insert 4194271 collection185
private def collection192 : Finset ℕ := insert 579583 collection187
private def collection193 : Finset ℕ := insert 618637 collection187
private def collection194 : Finset ℕ := insert 33548287 collection188
private def collection195 : Finset ℕ := insert 33554167 collection188
private def collection196 : Finset ℕ := insert 33554167 collection189
private def collection197 : Finset ℕ := insert 16777183 collection190
private def collection198 : Finset ℕ := insert 33548287 collection191
private def collection199 : Finset ℕ := insert 33554167 collection191
private def collection200 : Finset ℕ := insert 776221 collection192
private def collection201 : Finset ℕ := insert 776221 collection193
private def collection202 : Finset ℕ := insert 33554167 collection194
private def collection203 : Finset ℕ := insert 36803071 collection194
private def collection204 : Finset ℕ := insert 36803071 collection195
private def collection205 : Finset ℕ := insert 36803071 collection196
private def collection206 : Finset ℕ := insert 33548287 collection197
private def collection207 : Finset ℕ := insert 1048573 collection201
private def collection208 : Finset ℕ := insert 33554167 collection206
private def collection209 : Finset ℕ := insert 1237273 collection207
private def collection210 : Finset ℕ := insert 56663587 collection208
private def collection211 : Finset ℕ := insert 33548287 collection209
private def collection212 : Finset ℕ := insert 113327173 collection210

private def row200 : BoundRow :=
  ⟨collection6, collection138, collection7, ({23,37} : Finset ℕ), collection13, 6, 4, 351, 17, 9, (fun q : ℕ => if q=23 then 183 else if q=37 then 429 else 2), [23,37]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row200_valid : row200.validAt (3^6*257/2^17) := by decide +kernel

private theorem n200 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection6⊆Q)
    (ban : Disjoint Q collection138) : False :=
  exclude_at row200 h inc ban row200_valid

private def row199 : BoundRow :=
  ⟨collection12, collection95, collection7, ({23,37,107} : Finset ℕ), ({2,3,5,7,13} : Finset ℕ), 6, 1, 331, 21, 9, (fun q : ℕ => if q=23 then 183 else if q=37 then 331 else if q=107 then 331 else 2), [23,37,107]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row199_valid : row199.validAt (3^6*257/2^17) := by decide +kernel

private theorem n199 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection12⊆Q)
    (ban : Disjoint Q collection95) : False :=
  exclude_at row199 h inc ban row199_valid

private theorem n198 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection6⊆Q)
    (ban : Disjoint Q collection95) : False := by
  by_cases isMember : 107∈Q
  · apply n199 h ?_ ban
    rw [show collection12=insert 107 collection6 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n200 h inc
    rw [show collection138=insert 107 collection95 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row197 : BoundRow :=
  ⟨collection11, collection139, collection2, ({23,73} : Finset ℕ), collection8, 6, 4, 338, 24, 9, (fun q : ℕ => if q=23 then 183 else if q=73 then 338 else 2), [23,73]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row197_valid : row197.validAt (3^6*257/2^17) := by decide +kernel

private theorem n197 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection11⊆Q)
    (ban : Disjoint Q collection139) : False :=
  exclude_at row197 h inc ban row197_valid

private def row196 : BoundRow :=
  ⟨collection21, collection140, collection2, ({23,73,127} : Finset ℕ), collection15, 6, 4, 351, 29, 10, (fun q : ℕ => if q=23 then 367 else if q=73 then 899 else if q=127 then 899 else 2), [23,73,127]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row196_valid : row196.validAt (3^6*257/2^17) := by decide +kernel

private theorem n196 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection21⊆Q)
    (ban : Disjoint Q collection140) : False :=
  exclude_at row196 h inc ban row196_valid

private def row195 : BoundRow :=
  ⟨collection28, collection96, collection2, ({73,127,137} : Finset ℕ), ({2,3,5,11,19} : Finset ℕ), 6, 3, 351, 38, 10, (fun q : ℕ => if q=73 then 857 else if q=127 then 857 else if q=137 then 547 else 2), [73,127,137]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row195_valid : row195.validAt (3^6*257/2^17) := by decide +kernel

private theorem n195 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection28⊆Q)
    (ban : Disjoint Q collection96) : False :=
  exclude_at row195 h inc ban row195_valid

private theorem n194 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection21⊆Q)
    (ban : Disjoint Q collection96) : False := by
  by_cases isMember : 137∈Q
  · apply n195 h ?_ ban
    rw [show collection28=insert 137 collection21 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n196 h inc
    rw [show collection140=insert 137 collection96 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n193 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection11⊆Q)
    (ban : Disjoint Q collection96) : False := by
  by_cases isMember : 127∈Q
  · apply n194 h ?_ ban
    rw [show collection21=insert 127 collection11 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n197 h inc
    rw [show collection139=insert 127 collection96 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row192 : BoundRow :=
  ⟨collection20, collection97, collection2, ({23,73,107} : Finset ℕ), collection3, 6, 1, 296, 31, 9, (fun q : ℕ => if q=23 then 183 else if q=73 then 296 else if q=107 then 296 else 2), [23,73,107]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row192_valid : row192.validAt (3^6*257/2^17) := by decide +kernel

private theorem n192 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection20⊆Q)
    (ban : Disjoint Q collection97) : False :=
  exclude_at row192 h inc ban row192_valid

private def row191 : BoundRow :=
  ⟨collection27, collection66, collection2, ({23,73,107,127} : Finset ℕ), collection15, 6, 1, 351, 41, 10, (fun q : ℕ => if q=23 then 183 else if q=73 then 888 else if q=107 then 888 else if q=127 then 888 else 2), [23,73,107,127]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row191_valid : row191.validAt (3^6*257/2^17) := by decide +kernel

private theorem n191 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection27⊆Q)
    (ban : Disjoint Q collection66) : False :=
  exclude_at row191 h inc ban row191_valid

private theorem n190 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection20⊆Q)
    (ban : Disjoint Q collection66) : False := by
  by_cases isMember : 127∈Q
  · apply n191 h ?_ ban
    rw [show collection27=insert 127 collection20 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n192 h inc
    rw [show collection97=insert 127 collection66 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n189 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection11⊆Q)
    (ban : Disjoint Q collection66) : False := by
  by_cases isMember : 107∈Q
  · apply n190 h ?_ ban
    rw [show collection20=insert 107 collection11 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n193 h inc
    rw [show collection96=insert 107 collection66 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n188 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection6⊆Q)
    (ban : Disjoint Q collection66) : False := by
  by_cases isMember : 73∈Q
  · apply n189 h ?_ ban
    rw [show collection11=insert 73 collection6 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n198 h inc
    rw [show collection95=insert 73 collection66 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row187 : BoundRow :=
  ⟨collection10, collection98, collection2, ({23,37,71} : Finset ℕ), collection8, 6, 2, 274, 24, 9, (fun q : ℕ => if q=23 then 183 else if q=37 then 274 else if q=71 then 274 else 2), [23,37,71]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row187_valid : row187.validAt (3^6*257/2^17) := by decide +kernel

private theorem n187 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection10⊆Q)
    (ban : Disjoint Q collection98) : False :=
  exclude_at row187 h inc ban row187_valid

private def row186 : BoundRow :=
  ⟨collection19, collection67, collection2, ({23,37,71,127} : Finset ℕ), collection13, 6, 2, 351, 30, 10, (fun q : ℕ => if q=23 then 183 else if q=37 then 665 else if q=71 then 425 else if q=127 then 880 else 2), [23,37,71,127]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row186_valid : row186.validAt (3^6*257/2^17) := by decide +kernel

private theorem n186 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection19⊆Q)
    (ban : Disjoint Q collection67) : False :=
  exclude_at row186 h inc ban row186_valid

private theorem n185 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection10⊆Q)
    (ban : Disjoint Q collection67) : False := by
  by_cases isMember : 127∈Q
  · apply n186 h ?_ ban
    rw [show collection19=insert 127 collection10 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n187 h inc
    rw [show collection98=insert 127 collection67 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row184 : BoundRow :=
  ⟨collection18, collection99, collection2, ({23,71,73} : Finset ℕ), collection8, 6, 2, 351, 36, 9, (fun q : ℕ => if q=23 then 367 else if q=71 then 413 else if q=73 then 413 else 2), [23,71,73]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row184_valid : row184.validAt (3^6*257/2^17) := by decide +kernel

private theorem n184 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection18⊆Q)
    (ban : Disjoint Q collection99) : False :=
  exclude_at row184 h inc ban row184_valid

private def row183 : BoundRow :=
  ⟨collection26, collection68, collection2, ({71,73,137} : Finset ℕ), ({2,3,5} : Finset ℕ), 6, 1, 351, 50, 9, (fun q : ℕ => if q=71 then 425 else if q=73 then 451 else if q=137 then 451 else 2), [71,73,137]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row183_valid : row183.validAt (3^6*257/2^17) := by decide +kernel

private theorem n183 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection26⊆Q)
    (ban : Disjoint Q collection68) : False :=
  exclude_at row183 h inc ban row183_valid

private theorem n182 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection18⊆Q)
    (ban : Disjoint Q collection68) : False := by
  by_cases isMember : 137∈Q
  · apply n183 h ?_ ban
    rw [show collection26=insert 137 collection18 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n184 h inc
    rw [show collection99=insert 137 collection68 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row181 : BoundRow :=
  ⟨collection25, collection141, collection2, ({23,71,73,127} : Finset ℕ), collection15, 6, 2, 511, 52, 10, (fun q : ℕ => if q=23 then 972 else if q=71 then 425 else if q=73 then 972 else if q=127 then 972 else 2), [23,71,73,127]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row181_valid : row181.validAt (3^6*257/2^17) := by decide +kernel

private theorem n181 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection25⊆Q)
    (ban : Disjoint Q collection141) : False :=
  exclude_at row181 h inc ban row181_valid

private def row180 : BoundRow :=
  ⟨collection35, collection100, collection2, ({71,73,127,367} : Finset ℕ), ({2,3,5,7,11,13,17,19,31,37} : Finset ℕ), 6, 2, 511, 61, 14, (fun q : ℕ => if q=71 then 425 else if q=73 then 11501 else if q=127 then 1370 else if q=367 then 1100 else 2), [71,73,127,367]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row180_valid : row180.validAt (3^6*257/2^17) := by decide +kernel

private theorem n180 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection35⊆Q)
    (ban : Disjoint Q collection100) : False :=
  exclude_at row180 h inc ban row180_valid

private theorem n179 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection25⊆Q)
    (ban : Disjoint Q collection100) : False := by
  by_cases isMember : 367∈Q
  · apply n180 h ?_ ban
    rw [show collection35=insert 367 collection25 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n181 h inc
    rw [show collection141=insert 367 collection100 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row178 : BoundRow :=
  ⟨collection34, collection101, collection2, ({23,71,73,127,191} : Finset ℕ), ({2,3,5,7,11,19,23} : Finset ℕ), 6, 1, 511, 72, 12, (fun q : ℕ => if q=23 then 367 else if q=71 then 2255 else if q=73 then 2255 else if q=127 then 1370 else if q=191 then 2255 else 2), [23,71,73,127,191]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row178_valid : row178.validAt (3^6*257/2^17) := by decide +kernel

private theorem n178 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection34⊆Q)
    (ban : Disjoint Q collection101) : False :=
  exclude_at row178 h inc ban row178_valid

private def row177 : BoundRow :=
  ⟨collection41, collection102, collection2, ({23,73,127,191,283} : Finset ℕ), ({2,3,5,7,11,13,19} : Finset ℕ), 6, 1, 2653, 97, 12, (fun q : ℕ => if q=23 then 367 else if q=73 then 2653 else if q=127 then 1370 else if q=191 then 2653 else if q=283 then 2546 else 2), [23,73,127,191,283]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row177_valid : row177.validAt (3^6*257/2^17) := by decide +kernel

private theorem n177 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection41⊆Q)
    (ban : Disjoint Q collection102) : False :=
  exclude_at row177 h inc ban row177_valid

private def row176 : BoundRow :=
  ⟨collection47, collection69, collection2, ({23,73,127,191,283,383} : Finset ℕ), ({2,3,5,7,11,17,31} : Finset ℕ), 6, 0, 2, 130, 14, (fun q : ℕ => if q=23 then 367 else if q=73 then 13470 else if q=127 then 13470 else if q=191 then 13470 else if q=283 then 13470 else if q=383 then 1531 else 2), [23,73,127,191,283,383]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row176_valid : row176.validAt (3^6*257/2^17) := by decide +kernel

private theorem n176 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection47⊆Q)
    (ban : Disjoint Q collection69) : False :=
  exclude_at row176 h inc ban row176_valid

private theorem n175 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection41⊆Q)
    (ban : Disjoint Q collection69) : False := by
  by_cases isMember : 383∈Q
  · apply n176 h ?_ ban
    rw [show collection47=insert 383 collection41 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n177 h inc
    rw [show collection102=insert 383 collection69 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n174 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection34⊆Q)
    (ban : Disjoint Q collection69) : False := by
  by_cases isMember : 283∈Q
  · apply n175 h ?_ ban
    rw [show collection41=insert 283 collection34 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n178 h inc
    rw [show collection101=insert 283 collection69 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n173 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection25⊆Q)
    (ban : Disjoint Q collection69) : False := by
  by_cases isMember : 191∈Q
  · apply n174 h ?_ ban
    rw [show collection34=insert 191 collection25 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n179 h inc
    rw [show collection100=insert 191 collection69 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row172 : BoundRow :=
  ⟨collection33, collection103, collection2, ({71,73,127,137} : Finset ℕ), ({2,3,5,11,19,23} : Finset ℕ), 6, 1, 511, 84, 11, (fun q : ℕ => if q=71 then 1664 else if q=73 then 1664 else if q=127 then 1370 else if q=137 then 547 else 2), [71,73,127,137]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row172_valid : row172.validAt (3^6*257/2^17) := by decide +kernel

private theorem n172 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection33⊆Q)
    (ban : Disjoint Q collection103) : False :=
  exclude_at row172 h inc ban row172_valid

private def row171 : BoundRow :=
  ⟨collection40, collection104, collection2, ({73,127,137,283} : Finset ℕ), ({2,3,5,11,13,19} : Finset ℕ), 6, 1, 2151, 121, 12, (fun q : ℕ => if q=73 then 2151 else if q=127 then 1370 else if q=137 then 547 else if q=283 then 2151 else 2), [73,127,137,283]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row171_valid : row171.validAt (3^6*257/2^17) := by decide +kernel

private theorem n171 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection40⊆Q)
    (ban : Disjoint Q collection104) : False :=
  exclude_at row171 h inc ban row171_valid

private def row170 : BoundRow :=
  ⟨collection46, collection70, collection2, ({73,127,137,283,383} : Finset ℕ), ({2,3,5,11,17,31} : Finset ℕ), 6, 0, 2, 179, 15, (fun q : ℕ => if q=73 then 16988 else if q=127 then 18292 else if q=137 then 547 else if q=283 then 18292 else if q=383 then 1531 else 2), [73,127,137,283,383]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row170_valid : row170.validAt (3^6*257/2^17) := by decide +kernel

private theorem n170 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection46⊆Q)
    (ban : Disjoint Q collection70) : False :=
  exclude_at row170 h inc ban row170_valid

private theorem n169 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection40⊆Q)
    (ban : Disjoint Q collection70) : False := by
  by_cases isMember : 383∈Q
  · apply n170 h ?_ ban
    rw [show collection46=insert 383 collection40 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n171 h inc
    rw [show collection104=insert 383 collection70 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n168 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection33⊆Q)
    (ban : Disjoint Q collection70) : False := by
  by_cases isMember : 283∈Q
  · apply n169 h ?_ ban
    rw [show collection40=insert 283 collection33 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n172 h inc
    rw [show collection103=insert 283 collection70 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row167 : BoundRow :=
  ⟨collection39, collection71, collection2, ({71,73,127,137,191} : Finset ℕ), collection8, 6, 0, 2, 153, 12, (fun q : ℕ => if q=71 then 3131 else if q=73 then 3131 else if q=127 then 3131 else if q=137 then 547 else if q=191 then 3131 else 2), [71,73,127,137,191]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row167_valid : row167.validAt (3^6*257/2^17) := by decide +kernel

private theorem n167 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection39⊆Q)
    (ban : Disjoint Q collection71) : False :=
  exclude_at row167 h inc ban row167_valid

private def row166 : BoundRow :=
  ⟨collection45, collection72, collection2, ({73,127,137,191,283} : Finset ℕ), ({3,5,7,11,31} : Finset ℕ), 6, 0, 2, 338, 12, (fun q : ℕ => if q=73 then 3725 else if q=127 then 3725 else if q=137 then 3725 else if q=191 then 3725 else if q=283 then 3725 else 2), [73,127,137,191,283]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row166_valid : row166.validAt (3^6*257/2^17) := by decide +kernel

private theorem n166 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection45⊆Q)
    (ban : Disjoint Q collection72) : False :=
  exclude_at row166 h inc ban row166_valid

private def row165 : BoundRow :=
  ⟨collection50, collection73, collection2, ({73,127,191,283,547} : Finset ℕ), ({2,3,5,17,31} : Finset ℕ), 6, 0, 2, 891, 14, (fun q : ℕ => if q=73 then 11653 else if q=127 then 11653 else if q=191 then 11653 else if q=283 then 11653 else if q=547 then 11653 else 2), [73,127,191,283,547]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row165_valid : row165.validAt (3^6*257/2^17) := by decide +kernel

private theorem n165 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection50⊆Q)
    (ban : Disjoint Q collection73) : False :=
  exclude_at row165 h inc ban row165_valid

private def row164 : BoundRow :=
  ⟨collection55, collection74, collection1, ({73,127,191,283,1093} : Finset ℕ), collection14, 6, 0, 2, 4831, 18, (fun q : ℕ => if q=73 then 16988 else if q=127 then 71881 else if q=191 then 141809 else if q=283 then 141809 else if q=1093 then 141809 else 2), [73,127,191,283,1093]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row164_valid : row164.validAt (3^6*257/2^17) := by decide +kernel

private theorem n164 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection55⊆Q)
    (ban : Disjoint Q collection74) : False :=
  exclude_at row164 h inc ban row164_valid

private def row163 : BoundRow :=
  ⟨collection65, collection105, collection1, ({73,127,191,283,1093,8191} : Finset ℕ), ({2,3,5,7,11,17,31,43,79,131} : Finset ℕ), 6, 0, 2, 11783, 20, (fun q : ℕ => if q=73 then 111251 else if q=127 then 71881 else if q=191 then 345938 else if q=283 then 608463 else if q=1093 then 608463 else if q=8191 then 262111 else 2), [73,127,191,283,1093,8191]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row163_valid : row163.validAt (3^6*257/2^17) := by decide +kernel

private theorem n163 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection65⊆Q)
    (ban : Disjoint Q collection105) : False :=
  exclude_at row163 h inc ban row163_valid

private def row162 : BoundRow :=
  ⟨collection94, collection106, ({524287} : Finset ℕ), ({191,283,1093,8191,18541} : Finset ℕ), ({2,3,5,7,11,23,31,131} : Finset ℕ), 6, 0, 2, 32331, 19, (fun q : ℕ => if q=191 then 345938 else if q=283 then 437928 else if q=1093 then 437928 else if q=8191 then 262111 else if q=18541 then 437928 else 2), [191,283,1093,8191,18541]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row162_valid : row162.validAt (3^6*257/2^17) := by decide +kernel

private theorem n162 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection94⊆Q)
    (ban : Disjoint Q collection106) : False :=
  exclude_at row162 h inc ban row162_valid

private def row161 : BoundRow :=
  ⟨collection137, collection75, ({524287} : Finset ℕ), ({191,283,1093,8191,18541,131071} : Finset ℕ), ({2,3,5,7,11,13,23,29,31,131} : Finset ℕ), 6, 0, 2, 42918, 22, (fun q : ℕ => if q=191 then 345938 else if q=283 then 618637 else if q=1093 then 2113736 else if q=8191 then 262111 else if q=18541 then 2113736 else if q=131071 then 2113736 else 2), [191,283,1093,8191,18541,131071]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row161_valid : row161.validAt (3^6*257/2^17) := by decide +kernel

private theorem n161 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection137⊆Q)
    (ban : Disjoint Q collection75) : False :=
  exclude_at row161 h inc ban row161_valid

private theorem n160 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection94⊆Q)
    (ban : Disjoint Q collection75) : False := by
  by_cases isMember : 131071∈Q
  · apply n161 h ?_ ban
    rw [show collection137=insert 131071 collection94 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n162 h inc
    rw [show collection106=insert 131071 collection75 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n159 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection65⊆Q)
    (ban : Disjoint Q collection75) : False := by
  by_cases isMember : 18541∈Q
  · apply n160 h ?_ ban
    rw [show collection94=insert 18541 collection65 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n163 h inc
    rw [show collection105=insert 18541 collection75 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row158 : BoundRow :=
  ⟨collection93, collection158, ({524287} : Finset ℕ), ({73,127,191,283,1093,16381} : Finset ℕ), ({2,3,5,7,11,19,31,43,47,131} : Finset ℕ), 6, 0, 2, 41984, 21, (fun q : ℕ => if q=73 then 261631 else if q=127 then 388111 else if q=191 then 1511025 else if q=283 then 618637 else if q=1093 then 1511025 else if q=16381 then 1511025 else 2), [73,127,191,283,1093,16381]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row158_valid : row158.validAt (3^6*257/2^17) := by decide +kernel

private theorem n158 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection93⊆Q)
    (ban : Disjoint Q collection158) : False :=
  exclude_at row158 h inc ban row158_valid

private def row157 : BoundRow :=
  ⟨collection136, collection142, ({524287} : Finset ℕ), ({73,127,1093,16381,216211} : Finset ℕ), ({2,3,5,7,11,19,31,227} : Finset ℕ), 6, 0, 2, 52102, 20, (fun q : ℕ => if q=73 then 261631 else if q=127 then 1034689 else if q=1093 then 1034689 else if q=16381 then 1034689 else if q=216211 then 1034689 else 2), [73,127,1093,16381,216211]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row157_valid : row157.validAt (3^6*257/2^17) := by decide +kernel

private theorem n157 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection136⊆Q)
    (ban : Disjoint Q collection142) : False :=
  exclude_at row157 h inc ban row157_valid

private theorem n156 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection93⊆Q)
    (ban : Disjoint Q collection142) : False := by
  by_cases isMember : 216211∈Q
  · apply n157 h ?_ ban
    rw [show collection136=insert 216211 collection93 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n158 h inc
    rw [show collection158=insert 216211 collection142 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row155 : BoundRow :=
  ⟨collection135, collection175, ({524287} : Finset ℕ), ({73,127,191,283,1093,16381,131071} : Finset ℕ), ({2,3,5,7,11,13,19,29,31,47,131,233,241,431,523} : Finset ℕ), 6, 0, 2, 61772, 22, (fun q : ℕ => if q=73 then 1529745 else if q=127 then 388111 else if q=191 then 2986926 else if q=283 then 618637 else if q=1093 then 2986926 else if q=16381 then 2986926 else if q=131071 then 2986926 else 2), [73,127,191,283,1093,16381,131071]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row155_valid : row155.validAt (3^6*257/2^17) := by decide +kernel

private theorem n155 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection135⊆Q)
    (ban : Disjoint Q collection175) : False :=
  exclude_at row155 h inc ban row155_valid

private def row154 : BoundRow :=
  ⟨collection157, collection159, ({524287} : Finset ℕ), ({127,283,1093,16381,131071,223087} : Finset ℕ), ({2,3,5,7,11,13,17,19,29,31,227,233} : Finset ℕ), 6, 0, 2, 85426, 22, (fun q : ℕ => if q=127 then 2147598 else if q=283 then 618637 else if q=1093 then 2147598 else if q=16381 then 2147598 else if q=131071 then 2147598 else if q=223087 then 2147598 else 2), [127,283,1093,16381,131071,223087]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row154_valid : row154.validAt (3^6*257/2^17) := by decide +kernel

private theorem n154 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection157⊆Q)
    (ban : Disjoint Q collection159) : False :=
  exclude_at row154 h inc ban row154_valid

private theorem n153 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection135⊆Q)
    (ban : Disjoint Q collection159) : False := by
  by_cases isMember : 223087∈Q
  · apply n154 h ?_ ban
    rw [show collection157=insert 223087 collection135 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n155 h inc
    rw [show collection175=insert 223087 collection159 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row152 : BoundRow :=
  ⟨collection156, collection143, ({524287} : Finset ℕ), ({73,127,1093,16381,131071,216211} : Finset ℕ), ({2,3,5,7,11,13,19,31,227,241,431,523} : Finset ℕ), 6, 0, 2, 86480, 21, (fun q : ℕ => if q=73 then 1549042 else if q=127 then 1549042 else if q=1093 then 1549042 else if q=16381 then 1549042 else if q=131071 then 1549042 else if q=216211 then 1549042 else 2), [73,127,1093,16381,131071,216211]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row152_valid : row152.validAt (3^6*257/2^17) := by decide +kernel

private theorem n152 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection156⊆Q)
    (ban : Disjoint Q collection143) : False :=
  exclude_at row152 h inc ban row152_valid

private theorem n151 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection135⊆Q)
    (ban : Disjoint Q collection143) : False := by
  by_cases isMember : 216211∈Q
  · apply n152 h ?_ ban
    rw [show collection156=insert 216211 collection135 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n153 h inc
    rw [show collection159=insert 216211 collection143 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row150 : BoundRow :=
  ⟨collection155, collection160, ({524287} : Finset ℕ), ({127,191,283,1093,16381,131071,149503} : Finset ℕ), ({2,3,5,7,11,13,17,19,23,29,31,37,47,131,227,233} : Finset ℕ), 6, 0, 2, 105267, 23, (fun q : ℕ => if q=127 then 4897749 else if q=191 then 4897749 else if q=283 then 618637 else if q=1093 then 4897749 else if q=16381 then 4897749 else if q=131071 then 4897749 else if q=149503 then 4897749 else 2), [127,191,283,1093,16381,131071,149503]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row150_valid : row150.validAt (3^6*257/2^17) := by decide +kernel

private theorem n150 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection155⊆Q)
    (ban : Disjoint Q collection160) : False :=
  exclude_at row150 h inc ban row150_valid

private def row149 : BoundRow :=
  ⟨collection174, collection161, (∅ : Finset ℕ), ({283,1093,16381,131071,149503,388111} : Finset ℕ), ({2,3,5,11,13,19,23,233} : Finset ℕ), 6, 0, 2, 144445, 22, (fun q : ℕ => if q=283 then 618637 else if q=1093 then 3610278 else if q=16381 then 3610278 else if q=131071 then 3610278 else if q=149503 then 3610278 else if q=388111 then 1358387 else 2), [283,1093,16381,131071,149503,388111]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row149_valid : row149.validAt (3^6*257/2^17) := by decide +kernel

private theorem n149 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection174⊆Q)
    (ban : Disjoint Q collection161) : False :=
  exclude_at row149 h inc ban row149_valid

private def row148 : BoundRow :=
  ⟨collection187, collection176, (∅ : Finset ℕ), ({283,1093,16381,131071,149503,388111,524287} : Finset ℕ), ({2,3,5,11,13,19,23,37,233} : Finset ℕ), 6, 0, 2, 199375, 23, (fun q : ℕ => if q=283 then 3959282 else if q=1093 then 4533224 else if q=16381 then 4533224 else if q=131071 then 4533224 else if q=149503 then 4533224 else if q=388111 then 1358387 else if q=524287 then 1572860 else 2), [283,1093,16381,131071,149503,388111,524287]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row148_valid : row148.validAt (3^6*257/2^17) := by decide +kernel

private theorem n148 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection187⊆Q)
    (ban : Disjoint Q collection176) : False :=
  exclude_at row148 h inc ban row148_valid

private def row147 : BoundRow :=
  ⟨collection193, collection177, (∅ : Finset ℕ), ({16381,131071,149503,388111,524287,618637} : Finset ℕ), ({2,3,5,7,13,19,23,233} : Finset ℕ), 6, 0, 2, 294186, 24, (fun q : ℕ => if q=16381 then 13580199 else if q=131071 then 6710834 else if q=149503 then 13580199 else if q=388111 then 3104887 else if q=524287 then 1572860 else if q=618637 then 2249588 else 2), [16381,131071,149503,388111,524287,618637]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row147_valid : row147.validAt (3^6*257/2^17) := by decide +kernel

private theorem n147 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection193⊆Q)
    (ban : Disjoint Q collection177) : False :=
  exclude_at row147 h inc ban row147_valid

private def row146 : BoundRow :=
  ⟨collection201, collection178, (∅ : Finset ℕ), ({16381,131071,149503,524287,618637,776221} : Finset ℕ), ({2,3,5,7,11,13,19,23,233} : Finset ℕ), 6, 0, 2, 473729, 24, (fun q : ℕ => if q=16381 then 8677079 else if q=131071 then 6710834 else if q=149503 then 8677079 else if q=524287 then 8677079 else if q=618637 then 2249588 else if q=776221 then 8677079 else 2), [16381,131071,149503,524287,618637,776221]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row146_valid : row146.validAt (3^6*257/2^17) := by decide +kernel

private theorem n146 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection201⊆Q)
    (ban : Disjoint Q collection178) : False :=
  exclude_at row146 h inc ban row146_valid

private def row145 : BoundRow :=
  ⟨collection207, collection179, (∅ : Finset ℕ), ({16381,131071,149503,618637,776221,1048573} : Finset ℕ), ({2,3,5,7,11,13,23,103,233} : Finset ℕ), 6, 0, 2, 864130, 24, (fun q : ℕ => if q=16381 then 11663925 else if q=131071 then 6710834 else if q=149503 then 11663925 else if q=618637 then 11663925 else if q=776221 then 11663925 else if q=1048573 then 11663925 else 2), [16381,131071,149503,618637,776221,1048573]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row145_valid : row145.validAt (3^6*257/2^17) := by decide +kernel

private theorem n145 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection207⊆Q)
    (ban : Disjoint Q collection179) : False :=
  exclude_at row145 h inc ban row145_valid

private def row144 : BoundRow :=
  ⟨collection209, collection180, (∅ : Finset ℕ), ({16381,131071,149503,776221,1048573,1237273} : Finset ℕ), ({3,5,7,13,19,41,103,1381} : Finset ℕ), 6, 0, 2, 2865297, 28, (fun q : ℕ => if q=16381 then 224115421 else if q=131071 then 6710834 else if q=149503 then 224115421 else if q=776221 then 149034431 else if q=1048573 then 224115421 else if q=1237273 then 224115421 else 2), [16381,131071,149503,776221,1048573,1237273]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row144_valid : row144.validAt (3^6*257/2^17) := by decide +kernel

private theorem n144 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection209⊆Q)
    (ban : Disjoint Q collection180) : False :=
  exclude_at row144 h inc ban row144_valid

private def row143 : BoundRow :=
  ⟨collection211, collection162, (∅ : Finset ℕ), ({131071,149503,776221,1048573,1237273,33548287} : Finset ℕ), ({2,3,5,7,13,19,29,41,103,397,839} : Finset ℕ), 6, 0, 2, 3132870, 31, (fun q : ℕ => if q=131071 then 6710834 else if q=149503 then 1358669847 else if q=776221 then 149034431 else if q=1048573 then 1358669847 else if q=1237273 then 1358669847 else if q=33548287 then 1358669847 else 2), [131071,149503,776221,1048573,1237273,33548287]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row143_valid : row143.validAt (3^6*257/2^17) := by decide +kernel

private theorem n143 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection211⊆Q)
    (ban : Disjoint Q collection162) : False :=
  exclude_at row143 h inc ban row143_valid

private theorem n142 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection209⊆Q)
    (ban : Disjoint Q collection162) : False := by
  by_cases isMember : 33548287∈Q
  · apply n143 h ?_ ban
    rw [show collection211=insert 33548287 collection209 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n144 h inc
    rw [show collection180=insert 33548287 collection162 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n141 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection207⊆Q)
    (ban : Disjoint Q collection162) : False := by
  by_cases isMember : 1237273∈Q
  · apply n142 h ?_ ban
    rw [show collection209=insert 1237273 collection207 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n145 h inc
    rw [show collection179=insert 1237273 collection162 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n140 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection201⊆Q)
    (ban : Disjoint Q collection162) : False := by
  by_cases isMember : 1048573∈Q
  · apply n141 h ?_ ban
    rw [show collection207=insert 1048573 collection201 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n146 h inc
    rw [show collection178=insert 1048573 collection162 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n139 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection193⊆Q)
    (ban : Disjoint Q collection162) : False := by
  by_cases isMember : 776221∈Q
  · apply n140 h ?_ ban
    rw [show collection201=insert 776221 collection193 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n147 h inc
    rw [show collection177=insert 776221 collection162 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n138 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection187⊆Q)
    (ban : Disjoint Q collection162) : False := by
  by_cases isMember : 618637∈Q
  · apply n139 h ?_ ban
    rw [show collection193=insert 618637 collection187 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n148 h inc
    rw [show collection176=insert 618637 collection162 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row137 : BoundRow :=
  ⟨collection192, collection163, (∅ : Finset ℕ), ({1093,16381,131071,149503,388111,524287,579583} : Finset ℕ), ({2,3,5,13,19,23,37,233} : Finset ℕ), 6, 0, 2, 303925, 23, (fun q : ℕ => if q=1093 then 7622788 else if q=16381 then 7622788 else if q=131071 then 6710834 else if q=149503 then 7622788 else if q=388111 then 3104887 else if q=524287 then 1572860 else if q=579583 then 6954995 else 2), [1093,16381,131071,149503,388111,524287,579583]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row137_valid : row137.validAt (3^6*257/2^17) := by decide +kernel

private theorem n137 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection192⊆Q)
    (ban : Disjoint Q collection163) : False :=
  exclude_at row137 h inc ban row137_valid

private def row136 : BoundRow :=
  ⟨collection200, collection144, (∅ : Finset ℕ), ({1093,16381,131071,149503,524287,579583,776221} : Finset ℕ), ({2,3,5,7,11,13,19,23,37,41,103,233} : Finset ℕ), 6, 0, 2, 499503, 27, (fun q : ℕ => if q=1093 then 71983994 else if q=16381 then 33548287 else if q=131071 then 6710834 else if q=149503 then 71983994 else if q=524287 then 1572860 else if q=579583 then 6954995 else if q=776221 then 71983994 else 2), [1093,16381,131071,149503,524287,579583,776221]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row136_valid : row136.validAt (3^6*257/2^17) := by decide +kernel

private theorem n136 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection200⊆Q)
    (ban : Disjoint Q collection144) : False :=
  exclude_at row136 h inc ban row136_valid

private theorem n135 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection192⊆Q)
    (ban : Disjoint Q collection144) : False := by
  by_cases isMember : 776221∈Q
  · apply n136 h ?_ ban
    rw [show collection200=insert 776221 collection192 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n137 h inc
    rw [show collection163=insert 776221 collection144 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n134 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection187⊆Q)
    (ban : Disjoint Q collection144) : False := by
  by_cases isMember : 579583∈Q
  · apply n135 h ?_ ban
    rw [show collection192=insert 579583 collection187 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n138 h inc
    rw [show collection162=insert 579583 collection144 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n133 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection174⊆Q)
    (ban : Disjoint Q collection144) : False := by
  by_cases isMember : 524287∈Q
  · apply n134 h ?_ ban
    rw [show collection187=insert 524287 collection174 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n149 h inc
    rw [show collection161=insert 524287 collection144 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n132 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection155⊆Q)
    (ban : Disjoint Q collection144) : False := by
  by_cases isMember : 388111∈Q
  · apply n133 h ?_ ban
    rw [show collection174=insert 388111 collection155 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n150 h inc
    rw [show collection160=insert 388111 collection144 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row131 : BoundRow :=
  ⟨collection173, collection145, (∅ : Finset ℕ), ({127,1093,16381,131071,149503,216211} : Finset ℕ), ({2,3,5,7,11,13,17,19,23,227,233} : Finset ℕ), 6, 0, 2, 205149, 22, (fun q : ℕ => if q=127 then 2690817 else if q=1093 then 2690817 else if q=16381 then 2690817 else if q=131071 then 2690817 else if q=149503 then 2690817 else if q=216211 then 1729687 else 2), [127,1093,16381,131071,149503,216211]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row131_valid : row131.validAt (3^6*257/2^17) := by decide +kernel

private theorem n131 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection173⊆Q)
    (ban : Disjoint Q collection145) : False :=
  exclude_at row131 h inc ban row131_valid

private def row130 : BoundRow :=
  ⟨collection186, collection107, (∅ : Finset ℕ), ({127,1093,16381,131071,149503,216211,524287} : Finset ℕ), ({2,3,5,7,11,13,17,19,23,29,37,113,137,233} : Finset ℕ), 6, 0, 2, 337024, 25, (fun q : ℕ => if q=127 then 33416982 else if q=1093 then 33416982 else if q=16381 then 33416982 else if q=131071 then 6710834 else if q=149503 then 33416982 else if q=216211 then 1729687 else if q=524287 then 1572860 else 2), [127,1093,16381,131071,149503,216211,524287]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row130_valid : row130.validAt (3^6*257/2^17) := by decide +kernel

private theorem n130 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection186⊆Q)
    (ban : Disjoint Q collection107) : False :=
  exclude_at row130 h inc ban row130_valid

private theorem n129 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection173⊆Q)
    (ban : Disjoint Q collection107) : False := by
  by_cases isMember : 524287∈Q
  · apply n130 h ?_ ban
    rw [show collection186=insert 524287 collection173 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n131 h inc
    rw [show collection145=insert 524287 collection107 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n128 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection155⊆Q)
    (ban : Disjoint Q collection107) : False := by
  by_cases isMember : 216211∈Q
  · apply n129 h ?_ ban
    rw [show collection173=insert 216211 collection155 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n132 h inc
    rw [show collection144=insert 216211 collection107 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n127 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection135⊆Q)
    (ban : Disjoint Q collection107) : False := by
  by_cases isMember : 149503∈Q
  · apply n128 h ?_ ban
    rw [show collection155=insert 149503 collection135 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n151 h inc
    rw [show collection143=insert 149503 collection107 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n126 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection93⊆Q)
    (ban : Disjoint Q collection107) : False := by
  by_cases isMember : 131071∈Q
  · apply n127 h ?_ ban
    rw [show collection135=insert 131071 collection93 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n156 h inc
    rw [show collection142=insert 131071 collection107 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row125 : BoundRow :=
  ⟨collection134, collection146, ({524287} : Finset ℕ), ({191,283,1093,16381,74167} : Finset ℕ), ({2,3,5,7,19,31,47,131,233} : Finset ℕ), 6, 0, 2, 96759, 22, (fun q : ℕ => if q=191 then 2435060 else if q=283 then 618637 else if q=1093 then 2435060 else if q=16381 then 2435060 else if q=74167 then 2435060 else 2), [191,283,1093,16381,74167]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row125_valid : row125.validAt (3^6*257/2^17) := by decide +kernel

private theorem n125 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection134⊆Q)
    (ban : Disjoint Q collection146) : False :=
  exclude_at row125 h inc ban row125_valid

private def row124 : BoundRow :=
  ⟨collection154, collection108, ({524287} : Finset ℕ), ({1093,16381,74167,216211} : Finset ℕ), ({2,3,5,7,11,19,37,233} : Finset ℕ), 6, 0, 2, 175139, 23, (fun q : ℕ => if q=1093 then 8142490 else if q=16381 then 8142490 else if q=74167 then 8142490 else if q=216211 then 1729687 else 2), [1093,16381,74167,216211]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row124_valid : row124.validAt (3^6*257/2^17) := by decide +kernel

private theorem n124 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection154⊆Q)
    (ban : Disjoint Q collection108) : False :=
  exclude_at row124 h inc ban row124_valid

private theorem n123 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection134⊆Q)
    (ban : Disjoint Q collection108) : False := by
  by_cases isMember : 216211∈Q
  · apply n124 h ?_ ban
    rw [show collection154=insert 216211 collection134 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n125 h inc
    rw [show collection146=insert 216211 collection108 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row122 : BoundRow :=
  ⟨collection153, collection164, (∅ : Finset ℕ), ({191,283,1093,16381,74167,131071} : Finset ℕ), ({2,3,5,7,13,19,37,47,233} : Finset ℕ), 6, 0, 2, 369630, 23, (fun q : ℕ => if q=191 then 4548776 else if q=283 then 3959282 else if q=1093 then 4548776 else if q=16381 then 4548776 else if q=74167 then 4548776 else if q=131071 then 4548776 else 2), [191,283,1093,16381,74167,131071]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row122_valid : row122.validAt (3^6*257/2^17) := by decide +kernel

private theorem n122 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection153⊆Q)
    (ban : Disjoint Q collection164) : False :=
  exclude_at row122 h inc ban row122_valid

private def row121 : BoundRow :=
  ⟨collection172, collection165, (∅ : Finset ℕ), ({191,16381,74167,131071,618637} : Finset ℕ), ({2,3,5,7,13,233} : Finset ℕ), 6, 0, 2, 918321, 24, (fun q : ℕ => if q=191 then 10138715 else if q=16381 then 10138715 else if q=74167 then 10138715 else if q=131071 then 6710834 else if q=618637 then 10138715 else 2), [191,16381,74167,131071,618637]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row121_valid : row121.validAt (3^6*257/2^17) := by decide +kernel

private theorem n121 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection172⊆Q)
    (ban : Disjoint Q collection165) : False :=
  exclude_at row121 h inc ban row121_valid

private def row120 : BoundRow :=
  ⟨collection185, collection166, (∅ : Finset ℕ), ({191,16381,74167,131071,1237273} : Finset ℕ), ({2,3,5,7,19,71} : Finset ℕ), 6, 0, 2, 3562342, 26, (fun q : ℕ => if q=191 then 36490374 else if q=16381 then 33548287 else if q=74167 then 36490374 else if q=131071 then 36490374 else if q=1237273 then 36490374 else 2), [191,16381,74167,131071,1237273]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row120_valid : row120.validAt (3^6*257/2^17) := by decide +kernel

private theorem n120 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection185⊆Q)
    (ban : Disjoint Q collection166) : False :=
  exclude_at row120 h inc ban row120_valid

private def row119 : BoundRow :=
  ⟨collection191, collection181, (∅ : Finset ℕ), ({191,16381,74167,1237273,4194271} : Finset ℕ), ({3,5,7,29,41,229,1381} : Finset ℕ), 6, 0, 2, 23644190, 31, (fun q : ℕ => if q=191 then 56663587 else if q=16381 then 1949540785 else if q=74167 then 972121701 else if q=1237273 then 1949540785 else if q=4194271 then 1949540785 else 2), [191,16381,74167,1237273,4194271]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row119_valid : row119.validAt (3^6*257/2^17) := by decide +kernel

private theorem n119 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection191⊆Q)
    (ban : Disjoint Q collection181) : False :=
  exclude_at row119 h inc ban row119_valid

private def row118 : BoundRow :=
  ⟨collection199, collection167, (∅ : Finset ℕ), ({191,16381,74167,1237273,33554167} : Finset ℕ), ({2,3,5,7,29,461,1381} : Finset ℕ), 6, 0, 2, 80056818, 30, (fun q : ℕ => if q=191 then 940868133 else if q=16381 then 940868133 else if q=74167 then 940868133 else if q=1237273 then 940868133 else if q=33554167 then 940868133 else 2), [191,16381,74167,1237273,33554167]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row118_valid : row118.validAt (3^6*257/2^17) := by decide +kernel

private theorem n118 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection199⊆Q)
    (ban : Disjoint Q collection167) : False :=
  exclude_at row118 h inc ban row118_valid

private theorem n117 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection191⊆Q)
    (ban : Disjoint Q collection167) : False := by
  by_cases isMember : 33554167∈Q
  · apply n118 h ?_ ban
    rw [show collection199=insert 33554167 collection191 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n119 h inc
    rw [show collection181=insert 33554167 collection167 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row116 : BoundRow :=
  ⟨collection198, collection147, (∅ : Finset ℕ), ({191,74167,1237273,4194271,33548287} : Finset ℕ), ({2,3,5,7,29,229} : Finset ℕ), 6, 0, 2, 80090309, 30, (fun q : ℕ => if q=191 then 941330760 else if q=74167 then 941330760 else if q=1237273 then 941330760 else if q=4194271 then 941330760 else if q=33548287 then 941330760 else 2), [191,74167,1237273,4194271,33548287]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row116_valid : row116.validAt (3^6*257/2^17) := by decide +kernel

private theorem n116 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection198⊆Q)
    (ban : Disjoint Q collection147) : False :=
  exclude_at row116 h inc ban row116_valid

private theorem n115 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection191⊆Q)
    (ban : Disjoint Q collection147) : False := by
  by_cases isMember : 33548287∈Q
  · apply n116 h ?_ ban
    rw [show collection198=insert 33548287 collection191 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n117 h inc
    rw [show collection167=insert 33548287 collection147 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n114 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection185⊆Q)
    (ban : Disjoint Q collection147) : False := by
  by_cases isMember : 4194271∈Q
  · apply n115 h ?_ ban
    rw [show collection191=insert 4194271 collection185 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n120 h inc
    rw [show collection166=insert 4194271 collection147 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n113 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection172⊆Q)
    (ban : Disjoint Q collection147) : False := by
  by_cases isMember : 1237273∈Q
  · apply n114 h ?_ ban
    rw [show collection185=insert 1237273 collection172 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n121 h inc
    rw [show collection165=insert 1237273 collection147 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n112 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection153⊆Q)
    (ban : Disjoint Q collection147) : False := by
  by_cases isMember : 618637∈Q
  · apply n113 h ?_ ban
    rw [show collection172=insert 618637 collection153 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n122 h inc
    rw [show collection164=insert 618637 collection147 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row111 : BoundRow :=
  ⟨collection171, collection109, (∅ : Finset ℕ), ({191,1093,16381,74167,131071,579583} : Finset ℕ), ({2,3,5,7,11,13,37,233} : Finset ℕ), 6, 0, 2, 1020385, 25, (fun q : ℕ => if q=191 then 20378525 else if q=1093 then 20378525 else if q=16381 then 20378525 else if q=74167 then 20378525 else if q=131071 then 6710834 else if q=579583 then 6954995 else 2), [191,1093,16381,74167,131071,579583]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row111_valid : row111.validAt (3^6*257/2^17) := by decide +kernel

private theorem n111 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection171⊆Q)
    (ban : Disjoint Q collection109) : False :=
  exclude_at row111 h inc ban row111_valid

private theorem n110 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection153⊆Q)
    (ban : Disjoint Q collection109) : False := by
  by_cases isMember : 579583∈Q
  · apply n111 h ?_ ban
    rw [show collection171=insert 579583 collection153 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n112 h inc
    rw [show collection147=insert 579583 collection109 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row109 : BoundRow :=
  ⟨collection170, collection110, (∅ : Finset ℕ), ({191,283,1093,16381,74167,131071,524287} : Finset ℕ), ({2,3,5,7,11,13,19,37,167,233} : Finset ℕ), 6, 0, 2, 1253057, 25, (fun q : ℕ => if q=191 then 24088660 else if q=283 then 24088660 else if q=1093 then 24088660 else if q=16381 then 24088660 else if q=74167 then 24088660 else if q=131071 then 6710834 else if q=524287 then 24088660 else 2), [191,283,1093,16381,74167,131071,524287]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row109_valid : row109.validAt (3^6*257/2^17) := by decide +kernel

private theorem n109 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection170⊆Q)
    (ban : Disjoint Q collection110) : False :=
  exclude_at row109 h inc ban row109_valid

private def row108 : BoundRow :=
  ⟨collection184, collection111, (∅ : Finset ℕ), ({191,16381,74167,131071,524287,2474551} : Finset ℕ), ({2,3,5,7,19,71,1447} : Finset ℕ), 6, 0, 2, 2538493, 25, (fun q : ℕ => if q=191 then 31989905 else if q=16381 then 31989905 else if q=74167 then 31989905 else if q=131071 then 31989905 else if q=524287 then 25165775 else if q=2474551 then 31989905 else 2), [191,16381,74167,131071,524287,2474551]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row108_valid : row108.validAt (3^6*257/2^17) := by decide +kernel

private theorem n108 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection184⊆Q)
    (ban : Disjoint Q collection111) : False :=
  exclude_at row108 h inc ban row108_valid

private def row107 : BoundRow :=
  ⟨collection190, collection112, (∅ : Finset ℕ), ({191,16381,74167,524287,2474551,4194271} : Finset ℕ), ({2,3,5,7,41,1447} : Finset ℕ), 6, 0, 2, 6430294, 29, (fun q : ℕ => if q=191 then 56663587 else if q=16381 then 33548287 else if q=74167 then 315741828 else if q=524287 then 315741828 else if q=2474551 then 315741828 else if q=4194271 then 50331251 else 2), [191,16381,74167,524287,2474551,4194271]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row107_valid : row107.validAt (3^6*257/2^17) := by decide +kernel

private theorem n107 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection190⊆Q)
    (ban : Disjoint Q collection112) : False :=
  exclude_at row107 h inc ban row107_valid

private def row106 : BoundRow :=
  ⟨collection197, collection113, (∅ : Finset ℕ), ({191,16381,74167,2474551,4194271,16777183} : Finset ℕ), ({2,3,5,7,19,41,1381,1447} : Finset ℕ), 6, 0, 2, 10426539, 29, (fun q : ℕ => if q=191 then 56663587 else if q=16381 then 472463544 else if q=74167 then 472463544 else if q=2474551 then 316742527 else if q=4194271 then 50331251 else if q=16777183 then 472463544 else 2), [191,16381,74167,2474551,4194271,16777183]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row106_valid : row106.validAt (3^6*257/2^17) := by decide +kernel

private theorem n106 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection197⊆Q)
    (ban : Disjoint Q collection113) : False :=
  exclude_at row106 h inc ban row106_valid

private def row105 : BoundRow :=
  ⟨collection206, collection114, (∅ : Finset ℕ), ({191,74167,2474551,4194271,16777183,33548287} : Finset ℕ), ({2,3,5,7,19,41,229,397,1447} : Finset ℕ), 6, 0, 2, 15128291, 29, (fun q : ℕ => if q=191 then 56663587 else if q=74167 then 353538735 else if q=2474551 then 316742527 else if q=4194271 then 353538735 else if q=16777183 then 353538735 else if q=33548287 then 353538735 else 2), [191,74167,2474551,4194271,16777183,33548287]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row105_valid : row105.validAt (3^6*257/2^17) := by decide +kernel

private theorem n105 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection206⊆Q)
    (ban : Disjoint Q collection114) : False :=
  exclude_at row105 h inc ban row105_valid

private def row104 : BoundRow :=
  ⟨collection208, collection115, (∅ : Finset ℕ), ({191,74167,2474551,16777183,33548287,33554167} : Finset ℕ), ({2,3,5,7,11,17,19,41,397} : Finset ℕ), 6, 0, 2, 27549152, 29, (fun q : ℕ => if q=191 then 355595590 else if q=74167 then 355595590 else if q=2474551 then 316742527 else if q=16777183 then 355595590 else if q=33548287 then 355595590 else if q=33554167 then 355595590 else 2), [191,74167,2474551,16777183,33548287,33554167]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row104_valid : row104.validAt (3^6*257/2^17) := by decide +kernel

private theorem n104 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection208⊆Q)
    (ban : Disjoint Q collection115) : False :=
  exclude_at row104 h inc ban row104_valid

private def row103 : BoundRow :=
  ⟨collection210, collection116, (∅ : Finset ℕ), ({2474551,16777183,33548287,33554167,56663587} : Finset ℕ), ({2,3,5,7,17,19,397} : Finset ℕ), 6, 0, 2, 53617177, 30, (fun q : ℕ => if q=2474551 then 316742527 else if q=16777183 then 763809500 else if q=33548287 then 763809500 else if q=33554167 then 763809500 else if q=56663587 then 763809500 else 2), [2474551,16777183,33548287,33554167,56663587]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row103_valid : row103.validAt (3^6*257/2^17) := by decide +kernel

private theorem n103 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection210⊆Q)
    (ban : Disjoint Q collection116) : False :=
  exclude_at row103 h inc ban row103_valid

private def row102 : BoundRow :=
  ⟨collection212, collection76, (∅ : Finset ℕ), ({2474551,16777183,33548287,33554167,113327173} : Finset ℕ), ({2,3,5,7,17,19,1483} : Finset ℕ), 6, 0, 2, 101763251, 34, (fun q : ℕ => if q=2474551 then 316742527 else if q=16777183 then 14704673206 else if q=33548287 then 14704673206 else if q=33554167 then 1610600015 else if q=113327173 then 14704673206 else 2), [2474551,16777183,33548287,33554167,113327173]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row102_valid : row102.validAt (3^6*257/2^17) := by decide +kernel

private theorem n102 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection212⊆Q)
    (ban : Disjoint Q collection76) : False :=
  exclude_at row102 h inc ban row102_valid

private theorem n101 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection210⊆Q)
    (ban : Disjoint Q collection76) : False := by
  by_cases isMember : 113327173∈Q
  · apply n102 h ?_ ban
    rw [show collection212=insert 113327173 collection210 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n103 h inc
    rw [show collection116=insert 113327173 collection76 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n100 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection208⊆Q)
    (ban : Disjoint Q collection76) : False := by
  by_cases isMember : 56663587∈Q
  · apply n101 h ?_ ban
    rw [show collection210=insert 56663587 collection208 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n104 h inc
    rw [show collection115=insert 56663587 collection76 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n99 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection206⊆Q)
    (ban : Disjoint Q collection76) : False := by
  by_cases isMember : 33554167∈Q
  · apply n100 h ?_ ban
    rw [show collection208=insert 33554167 collection206 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n105 h inc
    rw [show collection114=insert 33554167 collection76 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n98 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection197⊆Q)
    (ban : Disjoint Q collection76) : False := by
  by_cases isMember : 33548287∈Q
  · apply n99 h ?_ ban
    rw [show collection206=insert 33548287 collection197 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n106 h inc
    rw [show collection113=insert 33548287 collection76 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n97 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection190⊆Q)
    (ban : Disjoint Q collection76) : False := by
  by_cases isMember : 16777183∈Q
  · apply n98 h ?_ ban
    rw [show collection197=insert 16777183 collection190 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n107 h inc
    rw [show collection112=insert 16777183 collection76 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n96 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection184⊆Q)
    (ban : Disjoint Q collection76) : False := by
  by_cases isMember : 4194271∈Q
  · apply n97 h ?_ ban
    rw [show collection190=insert 4194271 collection184 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n108 h inc
    rw [show collection111=insert 4194271 collection76 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n95 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection170⊆Q)
    (ban : Disjoint Q collection76) : False := by
  by_cases isMember : 2474551∈Q
  · apply n96 h ?_ ban
    rw [show collection184=insert 2474551 collection170 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n109 h inc
    rw [show collection110=insert 2474551 collection76 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n94 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection153⊆Q)
    (ban : Disjoint Q collection76) : False := by
  by_cases isMember : 524287∈Q
  · apply n95 h ?_ ban
    rw [show collection170=insert 524287 collection153 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n110 h inc
    rw [show collection109=insert 524287 collection76 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n93 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection134⊆Q)
    (ban : Disjoint Q collection76) : False := by
  by_cases isMember : 131071∈Q
  · apply n94 h ?_ ban
    rw [show collection153=insert 131071 collection134 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n123 h inc
    rw [show collection108=insert 131071 collection76 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n92 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection93⊆Q)
    (ban : Disjoint Q collection76) : False := by
  by_cases isMember : 74167∈Q
  · apply n93 h ?_ ban
    rw [show collection134=insert 74167 collection93 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n126 h inc
    rw [show collection107=insert 74167 collection76 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row91 : BoundRow :=
  ⟨collection133, collection117, ({524287} : Finset ℕ), ({73,191,1093,16381,71881} : Finset ℕ), ({2,3,5,7,11,13,19,31,37,47,131,227,233} : Finset ℕ), 6, 0, 2, 100948, 28, (fun q : ℕ => if q=73 then 334631 else if q=191 then 186779526 else if q=1093 then 186779526 else if q=16381 then 33548287 else if q=71881 then 63090979 else 2), [73,191,1093,16381,71881]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row91_valid : row91.validAt (3^6*257/2^17) := by decide +kernel

private theorem n91 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection133⊆Q)
    (ban : Disjoint Q collection117) : False :=
  exclude_at row91 h inc ban row91_valid

private def row90 : BoundRow :=
  ⟨collection152, collection118, (∅ : Finset ℕ), ({191,1093,16381,71881,149503} : Finset ℕ), ({3,5,7,11,19,23,227,233} : Finset ℕ), 6, 0, 2, 310826, 22, (fun q : ℕ => if q=191 then 3110070 else if q=1093 then 3110070 else if q=16381 then 3110070 else if q=71881 then 3110070 else if q=149503 then 3110070 else 2), [191,1093,16381,71881,149503]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row90_valid : row90.validAt (3^6*257/2^17) := by decide +kernel

private theorem n90 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection152⊆Q)
    (ban : Disjoint Q collection118) : False :=
  exclude_at row90 h inc ban row90_valid

private def row89 : BoundRow :=
  ⟨collection169, collection119, (∅ : Finset ℕ), ({191,1093,16381,71881,149503,524287} : Finset ℕ), ({2,3,5,7,13,23,37,227,233} : Finset ℕ), 6, 0, 2, 763431, 24, (fun q : ℕ => if q=191 then 9174232 else if q=1093 then 9174232 else if q=16381 then 9174232 else if q=71881 then 9174232 else if q=149503 then 9174232 else if q=524287 then 9174232 else 2), [191,1093,16381,71881,149503,524287]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row89_valid : row89.validAt (3^6*257/2^17) := by decide +kernel

private theorem n89 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection169⊆Q)
    (ban : Disjoint Q collection119) : False :=
  exclude_at row89 h inc ban row89_valid

private def row88 : BoundRow :=
  ⟨collection183, collection77, (∅ : Finset ℕ), ({191,1093,16381,71881,149503,1048573} : Finset ℕ), ({2,3,5,7,11,13,47} : Finset ℕ), 6, 0, 2, 2807430, 26, (fun q : ℕ => if q=191 then 33930587 else if q=1093 then 33930587 else if q=16381 then 33548287 else if q=71881 then 33930587 else if q=149503 then 33930587 else if q=1048573 then 33930587 else 2), [191,1093,16381,71881,149503,1048573]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row88_valid : row88.validAt (3^6*257/2^17) := by decide +kernel

private theorem n88 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection183⊆Q)
    (ban : Disjoint Q collection77) : False :=
  exclude_at row88 h inc ban row88_valid

private theorem n87 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection169⊆Q)
    (ban : Disjoint Q collection77) : False := by
  by_cases isMember : 1048573∈Q
  · apply n88 h ?_ ban
    rw [show collection183=insert 1048573 collection169 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n89 h inc
    rw [show collection119=insert 1048573 collection77 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n86 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection152⊆Q)
    (ban : Disjoint Q collection77) : False := by
  by_cases isMember : 524287∈Q
  · apply n87 h ?_ ban
    rw [show collection169=insert 524287 collection152 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n90 h inc
    rw [show collection118=insert 524287 collection77 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n85 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection133⊆Q)
    (ban : Disjoint Q collection77) : False := by
  by_cases isMember : 149503∈Q
  · apply n86 h ?_ ban
    rw [show collection152=insert 149503 collection133 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n91 h inc
    rw [show collection117=insert 149503 collection77 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row84 : BoundRow :=
  ⟨collection151, collection78, (∅ : Finset ℕ), ({73,191,1093,16381,71881,131071} : Finset ℕ), ({2,3,5,7,11,13,19,37,47,227,233,431} : Finset ℕ), 6, 0, 2, 439249, 24, (fun q : ℕ => if q=73 then 1529745 else if q=191 then 11952574 else if q=1093 then 11952574 else if q=16381 then 11952574 else if q=71881 then 11952574 else if q=131071 then 6710834 else 2), [73,191,1093,16381,71881,131071]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row84_valid : row84.validAt (3^6*257/2^17) := by decide +kernel

private theorem n84 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection151⊆Q)
    (ban : Disjoint Q collection78) : False :=
  exclude_at row84 h inc ban row84_valid

private def row83 : BoundRow :=
  ⟨collection168, collection79, (∅ : Finset ℕ), ({73,191,1093,16381,71881,131071,524287} : Finset ℕ), ({2,3,5,7,11,13,29,47,71,461,541,1433} : Finset ℕ), 6, 0, 2, 2708139, 26, (fun q : ℕ => if q=73 then 43800884 else if q=191 then 43800884 else if q=1093 then 43800884 else if q=16381 then 33548287 else if q=71881 then 43800884 else if q=131071 then 43800884 else if q=524287 then 25165775 else 2), [73,191,1093,16381,71881,131071,524287]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row83_valid : row83.validAt (3^6*257/2^17) := by decide +kernel

private theorem n83 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection168⊆Q)
    (ban : Disjoint Q collection79) : False :=
  exclude_at row83 h inc ban row83_valid

private def row82 : BoundRow :=
  ⟨collection182, collection120, (∅ : Finset ℕ), ({73,191,1093,16381,71881,524287,4194271} : Finset ℕ), ({2,3,5,7,11,13,47,239,461,541,1381,1433} : Finset ℕ), 6, 0, 2, 7643115, 29, (fun q : ℕ => if q=73 then 57409535 else if q=191 then 352428617 else if q=1093 then 352428617 else if q=16381 then 352428617 else if q=71881 then 63090979 else if q=524287 then 352428617 else if q=4194271 then 50331251 else 2), [73,191,1093,16381,71881,524287,4194271]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row82_valid : row82.validAt (3^6*257/2^17) := by decide +kernel

private theorem n82 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection182⊆Q)
    (ban : Disjoint Q collection120) : False :=
  exclude_at row82 h inc ban row82_valid

private def row81 : BoundRow :=
  ⟨collection189, collection121, (∅ : Finset ℕ), ({73,191,1093,71881,524287,4194271,33548287} : Finset ℕ), ({2,3,5,7,11,13,229,397,461,1433} : Finset ℕ), 6, 0, 2, 9898156, 29, (fun q : ℕ => if q=73 then 57409535 else if q=191 then 306479641 else if q=1093 then 306479641 else if q=71881 then 63090979 else if q=524287 then 306479641 else if q=4194271 then 306479641 else if q=33548287 then 306479641 else 2), [73,191,1093,71881,524287,4194271,33548287]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row81_valid : row81.validAt (3^6*257/2^17) := by decide +kernel

private theorem n81 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection189⊆Q)
    (ban : Disjoint Q collection121) : False :=
  exclude_at row81 h inc ban row81_valid

private def row80 : BoundRow :=
  ⟨collection196, collection122, (∅ : Finset ℕ), ({73,191,1093,71881,524287,33548287,33554167} : Finset ℕ), ({2,3,5,7,11,13,17,239,397,461,3467} : Finset ℕ), 6, 0, 2, 14039746, 29, (fun q : ℕ => if q=73 then 57409535 else if q=191 then 347561230 else if q=1093 then 347561230 else if q=71881 then 347561230 else if q=524287 then 347561230 else if q=33548287 then 347561230 else if q=33554167 then 347561230 else 2), [73,191,1093,71881,524287,33548287,33554167]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row80_valid : row80.validAt (3^6*257/2^17) := by decide +kernel

private theorem n80 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection196⊆Q)
    (ban : Disjoint Q collection122) : False :=
  exclude_at row80 h inc ban row80_valid

private def row79 : BoundRow :=
  ⟨collection205, collection80, (∅ : Finset ℕ), ({73,191,1093,524287,33548287,33554167,36803071} : Finset ℕ), ({2,3,5,7,11,17,19,41,239,397,1277,1483} : Finset ℕ), 6, 0, 2, 22699047, 31, (fun q : ℕ => if q=73 then 57409535 else if q=191 then 1635892231 else if q=1093 then 1635892231 else if q=524287 then 1635892231 else if q=33548287 then 1635892231 else if q=33554167 then 1610600015 else if q=36803071 then 1635892231 else 2), [73,191,1093,524287,33548287,33554167,36803071]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row79_valid : row79.validAt (3^6*257/2^17) := by decide +kernel

private theorem n79 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection205⊆Q)
    (ban : Disjoint Q collection80) : False :=
  exclude_at row79 h inc ban row79_valid

private theorem n78 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection196⊆Q)
    (ban : Disjoint Q collection80) : False := by
  by_cases isMember : 36803071∈Q
  · apply n79 h ?_ ban
    rw [show collection205=insert 36803071 collection196 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n80 h inc
    rw [show collection122=insert 36803071 collection80 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n77 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection189⊆Q)
    (ban : Disjoint Q collection80) : False := by
  by_cases isMember : 33554167∈Q
  · apply n78 h ?_ ban
    rw [show collection196=insert 33554167 collection189 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n81 h inc
    rw [show collection121=insert 33554167 collection80 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n76 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection182⊆Q)
    (ban : Disjoint Q collection80) : False := by
  by_cases isMember : 33548287∈Q
  · apply n77 h ?_ ban
    rw [show collection189=insert 33548287 collection182 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n82 h inc
    rw [show collection120=insert 33548287 collection80 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row75 : BoundRow :=
  ⟨collection188, collection123, (∅ : Finset ℕ), ({73,191,1093,16381,71881,4194271,16777183} : Finset ℕ), ({2,3,5,7,11,13,17,19,23,31,97,229,239,461,1277,1381,7247} : Finset ℕ), 6, 0, 2, 14038646, 33, (fun q : ℕ => if q=73 then 57409535 else if q=191 then 1318010015 else if q=1093 then 6087463814 else if q=16381 then 6087463814 else if q=71881 then 63090979 else if q=4194271 then 6087463814 else if q=16777183 then 6087463814 else 2), [73,191,1093,16381,71881,4194271,16777183]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row75_valid : row75.validAt (3^6*257/2^17) := by decide +kernel

private theorem n75 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection188⊆Q)
    (ban : Disjoint Q collection123) : False :=
  exclude_at row75 h inc ban row75_valid

private def row74 : BoundRow :=
  ⟨collection195, collection124, (∅ : Finset ℕ), ({73,191,1093,16381,71881,16777183,33554167} : Finset ℕ), ({2,3,5,7,11,13,17,19,23,239,401,461,1277,1381,3467,7247} : Finset ℕ), 6, 0, 2, 24137461, 32, (fun q : ℕ => if q=73 then 57409535 else if q=191 then 1318010015 else if q=1093 then 4060710269 else if q=16381 then 4060710269 else if q=71881 then 4060710269 else if q=16777183 then 4060710269 else if q=33554167 then 1610600015 else 2), [73,191,1093,16381,71881,16777183,33554167]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row74_valid : row74.validAt (3^6*257/2^17) := by decide +kernel

private theorem n74 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection195⊆Q)
    (ban : Disjoint Q collection124) : False :=
  exclude_at row74 h inc ban row74_valid

private def row73 : BoundRow :=
  ⟨collection204, collection81, (∅ : Finset ℕ), ({73,191,1093,16381,16777183,33554167,36803071} : Finset ℕ), ({2,3,5,7,11,17,19,37,41,239,461,1277,1381,7247} : Finset ℕ), 6, 0, 2, 70137387, 32, (fun q : ℕ => if q=73 then 229596095 else if q=191 then 4094397672 else if q=1093 then 4094397672 else if q=16381 then 4094397672 else if q=16777183 then 4094397672 else if q=33554167 then 1610600015 else if q=36803071 then 4094397672 else 2), [73,191,1093,16381,16777183,33554167,36803071]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row73_valid : row73.validAt (3^6*257/2^17) := by decide +kernel

private theorem n73 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection204⊆Q)
    (ban : Disjoint Q collection81) : False :=
  exclude_at row73 h inc ban row73_valid

private theorem n72 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection195⊆Q)
    (ban : Disjoint Q collection81) : False := by
  by_cases isMember : 36803071∈Q
  · apply n73 h ?_ ban
    rw [show collection204=insert 36803071 collection195 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n74 h inc
    rw [show collection124=insert 36803071 collection81 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n71 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection188⊆Q)
    (ban : Disjoint Q collection81) : False := by
  by_cases isMember : 33554167∈Q
  · apply n72 h ?_ ban
    rw [show collection195=insert 33554167 collection188 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n75 h inc
    rw [show collection123=insert 33554167 collection81 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row70 : BoundRow :=
  ⟨collection194, collection125, (∅ : Finset ℕ), ({73,191,1093,71881,4194271,16777183,33548287} : Finset ℕ), ({2,3,5,7,11,13,19,23,31,229,239,397,1277,1483,3467} : Finset ℕ), 6, 0, 2, 24140505, 32, (fun q : ℕ => if q=73 then 57409535 else if q=191 then 1318010015 else if q=1093 then 3118520836 else if q=71881 then 3118520836 else if q=4194271 then 3118520836 else if q=16777183 then 3118520836 else if q=33548287 then 3118520836 else 2), [73,191,1093,71881,4194271,16777183,33548287]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row70_valid : row70.validAt (3^6*257/2^17) := by decide +kernel

private theorem n70 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection194⊆Q)
    (ban : Disjoint Q collection125) : False :=
  exclude_at row70 h inc ban row70_valid

private def row69 : BoundRow :=
  ⟨collection203, collection82, (∅ : Finset ℕ), ({73,191,1093,4194271,16777183,33548287,36803071} : Finset ℕ), ({2,3,5,7,11,17,19,41,229,239,1277,5861} : Finset ℕ), 6, 0, 2, 70163092, 31, (fun q : ℕ => if q=73 then 1129956181 else if q=191 then 1129956181 else if q=1093 then 1129956181 else if q=4194271 then 1129956181 else if q=16777183 then 1129956181 else if q=33548287 then 1129956181 else if q=36803071 then 1129956181 else 2), [73,191,1093,4194271,16777183,33548287,36803071]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row69_valid : row69.validAt (3^6*257/2^17) := by decide +kernel

private theorem n69 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection203⊆Q)
    (ban : Disjoint Q collection82) : False :=
  exclude_at row69 h inc ban row69_valid

private theorem n68 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection194⊆Q)
    (ban : Disjoint Q collection82) : False := by
  by_cases isMember : 36803071∈Q
  · apply n69 h ?_ ban
    rw [show collection203=insert 36803071 collection194 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n70 h inc
    rw [show collection125=insert 36803071 collection82 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row67 : BoundRow :=
  ⟨collection202, collection56, (∅ : Finset ℕ), ({73,191,1093,71881,16777183,33548287,33554167} : Finset ℕ), ({2,3,5,11,13,17,19,23,43,239,1277,3467,5861} : Finset ℕ), 6, 0, 2, 86046706, 31, (fun q : ℕ => if q=73 then 1456043911 else if q=191 then 1318010015 else if q=1093 then 1456043911 else if q=71881 then 1456043911 else if q=16777183 then 1456043911 else if q=33548287 then 1456043911 else if q=33554167 then 1456043911 else 2), [73,191,1093,71881,16777183,33548287,33554167]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row67_valid : row67.validAt (3^6*257/2^17) := by decide +kernel

private theorem n67 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection202⊆Q)
    (ban : Disjoint Q collection56) : False :=
  exclude_at row67 h inc ban row67_valid

private theorem n66 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection194⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 33554167∈Q
  · apply n67 h ?_ ban
    rw [show collection202=insert 33554167 collection194 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n68 h inc
    rw [show collection82=insert 33554167 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n65 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection188⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 33548287∈Q
  · apply n66 h ?_ ban
    rw [show collection194=insert 33548287 collection188 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n71 h inc
    rw [show collection81=insert 33548287 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n64 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection182⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 16777183∈Q
  · apply n65 h ?_ ban
    rw [show collection188=insert 16777183 collection182 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n76 h inc
    rw [show collection80=insert 16777183 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n63 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection168⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 4194271∈Q
  · apply n64 h ?_ ban
    rw [show collection182=insert 4194271 collection168 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n83 h inc
    rw [show collection79=insert 4194271 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n62 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection151⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 524287∈Q
  · apply n63 h ?_ ban
    rw [show collection168=insert 524287 collection151 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n84 h inc
    rw [show collection78=insert 524287 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n61 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection133⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 131071∈Q
  · apply n62 h ?_ ban
    rw [show collection151=insert 131071 collection133 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n85 h inc
    rw [show collection77=insert 131071 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n60 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection93⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 71881∈Q
  · apply n61 h ?_ ban
    rw [show collection133=insert 71881 collection93 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n92 h inc
    rw [show collection76=insert 71881 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n59 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection65⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 16381∈Q
  · apply n60 h ?_ ban
    rw [show collection93=insert 16381 collection65 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n159 h inc
    rw [show collection75=insert 16381 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n58 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection55⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 8191∈Q
  · apply n59 h ?_ ban
    rw [show collection65=insert 8191 collection55 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n164 h inc
    rw [show collection74=insert 8191 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n57 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection50⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 1093∈Q
  · apply n58 h ?_ ban
    rw [show collection55=insert 1093 collection50 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n165 h inc
    rw [show collection73=insert 1093 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n56 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection45⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 547∈Q
  · apply n57 h ?_ ban
    rw [show collection50=insert 547 collection45 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n166 h inc
    rw [show collection72=insert 547 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n55 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection39⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 283∈Q
  · apply n56 h ?_ ban
    rw [show collection45=insert 283 collection39 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n167 h inc
    rw [show collection71=insert 283 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n54 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection33⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 191∈Q
  · apply n55 h ?_ ban
    rw [show collection39=insert 191 collection33 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n168 h inc
    rw [show collection70=insert 191 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n53 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection25⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 137∈Q
  · apply n54 h ?_ ban
    rw [show collection33=insert 137 collection25 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n173 h inc
    rw [show collection69=insert 137 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n52 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection18⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 127∈Q
  · apply n53 h ?_ ban
    rw [show collection25=insert 127 collection18 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n182 h inc
    rw [show collection68=insert 127 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n51 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection10⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 73∈Q
  · apply n52 h ?_ ban
    rw [show collection18=insert 73 collection10 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n185 h inc
    rw [show collection67=insert 73 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n50 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection6⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 71∈Q
  · apply n51 h ?_ ban
    rw [show collection10=insert 71 collection6 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n188 h inc
    rw [show collection66=insert 71 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row49 : BoundRow :=
  ⟨collection9, collection83, collection2, ({23,37,53} : Finset ℕ), collection3, 6, 1, 266, 27, 9, (fun q : ℕ => if q=23 then 183 else if q=37 then 266 else if q=53 then 211 else 2), [23,37,53]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row49_valid : row49.validAt (3^6*257/2^17) := by decide +kernel

private theorem n49 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection9⊆Q)
    (ban : Disjoint Q collection83) : False :=
  exclude_at row49 h inc ban row49_valid

private def row48 : BoundRow :=
  ⟨collection17, collection84, collection2, ({23,37,53,127} : Finset ℕ), collection13, 6, 1, 351, 35, 10, (fun q : ℕ => if q=23 then 367 else if q=37 then 574 else if q=53 then 211 else if q=127 then 574 else 2), [23,37,53,127]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row48_valid : row48.validAt (3^6*257/2^17) := by decide +kernel

private theorem n48 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection17⊆Q)
    (ban : Disjoint Q collection84) : False :=
  exclude_at row48 h inc ban row48_valid

private def row47 : BoundRow :=
  ⟨collection24, collection57, collection2, ({37,53,127,137} : Finset ℕ), collection4, 6, 0, 2, 48, 10, (fun q : ℕ => if q=37 then 556 else if q=53 then 211 else if q=127 then 556 else if q=137 then 547 else 2), [37,53,127,137]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row47_valid : row47.validAt (3^6*257/2^17) := by decide +kernel

private theorem n47 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection24⊆Q)
    (ban : Disjoint Q collection57) : False :=
  exclude_at row47 h inc ban row47_valid

private theorem n46 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection17⊆Q)
    (ban : Disjoint Q collection57) : False := by
  by_cases isMember : 137∈Q
  · apply n47 h ?_ ban
    rw [show collection24=insert 137 collection17 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n48 h inc
    rw [show collection84=insert 137 collection57 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n45 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection9⊆Q)
    (ban : Disjoint Q collection57) : False := by
  by_cases isMember : 127∈Q
  · apply n46 h ?_ ban
    rw [show collection17=insert 127 collection9 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n49 h inc
    rw [show collection83=insert 127 collection57 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row44 : BoundRow :=
  ⟨collection16, collection85, collection2, ({23,53,73} : Finset ℕ), collection15, 6, 1, 351, 44, 11, (fun q : ℕ => if q=23 then 367 else if q=53 then 211 else if q=73 then 1643 else 2), [23,53,73]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row44_valid : row44.validAt (3^6*257/2^17) := by decide +kernel

private theorem n44 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection16⊆Q)
    (ban : Disjoint Q collection85) : False :=
  exclude_at row44 h inc ban row44_valid

private def row43 : BoundRow :=
  ⟨collection23, collection58, collection2, ({53,73,137} : Finset ℕ), collection4, 6, 0, 2, 66, 11, (fun q : ℕ => if q=53 then 211 else if q=73 then 1393 else if q=137 then 547 else 2), [53,73,137]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row43_valid : row43.validAt (3^6*257/2^17) := by decide +kernel

private theorem n43 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection23⊆Q)
    (ban : Disjoint Q collection58) : False :=
  exclude_at row43 h inc ban row43_valid

private theorem n42 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection16⊆Q)
    (ban : Disjoint Q collection58) : False := by
  by_cases isMember : 137∈Q
  · apply n43 h ?_ ban
    rw [show collection23=insert 137 collection16 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n44 h inc
    rw [show collection85=insert 137 collection58 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row41 : BoundRow :=
  ⟨collection22, collection148, collection2, ({23,53,73,127} : Finset ℕ), collection15, 6, 1, 511, 69, 11, (fun q : ℕ => if q=23 then 367 else if q=53 then 1294 else if q=73 then 1294 else if q=127 then 1294 else 2), [23,53,73,127]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row41_valid : row41.validAt (3^6*257/2^17) := by decide +kernel

private theorem n41 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection22⊆Q)
    (ban : Disjoint Q collection148) : False :=
  exclude_at row41 h inc ban row41_valid

private def row40 : BoundRow :=
  ⟨collection32, collection126, collection2, ({23,73,127,317} : Finset ℕ), collection8, 6, 0, 2, 89, 11, (fun q : ℕ => if q=23 then 367 else if q=73 then 1111 else if q=127 then 1111 else if q=317 then 1111 else 2), [23,73,127,317]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row40_valid : row40.validAt (3^6*257/2^17) := by decide +kernel

private theorem n40 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection32⊆Q)
    (ban : Disjoint Q collection126) : False :=
  exclude_at row40 h inc ban row40_valid

private theorem n39 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection22⊆Q)
    (ban : Disjoint Q collection126) : False := by
  by_cases isMember : 317∈Q
  · apply n40 h ?_ ban
    rw [show collection32=insert 317 collection22 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n41 h inc
    rw [show collection148=insert 317 collection126 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row38 : BoundRow :=
  ⟨collection31, collection127, collection2, ({23,73,127,211} : Finset ℕ), ({2,3,5,7,11,17,19,31} : Finset ℕ), 6, 1, 511, 104, 15, (fun q : ℕ => if q=23 then 1986 else if q=73 then 16421 else if q=127 then 1370 else if q=211 then 722 else 2), [23,73,127,211]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row38_valid : row38.validAt (3^6*257/2^17) := by decide +kernel

private theorem n38 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection31⊆Q)
    (ban : Disjoint Q collection127) : False :=
  exclude_at row38 h inc ban row38_valid

private def row37 : BoundRow :=
  ⟨collection38, collection128, collection2, ({73,127,211,367} : Finset ℕ), ({2,3,5,11,13,17,19,31,37} : Finset ℕ), 6, 1, 7945, 146, 13, (fun q : ℕ => if q=73 then 7945 else if q=127 then 1370 else if q=211 then 722 else if q=367 then 1100 else 2), [73,127,211,367]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row37_valid : row37.validAt (3^6*257/2^17) := by decide +kernel

private theorem n37 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection38⊆Q)
    (ban : Disjoint Q collection128) : False :=
  exclude_at row37 h inc ban row37_valid

private def row36 : BoundRow :=
  ⟨collection44, collection129, collection2, ({73,127,211,367,383} : Finset ℕ), collection14, 6, 0, 2, 237, 13, (fun q : ℕ => if q=73 then 7322 else if q=127 then 7322 else if q=211 then 7322 else if q=367 then 1100 else if q=383 then 1531 else 2), [73,127,211,367,383]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row36_valid : row36.validAt (3^6*257/2^17) := by decide +kernel

private theorem n36 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection44⊆Q)
    (ban : Disjoint Q collection129) : False :=
  exclude_at row36 h inc ban row36_valid

private def row35 : BoundRow :=
  ⟨collection49, collection149, collection2, ({73,127,367,383,421} : Finset ℕ), ({2,3,5,7,11,17,19,29} : Finset ℕ), 6, 0, 2, 544, 16, (fun q : ℕ => if q=73 then 31785 else if q=127 then 45069 else if q=367 then 17615 else if q=383 then 1531 else if q=421 then 45069 else 2), [73,127,367,383,421]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row35_valid : row35.validAt (3^6*257/2^17) := by decide +kernel

private theorem n35 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection49⊆Q)
    (ban : Disjoint Q collection149) : False :=
  exclude_at row35 h inc ban row35_valid

private def row34 : BoundRow :=
  ⟨collection54, collection130, collection2, ({127,367,383,421,9343} : Finset ℕ), ({2,3,5,7,17,19,29,31,41,53,61} : Finset ℕ), 6, 0, 2, 578, 20, (fun q : ℕ => if q=127 then 372871 else if q=367 then 17615 else if q=383 then 1531 else if q=421 then 53887 else if q=9343 then 921268 else 2), [127,367,383,421,9343]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row34_valid : row34.validAt (3^6*257/2^17) := by decide +kernel

private theorem n34 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection54⊆Q)
    (ban : Disjoint Q collection130) : False :=
  exclude_at row34 h inc ban row34_valid

private theorem n33 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection49⊆Q)
    (ban : Disjoint Q collection130) : False := by
  by_cases isMember : 9343∈Q
  · apply n34 h ?_ ban
    rw [show collection54=insert 9343 collection49 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n35 h inc
    rw [show collection149=insert 9343 collection130 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row32 : BoundRow :=
  ⟨collection53, collection86, collection2, ({73,127,383,421,733} : Finset ℕ), ({2,3,5,7,11,17,19,127} : Finset ℕ), 6, 0, 2, 2120, 17, (fun q : ℕ => if q=73 then 16988 else if q=127 then 121282 else if q=383 then 98047 else if q=421 then 53887 else if q=733 then 121282 else 2), [73,127,383,421,733]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row32_valid : row32.validAt (3^6*257/2^17) := by decide +kernel

private theorem n32 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection53⊆Q)
    (ban : Disjoint Q collection86) : False :=
  exclude_at row32 h inc ban row32_valid

private theorem n31 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection49⊆Q)
    (ban : Disjoint Q collection86) : False := by
  by_cases isMember : 733∈Q
  · apply n32 h ?_ ban
    rw [show collection53=insert 733 collection49 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n33 h inc
    rw [show collection130=insert 733 collection86 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n30 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection44⊆Q)
    (ban : Disjoint Q collection86) : False := by
  by_cases isMember : 421∈Q
  · apply n31 h ?_ ban
    rw [show collection49=insert 421 collection44 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n36 h inc
    rw [show collection129=insert 421 collection86 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n29 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection38⊆Q)
    (ban : Disjoint Q collection86) : False := by
  by_cases isMember : 383∈Q
  · apply n30 h ?_ ban
    rw [show collection44=insert 383 collection38 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n37 h inc
    rw [show collection128=insert 383 collection86 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n28 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection31⊆Q)
    (ban : Disjoint Q collection86) : False := by
  by_cases isMember : 367∈Q
  · apply n29 h ?_ ban
    rw [show collection38=insert 367 collection31 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n38 h inc
    rw [show collection127=insert 367 collection86 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n27 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection22⊆Q)
    (ban : Disjoint Q collection86) : False := by
  by_cases isMember : 211∈Q
  · apply n28 h ?_ ban
    rw [show collection31=insert 211 collection22 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n39 h inc
    rw [show collection126=insert 211 collection86 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row26 : BoundRow :=
  ⟨collection30, collection87, collection2, ({23,53,73,127,191} : Finset ℕ), collection8, 6, 0, 2, 110, 12, (fun q : ℕ => if q=23 then 367 else if q=53 then 2403 else if q=73 then 2403 else if q=127 then 2403 else if q=191 then 2403 else 2), [23,53,73,127,191]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row26_valid : row26.validAt (3^6*257/2^17) := by decide +kernel

private theorem n26 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection30⊆Q)
    (ban : Disjoint Q collection87) : False :=
  exclude_at row26 h inc ban row26_valid

private def row25 : BoundRow :=
  ⟨collection37, collection88, collection2, ({23,73,127,191,211} : Finset ℕ), collection14, 6, 0, 2, 231, 14, (fun q : ℕ => if q=23 then 2575 else if q=73 then 11906 else if q=127 then 11906 else if q=191 then 11906 else if q=211 then 722 else 2), [23,73,127,191,211]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row25_valid : row25.validAt (3^6*257/2^17) := by decide +kernel

private theorem n25 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection37⊆Q)
    (ban : Disjoint Q collection88) : False :=
  exclude_at row25 h inc ban row25_valid

private def row24 : BoundRow :=
  ⟨collection43, collection89, collection2, ({73,127,191,211,367} : Finset ℕ), ({3,5,7,17} : Finset ℕ), 6, 0, 2, 627, 13, (fun q : ℕ => if q=73 then 7521 else if q=127 then 7521 else if q=191 then 7521 else if q=211 then 7521 else if q=367 then 7521 else 2), [73,127,191,211,367]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row24_valid : row24.validAt (3^6*257/2^17) := by decide +kernel

private theorem n24 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection43⊆Q)
    (ban : Disjoint Q collection89) : False :=
  exclude_at row24 h inc ban row24_valid

private def row23 : BoundRow :=
  ⟨collection48, collection90, collection1, ({73,127,191,211,733} : Finset ℕ), ({2,3,5,11,17,43,113} : Finset ℕ), 6, 0, 2, 4355, 17, (fun q : ℕ => if q=73 then 16988 else if q=127 then 86240 else if q=191 then 86240 else if q=211 then 86240 else if q=733 then 86240 else 2), [73,127,191,211,733]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row23_valid : row23.validAt (3^6*257/2^17) := by decide +kernel

private theorem n23 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection48⊆Q)
    (ban : Disjoint Q collection90) : False :=
  exclude_at row23 h inc ban row23_valid

private def row22 : BoundRow :=
  ⟨collection52, collection150, collection1, ({73,127,191,211,733,8191} : Finset ℕ), ({2,3,5,7,17,43,103,113} : Finset ℕ), 6, 0, 2, 9302, 18, (fun q : ℕ => if q=73 then 111251 else if q=127 then 93788 else if q=191 then 162884 else if q=211 then 162884 else if q=733 then 162884 else if q=8191 then 162884 else 2), [73,127,191,211,733,8191]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row22_valid : row22.validAt (3^6*257/2^17) := by decide +kernel

private theorem n22 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection52⊆Q)
    (ban : Disjoint Q collection150) : False :=
  exclude_at row22 h inc ban row22_valid

private def row21 : BoundRow :=
  ⟨collection64, collection131, collection1, ({191,211,733,8191,18541} : Finset ℕ), ({2,3,5,7,11,17,23,113} : Finset ℕ), 6, 0, 2, 18670, 19, (fun q : ℕ => if q=191 then 297913 else if q=211 then 297913 else if q=733 then 297913 else if q=8191 then 262111 else if q=18541 then 297913 else 2), [191,211,733,8191,18541]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row21_valid : row21.validAt (3^6*257/2^17) := by decide +kernel

private theorem n21 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection64⊆Q)
    (ban : Disjoint Q collection131) : False :=
  exclude_at row21 h inc ban row21_valid

private theorem n20 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection52⊆Q)
    (ban : Disjoint Q collection131) : False := by
  by_cases isMember : 18541∈Q
  · apply n21 h ?_ ban
    rw [show collection64=insert 18541 collection52 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n22 h inc
    rw [show collection150=insert 18541 collection131 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row19 : BoundRow :=
  ⟨collection63, collection132, collection1, ({73,127,191,211,733,16381} : Finset ℕ), ({2,3,5,7,17,19,31,43,103,113,131,181,193} : Finset ℕ), 6, 0, 2, 21528, 21, (fun q : ℕ => if q=73 then 111251 else if q=127 then 388111 else if q=191 then 1885941 else if q=211 then 1885941 else if q=733 then 1885941 else if q=16381 then 1885941 else 2), [73,127,191,211,733,16381]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row19_valid : row19.validAt (3^6*257/2^17) := by decide +kernel

private theorem n19 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection63⊆Q)
    (ban : Disjoint Q collection132) : False :=
  exclude_at row19 h inc ban row19_valid

private def row18 : BoundRow :=
  ⟨collection92, collection91, collection1, ({73,191,733,16381,53593} : Finset ℕ), ({2,3,5,7,17,19,29,43,103,131,233,1103} : Finset ℕ), 6, 0, 2, 35985, 23, (fun q : ℕ => if q=73 then 261631 else if q=191 then 7482835 else if q=733 then 7482835 else if q=16381 then 7482835 else if q=53593 then 7482835 else 2), [73,191,733,16381,53593]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row18_valid : row18.validAt (3^6*257/2^17) := by decide +kernel

private theorem n18 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection92⊆Q)
    (ban : Disjoint Q collection91) : False :=
  exclude_at row18 h inc ban row18_valid

private theorem n17 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection63⊆Q)
    (ban : Disjoint Q collection91) : False := by
  by_cases isMember : 53593∈Q
  · apply n18 h ?_ ban
    rw [show collection92=insert 53593 collection63 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n19 h inc
    rw [show collection132=insert 53593 collection91 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n16 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection52⊆Q)
    (ban : Disjoint Q collection91) : False := by
  by_cases isMember : 16381∈Q
  · apply n17 h ?_ ban
    rw [show collection63=insert 16381 collection52 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n20 h inc
    rw [show collection131=insert 16381 collection91 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row15 : BoundRow :=
  ⟨collection62, collection59, (∅ : Finset ℕ), ({127,191,211,733,8191,9343} : Finset ℕ), ({2,3,5,7,13,19,23,29,41,61,71,1217,1447} : Finset ℕ), 6, 0, 2, 2145391, 25, (fun q : ℕ => if q=127 then 25847993 else if q=191 then 25847993 else if q=211 then 25847993 else if q=733 then 25847993 else if q=8191 then 25847993 else if q=9343 then 25847993 else 2), [127,191,211,733,8191,9343]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row15_valid : row15.validAt (3^6*257/2^17) := by decide +kernel

private theorem n15 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection62⊆Q)
    (ban : Disjoint Q collection59) : False :=
  exclude_at row15 h inc ban row15_valid

private theorem n14 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection52⊆Q)
    (ban : Disjoint Q collection59) : False := by
  by_cases isMember : 9343∈Q
  · apply n15 h ?_ ban
    rw [show collection62=insert 9343 collection52 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n16 h inc
    rw [show collection91=insert 9343 collection59 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n13 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection48⊆Q)
    (ban : Disjoint Q collection59) : False := by
  by_cases isMember : 8191∈Q
  · apply n14 h ?_ ban
    rw [show collection52=insert 8191 collection48 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n23 h inc
    rw [show collection90=insert 8191 collection59 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n12 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection43⊆Q)
    (ban : Disjoint Q collection59) : False := by
  by_cases isMember : 733∈Q
  · apply n13 h ?_ ban
    rw [show collection48=insert 733 collection43 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n24 h inc
    rw [show collection89=insert 733 collection59 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n11 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection37⊆Q)
    (ban : Disjoint Q collection59) : False := by
  by_cases isMember : 367∈Q
  · apply n12 h ?_ ban
    rw [show collection43=insert 367 collection37 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n25 h inc
    rw [show collection88=insert 367 collection59 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n10 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection30⊆Q)
    (ban : Disjoint Q collection59) : False := by
  by_cases isMember : 211∈Q
  · apply n11 h ?_ ban
    rw [show collection37=insert 211 collection30 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n26 h inc
    rw [show collection87=insert 211 collection59 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n9 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection22⊆Q)
    (ban : Disjoint Q collection59) : False := by
  by_cases isMember : 191∈Q
  · apply n10 h ?_ ban
    rw [show collection30=insert 191 collection22 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n27 h inc
    rw [show collection86=insert 191 collection59 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row8 : BoundRow :=
  ⟨collection29, collection60, collection2, ({53,73,127,137} : Finset ℕ), collection5, 6, 0, 2, 142, 11, (fun q : ℕ => if q=53 then 1954 else if q=73 then 1954 else if q=127 then 1954 else if q=137 then 547 else 2), [53,73,127,137]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row8_valid : row8.validAt (3^6*257/2^17) := by decide +kernel

private theorem n8 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection29⊆Q)
    (ban : Disjoint Q collection60) : False :=
  exclude_at row8 h inc ban row8_valid

private def row7 : BoundRow :=
  ⟨collection36, collection61, collection2, ({73,127,137,211} : Finset ℕ), collection5, 6, 0, 2, 441, 12, (fun q : ℕ => if q=73 then 4001 else if q=127 then 4001 else if q=137 then 4001 else if q=211 then 4001 else 2), [73,127,137,211]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row7_valid : row7.validAt (3^6*257/2^17) := by decide +kernel

private theorem n7 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection36⊆Q)
    (ban : Disjoint Q collection61) : False :=
  exclude_at row7 h inc ban row7_valid

private def row6 : BoundRow :=
  ⟨collection42, collection51, collection2, ({73,127,211,547} : Finset ℕ), ({2,3,5,7,17,23,43,113} : Finset ℕ), 6, 0, 2, 2289, 17, (fun q : ℕ => if q=73 then 16988 else if q=127 then 93788 else if q=211 then 116326 else if q=547 then 116326 else 2), [73,127,211,547]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row6_valid : row6.validAt (3^6*257/2^17) := by decide +kernel

private theorem n6 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection42⊆Q)
    (ban : Disjoint Q collection51) : False :=
  exclude_at row6 h inc ban row6_valid

private theorem n5 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection36⊆Q)
    (ban : Disjoint Q collection51) : False := by
  by_cases isMember : 547∈Q
  · apply n6 h ?_ ban
    rw [show collection42=insert 547 collection36 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n7 h inc
    rw [show collection61=insert 547 collection51 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n4 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection29⊆Q)
    (ban : Disjoint Q collection51) : False := by
  by_cases isMember : 211∈Q
  · apply n5 h ?_ ban
    rw [show collection36=insert 211 collection29 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n8 h inc
    rw [show collection60=insert 211 collection51 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n3 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection22⊆Q)
    (ban : Disjoint Q collection51) : False := by
  by_cases isMember : 137∈Q
  · apply n4 h ?_ ban
    rw [show collection29=insert 137 collection22 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n9 h inc
    rw [show collection59=insert 137 collection51 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n2 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection16⊆Q)
    (ban : Disjoint Q collection51) : False := by
  by_cases isMember : 127∈Q
  · apply n3 h ?_ ban
    rw [show collection22=insert 127 collection16 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n42 h inc
    rw [show collection58=insert 127 collection51 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n1 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection9⊆Q)
    (ban : Disjoint Q collection51) : False := by
  by_cases isMember : 73∈Q
  · apply n2 h ?_ ban
    rw [show collection16=insert 73 collection9 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n45 h inc
    rw [show collection57=insert 73 collection51 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n0 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection6⊆Q)
    (ban : Disjoint Q collection51) : False := by
  by_cases isMember : 53∈Q
  · apply n1 h ?_ ban
    rw [show collection9=insert 53 collection6 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n50 h inc
    rw [show collection56=insert 53 collection51 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

theorem exclusion {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6)
    (inc : ({5,19,23,37} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,7,11,17,31,43,47,67,83,257,331,661} : Finset ℕ)) : False :=
  n0 h (by rw [show collection6=({5,19,23,37} : Finset ℕ) by decide]; exact inc) (by rw [show collection51=({3,7,11,17,31,43,47,67,83,257,331,661} : Finset ℕ) by decide]; exact ban)

end Even37Second

namespace Even37Third
open Finset E5RemainderLeaves E11BalancedNumeric

private def collection1 : Finset ℕ := ({8191,131071,524287} : Finset ℕ)
private def collection2 : Finset ℕ := ({2,3,5,11} : Finset ℕ)
private def collection3 : Finset ℕ := ({5,19,31,37} : Finset ℕ)
private def collection4 : Finset ℕ := ({127,8191,131071,524287} : Finset ℕ)
private def collection5 : Finset ℕ := insert 71 collection3
private def collection6 : Finset ℕ := insert 107 collection3
private def collection7 : Finset ℕ := insert 73 collection5
private def collection8 : Finset ℕ := insert 107 collection5
private def collection9 : Finset ℕ := insert 127 collection7
private def collection10 : Finset ℕ := ({3,7,11,17,23,43,47,53,61,67,83,257,331,661} : Finset ℕ)
private def collection11 : Finset ℕ := insert 71 collection10
private def collection12 : Finset ℕ := insert 107 collection10
private def collection13 : Finset ℕ := insert 107 collection11
private def collection14 : Finset ℕ := insert 73 collection12
private def collection15 : Finset ℕ := insert 127 collection12

private def row10 : BoundRow :=
  ⟨collection3, collection13, collection4, ({31,37} : Finset ℕ), ({2,3,5,7,11,13} : Finset ℕ), 6, 5, 351, 14, 9, (fun q : ℕ => if q=31 then 394 else if q=37 then 128 else 2), [31,37]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row10_valid : row10.validAt (3^6*257/2^17) := by decide +kernel

private theorem n10 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection3⊆Q)
    (ban : Disjoint Q collection13) : False :=
  exclude_at row10 h inc ban row10_valid

private def row9 : BoundRow :=
  ⟨collection6, collection11, collection4, ({31,37,107} : Finset ℕ), collection2, 6, 2, 330, 17, 9, (fun q : ℕ => if q=31 then 330 else if q=37 then 128 else if q=107 then 330 else 2), [31,37,107]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row9_valid : row9.validAt (3^6*257/2^17) := by decide +kernel

private theorem n9 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection6⊆Q)
    (ban : Disjoint Q collection11) : False :=
  exclude_at row9 h inc ban row9_valid

private theorem n8 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection3⊆Q)
    (ban : Disjoint Q collection11) : False := by
  by_cases isMember : 107∈Q
  · apply n9 h ?_ ban
    rw [show collection6=insert 107 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n10 h inc
    rw [show collection13=insert 107 collection11 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row7 : BoundRow :=
  ⟨collection5, collection14, collection4, ({31,37,71} : Finset ℕ), ({2,3,5,11,13} : Finset ℕ), 6, 3, 341, 19, 9, (fun q : ℕ => if q=31 then 341 else if q=37 then 341 else if q=71 then 341 else 2), [31,37,71]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row7_valid : row7.validAt (3^6*257/2^17) := by decide +kernel

private theorem n7 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection5⊆Q)
    (ban : Disjoint Q collection14) : False :=
  exclude_at row7 h inc ban row7_valid

private def row6 : BoundRow :=
  ⟨collection7, collection15, collection1, ({31,71,73} : Finset ℕ), collection2, 6, 3, 322, 26, 9, (fun q : ℕ => if q=31 then 322 else if q=71 then 322 else if q=73 then 322 else 2), [31,71,73]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row6_valid : row6.validAt (3^6*257/2^17) := by decide +kernel

private theorem n6 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection7⊆Q)
    (ban : Disjoint Q collection15) : False :=
  exclude_at row6 h inc ban row6_valid

private def row5 : BoundRow :=
  ⟨collection9, collection12, collection1, ({31,71,73,127} : Finset ℕ), ({2,3,5,7,11,13,19} : Finset ℕ), 6, 3, 351, 33, 10, (fun q : ℕ => if q=31 then 778 else if q=71 then 425 else if q=73 then 778 else if q=127 then 778 else 2), [31,71,73,127]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row5_valid : row5.validAt (3^6*257/2^17) := by decide +kernel

private theorem n5 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection9⊆Q)
    (ban : Disjoint Q collection12) : False :=
  exclude_at row5 h inc ban row5_valid

private theorem n4 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection7⊆Q)
    (ban : Disjoint Q collection12) : False := by
  by_cases isMember : 127∈Q
  · apply n5 h ?_ ban
    rw [show collection9=insert 127 collection7 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n6 h inc
    rw [show collection15=insert 127 collection12 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n3 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection5⊆Q)
    (ban : Disjoint Q collection12) : False := by
  by_cases isMember : 73∈Q
  · apply n4 h ?_ ban
    rw [show collection7=insert 73 collection5 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n7 h inc
    rw [show collection14=insert 73 collection12 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row2 : BoundRow :=
  ⟨collection8, collection10, collection4, ({31,37,71,107} : Finset ℕ), ({2,3,7,13} : Finset ℕ), 6, 0, 2, 23, 10, (fun q : ℕ => if q=31 then 717 else if q=37 then 128 else if q=71 then 425 else if q=107 then 717 else 2), [31,37,71,107]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row2_valid : row2.validAt (3^6*257/2^17) := by decide +kernel

private theorem n2 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection8⊆Q)
    (ban : Disjoint Q collection10) : False :=
  exclude_at row2 h inc ban row2_valid

private theorem n1 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection5⊆Q)
    (ban : Disjoint Q collection10) : False := by
  by_cases isMember : 107∈Q
  · apply n2 h ?_ ban
    rw [show collection8=insert 107 collection5 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n3 h inc
    rw [show collection12=insert 107 collection10 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n0 {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6) (inc : collection3⊆Q)
    (ban : Disjoint Q collection10) : False := by
  by_cases isMember : 71∈Q
  · apply n1 h ?_ ban
    rw [show collection5=insert 71 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n8 h inc
    rw [show collection11=insert 71 collection10 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

theorem exclusion {Q : Finset ℕ} (h : ComponentInputs (3^6*257/2^17) Q 6)
    (inc : ({5,19,31,37} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,7,11,17,23,43,47,53,61,67,83,257,331,661} : Finset ℕ)) : False :=
  n0 h (by rw [show collection3=({5,19,31,37} : Finset ℕ) by decide]; exact inc) (by rw [show collection10=({3,7,11,17,23,43,47,53,61,67,83,257,331,661} : Finset ℕ) by decide]; exact ban)

end Even37Third

open Finset E5RemainderLeaves E11BalancedNumeric

private theorem select_pair (S : Finset ℕ)
    (small : ∀r∈S, r≤61 → r∈({23,31,47,53,61}:Finset ℕ))
    (either : 23∈S ∨ 31∈S) (second : 23∈S → 31∉S → 47∈S)
    (third : 31∈S → 23∉S → 47∈S ∨ 53∈S ∨ 61∈S) :
    ∃p q : ℕ,(p,q)∈([(23,31),(23,47),(31,47),(31,53),(31,61)]:List (ℕ×ℕ)) ∧
      p∈S ∧ (∀r∈S,p≤r) ∧ q∈S.erase p ∧ (∀r∈S.erase p,q≤r) := by
  have pick (p q : ℕ) (pat : (p,q)∈([(23,31),(23,47),(31,47),(31,53),(31,61)]: List (ℕ×ℕ)))
      (hp : p∈S) (hq : q∈S) (lt : p<q) (under : q≤61)
      (blocked : ∀k∈({23,31,47,53,61}:Finset ℕ), k<q → k≠p → k∉S) :
      ∃ p q : ℕ,(p,q)∈([(23,31),(23,47),(31,47),(31,53),(31,61)]:List (ℕ×ℕ)) ∧
        p∈S ∧ (∀r∈S,p≤r) ∧ q∈S.erase p ∧ (∀r∈S.erase p,q≤r) := by
    refine ⟨p,q,pat,hp,?_,mem_erase.mpr ⟨by omega,hq⟩,?_⟩
    · intro r hr
      by_contra! lower
      exact blocked r (small r hr (by omega)) (by omega) (by omega) hr
    · intro r hr
      obtain ⟨neq,hin⟩ := mem_erase.mp hr
      by_contra! lower
      exact blocked r (small r hin (by omega)) lower neq hin
  by_cases h23 : 23∈S
  · by_cases h31 : 31∈S
    · apply pick 23 31 (by decide) h23 h31 (by decide) (by decide)
      intro k hk lt ne inside
      simp only [mem_insert,mem_singleton] at hk
      omega
    · apply pick 23 47 (by decide) h23 (second h23 h31) (by decide) (by decide)
      intro k hk lt ne inside
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl <;> first | omega | contradiction
  · have h31 := either.resolve_left h23
    by_cases h47 : 47∈S
    · apply pick 31 47 (by decide) h31 h47 (by decide) (by decide)
      intro k hk lt ne inside
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl <;> first | omega | contradiction
    · by_cases h53 : 53∈S
      · apply pick 31 53 (by decide) h31 h53 (by decide) (by decide)
        intro k hk lt ne inside
        simp only [mem_insert,mem_singleton] at hk
        rcases hk with rfl|rfl|rfl|rfl|rfl <;> first | omega | contradiction
      · have h61 := ((third h31 h23).resolve_left h47).resolve_left h53
        apply pick 31 61 (by decide) h31 h61 (by decide) (by decide)
        intro k hk lt ne inside
        simp only [mem_insert,mem_singleton] at hk
        rcases hk with rfl|rfl|rfl|rfl|rfl <;> first | omega | contradiction

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem small_pair
    (ex1 : ∀{Q : Finset ℕ}, ComponentInputs (3^6*257/2^17) Q 6 →
      ({5,19,37}:Finset ℕ)⊆Q →
      Disjoint Q ({3,7,11,17,23,31,43,67,83,257,331,661}:Finset ℕ) → False)
    (ex2 : ∀{Q : Finset ℕ}, ComponentInputs (3^6*257/2^17) Q 6 →
      ({5,19,23,37}:Finset ℕ)⊆Q →
      Disjoint Q ({3,7,11,17,31,43,47,67,83,257,331,661}:Finset ℕ) → False)
    (ex3 : ∀{Q : Finset ℕ}, ComponentInputs (3^6*257/2^17) Q 6 →
      ({5,19,31,37}:Finset ℕ)⊆Q →
      Disjoint Q ({3,7,11,17,23,43,47,53,61,67,83,257,331,661}:Finset ℕ) → False)
    (a : ℕ) (T : Finset ℕ) (large : 262≤a)
    (shape : ∀p∈T,p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ))
    (E : (2^a+1)*2^21*(∏p∈T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏p∈T,p))
    (used : ∀p∈T,¬257∣p+1) (charge : (∑p∈T,(p+1).factorization 3)=5) (in37 : 37∈T) :
    let S := T.erase 37
    ∃p q : ℕ,(p,q)∈([(23,31),(23,47),(31,47),(31,53),(31,61)]:List (ℕ×ℕ)) ∧
      p∈S ∧ (∀r∈S,p≤r) ∧ q∈S.erase p ∧ (∀r∈S.erase p,q≤r) := by
  classical
  let Q := insert 5 (insert 19 T)
  have no5 : 5∉T := fun m => (shape 5 m).2.2 (by decide)
  have no19 : 19∉T := fun m => (shape 19 m).2.2 (by decide)
  have no5' : 5∉insert 19 T := by simp [no5]
  have five : 5∈Q := by simp [Q]
  have nineteen : 19∈Q := by simp [Q]
  have thirtyseven : 37∈Q := by simp [Q,in37]
  let D : Finset ℕ := {3,7,11,17,43,67,83,257,331,661}
  have val (p : ℕ) (hp : p∈Q) : p.Prime ∧ p≠2 ∧ p∉D := by
    change p∈insert 5 (insert 19 T) at hp
    rcases mem_insert.mp hp with rfl|inside
    · decide
    rcases mem_insert.mp inside with rfl|ht
    · decide
    have incl : D⊆({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ) := by decide
    exact ⟨(shape p ht).1,(shape p ht).2.1,fun h => (shape p ht).2.2 (incl h)⟩
  have ban : Disjoint Q D := disjoint_left.mpr (fun _ inQ => (val _ inQ).2.2)
  have spent (p : ℕ) (hp : p∈Q) : ¬257∣p+1 := by
    change p∈insert 5 (insert 19 T) at hp
    rcases mem_insert.mp hp with rfl|inside
    · decide
    rcases mem_insert.mp inside with rfl|ht
    · decide
    exact used p ht
  have eq : (2^a+1)*2^18*(∏p∈Q,(p+1))=2^(a+1)*(3^6*257)*(∏p∈Q,p) := by
    calc
      _ = 15*((2^a+1)*2^21*(∏p∈T,(p+1))) := by
        simp only [Q,prod_insert no5',prod_insert no19]
        ring
      _ = 15*(2^(a+1)*(3^5*257*19)*(∏p∈T,p)) := congrArg (15*·) E
      _ = _ := by
        simp only [Q,prod_insert no5',prod_insert no19]
        ring
  have cost : (∑p∈Q,(p+1).factorization 3)≤6 := by
    simp only [Q,sum_insert no5',sum_insert no19,charge]
    decide +kernel
  have profile : ComponentInputs (3^6*257/2^17) Q 6 := by
    refine E11EvenEight.profile large ?_ spent eq cost ?_
    · intro p hp
      have eqD : insert 3 ({7,17,67,83,331,661,257,43,11}:Finset ℕ)=D := by decide
      rw [eqD]
      exact val p hp
    · intro m K K' N P hP hK e
      obtain ⟨down,_,uniq,_,_,square,_,_⟩ :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK e
      exact ⟨down,uniq,square⟩
  have either : 23∈Q ∨ 31∈Q := by
    by_contra! out
    apply ex1 profile (by simp [insert_subset_iff,five,nineteen,thirtyseven])
    rw [show ({3,7,11,17,23,31,43,67,83,257,331,661}:Finset ℕ)=insert 23 (insert 31 D) by decide]
    exact disjoint_insert_right.mpr ⟨out.1,disjoint_insert_right.mpr ⟨out.2,ban⟩⟩
  have second (h23 : 23∈Q) (no31 : 31∉Q) : 47∈Q := by
    by_contra no47
    apply ex2 profile (by simp [insert_subset_iff,five,nineteen,h23,thirtyseven])
    rw [show ({3,7,11,17,31,43,47,67,83,257,331,661}:Finset ℕ)=insert 31 (insert 47 D) by decide]
    exact disjoint_insert_right.mpr ⟨no31,disjoint_insert_right.mpr ⟨no47,ban⟩⟩
  have third (h31 : 31∈Q) (no23 : 23∉Q) : 47∈Q ∨ 53∈Q ∨ 61∈Q := by
    by_contra! ns
    apply ex3 profile (by simp [insert_subset_iff,five,nineteen,h31,thirtyseven])
    rw [show ({3,7,11,17,23,43,47,53,61,67,83,257,331,661}:Finset ℕ)=
        insert 23 (insert 47 (insert 53 (insert 61 D))) by decide]
    exact disjoint_insert_right.mpr ⟨no23,disjoint_insert_right.mpr
      ⟨ns.1,disjoint_insert_right.mpr ⟨ns.2.1,disjoint_insert_right.mpr ⟨ns.2.2,ban⟩⟩⟩⟩
  have noSeven : 7∉Q := fun h => (val 7 h).2.2 (by decide)
  have no13 : 13∉Q := fun h => noSeven (profile.closed 13 h 7 (by decide) (by decide) (by decide) (by decide))
  have no41 : 41∉Q := fun h => noSeven (profile.closed 41 h 7 (by decide) (by decide) (by decide) (by decide))
  have no29 : 29∉Q := by
    intro h
    have := profile.unique 5 five 29 h 19 nineteen (by decide) (by decide)
    omega
  have no59 : 59∉Q := by
    intro h
    have := profile.unique 5 five 59 h 19 nineteen (by decide) (by decide)
    omega
  let S := T.erase 37
  have small (r : ℕ) (hr : r∈S) (bound : r≤61) : r∈({23,31,47,53,61}:Finset ℕ) := by
    obtain ⟨r37,ht⟩ := mem_erase.mp hr
    have inQ : r∈Q := mem_insert_of_mem (mem_insert_of_mem ht)
    have e13 : r≠13 := fun e => no13 (e ▸ inQ)
    have e41 : r≠41 := fun e => no41 (e ▸ inQ)
    have e29 : r≠29 := fun e => no29 (e ▸ inQ)
    have e59 : r≠59 := fun e => no59 (e ▸ inQ)
    have finite : ∀i:Fin 62, i.val.Prime → i.val≠2 →
        i.val∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ) → i.val≠37 →
        i.val∈({13,23,29,31,41,47,53,59,61}:Finset ℕ) := by decide +kernel
    have opts := finite ⟨r,by omega⟩ (shape r ht).1 (shape r ht).2.1 (shape r ht).2.2 r37
    simp only [mem_insert,mem_singleton] at opts ⊢
    omega
  have transfer {r : ℕ} (h5 : r≠5) (h19 : r≠19) (h37 : r≠37) : r∈Q ↔ r∈S := by
    simp [Q,S,h5,h19,h37]
  have t23 := @transfer 23 (by decide) (by decide) (by decide)
  have t31 := @transfer 31 (by decide) (by decide) (by decide)
  have t47 := @transfer 47 (by decide) (by decide) (by decide)
  have t53 := @transfer 53 (by decide) (by decide) (by decide)
  have t61 := @transfer 61 (by decide) (by decide) (by decide)
  apply select_pair S small
  · simpa only [t23,t31] using either
  · simpa only [t23,t31,t47] using second
  · simpa only [t23,t31,t47,t53,t61] using third

end Even37Cert

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1.H1 :=
  Even37Cert.small_pair Even37Cert.Even37First.exclusion Even37Cert.Even37Second.exclusion Even37Cert.Even37Third.exclusion
