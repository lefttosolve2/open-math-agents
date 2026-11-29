import OMAStatements.S_oeis_a276204

/- OEIS A276204: conjectures of Michal Urbanski. Lean statement: Sudharsan Rajendiran.
Proof developed with Hermes. See bundle/oeis-a276204 on my-other-github-account/open-math-agents. -/
namespace OMA.S_oeis_a276204

private def tag (n h : ℕ) : ℕ :=
  if n = 0 then 0 else if n % 3 = 2 then h+1 else tag (n/3) (h+1)
termination_by n

private theorem tagLarge (n h : ℕ) : tag n h = 0 ∨ h < tag n h := by
  rw [tag]; split <;> try omega
  split <;> try omega
  have := tagLarge (n/3) (h+1)
  omega
termination_by n

private theorem tagStep (n h : ℕ) : tag n h = if n%3=2 then h+1 else tag (n/3) (h+1) := by
  by_cases e : n = 0
  · subst n; simp [tag]
  · rw [tag]; simp [e]

private theorem safeAP (w : ℕ → ℕ) (w0 : w 0 = 0) (inc : StrictMono w)
    (noSum : ∀ i j r, 0 < i → i < j → j < r → w i + w j ≠ w r)
    (k m n h : ℕ) (km : k < m) (ap : k+n=2*m) :
    w (tag k h) + w (tag m h) ≠ w (tag n h) := by
  have pos : 0 < w (h+1) := by simpa only [w0] using inc (Nat.zero_lt_succ h)
  have aux (x y : ℕ) (hx : x=0 ∨ h+1 < x) (hy : y=0 ∨ h+1 < y) :
      w (h+1) + w x ≠ w y := by
    rcases hx with rfl|hx
    · simp only [w0, Nat.add_zero]; intro e; have := inc.injective e; omega
    rcases hy with rfl|hy
    · omega
    by_cases e : x < y
    · exact noSum _ _ _ (by omega) hx e
    · have := inc.monotone (show y≤x by omega); omega
  rw [tagStep k, tagStep m, tagStep n]
  by_cases e : k%3=m%3
  · have en : n%3=m%3 := by omega
    by_cases em : m%3=2
    · simp [e,en,em]; omega
    · simp only [e,en,if_neg em]
      apply safeAP w w0 inc noSum <;> omega
  · have cases3 : k%3=2 ∧ m%3≠2 ∧ n%3≠2 ∨
        m%3=2 ∧ k%3≠2 ∧ n%3≠2 ∨ n%3=2 ∧ k%3≠2 ∧ m%3≠2 := by
      have hk := Nat.mod_lt k (by decide : 0 < 3)
      have hm := Nat.mod_lt m (by decide : 0 < 3)
      have hk' : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
      have hm' : m%3=0 ∨ m%3=1 ∨ m%3=2 := by omega
      rcases hk' with h|h|h <;> rcases hm' with g|g|g <;> omega
    rcases cases3 with ⟨hk,hm,hn⟩|⟨hm,hk,hn⟩|⟨hn,hk,hm⟩ <;> simp only [hk,hm,hn,if_true,if_false]
    · exact aux _ _ (tagLarge _ _) (tagLarge _ _)
    · rw [Nat.add_comm]; exact aux _ _ (tagLarge _ _) (tagLarge _ _)
    · rcases tagLarge (k/3) (h+1) with ek|ek
      · rcases tagLarge (m/3) (h+1) with em|em
        · rw [ek,em,w0]; omega
        · have := inc em; omega
      · have := inc ek; omega
termination_by n


private theorem pickTag (n h t e : ℕ) (hn : h < tag n h)
    (ht : t=0 ∨ h < t ∧ t < tag n h) (he : e < 2) :
    ∃ k < n, tag k h=t ∧ k%2=e := by
  have nz : 0 < n := by
    cases n with
    | zero => simp [tag] at hn
    | succ => omega
  rw [tagStep] at hn ht
  by_cases b : n%3=2
  · simp only [b, if_true] at ht
    have et : t=0 := by omega
    refine ⟨e, by omega, ?_, by omega⟩
    rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;> simp [tag, et]
  · simp only [b,if_false] at hn ht
    have hn' : h+1 < tag (n/3) (h+1) := by have := tagLarge (n/3) (h+1); omega
    let d := if t=h+1 then 2 else 0
    let u := if t=h+1 then 0 else t
    have hu : u=0 ∨ h+1 < u ∧ u < tag (n/3) (h+1) := by dsimp [u]; split <;> omega
    obtain ⟨K,hK,htK,heK⟩ := pickTag (n/3) (h+1) u e hn' hu he
    refine ⟨3*K+d, ?_, ?_, ?_⟩
    · dsimp [d]; split <;> omega
    · rw [tagStep]; dsimp [d,u] at *; split_ifs at * <;> simp_all
    · dsimp [d]; split <;> omega
termination_by n

private theorem coverTwo (n h s t : ℕ) (hs : h < s) (hsn : s < tag n h)
    (ht : t=0 ∨ s < t ∧ t < tag n h) :
    ∃ k m, k < m ∧ k+n=2*m ∧ tag k h=t ∧ tag m h=s := by
  have nz : 0 < n := by
    cases n with
    | zero => simp [tag] at hsn
    | succ => omega
  rw [tagStep] at hsn ht
  have b : n%3≠2 := by intro e; simp [e] at hsn; omega
  simp only [b,if_false] at hsn ht
  have hn' : h+1 < tag (n/3) (h+1) := by omega
  by_cases es : s=h+1
  · let d := 1-n%3
    obtain ⟨K,hK,htK,heK⟩ := pickTag (n/3) (h+1) t ((n+d)%2) hn' (by omega) (by omega)
    let k := 3*K+d
    have hd : d ≤ 1 := by dsimp [d]; omega
    have hk : k < n := by dsimp [k]; omega
    have ev : k+n=2*((k+n)/2) := by dsimp [k]; omega
    refine ⟨k,(k+n)/2, by omega, ev, ?_, ?_⟩
    · rw [tagStep]; have ek : k%3=d := by dsimp [k]; omega
      have eq : k/3=K := by dsimp [k]; omega
      simp [ek,eq,show d≠2 by omega,htK]
    · rw [tagStep]; have em : (k+n)/2%3=2 := by dsimp [k,d] at *; omega
      simp [em,es]
  · obtain ⟨k,m,hkm,hap,hk,hm⟩ := coverTwo (n/3) (h+1) s t (by omega) hsn ht
    refine ⟨3*k+n%3,3*m+n%3,by omega,by omega,?_,?_⟩ <;> rw [tagStep] <;> simp [b,show (3*k+n%3)/3=k by omega,show (3*m+n%3)/3=m by omega,hk,hm]
termination_by n

private theorem zeroPair (n h : ℕ) : ∃ k m, k ≤ m ∧ k+n=2*m ∧
    tag k h=0 ∧ tag m h=0 ∧ (k=m → tag n h=0) := by
  by_cases nz : n=0
  · subst n; exact ⟨0,0,by simp,by simp,by simp [tag],by simp [tag],by simp [tag]⟩
  obtain ⟨k,m,le,ap,hk,hm,he⟩ := zeroPair (n/3) (h+1)
  have lift (i d : ℕ) (hd : d < 2) : tag (3*i+d) h = tag i (h+1) := by
    rw [tagStep,if_neg (by omega),show (3*i+d)/3=i by omega]
  by_cases b : n%3=2
  · refine ⟨3*k+0,3*m+1,by omega,by omega,?_,?_,by omega⟩ <;> rw [lift _ _ (by omega)] <;> assumption
  · refine ⟨3*k+n%3,3*m+n%3,by omega,by omega,?_,?_,?_⟩
    · rw [lift _ _ (by omega),hk]
    · rw [lift _ _ (by omega),hm]
    · intro e; rw [tagStep,if_neg b,he (by omega)]
termination_by n


private noncomputable def w : ℕ → ℕ
  | 0 => 0
  | k+1 => (zterms k).getLastD 0
private theorem zlen (k : ℕ) : (zterms k).length=k+1 := by
  induction k with | zero => rfl | succ k ih => simp [zterms,ih]
private theorem weq (k : ℕ) : w (k+1)=A033627 (k+1) := by
  cases k with
  | zero => rfl
  | succ k => simp [w,A033627,zterms,List.getD_eq_getElem?_getD,List.getElem?_append_right,zlen]
private theorem wstep (k : ℕ) : w (k+2)=znext (zterms k) := by simp [w,zterms]
private theorem wmem (x k : ℕ) : x ∈ zterms k ↔ ∃ i, 0 < i ∧ i ≤ k+1 ∧ w i=x := by
  induction k with
  | zero => simp [zterms]; constructor
            · rintro rfl; exact ⟨1,by omega,by omega,rfl⟩
            · rintro ⟨i,hi,hj,h⟩; obtain rfl : i=1 := by omega
              exact h.symm
  | succ k ih =>
    simp only [zterms,List.mem_append,List.mem_singleton,ih,← wstep]
    constructor
    · rintro (⟨i,hi,hj,h⟩|rfl)
      · exact ⟨i,hi,by omega,h⟩
      · exact ⟨k+2,by omega,by omega,rfl⟩
    · rintro ⟨i,hi,hj,h⟩; by_cases e : i=k+2
      · right; subst i; exact h.symm
      · left; exact ⟨i,hi,by omega,h⟩
private theorem zspec (L : List ℕ) : L.getLastD 0 < znext L ∧
    ¬ ∃ x ∈ L, ∃ y ∈ L, x≠y ∧ x+y=znext L := by
  apply Nat.sInf_mem (s := {m | L.getLastD 0 < m ∧ ¬ ∃ x ∈ L, ∃ y ∈ L, x≠y ∧ x+y=m})
  refine ⟨2*L.sum+L.getLastD 0+1,by omega,?_⟩
  rintro ⟨x,hx,y,hy,_,e⟩; have := List.le_sum_of_mem hx; have := List.le_sum_of_mem hy; omega
private theorem winc : StrictMono w := by
  apply strictMono_nat_of_lt_succ; intro i; cases i with
  | zero => decide +revert
  | succ k => rw [wstep]; exact (zspec _).1
private theorem wfree (i j r : ℕ) (hi : 0 < i) (hj : i < j) (hr : j < r) : w i+w j≠w r := by
  obtain ⟨k,rfl⟩ : ∃ k, r=k+2 := ⟨r-2,by omega⟩
  rw [wstep]; intro e
  exact (zspec _).2 ⟨_,(wmem _ _).2 ⟨i,hi,by omega,rfl⟩,_,(wmem _ _).2 ⟨j,by omega,by omega,rfl⟩,(winc hj).ne,e⟩
private theorem wcover (r c : ℕ) (hc : 0 < c) (hlt : c < w r) :
    ∃ s t, 0 < s ∧ s < r ∧ (t=0 ∨ s < t ∧ t < r) ∧ w t+w s=c := by
  cases r with
  | zero => simp [w] at hlt
  | succ r =>
    cases r with
    | zero => change c < 1 at hlt; omega
    | succ k =>
      rcases lt_trichotomy c (w (k+1)) with h|h|h
      · obtain ⟨s,t,hs,hr,ht,he⟩ := wcover (k+1) c hc h
        exact ⟨s,t,hs,by omega,by omega,he⟩
      · exact ⟨k+1,0,by omega,by omega,Or.inl rfl,by simp [w,h]⟩
      · have ex : ∃ x ∈ zterms k, ∃ y ∈ zterms k, x≠y ∧ x+y=c := by
          by_contra hn
          have le : znext (zterms k) ≤ c := Nat.sInf_le ⟨h,hn⟩
          rw [wstep] at hlt; omega
        obtain ⟨x,hx,y,hy,ne,e⟩ := ex
        obtain ⟨i,hi,hir,rfl⟩ := (wmem _ _).1 hx
        obtain ⟨j,hj,hjr,rfl⟩ := (wmem _ _).1 hy
        have ij : i ≠ j := by rintro rfl; contradiction
        by_cases lt : i < j
        · exact ⟨i,j,hi,by omega,Or.inr ⟨lt,by omega⟩,by omega⟩
        · exact ⟨j,i,hj,by omega,Or.inr ⟨by omega,by omega⟩,e⟩
termination_by r

private theorem greedy (n : ℕ) (L : List ℕ) (prev : ∀ i < n, L.getD i 0=w (tag i 0)) :
    next n L = w (tag n 0) := by
  let S := {c | ∀ d : ℕ, 1 ≤ d → 2*d ≤ n → L.getD (n-2*d) 0+L.getD (n-d) 0≠c}
  have ok : w (tag n 0) ∈ S := by
    intro d hd hdn
    rw [prev _ (by omega),prev _ (by omega)]
    exact safeAP w rfl winc wfree _ _ _ 0 (by omega) (by omega)
  change sInf S = _
  apply le_antisymm (Nat.sInf_le ok)
  by_contra! bad
  have mem := Nat.sInf_mem (show S.Nonempty from ⟨_,ok⟩)
  have fail (k m : ℕ) (km : k < m) (ap : k+n=2*m) (he : w (tag k 0)+w (tag m 0)=sInf S) : False := by
    have hh := mem (n-m) (by omega) (by omega)
    rw [show n-2*(n-m)=k by omega,show n-(n-m)=m by omega,prev _ (by omega),prev _ (by omega)] at hh
    exact hh he
  by_cases c : sInf S=0
  · obtain ⟨k,m,hle,ap,hk,hm,h⟩ := zeroPair n 0
    have nz : tag n 0 ≠ 0 := by intro e; rw [e] at bad; change sInf S < 0 at bad; omega
    exact fail k m (by by_contra! z; exact nz (h (by omega))) ap (by rw [hk,hm,c]; rfl)
  · obtain ⟨s,t,hs,hr,ht,he⟩ := wcover _ _ (by omega) bad
    obtain ⟨k,m,km,ap,hk,hm⟩ := coverTwo n 0 s t hs hr ht
    exact fail k m km ap (by rwa [hk,hm])
private theorem tlen (n : ℕ) : (terms n).length=n+1 := by
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ k => simp [terms,tlen (k+1)]
termination_by n
private theorem prefixEq (n i : ℕ) (hi : i ≤ n) : (terms n).getD i 0=w (tag i 0) := by
  cases n with
  | zero => have e : i=0 := by omega
            subst i; simp [tag,w,terms]
  | succ n => cases n with
    | zero => rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp [tag,w,terms]
    | succ k =>
      rw [terms,List.getD_eq_getElem?_getD]; by_cases h : i ≤ k+1
      · rw [List.getElem?_append_left (by rw [tlen]; omega),← List.getD_eq_getElem?_getD]
        exact prefixEq _ _ h
      · obtain rfl : i=k+2 := by omega
        simp only [List.getElem?_append_right (by rw [tlen] : (terms (k+1)).length ≤ k+2),tlen,Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
        exact greedy _ _ (fun i hi => prefixEq _ _ (by omega))
termination_by n
private theorem digitsTag (n h : ℕ) : tag n h = if 2 ∈ Nat.digits 3 n then h+(Nat.digits 3 n).idxOf 2+1 else 0 := by
  by_cases nz : n=0
  · subst n; simp [tag]
  rw [Nat.digits_def' (by decide) (by omega),tagStep]
  by_cases e : n%3=2
  · simp [e]
  · rw [if_neg e,digitsTag (n/3)]; simp [e,Ne.symm e,List.idxOf_cons_ne _ e]; split <;> omega
termination_by n

private theorem highTag (j n p h : ℕ) (hn : n < 3^j) (hp : p < 3) :
    tag (p*3^j+n) h = if tag n h=0 ∧ p=2 then h+j+1 else tag n h := by
  induction j generalizing n h with
  | zero => obtain rfl : n=0 := by simpa using hn
            rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl <;> simp [tag]
  | succ j ih =>
    have eql : p*3^(j+1)+n = 3*(p*3^j)+n := by ring
    have hd : n/3 < 3^j := by rw [pow_succ] at hn; omega
    rw [eql,tagStep,(show (3*(p*3^j)+n)%3=n%3 by omega),(show (3*(p*3^j)+n)/3=p*3^j+n/3 by omega),tagStep n,ih _ _ hd]
    by_cases b : n%3=2 <;> by_cases z : tag (n/3) (h+1)=0 <;> by_cases e : p=2 <;> simp [b,z,e] <;> omega
private theorem glen (j : ℕ) : (gen j).length=3^j := by
  induction j with | zero => rfl | succ j ih => simp [gen,ih,pow_succ]; omega
private theorem block (j n p : ℕ) (hn : n < 3^j) (hp : p < 3) :
    (gen (j+1)).getD (p*3^j+n) 0 =
      if (gen j).getD n 0=0 ∧ p=2 then A033627 (j+1) else (gen j).getD n 0 := by
  let L := gen j
  have len : L.length=3^j := glen j
  change ((L++L)++L.map _).getD _ 0 = if L.getD n 0=0 ∧ p=2 then A033627 (j+1) else L.getD n 0
  rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl
  · simp [List.getD_eq_getElem?_getD,List.getElem?_append_left,len,hn,show n < 3^j+3^j by omega]
  · simp [List.getD_eq_getElem?_getD,List.getElem?_append_left,List.getElem?_append_right,len,hn,show 3^j+n < 3^j+3^j by omega]
  · have hb : (L++L).length ≤ 2*3^j+n := by simp [len]; omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right hb,List.getElem?_map,List.length_append,len,show 2*3^j+n-(3^j+3^j)=n by omega]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show n < L.length by omega)]
private theorem genEq (j n : ℕ) (hn : n < 3^j) : (gen j).getD n 0=w (tag n 0) := by
  induction j generalizing n with
  | zero => obtain rfl : n=0 := by simpa using hn
            simp [tag,gen,w]
  | succ j ih =>
    let P := 3^j
    have hP : 0 < P := pow_pos (by decide) _
    have hp : n/P < 3 := (Nat.div_lt_iff_lt_mul hP).2 (by simpa [P,pow_succ,Nat.mul_comm] using hn)
    have hm := Nat.mod_lt n hP
    have B := block j (n%P) (n/P) hm hp
    have H := highTag j (n%P) (n/P) 0 hm hp
    have E : n/P*3^j+n%P=n := Nat.div_add_mod' n P
    rw [E] at B H
    rw [B,ih _ hm,H]
    have wz : ∀ i, w i=0 ↔ i=0 := fun i => ⟨fun e => winc.injective (show w i=w 0 from e),fun e => by subst i; rfl⟩
    simp only [wz,Nat.zero_add]; split_ifs <;> simp [weq]

end OMA.S_oeis_a276204
open OMA.S_oeis_a276204

theorem OMA.solution : type_of% @OMA.S_oeis_a276204.main := by
  constructor
  · intro n; rw [a,prefixEq _ _ (le_refl _),digitsTag]; split_ifs
    · simpa only [Nat.zero_add] using weq ((Nat.digits 3 n).idxOf 2)
    · rfl
  · intro j n hn; exact (prefixEq n n le_rfl).trans (genEq j n hn).symm

