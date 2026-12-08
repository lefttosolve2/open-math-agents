import OMAStatements.S_oeis_a384704

open OMA.S_oeis_a384704
open Finset

lemma omaCut (n j : ℕ) : j ≤ rowLen n ↔ j*(j+1) ≤ 2*n := by
  unfold rowLen
  have h : 1 ≤ Nat.sqrt (8*n+1) := Nat.le_sqrt.mpr (by omega)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  have hx : j*2 ≤ Nat.sqrt (8*n+1)-1 ↔ j*2+1 ≤ Nat.sqrt (8*n+1) := by omega
  rw [hx, Nat.le_sqrt]
  constructor <;> intro h' <;> nlinarith

lemma omaProfLen (n : ℕ) : (profile n).length = 2 * rowLen n := by simp [profile]; omega

lemma omaProfGet (n i : ℕ) (hi : i < 2*rowLen n) :
    (profile n).getD i 0 = W n (if i < rowLen n then i+1 else 2*rowLen n-i) := by
  let l := (List.range (rowLen n)).map fun i => W n (i+1)
  have hl : l.length = rowLen n := by simp [l]
  change (l ++ l.reverse).getD i 0 = _
  have hli : i < (l ++ l.reverse).length := by simp; omega
  rw [← List.getElem_eq_getD (h := hli) 0]
  have aux (j : ℕ) (hj : j < l.length) : l[j] = W n (j+1) := by simp [l]
  by_cases h : i < rowLen n
  · rw [if_pos h, List.getElem_append_left (by omega : i < l.length), aux]
  · rw [if_neg h, List.getElem_append_right (by omega : l.length ≤ i), List.getElem_reverse, aux]
    congr 1
    omega

lemma omaPartsCard (n : ℕ) : parts n = ((Finset.range (2*rowLen n)).filter fun i =>
    (profile n).getD i 0 ≠ 0 ∧ (i = 0 ∨ (profile n).getD (i-1) 0 = 0)).card := by
  unfold parts
  rw [omaProfLen]
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  congr 1
  ext i
  simp

lemma omaTransitions (n : ℕ) (B : ℕ → Prop) (E : Finset ℕ) (B0 : ¬ B 0)
    (he : ∀ j, j ∈ E ↔ (B j ↔ ¬ B (j-1)))
    (hw : ∀ j ≤ rowLen n, W n j ≠ 0 ↔ B j) :
    parts n = (E.filter fun j => j*(j+1) ≤ 2*n).card := by
  classical
  rw [omaPartsCard]
  let L := rowLen n
  let f (i : ℕ) := if i < L then i+1 else 2*L+1-i
  let g (j : ℕ) := if B j then j-1 else 2*L+1-j
  have get (i : ℕ) (hi : i < 2*L) : (profile n).getD i 0 ≠ 0 ↔ B (if i < L then i+1 else 2*L-i) := by
    rw [omaProfGet n i hi]
    apply hw
    split <;> omega
  have src (i : ℕ) : i ∈ (Finset.range (2*L)).filter (fun i =>
      (profile n).getD i 0 ≠ 0 ∧ (i = 0 ∨ (profile n).getD (i-1) 0 = 0)) ↔
      (i < L ∧ B (i+1) ∧ ¬ B i) ∨ (L < i ∧ i < 2*L ∧ ¬ B (2*L+1-i) ∧ B (2*L-i)) := by
    rw [Finset.mem_filter, Finset.mem_range]
    by_cases hi : i < 2*L
    · have prev : (profile n).getD (i-1) 0 = 0 ↔ ¬ B (if i-1 < L then i-1+1 else 2*L-(i-1)) := by
        simpa only [not_not] using not_congr (get (i-1) (by omega))
      rw [get i hi, prev]
      by_cases h : i < L
      · rw [if_pos h, if_pos (show i-1 < L by omega)]
        by_cases hz : i = 0
        · subst i; simp [hi, h, B0]
        · have he' : i-1+1 = i := by omega
          simp [h, hi, hz, he', show ¬ L < i by omega]
      · rw [if_neg h]
        by_cases hh : i = L
        · have hp : i-1 < L := by omega
          rw [if_pos hp, show i-1+1 = 2*L-i by omega]
          have hL : L ≠ 0 := by omega
          simp [hh, hL]
        · rw [if_neg (show ¬ i-1 < L by omega), show 2*L-(i-1) = 2*L+1-i by omega]
          simp [h, hi, show i ≠ 0 by omega, show L < i by omega, and_comm]
    · simp [hi, show ¬ i < L by omega]
  have dst (j : ℕ) : j ∈ (E.filter fun j => j*(j+1) ≤ 2*n) ↔
      0 < j ∧ j ≤ L ∧ (B j ↔ ¬ B (j-1)) := by
    rw [Finset.mem_filter, ← omaCut, he]
    constructor
    · rintro ⟨hb,hj⟩
      refine ⟨?_,hj,hb⟩
      by_contra! hh
      have hh' : j = 0 := by omega
      subst j
      simp [B0] at hb
    · rintro ⟨_,hj,hb⟩
      exact ⟨hb,hj⟩
  apply Finset.card_nbij' f g
  · intro i hi
    apply (dst _).mpr
    rcases (src i).mp hi with ⟨h,hb,hnb⟩ | ⟨h,hlt,hnb,hb⟩
    · dsimp only [f]; rw [if_pos h, show i+1-1 = i by omega]
      exact ⟨by omega,by omega,⟨fun _ => hnb, fun _ => hb⟩⟩
    · dsimp only [f]; rw [if_neg (show ¬ i < L by omega), show 2*L+1-i-1 = 2*L-i by omega]
      exact ⟨by omega,by omega,⟨fun h' => (hnb h').elim, fun h' => (h' hb).elim⟩⟩
  · intro j hj
    obtain ⟨hp,hl,hh⟩ := (dst j).mp hj
    apply (src _).mpr
    by_cases hb : B j
    · left; dsimp only [g]; rw [if_pos hb, show j-1+1=j by omega]
      exact ⟨by omega,hb,hh.mp hb⟩
    · right; dsimp only [g]; rw [if_neg hb, show 2*L+1-(2*L+1-j)=j by omega, show 2*L-(2*L+1-j)=j-1 by omega]
      have hne : j ≠ 1 := by rintro rfl; exact hb (hh.mpr B0)
      exact ⟨by omega, by omega, hb, Classical.byContradiction fun h => hb (hh.mpr h)⟩
  · intro i hi
    rcases (src i).mp hi with ⟨h,hb,hnb⟩ | ⟨h,hlt,hnb,hb⟩
    · dsimp only [f,g]; rw [if_pos h, if_pos hb]; omega
    · dsimp only [f,g]; rw [if_neg (show ¬ i < L by omega), if_neg hnb]; omega
  · intro j hj
    obtain ⟨hp,hl,hh⟩ := (dst j).mp hj
    by_cases hb : B j
    · dsimp only [g,f]; rw [if_pos hb, if_pos (by omega)]; omega
    · dsimp only [g,f]; rw [if_neg hb, if_neg (by omega)]; omega

lemma omaOddDvd {m d : ℕ} (ho : m % 2 = 1) (h : d ∣ m) : d % 2 = 1 := by
  obtain ⟨a,ha⟩ := h
  rw [ha, Nat.mul_mod] at ho
  by_contra! hc
  have z : d % 2 = 0 := by omega
  simp [z] at ho

lemma omaDivOdd {m d b : ℕ} (hb : b=1 ∨ b=2) (hd : d%2=1) : d ∣ b*m ↔ d ∣ m := by
  rcases hb with rfl | rfl
  · simp
  · have hcp : Nat.Coprime d 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
      omega
    exact ⟨hcp.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

lemma omaMulOdd {m b j : ℕ} (hb : b=1 ∨ b=2) (hm : m%2=1)
    (he : j%2=0) (hle : j/2 ≤ b*m) :
    j ∣ b*m-j/2 ↔ ∃ d, d ∈ m.divisors ∧ 2*b*d=j := by
  have hj' : j=2*(j/2) := by omega
  constructor
  · rintro ⟨t,ht⟩
    have h0 : b*m = j/2*(2*t+1) := by
      have hh := Nat.sub_add_cancel hle
      rw [ht] at hh
      nlinarith only [hh,hj']
    have hbd : b ∣ j/2 := by
      rcases hb with rfl | rfl
      · simp
      · have hh : (j/2*(2*t+1))%2=0 := by rw [← h0]; omega
        rw [Nat.mul_mod, show (2*t+1)%2=1 by omega, Nat.mul_one] at hh
        exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    obtain ⟨d,hd⟩ := hbd
    refine ⟨d,Nat.mem_divisors.mpr ⟨⟨2*t+1,?_⟩,by omega⟩,?_⟩
    · have hh : b*m = b*(d*(2*t+1)) := by simpa [hd, Nat.mul_assoc] using h0
      exact (mul_right_inj' (show b ≠ 0 by omega)).mp hh
    · rw [Nat.mul_assoc, ← hd, ← hj']
  · rintro ⟨d,hd,hdj⟩
    obtain ⟨u,hu⟩ := (Nat.mem_divisors.mp hd).1
    have hodd : u%2=1 := omaOddDvd hm ⟨d,hu.trans (Nat.mul_comm _ _)⟩
    have h0 : j/2=b*d := by rw [← hdj, Nat.mul_assoc]; omega
    refine ⟨u/2,?_⟩
    have hc : u=2*(u/2)+1 := by omega
    have hmul : b*m = j*(u/2)+j/2 := by rw [h0, hu, ← hdj]; nlinarith only [congrArg (fun v => b*d*v) hc]
    omega

lemma omaSingle (D : Finset ℕ) (c j : ℕ) (hc : 0 < c) :
    (∑ d ∈ D, (if c*d = j then 1 else 0 : ℤ)) =
    if ∃ d ∈ D, c*d = j then 1 else 0 := by
  classical
  by_cases h : ∃ d ∈ D, c*d = j
  · obtain ⟨d,hd,hde⟩ := h
    rw [if_pos ⟨d,hd,hde⟩, ← Finset.add_sum_erase D _ hd, if_pos hde]
    suffices ∑ e ∈ D.erase d, (if c*e = j then 1 else 0 : ℤ) = 0 by omega
    apply Finset.sum_eq_zero
    intro e he
    rw [if_neg]
    intro heq
    have hfun : c*e = c*d := heq.trans hde.symm
    exact (Finset.mem_erase.mp he).1 ((mul_right_inj' hc.ne').mp hfun)
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro d hd
    rw [if_neg (fun ha => h ⟨d,hd,ha⟩)]

lemma omaWidth {m b : ℕ} (hb : b=1 ∨ b=2) (hm : m%2=1) {j : ℕ} (hj : j/2 ≤ b*m) :
    W (b*m) j = ∑ d ∈ m.divisors, (if d ≤ j ∧ j < 2*b*d then 1 else 0 : ℤ) := by
  have hpos : ∀ d ∈ m.divisors, 0 < d := fun d hd => Nat.pos_of_mem_divisors hd
  have hc : 0 < 2*b := by omega
  have hlt (d : ℕ) (hd : 0<d) : d < 2*b*d := by nlinarith only [hc, hd, show 2 ≤ 2*b by omega]
  have hmain : W (b*m) j = ∑ d ∈ m.divisors, ((if d ≤ j then 1 else 0) - (if 2*b*d ≤ j then 1 else 0) : ℤ) := by
    induction j with
    | zero =>
      have hzero : W (b*m) 0 = 0 := by simp [W]
      rw [hzero, eq_comm]
      apply Finset.sum_eq_zero
      intro d hd
      have hd' := hpos d hd
      have hcd := hlt d hd'
      rw [if_neg (by omega), if_neg (by omega), sub_zero]
    | succ j ih =>
      specialize ih (by omega)
      have hI : Icc 1 (j+1) = insert (j+1) (Icc 1 j) := by ext; simp; omega
      have hnot : j+1 ∉ Icc 1 j := by simp
      rw [W, hI, sum_insert hnot, ← W, ih, add_comm]
      have hs (x : ℕ) : (if x ≤ j+1 then 1 else 0 : ℤ) = (if x ≤ j then 1 else 0) + (if x=j+1 then 1 else 0) := by
        split_ifs <;> omega
      simp only [hs, add_sub_add_comm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', omaSingle _ _ _ hc]
      by_cases hodd : (j+1)%2=1
      · have hpow : (-1 : ℤ) ^ (j+1+1) = 1 := by
          rw [show j+1+1=2*((j+2)/2) by omega,pow_mul]; norm_num
        have hn : ¬∃ d ∈ m.divisors, 2*b*d=j+1 := by
          rintro ⟨d,hd,hh⟩
          rw [mul_assoc] at hh
          omega
        rw [hpow, one_mul, if_neg hn, sub_zero, A237048, if_pos hodd]
        simp [omaDivOdd hb hodd, Nat.mem_divisors, show m ≠ 0 by omega]
      · have hpow : (-1 : ℤ) ^ (j+1+1) = -1 := by
          rw [show j+1+1=2*((j+2)/2)+1 by omega,pow_succ,pow_mul]; norm_num
        have hnd : j+1 ∉ m.divisors := fun hd => hodd (omaOddDvd hm (Nat.mem_divisors.mp hd).1)
        rw [hpow, if_neg hnd, zero_sub, A237048, if_neg hodd]
        have hiff := omaMulOdd hb hm (by omega : (j+1)%2=0) hj
        by_cases he : ∃ d ∈ m.divisors, 2*b*d=j+1
        · rw [if_pos he, if_pos (hiff.mpr he)]; decide
        · rw [if_neg he, if_neg (fun h => he (hiff.mp h))]; decide
  rw [hmain]
  apply Finset.sum_congr rfl
  intro d hd
  have := hlt d (hpos d hd)
  split_ifs <;> omega

lemma omaWidthNonzero {m b : ℕ} (hb : b=1 ∨ b=2) (hm : m%2=1) (j : ℕ) (hj : j ≤ rowLen (b*m)) :
    W (b*m) j ≠ 0 ↔ ∃ d ∈ m.divisors, d ≤ j ∧ j < 2*b*d := by
  have hj' := (omaCut _ _).mp hj
  have hh : j/2 ≤ b*m := by
    have : j ≤ j*(j+1) := by nlinarith
    omega
  rw [omaWidth hb hm hh]
  constructor
  · intro hn
    by_contra he
    apply hn
    apply Finset.sum_eq_zero
    intro d hd
    rw [if_neg (fun h => he ⟨d,hd,h⟩)]
  · rintro ⟨d,hd,h⟩
    have hle := Finset.single_le_sum (f := fun x => (if x ≤ j ∧ j < 2*b*x then 1 else 0 : ℤ))
      (fun a _ => by split_ifs <;> omega) hd
    rw [if_pos h] at hle
    omega

lemma omaOddCard {m b : ℕ} (hb : b=1 ∨ b=2) (hm : m%2=1) : oddDiv (b*m) = m.divisors.card := by
  unfold oddDiv
  congr 1
  ext d
  have hb0 : b ≠ 0 := by omega
  simp only [Finset.mem_filter, Nat.mem_divisors, mul_ne_zero_iff]
  constructor
  · rintro ⟨⟨hd,hz⟩,ho⟩
    exact ⟨(omaDivOdd hb ho).mp hd,hz.2⟩
  · rintro ⟨hd,hz⟩
    have ho := omaOddDvd hm hd
    exact ⟨⟨(omaDivOdd hb ho).mpr hd,⟨hb0,hz⟩⟩,ho⟩

def omaBound : ℕ := 2*(7^18*53^10)

lemma omaProdOne (s : Finset ℕ) (f : ℕ → ℕ) (hp : ∀ p ∈ s, 1 < f p)
    (h : ∏ p ∈ s, f p = 1) : s = ∅ := by
  by_contra hz
  obtain ⟨r,hr⟩ := Finset.nonempty_iff_ne_empty.mpr hz
  have hfr := hp r hr
  have hd := Finset.dvd_prod_of_mem f hr
  rw [h, Nat.dvd_one] at hd
  omega

lemma omaProdPrime (s : Finset ℕ) (f : ℕ → ℕ) (hp : ∀ p ∈ s, 1 < f p)
    {r : ℕ} (hr : r.Prime) (h : ∏ p ∈ s, f p = r) : ∃ p, s = {p} ∧ f p = r := by
  have hs : s.Nonempty := by
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty.mp hh, Finset.prod_empty] at h
    exact hr.ne_one h.symm
  obtain ⟨p,hp'⟩ := hs
  have hdiv : f p ∣ r := by rw [← h]; exact Finset.dvd_prod_of_mem f hp'
  have he : f p = r := ((Nat.dvd_prime hr).mp hdiv).resolve_left (by have := hp p hp'; omega)
  have hh := (Finset.mul_prod_erase s f hp').trans h
  rw [he] at hh
  have hu : (∏ i ∈ s.erase p, f i) = 1 := by
    apply (mul_right_inj' hr.ne_zero).mp
    simpa only [mul_one] using hh
  have hz := omaProdOne (s.erase p) f (fun i hi => hp i (Finset.mem_of_mem_erase hi)) hu
  exact ⟨p, by simpa [hz] using (Finset.insert_erase hp').symm, he⟩

lemma omaProdCases (s : Finset ℕ) (f : ℕ → ℕ) (hp : ∀ p ∈ s, 1 < f p)
    (h : ∏ p ∈ s, f p = 209) :
    (∃ p, s = {p} ∧ f p = 209) ∨ (∃ p q, p ≠ q ∧ s = {p,q} ∧ f p = 19 ∧ f q = 11) := by
  have hs : s.Nonempty := by by_contra hh; rw [Finset.not_nonempty_iff_eq_empty.mp hh] at h; simp at h
  obtain ⟨p,hp'⟩ := hs
  have hD : (209 : ℕ).divisors = {1,11,19,209} := by decide
  have hdiv : f p ∣ 209 := by rw [← h]; exact Finset.dvd_prod_of_mem f hp'
  have hx : f p ∈ (209 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdiv, by decide⟩
  rw [hD] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  have hfp := hp p hp'
  have hr : f p * ∏ i ∈ s.erase p, f i = 209 := (Finset.mul_prod_erase s f hp').trans h
  have hsEr := fun i (hi : i ∈ s.erase p) => hp i (Finset.mem_of_mem_erase hi)
  rcases hx with hx | h11 | h19 | h209
  · omega
  · have hs19 : ∏ i ∈ s.erase p, f i = 19 := by rw [h11] at hr; omega
    obtain ⟨q,hq,hfq⟩ := omaProdPrime _ _ hsEr (by norm_num : Nat.Prime 19) hs19
    have hqp : q ≠ p := Finset.ne_of_mem_erase (show q ∈ s.erase p by simp [hq])
    exact Or.inr ⟨q,p,hqp, by rw [← Finset.insert_erase hp', hq, Finset.pair_comm],hfq,h11⟩
  · have hs11 : ∏ i ∈ s.erase p, f i = 11 := by rw [h19] at hr; omega
    obtain ⟨q,hq,hfq⟩ := omaProdPrime _ _ hsEr (by norm_num : Nat.Prime 11) hs11
    have hqp : q ≠ p := Finset.ne_of_mem_erase (show q ∈ s.erase p by simp [hq])
    exact Or.inr ⟨p,q,hqp.symm, by rw [← Finset.insert_erase hp', hq],h19,hfq⟩
  · have hu : ∏ i ∈ s.erase p, f i = 1 := by rw [h209] at hr; omega
    have he := omaProdOne _ _ hsEr hu
    exact Or.inl ⟨p, by simpa [he] using (Finset.insert_erase hp').symm, h209⟩

lemma omaClass {m : ℕ} (hm : m%2=1) (h : oddDiv m = 209) (hl : m ≤ omaBound) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 3 ≤ p ∧ 3 ≤ q ∧ m = p^18*q^10 := by
  have hm0 : m ≠ 0 := by omega
  have hc : oddDiv m = m.divisors.card := by simpa only [one_mul] using omaOddCard (b:=1) (Or.inl rfl) hm
  rw [hc, Nat.card_divisors hm0] at h
  have hpos (p : ℕ) (hp : p ∈ m.primeFactors) : 1 < m.factorization p + 1 := by
    have : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by simpa using hp)
    omega
  have hprod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := Nat.prod_factorization_pow_eq_self hm0
  have hP (p : ℕ) (hp : p ∈ m.primeFactors) : p.Prime ∧ 3 ≤ p := by
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have := omaOddDvd hm hd
    have := hpr.two_le
    exact ⟨hpr, by omega⟩
  rcases omaProdCases _ _ hpos h with ⟨p,hp,he⟩ | ⟨p,q,hne,hpq,ha,hb⟩
  · have hpp := (hP p (by simp [hp])).2
    rw [hp, Finset.prod_singleton, show m.factorization p = 208 by omega] at hprod
    have hh : 3^208 ≤ p^208 := Nat.pow_le_pow_left hpp _
    rw [hprod] at hh
    have hw : omaBound < 3^208 := by decide
    omega
  · refine ⟨p,q,(hP p (by simp [hpq])).1,(hP q (by simp [hpq])).1,hne,
      (hP p (by simp [hpq])).2,(hP q (by simp [hpq])).2,?_⟩
    rw [hpq, Finset.prod_insert (by simpa using hne), Finset.prod_singleton,
      show m.factorization p = 18 by omega, show m.factorization q = 10 by omega] at hprod
    exact hprod.symm

def omaMerge : ℕ → List ℕ → List ℕ → List ℕ
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | f+1, x::xs, y::ys => if x ≤ y then x :: omaMerge f xs (y::ys) else y :: omaMerge f (x::xs) ys

lemma omaMerge_eq (f : ℕ) (l r : List ℕ) (h : l.length+r.length ≤ f) :
    omaMerge f l r = l.merge r (fun x y => decide (x ≤ y)) := by
  induction f generalizing l r with
  | zero =>
    have hl : l.length=0 := by omega
    have hr : r.length=0 := by omega
    simp [List.length_eq_zero_iff.mp hl, List.length_eq_zero_iff.mp hr, omaMerge]
  | succ f ih =>
    cases l with
    | nil => simp [omaMerge]
    | cons x xs =>
      cases r with
      | nil => simp [omaMerge]
      | cons y ys =>
        rw [omaMerge, List.cons_merge_cons]
        simp only [List.length_cons] at h
        by_cases hxy : x ≤ y
        · simp [hxy, ih xs (y::ys) (by simp; omega)]
        · simp [hxy, ih (x::xs) ys (by simp; omega)]

def omaSort : ℕ → List ℕ → List ℕ
  | 0, l => l
  | s+1, l => omaMerge (2^(s+1)) (omaSort s (l.take (l.length/2))) (omaSort s (l.drop (l.length/2)))

lemma omaSort_spec (s : ℕ) (l : List ℕ) (h : l.length ≤ 2^s) :
    (omaSort s l).length = l.length ∧ (omaSort s l).Pairwise (· ≤ ·) ∧ (∀ d, d ∈ omaSort s l ↔ d ∈ l) := by
  induction s generalizing l with
  | zero =>
    refine ⟨rfl,?_,fun _ => Iff.rfl⟩
    rw [omaSort]
    cases l with
    | nil => simp
    | cons x xs => cases xs <;> simp_all
  | succ s ih =>
    have hh : l.length ≤ 2^s * 2 := by simpa only [pow_succ] using h
    obtain ⟨hl,hs,hm⟩ := ih (l.take (l.length/2)) (by rw [List.length_take]; omega)
    obtain ⟨hr,ht,hn⟩ := ih (l.drop (l.length/2)) (by rw [List.length_drop]; omega)
    have hlen : (l.take (l.length/2)).length + (l.drop (l.length/2)).length = l.length := by
      rw [List.length_take, List.length_drop]; omega
    rw [omaSort, omaMerge_eq _ _ _ (by rw [hl,hr,hlen]; exact h)]
    refine ⟨by rw [List.length_merge,hl,hr,hlen],?_,?_⟩
    · simpa only [decide_eq_true_eq] using
        List.pairwise_merge (le := fun x y : ℕ => decide (x ≤ y))
          (by simp; omega) (by simp; omega) _ _ (by simpa using hs) (by simpa using ht)
    · intro d
      rw [List.mem_merge, hm, hn, ← List.mem_append, List.take_append_drop]

def omaCov (l : List ℕ) (c j : ℕ) : Prop := ∃ d ∈ l, d ≤ j ∧ j < c*d

def omaEnds (c x : ℕ) : List ℕ → List ℕ
  | [] => [c*x]
  | y :: ys => (if c*x < y then [c*x,y] else []) ++ omaEnds c y ys

def omaEvents (c : ℕ) (l : List ℕ) : List ℕ :=
  match l with
  | [] => []
  | x :: xs => x :: omaEnds c x xs

lemma omaCovCons (l : List ℕ) (c x j : ℕ) :
    omaCov (x::l) c j ↔ (x ≤ j ∧ j < c*x) ∨ omaCov l c j := by
  simp only [omaCov, List.mem_cons, or_and_right, exists_or, exists_eq_left]

lemma omaCovBefore {l : List ℕ} {x c j : ℕ} (h : ∀ d ∈ l, x ≤ d) (hj : j < x) : ¬omaCov l c j := by
  rintro ⟨d,hd,hle,_⟩
  exact (not_le_of_gt hj) ((h d hd).trans hle)

lemma omaELem (c : ℕ) (hc : 2 ≤ c) (l : List ℕ) (x j : ℕ) (hx : 0 < x)
    (hs : (x::l).Pairwise (· ≤ ·)) :
    j ∈ omaEnds c x l ↔ x < j ∧ (omaCov (x::l) c j ↔ ¬omaCov (x::l) c (j-1)) := by
  induction l generalizing x with
  | nil =>
    have hcxx : x < c*x := by nlinarith
    simp [omaEnds, omaCov]
    omega
  | cons y ys ih =>
    obtain ⟨hxs,hys⟩ := List.pairwise_cons.mp hs
    have hxy := hxs y (by simp)
    have hy : 0 < y := by omega
    rw [omaEnds, List.mem_append, ih y hy hys, omaCovCons (y::ys), omaCovCons (y::ys)]
    have ha (d : ℕ) (hd : d ∈ y::ys) : y ≤ d := by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact le_rfl
      · exact (List.pairwise_cons.mp hys).1 d hd
    have hcxx : x < c*x := by nlinarith
    have hcyy : y < c*y := by nlinarith
    have hcxy : c*x ≤ c*y := Nat.mul_le_mul_left _ hxy
    have hm (k : ℕ) (hk : y ≤ k) : (x ≤ k ∧ k < c*x ∨ omaCov (y::ys) c k) ↔ omaCov (y::ys) c k := by
      constructor
      · rintro (⟨_,hh⟩ | hh)
        · exact ⟨y,by simp,hk,by omega⟩
        · exact hh
      · exact Or.inr
    by_cases hlt : j < y
    · rw [iff_false_intro (omaCovBefore ha hlt), iff_false_intro (omaCovBefore ha (show j-1 < y by omega))]
      simp only [or_false, show ¬ y < j by omega, false_and]
      by_cases hh : c*x < y
      · simp [if_pos hh, show j ≠ y by omega]; omega
      · simp [if_neg hh]; omega
    · by_cases he : j = y
      · subst j
        rw [hm y le_rfl, iff_false_intro (omaCovBefore ha (show y-1 < y by omega))]
        have ht : omaCov (y::ys) c y := ⟨y,by simp,le_rfl,hcyy⟩
        simp only [ht, or_false, lt_irrefl, false_and, true_iff]
        by_cases hh : c*x < y <;> simp [hh] <;> omega
      · have hj : y < j := by omega
        rw [hm j (by omega), hm (j-1) (by omega)]
        by_cases hh : c*x < y
        · simp [hh, hj, show x < j by omega, show j ≠ c*x by omega, he]
        · simp [hh, hj, show x < j by omega]

lemma omaEventMem (c : ℕ) (hc : 2 ≤ c) (l : List ℕ) (j : ℕ)
    (hs : l.Pairwise (· ≤ ·)) (hp : ∀ d ∈ l, 0 < d) :
    j ∈ omaEvents c l ↔ (omaCov l c j ↔ ¬omaCov l c (j-1)) := by
  cases l with
  | nil => simp [omaEvents, omaCov]
  | cons x xs =>
    have hx := hp x (by simp)
    have ha (d : ℕ) (hd : d ∈ x::xs) : x ≤ d := by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact le_rfl
      · exact (List.pairwise_cons.mp hs).1 d hd
    rw [omaEvents, List.mem_cons, omaELem c hc xs x j hx hs]
    rcases lt_trichotomy j x with h | h | h
    · simp [ne_of_lt h, show ¬ x < j by omega, omaCovBefore ha h, omaCovBefore ha (show j-1 < x by omega)]
    · subst j
      have ht : omaCov (x::xs) c x := ⟨x,by simp,le_rfl,by nlinarith⟩
      simp [ht, omaCovBefore ha (show x-1 < x by omega)]
    · simp [h, ne_of_gt h]

def omaDL (p q : ℕ) : List ℕ := (List.range 19).flatMap fun x => (List.range 11).map fun y => p^x*q^y

def omaFast (p q k : ℕ) : ℕ :=
  let l := omaSort 8 (omaDL p q)
  let c := 2*k
  (((omaEvents c l).filter fun j => j*(j+1) ≤ c*(p^18*q^10)).toFinset).card

lemma omaDLmem {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (d : ℕ) :
    d ∈ omaDL p q ↔ d ∈ (p^18*q^10).divisors := by
  simp only [omaDL, List.mem_flatMap, List.mem_range, List.mem_map, Nat.mem_divisors]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨Nat.mul_dvd_mul (pow_dvd_pow p (Nat.le_of_lt_succ hx)) (pow_dvd_pow q (Nat.le_of_lt_succ hy)),
      mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  · rintro ⟨h,_⟩
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
    obtain ⟨x,hx,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
    obtain ⟨y,hy,rfl⟩ := (Nat.dvd_prime_pow hq).mp hv
    exact ⟨x,by omega,y,by omega,rfl⟩

lemma omaPartsFast {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hk : k=1 ∨ k=2)
    (ho : (p^18*q^10)%2=1) : parts (k*(p^18*q^10)) = omaFast p q k := by
  let l := omaSort 8 (omaDL p q)
  have hl : (omaDL p q).length ≤ 2^8 := by
    have he : (omaDL p q).length = 209 := by simp [omaDL, List.length_flatMap]
    rw [he]; decide
  obtain ⟨_,hs,hm⟩ := omaSort_spec 8 (omaDL p q) hl
  have hD (d : ℕ) : d ∈ l ↔ d ∈ (p^18*q^10).divisors := (hm d).trans (omaDLmem hp hq d)
  have hCov (j : ℕ) : omaCov l (2*k) j ↔ ∃ d ∈ (p^18*q^10).divisors, d ≤ j ∧ j < 2*k*d := by
    simp only [omaCov, hD]
  have hpos (d : ℕ) (hd : d ∈ l) : 0 < d := Nat.pos_of_mem_divisors ((hD d).mp hd)
  have h0 : ¬omaCov l (2*k) 0 := by
    rintro ⟨d,hd,hle,_⟩
    have := hpos d hd
    omega
  rw [omaTransitions _ (omaCov l (2*k)) (omaEvents (2*k) l).toFinset h0]
  · unfold omaFast
    apply congrArg Finset.card
    ext j
    simp only [List.mem_toFinset, Finset.mem_filter, List.mem_filter, decide_eq_true_eq, mul_assoc, l]
  · intro j
    exact List.mem_toFinset.trans (omaEventMem (2*k) (by omega) l j hs hpos)
  · intro j hj
    exact (omaWidthNonzero hk ho j hj).trans (hCov j).symm

def omaOK (p q : ℕ) : Bool :=
  if 3 ≤ p && 3 ≤ q && p%2 == 1 && q%2 == 1 && p != q && p^18*q^10 ≤ omaBound then
    omaFast p q 1 != 33
  else true

set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
lemma omaAll : (List.range 39).all (fun p => (List.range 267).all (omaOK p)) = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000 in
lemma omaCheck : omaFast 7 53 2 = 33 := by decide +kernel

lemma omaUse {p q : ℕ} (hp : p < 39) (hq : q < 267) (h3p : 3 ≤ p) (h3q : 3 ≤ q)
    (hop : p%2=1) (hoq : q%2=1) (hne : p ≠ q) (h : p^18*q^10 ≤ omaBound) : omaFast p q 1 ≠ 33 := by
  have ck := List.all_eq_true.mp (List.all_eq_true.mp omaAll p (List.mem_range.mpr hp)) q (List.mem_range.mpr hq)
  simpa [omaOK, h3p, h3q, hop, hoq, hne, h] using ck

lemma omaBounds {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (h : p^18*q^10 ≤ omaBound) : p < 39 ∧ q < 267 := by
  constructor
  · by_contra! hbad
    have hh : 39^18*3^10 ≤ p^18*q^10 := Nat.mul_le_mul (Nat.pow_le_pow_left hbad _) (Nat.pow_le_pow_left hq _)
    have hx : omaBound < 39^18*3^10 := by decide
    omega
  · by_contra! hbad
    have hh : 3^18*267^10 ≤ p^18*q^10 := Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.pow_le_pow_left hbad _)
    have hx : omaBound < 3^18*267^10 := by decide
    omega

lemma omaCardPow {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p^a*q^b).divisors.card = (a+1)*(b+1) := by
  rw [← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_pow_primes a b hp hq hne),
      ArithmeticFunction.sigma_zero_apply_prime_pow hp, ArithmeticFunction.sigma_zero_apply_prime_pow hq]

lemma omaAtBound : oddDiv omaBound = 209 ∧ parts omaBound = 33 := by
  have hp : Nat.Prime 7 := by norm_num
  have hq : Nat.Prime 53 := by norm_num
  have hm : ((7:ℕ)^18*53^10)%2=1 := by decide
  exact ⟨(omaOddCard (Or.inr rfl) hm).trans ((omaCardPow hp hq (by decide)).trans (by decide)),
    (omaPartsFast hp hq (Or.inr rfl) hm).trans omaCheck⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a384704.main) := by
  intro h
  have hpos : 1 ≤ omaBound := by decide
  have hex : ∃ k : ℕ, 1 ≤ k ∧ oddDiv k = 209 ∧ parts k = 33 := ⟨omaBound,hpos,omaAtBound⟩
  have ho := h.1 209 33 (by decide) (by decide)
  unfold T at ho
  rw [dif_pos hex] at ho
  obtain ⟨z,hz⟩ := ho
  have hm : Nat.find hex % 2 = 1 := by omega
  have hl := Nat.find_min' hex (show 1 ≤ omaBound ∧ oddDiv omaBound = 209 ∧ parts omaBound = 33 from ⟨hpos,omaAtBound⟩)
  obtain ⟨p,q,hp,hq,hne,hp3,hq3,he⟩ := omaClass hm (Nat.find_spec hex).2.1 hl
  have hpq : p^18*q^10 ≤ omaBound := he ▸ hl
  obtain ⟨hpb,hqb⟩ := omaBounds hp3 hq3 hpq
  have hm' : (p^18*q^10)%2=1 := he ▸ hm
  have hpd : p ∣ p^18 := by simpa only [pow_one] using pow_dvd_pow p (by decide : 1 ≤ 18)
  have hqd : q ∣ q^10 := by simpa only [pow_one] using pow_dvd_pow q (by decide : 1 ≤ 10)
  have hpo := omaOddDvd hm' (dvd_mul_of_dvd_left hpd (q^10))
  have hqo := omaOddDvd hm' (dvd_mul_of_dvd_right hqd (p^18))
  have hn := omaUse hpb hqb hp3 hq3 hpo hqo hne hpq
  have hw := (Nat.find_spec hex).2.2
  have hparts : parts (p^18*q^10) = omaFast p q 1 := by
    simpa only [one_mul] using omaPartsFast (k:=1) hp hq (Or.inl rfl) hm'
  exact hn (hparts.symm.trans ((congrArg parts he.symm).trans hw))
