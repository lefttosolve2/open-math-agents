import OMAStatements.S_oeis_a252838

open OMA.S_oeis_a252838

def ys_good (l : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m) && !l.contains m &&
    decide (1 < Nat.gcd m (l[1]?.getD 0)) && decide (Nat.gcd m (l[0]?.getD 0) = 1)

def ys_cert : List ℕ → Bool
  | [] => true
  | a::l => ys_cert l && (if l.length < 3 then a == l.length + 1 else
      ys_good l a && (List.range a).all (fun m => !(ys_good l m)))

lemma ys_agree {y : ℕ → ℕ} (hy : IsYellowstone y) {l : List ℕ} (hl : ys_cert l = true) :
    ∀ j, j < l.length → l[j]?.getD 0 = y (l.length-j) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [ys_cert, Bool.and_eq_true] at hl
    have ih := ih hl.1
    have ha : a = y (l.length+1) := by
      split at hl
      · have h : l.length < 3 := by assumption
        have hh := beq_iff_eq.mp hl.2
        interval_cases hlen : l.length <;> simp_all [IsYellowstone]
      · have h : ¬ l.length < 3 := by assumption
        have hy' := hy.2.2.2 (l.length+1) (by omega)
        have hspec (m : ℕ) : ys_good l m = true ↔ m ∈
            {m : ℕ | 0 < m ∧ (∀ j : ℕ, 1 ≤ j → j < l.length+1 → y j ≠ m) ∧
              1 < Nat.gcd m (y (l.length+1-2)) ∧ Nat.gcd m (y (l.length+1-1)) = 1} := by
          have h1 := ih 1 (by omega)
          have h0 := ih 0 (by omega)
          rw [show l.length+1-2 = l.length-1 by omega, show l.length+1-1 = l.length-0 by omega]
          simp only [ys_good, List.contains_eq_mem, Bool.and_eq_true, Bool.not_eq_true_eq_eq_false,
            decide_eq_true_eq, decide_eq_false_iff_not, h1, h0, Set.mem_ofPred_eq]
          have he : m ∉ l ↔ ∀ j, 1 ≤ j → j < l.length + 1 → y j ≠ m := by
            constructor
            · intro hn j hj hj' eq
              have hk : l.length-j < l.length := by omega
              have hh := ih (l.length-j) hk
              rw [show l.length-(l.length-j) = j by omega, eq] at hh
              rw [List.getElem?_eq_getElem hk, Option.getD_some] at hh
              exact hn (hh ▸ List.getElem_mem hk)
            · intro hn hm
              obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp hm
              have hh := ih j hj
              rw [List.getElem?_eq_getElem hj, Option.getD_some, hj'] at hh
              exact hn (l.length-j) (by omega) (by omega) hh.symm
          rw [he]
          tauto
        rw [Bool.and_eq_true] at hl
        apply le_antisymm _ (hy'.2 ((hspec a).1 hl.2.1))
        by_contra! hlt
        have hb := List.all_eq_true.mp hl.2.2 _ (List.mem_range.mpr hlt)
        simp [(hspec _).2 hy'.1] at hb
    intro j hj
    cases j with
    | zero => simpa using ha
    | succ j => simpa [show (a::l).length-(j+1) = l.length-j by simp] using ih j (by simpa using hj)

def ys_data : List ℕ := [
  97,196,291,190,
  279,188,261,184,267,182,89,259,178,273,176,247,174,169,168,221,172,255,166,245,
  162,217,156,581,150,83,170,249,164,243,160,237,154,79,209,158,231,152,219,148,
  365,144,73,207,146,213,140,71,225,142,235,138,215,134,205,132,335,126,67,136,
  201,130,189,128,183,124,427,120,61,159,122,177,110,59,187,118,121,114,143,116,
  195,112,185,108,265,102,53,171,106,153,98,141,104,147,100,203,96,329,90,47,
  165,94,155,84,145,78,125,92,135,88,129,82,43,41,86,123,80,117,76,111,
  70,37,105,74,175,72,161,66,133,60,119,54,77,68,99,64,93,58,31,29,
  62,87,56,81,46,75,52,115,48,23,50,69,40,57,44,95,42,19,63,38,
  49,30,91,36,65,34,55,24,85,18,17,32,51,28,45,26,33,13,11,39,
  22,27,20,21,10,7,16,35,12,25,6,5,14,15,8,9,4,3,2,1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ys_data_cert : ys_cert ys_data = true := by decide

def ys_d (i : ℕ) : ℕ := ys_data[204-i]?.getD 0

lemma ys_data_agree {y : ℕ → ℕ} (hy : IsYellowstone y) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 204) :
    ys_d j = y j := by
  have hh := ys_agree hy ys_data_cert (204-j) (show 204-j < ys_data.length by change 204-j < 204; omega)
  change ys_d j = y (204-(204-j)) at hh
  rwa [show 204-(204-j) = j by omega] at hh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ys_small_cert : (Finset.range 97 |>.filter Nat.Prime) ⊆ (Finset.Ico 1 204).image ys_d := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ys_count_cert : ((Finset.Ico 1 204).filter (fun i => Nat.Prime (ys_d i))).card = 24 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ys_small_before_cert : ((Finset.Ico 1 204).filter (fun i => Nat.Prime (ys_d i))) ⊆
      (Finset.Ico 1 204).filter (fun i => ys_d i < 97) := by decide

lemma ys_small {y : ℕ → ℕ} (hy : IsYellowstone y) :
    ∀ p, Nat.Prime p → p < 97 → ∃ j, 1 ≤ j ∧ j < 204 ∧ y j = p := by
  intro p hp hlt
  have hm := ys_small_cert (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hj, hj'⟩ := Finset.mem_Ico.mp hj
  exact ⟨j, hj, hj', (ys_data_agree hy hj hj'.le).symm⟩

lemma ys_base {y : ℕ → ℕ} (hy : IsYellowstone y) : IsPrimeOccurrence y 25 204 ∧ y 204 = 97 ∧
    ∀ j, 1 ≤ j → j < 204 → Nat.Prime (y j) → y j < 97 := by
  have hh : y 204 = 97 := (ys_data_agree hy (by decide) (by decide)).symm
  have hfilters : (Finset.Ico 1 204).filter (fun i => Nat.Prime (y i)) =
      (Finset.Ico 1 204).filter (fun i => Nat.Prime (ys_d i)) := by
    apply Finset.filter_congr
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_Ico.mp hj
    rw [ys_data_agree hy hj hj'.le]
  refine ⟨⟨by decide, hh.symm ▸ (by decide : Nat.Prime 97), by rw [hfilters,ys_count_cert]⟩, hh, ?_⟩
  intro j hj hj' hp
  have hm := ys_small_before_cert (show j ∈ _ by rw [← hfilters]; exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj,hj'⟩,hp⟩)
  simpa only [ys_data_agree hy hj hj'.le] using (Finset.mem_filter.mp hm).2

set_option maxRecDepth 10000 in
lemma ys_nth_base : Nat.nth Nat.Prime 24 = 97 := by
  have hc : Nat.count Nat.Prime 97 = 24 := by rw [Nat.count_eq_card_filter_range]; decide
  exact (congrArg (Nat.nth Nat.Prime) hc.symm).trans (Nat.nth_count (by decide : Nat.Prime 97))

lemma ys_dist {y : ℕ → ℕ} (hy : IsYellowstone y) {j i : ℕ}
    (hj : 1 ≤ j) (hji : j < i) : y j ≠ y i := by
  by_cases hi : 4 ≤ i
  · exact (hy.2.2.2 i hi).1.2.1 j hj hji
  · interval_cases i <;> interval_cases j <;> simp_all [IsYellowstone]

lemma ys_noPrime {y : ℕ → ℕ} (hy : IsYellowstone y) (hc : ConjectureA252837 y)
    {i r q : ℕ} (hi : 204 ≤ i) (hr : IsRunLength y i r) (hp : Nat.Prime (y i))
    (hq : IsLeast {p : ℕ | Nat.Prime p ∧ y i < p} q)
    (hval : y (i + (2*r-1)) = 2*q)
    {j : ℕ} (hij : i < j) (hje : j < i + (2*r+1)) : ¬ Nat.Prime (y j) := by
  intro hj
  have hj97 : 97 ≤ y j := by
    by_contra! h
    obtain ⟨k, hk, hki, hkj⟩ := ys_small hy (y j) hj h
    exact ys_dist hy hk (by omega) hkj
  let d := (j-i)/2
  have hd : j = i + 2*d ∨ j = i + (2*d+1) := by dsimp [d]; omega
  rcases hd with he | ho
  · obtain ⟨s,t,hs,hst,ht,htval⟩ := hc j (by omega) hj hj97
    have hrs : r = d+s := by
      rcases lt_trichotomy r (d+s) with hlt | heq | hgt
      · have hav := hst.1 (r-d) (by omega)
        rw [show j + (2*(r-d)+1) = i + (2*r+1) by omega] at hav
        exact (Nat.not_even_iff_odd.mpr hr.2 hav).elim
      · exact heq
      · have hav := hr.1 (d+s) hgt
        rw [show i + (2*(d+s)+1) = j + (2*s+1) by omega] at hav
        exact (Nat.not_even_iff_odd.mpr hst.2 hav).elim
    have hqt : q = t := by
      rw [show j + (2*s-1) = i + (2*r-1) by omega, hval] at htval
      omega
    subst t
    have hq' : Nat.Prime q ∧ y i < q := hq.1
    have ht' : Nat.Prime q ∧ y j < q := ht.1
    have heq : y i = y j := by
      apply le_antisymm
      · by_contra! h
        have hbad : q ≤ y i := ht.2 (show y i ∈ {p : ℕ | Nat.Prime p ∧ y j < p} from ⟨hp,h⟩)
        omega
      · by_contra! h
        have hbad : q ≤ y j := hq.2 (show y j ∈ {p : ℕ | Nat.Prime p ∧ y i < p} from ⟨hj,h⟩)
        omega
    exact ys_dist hy (by omega) hij heq
  · have hav := hr.1 d (by omega)
    rw [← ho] at hav
    have htwo : y j = 2 := by
      have hh := (Nat.dvd_prime hj).mp (even_iff_two_dvd.mp hav)
      omega
    exact ys_dist hy (by decide : 1 ≤ 2) (by omega) (hy.2.1.trans htwo.symm)

lemma ys_endpoint {y : ℕ → ℕ} (hy : IsYellowstone y) {i r q : ℕ}
    (hi : 3 ≤ i) (hr0 : 0 < r) (hr : IsRunLength y i r) (hq : Nat.Prime q)
    (hval : y (i + (2*r-1)) = 2*q)
    (hfresh : ∀ j, 1 ≤ j → j < i+(2*r+1) → y j ≠ q) : y (i+(2*r+1)) = q := by
  let e := i+(2*r+1)
  have he := hy.2.2.2 e (by dsimp [e]; omega)
  have hprev := (hy.2.2.2 (e-1) (by dsimp [e]; omega)).1.2.2.2
  have hidx : e-2 = i+(2*r-1) := by dsimp [e]; omega
  rw [show e-1-1 = e-2 by omega, hidx, hval] at hprev
  have hco : Nat.gcd q (y (e-1)) = 1 := by
    have hd : q ∣ 2*q := dvd_mul_left q 2
    have h := Nat.gcd_dvd_gcd_of_dvd_right (y (e-1)) hd
    rw [hprev] at h
    rw [Nat.gcd_comm]; exact Nat.dvd_one.mp h
  have hgc := he.1.2.2.1
  rw [hidx, hval] at hgc
  obtain ⟨p,hp,hpdiv⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (y e) (2*q) ≠ 1 by omega)
  have hpx := dvd_trans hpdiv (Nat.gcd_dvd_left (y e) (2*q))
  have hpq := dvd_trans hpdiv (Nat.gcd_dvd_right (y e) (2*q))
  have heq : p = q := by
    rcases hp.dvd_mul.mp hpq with h | h
    · have hh := (Nat.dvd_prime Nat.prime_two).mp h
      rcases hh with hh | hh
      · exact (hp.ne_one hh).elim
      · subst p
        exact (Nat.not_even_iff_odd.mpr hr.2 (even_iff_two_dvd.mpr hpx)).elim
    · exact ((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one
  have hdiv : q ∣ y e := heq ▸ hpx
  have hpos := he.1.1
  have hle : q ≤ y e := Nat.le_of_dvd hpos hdiv
  have hgood : q ∈ {m : ℕ | 0 < m ∧ (∀ j : ℕ, 1 ≤ j → j < e → y j ≠ m) ∧
        1 < Nat.gcd m (y (e-2)) ∧ Nat.gcd m (y (e-1)) = 1} := by
    refine ⟨hq.pos, hfresh, ?_, hco⟩
    rw [hidx, hval, Nat.gcd_eq_left (dvd_mul_left q 2)]
    exact hq.one_lt
  exact le_antisymm (he.2 hgood) hle

lemma ys_next {m q : ℕ}
    (hq : IsLeast {p : ℕ | Nat.Prime p ∧ Nat.nth Nat.Prime m < p} q) :
    q = Nat.nth Nat.Prime (m+1) := by
  have hq' : Nat.Prime q ∧ Nat.nth Nat.Prime m < q := hq.1
  refine le_antisymm (hq.2 ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (by omega)⟩) ?_
  have hlt : m < Nat.count Nat.Prime q := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).1
    (by rw [Nat.nth_count hq'.1]; exact hq'.2)
  rw [← Nat.nth_count hq'.1]
  exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 (by omega)

lemma ys_step {y : ℕ → ℕ} (hy : IsYellowstone y) (hc : ConjectureA252837 y)
    {n i : ℕ} (hi : 204 ≤ i) (hp : IsPrimeOccurrence y n i) (hi97 : 97 ≤ y i)
    (hprev : ∀ j, 1 ≤ j → j < i → Nat.Prime (y j) → y j < y i) :
    ∃ r q, IsRunLength y i r ∧ IsLeast {p : ℕ | Nat.Prime p ∧ y i < p} q ∧
      y (i+(2*r+1)) = q ∧ IsPrimeOccurrence y (n+1) (i+(2*r+1)) ∧
      (∀ j, 1 ≤ j → j < i+(2*r+1) → Nat.Prime (y j) → y j < q) ∧
      0 < r ∧ y (i+(2*r-1)) = 2*q := by
  obtain ⟨r,q,hr0,hr,hq,hval⟩ := hc i hp.1 hp.2.1 hi97
  let e := i+(2*r+1)
  have hei : i < e := by dsimp [e]; omega
  have hnopr : ∀ {j}, i < j → j < e → ¬ Nat.Prime (y j) :=
    fun {_} => ys_noPrime hy hc hi hr hp.2.1 hq hval
  have hq' : Nat.Prime q ∧ y i < q := hq.1
  have hprev' : ∀ j, 1 ≤ j → j < e → Nat.Prime (y j) → y j < q := by
    intro j hj hje hjp
    rcases lt_trichotomy j i with h | rfl | h
    · exact (hprev j hj h hjp).trans hq'.2
    · exact hq'.2
    · exact (hnopr h hje hjp).elim
  have hev : y e = q := ys_endpoint hy (by omega) hr0 hr hq'.1 hval (fun j hj hje h =>
    (hprev' j hj hje (h.symm ▸ hq'.1)).ne h)
  have hfilter : (Finset.Ico 1 e).filter (fun j => Nat.Prime (y j)) =
      insert i ((Finset.Ico 1 i).filter (fun j => Nat.Prime (y j))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hj,hje⟩,hjp⟩
      rcases lt_trichotomy j i with h | h | h
      · exact Or.inr ⟨⟨hj,h⟩,hjp⟩
      · exact Or.inl h
      · exact (hnopr h hje hjp).elim
    · rintro (rfl | ⟨⟨hj,hji⟩,hjp⟩)
      · exact ⟨⟨hp.1,hei⟩,hp.2.1⟩
      · exact ⟨⟨hj,hji.trans hei⟩,hjp⟩
  refine ⟨r,q,hr,hq,hev,⟨by omega, hev.symm ▸ hq'.1, ?_⟩,hprev',hr0,hval⟩
  rw [hfilter, Finset.card_insert_of_notMem (by simp)]
  exact congrArg (· + 1) hp.2.2

lemma ys_both {y : ℕ → ℕ} (hy : IsYellowstone y) (hc : ConjectureA252837 y)
    {n : ℕ} (hn : 25 ≤ n) :
    ∃ i r : ℕ, IsPrimeOccurrence y n i ∧ IsRunLength y i r ∧
      y (i+(2*r+1)) = Nat.nth Nat.Prime n ∧
      0 < r ∧ y (i+(2*r-1)) = 2 * Nat.nth Nat.Prime n := by
  have hstate (k : ℕ) : ∃ i, 204 ≤ i ∧ IsPrimeOccurrence y (k+25) i ∧ 97 ≤ y i ∧
      y i = Nat.nth Nat.Prime (k+24) ∧
      ∀ j, 1 ≤ j → j < i → Nat.Prime (y j) → y j < y i := by
    induction k with
    | zero =>
      obtain ⟨hp,hv,hpr⟩ := ys_base hy
      exact ⟨204, le_rfl, hp, hv.ge, hv.trans ys_nth_base.symm, hv.symm ▸ hpr⟩
    | succ k ih =>
      obtain ⟨i, hi, hp, h97, hv, hpr⟩ := ih
      obtain ⟨r,q,hr,hq,hev,hep,hprev,_,_⟩ := ys_step hy hc hi hp h97 hpr
      have hq' : Nat.Prime q ∧ y i < q := hq.1
      have hnth := ys_next (m := k+24) (by simpa only [hv] using hq)
      refine ⟨i+(2*r+1), by omega, ?_, ?_, hev.trans hnth, hev.symm ▸ hprev⟩
      · simpa only [show k+1+25 = k+25+1 by omega] using hep
      · omega
  let k := n-25
  have hk : k+25 = n := by dsimp [k]; omega
  obtain ⟨i, hi, hp, h97, hv, hpr⟩ := hstate k
  obtain ⟨r,q,hr,hq,hev,_,_,hr0,hval⟩ := ys_step hy hc hi hp h97 hpr
  have hnth := ys_next (m := k+24) (by simpa only [hv] using hq)
  rw [show k+24+1 = n by omega] at hnth
  exact ⟨i,r,hk ▸ hp,hr,hev.trans hnth,hr0,hval.trans (congrArg (2 * ·) hnth)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a252838.main := by
  intro y hy hc n hn
  obtain ⟨i,r,hp,hr,he,_,_⟩ := ys_both hy hc hn
  exact ⟨i,r,hp,hr,he⟩