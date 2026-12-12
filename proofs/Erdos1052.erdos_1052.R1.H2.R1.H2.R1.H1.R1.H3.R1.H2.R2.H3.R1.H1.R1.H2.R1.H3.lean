import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1

/-! The two layers force specific repeated primes. After charging their reciprocals
against admissibility, we use a weighted path bound for the simple primes. The
weights and the short initial segments of the dyadic fibers are checked below. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H1_R1

namespace SeventhLayer

private def scale : ℕ := 10^14
private def table : List (ℕ × ℕ) := [
    (3,68708289068544), (5,26531216801408), (7,14798451416724), (19,5442680667840),
    (31,3227433162001), (223,448644989633), (607,170546634448), (8191,18319862900),
    (11161,8968521191), (11317,9388582380), (11701,10683075872), (12157,8739865612),
    (12301,10161981993), (12457,8058975394), (12757,8328801486), (13381,7502477716),
    (13681,13706450286), (14437,7359594097), (15901,7861264406), (16381,6110595338),
    (17077,5858618132), (17257,8737653538), (17881,5595191640), (18181,5521734040),
    (18217,8235600225), (18637,8049999274), (19423,5792445904), (20641,8479156299),
    (20857,5094228240), (21061,5044884636), (21577,4636771621), (22501,5555370377),
    (22993,5436496287), (24421,4096786414), (24481,4100757364), (24841,6039484349),
    (26437,4018998041), (27361,6396575527), (27457,3643792869), (30781,6091786593),
    (31237,4802836767), (31321,3195864097), (33037,3216097134), (33457,2990334474),
    (34513,2942733057), (34897,2866940437), (35677,4226347401), (36433,2746071429),
    (37273,2684184808), (41281,3634253714), (49681,2013800447), (54721,2741638147),
    (61561,2842936882), (62473,1601453745), (63487,1575875688), (71353,1423381249),
    (82561,1211802421), (82567,1968113534), (109441,914169457), (109453,914526392),
    (123121,1218512026), (123127,837946631), (131071,810629741), (155383,643877512),
    (165133,756966744), (246241,406299598), (524287,286196248), (660493,151474156),
    (1048573,95460838), (3940063,25776873), (7004383,14283574), (10568671,9609771)]

private def raw (p : ℕ) : ℕ := (table.lookup p).getD 0
private def β (p : ℕ) : ℚ := if raw p = 0 then ((p : ℚ)+1)/(p-1) else 1 + raw p/(scale : ℚ)

-- Only coprimality with this product matters. No primality test is assumed.
private def sieve : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,
  83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,
  211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,
  349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,
  487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,
  641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,
  797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,
  953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,
  1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,
  1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,
  1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,
  1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,
  1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,
  1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,
  1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,
  2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099]

private def fit (c p : ℕ) : Bool :=
  if raw p = 0 then decide (scale*(p-1)+(c+1)*(2*scale) ≤ c*raw c*(p-1))
  else decide (scale+(c+1)*raw p ≤ c*raw c)

private def admissible (c p : ℕ) : Prop :=
  (c < 31 → (c,p) ∈ [(3,5),(5,19),(7,223),(19,607)]) ∧
    (31 ≤ c → Nat.gcd p sieve.prod = 1 ∧ p ≠ 3967 ∧ (c = 31 → p ≠ 37633))

private def checkRow (c : ℕ) : Bool :=
  decide (scale ≤ c * raw c ∧ raw c * (c-1) ≤ 2*scale) &&
  if c < 31 then [(3,5),(5,19),(7,223),(19,607)].all (fun x => x.1 != c || fit c x.2)
  else decide (scale*(4200*c-2)+(c+1)*(2*scale) ≤ c*raw c*(4200*c-2)) &&
    [1,223,607].all fun r => (r != 1 && r ≤ c) || (List.range 12).all fun e =>
      let p := 2*c*(2^e*r)-1
      decide (2100 ≤ 2^e*r) || Nat.gcd p sieve.prod != 1 || p == 3967 ||
      (c == 31 && p == 37633) || fit c p

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private lemma rows : table.all (fun x => checkRow x.1) = true := by decide +kernel

private def fee (q : ℕ) : ℕ := if Nat.gcd q sieve.prod = 1 then
    if raw q = 0 then 2*scale/(q-1)+1 else raw q
  else 0

private def partialCost (z : ℕ) : ℕ :=
  ((List.range 10).map (fun i => fee (2^(i+1)*z-1))).sum

private def short (z : ℕ) : Bool :=
  decide (18120 ≤ z) || Nat.gcd z sieve.prod != 1 ||
    (if z < 6875 then decide (10^7*(500*z*partialCost z + scale) ≤ 1771*500*z*scale)
     else decide (1000*(500*z*partialCost z + scale) ≤ 1147*500*scale))

private def block (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, x => f x
  | n+1, x => block f n x && block f n (x+2^n)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private lemma short_ok : block short 14 5570 = true := by decide +kernel

private lemma sp : (0 : ℚ) < scale := by norm_num [scale]

private lemma cop {p : ℕ} (hp : p.Prime) (ge : 2100 ≤ p) : Nat.gcd p sieve.prod = 1 := by
  have h : ∀ a ∈ sieve, 0 < a ∧ a < 2100 := by
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp (show sieve.all (fun a => decide (0 < a ∧ a < 2100)) = true by
      decide +kernel) a ha)
  apply Nat.Coprime.gcd_eq_one
  apply hp.coprime_iff_not_dvd.mpr
  suffices ∀ l : List ℕ, (∀ a ∈ l, 0 < a ∧ a < 2100) → ¬ p ∣ l.prod from this _ h
  intro l
  induction l with
  | nil => exact fun _ => hp.not_dvd_one
  | cons a l ih =>
    intro ha hd
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hd|hd
    · obtain ⟨h1,h2⟩ := ha _ (List.mem_cons_self ..)
      exact (not_lt_of_ge (Nat.le_of_dvd h1 hd)) (h2.trans_le ge)
    · exact ih (fun b hb => ha _ (List.mem_cons_of_mem _ hb)) hd

private lemma row {c : ℕ} (hc : raw c ≠ 0) : checkRow c = true := by
  cases eq : table.lookup c with
  | none => simp [raw,eq] at hc
  | some n =>
    obtain ⟨l,r,h,_⟩ := List.lookup_eq_some_iff.mp eq
    exact List.all_eq_true.mp rows (c,n) (by rw [h]; simp)

private lemma bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/(p-1) := by
  unfold β
  split
  · exact ⟨one_add_le_B hp,le_rfl⟩
  next h =>
    have h0 := row h
    unfold checkRow at h0
    obtain ⟨l,u⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h0).1
    have l' : (scale:ℚ) ≤ p*(raw p:ℚ) := by exact_mod_cast l
    have u' : (raw p:ℚ)*(p-1) ≤ 2*(scale:ℚ) := by
      rw [← Nat.cast_one (R:=ℚ),← Nat.cast_sub (by omega : 1 ≤ p)]
      exact_mod_cast u
    have pp : (2:ℚ) ≤ p := by exact_mod_cast hp
    have := sp
    constructor
    · rw [add_le_add_iff_left,div_le_div_iff₀ (by linarith) sp]; linarith
    · have hpos : (0 : ℚ) < p - 1 := by linarith
      field_simp; linarith

private lemma step_std {c t : ℕ} (hc : 2 ≤ c) (ht : 2 ≤ t) (hr : raw c ≠ 0)
    (h : scale*(t-1)+(c+1)*(2*scale) ≤ c*raw c*(t-1)) :
    (1 + 1 / (c : ℚ)) * (((t:ℚ)+1)/(t-1)) ≤ β c := by
  have c2 : (2:ℚ) ≤ c := by exact_mod_cast hc
  have t2 : (2:ℚ) ≤ t := by exact_mod_cast ht
  have hq : (scale:ℚ)*((t:ℚ)-1)+(c+1:ℚ)*(2*scale) ≤ (c:ℚ)*raw c*((t:ℚ)-1) := by
    rw [← Nat.cast_one (R:=ℚ),← Nat.cast_sub (by omega : 1 ≤ t)]
    exact_mod_cast h
  rw [β,if_neg hr]
  have hpos : (0 : ℚ) < t - 1 := by linarith
  have := sp
  field_simp
  linarith

private lemma step_fit {c p : ℕ} (hc : 2 ≤ c) (hp : 2 ≤ p) (hr : raw c ≠ 0)
    (h : fit c p = true) : (1 + 1 / (c : ℚ)) * β p ≤ β c := by
  unfold fit at h
  by_cases h0 : raw p = 0
  · rw [if_pos h0] at h
    rw [β,if_pos h0]
    exact step_std hc hp hr (of_decide_eq_true h)
  rw [if_neg h0] at h
  have hq : (scale:ℚ)+(c+1:ℚ)*raw p ≤ (c:ℚ)*raw c := by exact_mod_cast of_decide_eq_true h
  rw [β,if_neg h0,β,if_neg hr]
  have := sp
  have pc : (0:ℚ) < c := by exact_mod_cast (by omega : 0 < c)
  field_simp
  linarith

private lemma step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 ≤ p) (le : 2*c ≤ p+1)
    (ad : admissible c p)
    (form : 31 ≤ c → p+1 < 4200*c → ∃ e r : ℕ, p+1 = 2*c*(2^e*r) ∧
      r ∈ [1,223,607] ∧ (r=1 ∨ c < r)) : (1 + 1 / (c : ℚ)) * β p ≤ β c := by
  by_cases hr : raw c = 0
  · refine (mul_le_mul_of_nonneg_left (bounds hp).2 (by positivity)).trans ?_
    rw [β,if_pos hr]; exact B_step hc le
  have h := row hr
  unfold checkRow at h
  replace h := (Bool.and_eq_true_iff.mp h).2
  split at h
  next lt =>
    apply step_fit hc hp hr
    simpa using List.all_eq_true.mp h (c,p) (ad.1 lt)
  next nlt =>
    have h31 : 31 ≤ c := by omega
    obtain ⟨large,small⟩ := Bool.and_eq_true_iff.mp h
    by_cases hge : 4200*c ≤ p+1
    · have hl : 2 ≤ 4200*c-1 := by omega
      have ht := (bounds hp).2.trans (B_anti hl (by omega))
      refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans (step_std hc hl hr ?_)
      rw [Nat.sub_sub]; exact of_decide_eq_true large
    obtain ⟨e,r,he,mem,hc'⟩ := form h31 (by omega)
    have lt : 2^e*r < 2100 := by
      by_contra! h1
      have := Nat.mul_le_mul_left (2*c) h1
      omega
    have re : 0 < r := by simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; omega
    have e12 : e < 12 := by
      by_contra! h1
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h1
      have := Nat.le_mul_of_pos_right (2^e) re
      omega
    have hr' := List.all_eq_true.mp small _ mem
    rw [Bool.or_eq_true,Bool.and_eq_true_iff,bne_iff_ne,decide_eq_true_eq] at hr'
    have hf := List.all_eq_true.mp (hr'.resolve_left (by omega)) e (List.mem_range.mpr e12)
    obtain ⟨hg,h39,h37⟩ := ad.2 h31
    dsimp only at hf
    rw [← he,Nat.add_sub_cancel] at hf
    simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq,Bool.and_eq_true_iff] at hf
    exact step_fit hc hp hr (by rcases hf with (((h|h)|h)|h)|h <;> omega)

private lemma shape {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hc : c.Prime)
    (hd : c ∣ p+1) (ge : 31 ≤ c) (lt : p+1 < 4200*c)
    (sq : ¬ c*c ∣ p+1)
    (below : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r < 2100 → c ≤ r ∧
      (r = 31 ∨ r = 223 ∨ r = 607)) :
    ∃ e r : ℕ, p+1 = 2*c*(2^e*r) ∧ r ∈ [1,223,607] ∧ (r=1 ∨ c < r) := by
  obtain ⟨e,m,ho,eq⟩ := split_odd hp hp2 ((Nat.coprime_primes Nat.prime_two hc).mpr (by omega)) hd
  have lt' : m < 2100 := by
    by_contra! hn
    have h1 := Nat.le_mul_of_pos_left m (by positivity : 0 < 2^e)
    have := Nat.mul_le_mul_left (2*c) (hn.trans h1)
    omega
  have aux : ∀ r : ℕ, r.Prime → r ∣ m → (r = 223 ∨ r = 607) ∧ c < r := by
    intro r hr d
    have hr2 : r ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (h ▸ d))
    obtain ⟨k,hk⟩ := d
    have rd : r ∣ p+1 := ⟨2*c*2^e*k,by rw [eq,hk];ring⟩
    obtain ⟨le,mem⟩ := below r hr hr2 rd ((Nat.le_of_dvd ho.pos ⟨k,hk⟩).trans_lt lt')
    have ne : r ≠ c := by
      rintro rfl
      apply sq
      exact ⟨2*2^e*k,by rw [eq,hk]; ring⟩
    omega
  by_cases hm : m=1
  · exact ⟨e,m,eq,by simp [hm],Or.inl hm⟩
  obtain ⟨r,k,hr,_,hk,kpos⟩ := odd_prime_factor ho hm
  obtain ⟨h1,h2⟩ := aux r hr ⟨k,hk⟩
  have k1 : k = 1 := by
    by_contra ne
    have h3 := aux k.minFac (Nat.minFac_prime ne) ((Nat.minFac_dvd _).trans (show k ∣ m by rw [hk];simp))
    have h4 := Nat.minFac_le kpos
    rcases h1 with rfl|rfl <;> omega
  rw [k1,mul_one] at hk
  refine ⟨e,m,eq,?_,Or.inr (by omega)⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]; omega

private lemma roots {S P : Finset ℕ} {m K K' : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S)
    (eq : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hS : ∀ z ∈ S, 2100 ≤ z)
    (sub : ({3,5,7,19,31,223,607} : Finset ℕ) ⊆ P)
    (gap : ∀ p ∈ P, p < 2100 → p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)
    (ban : 3967 ∉ P) :
    ∃ L ⊆ P, (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ S) ∧
      (∏ p ∈ P, (1 + 1/(p:ℚ))) ≤ ∏ q ∈ L, β q := by
  obtain ⟨mem,_,uniq,_,_,sq,_⟩ := facts hP hK eq
  obtain ⟨f,hf⟩ := exists_child S
  let g := fun p => if p = 37633 then 607 else f p
  have gdata : ∀ p, g p ∣ p+1 ∧ (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ S) ∧
      (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ S) := by
    intro p
    dsimp [g]
    split
    next he => subst p; exact ⟨by decide,fun e => by omega,fun _ => ⟨by norm_num,by decide,fun h => by have := hS _ h;omega⟩⟩
    exact ⟨(hf p).1,(hf p).2.1,(hf p).2.2.1⟩
  have gn : ∀ p, g p ∈ P → g p ≠ 1 := fun p hp he => by
    have h := (hP _ hp).1;rw [he] at h;exact Nat.not_prime_one h
  have gl : ∀ p ∈ P, g p ∈ P → 2*g p ≤ p+1 := fun p hp hg =>
    two_mul_le (hP _ hg).1 (hP _ hg).2 (hP _ hp).1 (hP _ hp).2 (gdata p).1
  let L := P.filter (fun q => g q ∉ P)
  refine ⟨L,filter_subset _ _,?_,path_bound g β _ P rfl (fun p hp => (hP _ hp).1.pos) ?_ ?_
    (fun p hp => (bounds (hP _ hp).1.two_le).1) ?_⟩
  · intro q hq
    obtain ⟨hq,n⟩ := mem_filter.mp hq
    apply (gdata q).2.1
    by_contra ne
    obtain ⟨h1,h2,h3⟩ := (gdata q).2.2 ne
    exact n (mem _ h1 h2 h3 _ hq (gdata q).1)
  · intro p hp hg
    have := gl p hp hg
    have := (hP _ hg).1.two_le
    omega
  · intro p hp q hq hg e
    obtain ⟨h1,h2,h3⟩ := (gdata p).2.2 (gn p hg)
    exact uniq _ h1 h2 h3 _ hp _ hq (gdata p).1 (by rw [e];exact (gdata q).1)
  intro p hp hg
  by_cases h37 : p = 37633
  · subst p
    have e : g 37633 = 607 := by simp [g]
    rw [e]
    exact step_fit (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have cp := (hP _ hg).1
  have cf : g p = f p := if_neg h37
  have fixed : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r < 2100 → g p ≤ r ∧ r ∈ P := by
    intro r hr hr2 rd lt
    have ns : r ∉ S := fun h => (not_lt_of_ge (hS r h)) lt
    exact ⟨cf ▸ (hf p).2.2.2 r hr hr2 ns rd,mem _ hr hr2 ns _ hp rd⟩
  have force : ∀ c q : ℕ, c.Prime → c ≠ 2 → c < 2100 → q ∈ P → c ∣ q+1 → c ∣ p+1 → p = q :=
    fun c q hc hc2 lt hq d d' => uniq c hc hc2 (fun h => (not_lt_of_ge (hS c h)) lt) p hp q hq d' d
  have d := (gdata p).1
  have odd := (hP _ hg).2
  have l := gl _ hp hg
  refine step cp.two_le (hP _ hp).1.two_le l ⟨?_,?_⟩ ?_
  · intro h0
    rcases gap _ hg (by omega) with e|e|e|e|e|e|e <;> try omega
    · have := force 3 5 (by norm_num) (by decide) (by decide) (sub (by decide)) (by decide) (e ▸ d)
      rw [e,this]; decide
    · have := force 5 19 (by norm_num) (by decide) (by decide) (sub (by decide)) (by decide) (e ▸ d)
      rw [e,this]; decide
    · have := force 7 223 (by norm_num) (by decide) (by decide) (sub (by decide)) (by decide) (e ▸ d)
      rw [e,this]; decide
    · have := force 19 607 (by norm_num) (by decide) (by decide) (sub (by decide)) (by decide) (e ▸ d)
      rw [e,this]; decide
  · intro ge
    refine ⟨cop (hP _ hp).1 ?_,fun he => ban (he ▸ hp),fun _ => h37⟩
    by_contra! lt
    have gs := gap _ hg (by omega)
    have small := gap p hp lt
    have e : g p = 31 ∨ g p = 223 := by omega
    rcases e with e|e <;> rw [e] at d <;> omega
  · intro ge lt
    apply shape (hP _ hp).1 (hP _ hp).2 cp d ge lt (sq _ cp odd ((gdata p).2.2 (gn p hg)).2.2 _ hp)
    intro r hr hr2 rd hlt
    obtain ⟨le,hm⟩ := fixed _ hr hr2 rd hlt
    have := gap _ hm hlt
    omega

private lemma lower (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 + ∑ i ∈ s, (f i-1) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have f1 := hf a (mem_insert_self a s)
    have rest := fun i hi => hf i (mem_insert_of_mem hi)
    have f2 := Finset.one_le_prod rest
    rw [sum_insert ha,prod_insert ha]
    nlinarith [ih rest]

private lemma b1 {p : ℕ} (hp : 2 ≤ p) : 1 ≤ β p :=
  (le_add_of_nonneg_right (by positivity)).trans (bounds hp).1

private lemma double {u : ℕ} {Q : Finset ℕ}
    (eq : ∀ p ∈ Q, ∃ k : ℕ, p+1 = 2^k*u) :
    ∀ p ∈ Q, ∀ q ∈ Q, p < q → 2*p+1 ≤ q := by
  intro p hp q hq lt
  obtain ⟨i,hi⟩ := eq p hp
  obtain ⟨j,hj⟩ := eq q hq
  have h : i < j := by
    by_contra! ne
    have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) ne)
    omega
  have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [pow_succ,mul_right_comm] at this
  omega

private lemma smallCharge {q : ℕ} (hp : q.Prime) (hq : 2100 ≤ q) :
    β q-1 ≤ fee q / (scale:ℚ) := by
  unfold fee β
  rw [if_pos (cop hp hq)]
  split
  · have h := Nat.lt_mul_div_succ (2*scale) (by omega : 0 < q-1)
    have hq' : (2:ℚ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
    have l : 2*(scale:ℚ) < (q-1:ℚ)*((↑(2*scale/(q-1)):ℚ)+1) := by
      rw [← Nat.cast_one (R:=ℚ), ← Nat.cast_sub (by omega : 1 ≤ q)]
      exact_mod_cast h
    have hs := sp
    have hq1 : (0:ℚ) < q-1 := by linarith
    rw [Nat.cast_add,Nat.cast_one]
    field_simp;linarith
  · simp

private lemma shortSum (Q : Finset ℕ) (z : ℕ) (hz : 2100 ≤ z)
    (pr : ∀ q ∈ Q, q.Prime)
    (eq : ∀ q ∈ Q, ∃ i : ℕ, 1 ≤ i ∧ q+1=2^i*z) :
    ∑ q ∈ Q, (β q-1) ≤ partialCost z / (scale:ℚ) + 1/(500*z : ℚ) := by
  rw [← sum_filter_add_sum_filter_not Q (fun q => q+1 < 2048*z)]
  apply add_le_add
  · let l := (List.range 10).map (fun i => 2^(i+1)*z-1)
    have lim : ∀ (T : Finset ℕ) (L : List ℕ), (∀ q ∈ T, q ∈ L) →
        (∑ q ∈ T, fee q) ≤ (L.map fee).sum := by
      intro T L
      induction L generalizing T with
      | nil =>
        intro ht
        have he : T = ∅ := eq_empty_of_forall_notMem fun q hq => by simpa using ht _ hq
        simp [he]
      | cons a L ih =>
        intro ht
        rw [List.map_cons,List.sum_cons]
        by_cases h : a ∈ T
        · rw [← add_sum_erase _ _ h]
          exact Nat.add_le_add_left (ih _ fun q hq => (List.mem_cons.mp
            (ht _ (mem_erase.mp hq).2)).resolve_left (mem_erase.mp hq).1) _
        · exact (ih _ (fun q hq => (List.mem_cons.mp (ht _ hq)).resolve_left
            (fun he => h (he ▸ hq)))).trans (Nat.le_add_left ..)
    let T := Q.filter (fun q => q+1 < 2048*z)
    have mem : ∀ q ∈ T, q ∈ l := by
      intro q hq
      obtain ⟨hm,hlt⟩ := mem_filter.mp hq
      obtain ⟨i,hi,he⟩ := eq _ hm
      have li : i ≤ 10 := by
        by_contra! h1
        have := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2) (show 11 ≤ i by omega))
        norm_num at this;omega
      exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hi,←he,Nat.add_sub_cancel]⟩
    have feeSum : (∑ q ∈ T, fee q) ≤ partialCost z := by
      unfold partialCost
      simpa only [l,List.map_map,Function.comp_def] using lim T l mem
    refine (sum_le_sum (g := fun q => fee q / (scale:ℚ)) (fun q hq => ?_)).trans ?_
    · obtain ⟨hm,_⟩ := mem_filter.mp hq
      obtain ⟨i,hi,he⟩ := eq _ hm
      have := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
      rw [pow_one] at this
      exact smallCharge (pr _ hm) (by omega)
    · rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ sp.le
      exact_mod_cast feeSum
  · let T := Q.filter (fun q => ¬ q+1 < 2048*z)
    have hq : ∀ q ∈ T, 2 ≤ q := fun q hq => (pr _ (mem_filter.mp hq).1).two_le
    have h := lower T β (fun _ h => b1 (hq _ h))
    have h' := (prod_le_prod (fun q hq' => zero_le_one.trans (b1 (hq q hq')))
      (fun q hq' => (bounds (hq q hq')).2)).trans
      (tail_bound _ T (2048*z-1) rfl (by omega) (fun q hq => by have := (mem_filter.mp hq).2;omega)
        (double (u := z) (fun q hq => by
          obtain ⟨i,_,he⟩ := eq _ (mem_filter.mp hq).1
          exact ⟨i,he⟩)))
    have hz' : (2100:ℚ) ≤ z := by exact_mod_cast hz
    have ht : (((2048*z-1 : ℕ):ℚ)+1) / (((2048*z-1 : ℕ):ℚ)-3) ≤ 1 + 1/(500*z:ℚ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      have h1 : (0:ℚ) < 2048*z - 1 - 3 := by linarith
      have h2 : (0:ℚ) < z := by linarith
      field_simp;linarith
    exact le_of_add_le_add_left (h.trans (h'.trans ht))

private lemma block_pass {f : ℕ → Bool} {n a z : ℕ}
    (h : block f n a = true) (l : a ≤ z) (u : z < a+2^n) : f z = true := by
  induction n generalizing a with
  | zero => rw [show z=a by omega];exact h
  | succ n ih =>
    rw [block,Bool.and_eq_true_iff] at h
    rw [pow_succ] at u
    by_cases b : z < a+2^n
    · exact ih h.1 l b
    · exact ih h.2 (by omega) (by omega)

private def charge (z : ℕ) : ℚ :=
  if z = 10753 then 165/10^8
  else if z = 13313 then 324/10^8
  else if z = 329729 then 39/10^8
  else if z = 380929 then 5/10^8
  else if z < 6875 then 1771/10^7
  else if z < 18120 then 1147/1000*(1/(z:ℚ)) else 1334/1000*(1/(z:ℚ))

private lemma longCost (z : ℕ) (hz : 5570 ≤ z) (Q : Finset ℕ)
    (pr : ∀ q ∈ Q, q.Prime)
    (mod3 : ∀ q ∈ Q, (q+1)%3=2)
    (eq : ∀ q ∈ Q, ∃ i : ℕ, 1 ≤ i ∧ q+1=2^i*z) :
    ∑ q ∈ Q, (β q-1) ≤ 1334/1000*(1/(z:ℚ)) := by
  have nz : z%3 ≠ 0 ∨ Q = ∅ := by
    by_cases h : z%3=0
    · right
      apply eq_empty_of_forall_notMem
      intro q hq
      obtain ⟨i,_,he⟩ := eq _ hq
      have := mod3 _ hq
      rw [he,Nat.mul_mod,h,mul_zero] at this
      omega
    · exact Or.inl h
  rcases nz with nz|rfl
  · have h := (lower Q β (fun q hq => b1 (pr _ hq).two_le)).trans
      ((prod_le_prod (fun q hq => zero_le_one.trans (b1 (pr _ hq).two_le))
        (fun q hq => (bounds (pr _ hq).two_le).2)).trans
        (fiber3 (by omega : 3 ≤ z) nz Q fun q hq => ⟨mod3 q hq,eq q hq⟩))
    have h1 : (5570:ℚ) ≤ z := by exact_mod_cast hz
    have h2 : (0:ℚ) < z := by linarith
    refine (le_of_add_le_add_left h).trans ?_
    split
    · have h3 : (0:ℚ) < 3*z-4 := by linarith
      field_simp; linarith
    · have h3 : (0:ℚ) < 3*z-2 := by linarith
      field_simp; linarith
  · rw [sum_empty];positivity

set_option maxRecDepth 4000 in
private lemma coreCost : ∀ z ∈ [10753,13313,329729,380929],
    partialCost z / (scale:ℚ) + 1/(500*z : ℚ) ≤ charge z := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · rw [show partialCost 10753 = 145308498 by decide +kernel];norm_num [scale,charge]
  · rw [show partialCost 13313 = 308087609 by decide +kernel];norm_num [scale,charge]
  · rw [show partialCost 329729 = 37909935 by decide +kernel];norm_num [scale,charge]
  · rw [show partialCost 380929 = 4101815 by decide +kernel];norm_num [scale,charge]

private lemma fiberCost (z : ℕ) (hz : 5570 ≤ z) (pz : z.Prime) (Q : Finset ℕ)
    (pr : ∀ q ∈ Q, q.Prime)
    (mod3 : ∀ q ∈ Q, (q+1)%3=2)
    (eq : ∀ q ∈ Q, ∃ i : ℕ, 1 ≤ i ∧ q+1=2^i*z) :
    ∑ q ∈ Q, (β q-1) ≤ charge z := by
  have h := shortSum Q z (by omega) pr eq
  by_cases mem : z ∈ [10753,13313,329729,380929]
  · exact h.trans (coreCost z mem)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  unfold charge
  rw [if_neg (by omega : z ≠ 10753),if_neg (by omega : z ≠ 13313),
    if_neg (by omega : z ≠ 329729),if_neg (by omega : z ≠ 380929)]
  by_cases h18 : z < 18120
  · have h0 := block_pass short_ok hz (by omega)
    unfold short at h0
    simp only [decide_eq_false (not_le.mpr h18),cop pz (by omega),bne_self_eq_false,
      Bool.false_or] at h0
    have h1 : (0:ℚ) < z := by exact_mod_cast (show 0 < z by omega)
    have h2 := sp
    refine h.trans ?_
    rw [if_pos h18]
    split at h0
    next lt =>
      rw [if_pos lt]
      have hq : (10:ℚ)^7*(500*z*partialCost z + scale) ≤ 1771*500*z*scale := by
        exact_mod_cast of_decide_eq_true h0
      field_simp;linarith
    next ge =>
      rw [if_neg ge]
      have hq : (1000:ℚ)*(500*z*partialCost z + scale) ≤ 1147*500*scale := by
        exact_mod_cast of_decide_eq_true h0
      field_simp;linarith
  · rw [if_neg (by omega : ¬z < 6875),if_neg h18]
    exact longCost z hz Q pr mod3 eq

private def rho (z : ℕ) : ℚ := 1/(z:ℚ)
private lemma capSum (S : Finset ℕ) (ad : ∀ z ∈ S, S.card + 3 ≤ z)
    (cap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (k : ℕ) (hk : k ≤ S.card) : ((k:ℚ)+3) * (∑ z ∈ S, rho z) ≤ 4/2097 := by
  let f := fun z : ℕ => ((z:ℚ)+1)/(z-2-(S.card:ℚ))
  have term : ∀ z ∈ S, ((k:ℚ)+3)*rho z ≤ f z - 1 := by
    intro z hz
    have h1 : (S.card:ℚ)+3 ≤ z := by exact_mod_cast ad z hz
    have h2 : (k:ℚ) ≤ S.card := by exact_mod_cast hk
    have h3 : (0:ℚ) < z - 2 - S.card := by linarith
    have h4 : (0:ℚ) < z := by linarith
    unfold f rho
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h2 h4.le]
  have hi : ∀ z ∈ S, 1 ≤ f z := by
    intro z hz
    have h : 0 ≤ ((k:ℚ)+3)*rho z := by unfold rho;positivity
    linarith [term _ hz]
  rw [mul_sum]
  exact (sum_le_sum term).trans (by linarith [(lower S f hi).trans cap])

private lemma floor_of_sum {T : Finset ℕ} {a : ℕ} (pos : ∀ z ∈ T, 0 < z)
    (ha : 0 < a) (h : (∑ z ∈ T, rho z) ≤ rho a) : ∀ z ∈ T, a ≤ z := by
  intro z hz
  have l := (single_le_sum (f := rho) (fun x _ => by unfold rho;positivity) hz).trans h
  have p : (0:ℚ) < z := by exact_mod_cast pos _ hz
  have p' : (0:ℚ) < a := by exact_mod_cast ha
  exact_mod_cast (one_div_le_one_div p p').mp l

private lemma charge_small {z : ℕ} (hz : 6875 ≤ z) (h : z < 18120) :
    charge z ≤ 1147/1000 * rho z := by
  unfold charge rho
  split_ifs <;> first | omega | (subst z;norm_num) | exact le_rfl

private lemma charge_all {z : ℕ} (hz : 6875 ≤ z) :
    charge z ≤ 1334/1000 * rho z := by
  by_cases h : z < 18120
  · exact (charge_small hz h).trans (mul_le_mul_of_nonneg_right (by norm_num) (by unfold rho;positivity))
  unfold charge rho
  split_ifs <;> first | omega | (subst z;norm_num) | exact le_rfl

private lemma special_one {T : Finset ℕ} (hT : ∀ z ∈ T, 0 < z)
    (h1 : (∑ z ∈ T, rho z) ≤ 1/5570)
    (h2 : 2 ≤ T.card → (∑ z ∈ T, rho z) ≤ 14544/10^8)
    (h3 : 3 ≤ T.card → (∑ z ∈ T, rho z) ≤ 119/10^6) :
    (∀ z ∈ T, 5570 ≤ z) ∧ (∑ z ∈ T, charge z) ≤ 1772/10^7 := by
  have ge := floor_of_sum hT (by decide : 0 < 5570) (by norm_num [rho] at h1 ⊢; exact h1)
  refine ⟨ge,?_⟩
  by_cases two : 2 ≤ T.card
  · have small := floor_of_sum hT (by decide : 0 < 6875)
      ((h2 two).trans (by norm_num [rho]))
    by_cases three : 3 ≤ T.card
    · have h := sum_le_sum (fun z hz => charge_all (small z hz))
      rw [← mul_sum] at h
      linarith [h3 three]
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (show T.card=2 by omega)
    have sx := small x (by simp)
    have sy := small y (by simp)
    have hr := h2 two
    rw [sum_pair hxy] at hr ⊢
    have big : ∀ z : ℕ, ¬z < 18120 → rho z ≤ 1/18120 := fun z h =>
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 18120 ≤ z by omega))
    by_cases lx : x < 18120
    · by_cases ly : y < 18120
      · linarith [charge_small sx lx,charge_small sy ly]
      · linarith [charge_small sx lx,charge_all sy,big y ly]
    · by_cases ly : y < 18120
      · linarith [charge_small sy ly,charge_all sx,big x lx]
      · linarith [charge_all sx,charge_all sy,big x lx,big y ly]
  have one : T.card = 0 ∨ T.card = 1 := by omega
  rcases one with h|h
  · rw [card_eq_zero.mp h,sum_empty];norm_num
  obtain ⟨z,hz⟩ := card_eq_one.mp h
  rw [hz,sum_singleton]
  by_cases h : z < 6875
  · unfold charge;split_ifs <;> norm_num
  by_cases l : z < 18120
  · exact (charge_small (by omega) l).trans ((mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 6875)
        (by exact_mod_cast (show 6875 ≤ z by omega))) (by norm_num)).trans (by norm_num))
  exact (charge_all (by omega)).trans ((mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 18120)
        (by exact_mod_cast (show 18120 ≤ z by omega))) (by norm_num)).trans (by norm_num))

private def baseA : Finset ℕ := {10753,59649589127497217,5704689200685129054721}
private def baseB : Finset ℕ := {13313,329729,380929,59649589127497217,5704689200685129054721}

private lemma totals {S : Finset ℕ} (ad : ∀ z ∈ S, S.card + 3 ≤ z)
    (cap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (core : baseA ⊆ S ∨ baseB ⊆ S) :
    (∀ z ∈ S, 5570 ≤ z) ∧ (∑ z ∈ S, charge z) ≤ 179/10^6 := by
  have pos : ∀ z ∈ S, 0 < z := fun z hz => by have := ad z hz;omega
  have cap' := capSum S ad cap
  rcases core with ha|hb
  · let T := S \ baseA
    have cards : T.card + 3 = S.card := by
      rw [← show baseA.card = 3 by decide]
      exact card_sdiff_add_card_eq_card ha
    have rem : ∀ k : ℕ, k ≤ T.card → ((k:ℚ)+6)*((∑ z ∈ T, rho z)+1/10753) ≤ 4/2097 := by
      intro k hk
      have l := cap' (k+3) (by omega)
      rw [← sum_sdiff ha] at l
      have h : (1:ℚ)/10753 ≤ ∑ z ∈ baseA, rho z := by
        norm_num [baseA,rho,sum_insert]
      push_cast at l
      change ((k:ℚ) + 3 + 3) * ((∑ z ∈ T, rho z)+(∑ z ∈ baseA, rho z)) ≤ _ at l
      linarith [mul_le_mul_of_nonneg_left h (show (0:ℚ) ≤ k+6 by positivity)]
    have first : (∑ z ∈ T, rho z) ≤ 1/5570 := by
      by_cases h : T = ∅
      · rw [h,sum_empty];norm_num
      have := rem 1 (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
      norm_num at this;linarith
    obtain ⟨big,budget⟩ := special_one (T := T) (fun z hz => pos _ (mem_sdiff.mp hz).1) first
      (fun h => by have := rem 2 h;norm_num at this;linarith)
      (fun h => by have := rem 3 h;norm_num at this;linarith)
    constructor
    · intro z hz
      by_cases hm : z ∈ baseA
      · have h : ∀ w ∈ baseA, 5570 ≤ w := by decide
        exact h _ hm
      · exact big z (mem_sdiff.mpr ⟨hz,hm⟩)
    · have small : (∑ z ∈ baseA, charge z) ≤ 166/10^8 := by
        norm_num [baseA,charge,sum_insert]
      rw [← sum_sdiff ha]
      exact (add_le_add budget small).trans (by norm_num)
  · let T := S \ baseB
    have cards : T.card + 5 = S.card := by
      rw [← show baseB.card = 5 by decide]
      exact card_sdiff_add_card_eq_card hb
    have sum : (∑ z ∈ T, rho z) ≤ 13118/10^8 := by
      by_cases h : T = ∅
      · rw [h,sum_empty];norm_num
      have hc := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      have l := cap' 6 (by omega)
      rw [← sum_sdiff hb] at l
      have h : (1:ℚ)/13313 + 1/329729 + 1/380929 ≤ ∑ z ∈ baseB, rho z := by
        norm_num [baseB,rho,sum_insert]
      norm_num at l
      change (∑ z ∈ S \ baseB, rho z) ≤ _
      linarith
    have big := floor_of_sum (T := T) (fun z hz => pos _ (mem_sdiff.mp hz).1)
      (by decide : 0 < 6875) (sum.trans (by norm_num [rho]))
    constructor
    · intro z hz
      by_cases hm : z ∈ baseB
      · have h : ∀ w ∈ baseB, 5570 ≤ w := by decide
        exact h _ hm
      · exact le_trans (by decide : 5570 ≤ 6875) (big z (mem_sdiff.mpr ⟨hz,hm⟩))
    · have small : (∑ z ∈ baseB, charge z) ≤ 369/10^8 := by
        norm_num [baseB,charge,sum_insert]
      have bound := sum_le_sum (fun z hz => charge_all (big z hz))
      rw [← mul_sum] at bound
      rw [← sum_sdiff hb]
      exact (add_le_add bound small).trans (by linarith)

private lemma smooth_bound (S : Finset ℕ) (pr : ∀ z ∈ S, z.Prime) :
    (1-∑ z ∈ S, rho z) * (∏ z ∈ S, (z:ℚ)/(z-1)) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z S h ih =>
    have h2 : (2:ℚ) ≤ z := by exact_mod_cast (pr _ (mem_insert_self z S)).two_le
    have h1 : (0:ℚ) < z-1 := by linarith
    have h3 : (0:ℚ) < z := by linarith
    have hS := fun i hi => pr i (mem_insert_of_mem hi)
    have hp : (0:ℚ) ≤ ∏ x ∈ S, (x:ℚ)/(x-1) := by
      apply prod_nonneg
      intro x hx
      have h : (2:ℚ) ≤ x := by exact_mod_cast (hS _ hx).two_le
      exact div_nonneg (by positivity) (by linarith)
    rw [sum_insert h,prod_insert h,←mul_assoc]
    refine (mul_le_mul_of_nonneg_right ?_ hp).trans (ih hS)
    have hs : (0:ℚ) ≤ ∑ x ∈ S, rho x := sum_nonneg fun _ _ => by unfold rho;positivity
    rw [show rho z = 1/(z:ℚ) by rfl]
    field_simp
    linarith

private lemma smooth_rest {S T : Finset ℕ}
    (pr : ∀ z ∈ S, z.Prime) (small : ∑ z ∈ S, rho z ≤ 318/10^6)
    (ht : ∀ u ∈ T, u ≠ 0 ∧ u ≠ 1 ∧ u ∉ S ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    ∑ u ∈ T, rho u ≤ 102/10^9 := by
  have dis : Disjoint S T := disjoint_left.mpr fun u hu h => (ht _ h).2.2.1 hu
  have h1 : 1 ∉ S ∪ T := by
    intro h
    rcases mem_union.mp h with h|h
    · exact Nat.not_prime_one (pr _ h)
    · exact (ht _ h).2.1 rfl
  have h : ∑ u ∈ insert 1 (S ∪ T), rho u ≤ ∏ z ∈ S, (z:ℚ)/(z-1) := by
    apply smooth_recip S pr
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨by decide,fun _ h d => (h.not_dvd_one d).elim⟩
    rcases mem_union.mp hu with h|h
    · exact ⟨(pr _ h).ne_zero,fun _ hr d => ((Nat.prime_dvd_prime_iff_eq hr (pr _ h)).mp d).symm ▸ h⟩
    · exact ⟨(ht _ h).1,(ht _ h).2.2.2⟩
  rw [sum_insert h1,sum_union dis,show rho 1 = 1 by norm_num [rho]] at h
  have h2 := (mul_le_mul_of_nonneg_left h (show (0:ℚ) ≤ 1-∑ z ∈ S, rho z by linarith)).trans
    (smooth_bound S pr)
  have hp : (0:ℚ) ≤ ∑ u ∈ T, rho u := sum_nonneg fun _ _ => by unfold rho;positivity
  have hs : (0:ℚ) ≤ ∑ z ∈ S, rho z := sum_nonneg fun _ _ => by unfold rho;positivity
  nlinarith [mul_le_mul_of_nonneg_right small hp,mul_le_mul_of_nonneg_right small hs]

private def oddPart (q : ℕ) := (q+1)/2^(q+1).factorization 2

private lemma fiber_product {Q S : Finset ℕ}
    (pr : ∀ z ∈ S, z.Prime) (big : ∀ z ∈ S, 5570 ≤ z)
    (small : ∑ z ∈ S, rho z ≤ 318/10^6) (bound : ∑ z ∈ S, charge z ≤ 179/10^6)
    (prQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (mod3 : ∀ q ∈ Q, (q+1)%3 = 2)
    (ne : ∀ q ∈ Q, oddPart q ≠ 1)
    (leaf : ∀ q ∈ Q, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ S) :
    (∏ q ∈ Q, β q) ≤ 1/(1-1792/10^7) := by
  let U := Q.image oddPart
  let T := U \ S
  have uv : ∀ z ∈ U, z ≠ 0 ∧ z ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ z → r ∈ S := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    have h0 : q+1 ≠ 0 := by omega
    refine ⟨(Nat.ordCompl_pos 2 h0).ne',ne _ hq,?_⟩
    intro r hr hd
    exact leaf q hq r hr (fun e => by subst r; exact Nat.not_dvd_ordCompl Nat.prime_two h0 hd)
      (hd.trans (Nat.ordCompl_dvd _ 2))
  have ht : ∑ u ∈ T, rho u ≤ 102/10^9 := smooth_rest pr small fun u h => by
    obtain ⟨m,ns⟩ := mem_sdiff.mp h
    obtain ⟨a,b,c⟩ := uv u m
    exact ⟨a,b,ns,c⟩
  let F := fun z => Q.filter (fun q => oddPart q = z)
  have hp : ∀ z, ∀ q ∈ F z, q.Prime := fun _ _ h => (prQ _ (mem_filter.mp h).1).1
  have hm : ∀ z, ∀ q ∈ F z, (q+1)%3 = 2 := fun _ _ h => mod3 _ (mem_filter.mp h).1
  have he : ∀ z, ∀ q ∈ F z, ∃ i : ℕ, 1 ≤ i ∧ q+1=2^i*z := by
    intro z q hq
    obtain ⟨mem,rfl⟩ := mem_filter.mp hq
    obtain ⟨p,n⟩ := prQ _ mem
    have d : 2 ∣ q+1 := by obtain ⟨k,hk⟩ := p.odd_of_ne_two n;omega
    exact ⟨(q+1).factorization 2,Nat.prime_two.factorization_pos_of_dvd (by omega) d,
      (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm⟩
  have hsum : ∑ q ∈ Q, (β q-1) ≤ 1792/10^7 := by
    have h1 : (∑ z ∈ S, ∑ q ∈ F z, (β q-1)) ≤ ∑ z ∈ S, charge z :=
      sum_le_sum fun z hz => fiberCost z (big _ hz) (pr _ hz) _ (hp z) (hm z) (he z)
    have h2 : (∑ z ∈ T, ∑ q ∈ F z, (β q-1)) ≤ ∑ z ∈ T, 1334/1000*rho z := by
      refine sum_le_sum fun z hz => longCost z ?_ _ (hp z) (hm z) (he z)
      obtain ⟨z0,z1,fac⟩ := uv z (mem_sdiff.mp hz).1
      exact (big _ (fac _ (Nat.minFac_prime z1) (Nat.minFac_dvd z))).trans (Nat.minFac_le (by omega))
    rw [← mul_sum] at h2
    have dis : Disjoint S T := disjoint_left.mpr fun _ hs ht => (mem_sdiff.mp ht).2 hs
    rw [← sum_fiberwise_of_maps_to (g := oddPart) (t := S ∪ T) (fun q hq => by
      by_cases m : oddPart q ∈ S
      · exact mem_union.mpr (Or.inl m)
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨mem_image_of_mem _ hq,m⟩))),sum_union dis]
    exact (add_le_add h1 h2).trans (by linarith)
  have b := one_sub_sum_mul_prod_le Q (fun q => β q - 1)
    (fun q hq => sub_nonneg.mpr (b1 (prQ q hq).1.two_le))
  have nonneg := prod_nonneg (s := Q) (f := β) (fun q hq => zero_le_one.trans (b1 (prQ q hq).1.two_le))
  rw [le_div_iff₀ (by norm_num),mul_comm]
  simp only [add_comm (1:ℚ),sub_add_cancel] at b
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hsum _) nonneg).trans b

private def ms : Finset ℕ := {3,7,31,8191,131071,524287}

set_option maxRecDepth 4000 in
private lemma ms_mem {q : ℕ} (p : q.Prime) (k : ℕ) (eq : q+1 = 2^k)
    (lt : q < 2147483647)
    (small : q < 2100 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) :
    q ∈ ms := by
  have h : (List.range 31).all (fun i => let v := 2^i-1
    decide (v ∈ ms) || (if v < 2100 then !([3,5,7,19,31,223,607].contains v)
      else Nat.gcd v sieve.prod != 1)) = true := by decide +kernel
  have k31 : k < 31 := by
    by_contra! ge
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ge
    norm_num at this;omega
  have test := List.all_eq_true.mp h k (List.mem_range.mpr k31)
  dsimp only at test
  rw [← eq,Nat.add_sub_cancel,Bool.or_eq_true,decide_eq_true_eq] at test
  apply test.resolve_right
  split
  next lt =>
    have h := small lt
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  next ge => simp [cop p (by omega)]

private lemma ms_prod {Q : Finset ℕ} (pr : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (eq : ∀ q ∈ Q, oddPart q = 1)
    (gap : ∀ q ∈ Q, q < 2100 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) :
    ∏ q ∈ Q, β q ≤ (∏ q ∈ ms, β q) * (2147483648/2147483644) := by
  have form : ∀ q ∈ Q, ∃ k : ℕ, q+1 = 2^k := fun q hq => by
    have h : q+1 = 2^(q+1).factorization 2 * oddPart q :=
      (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
    rw [eq _ hq,mul_one] at h
    exact ⟨_,h⟩
  rw [← prod_filter_mul_prod_filter_not Q (fun q => q < 2147483647)]
  have ms1 : ∀ q ∈ ms, 2 ≤ q := by decide
  refine mul_le_mul ?_ ?_ (prod_nonneg fun q hq => zero_le_one.trans
    (b1 (pr _ (mem_filter.mp hq).1).1.two_le)) (prod_nonneg fun q hq => zero_le_one.trans (b1 (ms1 _ hq)))
  · apply prod_le_prod_of_subset_of_one_le _ (fun q hq => zero_le_one.trans
      (b1 (pr _ (mem_filter.mp hq).1).1.two_le)) (fun q hq _ => b1 (ms1 _ hq))
    intro q hq
    obtain ⟨m,lt⟩ := mem_filter.mp hq
    obtain ⟨i,hi⟩ := form _ m
    exact ms_mem (pr _ m).1 i hi lt (gap _ m)
  · let T := Q.filter (fun q => ¬q < 2147483647)
    have h2 : ∀ q ∈ T, 2 ≤ q := fun q hq => (pr _ (mem_filter.mp hq).1).1.two_le
    have h := tail_bound T.card T 2147483647 rfl (by decide) (fun _ hq => le_of_not_gt (mem_filter.mp hq).2)
      (double (u := 1) fun q hq => by simpa using form _ (mem_filter.mp hq).1)
    exact (prod_le_prod (fun q hq => zero_le_one.trans (b1 (h2 _ hq)))
      (fun q hq => (bounds (h2 _ hq)).2)).trans (h.trans (by norm_num))

private lemma numerical :
    (1+1/(2:ℚ)^48) * (1+1/(2097*2100)) *
      ((∏ q ∈ ms, β q) * (2147483648/2147483644) * (1/(1-1792/10^7))) < 2 := by
  have a : raw 3 = 68708289068544 := by decide +kernel
  have b : raw 7 = 14798451416724 := by decide +kernel
  have c : raw 31 = 3227433162001 := by decide +kernel
  have d : raw 8191 = 18319862900 := by decide +kernel
  have e : raw 131071 = 810629741 := by decide +kernel
  have f : raw 524287 = 286196248 := by decide +kernel
  norm_num [ms,prod_insert,β,a,b,c,d,e,f,scale]

private lemma abundance {m K K' : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK : 0 < K)
    (eq : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have e := congrArg (fun t : ℕ => (t:ℚ)) eq
    push_cast at e
    exact e
  have hpos : (0:ℚ) < ∏ p ∈ P, (p:ℚ) := prod_pos fun _ hp => by exact_mod_cast (hP _ hp).1.pos
  have hKq : (0:ℚ) < K := by exact_mod_cast hK
  have factor : ∏ p ∈ P, (1+1/(p:ℚ)) = (∏ p ∈ P, ((p:ℚ)+1))/(∏ p ∈ P, (p:ℚ)) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h : (0:ℚ) < p := by exact_mod_cast (hP _ hp).1.pos
    field_simp
  rw [factor]
  rw [pow_succ] at hcast
  field_simp
  linarith

private lemma deficient {S P : Finset ℕ} {m K K' : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S) (hK0 : 0 < K)
    (eq : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 48 ≤ m) (ratio : (K':ℚ)/K ≤ 1+1/(2097*2100))
    (hS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z)
    (cap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (card : 3 ≤ S.card)
    (sub : ({3,5,7,19,31,223,607} : Finset ℕ) ⊆ P)
    (gap : ∀ p ∈ P, p < 2100 → p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)
    (ban : 3967 ∉ P) (core : baseA ⊆ S ∨ baseB ⊆ S) : False := by
  have ad := fun z hz => (hS z hz).2.2
  obtain ⟨big,cost⟩ := totals ad cap core
  have small : ∑ z ∈ S, rho z ≤ 318/10^6 := by
    have := capSum S ad cap 3 card
    norm_num at this;linarith
  obtain ⟨L,sl,leaf,prod⟩ := roots hP hK eq (fun z hz => le_trans (by decide) (big z hz)) sub gap ban
  let W := L.filter (fun q => oddPart q = 1)
  let Q := L.filter (fun q => ¬oddPart q = 1)
  have pr : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 := fun q hq => hP q (sl (mem_filter.mp hq).1)
  have lf := fun q (hq : q ∈ Q) => leaf _ (mem_filter.mp hq).1
  have mod3 : ∀ q ∈ Q, (q+1)%3=2 := by
    intro q hq
    have h3 : ¬ 3 ∣ q+1 := fun d => by
      have := big 3 (lf q hq 3 (by norm_num) (by decide) d);omega
    have hq3 : ¬3 ∣ q := fun d => by
      have e := ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (pr q hq).1).mp d).symm
      exact (mem_filter.mp hq).2 (e ▸ (show oddPart 3 = 1 by decide +kernel))
    omega
  have a := fiber_product (fun z hz => (hS z hz).1) big small cost pr mod3
    (fun _ h => (mem_filter.mp h).2) lf
  have b := ms_prod (Q := W) (fun _ h => hP _ (sl (mem_filter.mp h).1))
    (fun _ h => (mem_filter.mp h).2) (fun _ h => gap _ (sl (mem_filter.mp h).1))
  have ub := mul_le_mul b a
    (prod_nonneg fun _ h => zero_le_one.trans (b1 (pr _ h).1.two_le))
    (mul_nonneg (prod_nonneg fun q h => zero_le_one.trans
      (b1 ((show ∀ q ∈ ms, 2 ≤ q by decide) q h))) (by norm_num))
  rw [← prod_filter_mul_prod_filter_not L (fun q => oddPart q=1)] at prod
  have fac := mul_le_mul (add_le_add_right
    (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^48)
      (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hm)) (1:ℚ)) ratio
        (by positivity) (by positivity)
  have fin := mul_le_mul fac (prod.trans ub)
    (prod_nonneg fun _ _ => by positivity) (by positivity)
  exact (not_le_of_gt numerical) ((abundance hP hK0 eq).symm.le.trans fin)

private lemma pow512 {p : ℕ} (h : p ∣ (5704689200685129054721^64)^8+1) :
    p ∣ 5704689200685129054721^512+1 := by
  rw [show 512 = 64*8 by decide,pow_mul]
  exact h

set_option maxHeartbeats 1000000 in
private lemma forced {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hm : padicValNat 2 n % 256 = 128)
    (hq1 : 59649589127497217 ^ 16 ∣ n) (hq2 : 5704689200685129054721 ^ 8 ∣ n)
    (bad : 7 ∣ padicValNat 2 n / 128 ∨ n.factorization 5704689200685129054721 % 1024 = 512) :
    baseA ⊆ S ∨ baseB ⊆ S := by
  have m1 : 59649589127497217 ∈ S := (hS _).mpr
    ⟨prime_59649589127497217,by decide,(pow_dvd_pow _ (by decide : 2 ≤ 16)).trans hq1⟩
  have m2 : 5704689200685129054721 ∈ S := (hS _).mpr
    ⟨prime_5704689200685129054721,by decide,(pow_dvd_pow _ (by decide : 2 ≤ 8)).trans hq2⟩
  have pair : ({59649589127497217,5704689200685129054721} : Finset ℕ) ⊆ S :=
    insert_subset m1 (singleton_subset_iff.mpr m2)
  rcases bad with h7|hq
  · have hl : padicValNat 2 n % (2*896) = 896 := by clear * - hm h7; omega
    have h10753 : 10753 ∈ S := repeatedOfForbidden h h2 hS hw hl
      (by norm_num) (by decide) (by rw [show 896 = 128*7 by decide,pow_mul];decide) (c := 283)
      (by norm_num) (by decide) (by decide) (by decide)
    exact Or.inl (insert_subset h10753 pair)
  have hbase : 5704689200685129054721 ∣ n := (dvd_pow_self _ (by decide : 8 ≠ 0)).trans hq2
  have includeQ : ∀ r c : ℕ, r.Prime → r ≠ 2 → r ∣ 5704689200685129054721^512+1 →
      c.Prime → c < 2100 →
      (c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31 ∧ c ≠ 223 ∧ c ≠ 607) →
      c ∣ r+1 → r ∈ S := by
    intro r c hr nr d pc lt neg hc
    have rd := layer_dvd (d := 512) h prime_5704689200685129054721 hbase hr nr d hq
    have ge := hr.factorization_pos_of_dvd h.2.ne' rd
    have no := wl_layer h hw hr rd pc lt neg (d := 1) (by simpa using hc)
    exact (hS r).mpr ⟨hr,nr,(hr.pow_dvd_iff_le_factorization h.2.ne').mpr (by clear * - ge no; omega)⟩
  have i1 := includeQ 13313 317 (by norm_num) (by decide)
    (pow512 (by decide)) (by norm_num) (by decide) (by decide) (by decide)
  have i2 := includeQ 329729 29 (by norm_num) (by decide)
    (pow512 (by decide)) (by norm_num) (by decide) (by decide) (by decide)
  have i3 := includeQ 380929 11 (by norm_num) (by decide)
    (pow512 (by decide)) (by norm_num) (by decide) (by decide) (by decide)
  exact Or.inr (insert_subset i1 (insert_subset i2 (insert_subset i3 pair)))

end SeventhLayer
open SeventhLayer

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1.H3 := by
  intro n h S hS ad cap card h3 h5 h7 h19 h31 h223 h607 hw h3967 h128 hm hq1 hq2
  suffices hbad : ¬(7 ∣ padicValNat 2 n / 128 ∨ n.factorization 5704689200685129054721 % 1024 = 512) from
    ⟨fun h => hbad (.inl h),fun h => hbad (.inr h)⟩
  intro bad'
  have h16 : 16 ∣ padicValNat 2 n := (by decide : 16 ∣ 128).trans h128
  have small : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q pq d lt
    have hs := hw _ pq d (lt.trans (by decide));clear * - hs lt;omega
  rcases setup607 h hS ad cap h5 h19 h16 small with e|
    ⟨K,K',P,hP,hN,hK,kk,ratio,_,_,eq,_,incl,_,_,_,pd⟩
  · rw [e] at hm; contradiction
  have h2 : 2 ∣ n := by
    by_contra nd
    rw [padicValNat.eq_zero_of_not_dvd nd] at hm; contradiction
  have core := forced h h2 hS hw hm hq1 hq2 bad'
  have sub : ({3,5,7,19,31,223,607} : Finset ℕ) ⊆ P := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply incl _ (by norm_num) (by assumption) (by decide) (by decide)
  exact deficient hP hK (K_pos hN hK) eq (by clear * - hm;omega) ratio hN cap card sub
    (gap607 hP hN hK kk eq sub) (fun h => h3967 (pd _ h)) core
