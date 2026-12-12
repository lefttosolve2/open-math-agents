import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1_H3_R2

/-! The half-order supplies an additional repeated prime via a divisor of a
residual factor. We use its size and the four given seeds in the admissibility
bound, then sum the dyadic fibers of a weighted path decomposition. The parent
reduction (PR #107332) identifies this layer and the extra seed. Here we only
need a large prime factor congruent to two modulo three. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11 (fiber3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 (direct_order_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1
  (seed_member charge_repeats)

namespace Layer12928

private def scale : ℕ := 10^14

private inductive Tree where
  | leaf
  | node (p v : ℕ) (left right : Tree)

private def Tree.value (c : ℕ) : Tree → ℕ
  | .leaf => 0
  | .node p v l r => if c = p then v else if c < p then value c l else value c r

private def Tree.all (f : ℕ → Bool) : Tree → Bool
  | .leaf => true
  | .node p _ l r => f p && all f l && all f r

private lemma Tree.test (c : ℕ) (f : ℕ → Bool) (t : Tree)
    (check : t.all f = true) (hc : t.value c ≠ 0) : f c = true := by
  induction t with
  | leaf => exact (hc rfl).elim
  | node p v l r ihl ihr =>
    simp only [Tree.all,Bool.and_eq_true] at check
    rw [Tree.value] at hc
    split at hc
    next he => exact he ▸ check.1.1
    next => split at hc
            · exact ihl check.1.2 hc
            · exact ihr check.2 hc

private def table : Tree :=
  (.node 72937 1372429763
    (.node 33037 3216097135
      (.node 13381 7866644642
        (.node 11113 11248340870
          (.node 991 113548760283
            (.node 19 5263794699304
              (.node 5 26316553639165
                (.node 3 68422071518887 .leaf .leaf)
                (.node 7 14863098365522 .leaf .leaf))
              (.node 223 505211069831 (.node 31 3343018075131 .leaf .leaf) .leaf))
            (.node 10837 14084985893
              (.node 7927 12627844194
                (.node 1783 56527091840 .leaf .leaf)
                (.node 8191 18320061454 .leaf .leaf))
              (.node 10957 9135796057 (.node 10861 9691894670 .leaf .leaf) .leaf)))
          (.node 12157 8739865612
            (.node 11677 8572485812
              (.node 11317 9388582380
                (.node 11161 9431381982 .leaf .leaf)
                (.node 11497 14134890347 .leaf .leaf))
              (.node 12073 8412377326 (.node 11701 10683075872 .leaf .leaf) .leaf))
            (.node 12457 8058975394
              (.node 12433 8051227887 (.node 12301 10161981994 .leaf .leaf) .leaf)
              (.node 12757 8328801487 (.node 12541 8472253371 .leaf .leaf) .leaf))))
        (.node 21577 4639241455
          (.node 17881 5598172017
            (.node 16381 6110793868
              (.node 14437 7359594097
                (.node 13681 13706937275 .leaf .leaf)
                (.node 15901 7861264407 .leaf .leaf))
              (.node 17257 8844888114 (.node 17077 5861738836 .leaf .leaf) .leaf))
            (.node 20641 8482564109
              (.node 18217 8243322661
                (.node 18181 5572623223 .leaf .leaf)
                (.node 18637 8051429086 .leaf .leaf))
              (.node 21061 5044884636 (.node 20857 5094228240 .leaf .leaf) .leaf)))
          (.node 26437 4018998041
            (.node 24421 4108306822
              (.node 22501 5555370378
                (.node 21673 4856891688 .leaf .leaf)
                (.node 22993 5436496288 .leaf .leaf))
              (.node 24841 6144471354 (.node 24481 4299799200 .leaf .leaf) .leaf))
            (.node 30781 6092003017
              (.node 27457 3645733761 (.node 27361 6397062480 .leaf .leaf) .leaf)
              (.node 31321 3195967926 (.node 31237 4803689804 .leaf .leaf) .leaf)))))
      (.node 51637 1938550074
        (.node 42061 3863493848
          (.node 36901 2745611925
            (.node 35677 4226347402
              (.node 34513 3049961419
                (.node 33457 3028240110 .leaf .leaf)
                (.node 34897 2868467522 .leaf .leaf))
              (.node 36433 2753793441 (.node 36241 4831579833 .leaf .leaf) .leaf))
            (.node 41017 2590393299
              (.node 37321 2682160470
                (.node 37273 2685614544 .leaf .leaf)
                (.node 40177 2491497890 .leaf .leaf))
              (.node 41617 3608291896 (.node 41281 3637661359 .leaf .leaf) .leaf)))
          (.node 48781 3715647877
            (.node 45481 2233076119
              (.node 44221 2826727273
                (.node 43201 2893468285 .leaf .leaf)
                (.node 45061 3890989513 .leaf .leaf))
              (.node 46141 2302727378 (.node 46021 3831266452 .leaf .leaf) .leaf))
            (.node 49957 2009540863
              (.node 49681 2118783226 (.node 49597 2024127124 .leaf .leaf) .leaf)
              (.node 51217 3172813384 (.node 50377 2109100024 .leaf .leaf) .leaf))))
        (.node 65557 2288872276
          (.node 56857 1868725344
            (.node 54727 2741824447
              (.node 54421 1934239719
                (.node 52057 2896492710 .leaf .leaf)
                (.node 54721 2742125082 .leaf .leaf))
              (.node 56437 1778808795 (.node 55501 2252221818 .leaf .leaf) .leaf))
            (.node 63697 1590589988
              (.node 61561 2843153299
                (.node 60637 1650822269 .leaf .leaf)
                (.node 62473 1602306754 .leaf .leaf))
              (.node 64717 1546748301 (.node 63781 1959838980 .leaf .leaf) .leaf)))
          (.node 70177 1426406225
            (.node 68737 1456288603
              (.node 67741 1845270388
                (.node 66301 1602541443 .leaf .leaf)
                (.node 68281 1556071196 .leaf .leaf))
              (.node 69877 2325535635 (.node 69001 1471899292 .leaf .leaf) .leaf))
            (.node 70921 1762530713
              (.node 70621 2566546571 (.node 70297 2134536645 .leaf .leaf) .leaf)
              (.node 72481 2072216895 (.node 71353 1423381250 .leaf .leaf) .leaf))))))
    (.node 234193 449471938
      (.node 116881 900601513
        (.node 88897 1126032480
          (.node 82561 1215209984
            (.node 77641 1289278984
              (.node 76561 1307466068
                (.node 73561 1444380722 .leaf .leaf)
                (.node 77137 1297702913 .leaf .leaf))
              (.node 80701 1243982478 (.node 79357 1338887354 .leaf .leaf) .leaf))
            (.node 85297 1176953816
              (.node 83233 1205398717
                (.node 82567 1968113534 .leaf .leaf)
                (.node 84121 1485959173 .leaf .leaf))
              (.node 88261 1708366296 (.node 88237 1148223587 .leaf .leaf) .leaf)))
          (.node 102433 1220312840
            (.node 97561 1665635256
              (.node 92041 1658309360
                (.node 90121 1671738459 .leaf .leaf)
                (.node 95401 1064585452 .leaf .leaf))
              (.node 102337 978149734 (.node 99577 1506886213 .leaf .leaf) .leaf))
            (.node 109441 914656383
              (.node 108301 971950483 (.node 104113 975502727 .leaf .leaf) .leaf)
              (.node 114601 927130287 (.node 109453 914556104 .leaf .leaf) .leaf))))
        (.node 195121 640628945
          (.node 141241 1150520877
            (.node 131113 763470511
              (.node 123127 862930584
                (.node 123121 1218728440 .leaf .leaf)
                (.node 131071 789954049 .leaf .leaf))
              (.node 140593 711990704 (.node 139753 894436783 .leaf .leaf) .leaf))
            (.node 176521 575356525
              (.node 155137 969540943
                (.node 144961 692535426 .leaf .leaf)
                (.node 165133 756966744 .leaf .leaf))
              (.node 184081 571830814 (.node 180241 562112932 .leaf .leaf) .leaf)))
          (.node 221197 480341191
            (.node 218233 465385654
              (.node 207061 484538127
                (.node 199153 502633196 .leaf .leaf)
                (.node 215953 578830324 .leaf .leaf))
              (.node 220057 460407057 (.node 218461 486356973 .leaf .leaf) .leaf))
            (.node 230773 433763520
              (.node 228223 441594591 (.node 222337 450221551 .leaf .leaf) .leaf)
              (.node 232597 435585134 (.node 231001 439662630 .leaf .leaf) .leaf)))))
      (.node 310117 523996840
        (.node 277741 378997620
          (.node 253573 400525713
            (.node 245821 412152725
              (.node 236701 528092963
                (.node 236017 424125842 .leaf .leaf)
                (.node 242173 414286270 .leaf .leaf))
              (.node 246277 431424888 (.node 246241 406516010 .leaf .leaf) .leaf))
            (.node 254941 392643430
              (.node 254257 593028123
                (.node 253801 400165904 .leaf .leaf)
                (.node 254713 392994896 .leaf .leaf))
              (.node 274093 384041834 (.node 267481 397224570 .leaf .leaf) .leaf)))
          (.node 293473 341090693
            (.node 288913 346474229
              (.node 280933 444946345
                (.node 279337 358351771 .leaf .leaf)
                (.node 282481 442508030 .leaf .leaf))
              (.node 292561 427261689 (.node 291877 522932106 .leaf .leaf) .leaf))
            (.node 302593 330810392
              (.node 299401 338394976 (.node 294157 340297558 .leaf .leaf) .leaf)
              (.node 307381 329609813 (.node 304417 349027887 .leaf .leaf) .leaf))))
        (.node 583753 180321416
          (.node 320377 316239286
            (.node 313993 318799810
              (.node 310801 341858687
                (.node 310273 324947293 .leaf .leaf)
                (.node 312397 340112170 .leaf .leaf))
              (.node 318781 333300985 (.node 316501 474550006 .leaf .leaf) .leaf))
            (.node 328357 304853890
              (.node 323797 501858616
                (.node 320833 312713931 .leaf .leaf)
                (.node 327673 305490256 .leaf .leaf))
              (.node 524287 286199349 (.node 508513 199724498 .leaf .leaf) .leaf)))
          (.node 4194271 27008569
            (.node 875647 172194204
              (.node 633001 158594736
                (.node 620233 201537247 .leaf .leaf)
                (.node 647593 193022545 .leaf .leaf))
              (.node 1751293 57992867 (.node 1048573 95463939 .leaf .leaf) .leaf))
            (.node 29212543 3426643
              (.node 13238527 8025818 (.node 4964383 25179365 .leaf .leaf) .leaf)
              (.node 39714943 2650468 (.node 33554167 3166522 .leaf .leaf) .leaf)))))))

private def raw (p : ℕ) : ℕ := table.value p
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
  1879,1889]

private def fit (c p : ℕ) : Bool :=
  if raw p = 0 then decide (scale*(p-1)+(c+1)*(2*scale) ≤ c*raw c*(p-1))
  else decide (scale+(c+1)*raw p ≤ c*raw c)

private def pairs : List (ℕ × ℕ) := [(3,5),(5,19),(7,223),(31,991),(223,1783)]

private def checkRow (c : ℕ) : Bool :=
  decide (scale ≤ c * raw c ∧ raw c * (c-1) ≤ 2*scale) &&
  if c < 991 then pairs.all (fun x => x.1 != c || fit c x.2)
  else decide (scale*(1982*c-2)+(c+1)*(2*scale) ≤ c*raw c*(1982*c-2)) &&
    [1,19].all fun r => (List.range 10).all fun e =>
      let p := 2*c*(2^e*r)-1
      decide (991 ≤ 2^e*r) || Nat.gcd p sieve.prod != 1 || p == 622477 || fit c p

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private lemma rows : table.all checkRow = true := by decide +kernel

private def fee (q : ℕ) : ℕ := if Nat.gcd q sieve.prod = 1 then
    if raw q = 0 then 2*scale/(q-1)+1 else raw q
  else 0

private def partialCost (z : ℕ) : ℕ :=
  ((List.range 10).map (fun i => fee (2^(i+1)*z-1))).sum

private def short (z : ℕ) : Bool :=
  decide (65536 ≤ z) || Nat.gcd z sieve.prod != 1 ||
    (decide (10^6*(500*z*partialCost z + scale) ≤ 169*500*z*scale) &&
      decide (10^7*(500*z*partialCost z + scale) ≤ (11180000+33*z)*500*scale))

private def block (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, x => f x
  | n+1, x => block f n x && block f n (x+2^n)

private lemma sp : (0 : ℚ) < scale := by norm_num [scale]

private lemma cop {p : ℕ} (hp : p.Prime) (ge : 1899 ≤ p) : Nat.gcd p sieve.prod = 1 := by
  have h : ∀ a ∈ sieve, 0 < a ∧ a < 1899 := by
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp (show sieve.all (fun a => decide (0 < a ∧ a < 1899)) = true by
      decide +kernel) a ha)
  apply Nat.Coprime.gcd_eq_one
  apply hp.coprime_iff_not_dvd.mpr
  suffices ∀ l : List ℕ, (∀ a ∈ l, 0 < a ∧ a < 1899) → ¬ p ∣ l.prod from this _ h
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
  exact Tree.test c checkRow table rows hc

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

private lemma smallCharge {q : ℕ} (hp : q.Prime) (hq : 1899 ≤ q) :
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

private lemma shortSum (Q : Finset ℕ) (z : ℕ) (hz : 1899 ≤ z)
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
    have hz' : (1899:ℚ) ≤ z := by exact_mod_cast hz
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

private lemma step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 ≤ p) (le : 2*c ≤ p+1)
    (fixed : c < 991 → (c,p) ∈ pairs)
    (large : 991 ≤ c → Nat.gcd p sieve.prod = 1 ∧ p ≠ 622477)
    (form : 991 ≤ c → p+1 < 1982*c → ∃ e r : ℕ, p+1 = 2*c*(2^e*r) ∧ r ∈ [1,19]) :
    (1 + 1 / (c : ℚ)) * β p ≤ β c := by
  by_cases hr : raw c = 0
  · refine (mul_le_mul_of_nonneg_left (bounds hp).2 (by positivity)).trans ?_
    rw [β,if_pos hr]; exact B_step hc le
  have h := row hr
  unfold checkRow at h
  replace h := (Bool.and_eq_true_iff.mp h).2
  split at h
  next lt =>
    apply step_fit hc hp hr
    simpa using List.all_eq_true.mp h (c,p) (fixed lt)
  next nlt =>
    have ge : 991 ≤ c := by omega
    obtain ⟨big,small⟩ := Bool.and_eq_true_iff.mp h
    by_cases hge : 1982*c ≤ p+1
    · have hl : 2 ≤ 1982*c-1 := by omega
      have ht := (bounds hp).2.trans (B_anti hl (by omega))
      refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans (step_std hc hl hr ?_)
      rw [Nat.sub_sub]; exact of_decide_eq_true big
    obtain ⟨e,r,he,mem⟩ := form ge (by omega)
    have lt : 2^e*r < 991 := by
      by_contra! h1
      have := Nat.mul_le_mul_left (2*c) h1
      omega
    have re : 0 < r := by simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; omega
    have e10 : e < 10 := by
      by_contra! h1
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h1
      have := Nat.le_mul_of_pos_right (2^e) re
      omega
    have hf := List.all_eq_true.mp (List.all_eq_true.mp small _ mem) e (List.mem_range.mpr e10)
    obtain ⟨hg,h62⟩ := large ge
    dsimp only at hf
    rw [← he,Nat.add_sub_cancel] at hf
    simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at hf
    exact step_fit hc hp hr (by rcases hf with ((h|h)|h)|h <;> omega)

private lemma shape {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hc : c.Prime)
    (hd : c ∣ p+1) (ge : 991 ≤ c) (lt : p+1 < 1982*c)
    (sq : ¬ 19*19 ∣ p+1)
    (below : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r < 991 → r = 19) :
    ∃ e r : ℕ, p+1 = 2*c*(2^e*r) ∧ r ∈ [1,19] := by
  obtain ⟨e,m,ho,eq⟩ := split_odd hp hp2 ((Nat.coprime_primes Nat.prime_two hc).mpr (by omega)) hd
  have lt' : m < 991 := by
    by_contra! hn
    have h1 := Nat.le_mul_of_pos_left m (by positivity : 0 < 2^e)
    have := Nat.mul_le_mul_left (2*c) (hn.trans h1)
    omega
  have aux : ∀ r : ℕ, r.Prime → r ∣ m → r = 19 := by
    intro r hr d
    have hr2 : r ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (h ▸ d))
    obtain ⟨k,hk⟩ := d
    have rd : r ∣ p+1 := ⟨2*c*2^e*k,by rw [eq,hk];ring⟩
    exact below r hr hr2 rd ((Nat.le_of_dvd ho.pos ⟨k,hk⟩).trans_lt lt')
  by_cases hm : m=1
  · exact ⟨e,m,eq,by simp [hm]⟩
  obtain ⟨r,k,hr,_,hk,kpos⟩ := odd_prime_factor ho hm
  have h1 := aux r hr ⟨k,hk⟩
  have k1 : k = 1 := by
    by_contra ne
    have h3 := aux k.minFac (Nat.minFac_prime ne) ((Nat.minFac_dvd _).trans (show k ∣ m by rw [hk];simp))
    obtain ⟨t,ht⟩ := Nat.minFac_dvd k
    rw [h3] at ht
    apply sq
    exact ⟨2*c*2^e*t,by rw [eq,hk,ht,h1];ring⟩
  exact ⟨e,m,eq,by simp [hk,k1,h1]⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private lemma step19 {p : ℕ} (hp : p.Prime) (ge : 1899 ≤ p) (hd : 19 ∣ p+1)
    (cl : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r = 19 ∨ 5370 ≤ r)
    (sq : ¬ 19*19 ∣ p+1) : (1 + 1 / (19 : ℚ)) * β p ≤ β 19 := by
  have hr : raw 19 ≠ 0 := by decide +kernel
  by_cases hi : 38*8700 ≤ p+1
  · have hl : 2 ≤ 38*8700-1 := by decide
    have ht := (bounds hp.two_le).2.trans (B_anti hl (by omega))
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (step_std (by decide) hl hr (by decide +kernel))
  obtain ⟨e,m,ho,eq⟩ := split_odd hp (by omega) (by decide : Nat.Coprime 2 19) hd
  have hm := Nat.le_mul_of_pos_left m (by positivity : 0 < 2^e)
  have hg := cop hp ge
  apply step_fit (by decide) hp.two_le hr
  by_cases h : m = 1
  · rw [h,mul_one] at eq
    have le : e < 14 := by
      by_contra! l
      have := Nat.pow_le_pow_right (by decide : 0 < 2) l
      omega
    have h : (List.range 14).all (fun i => Nat.gcd (38*2^i-1) sieve.prod != 1) = true := by decide +kernel
    have h0 := List.all_eq_true.mp h e (List.mem_range.mpr le)
    change (Nat.gcd (2*19*2^e-1) sieve.prod != 1) = true at h0
    simp [← eq,hg] at h0
  obtain ⟨r,k,hr,hr2,hk,kpos⟩ := odd_prime_factor ho h
  have l := cl r hr hr2 ⟨2*19*2^e*k,by rw [eq,hk]; ring⟩
  have lr := l.resolve_left (by
    intro er
    exact sq ⟨2*2^e*k,by rw [eq,hk,er];ring⟩)
  have kr := Nat.le_mul_of_pos_right r kpos
  have k1 : k = 1 := by
    by_contra ne
    have := Nat.mul_le_mul_left r (show 2 ≤ k by omega)
    omega
  rw [k1,mul_one] at hk
  have e1 : e = 0 := by
    by_contra ne
    have := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ e by omega))
    omega
  rw [e1,pow_zero,one_mul,hk] at eq
  have cert : block (fun z => Nat.gcd z sieve.prod != 1 || Nat.gcd (38*z-1) sieve.prod != 1 ||
      decide (8700 ≤ z) || fit 19 (38*z-1)) 12 5370 = true := by decide +kernel
  have h1 := block_pass cert lr (by omega)
  change p+1=38*r at eq
  simpa [← eq,hg,cop hr (by omega),show ¬8700 ≤ r by omega] using h1

private lemma roots {S P : Finset ℕ} {m K K' : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S)
    (eq : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hS : ∀ z ∈ S, 5370 ≤ z)
    (sub : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P)
    (gap : ∀ p ∈ P, p < 1899 → p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 991 ∨ p = 1783) :
    ∃ L ⊆ P, (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ S) ∧
      (∏ p ∈ P, (1 + 1/(p:ℚ))) ≤ ∏ q ∈ L, β q := by
  obtain ⟨mem,_,uniq,_,_,sq,_⟩ := facts hP hK eq
  obtain ⟨f,hf⟩ := exists_child (insert 19 S)
  let g := fun p => if p = 622477 ∨ (f p = 1 ∧ 19 ∣ p+1) then 19 else f p
  have gdata : ∀ p, g p ∣ p+1 ∧ (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ S) ∧
      (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ S) := by
    intro p
    dsimp [g]
    split
    next he =>
      refine ⟨he.elim (fun e => by subst p;decide) (fun e => e.2),fun e => by omega,
        fun _ => ⟨by norm_num,by decide,fun h => by have := hS _ h;omega⟩⟩
    next he =>
      refine ⟨(hf p).1,fun e c pc nc d => ?_,fun ne => ?_⟩
      · exact (mem_insert.mp ((hf p).2.1 e c pc nc d)).resolve_left
          (fun h => he (Or.inr ⟨e,h ▸ d⟩))
      · obtain ⟨pr,odd,out⟩ := (hf p).2.2.1 ne
        exact ⟨pr,odd,fun h => out (mem_insert_of_mem h)⟩
  have gn : ∀ p, g p ∈ P → g p ≠ 1 := fun _ h => (hP _ h).1.ne_one
  have gl : ∀ p ∈ P, g p ∈ P → 2*g p ≤ p+1 := fun _ h hg =>
    two_mul_le (hP _ hg).1 (hP _ hg).2 (hP _ h).1 (hP _ h).2 (gdata _).1
  let L := P.filter (fun p => g p ∉ P)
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
  have d := (gdata p).1
  have cp := (hP _ hg).1
  have l := gl _ hp hg
  have s19 := sq 19 (by norm_num) (by decide) (fun h => by have := hS 19 h;omega) p hp
  have force : ∀ c q : ℕ, c.Prime → c ≠ 2 → c < 1899 → q ∈ P → c ∣ q+1 → c ∣ p+1 → p = q :=
    fun c q hc hc2 lt hq d d' => uniq c hc hc2 (fun h => by have := hS c h;omega) p hp q hq d' d
  by_cases e : p = 622477 ∨ (f p = 1 ∧ 19 ∣ p+1)
  · have ge : g p = 19 := if_pos e
    rw [ge] at d ⊢
    rcases e with rfl|⟨ef,_⟩
    · exact step_fit (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    apply step19 (hP _ hp).1 _ d _ s19
    · by_contra! lt
      rcases gap _ hp lt with h|h|h|h|h|h|h|h <;> omega
    · intro r pr nr rd
      exact (mem_insert.mp ((hf p).2.1 ef r pr nr rd)).imp_right (hS _)
  have cf : g p = f p := if_neg e
  have below : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r < 991 → r = 19 ∨ g p ≤ r := by
    intro r hr hr2 rd lt
    by_cases ne : r = 19
    · exact Or.inl ne
    have ns : r ∉ insert 19 S := fun h => by have := hS r ((mem_insert.mp h).resolve_left ne);omega
    exact Or.inr (cf ▸ (hf p).2.2.2 r hr hr2 ns rd)
  refine step cp.two_le (hP _ hp).1.two_le l ?_ ?_ ?_
  · intro h0
    rcases gap _ hg (by omega) with he|he|he|he|he|he|he|he <;> try omega
    · have := force 3 5 (by norm_num) (by decide) (by decide) (sub (by decide)) (by decide) (he ▸ d)
      rw [he,this]; decide
    · have := force 5 19 (by norm_num) (by decide) (by decide) (sub (by decide)) (by decide) (he ▸ d)
      rw [he,this]; decide
    · have := force 7 223 (by norm_num) (by decide) (by decide) (sub (by decide)) (by decide) (he ▸ d)
      rw [he,this]; decide
    · have hh := (hf p).2.2.1 (show f p ≠ 1 by omega)
      exact (hh.2.2 (by rw [← cf,he];simp)).elim
    · have := force 31 991 (by norm_num) (by decide) (by decide) (sub (by decide)) (by decide) (he ▸ d)
      rw [he,this]; decide
    · have := force 223 1783 (by norm_num) (by decide) (by decide) (sub (by decide)) (by decide) (he ▸ d)
      rw [he,this]; decide
  · intro ge
    exact ⟨cop (hP _ hp).1 (by omega),fun he => e (Or.inl he)⟩
  · intro ge lt
    apply shape (hP _ hp).1 (hP _ hp).2 cp d ge lt s19
    exact fun r pr nr rd lt => (below r pr nr rd lt).resolve_right (by omega)

private lemma longCost (z : ℕ) (hz : 5370 ≤ z) (Q : Finset ℕ)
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
    have h1 : (5370:ℚ) ≤ z := by exact_mod_cast hz
    have h2 : (0:ℚ) < z := by linarith
    refine (le_of_add_le_add_left h).trans ?_
    split
    · have h3 : (0:ℚ) < 3*z-4 := by linarith
      field_simp; linarith
    · have h3 : (0:ℚ) < 3*z-2 := by linarith
      field_simp; linarith
  · rw [sum_empty];positivity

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

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma short_ok : block short 16 5370 = true := by decide +kernel

private def seed : ℕ := 64461232291997958235368844289

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private lemma seed_ok : block (fun i => decide (¬(256*i+1) ∣ seed)) 16 1 = true := by decide +kernel

private lemma fifth {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (small : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n)
    (ha : 0 < padicValNat 2 n) (hr : padicValNat 2 n % (2*12928) = 12928) :
    ∃ x ∈ S, 10000000 ≤ x ∧ x ≠ 59649589127497217 ∧ x ≠ 5704689200685129054721 := by
  obtain ⟨x,hx,dx,rx⟩ := exists_prime_mod3 seed (by decide)
  have n2 : x ≠ 2 := fun e => (by decide : ¬2 ∣ seed) (e ▸ dx)
  have n5 : x ≠ 5 := fun e => (by decide : ¬5 ∣ seed) (e ▸ dx)
  have dvd : x ∣ 2^12928+1 := dx.trans (by rw [show 12928=128*101 by decide,pow_mul];decide +kernel)
  have xx := hx.two_le
  obtain ⟨i,hi⟩ := direct_order_dvd hx (by omega) (k:=7) (by decide) dvd
  refine ⟨x,charge_repeats hn hS small h5 hx n2 n5 (seed_member hn ha hr hx n2 dvd) rx,?_,
    fun e => (by decide : ¬59649589127497217 ∣ seed) (e ▸ dx),
    fun e => (by decide : ¬5704689200685129054721 ∣ seed) (e ▸ dx)⟩
  by_contra! lt
  norm_num at hi
  have fail := of_decide_eq_true (block_pass seed_ok (z:=i) (by omega) (by omega))
  rw [show 256*i+1=x by omega] at fail
  exact fail dx

private def charge (z : ℕ) : ℚ :=
  if z = 51713 then 12/10^8
  else if z = 77569 then 973/10^8
  else if z = 155137 then 352/10^8
  else min (169/10^6) (min (1118/1000*rho z + 33/10^7) (1334/1000*rho z))

private lemma fiberCost (z : ℕ) (hz : 5370 ≤ z) (pz : z.Prime) (Q : Finset ℕ)
    (pr : ∀ q ∈ Q, q.Prime)
    (mod3 : ∀ q ∈ Q, (q+1)%3=2)
    (eq : ∀ q ∈ Q, ∃ i : ℕ, 1 ≤ i ∧ q+1=2^i*z) :
    ∑ q ∈ Q, (β q-1) ≤ charge z := by
  have h := shortSum Q z (by omega) pr eq
  by_cases e : z=51713
  · subst z
    rw [show partialCost 51713 = 8025818 by decide +kernel] at h
    exact h.trans (by norm_num [scale,charge])
  by_cases e' : z=77569
  · subst z
    rw [show partialCost 77569 = 969540943 by decide +kernel] at h
    exact h.trans (by norm_num [scale,charge])
  by_cases e'' : z=155137
  · subst z
    rw [show partialCost 155137 = 350126658 by decide +kernel] at h
    exact h.trans (by norm_num [scale,charge])
  have long := longCost z hz _ pr mod3 eq
  simp only [charge,e,e',e'',if_false]
  have zp : (0:ℚ) < z := by exact_mod_cast (by omega : 0 < z)
  by_cases large : 65536 ≤ z
  · have upper : (1:ℚ)/z ≤ 1/65536 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large)
    exact le_min (by linarith) (le_min (by unfold rho;linarith) long)
  have key := block_pass short_ok hz (show z < 5370+2^16 by omega)
  simp only [short,decide_eq_true_eq,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,
    cop pz (by omega),ne_eq,not_true_eq_false,large,false_or] at key
  have h1 : (10:ℚ)^6*(500*z*partialCost z+scale) ≤ 169*500*z*scale := by exact_mod_cast key.1
  have h2 : (10:ℚ)^7*(500*z*partialCost z+scale) ≤ (11180000+33*z)*500*scale := by exact_mod_cast key.2
  have := sp
  refine le_min (h.trans ?_) (le_min (h.trans ?_) long)
  · field_simp;linarith
  · unfold rho;field_simp;linarith

private lemma individual {z : ℕ} (_hz : 5370 ≤ z) :
    charge z ≤ 169/10^6 ∧ charge z ≤ 1118/1000*rho z + 33/10^7 ∧ charge z ≤ 1334/1000*rho z := by
  unfold charge
  split
  next h => subst z;norm_num [rho]
  split
  next h => subst z;norm_num [rho]
  split
  next h => subst z;norm_num [rho]
  exact ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

private def Core (S : Finset ℕ) : Prop :=
  ∃ x w : ℕ, 10000000 ≤ x ∧ x ≠ 59649589127497217 ∧ x ≠ 5704689200685129054721 ∧
    (w = 155137 ∨ w = 77569) ∧
    ({x,59649589127497217,5704689200685129054721,51713,w} : Finset ℕ) ⊆ S

private lemma packing {w m : ℕ} {x y : ℚ} (pair : w = 155137 ∨ w = 77569)
    (residual : ∀ k : ℕ, k ≤ m → ((k:ℚ)+8)*(x+rho 51713+rho w) ≤ 4/2097)
    (a : y ≤ (m:ℚ) * (169/10^6)) (b : y ≤ 1118/1000*x+(m:ℚ)*(33/10^7))
    (c : y ≤ 1334/1000*x) : y + (254/10^9 + charge w) ≤ 195/10^6 := by
  by_cases small : m ≤ 1
  · have l : (m:ℚ) ≤ 1 := by exact_mod_cast small
    rcases pair with rfl|rfl <;> norm_num [charge] <;> linarith only [l,a]
  by_cases large : 4 ≤ m
  · have l := residual 4 large
    rcases pair with rfl|rfl <;> norm_num [charge,rho] at l ⊢ <;> linarith only [l,c]
  have l := residual m le_rfl
  have d : m = 2 ∨ m = 3 := by omega
  rcases d with rfl | rfl <;> rcases pair with rfl|rfl <;>
    norm_num [charge,rho] at b l ⊢ <;> linarith only [b,l]

set_option maxHeartbeats 500000 in
private lemma totals {S : Finset ℕ} (ad : ∀ z ∈ S, S.card + 3 ≤ z)
    (cap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (core : Core S) : (∀ z ∈ S, 5370 ≤ z) ∧ ∑ z ∈ S, charge z ≤ 195/10^6 := by
  obtain ⟨x,w,hx,ne1,ne2,pair,sub⟩ := core
  let C : Finset ℕ := {x,59649589127497217,5704689200685129054721,51713,w}
  let T := S \ C
  have cardC : C.card = 5 := by
    rcases pair with rfl|rfl <;> norm_num [C,card_insert_of_notMem,ne1,ne2,
      show x ≠ 51713 by omega,show x ≠ 155137 by omega,show x ≠ 77569 by omega]
  have cardT : T.card + 5 = S.card := cardC ▸ card_sdiff_add_card_eq_card sub
  have Cbig : ∀ z ∈ C, 5370 ≤ z := by
    intro z hz
    simp only [C,mem_insert,mem_singleton] at hz
    omega
  have Cmass : rho 51713 + rho w ≤ ∑ z ∈ C, rho z := by
    rw [← sum_pair (show 51713 ≠ w by omega)]
    exact sum_le_sum_of_subset_of_nonneg (fun z hz => mem_insert_of_mem (mem_insert_of_mem
      (mem_insert_of_mem hz))) (fun _ _ _ => by unfold rho; positivity)
  have residual : ∀ k : ℕ, k ≤ T.card → ((k:ℚ)+8)*((∑ z ∈ T, rho z)+rho 51713+rho w) ≤ 4/2097 := by
    intro k hk
    have h := capSum S ad cap (k+5) (by omega)
    rw [← sum_sdiff sub] at h
    push_cast at h
    rw [add_assoc,show (k:ℚ)+8=k+5+3 by ring]
    exact (mul_le_mul_of_nonneg_left (add_le_add_right Cmass _) (by positivity)).trans h
  have big : ∀ z ∈ T, 5370 ≤ z := by
    by_cases emp : T = ∅
    · simp [emp]
    have l := residual 1 (card_pos.mpr (nonempty_iff_ne_empty.mpr emp))
    apply floor_of_sum (fun z hz => by have := ad z (mem_sdiff.mp hz).1;omega) (by decide)
    rcases pair with rfl|rfl <;> norm_num [rho] at l ⊢ <;> linarith
  constructor
  · intro z hz
    by_cases h : z ∈ C
    · exact Cbig z h
    · exact big z (mem_sdiff.mpr ⟨hz,h⟩)
  have cm : (∑ z ∈ C, charge z) ≤ 254/10^9 + charge w := by
    have q := (individual (z:=x) (by omega)).2.2
    have i : rho x ≤ 1/10000000 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hx)
    have r := (individual (z:=59649589127497217) (by decide)).2.2
    have s := (individual (z:=5704689200685129054721) (by decide)).2.2
    have n1 : x ∉ ({59649589127497217,5704689200685129054721,51713,w} : Finset ℕ) := by
      simp only [mem_insert,mem_singleton];omega
    have n2 : 59649589127497217 ∉ ({5704689200685129054721,51713,w} : Finset ℕ) := by
      simp only [mem_insert,mem_singleton];omega
    have n3 : 5704689200685129054721 ∉ ({51713,w} : Finset ℕ) := by simp only [mem_insert,mem_singleton];omega
    unfold C
    rw [sum_insert n1,sum_insert n2,sum_insert n3,sum_pair (show 51713 ≠ w by omega),
      show charge 51713=12/10^8 by norm_num [charge]]
    norm_num [rho] at r s
    linarith
  rw [← sum_sdiff sub]
  apply le_trans (add_le_add_right cm (∑ z ∈ T, charge z))
  apply packing pair residual
  · have b := sum_le_sum fun z hz => (individual (big z hz)).1
    rwa [sum_const,nsmul_eq_mul] at b
  · have b := sum_le_sum fun z hz => (individual (big z hz)).2.1
    rwa [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at b
  · have b := sum_le_sum fun z hz => (individual (big z hz)).2.2
    rwa [← mul_sum] at b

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
    (pr : ∀ z ∈ S, z.Prime) (big : ∀ z ∈ S, 5370 ≤ z)
    (small : ∑ z ∈ S, rho z ≤ 318/10^6) (bound : ∑ z ∈ S, charge z ≤ 195/10^6)
    (prQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (mod3 : ∀ q ∈ Q, (q+1)%3 = 2)
    (ne : ∀ q ∈ Q, oddPart q ≠ 1)
    (leaf : ∀ q ∈ Q, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ S) :
    (∏ q ∈ Q, β q) ≤ 1/(1-1955/10^7) := by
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
  have hsum : ∑ q ∈ Q, (β q-1) ≤ 1955/10^7 := by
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
    (small : q < 1899 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) :
    q ∈ ms := by
  have h : (List.range 31).all (fun i => let v := 2^i-1
    decide (v ∈ ms) || (if v < 1899 then !([3,5,7,19,31,223,991,1783].contains v)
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
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  next ge => simp [cop p (by omega)]

private lemma ms_prod {Q : Finset ℕ} (pr : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (eq : ∀ q ∈ Q, oddPart q = 1)
    (gap : ∀ q ∈ Q, q < 1899 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) :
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
      ((∏ q ∈ ms, β q) * (2147483648/2147483644) * (1/(1-1955/10^7))) < 2 := by
  have a : raw 3 = 68422071518887 := by decide +kernel
  have b : raw 7 = 14863098365522 := by decide +kernel
  have c : raw 31 = 3343018075131 := by decide +kernel
  have d : raw 8191 = 18320061454 := by decide +kernel
  have e : raw 131071 = 789954049 := by decide +kernel
  have f : raw 524287 = 286199349 := by decide +kernel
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
    (sub : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P)
    (gap : ∀ p ∈ P, p < 1899 → p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 991 ∨ p = 1783)
    (core : Core S) : False := by
  have ad := fun z hz => (hS z hz).2.2
  obtain ⟨big,cost⟩ := totals ad cap core
  have small : ∑ z ∈ S, rho z ≤ 318/10^6 := by
    have := capSum S ad cap 3 card
    norm_num at this;linarith
  obtain ⟨L,sl,leaf,prod⟩ := roots hP hK eq (fun z hz => le_trans (by decide) (big z hz)) sub gap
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

private lemma ratio_bound {S : Finset ℕ} (ad : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z)
    (cap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (big : ∀ z ∈ S, 5370 ≤ z) :
    (∏ z ∈ S, (1 + 1/(z : ℚ)^2)) ≤ 1+1/(2097*2100) := by
  refine le_trans ?_ ((prod_one_add_mul_le S (fun z => 4/(z:ℚ)) (1/(4*2100))
    (by norm_num) (by norm_num) (fun _ _ => by positivity)).trans ?_)
  · refine prod_le_prod (fun _ _ => by positivity) fun z hz => ?_
    have h : (5370:ℚ) ≤ z := by exact_mod_cast big z hz
    have p : (0:ℚ) < z := by linarith
    field_simp;linarith
  · linarith [adm_hY ad cap]

end Layer12928
open Layer12928

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1_H3_R2.H1 := by
  intro n S a h _ hS ad cap h3 h5 h7 h19 h31 h223 h991 h1783 small hm _ _ hr hq1 hq2 hz hw
  have ha : 0 < padicValNat 2 n := lt_of_lt_of_le (by decide : 0 < 896) hm
  have h2 : 2 ∣ n := by
    by_contra nd
    rw [padicValNat.eq_zero_of_not_dvd nd] at ha
    contradiction
  obtain ⟨x,hx,large,n1,n2⟩ := fifth h hS (fun p hp => (ad p hp).1) h5 ha hr
  have core : Core S := by
    rcases hw with w|w
    · exact ⟨x,155137,large,n1,n2,Or.inl rfl,
        insert_subset hx (insert_subset hq1 (insert_subset hq2 (insert_subset hz (singleton_subset_iff.mpr w))))⟩
    · exact ⟨x,77569,large,n1,n2,Or.inr rfl,
        insert_subset hx (insert_subset hq1 (insert_subset hq2 (insert_subset hz (singleton_subset_iff.mpr w))))⟩
  obtain ⟨K,K',P,hP,hK,_,ratio,eq,spec⟩ := setup7 h hS h2
  have hN := fun z hz => And.intro ((hS z).mp hz).1 (ad z hz)
  have big := (totals (fun z hz => (ad z hz).2) cap core).1
  have kp : 0 < K := Nat.pos_of_ne_zero (fun e => by
    have := big 2 (hK 2 Nat.prime_two (by rw [e];simp));contradiction)
  have card : 3 ≤ S.card := by
    have sub : ({59649589127497217,5704689200685129054721,51713} : Finset ℕ) ⊆ S :=
      insert_subset hq1 (insert_subset hq2 (singleton_subset_iff.mpr hz))
    exact le_trans (by decide) (card_le_card sub)
  have sub : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P := by
    intro q hq
    apply (spec q).mpr
    have lt : q < 5370 := (by decide : ∀ z ∈ ({3,5,7,19,31,223,991,1783} : Finset ℕ), z < 5370) q hq
    refine ⟨?_,?_,?_,fun e => (not_le_of_gt lt) (big q e)⟩ <;>
      simp only [mem_insert,mem_singleton] at hq <;>
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | norm_num
  refine deficient hP hK kp eq (le_trans (by decide : 48 ≤ 896) hm)
    (ratio.trans (ratio_bound hN cap big)) hN cap card sub ?_ core
  intro q hq lt
  obtain ⟨pr,ne,d,_⟩ := (spec q).mp hq
  exact (small q pr d lt).resolve_left ne
