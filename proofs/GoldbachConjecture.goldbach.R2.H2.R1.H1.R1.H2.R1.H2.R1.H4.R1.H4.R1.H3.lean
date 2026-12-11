import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

namespace AuxGoldbachShell3

open Finset Real

def denomL : ℕ := 785314043869170816000

def oddList : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]

def evenList : List ℕ := [15, 21, 33, 35, 39, 51, 55, 57, 65, 69, 77, 85, 87, 91, 93, 95, 111, 115, 119, 123, 129, 133, 141, 143, 145, 155, 159, 161, 177]

def oddWeight : ℕ → ℕ
  | 3 => 427014511353861631200
  | 5 => 314125617547668326400
  | 7 => 253590993332753076000
  | 11 => 187493727973764532320
  | 13 => 167697269784562518000
  | 17 => 138657010870650472200
  | 19 => 128158889103649404000
  | 23 => 111550290322325400000
  | 29 => 94307802589645959600
  | 31 => 89656686675063668160
  | 37 => 78531404386917081600
  | 41 => 72886959696607416360
  | 43 => 70117325345461680000
  | 47 => 65727371062963209600
  | 53 => 59842440362145949200
  | 59 => 55175081530463294400
  | 61 => 53663126331060005760
  | 67 => 49974530064401779200
  | 71 => 47820015885604865760
  | 73 => 46764360598459303800
  | 79 => 43922211748452021600
  | 83 => 42258514860642880800
  | 89 => 40046554225714818600
  | 97 => 37322867970344706750
  | 101 => 36222610273465503888
  | 103 => 35608602479361912000
  | 107 => 34542704995660461600
  | 109 => 34084810931821650000
  | 113 => 33130436225730643800
  | 127 => 30150449898548522400
  | 131 => 29449276645093905600
  | 137 => 28366582650788982600
  | 139 => 28026606275765697600
  | 149 => 26530879860444960000
  | 151 => 26242577632628124768
  | 157 => 25422025138072516800
  | 163 => 24662254309780287200
  | 167 => 24186253308922504800
  | _ => 0

def evenWeight : ℕ → ℕ
  | 15 => 266270542999390729800
  | 21 => 199600652816747582400
  | 33 => 137429957677104892800
  | 35 => 116570053386830043000
  | 39 => 120251212967466781200
  | 51 => 96630438991714377750
  | 55 => 78776815025626197480
  | 57 => 88347829935281716800
  | 65 => 68305961107370586600
  | 69 => 75631096838536621200
  | 77 => 56935268180514884160
  | 85 => 54603867112778283300
  | 87 => 62755006184188203600
  | 91 => 49218466985550462600
  | 93 => 59389374567606042960
  | 95 => 49763823960459609000
  | 111 => 51399894885187048200
  | 115 => 42389110322483652000
  | 119 => 39163447760663075850
  | 123 => 47241547951504806900
  | 129 => 45459399265640989200
  | 133 => 35629989027397564800
  | 141 => 42253309969047777600
  | 143 => 32557811402076040080
  | 145 => 34971016016049012900
  | 155 => 33048632679494271840
  | 159 => 38321815121500402800
  | 161 => 30267312107457625200
  | 177 => 35119108642856238000
  | _ => 0

def okM (m : ℕ) : Bool :=
  let ow := (oddList.filter (fun d => Nat.beq (Nat.gcd d (2 * m)) 1)).foldl (fun acc d => acc + oddWeight d) 0
  let ew := (evenList.filter (fun d => Nat.beq (Nat.gcd d (2 * m)) 1)).foldl (fun acc d => acc + evenWeight d) 0
  Nat.ble (denomL + ew + 1) ow

set_option maxRecDepth 200000 in
private lemma oddList_nodup : oddList.Nodup := by decide +kernel
set_option maxRecDepth 200000 in
private lemma evenList_nodup : evenList.Nodup := by decide +kernel

private lemma foldl_add_eq_sum (w : ℕ → ℕ) :
    ∀ (l : List ℕ) (acc : ℕ), l.foldl (fun a d => a + w d) acc = acc + (l.map w).sum
  | [], acc => by simp
  | d :: ds, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_add_eq_sum w ds (acc + w d)]
    omega

private lemma log_ge_rat80 {k d : ℕ} (hd : (0 : ℝ) < d)
    (htest : 27183 ^ k ≤ d ^ 80 * 10000 ^ k) : (k : ℝ) / 80 ≤ Real.log (d : ℝ) := by
  rw [Real.le_log_iff_exp_le hd]
  by_contra! hlt
  have hpow : (d : ℝ) ^ 80 < (Real.exp ((k : ℝ) / 80)) ^ 80 :=
    pow_lt_pow_left₀ hlt hd.le (by decide)
  rw [← Real.exp_nat_mul] at hpow
  have hid : ((80 : ℕ) : ℝ) * ((k : ℝ) / 80) = (k : ℝ) := by push_cast; ring
  rw [hid, show Real.exp (k : ℝ) = (Real.exp 1) ^ k by simp] at hpow
  have he : (Real.exp 1) ^ k ≤ (27183 / 10000 : ℝ) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) k
  have htR : (27183 : ℝ) ^ k ≤ (d : ℝ) ^ 80 * (10000 : ℝ) ^ k := by exact_mod_cast htest
  have hdiv : (27183 / 10000 : ℝ) ^ k ≤ (d : ℝ) ^ 80 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact htR
  linarith

private lemma log_le_rat80 {k d : ℕ} (hd : (0 : ℝ) < d)
    (htest : d ^ 80 * 100000 ^ k ≤ 271828 ^ k) : Real.log (d : ℝ) ≤ (k : ℝ) / 80 := by
  rw [Real.log_le_iff_le_exp hd]
  by_contra! hlt
  have hpow : (Real.exp ((k : ℝ) / 80)) ^ 80 < (d : ℝ) ^ 80 :=
    pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by decide)
  rw [← Real.exp_nat_mul] at hpow
  have hid : ((80 : ℕ) : ℝ) * ((k : ℝ) / 80) = (k : ℝ) := by push_cast; ring
  rw [hid, show Real.exp (k : ℝ) = (Real.exp 1) ^ k by simp] at hpow
  have he : (271828 / 100000 : ℝ) ^ k ≤ (Real.exp 1) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k
  have htR : (d : ℝ) ^ 80 * (100000 : ℝ) ^ k ≤ (271828 : ℝ) ^ k := by exact_mod_cast htest
  have hdiv : (d : ℝ) ^ 80 ≤ (271828 / 100000 : ℝ) ^ k := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact htR
  linarith

set_option maxRecDepth 200000 in
private lemma oddWeight_le {d : ℕ} (hd : d ∈ oddList.toFinset) :
    (oddWeight d : ℝ) / (denomL : ℝ) ≤ Real.log (d : ℝ) / (Nat.totient d : ℝ) := by
  simp only [oddList, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false, denomL] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hlog : (87 : ℝ) / 80 ≤ Real.log (3 : ℝ) :=
      log_ge_rat80 (k := 87) (d := 3) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 3 = 2 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (128 : ℝ) / 80 ≤ Real.log (5 : ℝ) :=
      log_ge_rat80 (k := 128) (d := 5) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 5 = 4 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (155 : ℝ) / 80 ≤ Real.log (7 : ℝ) :=
      log_ge_rat80 (k := 155) (d := 7) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 7 = 6 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (191 : ℝ) / 80 ≤ Real.log (11 : ℝ) :=
      log_ge_rat80 (k := 191) (d := 11) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 11 = 10 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (205 : ℝ) / 80 ≤ Real.log (13 : ℝ) :=
      log_ge_rat80 (k := 205) (d := 13) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 13 = 12 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (226 : ℝ) / 80 ≤ Real.log (17 : ℝ) :=
      log_ge_rat80 (k := 226) (d := 17) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 17 = 16 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (235 : ℝ) / 80 ≤ Real.log (19 : ℝ) :=
      log_ge_rat80 (k := 235) (d := 19) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 19 = 18 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (250 : ℝ) / 80 ≤ Real.log (23 : ℝ) :=
      log_ge_rat80 (k := 250) (d := 23) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 23 = 22 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (269 : ℝ) / 80 ≤ Real.log (29 : ℝ) :=
      log_ge_rat80 (k := 269) (d := 29) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 29 = 28 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (274 : ℝ) / 80 ≤ Real.log (31 : ℝ) :=
      log_ge_rat80 (k := 274) (d := 31) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 31 = 30 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (288 : ℝ) / 80 ≤ Real.log (37 : ℝ) :=
      log_ge_rat80 (k := 288) (d := 37) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 37 = 36 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (297 : ℝ) / 80 ≤ Real.log (41 : ℝ) :=
      log_ge_rat80 (k := 297) (d := 41) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 41 = 40 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (300 : ℝ) / 80 ≤ Real.log (43 : ℝ) :=
      log_ge_rat80 (k := 300) (d := 43) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 43 = 42 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (308 : ℝ) / 80 ≤ Real.log (47 : ℝ) :=
      log_ge_rat80 (k := 308) (d := 47) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 47 = 46 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (317 : ℝ) / 80 ≤ Real.log (53 : ℝ) :=
      log_ge_rat80 (k := 317) (d := 53) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 53 = 52 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (326 : ℝ) / 80 ≤ Real.log (59 : ℝ) :=
      log_ge_rat80 (k := 326) (d := 59) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 59 = 58 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (328 : ℝ) / 80 ≤ Real.log (61 : ℝ) :=
      log_ge_rat80 (k := 328) (d := 61) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 61 = 60 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (336 : ℝ) / 80 ≤ Real.log (67 : ℝ) :=
      log_ge_rat80 (k := 336) (d := 67) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 67 = 66 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (341 : ℝ) / 80 ≤ Real.log (71 : ℝ) :=
      log_ge_rat80 (k := 341) (d := 71) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 71 = 70 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (343 : ℝ) / 80 ≤ Real.log (73 : ℝ) :=
      log_ge_rat80 (k := 343) (d := 73) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 73 = 72 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (349 : ℝ) / 80 ≤ Real.log (79 : ℝ) :=
      log_ge_rat80 (k := 349) (d := 79) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 79 = 78 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (353 : ℝ) / 80 ≤ Real.log (83 : ℝ) :=
      log_ge_rat80 (k := 353) (d := 83) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 83 = 82 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (359 : ℝ) / 80 ≤ Real.log (89 : ℝ) :=
      log_ge_rat80 (k := 359) (d := 89) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 89 = 88 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (365 : ℝ) / 80 ≤ Real.log (97 : ℝ) :=
      log_ge_rat80 (k := 365) (d := 97) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 97 = 96 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (369 : ℝ) / 80 ≤ Real.log (101 : ℝ) :=
      log_ge_rat80 (k := 369) (d := 101) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 101 = 100 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (370 : ℝ) / 80 ≤ Real.log (103 : ℝ) :=
      log_ge_rat80 (k := 370) (d := 103) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 103 = 102 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (373 : ℝ) / 80 ≤ Real.log (107 : ℝ) :=
      log_ge_rat80 (k := 373) (d := 107) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 107 = 106 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (375 : ℝ) / 80 ≤ Real.log (109 : ℝ) :=
      log_ge_rat80 (k := 375) (d := 109) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 109 = 108 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (378 : ℝ) / 80 ≤ Real.log (113 : ℝ) :=
      log_ge_rat80 (k := 378) (d := 113) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 113 = 112 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (387 : ℝ) / 80 ≤ Real.log (127 : ℝ) :=
      log_ge_rat80 (k := 387) (d := 127) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 127 = 126 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (390 : ℝ) / 80 ≤ Real.log (131 : ℝ) :=
      log_ge_rat80 (k := 390) (d := 131) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 131 = 130 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (393 : ℝ) / 80 ≤ Real.log (137 : ℝ) :=
      log_ge_rat80 (k := 393) (d := 137) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 137 = 136 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (394 : ℝ) / 80 ≤ Real.log (139 : ℝ) :=
      log_ge_rat80 (k := 394) (d := 139) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 139 = 138 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (400 : ℝ) / 80 ≤ Real.log (149 : ℝ) :=
      log_ge_rat80 (k := 400) (d := 149) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 149 = 148 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (401 : ℝ) / 80 ≤ Real.log (151 : ℝ) :=
      log_ge_rat80 (k := 401) (d := 151) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 151 = 150 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (404 : ℝ) / 80 ≤ Real.log (157 : ℝ) :=
      log_ge_rat80 (k := 404) (d := 157) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 157 = 156 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (407 : ℝ) / 80 ≤ Real.log (163 : ℝ) :=
      log_ge_rat80 (k := 407) (d := 163) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 163 = 162 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith
  · have hlog : (409 : ℝ) / 80 ≤ Real.log (167 : ℝ) :=
      log_ge_rat80 (k := 409) (d := 167) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 167 = 166 := Nat.totient_prime (by decide)
    rw [htot]; simp only [oddWeight]; push_cast; linarith

set_option maxRecDepth 200000 in
private lemma evenWeight_ge {d : ℕ} (hd : d ∈ evenList.toFinset) :
    Real.log (d : ℝ) / (Nat.totient d : ℝ) ≤ (evenWeight d : ℝ) / (denomL : ℝ) := by
  simp only [evenList, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false, denomL] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hlog : Real.log (15 : ℝ) ≤ (217 : ℝ) / 80 :=
      log_le_rat80 (k := 217) (d := 15) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 15 = 8 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (21 : ℝ) ≤ (244 : ℝ) / 80 :=
      log_le_rat80 (k := 244) (d := 21) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 21 = 12 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (33 : ℝ) ≤ (280 : ℝ) / 80 :=
      log_le_rat80 (k := 280) (d := 33) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 33 = 20 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (35 : ℝ) ≤ (285 : ℝ) / 80 :=
      log_le_rat80 (k := 285) (d := 35) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 35 = 24 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (39 : ℝ) ≤ (294 : ℝ) / 80 :=
      log_le_rat80 (k := 294) (d := 39) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 39 = 24 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (51 : ℝ) ≤ (315 : ℝ) / 80 :=
      log_le_rat80 (k := 315) (d := 51) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 51 = 32 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (55 : ℝ) ≤ (321 : ℝ) / 80 :=
      log_le_rat80 (k := 321) (d := 55) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 55 = 40 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (57 : ℝ) ≤ (324 : ℝ) / 80 :=
      log_le_rat80 (k := 324) (d := 57) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 57 = 36 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (65 : ℝ) ≤ (334 : ℝ) / 80 :=
      log_le_rat80 (k := 334) (d := 65) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 65 = 48 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (69 : ℝ) ≤ (339 : ℝ) / 80 :=
      log_le_rat80 (k := 339) (d := 69) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 69 = 44 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (77 : ℝ) ≤ (348 : ℝ) / 80 :=
      log_le_rat80 (k := 348) (d := 77) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 77 = 60 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (85 : ℝ) ≤ (356 : ℝ) / 80 :=
      log_le_rat80 (k := 356) (d := 85) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 85 = 64 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (87 : ℝ) ≤ (358 : ℝ) / 80 :=
      log_le_rat80 (k := 358) (d := 87) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 87 = 56 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (91 : ℝ) ≤ (361 : ℝ) / 80 :=
      log_le_rat80 (k := 361) (d := 91) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 91 = 72 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (93 : ℝ) ≤ (363 : ℝ) / 80 :=
      log_le_rat80 (k := 363) (d := 93) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 93 = 60 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (95 : ℝ) ≤ (365 : ℝ) / 80 :=
      log_le_rat80 (k := 365) (d := 95) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 95 = 72 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (111 : ℝ) ≤ (377 : ℝ) / 80 :=
      log_le_rat80 (k := 377) (d := 111) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 111 = 72 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (115 : ℝ) ≤ (380 : ℝ) / 80 :=
      log_le_rat80 (k := 380) (d := 115) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 115 = 88 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (119 : ℝ) ≤ (383 : ℝ) / 80 :=
      log_le_rat80 (k := 383) (d := 119) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 119 = 96 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (123 : ℝ) ≤ (385 : ℝ) / 80 :=
      log_le_rat80 (k := 385) (d := 123) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 123 = 80 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (129 : ℝ) ≤ (389 : ℝ) / 80 :=
      log_le_rat80 (k := 389) (d := 129) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 129 = 84 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (133 : ℝ) ≤ (392 : ℝ) / 80 :=
      log_le_rat80 (k := 392) (d := 133) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 133 = 108 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (141 : ℝ) ≤ (396 : ℝ) / 80 :=
      log_le_rat80 (k := 396) (d := 141) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 141 = 92 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (143 : ℝ) ≤ (398 : ℝ) / 80 :=
      log_le_rat80 (k := 398) (d := 143) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 143 = 120 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (145 : ℝ) ≤ (399 : ℝ) / 80 :=
      log_le_rat80 (k := 399) (d := 145) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 145 = 112 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (155 : ℝ) ≤ (404 : ℝ) / 80 :=
      log_le_rat80 (k := 404) (d := 155) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 155 = 120 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (159 : ℝ) ≤ (406 : ℝ) / 80 :=
      log_le_rat80 (k := 406) (d := 159) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 159 = 104 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (161 : ℝ) ≤ (407 : ℝ) / 80 :=
      log_le_rat80 (k := 407) (d := 161) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 161 = 132 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith
  · have hlog : Real.log (177 : ℝ) ≤ (415 : ℝ) / 80 :=
      log_le_rat80 (k := 415) (d := 177) (by norm_num) (by decide +kernel)
    have htot : Nat.totient 177 = 116 := by decide
    rw [htot]; simp only [evenWeight]; push_cast; linarith

set_option maxRecDepth 200000 in
private lemma oddList_spec : ∀ d ∈ oddList, d.Prime ∧ 2 ≤ d ∧ d ≤ 170 := by decide +kernel
set_option maxRecDepth 200000 in
private lemma evenList_ge1 : ∀ d ∈ evenList, 1 ≤ d := by decide +kernel

private lemma odd_subset (m : ℕ) :
    oddList.toFinset.filter (fun d => Nat.Coprime d (2 * m)) ⊆
    (Finset.Icc 2 170).filter
      (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1) := by
  intro d hd
  simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_Icc] at hd ⊢
  rcases hd with ⟨hmem, hcop⟩
  have hp := oddList_spec d hmem
  refine ⟨⟨hp.2.1, hp.2.2⟩, hcop, hp.1.squarefree, ?_⟩
  rw [ArithmeticFunction.cardFactors_apply_prime hp.1]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma odd_nonprime_classify :
    ∀ i : Fin 180, 2 ≤ i.val → i.val % 2 = 1 → ¬ i.val.Prime →
      ¬ 9 ∣ i.val → ¬ 25 ∣ i.val → ¬ 49 ∣ i.val → ¬ 121 ∣ i.val → ¬ 169 ∣ i.val → i.val ≠ 105 → i.val ≠ 165 → i.val ∈ evenList := by
  decide +kernel

set_option maxRecDepth 200000 in
private lemma even_subset (m : ℕ) :
    (Finset.Icc 2 179).filter
      (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0) ⊆
    evenList.toFinset.filter (fun d => Nat.Coprime d (2 * m)) := by
  intro d hd
  simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset] at hd ⊢
  obtain ⟨⟨h2, hmax⟩, hcop, hsf, hpar⟩ := hd
  refine ⟨?_, hcop⟩
  have hodd : d % 2 = 1 := by
    by_contra hev
    have h2dvd : 2 ∣ d := by omega
    have hg : 2 ∣ Nat.gcd d (2 * m) := Nat.dvd_gcd h2dvd (dvd_mul_right 2 m)
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hg
    omega
  have hnprime : ¬ d.Prime := by
    intro hp
    have hc := ArithmeticFunction.cardFactors_apply_prime hp
    omega
  have hn9 : ¬ 9 ∣ d := fun h => absurd (Nat.isUnit_iff.mp (hsf 3 h)) (by decide)
  have hn25 : ¬ 25 ∣ d := fun h => absurd (Nat.isUnit_iff.mp (hsf 5 h)) (by decide)
  have hn49 : ¬ 49 ∣ d := fun h => absurd (Nat.isUnit_iff.mp (hsf 7 h)) (by decide)
  have hn121 : ¬ 121 ∣ d := fun h => absurd (Nat.isUnit_iff.mp (hsf 11 h)) (by decide)
  have hn169 : ¬ 169 ∣ d := fun h => absurd (Nat.isUnit_iff.mp (hsf 13 h)) (by decide)
  have hn105 : d ≠ 105 := by
    rintro rfl
    have hc105 : ArithmeticFunction.cardFactors 105 = 3 := by
      rw [show (105 : ℕ) = 3 * 35 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
          ArithmeticFunction.cardFactors_apply_prime (by decide),
          show (35 : ℕ) = 5 * 7 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
          ArithmeticFunction.cardFactors_apply_prime (by decide),
          ArithmeticFunction.cardFactors_apply_prime (by decide)]
    omega
  exact odd_nonprime_classify ⟨d, by omega⟩ h2 hodd hnprime hn9 hn25 hn49 hn121 hn169 hn105 (by
    rintro rfl
    have hc165 : ArithmeticFunction.cardFactors 165 = 3 := by
      rw [show (165 : ℕ) = 3 * 55 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
          ArithmeticFunction.cardFactors_apply_prime (by decide),
          show (55 : ℕ) = 5 * 11 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
          ArithmeticFunction.cardFactors_apply_prime (by decide),
          ArithmeticFunction.cardFactors_apply_prime (by decide)]
    omega)

private lemma filter_gcd_eq_finset_sum (l : List ℕ) (hl : l.Nodup) (m : ℕ) (w : ℕ → ℕ) :
    ((l.filter (fun d => Nat.beq (Nat.gcd d (2 * m)) 1)).map w).sum =
      ∑ d ∈ l.toFinset.filter (fun d => Nat.Coprime d (2 * m)), w d := by
  have hnd : (l.filter (fun d => Nat.beq (Nat.gcd d (2 * m)) 1)).Nodup := hl.filter _
  have htf : (l.filter (fun d => Nat.beq (Nat.gcd d (2 * m)) 1)).toFinset =
      l.toFinset.filter (fun d => Nat.Coprime d (2 * m)) := by
    ext x; simp [Nat.Coprime, Nat.beq_eq]
  rw [← htf, List.sum_toFinset w hnd]

private lemma filter_sum_eq_finset_sum (l : List ℕ) (hl : l.Nodup) (m : ℕ) (w : ℕ → ℕ) :
    ((l.filter (fun d => Nat.Coprime d (2 * m))).map w).sum =
      ∑ d ∈ l.toFinset.filter (fun d => Nat.Coprime d (2 * m)), w d := by
  have hnd : (l.filter (fun d => Nat.Coprime d (2 * m))).Nodup := hl.filter _
  have htf : (l.filter (fun d => Nat.Coprime d (2 * m))).toFinset =
      l.toFinset.filter (fun d => Nat.Coprime d (2 * m)) := by
    ext x; simp
  rw [← htf, List.sum_toFinset w hnd]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_chunk1 : (List.range' 435001 8000).all okM = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_chunk2 : (List.range' 443001 8000).all okM = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_chunk3 : (List.range' 451001 8000).all okM = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_chunk4 : (List.range' 459001 8000).all okM = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_chunk5 : (List.range' 467001 8000).all okM = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_chunk6 : (List.range' 475001 8000).all okM = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_chunk7 : (List.range' 483001 8000).all okM = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_chunk8 : (List.range' 491001 8000).all okM = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_chunk9 : (List.range' 499001 1000).all okM = true := by decide +kernel

lemma all_okM {m : ℕ} (hlo : 435000 < m) (hhi : m ≤ 500000) : okM m = true := by
  by_cases hc1 : m < 443001
  · exact List.all_eq_true.mp cert_chunk1 m (List.mem_range'.mpr ⟨m - 435001, by omega, by omega⟩)
  ·
    by_cases hc2 : m < 451001
    · exact List.all_eq_true.mp cert_chunk2 m (List.mem_range'.mpr ⟨m - 443001, by omega, by omega⟩)
    ·
      by_cases hc3 : m < 459001
      · exact List.all_eq_true.mp cert_chunk3 m (List.mem_range'.mpr ⟨m - 451001, by omega, by omega⟩)
      ·
        by_cases hc4 : m < 467001
        · exact List.all_eq_true.mp cert_chunk4 m (List.mem_range'.mpr ⟨m - 459001, by omega, by omega⟩)
        ·
          by_cases hc5 : m < 475001
          · exact List.all_eq_true.mp cert_chunk5 m (List.mem_range'.mpr ⟨m - 467001, by omega, by omega⟩)
          ·
            by_cases hc6 : m < 483001
            · exact List.all_eq_true.mp cert_chunk6 m (List.mem_range'.mpr ⟨m - 475001, by omega, by omega⟩)
            ·
              by_cases hc7 : m < 491001
              · exact List.all_eq_true.mp cert_chunk7 m (List.mem_range'.mpr ⟨m - 483001, by omega, by omega⟩)
              ·
                by_cases hc8 : m < 499001
                · exact List.all_eq_true.mp cert_chunk8 m (List.mem_range'.mpr ⟨m - 491001, by omega, by omega⟩)
                ·
                  exact List.all_eq_true.mp cert_chunk9 m (List.mem_range'.mpr ⟨m - 499001, by omega, by omega⟩)

end AuxGoldbachShell3

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro m hlo hhi
  open AuxGoldbachShell3 in
  have hok := all_okM hlo hhi
  simp only [okM, Nat.ble_eq, foldl_add_eq_sum, zero_add] at hok
  rw [filter_gcd_eq_finset_sum oddList oddList_nodup m oddWeight,
      filter_gcd_eq_finset_sum evenList evenList_nodup m evenWeight] at hok
  set g : ℕ → ℝ := fun d => Real.log (d : ℝ) / (Nat.totient d : ℝ)
  set Feven := (Finset.Icc 2 179).filter
    (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)
  set Fodd := (Finset.Icc 2 170).filter
    (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)
  set Aeven := evenList.toFinset.filter (fun d => Nat.Coprime d (2 * m))
  set Aodd := oddList.toFinset.filter (fun d => Nat.Coprime d (2 * m))
  have heven_le : ∑ d ∈ Feven, g d ≤ ∑ d ∈ Aeven, (evenWeight d : ℝ) / (denomL : ℝ) := by
    calc ∑ d ∈ Feven, g d
        ≤ ∑ d ∈ Aeven, g d := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (even_subset m) ?_
          intro d hd _
          have hd_mem : d ∈ evenList := List.mem_toFinset.mp (Finset.mem_filter.mp hd).1
          have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast evenList_ge1 d hd_mem
          exact div_nonneg (Real.log_nonneg hd1) (Nat.cast_nonneg _)
      _ ≤ ∑ d ∈ Aeven, (evenWeight d : ℝ) / (denomL : ℝ) :=
          Finset.sum_le_sum fun d hd => evenWeight_ge (Finset.mem_filter.mp hd).1
  have hodd_ge : ∑ d ∈ Aodd, (oddWeight d : ℝ) / (denomL : ℝ) ≤ ∑ d ∈ Fodd, g d := by
    calc ∑ d ∈ Aodd, (oddWeight d : ℝ) / (denomL : ℝ)
        ≤ ∑ d ∈ Aodd, g d :=
          Finset.sum_le_sum fun d hd => oddWeight_le (Finset.mem_filter.mp hd).1
      _ ≤ ∑ d ∈ Fodd, g d := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (odd_subset m) ?_
          intro d hd _
          simp only [Fodd, Finset.mem_filter, Finset.mem_Icc] at hd
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))) (Nat.cast_nonneg _)
  have hLpos : (0 : ℝ) < (denomL : ℝ) := by norm_num [denomL]
  have hstrict : (1 : ℝ) + (∑ d ∈ Aeven, (evenWeight d : ℝ) / (denomL : ℝ)) <
      ∑ d ∈ Aodd, (oddWeight d : ℝ) / (denomL : ℝ) := by
    simp only [← Finset.sum_div]
    rw [← div_self hLpos.ne', ← add_div, div_lt_div_iff_of_pos_right hLpos]
    have hlt_ok : denomL + ∑ d ∈ Aeven, evenWeight d < ∑ d ∈ Aodd, oddWeight d := by omega
    exact_mod_cast hlt_ok
  change 1 + ∑ d ∈ Feven, g d < ∑ d ∈ Fodd, g d
  linarith
