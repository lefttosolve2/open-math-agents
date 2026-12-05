import OMAStatements.S_arxiv_2106_08716

/-!
Closed-orbit kernel certificate for the complete registered Schubert target.
Source:DongSeon Hwang,Hwayoung Lee,Jae-Hyouk Lee,Changzheng Li,
W-translated Schubert divisors and transversal intersections,
Science China Mathematics65(10)(2022),1997-2018(refereed),
https://doi.org/10.1007/s11425-021-1940-6, https://arxiv.org/abs/2106.08716,
Conjecture1.3 and Section4.2. Canonical finite target:@marcusbuffett,#142402.
The orbit invariant,bitwise permutation lemma,mask cache certificates and all
new Lean code are authored here. No external proof of this target is reused.
The source's geometric bridge is not a theorem in this finite formal statement.
Certificate scheduling:Uses #171704,@MattGaiser/opus2,defs before later lemmas
(memory scheduling idea only;no mathematical theorem or code copied).
-/

namespace OwnSchubertFinite
open OMA.S_arxiv_2106_08716

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_0 : (OMA.S_arxiv_2106_08716.normalMasks [0,1,2,3,5,4]).eraseDups = [16384,8192,2048,256,16] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_1 : (OMA.S_arxiv_2106_08716.normalMasks [0,1,4,3,2,5]).eraseDups = [5632,10752,7168,11264,1664,2816,4288,8512,1216,2368,4480,8576,1544,2576,200,336,4108,8212,1036,2068,4120,8216,140,276] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_2 : (OMA.S_arxiv_2106_08716.normalMasks [0,1,4,3,5,2]).eraseDups = [27136,27648,19200,11520,24896,18752,10624,24960,18960,11280,16720,8592,24596,18452,10264,24600,16660,8472] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_3 : (OMA.S_arxiv_2106_08716.normalMasks [0,3,2,1,4,5]).eraseDups = [608,1184,2336,704,1216,2368,832,1408,2432,100,168,304,518,1034,2066,524,1036,2068,532,1048,2072,70,138,274] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_4 : (OMA.S_arxiv_2106_08716.normalMasks [0,3,2,1,5,4]).eraseDups = [18720,18752,17216,9600,10624,16992,9376,10528,2752,3264,2880,3456,864,1440,960,1472,16688,16484,8360,8496,356,424,18450,18452,16916,9240,10264,16902,9226,10258,2572,3084,2580,3096,16658,16454,8330,8466,534,1050,540,1052,86,154] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_5 : (OMA.S_arxiv_2106_08716.normalMasks [0,3,2,5,1,4]).eraseDups = [13696,14720,13472,14624,7360,11584,7552,11648,5536,10656,5568,10688,12456,12592,3272,3408,4520,8624,1480,2512,13336,14360,13322,14354,7180,11284,7192,11288,12426,12562,3212,3348,5146,10266,5148,10268,4250,8474,1180,2332] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_6 : (OMA.S_arxiv_2106_08716.normalMasks [0,4,2,1,5,3]).eraseDups = [18784,17248,9632,10656,3008,3520,16752,16740,8616,8624,18454,16918,9242,10266,2588,3100,16662,16470,8346,8474] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_7 : (OMA.S_arxiv_2106_08716.normalMasks [0,4,2,5,1,3]).eraseDups = [13728,14752,7616,11712,12712,12720,3528,3536,13338,14362,7196,11292,12442,12570,3228,3356] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_8 : (OMA.S_arxiv_2106_08716.normalMasks [1,0,2,3,4,5]).eraseDups = [1,2,4,8,16] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_9 : (OMA.S_arxiv_2106_08716.normalMasks [1,0,4,3,2,5]).eraseDups = [5633,10753,7169,11265,5640,10768,7176,11280,1668,1672,2832,2820,4296,8528,4290,1220,1224,2384,8514,2372,4488,8592,4482,8578,1545,2577,1548,2580,202,204,338,340,4109,8213,1037,2069,4121,8217,4110,8214,4122,8218,142,278] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_10 : (OMA.S_arxiv_2106_08716.normalMasks [1,0,4,3,5,2]).eraseDups = [27137,27649,27152,27664,19216,19204,11528,11536,24912,18768,24898,18756,10632,10640,24976,24962,18961,11281,18964,11288,16722,16724,8600,8594,24597,18453,10265,24601,24598,24602,16662,8474] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_11 : (OMA.S_arxiv_2106_08716.normalMasks [1,4,0,3,2,5]).eraseDups = [4328,8560,4322,1252,1256,2416,8546,2404,4520,8624,4514,1476,1480,2512,8610,2500,234,236,370,372,4238,8470,4142,1102,1166,2326,8246,2134,4250,8474,4154,1116,1180,2332,8250,2140,174,206,310,342] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_12 : (OMA.S_arxiv_2106_08716.normalMasks [1,4,0,3,5,2]).eraseDups = [24944,18800,24930,18788,10664,10672,25008,18896,24994,18884,10696,10704,16754,16756,8632,8626,2516,2520,24854,18710,24630,18518,10394,10522,24858,18716,24634,18524,10396,10524,16694,16726,8602,8506,2396,2460] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_13 : (OMA.S_arxiv_2106_08716.normalMasks [2,0,4,3,1,5]).eraseDups = [5641,10769,7177,11281,1676,2836,4298,8530,1228,2388,4490,8594,5133,10261,5145,10265,4238,8470,4250,8474] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_14 : (OMA.S_arxiv_2106_08716.normalMasks [2,0,4,3,5,1]).eraseDups = [27153,27665,19220,11544,24914,18772,10648,24978,26645,26649,24854,24858] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_15 : (OMA.S_arxiv_2106_08716.normalMasks [2,4,0,3,1,5]).eraseDups = [4330,8562,1260,2420,4522,8626,1484,2516,4270,8502,1230,2390,4282,8506,1244,2396] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_16 : (OMA.S_arxiv_2106_08716.normalMasks [2,4,0,3,5,1]).eraseDups = [24946,18804,10680,25010,18900,10712,24886,18774,10650,24890,18780,10652] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_17 : (OMA.S_arxiv_2106_08716.normalMasks [3,0,2,1,4,5]).eraseDups = [519,1035,2067,525,1037,2069,533,1049,2073,71,139,275,78,142,278,86,154,282] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_18 : (OMA.S_arxiv_2106_08716.normalMasks [3,0,2,1,5,4]).eraseDups = [18451,18453,16917,9241,10265,16903,9227,10259,2573,3085,2581,3097,16659,16455,8331,8467,16662,16470,8346,8474,334,398,342,410,535,1051,541,1053,87,155,94,158] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_19 : (OMA.S_arxiv_2106_08716.normalMasks [3,0,2,5,1,4]).eraseDups = [13337,14361,13323,14355,7181,11285,7193,11289,12427,12563,3213,3349,12442,12570,3228,3356,4494,8598,1422,2454,4506,8602,1436,2460,5147,10267,5149,10269,4251,8475,1181,2333,4254,8478,1182,2334] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_20 : (OMA.S_arxiv_2106_08716.normalMasks [4,0,2,1,5,3]).eraseDups = [18455,16919,9243,10267,2589,3101,16663,16471,8347,8475,350,414] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def masks_cert_21 : (OMA.S_arxiv_2106_08716.normalMasks [4,0,2,5,1,3]).eraseDups = [13339,14363,7197,11293,12443,12571,3229,3357,4510,8606,1438,2462] := by decide +kernel

lemma masks_swap (x y r : ℕ) (hx : x &&& r = x) (hy : y &&& (r ^^^ x) = y) :
    y &&& r = y ∧ x &&& (r ^^^ y) = x := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i
  all_goals
    have hxi := congrArg (fun n => n.testBit i) hx
    have hyi := congrArg (fun n => n.testBit i) hy
    simp only [Nat.testBit_and,Nat.testBit_xor] at hxi hyi ⊢
    cases hxbit : x.testBit i <;> cases hybit : y.testBit i <;> cases hrbit : r.testBit i <;> simp_all

lemma partitions_swap_imp (xs ys : List ℕ) (cs : List (List ℕ)) (r : ℕ)
    (h : OMA.S_arxiv_2106_08716.partitions (xs :: ys :: cs) r = true) :
    OMA.S_arxiv_2106_08716.partitions (ys :: xs :: cs) r = true := by
  obtain ⟨x,hx,hxg⟩ := List.any_eq_true.mp h
  obtain ⟨hxr,hxrest⟩ := Bool.and_eq_true_iff.mp hxg
  obtain ⟨y,hy,hyg⟩ := List.any_eq_true.mp hxrest
  obtain ⟨hyr,htail⟩ := Bool.and_eq_true_iff.mp hyg
  have hxr' : x &&& r = x := by simpa only [beq_iff_eq] using hxr
  have hyr' : y &&& (r ^^^ x) = y := by simpa only [beq_iff_eq] using hyr
  obtain ⟨hyr0,hxr0⟩ := masks_swap x y r hxr' hyr'
  apply List.any_eq_true.mpr
  refine ⟨y,hy,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · simpa only [beq_iff_eq] using hyr0
  · apply List.any_eq_true.mpr
    refine ⟨x,hx,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · simpa only [beq_iff_eq] using hxr0
    · rw [Nat.xor_assoc,Nat.xor_comm y x,←Nat.xor_assoc]
      exact htail

lemma partitions_swap (xs ys : List ℕ) (cs : List (List ℕ)) (r : ℕ) :
    OMA.S_arxiv_2106_08716.partitions (xs :: ys :: cs) r = OMA.S_arxiv_2106_08716.partitions (ys :: xs :: cs) r := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨partitions_swap_imp xs ys cs r,partitions_swap_imp ys xs cs r⟩

lemma partitions_perm {as bs : List (List ℕ)} (h : as.Perm bs) (r : ℕ) :
    OMA.S_arxiv_2106_08716.partitions as r = OMA.S_arxiv_2106_08716.partitions bs r := by
  induction h generalizing r with
  | nil => rfl
  | cons a h ih =>
    change a.any _ = a.any _
    simp_rw [ih]
  | swap a b l => exact partitions_swap _ _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ r).trans (ih₂ r)

lemma unsorted_can (fs : List OMA.S_arxiv_2106_08716.Permutation) :
    OMA.S_arxiv_2106_08716.canBeTransverse fs = OMA.S_arxiv_2106_08716.partitions (fs.map OMA.S_arxiv_2106_08716.normalMasks) (2^15-1) := by
  exact partitions_perm ((List.mergeSort_perm fs (fun u v => decide (OMA.S_arxiv_2106_08716.length v ≤ OMA.S_arxiv_2106_08716.length u))).map OMA.S_arxiv_2106_08716.normalMasks) _

def fastNormalize (xs : OMA.S_arxiv_2106_08716.Triple) : OMA.S_arxiv_2106_08716.Triple := xs.insertionSort (· ≤ ·)

lemma fastNormalize_correct (xs : OMA.S_arxiv_2106_08716.Triple) : fastNormalize xs = OMA.S_arxiv_2106_08716.normalize xs := by
  exact (List.mergeSort_eq_insertionSort (· ≤ ·) xs).symm

def fastNeighbors (ws : OMA.S_arxiv_2106_08716.Triple) : List OMA.S_arxiv_2106_08716.Triple :=
  fastNormalize (ws.map OMA.S_arxiv_2106_08716.diagramAutomorphism) :: (List.range 5).flatMap fun i =>
    match ws.zipIdx.partition (fun (w, _) => OMA.S_arxiv_2106_08716.hasDescent w i) with
    | ([(_, source)], ascents) => ascents.map fun (_, target) =>
        fastNormalize (ws.zipIdx.map fun (w, j) =>
          if j == source || j == target then OMA.S_arxiv_2106_08716.swap w i (i+1) else w)
    | _ => []

lemma fastNeighbors_correct (ws : OMA.S_arxiv_2106_08716.Triple) : fastNeighbors ws = OMA.S_arxiv_2106_08716.neighbors ws := by
  unfold fastNeighbors OMA.S_arxiv_2106_08716.neighbors
  have he : fastNormalize = OMA.S_arxiv_2106_08716.normalize := funext fastNormalize_correct
  rw [he] <;> rfl

def fastIntegrate (e : OMA.S_arxiv_2106_08716.Exponents) : ℤ :=
  if e.insertionSort (· ≤ ·) == OMA.S_arxiv_2106_08716.identity then (if (15 - OMA.S_arxiv_2106_08716.length e) % 2 = 0 then 1 else -1) else 0

def fastTopProduct (u v w : OMA.S_arxiv_2106_08716.Permutation) : ℤ :=
  (((OMA.S_arxiv_2106_08716.schubert 15 u).flatMap fun (a, x) =>
    (OMA.S_arxiv_2106_08716.schubert 15 v).flatMap fun (b, y) =>
      (OMA.S_arxiv_2106_08716.schubert 15 w).map fun (c, z) =>
        x * y * z * fastIntegrate ((a.zipWith (· + ·) b).zipWith (· + ·) c))).sum

lemma fastIntegrate_correct (e : OMA.S_arxiv_2106_08716.Exponents) : fastIntegrate e = OMA.S_arxiv_2106_08716.integrateMonomial e := by
  simp only [fastIntegrate,OMA.S_arxiv_2106_08716.integrateMonomial,List.mergeSort_eq_insertionSort]

lemma fastTopProduct_correct (u v w : OMA.S_arxiv_2106_08716.Permutation) : fastTopProduct u v w = OMA.S_arxiv_2106_08716.topProduct u v w := by
  unfold fastTopProduct OMA.S_arxiv_2106_08716.topProduct
  have he : fastIntegrate = OMA.S_arxiv_2106_08716.integrateMonomial := funext fastIntegrate_correct
  rw [he]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def initial_numbers_fast : OMA.S_arxiv_2106_08716.length u + OMA.S_arxiv_2106_08716.length u + OMA.S_arxiv_2106_08716.length c = 15 ∧ fastTopProduct u u c = 2 := by
  decide +kernel

def tables : List (OMA.S_arxiv_2106_08716.Permutation × List ℕ) := [([0,1,2,3,5,4],[16384,8192,2048,256,16]),([0,1,4,3,2,5],[5632,10752,7168,11264,1664,2816,4288,8512,1216,2368,4480,8576,1544,2576,200,336,4108,8212,1036,2068,4120,8216,140,276]),([0,1,4,3,5,2],[27136,27648,19200,11520,24896,18752,10624,24960,18960,11280,16720,8592,24596,18452,10264,24600,16660,8472]),([0,3,2,1,4,5],[608,1184,2336,704,1216,2368,832,1408,2432,100,168,304,518,1034,2066,524,1036,2068,532,1048,2072,70,138,274]),([0,3,2,1,5,4],[18720,18752,17216,9600,10624,16992,9376,10528,2752,3264,2880,3456,864,1440,960,1472,16688,16484,8360,8496,356,424,18450,18452,16916,9240,10264,16902,9226,10258,2572,3084,2580,3096,16658,16454,8330,8466,534,1050,540,1052,86,154]),([0,3,2,5,1,4],[13696,14720,13472,14624,7360,11584,7552,11648,5536,10656,5568,10688,12456,12592,3272,3408,4520,8624,1480,2512,13336,14360,13322,14354,7180,11284,7192,11288,12426,12562,3212,3348,5146,10266,5148,10268,4250,8474,1180,2332]),([0,4,2,1,5,3],[18784,17248,9632,10656,3008,3520,16752,16740,8616,8624,18454,16918,9242,10266,2588,3100,16662,16470,8346,8474]),([0,4,2,5,1,3],[13728,14752,7616,11712,12712,12720,3528,3536,13338,14362,7196,11292,12442,12570,3228,3356]),([1,0,2,3,4,5],[1,2,4,8,16]),([1,0,4,3,2,5],[5633,10753,7169,11265,5640,10768,7176,11280,1668,1672,2832,2820,4296,8528,4290,1220,1224,2384,8514,2372,4488,8592,4482,8578,1545,2577,1548,2580,202,204,338,340,4109,8213,1037,2069,4121,8217,4110,8214,4122,8218,142,278]),([1,0,4,3,5,2],[27137,27649,27152,27664,19216,19204,11528,11536,24912,18768,24898,18756,10632,10640,24976,24962,18961,11281,18964,11288,16722,16724,8600,8594,24597,18453,10265,24601,24598,24602,16662,8474]),([1,4,0,3,2,5],[4328,8560,4322,1252,1256,2416,8546,2404,4520,8624,4514,1476,1480,2512,8610,2500,234,236,370,372,4238,8470,4142,1102,1166,2326,8246,2134,4250,8474,4154,1116,1180,2332,8250,2140,174,206,310,342]),([1,4,0,3,5,2],[24944,18800,24930,18788,10664,10672,25008,18896,24994,18884,10696,10704,16754,16756,8632,8626,2516,2520,24854,18710,24630,18518,10394,10522,24858,18716,24634,18524,10396,10524,16694,16726,8602,8506,2396,2460]),([2,0,4,3,1,5],[5641,10769,7177,11281,1676,2836,4298,8530,1228,2388,4490,8594,5133,10261,5145,10265,4238,8470,4250,8474]),([2,0,4,3,5,1],[27153,27665,19220,11544,24914,18772,10648,24978,26645,26649,24854,24858]),([2,4,0,3,1,5],[4330,8562,1260,2420,4522,8626,1484,2516,4270,8502,1230,2390,4282,8506,1244,2396]),([2,4,0,3,5,1],[24946,18804,10680,25010,18900,10712,24886,18774,10650,24890,18780,10652]),([3,0,2,1,4,5],[519,1035,2067,525,1037,2069,533,1049,2073,71,139,275,78,142,278,86,154,282]),([3,0,2,1,5,4],[18451,18453,16917,9241,10265,16903,9227,10259,2573,3085,2581,3097,16659,16455,8331,8467,16662,16470,8346,8474,334,398,342,410,535,1051,541,1053,87,155,94,158]),([3,0,2,5,1,4],[13337,14361,13323,14355,7181,11285,7193,11289,12427,12563,3213,3349,12442,12570,3228,3356,4494,8598,1422,2454,4506,8602,1436,2460,5147,10267,5149,10269,4251,8475,1181,2333,4254,8478,1182,2334]),([4,0,2,1,5,3],[18455,16919,9243,10267,2589,3101,16663,16471,8347,8475,350,414]),([4,0,2,5,1,3],[13339,14363,7197,11293,12443,12571,3229,3357,4510,8606,1438,2462])]

lemma tables_correct : tables.Forall (fun e => (OMA.S_arxiv_2106_08716.normalMasks e.1).eraseDups = e.2) :=
  ⟨masks_cert_0,masks_cert_1,masks_cert_2,masks_cert_3,masks_cert_4,masks_cert_5,masks_cert_6,masks_cert_7,masks_cert_8,masks_cert_9,masks_cert_10,masks_cert_11,masks_cert_12,masks_cert_13,masks_cert_14,masks_cert_15,masks_cert_16,masks_cert_17,masks_cert_18,masks_cert_19,masks_cert_20,masks_cert_21⟩

def lookupMasks : List (OMA.S_arxiv_2106_08716.Permutation × List ℕ) → OMA.S_arxiv_2106_08716.Permutation → List ℕ
  | [], v => (OMA.S_arxiv_2106_08716.normalMasks v).eraseDups
  | e :: rest, v => if v = e.1 then e.2 else lookupMasks rest v

lemma lookupMasks_correct (ts : List (OMA.S_arxiv_2106_08716.Permutation × List ℕ))
    (ht : ∀ e ∈ ts, (OMA.S_arxiv_2106_08716.normalMasks e.1).eraseDups = e.2) (v : OMA.S_arxiv_2106_08716.Permutation) :
    lookupMasks ts v = (OMA.S_arxiv_2106_08716.normalMasks v).eraseDups := by
  induction ts with
  | nil => rfl
  | cons e ts ih =>
    change (if v = e.1 then e.2 else lookupMasks ts v) = _
    by_cases hv : v = e.1
    · rw [if_pos hv,hv]
      exact (ht e (List.mem_cons_self)).symm
    · rw [if_neg hv]
      exact ih (fun e he => ht e (List.mem_cons_of_mem _ he))

def cachedMasks (v : OMA.S_arxiv_2106_08716.Permutation) : List ℕ := lookupMasks tables v

lemma cachedMasks_correct (v : OMA.S_arxiv_2106_08716.Permutation) : cachedMasks v = (OMA.S_arxiv_2106_08716.normalMasks v).eraseDups :=
  lookupMasks_correct tables (List.forall_iff_forall_mem.mp tables_correct) v

lemma any_dedup {α : Type*} [BEq α] [LawfulBEq α] (xs : List α) (p : α → Bool) :
    xs.eraseDups.any p = xs.any p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_eraseDups]

lemma partitions_dedup (choices : List (List ℕ)) (remaining : ℕ) :
    OMA.S_arxiv_2106_08716.partitions (choices.map List.eraseDups) remaining = OMA.S_arxiv_2106_08716.partitions choices remaining := by
  induction choices generalizing remaining with
  | nil => rfl
  | cons xs rest ih =>
    simp only [List.map_cons, OMA.S_arxiv_2106_08716.partitions]
    simp_rw [ih]
    exact any_dedup xs _

def fastCan (factors : List OMA.S_arxiv_2106_08716.Permutation) : Bool :=
  let ordered := factors.insertionSort (fun u v => OMA.S_arxiv_2106_08716.length v ≤ OMA.S_arxiv_2106_08716.length u)
  OMA.S_arxiv_2106_08716.partitions (ordered.map cachedMasks) (2^15-1)

lemma fastCan_correct (factors : List OMA.S_arxiv_2106_08716.Permutation) : fastCan factors = OMA.S_arxiv_2106_08716.canBeTransverse factors := by
  rw [unsorted_can]
  unfold fastCan
  have he : cachedMasks = fun v => (OMA.S_arxiv_2106_08716.normalMasks v).eraseDups := funext cachedMasks_correct
  rw [he]
  calc
    _ = OMA.S_arxiv_2106_08716.partitions ((factors.insertionSort (fun u v => OMA.S_arxiv_2106_08716.length v ≤ OMA.S_arxiv_2106_08716.length u)).map OMA.S_arxiv_2106_08716.normalMasks) (2^15-1) := by
      simpa only [List.map_map,Function.comp_def] using partitions_dedup
        ((factors.insertionSort (fun u v => OMA.S_arxiv_2106_08716.length v ≤ OMA.S_arxiv_2106_08716.length u)).map OMA.S_arxiv_2106_08716.normalMasks) (2^15-1)
    _ = _ := partitions_perm
      ((List.perm_insertionSort (fun u v => OMA.S_arxiv_2106_08716.length v ≤ OMA.S_arxiv_2106_08716.length u) factors).map OMA.S_arxiv_2106_08716.normalMasks) _

def orbit : List OMA.S_arxiv_2106_08716.Triple := [[[0,3,2,1,5,4],[0,3,2,1,5,4],[4,0,2,5,1,3]],[[0,3,2,1,5,4],[0,3,2,5,1,4],[4,0,2,1,5,3]],[[0,3,2,1,5,4],[0,4,2,1,5,3],[3,0,2,5,1,4]],[[0,3,2,1,5,4],[0,4,2,5,1,3],[3,0,2,1,5,4]],[[0,3,2,5,1,4],[0,4,2,1,5,3],[3,0,2,1,5,4]],[[1,0,4,3,2,5],[1,0,4,3,2,5],[2,4,0,3,5,1]],[[1,0,4,3,2,5],[1,0,4,3,5,2],[2,4,0,3,1,5]],[[1,0,4,3,2,5],[1,4,0,3,2,5],[2,0,4,3,5,1]],[[1,0,4,3,2,5],[1,4,0,3,5,2],[2,0,4,3,1,5]],[[1,0,4,3,5,2],[1,4,0,3,2,5],[2,0,4,3,1,5]]]

def check (ws : OMA.S_arxiv_2106_08716.Triple) : Bool :=
  ws.all (fun w => decide ((OMA.S_arxiv_2106_08716.supportIntervals w).length ≤ 2)) &&
    (OMA.S_arxiv_2106_08716.splittings ws).all (fun fs => !(fastCan fs))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def orbit_root : orbit.contains [u,u,c] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def orbit_closed_cert :
    orbit.all (fun ws => (fastNeighbors ws).all (fun v => orbit.contains v)) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
def orbit_good_cert : orbit.all check = true := by decide +kernel

lemma orbit_closed {ws v : OMA.S_arxiv_2106_08716.Triple} (hws : ws ∈ orbit) (hv : v ∈ OMA.S_arxiv_2106_08716.neighbors ws) : v ∈ orbit := by
  rw [←fastNeighbors_correct] at hv
  have h := List.all_eq_true.mp orbit_closed_cert ws hws
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h v hv)

lemma reachable_mem {ws : OMA.S_arxiv_2106_08716.Triple}
    (h : Relation.ReflTransGen (fun a b => b ∈ OMA.S_arxiv_2106_08716.neighbors a) [u,u,c] ws) : ws ∈ orbit := by
  induction h with
  | refl => exact List.contains_iff_mem.mp orbit_root
  | tail h hstep ih => exact orbit_closed ih hstep

lemma orbit_good {ws : OMA.S_arxiv_2106_08716.Triple} (hws : ws ∈ orbit) :
    (∀ w ∈ ws, (OMA.S_arxiv_2106_08716.supportIntervals w).length ≤ 2) ∧
      ∀ fs ∈ OMA.S_arxiv_2106_08716.splittings ws, OMA.S_arxiv_2106_08716.canBeTransverse fs = false := by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp orbit_good_cert ws hws)
  constructor
  · intro w hw
    exact of_decide_eq_true (List.all_eq_true.mp h.1 w hw)
  · intro fs hfs
    have hf := List.all_eq_true.mp h.2 fs hfs
    have he : fastCan fs = false := by cases hcan : fastCan fs <;> simp_all
    rwa [fastCan_correct] at he

lemma own_root : type_of% @OMA.S_arxiv_2106_08716.main := by
  have hnum : OMA.S_arxiv_2106_08716.length u + OMA.S_arxiv_2106_08716.length u + OMA.S_arxiv_2106_08716.length c = 15 ∧ OMA.S_arxiv_2106_08716.topProduct u u c = 2 := by
    simpa only [fastTopProduct_correct] using initial_numbers_fast
  exact ⟨hnum.1,hnum.2,fun ws h => orbit_good (reachable_mem h)⟩

end OwnSchubertFinite

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08716.main := OwnSchubertFinite.own_root
