import A24Finite

/-! Prime enumeration in blocks of 64 with checked lists for the common search. -/
namespace Erdos1052.Fifth73.Search
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def trialPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt+1)).all (fun d => decide (d < 2) || p % d != 0)

theorem trialPrime_iff (p : ℕ) : trialPrime p=true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [trialPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨h,t⟩
    exact ⟨h,fun d hd hu dvd => ((t d (by omega)).resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd dvd)⟩
  · rintro ⟨h,t⟩
    exact ⟨h,fun d hu => or_iff_not_imp_left.mpr (fun hd hz =>
      t d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hz))⟩

def eligibleBase (p : ℕ) : Bool := decide (17 ≤ p) && p%4==1 && trialPrime p
theorem eligibleBase_eq (p : ℕ) : eligibleBase p = decide (17 ≤ p ∧ p%4=1 ∧ p.Prime) := by
  apply Bool.eq_iff_iff.mpr
  simp [eligibleBase,trialPrime_iff,and_assoc]

def segment (b : ℕ) := (List.range' (64*b) 64).filter eligibleBase
def primeBlock : (b : ℕ) → {xs : List ℕ // xs=segment b}
  | 0 => ⟨[17, 29, 37, 41, 53, 61],by decide +kernel⟩
  | 1 => ⟨[73, 89, 97, 101, 109, 113],by decide +kernel⟩
  | 2 => ⟨[137, 149, 157, 173, 181],by decide +kernel⟩
  | 3 => ⟨[193, 197, 229, 233, 241],by decide +kernel⟩
  | 4 => ⟨[257, 269, 277, 281, 293, 313, 317],by decide +kernel⟩
  | 5 => ⟨[337, 349, 353, 373],by decide +kernel⟩
  | 6 => ⟨[389, 397, 401, 409, 421, 433],by decide +kernel⟩
  | 7 => ⟨[449, 457, 461, 509],by decide +kernel⟩
  | 8 => ⟨[521, 541, 557, 569],by decide +kernel⟩
  | 9 => ⟨[577, 593, 601, 613, 617],by decide +kernel⟩
  | 10 => ⟨[641, 653, 661, 673, 677, 701],by decide +kernel⟩
  | 11 => ⟨[709, 733, 757, 761],by decide +kernel⟩
  | 12 => ⟨[769, 773, 797, 809, 821, 829],by decide +kernel⟩
  | 13 => ⟨[853, 857, 877, 881],by decide +kernel⟩
  | 14 => ⟨[929, 937, 941, 953],by decide +kernel⟩
  | 15 => ⟨[977, 997, 1009, 1013, 1021],by decide +kernel⟩
  | 16 => ⟨[1033, 1049, 1061, 1069],by decide +kernel⟩
  | 17 => ⟨[1093, 1097, 1109, 1117, 1129],by decide +kernel⟩
  | 18 => ⟨[1153, 1181, 1193, 1201, 1213],by decide +kernel⟩
  | 19 => ⟨[1217, 1229, 1237, 1249, 1277],by decide +kernel⟩
  | 20 => ⟨[1289, 1297, 1301, 1321],by decide +kernel⟩
  | 21 => ⟨[1361, 1373, 1381],by decide +kernel⟩
  | 22 => ⟨[1409, 1429, 1433, 1453],by decide +kernel⟩
  | 23 => ⟨[1481, 1489, 1493],by decide +kernel⟩
  | 24 => ⟨[1549, 1553, 1597],by decide +kernel⟩
  | 25 => ⟨[1601, 1609, 1613, 1621, 1637, 1657],by decide +kernel⟩
  | 26 => ⟨[1669, 1693, 1697, 1709, 1721],by decide +kernel⟩
  | 27 => ⟨[1733, 1741, 1753, 1777, 1789],by decide +kernel⟩
  | 28 => ⟨[1801],by decide +kernel⟩
  | 29 => ⟨[1861, 1873, 1877, 1889, 1901, 1913],by decide +kernel⟩
  | 30 => ⟨[1933, 1949, 1973],by decide +kernel⟩
  | 31 => ⟨[1993, 1997, 2017, 2029],by decide +kernel⟩
  | 32 => ⟨[2053, 2069, 2081, 2089],by decide +kernel⟩
  | 33 => ⟨[2113, 2129, 2137, 2141, 2153, 2161],by decide +kernel⟩
  | 34 => ⟨[2213, 2221, 2237],by decide +kernel⟩
  | 35 => ⟨[2269, 2273, 2281, 2293, 2297],by decide +kernel⟩
  | 36 => ⟨[2309, 2333, 2341, 2357],by decide +kernel⟩
  | 37 => ⟨[2377, 2381, 2389, 2393, 2417],by decide +kernel⟩
  | 38 => ⟨[2437, 2441, 2473, 2477],by decide +kernel⟩
  | 39 => ⟨[2521, 2549, 2557],by decide +kernel⟩
  | 40 => ⟨[2593, 2609, 2617, 2621],by decide +kernel⟩
  | 41 => ⟨[2633, 2657, 2677],by decide +kernel⟩
  | 42 => ⟨[2689, 2693, 2713, 2729, 2741, 2749],by decide +kernel⟩
  | 43 => ⟨[2753, 2777, 2789, 2797, 2801],by decide +kernel⟩
  | 44 => ⟨[2833, 2837, 2857, 2861],by decide +kernel⟩
  | 45 => ⟨[2897, 2909, 2917],by decide +kernel⟩
  | 46 => ⟨[2953, 2957, 2969, 3001],by decide +kernel⟩
  | 47 => ⟨[3037, 3041, 3049, 3061],by decide +kernel⟩
  | 48 => ⟨[3089, 3109, 3121],by decide +kernel⟩
  | 49 => ⟨[3137, 3169, 3181],by decide +kernel⟩
  | 50 => ⟨[3209, 3217, 3221, 3229, 3253, 3257],by decide +kernel⟩
  | 51 => ⟨[3301, 3313],by decide +kernel⟩
  | 52 => ⟨[3329, 3361, 3373, 3389],by decide +kernel⟩
  | 53 => ⟨[3413, 3433, 3449],by decide +kernel⟩
  | 54 => ⟨[3457, 3461, 3469, 3517],by decide +kernel⟩
  | 55 => ⟨[3529, 3533, 3541, 3557, 3581],by decide +kernel⟩
  | 56 => ⟨[3593, 3613, 3617, 3637],by decide +kernel⟩
  | 57 => ⟨[3673, 3677, 3697, 3701, 3709],by decide +kernel⟩
  | 58 => ⟨[3733, 3761, 3769],by decide +kernel⟩
  | 59 => ⟨[3793, 3797, 3821, 3833],by decide +kernel⟩
  | 60 => ⟨[3853, 3877, 3881, 3889],by decide +kernel⟩
  | 61 => ⟨[3917, 3929],by decide +kernel⟩
  | 62 => ⟨[3989, 4001, 4013, 4021],by decide +kernel⟩
  | 63 => ⟨[4049, 4057, 4073, 4093],by decide +kernel⟩
  | 64 => ⟨[4129, 4133, 4153, 4157],by decide +kernel⟩
  | 65 => ⟨[4177, 4201, 4217],by decide +kernel⟩
  | 66 => ⟨[4229, 4241, 4253, 4261, 4273],by decide +kernel⟩
  | 67 => ⟨[4289, 4297, 4337, 4349],by decide +kernel⟩
  | 68 => ⟨[4357, 4373, 4397, 4409],by decide +kernel⟩
  | 69 => ⟨[4421, 4441, 4457],by decide +kernel⟩
  | 70 => ⟨[4481, 4493, 4513, 4517],by decide +kernel⟩
  | 71 => ⟨[4549, 4561, 4597],by decide +kernel⟩
  | 72 => ⟨[4621, 4637, 4649, 4657],by decide +kernel⟩
  | 73 => ⟨[4673, 4721, 4729, 4733],by decide +kernel⟩
  | 74 => ⟨[4789, 4793],by decide +kernel⟩
  | 75 => ⟨[4801, 4813, 4817, 4861],by decide +kernel⟩
  | 76 => ⟨[4877, 4889, 4909],by decide +kernel⟩
  | 77 => ⟨[4933, 4937, 4957, 4969, 4973],by decide +kernel⟩
  | 78 => ⟨[4993, 5009, 5021],by decide +kernel⟩
  | 79 => ⟨[5077, 5081, 5101, 5113],by decide +kernel⟩
  | 80 => ⟨[5153],by decide +kernel⟩
  | 81 => ⟨[5189, 5197, 5209, 5233, 5237],by decide +kernel⟩
  | 82 => ⟨[5261, 5273, 5281, 5297, 5309],by decide +kernel⟩
  | 83 => ⟨[5333],by decide +kernel⟩
  | 84 => ⟨[5381, 5393, 5413, 5417, 5437],by decide +kernel⟩
  | 85 => ⟨[5441, 5449, 5477, 5501],by decide +kernel⟩
  | 86 => ⟨[5521, 5557],by decide +kernel⟩
  | 87 => ⟨[5569, 5573, 5581],by decide +kernel⟩
  | 88 => ⟨[5641, 5653, 5657, 5669, 5689, 5693],by decide +kernel⟩
  | 89 => ⟨[5701, 5717, 5737, 5741, 5749],by decide +kernel⟩
  | 90 => ⟨[5801, 5813, 5821],by decide +kernel⟩
  | 91 => ⟨[5849, 5857, 5861, 5869, 5881],by decide +kernel⟩
  | 92 => ⟨[5897],by decide +kernel⟩
  | 93 => ⟨[5953, 5981],by decide +kernel⟩
  | 94 => ⟨[6029, 6037, 6053, 6073],by decide +kernel⟩
  | 95 => ⟨[6089, 6101, 6113, 6121, 6133],by decide +kernel⟩
  | 96 => ⟨[6173, 6197],by decide +kernel⟩
  | 97 => ⟨[6217, 6221, 6229, 6257, 6269],by decide +kernel⟩
  | 98 => ⟨[6277, 6301, 6317, 6329],by decide +kernel⟩
  | 99 => ⟨[6337, 6353, 6361, 6373, 6389, 6397],by decide +kernel⟩
  | 100 => ⟨[6421, 6449],by decide +kernel⟩
  | 101 => ⟨[6469, 6473, 6481, 6521],by decide +kernel⟩
  | 102 => ⟨[6529, 6553, 6569, 6577, 6581],by decide +kernel⟩
  | 103 => ⟨[6637, 6653],by decide +kernel⟩
  | 104 => ⟨[6661, 6673, 6689, 6701, 6709],by decide +kernel⟩
  | 105 => ⟨[6733, 6737, 6761, 6781],by decide +kernel⟩
  | 106 => ⟨[6793, 6829, 6833, 6841],by decide +kernel⟩
  | 107 => ⟨[6857, 6869],by decide +kernel⟩
  | 108 => ⟨[6917, 6949, 6961],by decide +kernel⟩
  | 109 => ⟨[6977, 6997, 7001, 7013],by decide +kernel⟩
  | 110 => ⟨[7057, 7069],by decide +kernel⟩
  | 111 => ⟨[7109, 7121, 7129],by decide +kernel⟩
  | 112 => ⟨[7177, 7193, 7213, 7229],by decide +kernel⟩
  | 113 => ⟨[7237, 7253],by decide +kernel⟩
  | 114 => ⟨[7297, 7309, 7321, 7333, 7349],by decide +kernel⟩
  | 115 => ⟨[7369, 7393, 7417],by decide +kernel⟩
  | 116 => ⟨[7433, 7457, 7477, 7481],by decide +kernel⟩
  | 117 => ⟨[7489, 7517, 7529, 7537, 7541, 7549],by decide +kernel⟩
  | 118 => ⟨[7561, 7573, 7577, 7589],by decide +kernel⟩
  | 119 => ⟨[7621, 7649, 7669, 7673],by decide +kernel⟩
  | 120 => ⟨[7681, 7717, 7741],by decide +kernel⟩
  | 121 => ⟨[7753, 7757, 7789, 7793],by decide +kernel⟩
  | 122 => ⟨[7817, 7829, 7841, 7853],by decide +kernel⟩
  | 123 => ⟨[7873, 7877, 7901, 7933],by decide +kernel⟩
  | 124 => ⟨[7937, 7949, 7993],by decide +kernel⟩
  | 125 => ⟨[8009, 8017, 8053],by decide +kernel⟩
  | 126 => ⟨[8069, 8081, 8089, 8093, 8101, 8117],by decide +kernel⟩
  | 127 => ⟨[8161],by decide +kernel⟩
  | 128 => ⟨[8209, 8221, 8233, 8237],by decide +kernel⟩
  | 129 => ⟨[8269, 8273, 8293, 8297, 8317],by decide +kernel⟩
  | 130 => ⟨[8329, 8353, 8369, 8377],by decide +kernel⟩
  | 131 => ⟨[8389, 8429],by decide +kernel⟩
  | 132 => ⟨[8461, 8501],by decide +kernel⟩
  | 133 => ⟨[8513, 8521, 8537, 8573],by decide +kernel⟩
  | 134 => ⟨[8581, 8597, 8609, 8629],by decide +kernel⟩
  | 135 => ⟨[8641, 8669, 8677, 8681, 8689, 8693],by decide +kernel⟩
  | 136 => ⟨[8713, 8737, 8741, 8753, 8761],by decide +kernel⟩
  | 137 => ⟨[8821],by decide +kernel⟩
  | 138 => ⟨[8837, 8849, 8861, 8893],by decide +kernel⟩
  | 139 => ⟨[8929, 8933, 8941],by decide +kernel⟩
  | 140 => ⟨[8969, 9001, 9013],by decide +kernel⟩
  | 141 => ⟨[9029, 9041, 9049],by decide +kernel⟩
  | 142 => ⟨[9109, 9133, 9137],by decide +kernel⟩
  | 143 => ⟨[9157, 9161, 9173, 9181, 9209],by decide +kernel⟩
  | 144 => ⟨[9221, 9241, 9257, 9277],by decide +kernel⟩
  | 145 => ⟨[9281, 9293, 9337, 9341],by decide +kernel⟩
  | 146 => ⟨[9349, 9377, 9397],by decide +kernel⟩
  | 147 => ⟨[9413, 9421, 9433, 9437, 9461],by decide +kernel⟩
  | 148 => ⟨[9473, 9497, 9521, 9533],by decide +kernel⟩
  | b => ⟨segment b,rfl⟩

def completeBlocks : ℕ → List ℕ
  | 0 => []
  | b+1 => completeBlocks b ++ (primeBlock b).val

theorem completeBlocks_eq (b : ℕ) :
    completeBlocks b=(List.range' 0 (64*b)).filter eligibleBase := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [completeBlocks,ih,(primeBlock b).property,segment,Nat.mul_succ]
    rw [← List.filter_append]
    congr 1
    simpa using (List.range'_append_1 (s:=0) (m:=64*b) (n:=64))

def fastPrimesTo (x : ℕ) : List ℕ :=
  let n := x+1
  completeBlocks (n/64) ++ (List.range' (64*(n/64)) (n%64)).filter eligibleBase

theorem fastPrimesTo_eq : fastPrimesTo=primesTo := by
  funext x
  unfold fastPrimesTo primesTo
  dsimp only
  rw [completeBlocks_eq,← List.filter_append,List.range_eq_range']
  have segmentEq := List.range'_append_1 (s:=0) (m:=64*((x+1)/64)) (n:=(x+1)%64)
  simp only [Nat.zero_add] at segmentEq
  rw [segmentEq, Nat.div_add_mod]
  exact congrArg (fun f => (List.range' 0 (x+1)).filter f) (funext eligibleBase_eq)
end Erdos1052.Fifth73.Search
